/-
The closed values of a surgery HQFT.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingTheory
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# The closed values of a surgery HQFT

* `FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT.exists_value`: on a closed connected cobordism the map of a
  surgery HQFT is the value of any presentation of the cobordism with the empty graph.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- X-manifolds without points are X-homeomorphic. -/
def emptyHomeo {X : Type v'} [TopologicalSpace X] {x : X} (M N : XManifold.{0} X x 2)
    (hM : IsEmpty M.M) (hN : IsEmpty N.M) : M.XHomeomorph N where
  toDiffeomorph :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun m => isEmptyElim m
      contMDiff_invFun := fun m => isEmptyElim m }
  isPreserving m := isEmptyElim m
  image_basepoints := Set.ext fun m => isEmptyElim m
  charMap_comp m := isEmptyElim m

section Unit

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] (H : HQFT.{0} X x 2 k)

theorem act_refl (M : XManifold.{0} X x 2) (y : H.space M) :
    H.act (XManifold.XHomeomorph.refl M) y = y := by
  have hc := H.act_comp (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl M)
    (XManifold.XHomeomorph.refl M) fun _ => rfl
  exact ((H.act _).injective (LinearEquiv.congr_fun hc y)).symm

/-- An X-manifold without points is the disjoint union of two copies of itself. -/
def emptyUnion (M : XManifold.{0} X x 2) [IsEmpty M.M] : M.DisjointUnion M M where
  i := id
  j := fun e => isEmptyElim e
  isLocalDiffeomorph_i := fun e => isEmptyElim e
  isLocalDiffeomorph_j := fun e => isEmptyElim e
  injective_i := Function.injective_id
  injective_j := fun e => isEmptyElim e
  isPreserving_i := fun e => isEmptyElim e
  isPreserving_j := fun e => isEmptyElim e
  isCompl_range := by
    rw [Set.range_id, Set.range_eq_empty]
    exact isCompl_top_bot
  basepoints := Set.ext fun e => isEmptyElim e
  charMap_i := fun _ => rfl
  charMap_j := fun e => isEmptyElim e

theorem tensorIso_emptyUnion (M : XManifold.{0} X x 2) [hM : IsEmpty M.M] (y : H.space M) :
    H.tensorIso (emptyUnion M) y = y ⊗ₜ[k] (H.unitIso M hM).symm 1 := by
  have h := LinearMap.congr_fun
    (H.tensorIso_unit_right (emptyUnion M) hM (XManifold.XHomeomorph.refl M) fun _ => rfl) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h
  have hinj : Function.Injective
      ((TensorProduct.congr (LinearEquiv.refl k (H.space M)) (H.unitIso M hM)).trans
        (TensorProduct.rid k (H.space M))) := LinearEquiv.injective _
  apply hinj
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul]
  exact h.trans ((LinearEquiv.symm_apply_eq _).2 (act_refl H M y).symm)

/-- The identification of an empty surface with the ground field is natural. -/
theorem unitIso_act {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (hM : IsEmpty M.M)
    (hN : IsEmpty N.M) (y : H.space M) : H.unitIso N hN (H.act f y) = H.unitIso M hM y := by
  have h := LinearMap.congr_fun (H.tensorIso_natural (emptyUnion M) (emptyUnion N) f f f
    (fun _ => rfl) (fun e => isEmptyElim e)) ((H.unitIso M hM).symm 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    tensorIso_emptyUnion, TensorProduct.map_tmul] at h
  have h' := congrArg ((TensorProduct.congr (H.unitIso N hN) (H.unitIso N hN)).trans
    (TensorProduct.lid k k)) h
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h'
  have ha : H.unitIso N hN (H.act f ((H.unitIso M hM).symm 1)) = 1 := by
    refine (mul_eq_left₀ ?_).1 h'.symm
    simp
  conv_lhs => rw [← (H.unitIso M hM).symm_apply_apply y,
    ← mul_one (H.unitIso M hM y), ← smul_eq_mul, map_smul, map_smul, map_smul, ha]
  simp

end Unit

/-- The sphere cobordism is connected. -/
theorem connectedSpace_sphereCobordism {X : Type v'} [TopologicalSpace X] (x : X) :
    ConnectedSpace (SphereCobordism.xCobordism x).W := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  exact (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).toHomeomorph.surjective.connectedSpace
    (Homeomorph.continuous _)

/-- The empty cobordism. -/
def emptyCobordism : HQFT.Cobordism.{0} 2 :=
  letI : ChartedSpace (EuclideanHalfSpace (2 + 1)) Empty := ChartedSpace.empty _ _
  { W := Empty
    isManifold := IsManifold.empty _
    orientation := ⟨fun e => e.elim, fun e => e.elim⟩
    base₀ := SphereCobordism.emptySurface
    base₁ := SphereCobordism.emptySurface
    incl₀ := fun e => isEmptyElim e
    incl₁ := fun e => isEmptyElim e
    isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
        rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
        exact isClosed_empty
    isClosedEmbedding₁ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
        rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
        exact isClosed_empty
    contMDiff₀ := fun e => isEmptyElim e
    contMDiff₁ := fun e => isEmptyElim e
    disjoint_range := by simp [Set.range_eq_empty]
    range_union := Set.ext fun e => e.elim
    orientation₀ := fun e => isEmptyElim e
    orientation₁ := fun e => isEmptyElim e }

instance : IsEmpty emptyCobordism.W :=
  inferInstanceAs (IsEmpty Empty)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- The filling of the empty surface by the empty manifold. -/
def unitFilling : Filling S φ :=
  ofCobordism S φ
    { toCobordism := emptyCobordism
      charMap := ContinuousMap.const _ x
      charMap_basepoint₀ := fun e => isEmptyElim (α := SphereCobordism.emptySurface.M) e
      charMap_basepoint₁ := fun e => isEmptyElim (α := SphereCobordism.emptySurface.M) e }
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))

instance : IsEmpty (unitFilling S φ).surface.M :=
  inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)

instance : IsEmpty (unitFilling S φ).bare.W :=
  inferInstanceAs (IsEmpty Empty)

variable [RightRigidCategory C] [PivotalCategoryB C] {S φ} {D : k} {H : HQFT.{0} X x 2 k}

/-- **Closed values.**  A surgery HQFT sends a closed connected cobordism to the value of each
presentation of the cobordism with the empty graph, of which there is one. -/
theorem IsSurgeryHQFT.exists_value (hH : IsSurgeryHQFT S D φ H) (W : XCobordism.{0} X x 2)
    (h₀ : IsEmpty W.base₀.M) (h₁ : IsEmpty W.base₁.M) (hc : ConnectedSpace W.W) :
    Nonempty (SurgeryPresentation (ofCobordism S φ W h₀)) ∧
      ∀ (Q : SurgeryPresentation (ofCobordism S φ W h₀)) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        H.unitIso W.xBase₁ h₁ (H.τ W ((H.unitIso W.xBase₀ h₀).symm 1)) =
          Q.value D N R fun a => (hR a).mem := by
  obtain ⟨-, -, -, -, v, hspan, hpush, hunion, hclosed⟩ := hH
  set P₀ := unitFilling S φ
  have hP₀ : IsEmpty P₀.surface.M := inferInstance
  have : IsEmpty P₀.bare.base₁.M := hP₀
  have : IsEmpty P₀.bare.base₀.M := P₀.isEmpty₀
  -- the vector of the empty filling is one
  have hone : H.unitIso P₀.surface hP₀ (v P₀) = 1 := by
    have key : ∀ P : Filling S φ, H.unitIso P₀.surface hP₀ (v P₀) • v P = v P := by
      intro P
      let Ds : XManifold.DisjointUnion P.surface P₀.surface P.surface :=
        { i := id
          j := fun e => isEmptyElim e
          isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 2) P.surface.M ∞).isLocalDiffeomorph
          isLocalDiffeomorph_j := fun e => isEmptyElim e
          injective_i := Function.injective_id
          injective_j := fun e => isEmptyElim e
          isPreserving_i := ManifoldOrientation.isPreserving_id _
          isPreserving_j := fun e => isEmptyElim e
          isCompl_range := by
            rw [Set.range_id, Set.range_eq_empty]
            exact isCompl_top_bot
          basepoints := by simp [Set.eq_empty_of_isEmpty P₀.surface.basepoints]
          charMap_i := fun _ => rfl
          charMap_j := fun e => isEmptyElim e }
      have := P.isEmpty₀
      have := P₀.isEmpty₀
      have h₀' : IsEmpty P.bare.xBase₀.M := P.isEmpty₀
      have h₀'' : IsEmpty P₀.bare.xBase₀.M := P₀.isEmpty₀
      have h₁' : IsEmpty P₀.bare.xBase₁.M := hP₀
      let Db : XCobordism.DisjointUnion P.bare P₀.bare P.bare :=
        { i := id
          j := fun e => isEmptyElim e
          isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ (2 + 1)) P.bare.W ∞).isLocalDiffeomorph
          isLocalDiffeomorph_j := fun e => isEmptyElim e
          injective_i := Function.injective_id
          injective_j := fun e => isEmptyElim e
          isPreserving_i := ManifoldOrientation.isPreserving_id _
          isPreserving_j := fun e => isEmptyElim e
          isCompl_range := by
            rw [Set.range_id, Set.range_eq_empty]
            exact isCompl_top_bot
          charMap_i := fun _ => rfl
          charMap_j := fun e => isEmptyElim e
          base₀ :=
            { i := id
              j := fun e => isEmptyElim e
              isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 2) P.bare.xBase₀.M ∞).isLocalDiffeomorph
              isLocalDiffeomorph_j := fun e => isEmptyElim e
              injective_i := Function.injective_id
              injective_j := fun e => isEmptyElim e
              isPreserving_i := ManifoldOrientation.isPreserving_id _
              isPreserving_j := fun e => isEmptyElim e
              isCompl_range := by
                rw [Set.range_id, Set.range_eq_empty]
                exact isCompl_top_bot
              basepoints := by simp [Set.eq_empty_of_isEmpty P₀.bare.xBase₀.basepoints]
              charMap_i := fun _ => rfl
              charMap_j := fun e => isEmptyElim e }
          base₁ :=
            { i := id
              j := fun e => isEmptyElim e
              isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 2) P.bare.xBase₁.M ∞).isLocalDiffeomorph
              isLocalDiffeomorph_j := fun e => isEmptyElim e
              injective_i := Function.injective_id
              injective_j := fun e => isEmptyElim e
              isPreserving_i := ManifoldOrientation.isPreserving_id _
              isPreserving_j := fun e => isEmptyElim e
              isCompl_range := by
                rw [Set.range_id, Set.range_eq_empty]
                exact isCompl_top_bot
              basepoints := by simp [Set.eq_empty_of_isEmpty P₀.bare.xBase₁.basepoints]
              charMap_i := fun _ => rfl
              charMap_j := fun e => isEmptyElim e }
          incl₀_i := fun _ => rfl
          incl₀_j := fun e => isEmptyElim e
          incl₁_i := fun _ => rfl
          incl₁_j := fun e => isEmptyElim e }
      let F : P.GraphImage P id :=
        { index := id
          index_injective := Function.injective_id
          size_eq := fun _ => rfl
          perm_eq := fun _ => rfl
          coupon_eq := fun _ _ _ => rfl
          arc_eq := fun _ _ _ => rfl
          map_eq := fun _ _ _ => rfl
          arcTrack_eq := fun _ _ => rfl
          couponTrack_eq := fun _ _ => rfl
          colour_eq := fun _ => rfl
          hom_eq := fun c => ⟨rfl, rfl, by simp⟩ }
      let F' : P₀.GraphImage P (fun e => isEmptyElim e) :=
        { index := fun c => c.elim0
          index_injective := fun c => c.elim0
          size_eq := fun c => c.elim0
          perm_eq := fun a => a.1.elim0
          coupon_eq := fun c => c.elim0
          arc_eq := fun a => a.1.elim0
          map_eq := fun w => isEmptyElim w
          arcTrack_eq := fun a => a.1.elim0
          couponTrack_eq := fun c => c.elim0
          colour_eq := fun a => a.1.elim0
          hom_eq := fun c => c.elim0 }
      have hu := hunion P P₀ P Db Ds F F' (fun _ => rfl) (fun e => isEmptyElim e) (by
        have : IsEmpty (Fin P₀.graph.coupons) := ⟨fun c => c.elim0⟩
        rw [Set.range_id, Set.range_eq_empty]
        exact isCompl_top_bot)
      have hid := LinearMap.congr_fun
        (H.tensorIso_unit_right Ds hP₀ (XManifold.XHomeomorph.refl _) fun _ => rfl) (v P)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hid
      rw [hu, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul] at hid
      refine hid.trans ?_
      have hc := H.act_comp (XManifold.XHomeomorph.refl P.surface)
        (XManifold.XHomeomorph.refl P.surface) (XManifold.XHomeomorph.refl P.surface) fun _ => rfl
      have hv := LinearEquiv.congr_fun hc (v P)
      rw [LinearEquiv.trans_apply] at hv
      rw [LinearEquiv.symm_apply_eq]
      exact ((H.act _).injective hv.symm).symm
    by_contra hne
    have hzero : ∀ P, v P = 0 := fun P => by
      have := sub_eq_zero.2 (key P)
      rw [← one_smul k (v P), smul_smul, mul_one, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    have ht := hspan P₀.surface
    rw [Submodule.span_eq_bot.2 (by rintro _ ⟨P, e, rfl⟩; rw [hzero, map_zero])] at ht
    have h1 := (Submodule.mem_bot k).1
      (ht ▸ Submodule.mem_top : (H.unitIso P₀.surface hP₀).symm 1 ∈ (⊥ : Submodule k _))
    simpa using congrArg (H.unitIso P₀.surface hP₀) h1
  -- push the empty filling along `W`
  let P := ofCobordism S φ W h₀
  let W' := W.map (ContinuousMap.const X PUnit.unit) rfl
  have : IsEmpty W.xBase₀.M := h₀
  have : IsEmpty W'.xBase₀.M := h₀
  let f : P₀.surface.XHomeomorph W.xBase₀ := emptyHomeo _ _ hP₀ h₀
  have hb₁ : IsEmpty P₀.bare.xBase₁.M := hP₀
  have hb₀ : IsEmpty P₀.bare.xBase₀.M := P₀.isEmpty₀
  let g : XCobordism.Gluing P₀.bare W' P.bare (P₀.attachIso W f) :=
    { j₀ := fun e => isEmptyElim e
      j₁ := id
      isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
          rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
          exact isClosed_empty
      isClosedEmbedding₁ := Topology.IsClosedEmbedding.id
      contMDiff₀ := fun e => isEmptyElim e
      contMDiff₁ := contMDiff_id
      isPreserving₀ := fun e => isEmptyElim e
      isPreserving₁ := ManifoldOrientation.isPreserving_id _
      glue := fun m => isEmptyElim m
      range_inter := by rw [Set.range_eq_empty, Set.empty_inter, Set.range_eq_empty]
      range_union := Set.eq_univ_of_forall fun y => Or.inr ⟨y, rfl⟩
      base₀ := emptyHomeo _ _ hb₀ h₀
      base₁ := XManifold.XHomeomorph.refl _
      incl₀_comp := fun m => isEmptyElim m
      incl₁_comp := fun _ => rfl
      charMap₀ := fun e => isEmptyElim e
      charMap₁ := fun _ => rfl }
  have hP : IsEmpty P.surface.M := h₁
  let e : W.xBase₁.XHomeomorph P.surface :=
    { toDiffeomorph := Diffeomorph.refl (𝓡 2) W.xBase₁.M ∞
      isPreserving := ManifoldOrientation.isPreserving_id _
      image_basepoints := Set.image_id _
      charMap_comp := fun _ => rfl }
  let F : P₀.GraphImage P g.j₀ :=
    { index := fun c => c.elim0
      index_injective := fun c => c.elim0
      size_eq := fun c => c.elim0
      perm_eq := fun a => a.1.elim0
      coupon_eq := fun c => c.elim0
      arc_eq := fun a => a.1.elim0
      map_eq := fun w => isEmptyElim w
      arcTrack_eq := fun a => a.1.elim0
      couponTrack_eq := fun c => c.elim0
      colour_eq := fun a => a.1.elim0
      hom_eq := fun c => c.elim0 }
  have hv := hpush P₀ W P f g e F (fun _ => rfl)
    ⟨fun c => c.elim0, fun c => c.elim0⟩ (fun _ _ => rfl)
  obtain ⟨hne, hval⟩ := hclosed P hP hc
  refine ⟨hne, fun Q N R hR => ?_⟩
  rw [← hval Q N R hR, hv]
  have h0' : H.act f (v P₀) = (H.unitIso W.xBase₀ h₀).symm 1 := by
    rw [← hone, LinearEquiv.eq_symm_apply]
    exact unitIso_act H f hP₀ h₀ _
  rw [h0', unitIso_act H e h₁ hP]

end FieldTheoryResults.SurgeryHQFT

end
