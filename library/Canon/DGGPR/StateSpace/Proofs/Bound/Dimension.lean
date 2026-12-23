import Canon.DGGPR.Proofs
import Canon.DGGPR.StateSpace.Proofs.Bound.LowerSide
import Canon.DGGPR.StateSpace.Proofs.Bound.SlideBound

/-!
# The bound on the spaces of pointed surfaces

The space of the universal construction of a connected surface of genus `h` with a point of a
projective colour has at most the dimension of `Hom(𝟙, rowObj l ⊗ F^{⊗ h})`, with `l` the row of
the marks.  Fillings are pushed down through `h` compressions in fresh colours to a sphere, whose
vectors are told apart by balls with one coupon; there their values are forms of the coupon that
are invariant under the automorphisms of the fresh colours.

## Main results

* `FieldTheoryResults.DGGPR.exists_freshGenerators`: fresh colours whose duals are generators.
* `FieldTheoryResults.DGGPR.finrank_space_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory CategoryTheory.Limits MonoidalCategory Set RibbonGraphB BordismB
open _root_.DGGPR _root_.DGGPR.Spanning _root_.DGGPR.Universal Canon.SpinTQFT
open Lyubashenko.Contraction (lineObj)

noncomputable section

namespace FieldTheoryResults.DGGPR

universe v

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

omit [IsAlgClosed k] [MonoidalLinear k C] [BraidedCategory C] in
/-- Outside a finite set there are as many distinct colours as wanted whose duals are generators
and whose legs of the coend are epimorphisms. -/
theorem exists_freshGenerators (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) (n : ℕ)
    {s : Set C} (hs : s.Finite) :
    ∃ Gs : List C, Gs.Nodup ∧ Gs.length = n ∧ ∀ G ∈ Gs,
      G ∉ s ∧ IsGenerator (Gᘁ : C) ∧ Epi (TensorCat.toRightCoendLeg i G) := by
  obtain ⟨G₀, hG₀, -, -, hsplit⟩ := Lyubashenko.Bichrome.exists_generator hC hF
  have hgen₀ : IsGenerator G₀ := ⟨hG₀, hsplit⟩
  have hj : TensorCat.IsRightDualCoend F (TensorCat.toRightCoendLeg i) :=
    TensorCat.isRightDualCoend_toRightCoendLeg hF
  have hepi : ∀ G : C, IsGenerator G → Epi (TensorCat.toRightCoendLeg i G) := fun G hG =>
    ⟨fun {Z} u u' e => by
      obtain ⟨h, -, huniq⟩ := existsUnique_leg_comp_eq hC hj hG
        (TensorCat.toRightCoendLeg i G ≫ u) fun a => by
          rw [← Category.assoc, hj.1 a, Category.assoc]
      exact (huniq u rfl).trans (huniq u' e.symm).symm⟩
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := hC.1.monoidalPreadditiveB
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom (k := k)
  have hne : 𝟙 G₀ ≠ 0 := fun h0 => by
    obtain ⟨m, a, b, hab⟩ := hsplit (Projective.over (𝟙_ C)) inferInstance
    refine id_nonzero (𝟙_ C) ((cancel_epi (Projective.π (𝟙_ C))).1 ?_)
    rw [comp_zero, Category.comp_id, ← Category.id_comp (Projective.π (𝟙_ C)), ← hab,
      Finset.sum_eq_zero fun j _ => by rw [← Category.comp_id (a j), h0, comp_zero, zero_comp],
      zero_comp]
  have hdual : ∀ (X Y : C) (a : X ⟶ Y) (b : Y ⟶ X), a ≫ b = 𝟙 X →
      (bᘁ) ≫ (aᘁ) = 𝟙 (Xᘁ : C) := fun X Y a b h => by
    rw [← comp_rightAdjointMate, h, rightAdjointMate_id]
  have : Projective (ᘁG₀ : C) := TensorCat.projective_of_exactPairing_left G₀ (ᘁG₀)
    ⟨G₀ᘁ, ⟨inferInstance⟩⟩ fun Z => ⟨(ᘁZ : C), ⟨inferInstance⟩⟩
  have hprojDual : ∀ G : C, Projective G → Projective (Gᘁ : C) := fun G hG =>
    TensorCat.projective_of_exactPairing G (Gᘁ)
      ⟨(ᘁG : C), ⟨inferInstance⟩⟩ fun Z => ⟨(Zᘁ : C), ⟨inferInstance⟩⟩
  let B : C := G₀ ⊞ (ᘁG₀ : C)
  have : Projective B := inferInstance
  have hbig : ∀ m : ℕ, ∃ G : C, IsGenerator G ∧ IsGenerator (Gᘁ : C) ∧
      m ≤ Module.finrank k (G₀ ⟶ G) := fun m => by
    induction m with
    | zero =>
      let : HasRightDual (ᘁG₀ : C) := RightRigidCategory.rightDual _
      let e := TensorCat.rightDualOfLeftDualIso G₀
      refine ⟨B, hgen₀.of_retract inferInstance biprod.inl biprod.fst biprod.inl_fst,
        hgen₀.of_retract (hprojDual B inferInstance) (e.inv ≫ (biprod.snd : B ⟶ (ᘁG₀ : C))ᘁ)
          ((biprod.inr : (ᘁG₀ : C) ⟶ B)ᘁ ≫ e.hom) ?_, Nat.zero_le _⟩
      rw [Category.assoc, reassoc_of% hdual _ _ _ _ (biprod.inr_snd (X := G₀) (Y := (ᘁG₀ : C))),
        e.inv_hom_id]
    | succ m ih =>
      obtain ⟨G, hG, hGd, hm⟩ := ih
      have := hG.1
      refine ⟨G ⊞ B, hG.of_retract inferInstance biprod.inl biprod.fst biprod.inl_fst,
        hGd.of_retract (hprojDual _ inferInstance) _ _ (hdual _ _ _ _ biprod.inl_fst), ?_⟩
      let E : (G₀ ⟶ G) × (G₀ ⟶ B) →ₗ[k] (G₀ ⟶ G ⊞ B) :=
        { toFun := fun f => biprod.lift f.1 f.2
          map_add' := fun f g => by ext <;> simp
          map_smul' := fun c f => by ext <;> simp }
      have hE : Function.Injective E := fun f g h =>
        Prod.ext (by simpa [E] using congrArg (fun u : G₀ ⟶ G ⊞ B => u ≫ biprod.fst) h)
          (by simpa [E] using congrArg (fun u : G₀ ⟶ G ⊞ B => u ≫ biprod.snd) h)
      have := hfin G₀ (G ⊞ B)
      have := hfin G₀ G
      have := hfin G₀ B
      have hle := LinearMap.finrank_le_finrank_of_injective hE
      have : Nontrivial (G₀ ⟶ B) :=
        ⟨⟨biprod.inl, 0, fun h => hne (by rw [← biprod.inl_fst (X := G₀) (Y := (ᘁG₀ : C)), h,
          zero_comp])⟩⟩
      have hpos : 0 < Module.finrank k (G₀ ⟶ B) := Module.finrank_pos
      rw [Module.finrank_prod] at hle
      omega
  induction n with
  | zero => exact ⟨[], List.nodup_nil, rfl, fun G hG => absurd hG (List.not_mem_nil)⟩
  | succ n ih =>
    obtain ⟨Gs, hnd, hlen, hGs⟩ := ih
    obtain ⟨m, hm⟩ := ((hs.union Gs.finite_toSet).image fun G => Module.finrank k (G₀ ⟶ G)).bddAbove
    obtain ⟨G, hG, hGd, hGm⟩ := hbig (m + 1)
    have hnot : G ∉ s ∧ G ∉ Gs := not_or.1 fun h => by
      have := hm (mem_image_of_mem _ h)
      omega
    refine ⟨G :: Gs, List.nodup_cons.2 ⟨hnot.2, hnd⟩, by simp [hlen], fun G' hG' => ?_⟩
    rcases List.mem_cons.1 hG' with rfl | hG'
    exacts [⟨hnot.1, hGd, hepi G' hG⟩, hGs G' hG']

variable {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {w : F ⊗ F ⟶ 𝟙_ C} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Balls with one coupon tell the vectors of a sphere with a row apart.** -/
theorem eq_zero_of_evaluate_capBall (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (M : CGP.UnitBall.Model) {row : List (C × Bool)} (hrow : row ≠ [])
    (hP : ∃ a ∈ row, Projective a.1) {n : ℕ} (x : Fin n → (𝟙_ C ⟶ rowObj row))
    (y : Fin n → (rowObj row ⟶ 𝟙_ C))
    (hrel : IsCutRelation Z
      (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
      (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D)
    (v : Space (value (L := cobordismLaws C) hZ.congr) ⟨rowSphere row⟩)
    (h : ∀ j, Space.evaluate (Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _)
      (capBall M row hrow (y j)) (isAdmissible_capBall M row hrow (y j))) v = 0) : v = 0 := by
  let τ := value (L := cobordismLaws C) hZ.congr
  have hmul : ∀ f g : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C)),
      τ (f ≫ g) = τ f * τ g := fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hZ.mul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)
  -- the identity cylinder and its cuts
  obtain ⟨l, ⟨T⟩⟩ := exists_markTubes (rowSphere row)
  let I : DecoratedCobordism (rowSphere row) (rowSphere row) :=
    ⟨BordismB.cylinder (rowSphere row).surface, T.graph, 0⟩
  have hI : I.IsAdmissible := fun z hz =>
    absurd hz (CGP.not_disjoint_connectedComponent_inEnd (Diffeomorph.refl _ _ _)
      (fun p => twoSphere.orientation.preservesAt_id p) z)
  have hcyl : I.IsMappingCylinder (SurfaceIso.refl (rowSphere row)).toDiffeomorph :=
    ⟨BordismB.cylinderDiffeomorph twoSphere, CGP.isCylinderMap_cylinder twoSphere,
      T.figure_graph, rfl⟩
  let N := fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) =>
    Cob.glue (⟨capBall M row hrow q.1, isAdmissible_capBall M row hrow q.1⟩ :
      {A // DecoratedCobordism.IsAdmissible A})
      ⟨cupBall M row hrow q.2, isAdmissible_cupBall M row hrow hP q.2⟩
  have key : ∀ (a : 𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨rowSphere row⟩)
      (b : ⟨rowSphere row⟩ ⟶ 𝟙_ (Cob (cobordismLaws C))),
      τ (a ≫ b) = ∑ j, D * (τ (a ≫ Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _)
          (capBall M row hrow (y j)) (isAdmissible_capBall M row hrow (y j))) *
        τ (Cob.homMk (S := 𝟙_ _) (T := ⟨rowSphere row⟩)
          (cupBall M row hrow (x j)) (isAdmissible_cupBall M row hrow hP (x j)) ≫ b)) := by
    intro a b
    obtain ⟨Wa, hWa, rfl⟩ := Cob.exists_homMk a
    obtain ⟨Wb, hWb, rfl⟩ := Cob.exists_homMk b
    let X := Cob.glue (⟨Wa, hWa⟩ : {A // DecoratedCobordism.IsAdmissible A})
      (Cob.glue ⟨I, hI⟩ ⟨Wb, hWb⟩)
    let X' := fun q => Cob.glue (⟨Wa, hWa⟩ : {A // DecoratedCobordism.IsAdmissible A})
      (Cob.glue (N q) ⟨Wb, hWb⟩)
    obtain ⟨c, hc⟩ :=
      DecoratedCobordism.IsSphereCut.glue_left (Cob.isGluing_glue ⟨I, hI⟩ ⟨Wb, hWb⟩)
    obtain ⟨d, hd⟩ := DecoratedCobordism.IsSphereCut.glue_right
      (Cob.isGluing_glue ⟨Wa, hWa⟩ (Cob.glue ⟨I, hI⟩ ⟨Wb, hWb⟩))
    have hX : ∀ q, ∃ (E : (X' q).1.toBordismB.carrier → X.1.toBordismB.carrier)
        (ψ₁ ψ₂ : ℝ × ℝ × ℝ → (X' q).1.toBordismB.carrier),
          X.1.IsSphereCut (X' q).1 E ψ₁ ψ₂ (capFigure row hrow q.1) (cupFigure row hrow q.2) ∧
            ∀ p ∈ cutShell, E (ψ₁ p) = d (c (eCut M false (spaceChart M false p))) := fun q => by
      obtain ⟨e, φ₁, φ₂, hcut, hι⟩ := exists_isSphereCut_of_isGluing M row hrow T.figure_graph
        q.1 q.2 (Cob.isGluing_glue ⟨_, isAdmissible_capBall M row hrow q.1⟩
          ⟨_, isAdmissible_cupBall M row hrow hP q.2⟩)
      obtain ⟨a₁, E₁, h₁, hE₁⟩ := hc hcut (Cob.isGluing_glue (N q) ⟨Wb, hWb⟩)
      obtain ⟨a₂, E₂, h₂, hE₂⟩ :=
        hd h₁ (Cob.isGluing_glue ⟨Wa, hWa⟩ (Cob.glue (N q) ⟨Wb, hWb⟩))
      refine ⟨E₂, _, _, h₂, fun p hp => ?_⟩
      simp only [Function.comp_apply]
      rw [hE₂, hE₁, hι p hp]
    have hone : 𝟙 (⟨rowSphere row⟩ : Cob (cobordismLaws C)) = Cob.homMk I hI :=
      (Cob.ofIso_refl _).symm.trans (Cob.ofIso_eq_homMk (L := cobordismLaws C)
        (S := ⟨rowSphere row⟩) (T := ⟨rowSphere row⟩) (SurfaceIso.refl _) hI hcyl)
    calc τ (Cob.homMk Wa hWa ≫ Cob.homMk Wb hWb)
        = τ (Cob.homMk Wa hWa ≫ Cob.homMk I hI ≫ Cob.homMk Wb hWb) := by
          exact congrArg (fun m => τ (Cob.homMk Wa hWa ≫ m))
            ((Category.id_comp _).symm.trans (congrArg (· ≫ Cob.homMk Wb hWb) hone))
      _ = ∑ j, D * Z (X' (y j, x j)).1 :=
          hrel X.1 X.2 _ (fun q => (X' q).1) (fun q => (X' q).2) hX
      _ = _ := Finset.sum_congr rfl fun j _ => congrArg (D * ·) <| by
          refine Eq.trans (show _ = τ (Cob.homMk Wa hWa ≫ (Cob.homMk (S := ⟨rowSphere row⟩)
              (T := 𝟙_ _) (capBall M row hrow (y j)) (isAdmissible_capBall M row hrow (y j)) ≫
              Cob.homMk (S := 𝟙_ _) (T := ⟨rowSphere row⟩) (cupBall M row hrow (x j))
                (isAdmissible_cupBall M row hrow hP (x j))) ≫ Cob.homMk Wb hWb) from rfl) ?_
          rw [← hmul]
          simp only [Category.assoc]
  refine Space.ext_evaluate fun b => ?_
  have hb : Space.evaluate (τ := τ) b = ∑ j, (D * τ (Cob.homMk (S := 𝟙_ _)
      (T := ⟨rowSphere row⟩) (cupBall M row hrow (x j))
        (isAdmissible_cupBall M row hrow hP (x j)) ≫ b)) •
      Space.evaluate (Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _)
        (capBall M row hrow (y j)) (isAdmissible_capBall M row hrow (y j))) :=
    Space.hom_ext fun a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Space.evaluate_vector, smul_eq_mul,
        key a b]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [hb, map_zero]
  simp [h]

variable (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  (hw : TensorCat.IsLeftCoendPairing F i w) (hnd : TensorCat.IsNondegeneratePairing w)
  (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε)
  {θF : F ≅ F} (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ)
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = dp * dm)
  (hZ : IsInvariantExtension θ hF Λ t D dm Z)

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **The bound at genus zero.** Fillings of a connected surface without first cohomology, marked
by pairs of fresh colours beside a row, span no more than the invariants of the row beside as many
copies of the coend. -/
theorem finrank_span_le_of_betti_eq_zero {S : DecoratedSurface C}
    (hS : ConnectedSpace S.surface.carrier) (hb : betti S = 0) {Gs : List C} (hGs : Gs.Nodup)
    (hgen : ∀ G ∈ Gs, IsGenerator (Gᘁ : C)) {l : List (C × Bool)} (hl : ∀ a ∈ l, a.1 ∉ Gs)
    (hP : ∃ a ∈ l, Projective a.1) (hFG : F ∉ Gs)
    (hperm : (marksRow S).Perm (pairsRow Gs ++ l)) {ι : Type*} [Finite ι]
    (W : ι → DecoratedCobordism DecoratedSurface.empty S) (hW : ∀ j, (W j).IsAdmissible)
    (hWG : ∀ j, AvoidsAtCoupons {c | c ∈ Gs} (W j)) :
    Module.finrank k (Submodule.span k (Set.range fun j =>
        Space.vector (value (L := cobordismLaws C) hZ.congr)
          (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)))) ≤
      Module.finrank k (𝟙_ C ⟶ rowObj l ⊗ BraidRep.tensorPow F Gs.length) := by
  classical
  let τ := value (L := cobordismLaws C) hZ.congr
  -- the surface is a sphere with a row
  have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    Module.finrank_zero_iff.1 hb
  have := S.finite_marks.to_subtype
  obtain ⟨n₀, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥S.marks
  let row : List (C × Bool) := List.ofFn fun j => ((e.symm j).1.colour, (e.symm j).1.positive)
  have hrowS : row.Perm (pairsRow Gs ++ l) := by
    refine List.Perm.trans ?_ hperm
    refine ((marksRow_perm (ms := List.ofFn fun j => (e.symm j).1)
      (List.nodup_ofFn.2 fun a b h => e.symm.injective (Subtype.ext h)) fun p => ?_).trans
        (List.Perm.of_eq (List.map_ofFn ..))).symm
    rw [List.mem_ofFn']
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e.symm j).2, fun hp => ⟨e ⟨p, hp⟩, by simp⟩⟩
  let g : Fin row.length ≃ S.marks := (finCongr List.length_ofFn).trans e.symm
  have hget : ∀ j, row.get j = ((g j).1.colour, (g j).1.positive) := fun j => by
    simp [row, g, List.get_eq_getElem]
    exact ⟨rfl, rfl⟩
  obtain ⟨φ, hφ, hφq⟩ := exists_diffeomorph_sphere_vectors_of_subsingleton S.surface
    (p := fun j => (⟨(g j).1.pt, (g j).1.vec⟩ : TangentBundle (𝓡 2) S.surface.carrier))
    (q := fun j => ⟨(rowPoint row j).pt, (rowPoint row j).vec⟩)
    (fun a b h => g.injective (Subtype.ext (S.injOn_pt (g a).2 (g b).2 h)))
    (injective_rowPoint_pt row) (fun j => (g j).1.vec_ne_zero)
    fun j => (rowPoint row j).vec_ne_zero
  have hmap : ∀ j, MarkedPoint.map φ (g j).1 = rowPoint row j := fun j =>
    MarkedPoint.ext_of (congrArg Bundle.TotalSpace.proj (hφq j)).symm
      (congrArg Prod.snd (hget j)).symm (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hφq j)).2).symm
      (congrArg Prod.fst (hget j)).symm
  let iso : SurfaceIso S (rowSphere row) :=
    { toDiffeomorph := φ
      preserves := hφ
      image_marks := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨g.symm ⟨p, hp⟩, by rw [← hmap, g.apply_symm_apply]; rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact ⟨_, (g j).2, hmap j⟩
      comap_lagrangian := by
        have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
            (rowSphere row).surface.carrier ℝ 1) :=
          AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
        exact Subsingleton.elim _ _ }
  let cyl := Cob.cylinder (cobordismLaws C) iso
  have hcyl : cyl.1.graph.figure.2 = ∅ := by
    obtain ⟨ψ, -, hfig, -⟩ := Cob.isMappingCylinder_cylinder (L := cobordismLaws C) iso
    exact congrArg Prod.snd hfig
  let W' := fun j =>
    Cob.glue (⟨W j, hW j⟩ : {A // DecoratedCobordism.IsAdmissible A}) cyl
  have hWG' : ∀ j, AvoidsAtCoupons {c | c ∈ Gs} (W' j).1 := fun j =>
    (hWG j).glue hcyl (Cob.isGluing_glue ⟨W j, hW j⟩ cyl)
  -- the coupons that tell the vectors apart
  obtain ⟨a₀, ha₀, ha₀P⟩ := hP
  have hProw : ∃ a ∈ row, Projective a.1 :=
    ⟨a₀, hrowS.mem_iff.2 (List.mem_append.2 (.inr ha₀)), ha₀P⟩
  have hrow : row ≠ [] := List.ne_nil_of_mem hProw.choose_spec.1
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  have ht0 := normalised_ne_zero hu hd hN
  obtain ⟨n, x, y, hxy⟩ := exists_row_dualFamily hC h1 hu ht ht0 row hProw
  have hrel := SphereSum.isCutRelation_of_models hZ.congr hZ.mul
    (F₁ := fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
    (F₂ := fun q => cupFigure row hrow q.2) (sel := fun j => (y j, x j)) (c := fun _ => D)
    (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
      SphereSum.eq_sum_of_selfFigureCuts hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht
        hN hZ row hProw hrow x y hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
    (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
      SphereSum.eq_sum_of_separatingCuts hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
        row hProw hrow x y hxy X X' hX hX' hXc ι e φ φ' hcut hι hcomp)
  let E : Space τ (⟨S⟩ : Cob (cobordismLaws C)) →ₗ[k] Fin n → k :=
    (LinearMap.pi fun j => Space.evaluate (Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _)
      (capBall M row hrow (y j)) (isAdmissible_capBall M row hrow (y j)))) ∘ₗ
        (Space.mapEquiv (Cob.isoMk (S := ⟨S⟩) (T := ⟨rowSphere row⟩) iso)).toLinearMap
  have hE : Function.Injective E := (injective_iff_map_eq_zero E).2 fun v hv =>
    (LinearEquiv.map_eq_zero_iff _).1
      (eq_zero_of_evaluate_capBall hZ M hrow hProw x y hrel _ fun j => congrFun hv j)
  have hEW : ∀ j q, E (Space.vector τ (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j))) q =
      value hZ.congr (Cob.homMk (L := cobordismLaws C) (S := 𝟙_ _) (T := ⟨rowSphere row⟩)
          (W' j).1 (W' j).2 ≫
        Cob.homMk (S := ⟨rowSphere row⟩) (T := 𝟙_ _) (capBall M row hrow (y q))
          (isAdmissible_capBall M row hrow (y q))) := fun j q => by
    simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.pi_apply,
      Space.mapEquiv_apply, Space.map_vector, Space.evaluate_vector]
    rfl
  let span := Submodule.span k (Set.range fun j =>
    Space.vector τ (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)))
  show Module.finrank k span ≤ _
  have := FiniteDimensional.span_of_finite k (finite_range fun j =>
    Space.vector τ (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)))
  rw [(Submodule.equivMapOfInjective E hE span).finrank_eq]
  obtain ⟨σ, -⟩ := exists_iso_of_perm (s := (row : List (Canon.TangleEnd C))) hrowS
  cases Gs with
  | nil =>
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fin_fun, ← Module.finrank_eq_card_basis x |>.trans (Fintype.card_fin n)]
    exact (Linear.homCongr k (Iso.refl (𝟙_ C))
      (rowIso row ≪≫ σ ≪≫ (rowIso l).symm ≪≫ (ρ_ (rowObj l)).symm)).finrank_eq
  | cons G Gs =>
    have hf : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => by
      obtain ⟨A, hA⟩ := hC.2.abelian
      subst hA
      have := hC.2
      exact TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
    have := hf (rowObj row) (𝟙_ C)
    let K : Submodule k (Module.Dual k (rowObj row ⟶ 𝟙_ C)) :=
      { carrier := {φ | ∀ e : ∀ c : C, c ≅ c, (∀ c ∉ G :: Gs, e c = Iso.refl c) →
          ∀ f, φ ((rowEndsMap e row).inv ≫ f) = φ f}
        zero_mem' := fun _ _ _ => rfl
        add_mem' := fun ha hb e he f => congrArg₂ (· + ·) (ha e he f) (hb e he f)
        smul_mem' := fun a _ ha e he f => congrArg (a * ·) (ha e he f) }
    let R : Module.Dual k (rowObj row ⟶ 𝟙_ C) →ₗ[k] Fin n → k :=
      LinearMap.pi fun j => Module.Dual.eval k _ (y j)
    refine (Submodule.finrank_mono (t := K.map R) ?_).trans ((Submodule.finrank_map_le R K).trans
      (finrank_invariantForms_le hC h1 hu hF hnd ht ht0 hGs hgen hl hFG hrowS hProw K
        fun φ hφ => hφ))
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨φ', hφ', hinv⟩ := exists_linearMap_value_capBall hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm
      hd hD ht hZ M hrow hProw (W' j).1 (W' j).2 (hWG' j) hFG
      ⟨(G, true), hrowS.mem_iff.2 List.mem_cons_self, List.mem_cons_self⟩
    exact ⟨φ', hinv, funext fun q => ((hEW j q).trans (hφ' (y q))).symm⟩

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- Fillings of a connected surface marked by pairs of fresh colours beside a row span no more
than the invariants of the row beside a copy of the coend for each pair and each handle. -/
theorem finrank_span_le {l : List (C × Bool)} (hP : ∃ a ∈ l, Projective a.1) :
    ∀ (todo : List C) {used : List C} {S : DecoratedSurface C},
      ConnectedSpace S.surface.carrier → betti S = 2 * todo.length →
      (todo ++ used).Nodup →
      (∀ G ∈ todo ++ used, IsGenerator (Gᘁ : C) ∧ Epi (TensorCat.toRightCoendLeg i G)) →
      (∀ a ∈ l, a.1 ∉ todo ++ used) → F ∉ todo ++ used →
      (marksRow S).Perm (pairsRow used ++ l) →
      ∀ {ι : Type} [Finite ι] (W : ι → DecoratedCobordism DecoratedSurface.empty S)
        (hW : ∀ j, (W j).IsAdmissible),
      (∀ j, AvoidsAtCoupons {c | c ∈ todo ++ used} (W j)) →
      Module.finrank k (Submodule.span k (Set.range fun j =>
          Space.vector (value (L := cobordismLaws C) hZ.congr)
            (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)))) ≤
        Module.finrank k (𝟙_ C ⟶ rowObj l ⊗ BraidRep.tensorPow F (todo.length + used.length))
  | [], used, S, hS, hb, hnd', hG, hl, hFG, hperm, ι, _, W, hW, hWG => by
    rw [List.length_nil, Nat.zero_add]
    exact finrank_span_le_of_betti_eq_zero hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht
      hN hZ hS hb hnd' (fun G hG' => (hG G hG').1) hl hP hFG hperm W hW hWG
  | G :: todo, used, S, hS, hb, hnd', hG, hl, hFG, hperm, ι, _, W, hW, hWG => by
    have hsame : (G :: todo ++ used).Perm (todo ++ G :: used) := List.perm_middle.symm
    obtain ⟨a₀, ha₀, ha₀P⟩ := hP
    obtain ⟨R, W', hW', hR, hbR, hpermR, hav, hle⟩ := exists_pushedFillings hC h1 hθ hu hm hε hθF
      hΛ hΛi hdp hdm hd hD ht hZ (hG G List.mem_cons_self).2 hS
      ⟨a₀, hperm.mem_iff.2 (List.mem_append.2 (.inr ha₀)), ha₀P⟩
      (show betti S = 2 * todo.length + 2 by rw [hb, List.length_cons]; omega) W hW
    refine hle.trans ((finrank_span_le ⟨a₀, ha₀, ha₀P⟩ todo (used := G :: used) hR hbR
      (hsame.nodup_iff.1 hnd') (fun G' hG' => hG G' (hsame.mem_iff.2 hG'))
      (fun a ha h => hl a ha (hsame.mem_iff.2 h)) (fun h => hFG (hsame.mem_iff.2 h))
      (hpermR.trans ((hperm.cons _).cons _)) W' hW' fun j => hav _ j ?_).trans (le_of_eq ?_))
    · rw [show {c | c ∈ todo ++ G :: used} = {c | c ∈ G :: todo ++ used} from
        Set.ext fun c => hsame.mem_iff.symm]
      exact hWG j
    · rw [List.length_cons, List.length_cons, Nat.add_comm todo.length 1,
        Nat.add_comm used.length 1,
        Nat.add_left_comm, Nat.add_assoc]

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **The bound on the space of a pointed surface.** The space of a connected surface of first
Betti number `2 h` with a projective point has no more dimensions than the invariants of the row
of its marks beside `F^{⊗ h}`. -/
theorem finrank_space_le {S : DecoratedSurface C} (hS : ConnectedSpace S.surface.carrier) {h : ℕ}
    (hb : betti S = 2 * h) {l : List (C × Bool)} (hperm : (marksRow S).Perm l)
    (hP : ∃ a ∈ l, Projective a.1) :
    Module.finrank k (Space (value (L := cobordismLaws C) hZ.congr) (⟨S⟩ : Cob (cobordismLaws C))) ≤
      Module.finrank k (𝟙_ C ⟶ rowObj l ⊗ BraidRep.tensorPow F h) := by
  let τ := value (L := cobordismLaws C) hZ.congr
  by_cases hfin : FiniteDimensional k (Space τ (⟨S⟩ : Cob (cobordismLaws C)))
  swap
  · rw [Module.finrank_of_not_finite hfin]
    exact Nat.zero_le _
  obtain ⟨b, hb', hspan, hli⟩ := exists_linearIndependent k
    (Set.range (Space.vector τ (X := (⟨S⟩ : Cob (cobordismLaws C)))))
  have := hli.setFinite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  choose f hf using fun v : b => hb' v.2
  choose W hW hWf using fun v : Fin n => Cob.exists_homMk (f (e.symm v))
  have hcol := (Set.finite_iUnion fun v : Fin n => finite_colours (W v)).union
    ((l.map Prod.fst).finite_toSet.union (Set.finite_singleton F))
  obtain ⟨Gs, hGs, hlen, hfresh⟩ := exists_freshGenerators hC h1 hF h hcol
  have hspan' : Submodule.span k (Set.range fun v : Fin n =>
      Space.vector τ (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W v) (hW v))) = ⊤ := by
    have hv : (fun v : Fin n => Space.vector τ (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W v) (hW v))) =
        Subtype.val ∘ e.symm :=
      funext fun v => (congrArg (Space.vector τ) (hWf v)).trans (hf (e.symm v))
    rw [hv, e.symm.surjective.range_comp, Subtype.range_coe, hspan]
    exact Canon.universalSpace.span_vector
  rw [← finrank_top, ← hspan']
  refine (finrank_span_le hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ hP Gs
    (used := []) hS (hlen ▸ hb) (by simpa using hGs)
    (fun G hG => (hfresh G (by simpa using hG)).2) (fun a ha hG => ?_) (fun hG => ?_)
    (hperm.trans (List.Perm.of_eq (List.nil_append l).symm)) W hW fun v => ?_).trans
      (le_of_eq (by rw [List.length_nil, Nat.add_zero, hlen]))
  · exact (hfresh a.1 (by simpa using hG)).1
      (.inr (.inl (List.mem_map.2 ⟨a, ha, rfl⟩)))
  · exact (hfresh F (by simpa using hG)).1 (.inr (.inr rfl))
  · exact fun z hz _ _ _ hc => (hfresh _ (by simpa using hc)).1
      (.inl (Set.mem_iUnion.2 ⟨v, z, hz, rfl⟩))

end FieldTheoryResults.DGGPR
