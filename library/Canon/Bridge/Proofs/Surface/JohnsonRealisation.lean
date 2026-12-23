/-
Automorphisms fixing the boundary word are realised modulo the term `2` by diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.BorderedFamily
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Bridge.Proofs.Surface.DiscFixingRealisation
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupTheory.SurfaceRelatorRigidity
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscFilling
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Realising automorphisms of the group of a surface with one boundary circle

Let `S` be a compact oriented surface of genus `g` with one boundary circle and a base point on
it.  An automorphism of its free fundamental group that is a product of commutators of
automorphisms fixing the boundary word descends to the capped surface, where it is induced by a
diffeomorphism fixed on the disc; the restriction of that diffeomorphism induces the automorphism
modulo the term `2` of the lower central series, by the rigidity of the relator.

## Main results

* `Surface.exists_boundaryWordBasis`: the free group and the realisation.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval commutatorElement

noncomputable section

namespace Surface

open FundamentalGroup

section Transport

variable {X : Type*} [TopologicalSpace X]

/-- A map that fixes a path pointwise commutes with the change of base point along it. -/
private theorem mapOfEq_equivOfPath (f : C(X, X)) {x y : X} (r : Path x y)
    (hr : ∀ t, f (r t) = r t) (hx : f x = x) (hy : f y = y) (a : FundamentalGroup X x) :
    mapOfEq f hy (fundamentalGroupMulEquivOfPath r a) =
      fundamentalGroupMulEquivOfPath r (mapOfEq f hx a) := by
  induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
  rw [mapOfEq_apply, mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (r.symm.trans (α.trans r))).map f).cast hy.symm hy.symm =
    (Path.Homotopic.Quotient.mk r).symm.trans
      ((((Path.Homotopic.Quotient.mk α).map f).cast hx.symm hx.symm).trans
        (Path.Homotopic.Quotient.mk r))
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg _ (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> simp [hr]

end Transport

section Descent

variable {g : ℕ}

/-- The automorphisms fixing the relator, on the quotient by its normal closure. -/
private def descend :
    MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) →*
      MulAut (FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) where
  toFun a := QuotientGroup.congr _ _ a.1 (by
    rw [Subgroup.map_normalClosure _ _ a.1.surjective, image_singleton]
    exact congrArg (fun z => Subgroup.normalClosure {z}) a.2)
  map_one' := MulEquiv.ext fun z => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    rfl
  map_mul' a b := MulEquiv.ext fun z => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    rfl

end Descent

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}

/-- **Realisation.** The group of a surface of genus `g` with one boundary circle, based at a
point of the circle, is free with the boundary loop as the relator, and the products of
commutators of automorphisms fixing the relator are induced modulo the term `2` of the lower
central series by diffeomorphisms that fix the boundary. -/
theorem exists_boundaryWordBasis (hg : 1 ≤ g) (hS : IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (c : C(Circle, S)) (hc : c 1 = x₀),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
      E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
        surfaceRelator g ∧
      ∀ α ∈ ⁅MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g),
          MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)⁆,
        ∃ f : diffeoGroup o (∅ : Set S), ∀ z,
          (E (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) z) :
            FreeGroup (Fin g ⊕ Fin g) ⧸
              (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) = α (E z) := by
  classical
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  let G := Canon.HandlebodyProfile.Surface g
  obtain ⟨y⟩ : Nonempty G := inferInstance
  obtain ⟨ι, e, hι, hιi, hιd, hιo, he, hpair, hrange, hbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ : Fin 1 => y)
      (Function.injective_of_subsingleton _) (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ y⟩
  let κ : QuantumRep.Capping S G 1 := ⟨ι, e, hι, hιi, hιd, fun i => (he i).1, fun i => (he i).2.1,
    fun i => (he i).2.2.1, hpair, hrange, hbd⟩
  -- the disc, turned so that the base point is at the beginning of its circle
  obtain ⟨z₀, hz₀, hz₀x⟩ : ∃ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, e 0 z = ι x₀ := by
    have h : ι x₀ ∈ ι '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hx₀
    rw [hbd, mem_iUnion] at h
    obtain ⟨i, z, hz, hzx⟩ := h
    exact ⟨z, hz, Subsingleton.elim i 0 ▸ hzx⟩
  let θ₀ : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm z₀,
    mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 hz₀)⟩
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans (rotation θ₀)).trans
      Complex.orthonormalBasisOneI.repr
  have hone : circlePlane 1 = Complex.orthonormalBasisOneI.repr (1 : ℂ) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [circlePlane]
  have hR : R (circlePlane 1) = z₀ := by
    rw [hone]
    change Complex.orthonormalBasisOneI.repr (rotation θ₀
      (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr 1))) = z₀
    rw [LinearIsometryEquiv.symm_apply_apply, rotation_apply, mul_one]
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z₀
  let D : EuclideanSpace ℝ (Fin 2) → G := e 0 ∘ R
  have hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D :=
    (he 0).1.comp R.toContinuousLinearEquiv.contDiff.contMDiff
  have hDi : Injective D := (he 0).2.1.comp R.injective
  have hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z) := fun z => by
    have hd : HasMFDerivAt (𝓡 2) (𝓡 2) R z
        (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      R.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    rw [mfderiv_comp z ((he 0).1.mdifferentiableAt (by simp)) hd.mdifferentiableAt, hd.mfderiv]
    exact ((he 0).2.2.1 _).comp R.toContinuousLinearEquiv.bijective
  have hball : D '' ball 0 1 = e 0 '' ball 0 1 := by
    rw [show D '' ball 0 1 = e 0 '' (R '' ball 0 1) from image_comp _ _ _,
      LinearIsometryEquiv.image_ball, map_zero]
  have hrange' : range ι = (D '' ball 0 1)ᶜ := by
    rw [hrange, hball, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]
  have hemb : IsOpenEmbedding D := .of_continuous_injective_isOpenMap hDs.continuous hDi
    (Manifold.isOpenMap_of_bijective_mfderiv (hDs.of_le (by simp)) hDd)
  -- the boundary circle
  have hcirc : ∀ z, ∃ b ∈ (𝓡∂ 2).boundary S, ι b = D (circlePlane z) := fun z => by
    have h : D (circlePlane z) ∈ ⋃ i, e i '' sphere 0 1 :=
      mem_iUnion.2 ⟨0, R (circlePlane z), by simp [norm_circlePlane], rfl⟩
    rw [← hbd] at h
    exact h
  choose b hb hιb using hcirc
  have hbc : Continuous b := by
    rw [(κ.isClosedEmbedding_map).isInducing.continuous_iff, show ι ∘ b = D ∘ circlePlane from
      funext hιb]
    exact hDs.continuous.comp continuous_circlePlane
  let c : C(Circle, S) := ⟨b, hbc⟩
  have hc1 : c 1 = x₀ := hιi ((hιb 1).trans (by simp [D, hR, hz₀x]))
  subst hc1
  have hci : Injective c := fun u v huv =>
    injective_circlePlane (hDi ((hιb u).symm.trans ((congrArg ι huv).trans (hιb v))))
  obtain ⟨E, hE⟩ := hS.exists_mulEquiv_circleClass c hci fun z => by
    have h := hb z
    rwa [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at h
  have hcb : range c = (𝓡∂ 2).boundary S := by
    refine Subset.antisymm (range_subset_iff.2 hb) fun y hy => ?_
    have h : ι y ∈ ι '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hy
    rw [hbd, mem_iUnion] at h
    obtain ⟨i, z, hz, hzy⟩ := h
    obtain ⟨w, hw⟩ : R.symm z ∈ range circlePlane := by
      rw [range_circlePlane]
      simpa using hz
    refine ⟨w, hιi ((hιb w).trans ?_)⟩
    rw [← hzy, Subsingleton.elim i 0, hw]
    simp [D]
  refine ⟨E, c, rfl, hci, hcb, hE, fun α hα => ?_⟩
  -- the map to the closed surface and its kernel
  let q : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup G (ι (c 1)) :=
    (FundamentalGroup.map (⟨ι, hι.continuous⟩ : C(S, G)) (c 1)).comp E.symm.toMonoidHom
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc D hemb
    (⟨ι, hι.continuous⟩ : C(S, G)) κ.isClosedEmbedding_map.isEmbedding hrange' c hιb
    (circleLoop c) fun _ => rfl
  have hqζ : q (surfaceRelator g) = 1 := by
    rw [← hE]
    change FundamentalGroup.map _ _ (E.symm (E _)) = 1
    rw [MulEquiv.symm_apply_apply]
    exact hkill
  let π := QuotientGroup.mk' (Subgroup.normalClosure {surfaceRelator g})
  obtain ⟨Ψ, hΨ, -⟩ := hfill (π.comp E.toMonoidHom) ((QuotientGroup.eq_one_iff _).2 (by
    change E (circleClass c) ∈ _
    rw [hE]
    exact Subgroup.subset_normalClosure rfl))
  let q' : FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g} →*
      FundamentalGroup G (ι (c 1)) :=
    QuotientGroup.lift _ q (Subgroup.normalClosure_le_normal (by simpa using hqζ))
  have hleft : ∀ z, Ψ (q z) = π z := fun z => by
    have h := DFunLike.congr_fun hΨ (E.symm z)
    simpa [q] using h
  have hright : ∀ a, q' (Ψ a) = a := by
    obtain ⟨Φ, -, huniq⟩ := hfill (FundamentalGroup.map (⟨ι, hι.continuous⟩ : C(S, G)) (c 1))
      hkill
    have h1 := huniq (q'.comp Ψ) (by
      refine MonoidHom.ext fun z => ?_
      have h := hleft (E z)
      simp only [q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] at h ⊢
      rw [h]
      simp [q', π, q])
    have h2 := huniq (MonoidHom.id _) (MonoidHom.id_comp _)
    exact fun a => DFunLike.congr_fun (h1.trans h2.symm) a
  let P : FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g} ≃*
      FundamentalGroup G (ι (c 1)) :=
    { q' with
      invFun := Ψ
      left_inv := fun w => by
        obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective w
        exact hleft z
      right_inv := hright }
  -- the radius from the base point to the centre
  let r : Path (ι (c 1)) (D 0) :=
    { toFun := fun t => D ((1 - (t : ℝ)) • circlePlane 1)
      continuous_toFun := by have := hDs.continuous; fun_prop
      source' := by simp [c, hιb]
      target' := by simp }
  let φ : MulAut (FundamentalGroup G (D 0)) :=
    ((MulAut.congr (P.trans (fundamentalGroupMulEquivOfPath r))).toMonoidHom.comp descend)
      ⟨α, Subgroup.commutator_le_self _ hα⟩
  have hφ : φ ∈ commutator (MulAut (FundamentalGroup G (D 0))) := by
    set K := MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)
    have h : (⟨α, Subgroup.commutator_le_self _ hα⟩ : K) ∈ commutator K := by
      rw [← K.map_subtype_commutator, Subgroup.mem_map] at hα
      obtain ⟨a, ha, hav⟩ := hα
      rwa [show a = ⟨α, _⟩ from Subtype.ext hav] at ha
    let ψ : K →* MulAut (FundamentalGroup G (D 0)) :=
      (MulAut.congr (P.trans (fundamentalGroupMulEquivOfPath r))).toMonoidHom.comp descend
    have hle : (commutator K).map ψ ≤ commutator _ := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hle (Subgroup.mem_map_of_mem ψ h)
  obtain ⟨F₀, hF₀, V, hV, hVd, hFV₀, h0, hF⟩ :=
    (isOfType_of_homeomorph_standard
      (nonempty_homeomorph_closedModel_standard g).some).exists_diffeoGroup_eqOn_disc_map_eq
      (QuantumRep.closedModelOrientation g) hg hDs hDi hDd hφ
  let F : diffeoGroup (QuantumRep.closedModelOrientation g) (∅ : Set G) := ⟨F₀, hF₀⟩
  have hFV : EqOn (F : G ≃ₜ G) id V := hFV₀
  obtain ⟨f, hf⟩ := κ.exists_diffeoGroup_map_eq hιo F hV (fun i z hz => hVd
    ⟨R.symm z, by simpa using hz, by simp [D, κ, Subsingleton.elim i 0]⟩) fun w hw => hFV hw
  refine ⟨f, fun z => ?_⟩
  -- the endomorphism induced by `f`, compared with `α`
  set β : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
    E.toMonoidHom.comp ((mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (c 1) hx₀)).comp
      E.symm.toMonoidHom) with hβ
  have hrfix : ∀ t, (F : G ≃ₜ G) (r t) = r t := fun t => hFV (hVd ⟨_, by
    simpa [norm_smul, norm_circlePlane, abs_of_nonneg (sub_nonneg.2 t.2.2)] using t.2.1, rfl⟩)
  have hxfix : (F : G ≃ₜ G) (ι (c 1)) = ι (c 1) := by simpa using hrfix 0
  have hq : ∀ y, q (β y) = q (α y) := fun y => by
    have hnat : ∀ a, FundamentalGroup.map (⟨ι, hι.continuous⟩ : C(S, G)) (c 1)
        (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (c 1) hx₀) a) =
        mapOfEq ((F : G ≃ₜ G) : C(G, G)) hxfix
          (FundamentalGroup.map (⟨ι, hι.continuous⟩ : C(S, G)) (c 1) a) := fun a => by
      induction a using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [mapOfEq_apply, FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg _ (Path.ext (funext fun t => hf (p t)))
    have h1 := hF (fundamentalGroupMulEquivOfPath r (q y))
    rw [mapOfEq_equivOfPath _ r hrfix hxfix h0] at h1
    have h2 : φ (fundamentalGroupMulEquivOfPath r (q y)) =
        fundamentalGroupMulEquivOfPath r (q (α y)) := by
      have hy : (P.trans (fundamentalGroupMulEquivOfPath r)).symm
          (fundamentalGroupMulEquivOfPath r (q y)) = π y := by
        rw [MulEquiv.symm_apply_eq]; rfl
      change (P.trans (fundamentalGroupMulEquivOfPath r))
        (descend _ ((P.trans (fundamentalGroupMulEquivOfPath r)).symm _)) = _
      rw [hy]
      rfl
    have h3 := (fundamentalGroupMulEquivOfPath r).injective (h1.trans h2)
    rw [← h3]
    simp [q, hβ, hnat, F]
  have hαζ : α (surfaceRelator g) = surfaceRelator g := Subgroup.commutator_le_self _ hα
  have hβζ : β (surfaceRelator g) = surfaceRelator g := by
    rw [← hE]
    simp only [hβ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    refine congrArg E ?_
    rw [circleClass, mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _ (Path.ext (funext fun t => f.2.1.2 _ (hb _)))
  have hker : ∀ w, q w = 1 → w ∈ Subgroup.normalClosure {surfaceRelator g} := fun w hw =>
    (QuotientGroup.eq_one_iff w).1 (by rw [← QuotientGroup.mk'_apply, ← hleft, hw, map_one])
  have hrig := eq_mk_of_surfaceRelator (α.symm.toMonoidHom.comp β) (fun x => ?_) (by
    have e : α.symm.toMonoidHom.comp β (surfaceRelator g) = surfaceRelator g := by
      rw [MonoidHom.comp_apply, hβζ]; exact (MulEquiv.symm_apply_eq α).2 hαζ.symm
    rw [e, inv_mul_cancel]; exact one_mem _) (E z)
  · have h := congrArg (QuotientGroup.map _ _ α.toMonoidHom
      (Group.lowerCentralSeries_le_comap _ 2)) hrig
    simp only [QuotientGroup.map_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, hβ, MulEquiv.symm_apply_apply] at h
    exact h
  · have hn : β (FreeGroup.of x) * (α (FreeGroup.of x))⁻¹ ∈
        Subgroup.normalClosure {surfaceRelator g} :=
      hker _ (by rw [map_mul, map_inv, hq, mul_inv_cancel])
    have hmap : (Subgroup.normalClosure {surfaceRelator g}).map α.symm.toMonoidHom =
        Subgroup.normalClosure {surfaceRelator g} := by
      rw [Subgroup.map_normalClosure _ _ α.symm.surjective, image_singleton]
      exact congrArg (fun w => Subgroup.normalClosure {w})
        ((MulEquiv.symm_apply_eq α).2 hαζ.symm)
    rw [← hmap]
    exact ⟨_, hn, by simp⟩

end Surface
