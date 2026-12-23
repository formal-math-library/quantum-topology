/-
Cones of tensor products of standard forms.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Cones of standard forms of tensor products

The standard form of a spatial tensor product can be chosen with the tensor products of vectors
of the two cones in its cone. A unitary of a standard space that commutes with both actions and
carries such a total set of the cone into the cone is the identity, so these vectors single out
the canonical unitaries.

## Main results

* `FieldTheoryResults.ConformalNets.tensorVector_mem_naturalCone`: tensor products of cone vectors.
* `FieldTheoryResults.ConformalNets.exists_standardForm_tensor_cone`: the standard form.
* `FieldTheoryResults.ConformalNets.standardForm_eq_self_of_mapsTo`: central unitaries keeping the cone.
-/

universe u

open TopologicalSpace TomitaTakesaki VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

section Tensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (S : StandardForm M) (T : StandardForm N)
  {ξ : S.space} {η : T.space}

/-- The conjugation and the cone of a standard form are a standard position for every cyclic
separating vector of the cone. -/
theorem isConeConjugation_cone (hξ : ξ ∈ S.cone) :
    IsConeConjugation S.algebra ξ S.J S.cone := by
  refine ⟨S.J_J, fun a ha => S.antiConj_mem_commutant ha, fun b hb => S.antiConj_mem hb,
    S.cone_eq, S.J_of_mem_cone, hξ, fun a ha η hη => ?_⟩
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  have h := S.mul_right_mem_cone x η hη
  rwa [S.right_apply, star_star] at h

/-- Tensor products of vectors of the two cones lie in the natural cone of the tensor product of
two cyclic separating vectors of the cones. -/
theorem tensorVector_mem_naturalCone (hξ : ξ ∈ S.cone) (hξs : IsCyclicSeparating S.algebra ξ)
    (hη : η ∈ T.cone) (hηs : IsCyclicSeparating T.algebra η)
    (hΩ : IsCyclicSeparating (spatialTensor S.algebra T.algebra) (tensorVector ξ η))
    {a : S.space} (ha : a ∈ S.cone) {b : T.space} (hb : b ∈ T.cone) :
    tensorVector a b ∈ hΩ.naturalCone := by
  obtain ⟨J, hJJ, hJ⟩ := exists_conjugation_tensor S.J T.J S.J_J T.J_J
  rw [(isConeConjugation_cone S hξ).eq_naturalCone hξs] at ha
  rw [(isConeConjugation_cone T hη).eq_naturalCone hηs] at hb
  have hgen : ∀ x ∈ hξs.coneGenerators, ∀ y ∈ hηs.coneGenerators,
      tensorVector x y ∈ hΩ.naturalCone := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine hΩ.coneGenerators_subset ⟨map x y, map_mem_spatialTensor hx hy, ?_⟩
    rw [S.J_tensor_eq T J hJJ hJ hξ hη hΩ, map_tensorVector, hJ, map_tensorVector,
      (isConeConjugation_cone S hξ).eq_J hξs, (isConeConjugation_cone T hη).eq_J hηs]
  have hclosed : IsClosed hΩ.naturalCone := isClosed_closure
  have hconvex : Convex ℝ hΩ.naturalCone := (convex_convexHull ℝ _).closure
  have hright : ∀ x ∈ hξs.coneGenerators, tensorVector x b ∈ hΩ.naturalCone := fun x hx => by
    let f : T.space →L[ℝ] HilbertTensor S.space T.space := (tensorCLM x).restrictScalars ℝ
    exact (hclosed.preimage f.continuous).closure_subset_iff.2
      (convexHull_min (fun y hy => hgen x hx y hy) (hconvex.linear_preimage f.toLinearMap)) hb
  let g : S.space →L[ℝ] HilbertTensor S.space T.space :=
    (tensorCLM.flip b).restrictScalars ℝ
  exact (hclosed.preimage g.continuous).closure_subset_iff.2
    (convexHull_min (fun x hx => hright x hx) (hconvex.linear_preimage g.toLinearMap)) ha

/-- **A standard form of a spatial tensor product respecting both cones**: the factors act on
their own tensor factor on either side, and tensor products of cone vectors are cone vectors. -/
theorem exists_standardForm_tensor_cone [SeparableSpace H] [SeparableSpace K] :
    ∃ (P : StandardForm (spatialTensor M N))
      (U : P.space ≃ₗᵢ[ℂ] HilbertTensor S.space T.space),
      (∀ x v, U (P.rep (leftFactor N x) v) = leftAmp (S.rep x) (U v)) ∧
      (∀ y v, U (P.rep (rightFactor M y) v) = rightAmp (T.rep y) (U v)) ∧
      (∀ x v, U ((P.right (leftFactor N x)).unop v) = leftAmp (S.right x).unop (U v)) ∧
      (∀ y v, U ((P.right (rightFactor M y)).unop v) = rightAmp (T.right y).unop (U v)) ∧
      ∀ v ∈ S.cone, ∀ w ∈ T.cone, U.symm (tensorVector v w) ∈ P.cone := by
  obtain ⟨ξ, hξ, hξs⟩ := S.exists_isCyclicSeparating
  obtain ⟨η, hη, hηs⟩ := T.exists_isCyclicSeparating
  obtain ⟨J, hJJ, hJ⟩ := exists_conjugation_tensor S.J T.J S.J_J T.J_J
  have hΩ : IsCyclicSeparating (spatialTensor S.algebra T.algebra) (tensorVector ξ η) :=
    ⟨dense_apply_tensorVector hξs.dense hηs.dense, by
      rw [commutant_spatialTensor S.algebra T.algebra]
      exact dense_apply_tensorVector hξs.dense_commutant hηs.dense_commutant⟩
  obtain ⟨Φ, hb, hl, hr⟩ := S.exists_bijective_tensor T
  -- the right action of an element is the conjugate of its adjoint, factor by factor
  have key : ∀ z (a : S.space →L[ℂ] S.space) (b : T.space →L[ℂ] T.space) v,
      (Φ z : HilbertTensor S.space T.space →L[ℂ] _) = map a b →
      (hΩ.rightAction (Φ z)).unop v = map (antiConj S.J (star a)) (antiConj T.J (star b)) v :=
    fun z a b v hz => by
    have h : antiConj J (map (star a) (star b)) =
        map (antiConj S.J (star a)) (antiConj T.J (star b)) :=
      HilbertTensor.ext fun v w => by simp [antiConj_apply, hJ]
    rw [hΩ.rightAction_apply, S.J_tensor_eq T J hJJ hJ hξ hη hΩ,
      S.J_tensor_eq T J hJJ hJ hξ hη hΩ, hz, star_map, ← antiConj_apply, h]
  refine ⟨hΩ.standardForm.pullback Φ hb, LinearIsometryEquiv.refl ℂ _,
    fun x v => congrArg (fun a => a v) (hl x), fun y v => congrArg (fun a => a v) (hr y),
    fun x v => ?_, fun y v => ?_,
    fun v hv w hw => tensorVector_mem_naturalCone S T hξ hξs hη hηs hΩ hv hw⟩
  · refine (key _ (S.rep x) 1 v ((hl x).trans (leftAmp_eq_map _))).trans ?_
    have h₁ : antiConj S.J (star (S.rep x)) = (S.right x).unop :=
      ContinuousLinearMap.ext fun u => by
      rw [antiConj_apply, S.right_apply, map_star]
    have h₂ : antiConj T.J (star (1 : T.space →L[ℂ] T.space)) = 1 :=
      ContinuousLinearMap.ext fun u => by simp [antiConj_apply, T.J_J]
    rw [h₁, h₂, ← leftAmp_eq_map]
    rfl
  · refine (key _ 1 (T.rep y) v ((hr y).trans (rightAmp_eq_map _))).trans ?_
    have h₁ : antiConj T.J (star (T.rep y)) = (T.right y).unop :=
      ContinuousLinearMap.ext fun u => by
      rw [antiConj_apply, T.right_apply, map_star]
    have h₂ : antiConj S.J (star (1 : S.space →L[ℂ] S.space)) = 1 :=
      ContinuousLinearMap.ext fun u => by simp [antiConj_apply, S.J_J]
    rw [h₁, h₂, ← rightAmp_eq_map]
    rfl

end Tensor

section Central

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (S : StandardForm M)

/-- **A central unitary that carries a total set of the cone into the cone is the identity.** -/
theorem standardForm_eq_self_of_mapsTo (R : S.space ≃ₗᵢ[ℂ] S.space)
    (hl : ∀ x v, R (S.rep x v) = S.rep x (R v))
    (hr : ∀ x v, R ((S.right x).unop v) = (S.right x).unop (R v)) {C : Set S.space}
    (hC : C ⊆ S.cone) (hd : Dense (Submodule.span ℂ C : Set S.space))
    (hR : ∀ p ∈ C, R p ∈ S.cone) (v : S.space) : R v = v := by
  let A : S.space →L[ℂ] S.space := (R.toContinuousLinearEquiv : S.space →L[ℂ] S.space)
  have hA : A ∈ Set.centralizer (Set.range S.rep) := by
    rintro _ ⟨x, rfl⟩
    exact ContinuousLinearMap.ext fun v => (hl x v).symm
  obtain ⟨z, hz⟩ : A ∈ Set.range S.rep := S.mem_range_rep A fun b hb => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant b).1 hb
    exact ContinuousLinearMap.ext fun v => (hr y v).symm
  have hzc : (z : H →L[ℂ] H) ∈ M.commutant := S.mem_commutant_of_rep
    (mem_commutant_iff.2 fun g hg => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      rw [hz]
      exact hA _ ⟨x, rfl⟩)
  have hzc' : ((star z : M.toStarSubalgebra) : H →L[ℂ] H) ∈ M.commutant := star_mem hzc
  have hzR : ∀ v, S.rep z v = R v := fun v => DFunLike.congr_fun hz v
  have hstar : ∀ v, S.rep (star z) (R v) = v := fun v => by
    refine ext_inner_left ℂ fun u => ?_
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      hzR, R.inner_map_map]
  have hsp : ∀ p ∈ C, S.rep (star z) p = R p := fun p hp => by
    rw [← S.right_of_mem_center _ hzc', S.right_apply, star_star, S.J_of_mem_cone p (hC hp), hzR,
      S.J_of_mem_cone _ (hR p hp)]
  have hadj : S.rep (star z) = A := ContinuousLinearMap.ext_on hd fun p hp => hsp p hp
  have hRR : ∀ v, R (R v) = v := fun v => (DFunLike.congr_fun hadj (R v)).symm.trans (hstar v)
  let e : M.toStarSubalgebra := (2⁻¹ : ℂ) • (1 - z)
  have he : ∀ v, S.rep e v = (2⁻¹ : ℂ) • (v - R v) := fun v => by
    rw [map_smul, map_sub, map_one, smul_apply, sub_apply, one_apply_eq_self, hzR]
  have hec : ∀ {y : M.toStarSubalgebra}, (y : H →L[ℂ] H) ∈ M.commutant →
      ((((2⁻¹ : ℂ) • (1 - y) : M.toStarSubalgebra)) : H →L[ℂ] H) ∈ M.commutant := fun hy =>
    VonNeumannAlgebra.smul_mem _ _ (sub_mem (one_mem _) hy)
  have hes : star e = e := S.rep_injective (ContinuousLinearMap.ext fun v => by
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by norm_num
    simp only [e, star_smul, star_sub, star_one, h2, map_smul, map_sub, map_one, hadj, hz])
  have key : ∀ p ∈ C, R p = p := fun p hp => by
    have hep : S.rep e p ∈ S.cone := by
      have h := S.mul_right_mem_cone e p (hC hp)
      rw [hes, S.right_of_mem_center e (hec hzc), he, he, map_smul, map_sub, hRR] at h
      rw [he]
      convert h using 1
      module
    have h₁ : 0 ≤ ⟪S.rep e p, p⟫_ℂ := (S.cone_eq ▸ hep : _) p (hC hp)
    have h₂ : 0 ≤ ⟪S.rep e p, R p⟫_ℂ := (S.cone_eq ▸ hep : _) _ (hR p hp)
    have hneg : R (S.rep e p) = -S.rep e p := by
      rw [he, map_smul, map_sub, hRR, ← smul_neg, neg_sub]
    have h₃ : ⟪S.rep e p, R p⟫_ℂ = -⟪S.rep e p, p⟫_ℂ := by
      rw [← R.inner_map_map, hneg, hRR, inner_neg_left]
    have h₄ : ⟪S.rep e p, p⟫_ℂ = 0 := le_antisymm (neg_nonneg.1 (h₃ ▸ h₂)) h₁
    have h₅ : ⟪S.rep e p, (2⁻¹ : ℂ) • (p - R p)⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_sub_right, h₃, h₄, neg_zero, sub_zero, mul_zero]
    rw [← he, inner_self_eq_zero, he, smul_eq_zero] at h₅
    exact (sub_eq_zero.1 (h₅.resolve_left (by norm_num))).symm
  exact DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := A) (g := 1) hd key) v

end Central

end FieldTheoryResults.ConformalNets
