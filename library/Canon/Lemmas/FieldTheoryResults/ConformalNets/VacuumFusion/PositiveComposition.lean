/-
Composites of completely positive maps between natural cones.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConeMap
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.StandardCone
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace

/-!
# Composites of completely positive maps of cones

Tensored with a standard form of the matrices, a completely positive map keeps the natural cone,
and the generators of the cone with matrix units see the whole family of pairings. So composites
of completely positive maps are completely positive.

## Main results

* `FieldTheoryResults.ConformalNets.IsPositiveMap.comp`: composites between natural cones.
* `FieldTheoryResults.ConformalNets.IsConeMap.comp`: composites of cone maps.
-/

open Set TomitaTakesaki VonNeumannAlgebra TopologicalSpace
open HilbertTensor (inner_tensorVector map_tensorVector)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **A matrix algebra with orthogonal vectors of generators**: a standard form with operators
`x p` of the image such that the vectors `x p J x q Ω` are orthogonal with one positive square
norm. -/
theorem exists_matrix_generators (P : Type) [Fintype P] [Nonempty P] [DecidableEq P] :
    ∃ (S : StandardForm (allOperators (EuclideanSpace ℂ P))) (Ω : S.space)
      (hΩ : IsCyclicSeparating S.algebra Ω) (x : P → S.space →L[ℂ] S.space) (r : ℝ),
      (∀ p, x p ∈ S.algebra) ∧ 0 < r ∧
        ∀ p q p' q', ⟪x p (hΩ.subspace.J (x q Ω)), x p' (hΩ.subspace.J (x q' Ω))⟫_ℂ =
          if p = p' ∧ q = q' then (r : ℂ) else 0 := by
  obtain ⟨S⟩ := nonempty_standardForm (allOperators (EuclideanSpace ℂ P))
  obtain ⟨Ω, -, hΩ⟩ := S.exists_isCyclicSeparating
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let b := EuclideanSpace.basisFun P ℂ
  let X : P → (allOperators (EuclideanSpace ℂ P)).toStarSubalgebra := fun p =>
    ⟨InnerProductSpace.rankOne ℂ (b p) (b p₀), mem_allOperators _⟩
  have hX : ∀ p q, star (X p) * X q = if p = q then star (X p₀) * X p₀ else 0 := fun p q => by
    have e : ∀ p q v, ((star (X p) * X q :
        (allOperators (EuclideanSpace ℂ P)).toStarSubalgebra) :
          EuclideanSpace ℂ P →L[ℂ] EuclideanSpace ℂ P) v =
        (if p = q then (1 : ℂ) else 0) • ⟪b p₀, v⟫_ℂ • b p₀ := fun p q v => by
      refine ext_inner_left ℂ fun w => ?_
      show ⟪w, star (InnerProductSpace.rankOne ℂ (b p) (b p₀))
        (InnerProductSpace.rankOne ℂ (b q) (b p₀) v)⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.1 b.orthonormal, inner_conj_symm]
      split_ifs <;> simp
    refine Subtype.ext (ContinuousLinearMap.ext fun v => (e p q v).trans ?_)
    split_ifs
    · exact Eq.trans (by simp) (e p₀ p₀ v).symm
    · simp
  let x : P → S.space →L[ℂ] S.space := fun p => S.rep (X p)
  have hx : ∀ p, x p ∈ S.algebra := fun p => S.rep_mem_algebra _
  let e := star (x p₀) * x p₀
  have he : e ∈ S.algebra := mul_mem (star_mem (hx p₀)) (hx p₀)
  have hxx : ∀ p q, star (x p) * x q = if p = q then e else 0 := fun p q => by
    show star (S.rep (X p)) * S.rep (X q) = _
    rw [← map_star, ← map_mul, hX, apply_ite S.rep, map_zero, map_mul, map_star]
  set K := hΩ.subspace
  -- every pairing is a multiple of one
  have key : ∀ p q p' q', ⟪x p (K.J (x q Ω)), x p' (K.J (x q' Ω))⟫_ℂ =
      if p = p' ∧ q = q' then ⟪K.J (e Ω), e Ω⟫_ℂ else 0 := fun p q p' q' => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hxx]
    by_cases hp : p = p'
    · have hcomm : e (K.J (x q' Ω)) = K.J (x q' (K.J (e Ω))) := by
        rw [← hΩ.conjOp_apply_self (x q'), ← mul_apply_eq_comp,
          show e * K.conjOp (x q') = K.conjOp (x q') * e from ?_, mul_apply_eq_comp,
          StandardSubspace.conjOp_apply]
        refine ContinuousLinearMap.ext fun v => ?_
        exact (hΩ.conjOp_comm (hx q') he v).symm
      rw [if_pos hp, hcomm, StandardSubspace.inner_J_J, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, hxx]
      by_cases hq : q = q'
      · rw [if_pos hq.symm, if_pos ⟨hp, hq⟩]
      · rw [if_neg fun h => hq h.symm, if_neg fun h => hq h.2, zero_apply, inner_zero_right]
    · rw [if_neg hp, if_neg fun h => hp h.1, zero_apply, inner_zero_right]
  refine ⟨S, Ω, hΩ, x, ‖x p₀ (K.J (x p₀ Ω))‖ ^ 2, hx, ?_, fun p q p' q' => ?_⟩
  · refine pow_pos (norm_pos_iff.2 fun h => ?_) 2
    have h' : x p₀ (K.conjOp (x p₀) Ω) = 0 := by rw [hΩ.conjOp_apply_self]; exact h
    have h₀ := hΩ.eq_zero (hx p₀)
      (apply_eq_zero_of_conjOp hΩ (hx p₀) hΩ.self_mem_naturalCone h')
    have hX₀ : X p₀ = 0 := S.rep_injective (h₀.trans (map_zero S.rep).symm)
    have hv := congrArg (fun z : (allOperators (EuclideanSpace ℂ P)).toStarSubalgebra =>
      (z : EuclideanSpace ℂ P →L[ℂ] EuclideanSpace ℂ P) (b p₀)) hX₀
    simp only [X, InnerProductSpace.rankOne_apply, ZeroMemClass.coe_zero, zero_apply,
      orthonormal_iff_ite.1 b.orthonormal, if_true, one_smul] at hv
    exact b.orthonormal.ne_zero p₀ hv
  · rw [key]
    refine if_congr Iff.rfl ?_ rfl
    have h := key p₀ p₀ p₀ p₀
    rw [if_pos ⟨rfl, rfl⟩, inner_self_eq_norm_sq_to_K] at h
    rw [← h]
    norm_cast

variable {H₁ H₂ H₃ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
  {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {M₃ : VonNeumannAlgebra H₃}
  {t₁ : H₁} {t₂ : H₂} {t₃ : H₃}

/-- **A composite of completely positive maps is completely positive.** -/
theorem IsPositiveMap.comp {h₁ : IsCyclicSeparating M₁ t₁} {h₂ : IsCyclicSeparating M₂ t₂}
    {h₃ : IsCyclicSeparating M₃ t₃} {g : H₁ →L[ℂ] H₂} {f : H₂ →L[ℂ] H₃}
    (hg : IsPositiveMap h₁ h₂ g) (hf : IsPositiveMap h₂ h₃ f) : IsPositiveMap h₁ h₃ (f ∘L g) := by
  intro P _ y z hy hz
  classical
  cases isEmpty_or_nonempty P
  · simp
  obtain ⟨S, Ω, hΩ, x, r, hx, hr, hxx⟩ := exists_matrix_generators P
  let hΩ₁ := isCyclicSeparating_tensorVector hΩ h₁
  let hΩ₂ := isCyclicSeparating_tensorVector hΩ h₂
  let hΩ₃ := isCyclicSeparating_tensorVector hΩ h₃
  let a := ∑ p, HilbertTensor.map (x p) (y p)
  let b := ∑ p, HilbertTensor.map (x p) (z p)
  have ha : a ∈ spatialTensor S.algebra M₁ :=
    sum_mem fun p _ => map_mem_spatialTensor (hx p) (hy p)
  have hb : b ∈ spatialTensor S.algebra M₃ :=
    sum_mem fun p _ => map_mem_spatialTensor (hx p) (hz p)
  let F₁ := HilbertTensor.map (1 : S.space →L[ℂ] S.space) g
  let F₂ := HilbertTensor.map (1 : S.space →L[ℂ] S.space) f
  have hgen : a (hΩ₁.subspace.J (a (tensorVector Ω t₁))) ∈ hΩ₁.naturalCone :=
    hΩ₁.coneGenerators_subset ⟨a, ha, rfl⟩
  have hgen' : b (hΩ₃.subspace.J (b (tensorVector Ω t₃))) ∈ hΩ₃.naturalCone :=
    hΩ₃.coneGenerators_subset ⟨b, hb, rfl⟩
  have h := hΩ₃.inner_naturalCone_nonneg hgen' (map_one_mem_naturalCone hΩ h₂ h₃ hΩ₂ hΩ₃ f hf
    (map_one_mem_naturalCone hΩ h₁ h₂ hΩ₁ hΩ₂ g hg hgen))
  have e : ⟪b (hΩ₃.subspace.J (b (tensorVector Ω t₃))),
      F₂ (F₁ (a (hΩ₁.subspace.J (a (tensorVector Ω t₁)))))⟫_ℂ =
      (r : ℂ) * ∑ p, ∑ q, ⟪z p (h₃.subspace.J (z q t₃)),
        (f ∘L g) (y p (h₁.subspace.J (y q t₁)))⟫_ℂ := by
    simp only [a, b, F₁, F₂, sum_apply, map_sum, map_tensorVector, inner_sum, sum_inner,
      J_tensorVector hΩ h₁ hΩ₁, J_tensorVector hΩ h₃ hΩ₃, inner_tensorVector, one_apply_eq_self,
      hxx, ite_mul, zero_mul, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, ContinuousLinearMap.comp_apply]
    exact Finset.sum_comm
  rw [e] at h
  have h' := mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hr.le)) h
  rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
    at h'

variable {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} {L : VonNeumannAlgebra H₃}

/-- A standard form with the natural cone of a cyclic separating vector as its cone. -/
theorem exists_natural_model (S : StandardForm M) [SeparableSpace H₁] :
    ∃ (Ω : S.space) (hΩ : IsCyclicSeparating S.algebra Ω),
      (∀ v, hΩ.subspace.J v = S.J v) ∧ ∀ v, v ∈ S.cone ↔ v ∈ hΩ.naturalCone := by
  obtain ⟨Ω, hΩc, hΩ⟩ := S.exists_isCyclicSeparating
  have h := isConeConjugation_cone S hΩc
  exact ⟨Ω, hΩ, fun v => (h.eq_J hΩ v).symm, fun v => (h.eq_naturalCone hΩ) ▸ Iff.rfl⟩

/-- **A composite of cone maps is a cone map.** -/
theorem IsConeMap.comp [SeparableSpace H₁] [SeparableSpace H₂] [SeparableSpace H₃]
    {S : StandardForm M} {T : StandardForm N} {U : StandardForm L} {g : S.space →L[ℂ] T.space}
    {f : T.space →L[ℂ] U.space} (hg : IsConeMap S T g) (hf : IsConeMap T U f) :
    IsConeMap S U (f ∘L g) := by
  obtain ⟨_, h₁, hJ₁, hC₁⟩ := exists_natural_model S
  obtain ⟨_, h₂, hJ₂, hC₂⟩ := exists_natural_model T
  obtain ⟨_, h₃, hJ₃, hC₃⟩ := exists_natural_model U
  have hR : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      {R : VonNeumannAlgebra X} (V : StandardForm R),
      (∀ x, ∃ a ∈ V.algebra, ∀ v, LinearIsometryEquiv.refl ℂ V.space (V.rep x v) =
        a (LinearIsometryEquiv.refl ℂ V.space v)) ∧
      ∀ a ∈ V.algebra, ∃ x, ∀ v, LinearIsometryEquiv.refl ℂ V.space (V.rep x v) =
        a (LinearIsometryEquiv.refl ℂ V.space v) := fun V =>
    ⟨fun x => ⟨V.rep x, V.rep_mem_algebra x, fun _ => rfl⟩, fun a ha => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      exact ⟨x, fun _ => rfl⟩⟩
  have hg' : IsPositiveMap h₁ h₂ _ :=
    (isConeMap_iff (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) h₁ h₂
    (hR S).1 (hR S).2 (hR T).1 (hR T).2 hJ₁ hJ₂ hC₁ hC₂ g).1 hg
  have hf' : IsPositiveMap h₂ h₃ _ :=
    (isConeMap_iff (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) h₂ h₃
    (hR T).1 (hR T).2 (hR U).1 (hR U).2 hJ₂ hJ₃ hC₂ hC₃ f).1 hf
  rw [isConeMap_iff (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) h₁ h₃
    (hR S).1 (hR S).2 (hR U).1 (hR U).2 hJ₁ hJ₃ hC₁ hC₃ (f ∘L g)]
  have hcomp : IsPositiveMap h₁ h₃ _ := IsPositiveMap.comp @hg' @hf'
  intro P _ y z hy hz
  refine (hcomp y z hy hz).trans_eq
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  simp only [ContinuousLinearMap.comp_apply]
  rfl

end FieldTheoryResults.ConformalNets
