import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.Bracket
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The group of pairs of triangular matrices

In the square of `GL₂` the pairs of an upper and a lower triangular matrix with inverse diagonals
form a closed subgroup, given by four equations.

## Main definitions

* `ComplementaryLemmas.IsGLTwo`: the coordinates on `GL₂`.
* `ComplementaryLemmas.IsGLTwo.equations`: the equations of the subgroup.
* `ComplementaryLemmas.IsGLTwo.borelPair`: the coordinates on the subgroup.

## Main results

* `ComplementaryLemmas.IsGLTwo.isHopfIdeal`: the equations define a subgroup.
* `ComplementaryLemmas.IsGLTwo.isMultiplicative`: the multiplication of the subgroup.
-/

noncomputable section

open TensorProduct Coalgebra

namespace ComplementaryLemmas

/-- An ideal of a commutative Hopf algebra is a Hopf ideal if its generators behave so. -/
theorem isHopfIdeal_span {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A] {S : Set A}
    (h1 : ∀ s ∈ S, counit (R := R) s = 0)
    (h2 : ∀ s ∈ S, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R (Ideal.span S))
      (Ideal.Quotient.mkₐ R (Ideal.span S)) (comul s) = 0)
    (h3 : ∀ s ∈ S, HopfAlgebra.antipode R s ∈ Ideal.span S) : (Ideal.span S).IsHopfIdeal R := by
  refine (Ideal.isHopfIdeal_iff R _).2 ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact (Ideal.span_le (I := RingHom.ker (Bialgebra.counitAlgHom R A))).2 h1 hx
  · exact (Ideal.span_le (I := RingHom.ker ((Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ R (Ideal.span S)) (Ideal.Quotient.mkₐ R (Ideal.span S))).comp
        (Bialgebra.comulAlgHom R A)))).2 h2 hx
  · exact (Ideal.span_le (I := (Ideal.span S).comap (HopfAlgebra.antipodeAlgHom R A))).2 h3 hx

/-- The functions `u i j` are the matrix entries on `GL₂`. -/
structure IsGLTwo {A : Type} [CommRing A] [HopfAlgebra ℚ A] (u : Fin 2 → Fin 2 → A) : Prop where
  comul_eq (i j : Fin 2) : comul (R := ℚ) (u i j) = ∑ l, u i l ⊗ₜ u l j
  counit_eq (i j : Fin 2) : counit (R := ℚ) (u i j) = if i = j then 1 else 0
  hom_ext {N : Type} [CommRing N] [Algebra ℚ N] {φ ψ : A →ₐ[ℚ] N} :
    (∀ i j, φ (u i j) = ψ (u i j)) → φ = ψ
  exists_hom {N : Type} [CommRing N] [Algebra ℚ N] (v : Fin 2 → Fin 2 → N) :
    IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0) → ∃ φ : A →ₐ[ℚ] N, ∀ i j, φ (u i j) = v i j

namespace IsGLTwo

variable {A : Type} [CommRing A] [HopfAlgebra ℚ A]

/-- The equations of the pairs of an upper and a lower triangular matrix with inverse diagonals. -/
def equations (u : Fin 2 → Fin 2 → A) : Set (A ⊗[ℚ] A) :=
  {u 1 0 ⊗ₜ 1, 1 ⊗ₜ u 0 1, u 0 0 ⊗ₜ u 0 0 - 1, u 1 1 ⊗ₜ u 1 1 - 1}

variable {u : Fin 2 → Fin 2 → A}

/-- The equations hold in the quotient. -/
theorem mk_equations (u : Fin 2 → Fin 2 → A) {N : Type} [CommRing N] [Algebra ℚ N]
    (q : A ⊗[ℚ] A →ₐ[ℚ] N) (h : ∀ f ∈ equations u, q f = 0) :
    q (u 1 0 ⊗ₜ 1) = 0 ∧ q (1 ⊗ₜ u 0 1) = 0 ∧ q (u 0 0 ⊗ₜ 1) * q (1 ⊗ₜ u 0 0) = 1 ∧
      q (u 1 1 ⊗ₜ 1) * q (1 ⊗ₜ u 1 1) = 1 := by
  refine ⟨h _ (by simp [equations]), h _ (by simp [equations]), ?_, ?_⟩
  · rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← sub_eq_zero,
      ← map_one q, ← map_sub]
    exact h _ (by simp [equations])
  · rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← sub_eq_zero,
      ← map_one q, ← map_sub]
    exact h _ (by simp [equations])

/-- The product of a matrix with its inverse, on the entries. -/
theorem mul_antipode (hu : IsGLTwo u) (i j : Fin 2) :
    ∑ l, u i l * HopfAlgebra.antipode ℚ (u l j) = if i = j then 1 else 0 := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℚ) (u i j)
  rw [hu.comul_eq, hu.counit_eq] at h
  simpa [apply_ite (algebraMap ℚ A)] using h

/-- The comultiplication of the square on the functions of the first matrix. -/
theorem comul_left (hu : IsGLTwo u) (i j : Fin 2) : comul (R := ℚ) (u i j ⊗ₜ[ℚ] (1 : A)) =
    ∑ l, (u i l ⊗ₜ[ℚ] (1 : A)) ⊗ₜ[ℚ] (u l j ⊗ₜ[ℚ] (1 : A)) := by
  rw [TensorProduct.comul_tmul, hu.comul_eq, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp only [sum_tmul, map_sum, AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- The comultiplication of the square on the functions of the second matrix. -/
theorem comul_right (hu : IsGLTwo u) (i j : Fin 2) : comul (R := ℚ) ((1 : A) ⊗ₜ[ℚ] u i j) =
    ∑ l, ((1 : A) ⊗ₜ[ℚ] u i l) ⊗ₜ[ℚ] ((1 : A) ⊗ₜ[ℚ] u l j) := by
  rw [TensorProduct.comul_tmul, hu.comul_eq, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp only [tmul_sum, map_sum, AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- **The pairs of triangular matrices with inverse diagonals form a subgroup.** -/
theorem isHopfIdeal (hu : IsGLTwo u) : (Ideal.span (equations u)).IsHopfIdeal ℚ := by
  let q : A ⊗[ℚ] A →ₐ[ℚ] (A ⊗[ℚ] A) ⧸ Ideal.span (equations u) := Ideal.Quotient.mkₐ ℚ _
  obtain ⟨h1, h2, h3, h4⟩ := mk_equations u q fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)
  have hsplit : ∀ x y : A, x ⊗ₜ[ℚ] y = (x ⊗ₜ 1) * (1 ⊗ₜ y) := fun x y => by simp
  have hm : ∀ x y : A ⊗[ℚ] A, comul (R := ℚ) (x * y) = comul (R := ℚ) x * comul (R := ℚ) y :=
    Bialgebra.comul_mul (R := ℚ) (A := A ⊗[ℚ] A)
  have hm1 : comul (R := ℚ) (1 : A ⊗[ℚ] A) = 1 := Bialgebra.comul_one (R := ℚ) (A := A ⊗[ℚ] A)
  -- the inverse matrices
  have hS : ∀ x y : A, HopfAlgebra.antipode ℚ (x ⊗ₜ[ℚ] y) =
      HopfAlgebra.antipode ℚ x ⊗ₜ HopfAlgebra.antipode ℚ y := fun x y => rfl
  have hS1 : HopfAlgebra.antipode ℚ (1 : A ⊗[ℚ] A) = 1 := HopfAlgebra.antipode_one
  have hl : ∀ i j, q (u i 0 ⊗ₜ 1) * q (HopfAlgebra.antipode ℚ (u 0 j) ⊗ₜ 1) +
      q (u i 1 ⊗ₜ 1) * q (HopfAlgebra.antipode ℚ (u 1 j) ⊗ₜ 1) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (q.comp Algebra.TensorProduct.includeLeft) (hu.mul_antipode i j)
    rw [Fin.sum_univ_two, map_add, map_mul, map_mul] at h
    exact h.trans (by split_ifs; exacts [map_one _, map_zero _])
  have hr : ∀ i j, q (1 ⊗ₜ u i 0) * q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 0 j)) +
      q (1 ⊗ₜ u i 1) * q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 1 j)) = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (q.comp Algebra.TensorProduct.includeRight) (hu.mul_antipode i j)
    rw [Fin.sum_univ_two, map_add, map_mul, map_mul] at h
    exact h.trans (by split_ifs; exacts [map_one _, map_zero _])
  have h5 : q (HopfAlgebra.antipode ℚ (u 1 0) ⊗ₜ 1) = 0 := by
    have h := hl 1 0
    rw [h1] at h
    simp only [Fin.isValue, one_ne_zero, if_false] at h
    linear_combination q (1 ⊗ₜ u 1 1) * h - q (HopfAlgebra.antipode ℚ (u 1 0) ⊗ₜ 1) * h4
  have h6 : q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 0 1)) = 0 := by
    have h := hr 0 1
    rw [h2] at h
    simp only [Fin.isValue, zero_ne_one, if_false] at h
    linear_combination q (u 0 0 ⊗ₜ 1) * h - q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 0 1)) * h3
  refine isHopfIdeal_span (fun s hs => ?_) (fun s hs => ?_) fun s hs =>
    Ideal.Quotient.eq_zero_iff_mem.1 ?_
  · rcases hs with rfl | rfl | rfl | rfl <;>
      simp [TensorProduct.counit_tmul, hu.counit_eq]
  · show Algebra.TensorProduct.map q q (comul s) = 0
    rcases hs with rfl | rfl | rfl | rfl
    · simp [hu.comul_left, h1]
    · simp [hu.comul_right, h2]
    · rw [hsplit, map_sub, hm, hu.comul_left, hu.comul_right, hm1]
      simp [h1, h2, h3, ← Algebra.TensorProduct.one_def]
    · rw [hsplit, map_sub, hm, hu.comul_left, hu.comul_right, hm1]
      simp [h1, h2, h4, ← Algebra.TensorProduct.one_def]
  · show q (HopfAlgebra.antipode ℚ s) = 0
    rcases hs with rfl | rfl | rfl | rfl
    · rw [hS, HopfAlgebra.antipode_one]
      exact h5
    · rw [hS, HopfAlgebra.antipode_one]
      exact h6
    · have h7 := hl 0 0
      have h8 := hr 0 0
      rw [h5, mul_zero, add_zero, if_pos rfl] at h7
      rw [h2, zero_mul, add_zero, if_pos rfl] at h8
      rw [map_sub, hS, hS1, hsplit, map_sub, map_mul, map_one]
      linear_combination (-(q (HopfAlgebra.antipode ℚ (u 0 0) ⊗ₜ 1) *
        q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 0 0)))) * h3 + q (1 ⊗ₜ u 0 0) *
          q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 0 0)) * h7 + h8
    · have h7 := hl 1 1
      have h8 := hr 1 1
      rw [h1, zero_mul, zero_add, if_pos rfl] at h7
      rw [h6, mul_zero, zero_add, if_pos rfl] at h8
      rw [map_sub, hS, hS1, hsplit, map_sub, map_mul, map_one]
      linear_combination (-(q (HopfAlgebra.antipode ℚ (u 1 1) ⊗ₜ 1) *
        q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 1 1)))) * h4 + q (1 ⊗ₜ u 1 1) *
          q (1 ⊗ₜ HopfAlgebra.antipode ℚ (u 1 1)) * h7 + h8

/-- **The coordinates on the subgroup.** -/
def borelPair (hu : IsGLTwo u) : BorelPair ((A ⊗[ℚ] A) ⧸ Ideal.span (equations u)) where
  a := Ideal.Quotient.mkₐ ℚ _ (u 0 0 ⊗ₜ 1)
  a' := Ideal.Quotient.mkₐ ℚ _ (1 ⊗ₜ u 0 0)
  d := Ideal.Quotient.mkₐ ℚ _ (u 1 1 ⊗ₜ 1)
  d' := Ideal.Quotient.mkₐ ℚ _ (1 ⊗ₜ u 1 1)
  b := Ideal.Quotient.mkₐ ℚ _ (u 0 1 ⊗ₜ 1)
  c := Ideal.Quotient.mkₐ ℚ _ (1 ⊗ₜ u 1 0)
  a_mul := (mk_equations u (Ideal.Quotient.mkₐ ℚ _) fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)).2.2.1
  d_mul := (mk_equations u (Ideal.Quotient.mkₐ ℚ _) fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)).2.2.2
  hom_ext {N _ _ φ ψ} ha hd hb hc := by
    have key : ∀ χ : (A ⊗[ℚ] A) ⧸ Ideal.span (equations u) →ₐ[ℚ] N, _ := fun χ =>
      mk_equations u (χ.comp (Ideal.Quotient.mkₐ ℚ _)) fun f hf => by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf), map_zero]
    have inv : ∀ {x y y' : N}, x * y = 1 → x * y' = 1 → y = y' := fun {x y y'} h h' => by
      linear_combination (-y) * h' + y' * h
    obtain ⟨p1, p2, p3, p4⟩ := key φ
    obtain ⟨q1, q2, q3, q4⟩ := key ψ
    refine Ideal.Quotient.algHom_ext ℚ (Algebra.TensorProduct.ext (hu.hom_ext fun i j => ?_)
      (hu.hom_ext fun i j => ?_))
    · fin_cases i <;> fin_cases j
      exacts [ha, hb, p1.trans q1.symm, hd]
    · fin_cases i <;> fin_cases j
      exacts [inv p3 ((congrArg (· * _) ha).trans q3), p2.trans q2.symm, hc,
        inv p4 ((congrArg (· * _) hd).trans q4)]
  exists_hom {N _ _ α α' δ δ'} β γ ha hd := by
    obtain ⟨φ₁, h₁⟩ := hu.exists_hom ![![α, β], ![0, δ]] (IsUnit.of_mul_eq_one (α' * δ') (by
      simp
      linear_combination δ * δ' * ha + hd))
    obtain ⟨φ₂, h₂⟩ := hu.exists_hom ![![α', 0], ![γ, δ']] (IsUnit.of_mul_eq_one (α * δ) (by
      simp
      linear_combination δ * δ' * ha + hd))
    let Φ : A ⊗[ℚ] A →ₐ[ℚ] N := Algebra.TensorProduct.lift φ₁ φ₂ fun _ _ => Commute.all _ _
    have hΦ : equations u ⊆ RingHom.ker Φ := by
      rintro _ (rfl | rfl | rfl | rfl) <;> simp [Φ, h₁, h₂, ha, hd, RingHom.mem_ker]
    refine ⟨Ideal.Quotient.liftₐ _ Φ fun f hf => (Ideal.span_le (I := RingHom.ker Φ)).2 hΦ hf,
      ?_, ?_, ?_, ?_⟩
    · show Φ (u 0 0 ⊗ₜ 1) = α
      simp [Φ, h₁]
    · show Φ (u 1 1 ⊗ₜ 1) = δ
      simp [Φ, h₁]
    · show Φ (u 0 1 ⊗ₜ 1) = β
      simp [Φ, h₁]
    · show Φ (1 ⊗ₜ u 1 0) = γ
      simp [Φ, h₂]

/-- The multiplication of the subgroup on the coordinates. -/
theorem isMultiplicative (hu : IsGLTwo u) :
    have := hu.isHopfIdeal
    BorelPair.IsMultiplicative (Q := (A ⊗[ℚ] A) ⧸ Ideal.span (equations u)) hu.borelPair := by
  have := hu.isHopfIdeal
  let q : A ⊗[ℚ] A →ₐ[ℚ] (A ⊗[ℚ] A) ⧸ Ideal.span (equations u) := Ideal.Quotient.mkₐ ℚ _
  obtain ⟨h1, h2, -, -⟩ := mk_equations u q fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)
  have hl : ∀ i j, TensorProduct.map q.toLinearMap q.toLinearMap
      (comul (R := ℚ) (u i j ⊗ₜ[ℚ] (1 : A))) =
        q (u i 0 ⊗ₜ 1) ⊗ₜ q (u 0 j ⊗ₜ 1) + q (u i 1 ⊗ₜ 1) ⊗ₜ q (u 1 j ⊗ₜ 1) := fun i j => by
    rw [hu.comul_left, Fin.sum_univ_two, map_add]
    rfl
  have hr : ∀ i j, TensorProduct.map q.toLinearMap q.toLinearMap
      (comul (R := ℚ) ((1 : A) ⊗ₜ[ℚ] u i j)) =
        q (1 ⊗ₜ u i 0) ⊗ₜ q (1 ⊗ₜ u 0 j) + q (1 ⊗ₜ u i 1) ⊗ₜ q (1 ⊗ₜ u 1 j) := fun i j => by
    rw [hu.comul_right, Fin.sum_univ_two, map_add]
    rfl
  refine ⟨(hl 0 0).trans ?_, (hl 1 1).trans ?_, (hl 0 1).trans ?_, (hr 1 0).trans ?_⟩
  · rw [h1, tmul_zero, add_zero]
    rfl
  · rw [h1, zero_tmul, zero_add]
    rfl
  · rfl
  · rfl

end IsGLTwo

end ComplementaryLemmas

end
