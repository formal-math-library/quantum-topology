import Canon.Lemmas.ComplementaryLemmas.Clifford.Normalizer
import Canon.Lemmas.ComplementaryLemmas.Clifford.Semilinear
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Descent of the even Clifford algebra along a quadratic extension

Let `L = F(√a)` be a quadratic extension, `Q` a quadratic form on a space `V` over `L` and `j` a
semilinear map of `V` with `Q(j x)` conjugate to `Q(x)`. Then `j` extends to the Clifford algebra,
and an `F`-algebra `E` of even fixed elements that contains all `x y + (j x) (j y)` is a form over
`F` of the even Clifford algebra: at a homomorphism from `L` to a field it spans the even part, and
it stays linearly independent.
-/

open Module CliffordAlgebra QuadraticAlgebra

noncomputable section

namespace ComplementaryLemmas.Clifford

variable {F : Type*} [Field F] {a : F} [Fact (∀ r, r ^ 2 ≠ a + 0 * r)] {V : Type*} [AddCommGroup V]
  [Module F V] [Module (QuadraticAlgebra F a 0) V] [IsScalarTower F (QuadraticAlgebra F a 0) V]
  {Q : QuadraticForm (QuadraticAlgebra F a 0) V} {j : V →ₛₗ[starRingEnd (QuadraticAlgebra F a 0)] V}
  (hj : ∀ x, Q (j x) = starRingEnd _ (Q x))

omit [Fact (∀ r, r ^ 2 ≠ a + 0 * r)] in
/-- The root `√a` is not zero. -/
theorem omega_ne_zero : (ω : QuadraticAlgebra F a 0) ≠ 0 := fun h => by
  simpa using congrArg QuadraticAlgebra.im h

/-- Elements of the Clifford algebra that are fixed by the conjugation and linearly independent over
`F` are linearly independent over `L`. -/
theorem linearIndependent_of_fixed [NeZero (2 : F)] {m : Type*} {x : m → CliffordAlgebra Q}
    (hx : LinearIndependent F x) (hσ : ∀ i, semilinearMap j hj (x i) = x i) :
    LinearIndependent (QuadraticAlgebra F a 0) x := by
  rw [linearIndependent_iff'] at hx ⊢
  intro s g hg
  have h1 : ∑ i ∈ s, star (g i) • x i = 0 := by
    have h := congrArg (semilinearMap j hj) hg
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [semilinearMap_smul, hσ]; rfl
  have h2 : ∀ i ∈ s, 2 * (g i).re = 0 := hx s (fun i => 2 * (g i).re) (by
    have h := congrArg₂ (· + ·) hg h1
    simp only [← Finset.sum_add_distrib, add_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, ← algebraMap_smul (QuadraticAlgebra F a 0)]
    congr 1
    ext <;> simp [two_mul])
  have h3 : ∀ i ∈ s, 2 * (g i).im = 0 := hx s (fun i => 2 * (g i).im) (by
    refine (smul_eq_zero.1 ?_).resolve_left (omega_ne_zero (a := a))
    have h := congrArg₂ (· - ·) hg h1
    simp only [← Finset.sum_sub_distrib, sub_zero] at h
    rw [← h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← algebraMap_smul (QuadraticAlgebra F a 0) (2 * (g i).im), smul_smul]
    congr 1
    ext <;> simp [two_mul])
  intro i hi
  ext
  · exact (mul_eq_zero.1 (h2 i hi)).resolve_left (NeZero.ne 2)
  · exact (mul_eq_zero.1 (h3 i hi)).resolve_left (NeZero.ne 2)

section Span

variable {K W : Type*} [Field K] [Invertible (2 : K)] {τ : QuadraticAlgebra F a 0 →+* K}
  [AddCommGroup W] [Module K W] {P : QuadraticForm K W} (f : V →ₛₗ[τ] W)
  (hf : ∀ x, P (f x) = τ (Q x)) {E : Subalgebra F (CliffordAlgebra Q)}

/-- The even Clifford algebra of `Q` over `K` is spanned by the image of an `F`-algebra of even
elements that contains all `x y + (j x) (j y)`. -/
theorem mem_span_iff_mem_even (hs : Submodule.span K (Set.range f) = ⊤)
    (hE : ∀ x ∈ E, involute x = x) (hE' : ∀ x y, ι Q x * ι Q y + ι Q (j x) * ι Q (j y) ∈ E)
    (y : CliffordAlgebra P) :
    y ∈ Submodule.span K (Set.range fun x : E => semilinearMap f hf x) ↔
      y ∈ CliffordAlgebra.even P := by
  constructor
  · intro hy
    refine Submodule.span_le (p := CliffordAlgebra.evenOdd P 0).2 ?_ hy
    rintro _ ⟨x, rfl⟩
    exact mem_even_iff.2 (by rw [← semilinearMap_involute, hE x x.2])
  set S := Submodule.span K (Set.range fun x : E => semilinearMap f hf x)
  have hS : ∀ x ∈ E, semilinearMap f hf x ∈ S := fun x hx => Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, rfl⟩ := h
        exact map_mul (semilinearMap f hf) (x : CliffordAlgebra Q) y ▸ hS _ (mul_mem x.2 y.2)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul t y _ hy => rw [mul_smul_comm]; exact S.smul_mem t hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | smul t x _ hx => rw [smul_mul_assoc]; exact S.smul_mem t hx
  have h1 : ∀ x y, ι P (f x) * ι P (f y) ∈ S := fun x y => by
    have h1 := hS _ (hE' x y)
    have h2 := hS _ (hE' ((ω : QuadraticAlgebra F a 0) • x) y)
    have h3 : starRingEnd (QuadraticAlgebra F a 0) ω = -ω := by
      ext <;> simp [starRingEnd_apply]
    have h0 : 2 * τ ω ≠ 0 := mul_ne_zero (Invertible.ne_zero 2)
      ((map_ne_zero τ).2 omega_ne_zero)
    simp only [map_add, map_mul, semilinearMap_ι, map_smulₛₗ, h3, map_neg, smul_mul_assoc,
      neg_smul, neg_mul, semilinearMap_smul, RingHom.id_apply] at h1 h2
    rw [← inv_smul_smul₀ h0 (ι P (f x) * ι P (f y))]
    refine S.smul_mem _ ?_
    convert add_mem (S.smul_mem (τ ω) h1) h2 using 1
    module
  have h2 : ∀ w w', ι P w * ι P w' ∈ S := fun w w' => by
    have hw : w ∈ Submodule.span K (Set.range f) := hs ▸ Submodule.mem_top
    have hw' : w' ∈ Submodule.span K (Set.range f) := hs ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      induction hw' using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, rfl⟩ := h
        exact h1 x y
      | zero => rw [map_zero, mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add, mul_add]; exact add_mem hy hz
      | smul t y _ hy => rw [map_smul, mul_smul_comm]; exact S.smul_mem t hy
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add x z _ _ hx hz => rw [map_add, add_mul]; exact add_mem hx hz
    | smul t x _ hx => rw [map_smul, smul_mul_assoc]; exact S.smul_mem t hx
  intro hy
  induction y, hy using even_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (semilinearMap f hf)]
    exact S.smul_mem r (hS 1 (one_mem E))
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul w w' x _ hx => exact hmul _ (h2 w w') _ hx

end Span

end ComplementaryLemmas.Clifford
