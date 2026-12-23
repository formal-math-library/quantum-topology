import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.BigOperators

/-!
# The local ideal of the locus with a non-vanishing section

Let `A` be a matrix over a local ring `R` whose reduction has a kernel spanned by one vector. There
is a proper finitely generated ideal `I` which kills every kernel vector over every `R`-algebra,
while over `R ⧸ I` the matrix has a kernel vector with a unit coordinate where that vector has one.
Applied to the first differential of a perfect complex computing the sections of a family of line
bundles, `V(I)` is the seesaw subscheme near the point.

## Main results

* `Matrix.exists_kernelLocus`.
-/

namespace Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R] {m n : Type*} [Fintype m] [Fintype n]

/-- The ideal of the locus where a matrix whose reduction has a one-dimensional kernel keeps a
kernel vector. -/
theorem exists_kernelLocus (A : Matrix m n R) (j : n)
    (h₁ : ∃ v : n → R, v j = 1 ∧ ∀ a, (A *ᵥ v) a ∈ IsLocalRing.maximalIdeal R)
    (h₂ : ∀ v : n → IsLocalRing.ResidueField R,
      (A.map (IsLocalRing.residue R)) *ᵥ v = 0 → v j = 0 → v = 0) :
    ∃ (I : Ideal R) (c : n → R), I.FG ∧ I ≤ IsLocalRing.maximalIdeal R ∧ c j = 1 ∧
      (∀ a, (A *ᵥ c) a ∈ I) ∧
      ∀ (S : Type _) [CommRing S] (f : R →+* S) (v : n → S),
        A.map f *ᵥ v = 0 → ∀ a ∈ I, ∀ i, f a * v i = 0 := by
  classical
  obtain ⟨v₀, hv₀, hv₀A⟩ := h₁
  let d : (m → R) →ₗ[R] (n → R) := Aᵀ.mulVecLin
  let W : Submodule R (n → R) := LinearMap.range d
  let ej : n → R := Pi.single j 1
  -- the fibre at the closed point sees only the coordinate `j`, so that coordinate spans
  have hspan : W ⊔ R ∙ ej = ⊤ := by
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := IsLocalRing.maximalIdeal R) Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_)
    intro w _
    let k := IsLocalRing.ResidueField R
    let π : (n → R) →+ (n → k) := (IsLocalRing.residue R).toAddMonoidHom.compLeft n
    let M : Submodule k (n → k) :=
      Submodule.span k (π '' (W ⊔ R ∙ ej : Submodule R (n → R)))
    have hM : M = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ, hφM⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.2 hne)
      let v : n → k := fun i => φ (Pi.single i 1)
      have hval : ∀ u : n → k, φ u = ∑ i, u i * v i := fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u]
        simp [v]
      have hrow : (A.map (IsLocalRing.residue R)) *ᵥ v = 0 := by
        funext a
        have h : φ (π (d (Pi.single a 1))) = 0 :=
          hφM (Submodule.subset_span ⟨_, Submodule.mem_sup_left ⟨_, rfl⟩, rfl⟩)
        rw [hval] at h
        simpa [π, d, mulVec, dotProduct, mulVec_single] using h
      have hj : v j = 0 := by
        have h : φ (π ej) = 0 := hφM (Submodule.subset_span
          ⟨_, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), rfl⟩)
        rw [hval] at h
        simpa [π, ej, Pi.single_apply, apply_ite (IsLocalRing.residue R)] using h
      refine hφ (LinearMap.ext fun u => ?_)
      rw [hval, h₂ v hrow hj]
      simp
    have hlift : ∀ u ∈ M, ∃ y ∈ (W ⊔ R ∙ ej : Submodule R (n → R)), π y = u := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y, hy, rfl⟩ := hu
        exact ⟨y, hy, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero π⟩
      | add u u' _ _ hu hu' =>
        obtain ⟨y, hy, rfl⟩ := hu
        obtain ⟨y', hy', rfl⟩ := hu'
        exact ⟨y + y', add_mem hy hy', map_add π y y'⟩
      | smul r u _ hu =>
        obtain ⟨y, hy, rfl⟩ := hu
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
        exact ⟨r • y, Submodule.smul_mem _ r hy, funext fun i => by simp [π]⟩
    obtain ⟨y, hy, hyw⟩ := hlift (π w) (hM ▸ Submodule.mem_top)
    refine Submodule.mem_sup.2 ⟨y, hy, w - y, ?_, by abel⟩
    rw [pi_eq_sum_univ' (w - y)]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrFun hyw i
    simp only [π, AddMonoidHom.compLeft_apply, Function.comp_apply] at this
    change IsLocalRing.residue R ((w - y) i) = 0
    simp [Pi.sub_apply, map_sub, show IsLocalRing.residue R (y i) = IsLocalRing.residue R (w i)
      from this]
  have hmem : ∀ i, ∃ c : R, Pi.single i 1 - c • ej ∈ W := fun i => by
    have h : Pi.single i (1 : R) ∈ W ⊔ R ∙ ej := hspan ▸ Submodule.mem_top
    obtain ⟨w, hw, u, hu, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨c, by rwa [← e, add_sub_cancel_right]⟩
  choose c hc using hmem
  let c' : n → R := Function.update c j 1
  have hc' : ∀ i, Pi.single i 1 - c' i • ej ∈ W := fun i => by
    by_cases h : i = j
    · subst h
      simp [c', ej]
    · simpa [c', Function.update_of_ne h] using hc i
  -- the ideal is generated by the values of the rows on the vector `c'`
  refine ⟨Ideal.span (Set.range (A *ᵥ c')), c', Submodule.fg_span (Set.finite_range _), ?_,
    Function.update_self j 1 c, fun a => Ideal.subset_span ⟨a, rfl⟩, fun S _ f v hv a ha i => ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    have key : ∀ w ∈ W, (∑ i, w i * v₀ i) ∈ IsLocalRing.maximalIdeal R := by
      rintro _ ⟨z, rfl⟩
      have : (∑ i, d z i * v₀ i) = ∑ b, z b * (A *ᵥ v₀) b := by
        simp only [d, mulVecLin_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_comm, mul_left_comm]
      rw [this]
      exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (hv₀A b)
    have hci : ∀ i, c' i - v₀ i ∈ IsLocalRing.maximalIdeal R := fun i => by
      have h := key _ (hc' i)
      rw [← neg_mem_iff]
      simpa [ej, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, hv₀] using h
    have : (A *ᵥ c') a = (A *ᵥ v₀) a + ∑ i, A a i * (c' i - v₀ i) := by
      simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (hv₀A a) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hci i))
  · have key : ∀ w ∈ W, ∑ i, f (w i) * v i = 0 := by
      rintro _ ⟨z, rfl⟩
      have : ∑ i, f (d z i) * v i = ∑ b, f (z b) * (A.map f *ᵥ v) b := by
        simp only [d, mulVecLin_apply, mulVec, dotProduct, transpose_apply, map_sum, map_mul,
          Finset.sum_mul, Finset.mul_sum, map_apply]
        rw [Finset.sum_comm]
        simp only [mul_comm, mul_left_comm]
      rw [this, hv]
      simp
    have hvi : ∀ i, v i = f (c' i) * v j := fun i => by
      have h := key _ (hc' i)
      simpa [ej, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero,
        apply_ite f] using h
    suffices h : f a * v j = 0 by rw [hvi i, mul_left_comm, h, mul_zero]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨a, rfl⟩ := ha
      have h : f ((A *ᵥ c') a) * v j = (A.map f *ᵥ v) a := by
        simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hvi i, mul_assoc]
      rw [h, hv]
      rfl
    | zero => rw [map_zero, zero_mul]
    | add a b _ _ ha hb => rw [map_add, add_mul, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, map_mul, mul_assoc, ha, mul_zero]

end Matrix
