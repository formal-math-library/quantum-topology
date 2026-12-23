/-
From the parities of the ends of moduli spaces of triangles and rectangles to identities of maps.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.LinearCombination

/-!
# Algebra of triangle and rectangle counts over the field with two elements

The complexes are spanned by finite sets of generators, and a map is known through its entries,
its coefficients at the pairs of generators.  The count of the ends of a one-dimensional moduli
space says that a sum of products of entries vanishes.  The results here turn these identities
into the chain map, homotopy and associativity equations of Ozsváth and Szabó's Theorem 8.12,
Proposition 8.13 and Theorem 8.16, and turn a bound on the levels of the non-zero entries into
the statement that a filtration is kept.

## Main results

* `FloerAnalysis.exists_linearMap_two`, `FloerAnalysis.exists_linearMap_three`: maps with
  prescribed entries.
* `FloerAnalysis.chainMap_of_entries`, `FloerAnalysis.homotopy_of_entries`,
  `FloerAnalysis.associativity_of_entries`: the three equations from the end identities.
* `FloerAnalysis.mem_supported_of_entries_le`, `FloerAnalysis.apply_tmul_mem_supported`: entries
  that do not raise levels give maps that do not raise them.
-/

open scoped TensorProduct
open Finsupp (single)

namespace FloerAnalysis

section Expansion

variable {A B C P : Type*} [Fintype A]

/-- A linear map from a space spanned by finitely many generators is read off from its values on
the generators. -/
theorem apply_eq_sum_entries (T : (A →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)) (v : A →₀ ZMod 2)
    (p : P) : T v p = ∑ x, v x * T (single x 1) p := by
  classical
  have hv : ∑ x, v x • single x 1 = v := by
    ext a
    simp
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]

/-- The expansion of a map of two variables in its first one. -/
theorem apply_tmul_left_eq_sum {W : Type*} [AddCommMonoid W] [Module (ZMod 2) W]
    (f : (A →₀ ZMod 2) ⊗[ZMod 2] W →ₗ[ZMod 2] (P →₀ ZMod 2))
    (v : A →₀ ZMod 2) (w : W) (p : P) :
    f (v ⊗ₜ w) p = ∑ x, v x * f (single x 1 ⊗ₜ w) p :=
  apply_eq_sum_entries (f.comp ((TensorProduct.mk (ZMod 2) _ _).flip w)) v p

/-- The expansion of a map of two variables in its second one. -/
theorem apply_tmul_right_eq_sum {W : Type*} [AddCommMonoid W] [Module (ZMod 2) W]
    (f : W ⊗[ZMod 2] (A →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))
    (w : W) (v : A →₀ ZMod 2) (p : P) :
    f (w ⊗ₜ v) p = ∑ x, v x * f (w ⊗ₜ single x 1) p :=
  apply_eq_sum_entries (f.comp (TensorProduct.mk (ZMod 2) _ _ w)) v p

/-- Linear maps on a tensor product of two spanned spaces are equal when their entries are. -/
theorem ext_entries_two
    {f g : (B →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    (h : ∀ x y p, f (single x 1 ⊗ₜ single y 1) p = g (single x 1 ⊗ₜ single y 1) p) : f = g := by
  ext x y p
  exact h x y p

/-- Linear maps on a tensor product of three spanned spaces are equal when their entries are. -/
theorem ext_entries_three {D : Type*}
    {f g : ((B →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2)) ⊗[ZMod 2] (D →₀ ZMod 2) →ₗ[ZMod 2]
      (P →₀ ZMod 2)}
    (h : ∀ x y z p, f ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p =
      g ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p) : f = g := by
  ext x y z p
  exact h x y z p

end Expansion

section Existence

variable {A B C P : Type*} [Finite P]

/-- There is a map of two variables with prescribed entries, for instance the count of
triangles. -/
theorem exists_linearMap_two (n : A → B → P → ZMod 2) :
    ∃ f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2),
      ∀ x y p, f (single x 1 ⊗ₜ single y 1) p = n x y p := by
  refine ⟨(Finsupp.linearCombination (ZMod 2) fun q : A × B =>
    Finsupp.equivFunOnFinite.symm (n q.1 q.2)).comp
      (finsuppTensorFinsupp' (ZMod 2) A B).toLinearMap, fun x y p => ?_⟩
  simp [finsuppTensorFinsupp'_single_tmul_single]

/-- There is a map of three variables with prescribed entries, for instance the count of
rectangles. -/
theorem exists_linearMap_three (n : A → B → C → P → ZMod 2) :
    ∃ f : ((A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2)) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2]
        (P →₀ ZMod 2),
      ∀ x y z p, f ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p = n x y z p := by
  obtain ⟨f, hf⟩ := exists_linearMap_two fun (q : A × B) (z : C) p => n q.1 q.2 z p
  refine ⟨f.comp ((finsuppTensorFinsupp' (ZMod 2) A B).toLinearMap.rTensor _),
    fun x y z p => ?_⟩
  simp [finsuppTensorFinsupp'_single_tmul_single, hf]

end Existence

/-- Over the field with two elements a sum of two terms vanishes exactly when they are equal. -/
theorem zmodTwo_eq_iff (a b : ZMod 2) : a = b ↔ a + b = 0 := by
  revert a b; decide

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  (dA : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)) (dB : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
  (dC : (C →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2))

/-- The chain map equation from the three kinds of ends of the moduli spaces of triangles of
index one: a strip breaks off at one of the three vertices. -/
theorem chainMap_of_entries
    (f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2))
    (h : ∀ x y w,
      (∑ x', dA (single x 1) x' * f (single x' 1 ⊗ₜ single y 1) w) +
        (∑ y', dB (single y 1) y' * f (single x 1 ⊗ₜ single y' 1) w) +
        ∑ w', f (single x 1 ⊗ₜ single y 1) w' * dC (single w' 1) w = 0) :
    dC.comp f = f.comp (dA.rTensor _ + dB.lTensor _) := by
  refine ext_entries_two fun x y w => ?_
  have h' := h x y w
  rw [← apply_tmul_left_eq_sum f, ← apply_tmul_right_eq_sum f, ← apply_eq_sum_entries dC] at h'
  rw [zmodTwo_eq_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_add, Finsupp.add_apply]
  linear_combination h'

/-- The homotopy equation from the ends of the moduli spaces of triangles of index zero in a
one-parameter family of structures: the two ends of the family and a strip breaking off a
triangle of index minus one at one of the three vertices. -/
theorem homotopy_of_entries
    (f₀ f₁ H : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2))
    (h : ∀ x y w, f₀ (single x 1 ⊗ₜ single y 1) w + f₁ (single x 1 ⊗ₜ single y 1) w +
      (∑ x', dA (single x 1) x' * H (single x' 1 ⊗ₜ single y 1) w) +
        (∑ y', dB (single y 1) y' * H (single x 1 ⊗ₜ single y' 1) w) +
        ∑ w', H (single x 1 ⊗ₜ single y 1) w' * dC (single w' 1) w = 0) :
    f₀ + f₁ = dC.comp H + H.comp (dA.rTensor _ + dB.lTensor _) := by
  refine ext_entries_two fun x y w => ?_
  have h' := h x y w
  rw [← apply_tmul_left_eq_sum H, ← apply_tmul_right_eq_sum H, ← apply_eq_sum_entries dC] at h'
  rw [zmodTwo_eq_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_add, Finsupp.add_apply]
  linear_combination h'

section Rectangles

variable {P U W : Type*} [Fintype P] [Fintype U] [Fintype W]
  (dP : (P →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))

/-- The associativity equation from the ends of the moduli spaces of rectangles of index one:
the two degenerations of the rectangle into pairs of triangles, and a strip breaking off at one
of the four vertices. -/
theorem associativity_of_entries
    (f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (W →₀ ZMod 2))
    (g : (W →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))
    (k : (B →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2] (U →₀ ZMod 2))
    (l : (A →₀ ZMod 2) ⊗[ZMod 2] (U →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))
    (R : ((A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2)) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2]
      (P →₀ ZMod 2))
    (h : ∀ x y z p,
      (∑ w, f (single x 1 ⊗ₜ single y 1) w * g (single w 1 ⊗ₜ single z 1) p) +
      (∑ u, k (single y 1 ⊗ₜ single z 1) u * l (single x 1 ⊗ₜ single u 1) p) +
      (∑ x', dA (single x 1) x' * R ((single x' 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p) +
      (∑ y', dB (single y 1) y' * R ((single x 1 ⊗ₜ single y' 1) ⊗ₜ single z 1) p) +
      (∑ z', dC (single z 1) z' * R ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z' 1) p) +
      ∑ p', R ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p' * dP (single p' 1) p = 0) :
    g.comp (f.rTensor _) + (l.comp (k.lTensor _)).comp
        (TensorProduct.assoc (ZMod 2) (A →₀ ZMod 2) (B →₀ ZMod 2) (C →₀ ZMod 2)).toLinearMap =
      dP.comp R + R.comp ((dA.rTensor _ + dB.lTensor _).rTensor _ + dC.lTensor _) := by
  refine ext_entries_three fun x y z p => ?_
  have h' := h x y z p
  let Ra := R.comp ((TensorProduct.mk (ZMod 2) _ _).flip (single z 1))
  have hRa : ∀ v, Ra v = R (v ⊗ₜ single z 1) := fun v => rfl
  simp only [← hRa] at h'
  rw [← apply_tmul_left_eq_sum g, ← apply_tmul_right_eq_sum l, ← apply_tmul_left_eq_sum Ra,
    ← apply_tmul_right_eq_sum Ra] at h'
  simp only [hRa] at h'
  rw [← apply_tmul_right_eq_sum R, ← apply_eq_sum_entries dP] at h'
  rw [zmodTwo_eq_iff]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul, map_add,
    TensorProduct.add_tmul, Finsupp.add_apply]
  linear_combination h'

end Rectangles

section Levels

variable {A B P Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

/-- A map whose non-zero entries do not raise the level keeps every level of the filtration. -/
theorem mem_supported_of_entries_le {Λ : Type*} [Preorder Λ] (LA : A → Λ) (LP : P → Λ)
    (T : (A →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))
    (h : ∀ x p, T (single x 1) p ≠ 0 → LP p ≤ LA x) (s : Λ)
    {v : A →₀ ZMod 2} (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | LA x ≤ s}) :
    T v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | LP p ≤ s} := by
  classical
  rw [Finsupp.mem_supported'] at hv ⊢
  intro p hp
  rw [← Finsupp.sum_single v, map_finsuppSum]
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxs : LA x ≤ s := by
    by_contra hc
    exact (Finsupp.mem_support_iff.1 hx) (hv x hc)
  have h0 : T (single x 1) p = 0 := by
    by_contra hc
    exact hp (le_trans (h x p hc) hxs)
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, h0, smul_zero]

/-- A map of two variables whose non-zero entries satisfy `level ≤ sum of the two levels` sends a
product of chains of levels `≤ s` and `≤ t` to a chain of level `≤ s + t`. -/
theorem apply_tmul_mem_supported (LA : A → Λ) (LB : B → Λ) (LP : P → Λ)
    (f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2))
    (h : ∀ x y p, f (single x 1 ⊗ₜ single y 1) p ≠ 0 → LP p ≤ LA x + LB y) (s t : Λ)
    {v : A →₀ ZMod 2} (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | LA x ≤ s})
    {w : B →₀ ZMod 2} (hw : w ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y | LB y ≤ t}) :
    f (v ⊗ₜ w) ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | LP p ≤ s + t} := by
  refine mem_supported_of_entries_le (fun y => s + LB y) LP
    (f.comp (TensorProduct.mk (ZMod 2) _ _ v)) (fun y p hy => ?_) (s + t) ?_
  · by_contra hc
    refine hy ?_
    exact (Finsupp.mem_supported' _ _).1 (mem_supported_of_entries_le (fun x => LA x + LB y) LP
      (f.comp ((TensorProduct.mk (ZMod 2) _ _).flip (single y 1)))
      (fun x p hx => h x y p hx) (s + LB y)
      (Finsupp.supported_mono (fun x (hx : LA x ≤ s) => by
        change LA x + LB y ≤ s + LB y; gcongr) hv)) p hc
  · exact Finsupp.supported_mono (fun y (hy : LB y ≤ t) => by
      change s + LB y ≤ s + t; gcongr) hw

end Levels

/-- A finite sum over pieces of moduli spaces vanishes when it vanishes over every class that
the pieces glue to. -/
theorem sum_eq_zero_of_fiberwise {ι κ R : Type*} [Fintype ι] [DecidableEq κ] [AddCommMonoid R]
    (glue : ι → κ) (n : ι → R)
    (h : ∀ k, ∑ i with glue i = k, n i = 0) : ∑ i, n i = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image glue)
    (fun i hi => Finset.mem_image_of_mem glue hi) n]
  exact Finset.sum_eq_zero fun k _ => h k

end FloerAnalysis
