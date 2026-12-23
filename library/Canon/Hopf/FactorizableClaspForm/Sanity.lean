/-
Tests for the clasp form of a factorizable ribbon Hopf algebra.
-/
import Canon.Hopf.FactorizableClaspForm
import Canon.Hopf.Clasp.Sanity
import Canon.Lemmas.Hopf.ClaspBases

/-!
# Tests for the clasp form of a factorizable ribbon Hopf algebra

* Link with `Hopf.IsClaspForm`: `L` is the clasp form of the factorizable ribbon Hopf algebra
  `(A, R, v)` exactly when `v` is a ribbon element for `R` and `L` is a clasp form for `R`; a
  ribbon Hopf algebra with a clasp form is factorizable.
* Non-degeneracy guarantees that exactly one clasp form exists: if `v` is a ribbon element for
  `R` and the clasp element is a sum over two bases, there is exactly one such `L`.
* In coordinates: if `c = ∑ i, c' i ⊗ c'' i`, then `∑ i, L (x, c' i) c'' i = x` and
  `∑ i, L (c'' i, x) c' i = x`, and `L (c'' j, c' i) = δ_ij`.
* First properties: `L (1, ·)` is the counit; the algebra is finite-dimensional; `R` is a
  universal R-matrix.
* Examples: the ground field with `R = 1 ⊗ 1`, `v = 1` and the multiplication; the group algebra
  of `ℤ/3` with the R-matrix of a primitive cube root of unity `ζ`, where the clasp form exists,
  is unique and has `L (g, g^b) = ζ^b`.
* Non-examples: on the ground field `v = 2` is not a ribbon element; Sweedler's algebra with
  `R = 1 ⊗ 1` has no clasp form; the zero form is not the clasp form of the group algebra of
  `ℤ/3`.
-/

namespace Hopf.FactorizableClaspFormSanity

open Coalgebra HopfAlgebra TensorProduct

section General

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- **Link with clasp forms.**  The form `L` is the clasp form of the factorizable ribbon Hopf
algebra `(A, R, v)` exactly when `v` is a ribbon element for `R` and `L` is a clasp form for `R`:
a clasp form makes the algebra finite-dimensional and the clasp element non-degenerate, so that
a ribbon Hopf algebra with a clasp form is factorizable. -/
theorem isFactorizableClaspForm_iff {R : A ⊗[k] A} {v : A} {L : A →ₗ[k] A →ₗ[k] k} :
    IsFactorizableClaspForm k R v L ↔ IsRibbonElement k R v ∧ IsClaspForm k R L :=
  ⟨fun h => ⟨h.isRibbonElement, h.isClaspForm⟩, fun ⟨hv, hL⟩ => ⟨hv, hL.exists_bases, hL⟩⟩

/-- The clasp form of a factorizable ribbon Hopf algebra is unique. -/
theorem eq_of_isFactorizableClaspForm {R : A ⊗[k] A} {v : A} {L L' : A →ₗ[k] A →ₗ[k] k}
    (h : IsFactorizableClaspForm k R v L) (h' : IsFactorizableClaspForm k R v L') : L = L' :=
  h.isClaspForm.unique h'.isClaspForm

/-- **Non-degeneracy guarantees that exactly one clasp form exists.**  If `v` is a ribbon
element for `R` and the clasp element is a sum `∑ i, c' i ⊗ c'' i` over two bases, there is
exactly one clasp form. -/
theorem existsUnique_of_bases {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) {ι : Type}
    [Fintype ι] (c' c'' : Module.Basis ι k A) (hc : claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i) :
    ∃! L : A →ₗ[k] A →ₗ[k] k, IsFactorizableClaspForm k R v L :=
  ⟨basesForm c' c'', ⟨hv, ⟨ι, inferInstance, c', c'', hc⟩, isClaspForm_basesForm c' c'' hc⟩,
    fun _ hL => hL.isClaspForm.unique (isClaspForm_basesForm c' c'' hc)⟩

/-- **The two identities in coordinates.**  If the clasp element is `∑ i, c' i ⊗ c'' i`, the
clasp form satisfies `∑ i, L (x, c' i) c'' i = x` and `∑ i, L (c'' i, x) c' i = x`. -/
theorem sum_apply_smul {R : A ⊗[k] A} {v : A} {L : A →ₗ[k] A →ₗ[k] k}
    (h : IsFactorizableClaspForm k R v L) {ι : Type*} [Fintype ι] (c' c'' : ι → A)
    (hc : claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i) (x : A) :
    ∑ i, L x (c' i) • c'' i = x ∧ ∑ i, L (c'' i) x • c' i = x := by
  have h1 := (h.isClaspForm x).1
  have h2 := (h.isClaspForm x).2
  rw [hc] at h1 h2
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.flip_apply]
    at h2
  exact ⟨h1, h2⟩

/-- The clasp form makes the two bases of the clasp element dual to each other:
`L (c'' j, c' i) = δ_ij`. -/
theorem apply_basis {R : A ⊗[k] A} {v : A} {L : A →ₗ[k] A →ₗ[k] k}
    (h : IsFactorizableClaspForm k R v L) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c' c'' : Module.Basis ι k A) (hc : claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i) (i j : ι) :
    L (c'' j) (c' i) = if i = j then 1 else 0 :=
  ClaspSanity.apply_eq_ite_of_isClaspForm h.isClaspForm c' c'' hc c''.linearIndependent i j

/-- The clasp form with `1` in its first argument is the counit: `L (1, y) = ε (y)`. -/
theorem apply_one {R : A ⊗[k] A} {v : A} {L : A →ₗ[k] A →ₗ[k] k}
    (h : IsFactorizableClaspForm k R v L) : L 1 = counit (R := k) (A := A) := by
  apply h.isClaspForm.bijective.1
  show TensorProduct.lid k A ((L 1).rTensor A (claspElement k R)) =
    TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A (claspElement k R))
  rw [(h.isClaspForm 1).1,
    (ClaspSanity.counit_claspElement h.isRibbonElement.toIsUniversalRMatrix).1]

/-- A factorizable ribbon Hopf algebra is finite-dimensional and quasitriangular. -/
theorem finite_and_isUniversalRMatrix {R : A ⊗[k] A} {v : A} {L : A →ₗ[k] A →ₗ[k] k}
    (h : IsFactorizableClaspForm k R v L) : Module.Finite k A ∧ IsUniversalRMatrix k R := by
  obtain ⟨ι, _, c', -, -⟩ := h.nondegenerate
  exact ⟨Module.Finite.of_basis c', h.isRibbonElement.toIsUniversalRMatrix⟩

end General

section GroundField

/-- **Example.**  The ground field, with `R = 1 ⊗ 1` and `v = 1`, is a factorizable ribbon Hopf
algebra, and its clasp form is the multiplication. -/
theorem isFactorizableClaspForm_self {k : Type*} [Field k] :
    IsFactorizableClaspForm k (1 : k ⊗[k] k) 1 (LinearMap.mul k k) := by
  refine ⟨isRibbonElement_one_iff.mpr ⟨isUniversalRMatrix_one_iff.mpr fun x => ?_, ?_⟩,
    ⟨Unit, inferInstance, Module.Basis.singleton Unit k, Module.Basis.singleton Unit k, ?_⟩,
    ClaspSanity.isClaspForm_self⟩
  · simpa using TensorProduct.smul_tmul x (1 : k) (1 : k)
  · simp [Algebra.TensorProduct.one_def]
  · rw [Hopf.claspElement_one]
    simp [Algebra.TensorProduct.one_def]

/-- **Non-example.**  On the field of rational numbers with `R = 1 ⊗ 1`, the element `2` is not
a ribbon element, as `ε (2) ≠ 1`: the multiplication, which satisfies the two identities, is not
the clasp form of a ribbon Hopf algebra with `v = 2`. -/
theorem not_isFactorizableClaspForm_two :
    ¬ IsFactorizableClaspForm ℚ (1 : ℚ ⊗[ℚ] ℚ) 2 (LinearMap.mul ℚ ℚ) := by
  intro h
  have h1 := h.isRibbonElement.counit_eq
  norm_num at h1

/-- **Non-example.**  Sweedler's algebra with `R = 1 ⊗ 1` has no clasp form, whatever `v`. -/
theorem not_isFactorizableClaspForm_sweedler (v : Sweedler ℚ)
    (L : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ) :
    ¬ IsFactorizableClaspForm ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ) v L :=
  fun h => ClaspSanity.not_isClaspForm_sweedler L h.isClaspForm

end GroundField

section CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- **Example.**  The group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of
a primitive cube root of unity `ζ` and the ribbon element `v = u` is a factorizable ribbon Hopf
algebra: it has exactly one clasp form. -/
theorem existsUnique_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃! L : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k]
        MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k,
      IsFactorizableClaspForm k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) L := by
  obtain ⟨ι, _, c', c'', hc⟩ := CyclicThree.exists_bases_claspElement_rMatrix_gen hζ
  exact existsUnique_of_bases (CyclicThree.isRibbonElement_drinfeldElement_rMatrix_gen hζ)
    c' c'' hc

/-- **Values.**  The clasp form of the group algebra of `ℤ/3` has `L (g, g^b) = ζ^b`:
`L (g, 1) = 1`, `L (g, g) = ζ` and `L (g, g²) = ζ²`. -/
theorem apply_gen_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (L : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k]
      MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k)
    (h : IsFactorizableClaspForm k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) L) :
    L (CyclicThree.gen k) 1 = 1 ∧ L (CyclicThree.gen k) (CyclicThree.gen k) = ζ ∧
      L (CyclicThree.gen k) (CyclicThree.gen k ^ 2) = ζ ^ 2 := by
  have h1 := (h.isClaspForm (CyclicThree.gen k)).1
  rw [ClaspSanity.claspElement_cyclicThree hζ] at h1
  exact CyclicThree.apply_of_lid_rTensor_rMatrix_gen_eq_gen hζ _ h1

/-- **Non-example.**  The zero form is not the clasp form of the group algebra of `ℤ/3`. -/
theorem not_isFactorizableClaspForm_zero {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ IsFactorizableClaspForm k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) 0 := by
  intro h
  have h1 := (apply_gen_cyclicThree hζ 0 h).1
  simp at h1

end CyclicThree

end Hopf.FactorizableClaspFormSanity
