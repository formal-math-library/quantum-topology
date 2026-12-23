import Canon.ColoredJones.MultilinearExtension
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-!
# The coloured Jones polynomial on the representation ring, by its universal property

The coloured Jones polynomial `J_L(y_1, …, y_p)` on elements of the representation ring of quantum
`sl₂` is described by two properties: it is linear in each colour over the ring of scalars, and on
the classes `V_{n_1}, …, V_{n_p}` of irreducible representations it is the coloured Jones function
of `L` at the dimensions `n_i + 1`.  This file proves that `ColoredJones.multilinearExtension` has
the two properties and is the only map that has them.

## Main results

* `ColoredJones.eq_multilinearExtension_iff`: the two properties characterise the extension.
-/

open LaurentPolynomial

namespace ColoredJones

variable {B : Type*} [CommRing B] [Algebra ℤ[T;T⁻¹] B] {A : Subring B} {R : Type*} [Ring R]
  [Algebra A R] {V : ℕ → R} (hV : QuantumSl2.IsRepresentationRing A V) {p : ℕ}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}

/-- The coloured Jones polynomial on the representation ring is linear in each colour, and its
values on the classes of irreducible representations are those of the coloured Jones function. -/
theorem exists_multilinearMap_eq_multilinearExtension {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (hJ : IsColoredJonesFunction L J) :
    ∃ F : MultilinearMap A (fun _ : Fin p => R) B, ⇑F = multilinearExtension hV L ∧
      ∀ n : Fin p → ℕ, F (fun i => V (n i)) = algebraMap ℤ[T;T⁻¹] B (J fun i => n i + 1) := by
  classical
  have hL : linkFunction L = J :=
    (IsColoredJonesFunction.existsUnique L).unique
      (IsColoredJonesFunction.existsUnique L).choose_spec.1 hJ
  let b := Module.Basis.mk hV.linearIndependent hV.span_range.ge
  refine ⟨(MultilinearMap.fromDFinsuppEquiv (fun _ : Fin p => ℕ) A fun n =>
    MultilinearMap.mkPiRing A (Fin p)
      (algebraMap ℤ[T;T⁻¹] B (J fun i => n i + 1))).compLinearMap fun _ =>
        (finsuppLequivDFinsupp A).toLinearMap ∘ₗ b.repr.toLinearMap,
    funext fun y => ?_, fun n => ?_⟩
  · rw [MultilinearMap.compLinearMap_apply, MultilinearMap.fromDFinsuppEquiv_apply,
      multilinearExtension, hL]
    refine Finset.sum_congr ?_ fun n _ => ?_
    · congr 1
      funext i
      ext k
      simp [b]
    · simp [b, Subring.smul_def]
  · have hb (k : ℕ) : b.repr (V k) = Finsupp.single k 1 := by
      rw [← b.repr_self k, Module.Basis.mk_apply]
    simp [hb]

/-- The coloured Jones polynomial on the representation ring is the only map that is linear in
each colour and takes on the classes `V_{n_1}, …, V_{n_p}` of irreducible representations the value
of the coloured Jones function of the framed link at the dimensions `n_i + 1`. -/
theorem eq_multilinearExtension_iff {J : (Fin p → ℕ) → ℤ[T;T⁻¹]} (hJ : IsColoredJonesFunction L J)
    (f : (Fin p → R) → B) :
    f = multilinearExtension hV L ↔
      (∃ F : MultilinearMap A (fun _ : Fin p => R) B, ⇑F = f) ∧
        ∀ n : Fin p → ℕ, f (fun i => V (n i)) =
          algebraMap ℤ[T;T⁻¹] B (J fun i => n i + 1) := by
  obtain ⟨G, hG, hval⟩ := exists_multilinearMap_eq_multilinearExtension (B := B) hV hJ
  rw [← hG]
  refine ⟨fun h => h ▸ ⟨⟨G, rfl⟩, hval⟩, ?_⟩
  rintro ⟨⟨F, rfl⟩, hF⟩
  congr 1
  refine Module.Basis.ext_multilinear
    (fun _ => Module.Basis.mk hV.linearIndependent hV.span_range.ge) fun n => ?_
  simp only [Module.Basis.mk_apply]
  rw [hF, hval]

end ColoredJones
