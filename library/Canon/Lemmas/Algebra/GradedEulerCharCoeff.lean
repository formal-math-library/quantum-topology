/-
The coefficients of the graded Euler characteristic.
-/
import Canon.Lemmas.Algebra.GradedEulerChar
import Mathlib.Algebra.Homology.EulerCharacteristic

/-!
# The coefficients of the graded Euler characteristic

The graded Euler characteristic of a family of modules `H d s` collects the Euler characteristics
of the graded modules `d ↦ H d s` for all `s`: `Module.coeff_gradedEulerChar`.
-/

namespace Module

/-- **The coefficient of `t ^ s`** in the graded Euler characteristic of the modules `H d s`, only
finitely many of which have non-zero rank, is the Euler characteristic of the graded module
`d ↦ H d s`. -/
theorem coeff_gradedEulerChar {k : Type*} [Ring k] {A : Type*} (H : ℤ → A → Type*)
    [∀ d s, AddCommGroup (H d s)] [∀ d s, Module k (H d s)]
    (hH : {p : ℤ × A | finrank k (H p.1 p.2) ≠ 0}.Finite) (s : A) :
    (gradedEulerChar k H).coeff s =
      GradedObject.eulerChar (ComplexShape.up ℤ) fun d => ModuleCat.of k (H d s) := by
  classical
  let f : AddMonoidAlgebra ℤ A →+ ℤ :=
    (Finsupp.applyAddHom s).comp (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := A)).toAddMonoidHom
  have hf (p : ℤ × A) (c : ℤ) : f (.single p.2 c) = if p.2 = s then c else 0 :=
    Finsupp.single_apply
  refine (f.map_finsum (hH.subset (support_gradedEulerChar_term_subset H))).trans ?_
  rw [← finsum_mem_univ, ← finsum_mem_inter_support_eq' _ (Set.range fun d => (d, s)) Set.univ,
    finsum_mem_range fun a b h => congrArg Prod.fst h]
  · exact finsum_congr fun d => (hf _ _).trans (if_pos rfl)
  · intro p hp
    rw [Function.mem_support, hf] at hp
    exact iff_of_true ⟨p.1, Prod.ext rfl (by_contra fun h => hp (if_neg fun h' => h h'.symm))⟩
      trivial

end Module
