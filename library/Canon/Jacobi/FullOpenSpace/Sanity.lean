import Canon.Jacobi.FullOpenSpace
import Canon.Lemmas.Jacobi.FullOpenExamples
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the space of all open Jacobi diagrams

A trivalent graph without legs has a class in the space, and the class of the theta graph is not
zero: the space of trivalent graphs of Le, Murakami and Ohtsuki is a direct summand. The legs
carry no names: two struts are one diagram however their four legs are numbered, and the tripod,
which is not zero as a graph on three named points, vanishes, because exchanging two of its legs
reverses the cyclic order at its vertex. The empty diagram, the strut and the theta graph are
linearly independent. A rotation of the half-edges at a vertex does not change a class; AS and IHX
hold for graphs on any finite sets; a function on graphs that respects the renamings, AS and IHX
extends to exactly one linear map.
-/

namespace Jacobi

namespace FullOpenSpaceTest

open FullOpenSpace OpenGraph

/-! ### Graphs without legs -/

/-- The theta graph, which has no leg, has a class that is not zero. -/
theorem of_theta_ne_zero : FullOpenSpace.of ℚ 2 0 theta ≠ 0 := by
  intro h
  have h1 := closedPart_of_theta (R := ℚ)
  rw [h, map_zero] at h1
  exact cls_theta_ne_zero ℚ h1.symm

/-- The combinations of trivalent graphs without legs, the space `A(∅)` of Le, Murakami and
Ohtsuki, form a direct summand of the space of all open diagrams: the map that reads a trivalent
graph as an open diagram has a left inverse, the part without legs. -/
theorem closedPart_ofSpace_eq (x : Space ℚ Empty) :
    closedPart ℚ (FullOpenSpace.ofSpace ℚ Empty x) = x :=
  closedPart_ofSpace x

/-- A trivalent graph is read as an open diagram injectively. -/
theorem ofSpace_empty_injective : Function.Injective (FullOpenSpace.ofSpace ℚ Empty) :=
  Function.LeftInverse.injective closedPart_ofSpace

/-! ### The legs carry no names -/

/-- Two struts on the legs `0, 1, 2, 3` are the same open diagram whether the struts join `0` to
`1` and `2` to `3`, or `0` to `2` and `1` to `3`. -/
theorem of_struts_eq :
    FullOpenSpace.of ℚ 0 4
        (struts (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) (by decide) (by decide)) =
      FullOpenSpace.of ℚ 0 4
        (struts (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) (by decide) (by decide)) := by
  rw [← of_rename 0 4 (struts (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) (by decide)
    (by decide)) (Equiv.refl _) (Equiv.swap 1 2)]
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · fin_cases l <;> rfl

/-- The tripod vanishes in the space of open diagrams: exchanging two legs, which have no names,
gives the same diagram and reverses the cyclic order at the vertex. -/
theorem of_tripod_eq_zero : FullOpenSpace.of ℚ 1 3 Diagram.tripod = 0 := by
  have h1 := of_swap_slots (R := ℚ) 1 3 Diagram.tripod 0 (by decide : (1 : Fin 3) ≠ 2)
  have h2 := of_rename (R := ℚ) 1 3 Diagram.tripod (Equiv.refl _) (Equiv.swap 1 2)
  have h3 : Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) =
      (Diagram.tripod.relabel (Equiv.refl _)).relabelLegs (Equiv.swap 1 2) := by
    refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases v; fin_cases i <;> rfl
    · fin_cases l <;> rfl
  rw [h3, h2] at h1
  have h4 : (2 : ℚ) • FullOpenSpace.of ℚ 1 3 Diagram.tripod = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h4).resolve_left (by norm_num)

/-- As a graph on three named points the tripod is not zero; it vanishes when the names of its
legs are forgotten. -/
theorem ofNamed_tripod :
    Space.of ℚ 1 Diagram.tripod ≠ 0 ∧
      FullOpenSpace.ofNamed ℚ 3 (Space.of ℚ 1 Diagram.tripod) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [← Diagram.cls_fin]
    exact cls_tripod_ne_zero ℚ
  · rw [ofNamed_of]
    exact of_tripod_eq_zero

/-- Forgetting the names of the legs does not depend on the names. -/
theorem ofNamed_relabelLegs (m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Space ℚ (Fin m)) :
    FullOpenSpace.ofNamed ℚ m (Space.relabelLegs ℚ σ x) = FullOpenSpace.ofNamed ℚ m x := by
  have h1 := ofSpace_eq_ofNamed (R := ℚ) (Equiv.refl (Fin m)) (Space.relabelLegs ℚ σ x)
  have h2 := ofSpace_eq_ofNamed (R := ℚ) (Equiv.refl (Fin m)) x
  rw [Space.relabelLegs_refl] at h1 h2
  rw [← h1, ← h2, ofSpace_relabelLegs]

/-! ### Classes that do not vanish -/

/-- The strut is not zero. -/
theorem of_strut_ne_zero : FullOpenSpace.of ℚ 0 2 strut ≠ 0 := by
  intro h
  have h1 := strutCoeff_of (R := ℚ) 1 0 2 strut
  rw [h, map_zero] at h1
  norm_num at h1

/-- The empty diagram, the strut and the theta graph are linearly independent. -/
theorem empty_strut_theta_independent (a b c : ℚ)
    (h : a • FullOpenSpace.of ℚ 0 0 empty + b • FullOpenSpace.of ℚ 0 2 strut
      + c • FullOpenSpace.of ℚ 2 0 theta = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    have h1 := congrArg (strutCoeff ℚ 0) h
    simpa using h1
  have hb : b = 0 := by
    have h1 := congrArg (strutCoeff ℚ 1) h
    simpa using h1
  subst ha hb
  rw [zero_smul, zero_smul, zero_add, zero_add] at h
  exact ⟨rfl, rfl, (smul_eq_zero.mp h).resolve_right of_theta_ne_zero⟩

/-! ### The relations -/

/-- A rotation of the three half-edges at a trivalent vertex does not change the class of a
graph: only the cyclic order at the vertex matters. -/
theorem of_rotate (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (v : Fin n) :
    FullOpenSpace.of ℚ n m (D.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) *
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) = FullOpenSpace.of ℚ n m D := by
  rw [Diagram.conj_mul, of_swap_slots _ _ _ _ (by decide), of_swap_slots _ _ _ _ (by decide),
    neg_neg]

/-- Reversing the cyclic order at a vertex of the theta graph changes the sign of its class. -/
theorem of_theta_reversed :
    FullOpenSpace.of ℚ 2 0 (theta.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2)))) =
      - FullOpenSpace.of ℚ 2 0 theta :=
  of_swap_slots 2 0 theta 0 (by decide)

/-- AS for a graph on any finite sets of vertices and legs. -/
theorem cls_reversed {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (D : Diagram V L) (v : V) :
    FullOpenSpace.cls ℚ (D.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))) =
      - FullOpenSpace.cls ℚ D :=
  cls_swap_slots D v (by decide)

/-- IHX for a graph on any finite sets of vertices and legs, at an edge that joins slot `0` of
`v` to slot `0` of `w`: the graph is the sum of the two graphs in which slot `2` of `v` has
exchanged its partner with slot `1`, respectively slot `2`, of `w`. -/
theorem cls_ihx_any {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (D : Diagram V L) {v w : V} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    FullOpenSpace.cls ℚ D =
      FullOpenSpace.cls ℚ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        FullOpenSpace.cls ℚ (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) :=
  cls_ihx D hvw h

/-- The class of a graph does not depend on the names of its vertices and legs. -/
theorem cls_renamed {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    FullOpenSpace.cls ℚ ((D.relabel f).relabelLegs g) = FullOpenSpace.cls ℚ D :=
  cls_rename D f g

/-- A function on graphs that respects the renaming of vertices and legs, AS and IHX extends to
exactly one linear map on the space of open diagrams: the relations kill nothing else. -/
theorem existsUnique_lift {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : ∀ n m, Diagram (Fin n) (Fin m) → M)
    (hren : ∀ n m D (e : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m)),
      f n m ((D.relabel e).relabelLegs g) = f n m D)
    (has : ∀ n m D (v : Fin n) (i j : Fin 3), i ≠ j →
      f n m (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - f n m D)
    (hihx : ∀ n m D (v w : Fin n), v ≠ w → D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) →
      f n m D = f n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
        + f n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) :
    ∃! φ : FullOpenSpace ℚ →ₗ[ℚ] M, ∀ n m D, φ (FullOpenSpace.of ℚ n m D) = f n m D :=
  ⟨lift f hren has hihx, fun n m D => lift_of f hren has hihx n m D,
    fun φ hφ => hom_ext fun n m D => by rw [hφ, lift_of]⟩

end FullOpenSpaceTest

end Jacobi
