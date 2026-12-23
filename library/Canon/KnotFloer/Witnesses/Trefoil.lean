/-
Knot Floer homology, the genus and fibred knots, on the left-handed trefoil and the unknot.
-/
import Canon.Grid.Homology
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Canon.Knot.Fibred
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.TrefoilFibration
import Mathlib.Algebra.DirectSum.Module

/-!
# Knot Floer homology of the left-handed trefoil and of the unknot

The hat knot Floer homology of a knot of the 3-sphere is computed from a grid diagram presenting
it, as the grid homology with integer coefficients in which the variable of one column is set to
zero.  This file checks, on the `5 × 5` grid diagram of the left-handed trefoil and on the
`2 × 2` grid diagram of the unknot, with the column `0` and an arbitrary sign assignment, the
relations between this homology, the genus of the knot and the property of being fibred:

* the greatest Alexander grading in which the homology does not vanish is the genus of the knot
  (`1` for the trefoil, `0` for the unknot);
* both knots are fibred, and their homology in the top Alexander grading is infinite cyclic.

The `5 × 5` diagram presents the left-handed trefoil by `Grid.Diagram.presents_leftTrefoil`, and
sign assignments exist by `Grid.nonempty_signAssignment`.

## Main results

* `KnotFloer.presents_unknotTwo`: the `2 × 2` grid diagram presents the unknot.
* `KnotFloer.isGreatest_genus_leftTrefoil`, `KnotFloer.isGreatest_genus_unknot`: the genus is
  the greatest Alexander grading with non-zero homology.
* `KnotFloer.top_addEquiv_int_leftTrefoil`, `KnotFloer.top_addEquiv_int_unknot`: the homology in
  the Alexander grading of the genus is infinite cyclic.
* `KnotFloer.isFibred_leftTrefoil_iff`: the left-handed trefoil, a knot of genus one, is fibred
  and its homology in Alexander grading `1` is infinite cyclic.
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-! ### The grid homology of the two diagrams -/

/-- A direct sum of additive groups in which all summands but one are trivial is isomorphic to
the remaining summand. -/
theorem nonempty_directSum_addEquiv_of_subsingleton {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] (i₀ : ι) (h : ∀ i, i ≠ i₀ → Subsingleton (M i)) :
    Nonempty ((⨁ i, M i) ≃+ M i₀) :=
  ⟨{ toFun := fun x => x i₀
     invFun := DirectSum.of M i₀
     left_inv := fun x => by
       refine DFinsupp.ext fun i => ?_
       by_cases hi : i = i₀
       · subst hi
         exact DirectSum.of_eq_same i (x i)
       · have := h i hi
         exact Subsingleton.elim _ _
     right_inv := fun m => DirectSum.of_eq_same i₀ m
     map_add' := fun x y => DirectSum.add_apply x y i₀ }⟩

/-- A direct sum of trivial additive groups is trivial. -/
theorem subsingleton_directSum {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    (h : ∀ i, Subsingleton (M i)) : Subsingleton (⨁ i, M i) :=
  ⟨fun _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩

/-- For the `5 × 5` grid diagram of the left-handed trefoil, any sign assignment and the column
`0`: the direct sum over all Maslov gradings of the hat grid homology groups in Alexander grading
`1` is infinite cyclic. -/
theorem trefoilFive_top_addEquiv_int (S : Grid.SignAssignment 5) :
    Nonempty ((⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (1 : ℚ))
      ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_directSum_addEquiv_of_subsingleton
    (fun d : ℤ => Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (1 : ℚ)) 2
    (fun d hd => by
      rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
      exact Grid.Diagram.trefoilFive_blockedHomology_one_subsingleton ℤ S.sign d hd)
  have h2 : Nonempty
      (Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} 2 (fun _ => (1 : ℚ)) ≃ₗ[ℤ] ℤ) := by
    rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact Grid.Diagram.trefoilFive_blockedHomology_two_one ℤ S.sign
  obtain ⟨f⟩ := h2
  exact ⟨e.trans f.toAddEquiv⟩

/-- For the `5 × 5` grid diagram of the left-handed trefoil, any sign assignment and the column
`0`: the greatest Alexander grading in which the direct sum over all Maslov gradings of the hat
grid homology groups is not zero is `1`. -/
theorem trefoilFive_isGreatest_one (S : Grid.SignAssignment 5) :
    IsGreatest {s : ℤ | Nontrivial
      (⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ))} 1 := by
  constructor
  · obtain ⟨e⟩ := trefoilFive_top_addEquiv_int S
    have hs : (fun _ : Grid.Diagram.trefoilFive.Component => (((1 : ℤ)) : ℚ)) = fun _ => 1 := by
      funext c
      norm_num
    change Nontrivial (⨁ d : ℤ,
      Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (((1 : ℤ)) : ℚ))
    rw [hs]
    exact e.toEquiv.nontrivial
  · intro s hs
    by_contra hlt
    rw [not_le] at hlt
    have hsub : Subsingleton
        (⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ)) :=
      subsingleton_directSum _ fun d => by
        rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
        exact Grid.Diagram.trefoilFive_blockedHomology_subsingleton_of_lt ℤ S.sign d _
          (fun _ => by exact_mod_cast hlt)
    exact not_nontrivial _ hs

/-- For the `2 × 2` grid diagram of the unknot, any sign assignment and the column `0`: the
direct sum over all Maslov gradings of the hat grid homology groups in Alexander grading `0` is
infinite cyclic. -/
theorem unknotTwo_top_addEquiv_int (S : Grid.SignAssignment 2) :
    Nonempty ((⨁ d : ℤ, Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (0 : ℚ))
      ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_directSum_addEquiv_of_subsingleton
    (fun d : ℤ => Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (0 : ℚ)) 0
    (fun d hd => by
      rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
      exact Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign d _
        (fun h => hd (Prod.ext_iff.1 h).1))
  have h2 : Nonempty
      (Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} 0 (fun _ => (0 : ℚ)) ≃ₗ[ℤ] ℤ) := by
    rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact Grid.Diagram.unknotTwo_blockedHomology_hat ℤ S.sign
  obtain ⟨f⟩ := h2
  exact ⟨e.trans f.toAddEquiv⟩

/-- For the `2 × 2` grid diagram of the unknot, any sign assignment and the column `0`: the
greatest Alexander grading in which the direct sum over all Maslov gradings of the hat grid
homology groups is not zero is `0`; it is the only such grading. -/
theorem unknotTwo_isGreatest_zero (S : Grid.SignAssignment 2) :
    IsGreatest {s : ℤ | Nontrivial
      (⨁ d : ℤ, Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ))} 0 := by
  have hc : Nonempty Grid.Diagram.unknotTwo.Component := ⟨Grid.Diagram.unknotTwo.comp 0⟩
  constructor
  · obtain ⟨e⟩ := unknotTwo_top_addEquiv_int S
    have hs : (fun _ : Grid.Diagram.unknotTwo.Component => (((0 : ℤ)) : ℚ)) = fun _ => 0 := by
      funext c
      norm_num
    change Nontrivial (⨁ d : ℤ,
      Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (((0 : ℤ)) : ℚ))
    rw [hs]
    exact e.toEquiv.nontrivial
  · intro s hs
    by_contra hlt
    rw [not_le] at hlt
    have hsub : Subsingleton
        (⨁ d : ℤ, Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ)) :=
      subsingleton_directSum _ fun d => by
        rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
        refine Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign d _ (fun h => ?_)
        obtain ⟨c⟩ := hc
        have h1 := congrFun (Prod.ext_iff.1 h).2 c
        simp only at h1
        have h2 : (s : ℚ) = 0 := h1
        have h3 : s = 0 := by exact_mod_cast h2
        omega
    exact not_nontrivial _ hs

/-! ### The two knots -/

/-- The `2 × 2` grid diagram with its `O`s on the diagonal and its `X`s on the antidiagonal
presents the unknot of the 3-sphere. -/
theorem presents_unknotTwo : Grid.Diagram.unknotTwo.Presents Knot.unknot.toSphere :=
  ((Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
    (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
    Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere).presents

/-- The left-handed trefoil of the 3-sphere has genus one: its mirror image, the right-handed
trefoil, is the torus knot of type `(3, 2)`. -/
theorem genus_leftTrefoil_toSphere : Knot.genus Knot.leftTrefoil.toSphere = 1 := by
  rw [Knot.genus_toSphere, ← Knot.genus_mirror Knot.leftTrefoil]
  change Knot.genus Knot.rightTrefoil = 1
  rw [← Knot.genus_toSphere, Knot.genus_eq_of_isotopic_sphere
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
    Knot.TrefoilFibre.genus_torusKnot_three_two]

/-- The left-handed trefoil of the 3-sphere is fibred: its mirror image, the right-handed
trefoil, is the torus knot of type `(3, 2)`, which is fibred. -/
theorem isFibred_leftTrefoil_toSphere : Knot.IsFibred Knot.leftTrefoil.toSphere :=
  (Knot.isFibred_mirror_toSphere_iff Knot.leftTrefoil).1
    ((Knot.isFibred_iff_of_isotopic_sphere
      (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))).2
      (Knot.TrefoilFibre.isFibred_torusKnot_three_two (by decide)))

/-! ### The genus and the top group -/

/-- The genus of the left-handed trefoil is the greatest Alexander grading in which the direct
sum over all Maslov gradings of the hat grid homology groups of its `5 × 5` grid diagram is not
zero, for the column `0` and every sign assignment. -/
theorem isGreatest_genus_leftTrefoil (S : Grid.SignAssignment 5) :
    IsGreatest {s : ℤ | Nontrivial
      (⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ))}
      (Knot.genus Knot.leftTrefoil.toSphere : ℤ) := by
  rw [genus_leftTrefoil_toSphere, Nat.cast_one]
  exact trefoilFive_isGreatest_one S

/-- The direct sum over all Maslov gradings of the hat grid homology groups of the `5 × 5` grid
diagram of the left-handed trefoil, in the Alexander grading equal to the genus of the knot, is
infinite cyclic, for the column `0` and every sign assignment. -/
theorem top_addEquiv_int_leftTrefoil (S : Grid.SignAssignment 5) :
    Nonempty ((⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d
      fun _ => ((Knot.genus Knot.leftTrefoil.toSphere : ℕ) : ℚ)) ≃+ ℤ) := by
  rw [genus_leftTrefoil_toSphere, Nat.cast_one]
  exact trefoilFive_top_addEquiv_int S

/-- The left-handed trefoil, a knot of genus one, is fibred, and the direct sum over all Maslov
gradings of the hat grid homology groups of its `5 × 5` grid diagram in Alexander grading `1` is
infinite cyclic: the two sides of the characterisation of fibred knots of genus one both hold. -/
theorem isFibred_leftTrefoil_iff (S : Grid.SignAssignment 5) :
    Knot.IsFibred Knot.leftTrefoil.toSphere ↔
      Nonempty ((⨁ d : ℤ, Grid.Diagram.trefoilFive.gridHomology ℤ S.sign {0} d
        fun _ => (1 : ℚ)) ≃+ ℤ) :=
  iff_of_true isFibred_leftTrefoil_toSphere (trefoilFive_top_addEquiv_int S)

/-- The genus of the unknot is the greatest Alexander grading in which the direct sum over all
Maslov gradings of the hat grid homology groups of its `2 × 2` grid diagram is not zero, for the
column `0` and every sign assignment. -/
theorem isGreatest_genus_unknot (S : Grid.SignAssignment 2) :
    IsGreatest {s : ℤ | Nontrivial
      (⨁ d : ℤ, Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d fun _ => (s : ℚ))}
      (Knot.genus Knot.unknot.toSphere : ℤ) := by
  rw [Knot.OpenBook.genus_unknot_toSphere, Nat.cast_zero]
  exact unknotTwo_isGreatest_zero S

/-- The unknot is fibred, and the direct sum over all Maslov gradings of the hat grid homology
groups of its `2 × 2` grid diagram, in the Alexander grading equal to the genus of the knot, is
infinite cyclic, for the column `0` and every sign assignment. -/
theorem top_addEquiv_int_unknot (S : Grid.SignAssignment 2) :
    Knot.IsFibred Knot.unknot.toSphere ∧
      Nonempty ((⨁ d : ℤ, Grid.Diagram.unknotTwo.gridHomology ℤ S.sign {0} d
        fun _ => ((Knot.genus Knot.unknot.toSphere : ℕ) : ℚ)) ≃+ ℤ) := by
  refine ⟨Knot.OpenBook.isFibred_unknot_toSphere, ?_⟩
  rw [Knot.OpenBook.genus_unknot_toSphere, Nat.cast_zero]
  exact unknotTwo_top_addEquiv_int S

end KnotFloer
