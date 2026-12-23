/-
Tests for Khovanov homology: the differential, the homology of the bracket and its shift.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.Homology.SanityTables
import Canon.Khovanov.Resolution
import Canon.Lemmas.Khovanov.AddLoop
import Canon.Lemmas.Khovanov.BracketComplex
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.Resolution

/-!
# Tests for Khovanov homology

The differential is computed on basis vectors (the maps of the diagrams with one crossing, and
the boundaries of Bar-Natan's run of his program on the trefoil `X[1,5,2,4] X[5,3,6,2]
X[3,1,4,6]`, arXiv:math/0201043, Section 4.1); it squares to zero.  The homology is computed
over every commutative ring for the empty
diagram, the round circle, the two diagrams of the unknot with one crossing, the Hopf link with
both orientations, and the trefoil, where it is `q + q³ + t²q⁵ + t³q⁹` with a summand `ℤ/2` in
bidegree `(3, 7)`.  Each value comes from a certificate over the integers: see
`Canon.Lemmas.Khovanov.Subquotient`.  In general the homology of the bracket is the homology, in
the sense of Mathlib, of a cochain complex of modules; it satisfies the axioms of the source for
a disjoint circle (on homology), which gives `(q + q⁻¹)²` for two disjoint circles, and for a
crossing (on chains); it does not depend on the numbering of the crossings and darts; its graded
Euler characteristic is the Kauffman bracket, and that of the shifted homology is the
unnormalized Jones polynomial.
-/

namespace KhovanovB

namespace HomologySanity

open Diagram Diagram.Example BasicSanity

/-! ### The differential -/

/-- Property. The differential of the basis vector of `x` is the column of `x` in the matrix:
the coefficient of `y` in it is `differentialCoeff D y x`. -/
theorem differential_single (R : Type) [CommRing R] (D : PD) (x y : EnhancedState D) :
    differential R D (Pi.single x 1) y = (differentialCoeff D y x : R) := by
  rw [differential_apply, Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The differential of the basis vector of `x`, from the column of `x` in the matrix. -/
theorem differential_single_eq_sum (R : Type) [CommRing R] (D : PD) (x : EnhancedState D)
    (l : List (EnhancedState D × ℤ)) (h : IsBoundary D x l) :
    differential R D (Pi.single x 1) = (l.map fun p => (p.2 : R) • Pi.single p.1 (1 : R)).sum := by
  funext y
  rw [differential_single, h y]
  clear h
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : p.1 = y
    · simp [hp, ih]
    · simp [hp, ih]

/-- Value. On the diagram `kink` the differential is the multiplication: it sends `1 ⊗ 1` to
`1`. -/
theorem differential_kink_one_one :
    differential ℤ kink (Pi.single (mk kink (kst false) [] []) 1) =
      Pi.single (mk kink (kst true) [] []) 1 := by
  rw [differential_single_eq_sum ℤ kink _ _ boundary_kink.1]
  simp

/-- Value. On the diagram `kink` the differential sends `x ⊗ 1` and `1 ⊗ x` to `x`, and `x ⊗ x`
to `0`. -/
theorem differential_kink :
    differential ℤ kink (Pi.single (mk kink (kst false) [kd 0] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differential ℤ kink (Pi.single (mk kink (kst false) [kd 2] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      differential ℤ kink (Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1) = 0 := by
  obtain ⟨-, h2, h3, h4⟩ := boundary_kink
  refine ⟨?_, ?_, ?_⟩
  · rw [differential_single_eq_sum ℤ kink _ _ h2]
    simp
  · rw [differential_single_eq_sum ℤ kink _ _ h3]
    simp
  · rw [differential_single_eq_sum ℤ kink _ _ h4]
    simp

/-- Value. On the diagram `kinkNeg` the differential is the comultiplication: it sends `1` to
`1 ⊗ x + x ⊗ 1` and `x` to `x ⊗ x`. -/
theorem differential_kinkNeg :
    differential ℤ kinkNeg (Pi.single (mk kinkNeg (nst false) [] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 2] []) 1 +
          Pi.single (mk kinkNeg (nst true) [nd 0] []) 1 ∧
      differential ℤ kinkNeg (Pi.single (mk kinkNeg (nst false) [nd 0] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 0, nd 2] []) 1 := by
  obtain ⟨h1, h2⟩ := boundary_kinkNeg
  refine ⟨?_, ?_⟩
  · rw [differential_single_eq_sum ℤ kinkNeg _ _ h1]
    simp
  · rw [differential_single_eq_sum ℤ kinkNeg _ _ h2]
    simp

/-- Value (Bar-Natan's `Out[10]`). The differentials of the three chains of the trefoil of
height `1` and degree `0`: `d (v₋¹ at 001) = v₋¹v₋² at 101 + v₋¹v₋³ at 011`,
`d (v₋¹ at 010) = v₋¹v₋² at 110 - v₋¹v₋³ at 011` and
`d (v₋¹ at 100) = -v₋¹v₋² at 101 - v₋¹v₋² at 110`. -/
theorem differential_trefoil :
    differential ℤ trefoil (Pi.single (gen (st false false true) [arc1]) 1) =
        Pi.single (gen (st true false true) [arc1, arc2]) 1 +
          Pi.single (gen (st false true true) [arc1, arc3]) 1 ∧
      differential ℤ trefoil (Pi.single (gen (st false true false) [arc1]) 1) =
        Pi.single (gen (st true true false) [arc1, arc2]) 1 -
          Pi.single (gen (st false true true) [arc1, arc3]) 1 ∧
      differential ℤ trefoil (Pi.single (gen (st true false false) [arc1]) 1) =
        -Pi.single (gen (st true false true) [arc1, arc2]) 1 -
          Pi.single (gen (st true true false) [arc1, arc2]) 1 := by
  obtain ⟨h1, h2, h3⟩ := boundary_trefoil
  refine ⟨?_, ?_, ?_⟩
  · rw [differential_single_eq_sum ℤ trefoil _ _ h1]
    simp
  · rw [differential_single_eq_sum ℤ trefoil _ _ h2]
    simp [sub_eq_add_neg]
  · rw [differential_single_eq_sum ℤ trefoil _ _ h3]
    simp [sub_eq_add_neg]

/-- Value (`Out[11]`). The differential of each of these three boundaries vanishes. -/
theorem differential_differential_trefoil :
    differential ℤ trefoil (differential ℤ trefoil
        (Pi.single (gen (st false false true) [arc1]) 1)) = 0 ∧
      differential ℤ trefoil (differential ℤ trefoil
        (Pi.single (gen (st false true false) [arc1]) 1)) = 0 ∧
      differential ℤ trefoil (differential ℤ trefoil
        (Pi.single (gen (st true false false) [arc1]) 1)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := differential_trefoil
  obtain ⟨k1, k2, k3⟩ := boundary_boundary_trefoil
  have e1 := differential_single_eq_sum ℤ trefoil _ _ k1
  have e2 := differential_single_eq_sum ℤ trefoil _ _ k2
  have e3 := differential_single_eq_sum ℤ trefoil _ _ k3
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, map_add, e1, e2]
    simp
  · rw [h2, map_sub, e3, e2]
    simp
  · rw [h3, map_sub, map_neg, e1, e3]
    simp

/-- Property (Claim 3.6). The differential of a planar diagram squares to zero. -/
theorem differential_comp_self (R : Type) [CommRing R] (D : PD) (h : D.IsPlanar) :
    differential R D ∘ₗ differential R D = 0 :=
  differential_comp_differential R h

/-- Property. The differential of a planar diagram sends the chains of height `i` and degree `j`
to chains of height `i + 1` and the same degree `j`. -/
theorem differential_mem (R : Type) [CommRing R] (D : PD) (h : D.IsPlanar) (i j : ℤ)
    (f : EnhancedState D → R) (hf : f ∈ bracketPiece R D i j) :
    differential R D f ∈ bracketPiece R D (i + 1) j :=
  differential_mem_bracketPiece R h hf

/-- Property (Claim 3.6). Every diagram is planar (`Diagram.PD.isPlanar`), so the differential of
a diagram squares to zero. -/
theorem differential_comp_self_diagram (R : Type) [CommRing R] (D : PD) :
    differential R D ∘ₗ differential R D = 0 :=
  differential_comp_differential R D.isPlanar

/-- Property. The differential of a diagram sends the chains of height `i` and degree `j` to
chains of height `i + 1` and the same degree `j`. -/
theorem differential_mem_diagram (R : Type) [CommRing R] (D : PD) (i j : ℤ)
    (f : EnhancedState D → R) (hf : f ∈ bracketPiece R D i j) :
    differential R D f ∈ bracketPiece R D (i + 1) j :=
  differential_mem_bracketPiece R D.isPlanar hf

/-- Property. Every edge of the cube of a diagram merges two circles or splits one: at a state
with the `0`-smoothing at `c`, the darts `(c, 0)` and `(c, 2)` lie on two circles before the
smoothing at `c` is changed and on one circle after, or on one circle before and on two after.
So no edge gets zero for want of a merge or a split. -/
theorem merge_or_split_diagram (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2)) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2)) :=
  merge_or_split_of_isPlanar D D.isPlanar s c hs

/-! ### The homology of the bracket -/

/-- Property. In a bidegree without enhanced states the homology of the bracket is trivial. -/
theorem subsingleton_bracketHomology (R : Type) [CommRing R] (D : PD) (i j : ℤ)
    (h : ∀ x : EnhancedState D, ¬ (x.height = i ∧ x.qDegree = j)) :
    Subsingleton (bracketHomology R D i j) :=
  subsingleton_subquotient_of_degrees (differential R D) EnhancedState.height
    EnhancedState.qDegree i j (bracketPiece R D (i - 1) j) (bracketPiece R D i j)
    (fun _ => Iff.rfl) h

/-! ### The homology of the bracket of the empty diagram -/

/-- Value. The homology of the bracket of the empty diagram at height `0` and degree `0` is free of
rank one. -/
theorem bracketHomology_empty_0_0 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R (unlink 0) 0 0 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence (unlink 0)) (differential R (unlink 0))
      (differential_apply R (unlink 0)) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero empty_isPlanar h) 0 0 (bracketPiece R (unlink 0) (0 - 1) 0)
      (bracketPiece R (unlink 0) 0 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState (unlink 0)) emptyGens_0_0
      (Fin.elim0 : Fin 0 → EnhancedState (unlink 0))
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_empty (0 - 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      emptyGens_0_0_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_empty (0 + 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) emptyGens_0_0_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-! ### The homology of the bracket of the round circle -/

/-- Value. The homology of the bracket of the round circle at height `0` and degree `-1` is free of
rank one. -/
theorem bracketHomology_unknot_0_neg1 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R unknot 0 (-1) ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence unknot) (differential R unknot)
      (differential_apply R unknot) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero unknot_isPlanar h) 0 (-1) (bracketPiece R unknot (0 - 1) (-1))
      (bracketPiece R unknot 0 (-1)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState unknot) unknotGens_0_neg1
      (Fin.elim0 : Fin 0 → EnhancedState unknot)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_unknot (0 - 1) (-1) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      unknotGens_0_neg1_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_unknot (0 + 1) (-1) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) unknotGens_0_neg1_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of the round circle at height `0` and degree `1` is free of
rank one. -/
theorem bracketHomology_unknot_0_1 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R unknot 0 1 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence unknot) (differential R unknot)
      (differential_apply R unknot) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero unknot_isPlanar h) 0 1 (bracketPiece R unknot (0 - 1) 1)
      (bracketPiece R unknot 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState unknot) unknotGens_0_1
      (Fin.elim0 : Fin 0 → EnhancedState unknot)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_unknot (0 - 1) 1 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      unknotGens_0_1_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_unknot (0 + 1) 1 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) unknotGens_0_1_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-! ### The homology of the bracket of the diagram `kink` -/

/-- Value. The homology of the bracket of the diagram `kink` at height `0` and degree `-2` is free
of rank one. -/
theorem bracketHomology_kink_0_neg2 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R kink 0 (-2) ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence kink) (differential R kink) (differential_apply R kink)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero kink_isPlanar h) 0
      (-2) (bracketPiece R kink (0 - 1) (-2)) (bracketPiece R kink 0 (-2)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState kink) kinkGens_0_neg2
      (Fin.elim0 : Fin 0 → EnhancedState kink)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kink (0 - 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkGens_0_neg2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kink (0 + 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) kinkGens_0_neg2_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of the diagram `kink` at height `0` and degree `0` is free of
rank one. -/
theorem bracketHomology_kink_0_0 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R kink 0 0 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence kink) (differential R kink) (differential_apply R kink)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero kink_isPlanar h) 0
      0 (bracketPiece R kink (0 - 1) 0) (bracketPiece R kink 0 0) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState kink) kinkGens_0_0 kinkGens_1_0
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kink (0 - 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkGens_0_0_complete (fun x hx => (kinkGens_1_0_complete x).1 hx) (fun r => r.elim0)
      kinkGens_0_0_injective (fun r => r.elim0) (![![1], ![1]]) (fun r => r.elim0) kinkIncidence_0_0
      (![0]) (![![-1, 1]]) (![![0, 1]]) (fun _ => ![]) (fun _ => ![]) (fun _ => ![]) (![![1, 1]])
      (![![1, 0]]) (![1]) (![![1]]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The bracket of the diagram `kink` has no homology at height `0` and degree `2`. -/
theorem bracketHomology_kink_0_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kink 0 2) :=
  ((subquotientEquivOfDegrees (incidence kink) (differential R kink) (differential_apply R kink)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero kink_isPlanar h) 0
      2 (bracketPiece R kink (0 - 1) 2) (bracketPiece R kink 0 2) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState kink) kinkGens_0_2 kinkGens_1_2
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kink (0 - 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkGens_0_2_complete (fun x hx => (kinkGens_1_2_complete x).1 hx) (fun r => r.elim0)
      kinkGens_0_2_injective (fun r => r.elim0) (![![1]]) (fun r => r.elim0) kinkIncidence_0_2 (![])
      (![]) (![]) (![]) (![]) (fun _ => ![]) (![![1]]) (![![1]]) (![1]) (![![1]]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the diagram `kink` has no homology at height `1` and degree `0`. -/
theorem bracketHomology_kink_1_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kink 1 0) :=
  ((subquotientEquivOfDegrees (incidence kink) (differential R kink) (differential_apply R kink)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero kink_isPlanar h) 1
      0 (bracketPiece R kink (1 - 1) 0) (bracketPiece R kink 1 0) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) kinkGens_0_0 kinkGens_1_0 (Fin.elim0 : Fin 0 → EnhancedState kink)
      kinkGens_0_0_complete kinkGens_1_0_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kink (1 + 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      kinkGens_0_0_injective kinkGens_1_0_injective (![![1], ![1]]) (fun _ m => m.elim0)
      kinkIncidence_0_0 (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![]) (![![1, 0]]) (![]) (![])
      (![]) (![]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the diagram `kink` has no homology at height `1` and degree `2`. -/
theorem bracketHomology_kink_1_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kink 1 2) :=
  ((subquotientEquivOfDegrees (incidence kink) (differential R kink) (differential_apply R kink)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero kink_isPlanar h) 1
      2 (bracketPiece R kink (1 - 1) 2) (bracketPiece R kink 1 2) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) kinkGens_0_2 kinkGens_1_2 (Fin.elim0 : Fin 0 → EnhancedState kink)
      kinkGens_0_2_complete kinkGens_1_2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kink (1 + 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      kinkGens_0_2_injective kinkGens_1_2_injective (![![1]]) (fun _ m => m.elim0) kinkIncidence_0_2
      (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![]) (![![1]]) (![]) (![]) (![]) (![])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-! ### The homology of the bracket of the diagram `kinkNeg` -/

/-- Value. The bracket of the diagram `kinkNeg` has no homology at height `0` and degree `-1`. -/
theorem bracketHomology_kinkNeg_0_neg1 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kinkNeg 0 (-1)) :=
  ((subquotientEquivOfDegrees (incidence kinkNeg) (differential R kinkNeg)
      (differential_apply R kinkNeg) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero kinkNeg_isPlanar h) 0 (-1)
      (bracketPiece R kinkNeg (0 - 1) (-1)) (bracketPiece R kinkNeg 0 (-1)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState kinkNeg) kinkNegGens_0_neg1
      kinkNegGens_1_neg1
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kinkNeg (0 - 1) (-1) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkNegGens_0_neg1_complete (fun x hx => (kinkNegGens_1_neg1_complete x).1 hx)
      (fun r => r.elim0) kinkNegGens_0_neg1_injective (fun r => r.elim0) (![![1]])
      (fun r => r.elim0) kinkNegIncidence_0_neg1 (![]) (![]) (![]) (![]) (![]) (fun _ => ![])
      (![![1]]) (![![1]]) (![1]) (![![1]]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the diagram `kinkNeg` has no homology at height `0` and degree `1`. -/
theorem bracketHomology_kinkNeg_0_1 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kinkNeg 0 1) :=
  ((subquotientEquivOfDegrees (incidence kinkNeg) (differential R kinkNeg)
      (differential_apply R kinkNeg) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero kinkNeg_isPlanar h) 0 1 (bracketPiece R kinkNeg (0 - 1) 1)
      (bracketPiece R kinkNeg 0 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState kinkNeg) kinkNegGens_0_1 kinkNegGens_1_1
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kinkNeg (0 - 1) 1 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkNegGens_0_1_complete (fun x hx => (kinkNegGens_1_1_complete x).1 hx) (fun r => r.elim0)
      kinkNegGens_0_1_injective (fun r => r.elim0) (![![1, 1]]) (fun r => r.elim0)
      kinkNegIncidence_0_1 (![]) (![]) (![]) (![]) (![]) (fun _ => ![]) (![![1]]) (![![1]]) (![1])
      (![![1, 0]]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the diagram `kinkNeg` has no homology at height `1` and degree `-1`. -/
theorem bracketHomology_kinkNeg_1_neg1 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R kinkNeg 1 (-1)) :=
  ((subquotientEquivOfDegrees (incidence kinkNeg) (differential R kinkNeg)
      (differential_apply R kinkNeg) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero kinkNeg_isPlanar h) 1 (-1)
      (bracketPiece R kinkNeg (1 - 1) (-1)) (bracketPiece R kinkNeg 1 (-1)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) kinkNegGens_0_neg1 kinkNegGens_1_neg1
      (Fin.elim0 : Fin 0 → EnhancedState kinkNeg) kinkNegGens_0_neg1_complete
      kinkNegGens_1_neg1_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kinkNeg (1 + 1) (-1) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      kinkNegGens_0_neg1_injective kinkNegGens_1_neg1_injective (![![1]]) (fun _ m => m.elim0)
      kinkNegIncidence_0_neg1 (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![]) (![![1]]) (![])
      (![]) (![]) (![]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The homology of the bracket of the diagram `kinkNeg` at height `1` and degree `1` is free
of rank one. -/
theorem bracketHomology_kinkNeg_1_1 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R kinkNeg 1 1 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence kinkNeg) (differential R kinkNeg)
      (differential_apply R kinkNeg) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero kinkNeg_isPlanar h) 1 1 (bracketPiece R kinkNeg (1 - 1) 1)
      (bracketPiece R kinkNeg 1 1) (fun _ => Iff.rfl) (fun _ => Iff.rfl) kinkNegGens_0_1
      kinkNegGens_1_1 (Fin.elim0 : Fin 0 → EnhancedState kinkNeg) kinkNegGens_0_1_complete
      kinkNegGens_1_1_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kinkNeg (1 + 1) 1 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      kinkNegGens_0_1_injective kinkNegGens_1_1_injective (![![1, 1]]) (fun _ m => m.elim0)
      kinkNegIncidence_0_1 (fun _ m => m.elim0) (![0]) (![![0, 1]]) (![![-1, 1]]) (![![0]])
      (![![0]]) (![![1], ![0]]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of the diagram `kinkNeg` at height `1` and degree `3` is free
of rank one. -/
theorem bracketHomology_kinkNeg_1_3 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R kinkNeg 1 3 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence kinkNeg) (differential R kinkNeg)
      (differential_apply R kinkNeg) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero kinkNeg_isPlanar h) 1 3 (bracketPiece R kinkNeg (1 - 1) 3)
      (bracketPiece R kinkNeg 1 3) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState kinkNeg) kinkNegGens_1_3
      (Fin.elim0 : Fin 0 → EnhancedState kinkNeg)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_kinkNeg (1 - 1) 3 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      kinkNegGens_1_3_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_kinkNeg (1 + 1) 3 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) kinkNegGens_1_3_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-! ### The homology of the bracket of the Hopf link diagram -/

/-- Value. The homology of the bracket of the Hopf link diagram at height `0` and degree `-2` is
free of rank one. -/
theorem bracketHomology_hopf_0_neg2 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R hopf 0 (-2) ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 0
      (-2) (bracketPiece R hopf (0 - 1) (-2)) (bracketPiece R hopf 0 (-2)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState hopf) hopfGens_0_neg2
      (Fin.elim0 : Fin 0 → EnhancedState hopf)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_hopf (0 - 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      hopfGens_0_neg2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_hopf (0 + 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) hopfGens_0_neg2_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of the Hopf link diagram at height `0` and degree `0` is free
of rank one. -/
theorem bracketHomology_hopf_0_0 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R hopf 0 0 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 0
      0 (bracketPiece R hopf (0 - 1) 0) (bracketPiece R hopf 0 0) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState hopf) hopfGens_0_0 hopfGens_1_0
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_hopf (0 - 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      hopfGens_0_0_complete (fun x hx => (hopfGens_1_0_complete x).1 hx) (fun r => r.elim0)
      hopfGens_0_0_injective (fun r => r.elim0) (![![1, 1], ![1, 1]]) (fun r => r.elim0)
      hopfIncidence_0_0 (![0]) (![![-1, 1]]) (![![0, 1]]) (fun _ => ![]) (fun _ => ![])
      (fun _ => ![]) (![![1, 1]]) (![![1, 0]]) (![1]) (![![1, 0]]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The bracket of the Hopf link diagram has no homology at height `0` and degree `2`. -/
theorem bracketHomology_hopf_0_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R hopf 0 2) :=
  ((subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 0
      2 (bracketPiece R hopf (0 - 1) 2) (bracketPiece R hopf 0 2) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState hopf) hopfGens_0_2 hopfGens_1_2
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_hopf (0 - 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      hopfGens_0_2_complete (fun x hx => (hopfGens_1_2_complete x).1 hx) (fun r => r.elim0)
      hopfGens_0_2_injective (fun r => r.elim0) (![![1, 1]]) (fun r => r.elim0) hopfIncidence_0_2
      (![]) (![]) (![]) (![]) (![]) (fun _ => ![]) (![![1]]) (![![1]]) (![1]) (![![1, 0]])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the Hopf link diagram has no homology at height `1` and degree `0`. -/
theorem bracketHomology_hopf_1_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R hopf 1 0) :=
  ((subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 1
      0 (bracketPiece R hopf (1 - 1) 0) (bracketPiece R hopf 1 0) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) hopfGens_0_0 hopfGens_1_0 hopfGens_2_0 hopfGens_0_0_complete
      hopfGens_1_0_complete (fun x hx => (hopfGens_2_0_complete x).1 hx) hopfGens_0_0_injective
      hopfGens_1_0_injective (![![1, 1], ![1, 1]]) (![![1], ![-1]]) hopfIncidence_0_0
      hopfIncidence_1_0 (![]) (![]) (![]) (![]) (![]) (![![1, 0], ![0, 0]]) (![![-1, 1]])
      (![![0, 1]]) (![1]) (![![-1]]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the Hopf link diagram has no homology at height `1` and degree `2`. -/
theorem bracketHomology_hopf_1_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R hopf 1 2) :=
  ((subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 1
      2 (bracketPiece R hopf (1 - 1) 2) (bracketPiece R hopf 1 2) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) hopfGens_0_2 hopfGens_1_2 hopfGens_2_2 hopfGens_0_2_complete
      hopfGens_1_2_complete (fun x hx => (hopfGens_2_2_complete x).1 hx) hopfGens_0_2_injective
      hopfGens_1_2_injective (![![1, 1]]) (![![1, 1], ![-1, -1]]) hopfIncidence_0_2
      hopfIncidence_1_2 (![]) (![]) (![]) (![]) (![]) (![![1], ![0]]) (![![-1, 1]]) (![![0, 1]])
      (![1]) (![![-1, 0]]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of the Hopf link diagram has no homology at height `2` and degree `0`. -/
theorem bracketHomology_hopf_2_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R hopf 2 0) :=
  ((subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 2
      0 (bracketPiece R hopf (2 - 1) 0) (bracketPiece R hopf 2 0) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) hopfGens_1_0 hopfGens_2_0 (Fin.elim0 : Fin 0 → EnhancedState hopf)
      hopfGens_1_0_complete hopfGens_2_0_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_hopf (2 + 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      hopfGens_1_0_injective hopfGens_2_0_injective (![![1], ![-1]]) (fun _ m => m.elim0)
      hopfIncidence_1_0 (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![]) (![![1, 0]]) (![]) (![])
      (![]) (![]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The homology of the bracket of the Hopf link diagram at height `2` and degree `2` is free
of rank one. -/
theorem bracketHomology_hopf_2_2 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R hopf 2 2 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 2
      2 (bracketPiece R hopf (2 - 1) 2) (bracketPiece R hopf 2 2) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) hopfGens_1_2 hopfGens_2_2 (Fin.elim0 : Fin 0 → EnhancedState hopf)
      hopfGens_1_2_complete hopfGens_2_2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_hopf (2 + 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      hopfGens_1_2_injective hopfGens_2_2_injective (![![1, 1], ![-1, -1]]) (fun _ m => m.elim0)
      hopfIncidence_1_2 (fun _ m => m.elim0) (![0]) (![![0, 1]]) (![![-1, 1]]) (![![0, 0]])
      (![![0, 0]]) (![![1, 0], ![0, 0]]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of the Hopf link diagram at height `2` and degree `4` is free
of rank one. -/
theorem bracketHomology_hopf_2_4 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R hopf 2 4 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence hopf) (differential R hopf) (differential_apply R hopf)
      EnhancedState.height EnhancedState.qDegree (fun _ _ h => incidence_ne_zero hopf_isPlanar h) 2
      4 (bracketPiece R hopf (2 - 1) 4) (bracketPiece R hopf 2 4) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState hopf) hopfGens_2_4
      (Fin.elim0 : Fin 0 → EnhancedState hopf)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_hopf (2 - 1) 4 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      hopfGens_2_4_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_hopf (2 + 1) 4 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) hopfGens_2_4_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-! ### The homology of the bracket of Bar-Natan's trefoil -/

/-- Value. The homology of the bracket of Bar-Natan's trefoil at height `0` and degree `-2` is free
of rank one. -/
theorem bracketHomology_trefoil_0_neg2 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R trefoil 0 (-2) ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 0 (-2)
      (bracketPiece R trefoil (0 - 1) (-2)) (bracketPiece R trefoil 0 (-2)) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_0_neg2
      (Fin.elim0 : Fin 0 → EnhancedState trefoil)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (0 - 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_0_neg2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_trefoil (0 + 1) (-2) Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) trefoilGens_0_neg2_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The homology of the bracket of Bar-Natan's trefoil at height `0` and degree `0` is free
of rank one. -/
theorem bracketHomology_trefoil_0_0 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R trefoil 0 0 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 0 0 (bracketPiece R trefoil (0 - 1) 0)
      (bracketPiece R trefoil 0 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_0_0 trefoilGens_1_0
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (0 - 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_0_0_complete (fun x hx => (trefoilGens_1_0_complete x).1 hx) (fun r => r.elim0)
      trefoilGens_0_0_injective (fun r => r.elim0) (![![1, 1, 1], ![1, 1, 1]]) (fun r => r.elim0)
      trefoilIncidence_0_0 (![0]) (![![-1, 1]]) (![![0, 1]]) (fun _ => ![]) (fun _ => ![])
      (fun _ => ![]) (![![1, 1]]) (![![1, 0]]) (![1]) (![![1, 0, 0]]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `0` and degree `2`. -/
theorem bracketHomology_trefoil_0_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 0 2) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 0 2 (bracketPiece R trefoil (0 - 1) 2)
      (bracketPiece R trefoil 0 2) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_0_2 trefoilGens_1_2
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (0 - 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_0_2_complete (fun x hx => (trefoilGens_1_2_complete x).1 hx) (fun r => r.elim0)
      trefoilGens_0_2_injective (fun r => r.elim0) (![![1, 1, 1]]) (fun r => r.elim0)
      trefoilIncidence_0_2 (![]) (![]) (![]) (![]) (![]) (fun _ => ![]) (![![1]]) (![![1]]) (![1])
      (![![1, 0, 0]]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `1` and degree `0`. -/
theorem bracketHomology_trefoil_1_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 1 0) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 1 0 (bracketPiece R trefoil (1 - 1) 0)
      (bracketPiece R trefoil 1 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_0_0
      trefoilGens_1_0 trefoilGens_2_0 trefoilGens_0_0_complete trefoilGens_1_0_complete
      (fun x hx => (trefoilGens_2_0_complete x).1 hx) trefoilGens_0_0_injective
      trefoilGens_1_0_injective (![![1, 1, 1], ![1, 1, 1]])
      (![![1, 1, 0], ![-1, 0, 1], ![0, -1, -1]]) trefoilIncidence_0_0 trefoilIncidence_1_0 (![])
      (![]) (![]) (![]) (![]) (![![1, 0], ![0, 0], ![0, 0]]) (![![-1, 1, 0], ![-1, 0, 1]])
      (![![0, 1, 0], ![0, 0, 1]]) (![1, 1]) (![![-1, 0, 0], ![0, -1, 0]]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1, 1] : Fin 2 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `1` and degree `2`. -/
theorem bracketHomology_trefoil_1_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 1 2) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 1 2 (bracketPiece R trefoil (1 - 1) 2)
      (bracketPiece R trefoil 1 2) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_0_2
      trefoilGens_1_2 trefoilGens_2_2 trefoilGens_0_2_complete trefoilGens_1_2_complete
      (fun x hx => (trefoilGens_2_2_complete x).1 hx) trefoilGens_0_2_injective
      trefoilGens_1_2_injective (![![1, 1, 1]])
      (![![1, 1, 1, 1, 0, 0], ![-1, -1, 0, 0, 1, 1], ![0, 0, -1, -1, -1, -1]]) trefoilIncidence_0_2
      trefoilIncidence_1_2 (![]) (![]) (![]) (![]) (![]) (![![1], ![0], ![0]])
      (![![-1, 1, 0], ![-1, 0, 1]]) (![![0, 1, 0], ![0, 0, 1]]) (![1, 1])
      (![![-1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0]]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1, 1] : Fin 2 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `2` and degree `0`. -/
theorem bracketHomology_trefoil_2_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 2 0) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 2 0 (bracketPiece R trefoil (2 - 1) 0)
      (bracketPiece R trefoil 2 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_1_0
      trefoilGens_2_0 trefoilGens_3_0 trefoilGens_1_0_complete trefoilGens_2_0_complete
      (fun x hx => (trefoilGens_3_0_complete x).1 hx) trefoilGens_1_0_injective
      trefoilGens_2_0_injective (![![1, 1, 0], ![-1, 0, 1], ![0, -1, -1]]) (![![1], ![-1], ![1]])
      trefoilIncidence_1_0 trefoilIncidence_2_0 (![]) (![]) (![]) (![]) (![])
      (![![0, -1, 0], ![1, 1, 0], ![0, 0, 0]]) (![![1, -1, 1]]) (![![0, 0, 1]]) (![1]) (![![1]])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1] : Fin 1 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The homology of the bracket of Bar-Natan's trefoil at height `2` and degree `2` is free
of rank one. -/
theorem bracketHomology_trefoil_2_2 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R trefoil 2 2 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 2 2 (bracketPiece R trefoil (2 - 1) 2)
      (bracketPiece R trefoil 2 2) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_1_2
      trefoilGens_2_2 trefoilGens_3_2 trefoilGens_1_2_complete trefoilGens_2_2_complete
      (fun x hx => (trefoilGens_3_2_complete x).1 hx) trefoilGens_1_2_injective
      trefoilGens_2_2_injective
      (![![1, 1, 1, 1, 0, 0], ![-1, -1, 0, 0, 1, 1], ![0, 0, -1, -1, -1, -1]])
      (![![1, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, -1], ![1, 0, 1], ![0, 1, 0]])
      trefoilIncidence_1_2 trefoilIncidence_2_2 (![0]) (![![0, 1, 0, 1, 0, 1]])
      (![![1, 0, -1, 0, 0, 1]]) (![![0, 0, 0]]) (![![0, 0, 0]])
      (![![0, -1, 0], ![0, 0, 0], ![1, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]])
      (![![1, 0, -1, 0, 1, 0], ![-1, 0, 0, 1, 0, -1], ![-2, 1, 1, 0, 0, -1]])
      (![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0]]) (![1, 1, 1])
      (![![1, 0, 0], ![0, -1, 0], ![-1, -1, 1]]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fun j x h => by
      have he := (by decide : ∀ j, (![1, 1, 1] : Fin 3 → ℤ) j = 1) j
      rw [he] at h
      simpa using h)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `2` and degree `4`, over a
ring in which `2` is not a zero divisor. -/
theorem bracketHomology_trefoil_2_4 (R : Type) [CommRing R]
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    Subsingleton (bracketHomology R trefoil 2 4) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 2 4 (bracketPiece R trefoil (2 - 1) 4)
      (bracketPiece R trefoil 2 4) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_2_4 trefoilGens_3_4
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (2 - 1) 4 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_2_4_complete (fun x hx => (trefoilGens_3_4_complete x).1 hx) (fun r => r.elim0)
      trefoilGens_2_4_injective (fun r => r.elim0) (![![0, 1, 1], ![-1, -1, 0], ![1, 0, 1]])
      (fun r => r.elim0) trefoilIncidence_2_4 (![]) (![]) (![]) (![]) (![]) (fun _ => ![])
      (![![0, 1, -1], ![1, 0, -1], ![0, 0, 1]]) (![![0, 1, 0], ![1, 0, 0], ![1, 1, 1]]) (![1, 1, 2])
      (![![-1, 0, 0], ![-1, 1, 0], ![1, -1, 1]]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fun j x h => by
        rcases (by decide : ∀ j, (![1, 1, 2] : Fin 3 → ℤ) j = 1 ∨
            (![1, 1, 2] : Fin 3 → ℤ) j = 2) j with he | he <;> rw [he] at h
        · simpa using h
        · exact h2 x (by simpa using h))
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `3` and degree `0`. -/
theorem bracketHomology_trefoil_3_0 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 3 0) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 3 0 (bracketPiece R trefoil (3 - 1) 0)
      (bracketPiece R trefoil 3 0) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_2_0
      trefoilGens_3_0 (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_2_0_complete
      trefoilGens_3_0_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_trefoil (3 + 1) 0 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      trefoilGens_2_0_injective trefoilGens_3_0_injective (![![1], ![-1], ![1]])
      (fun _ m => m.elim0) trefoilIncidence_2_0 (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![])
      (![![1, 0, 0]]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The bracket of Bar-Natan's trefoil has no homology at height `3` and degree `2`. -/
theorem bracketHomology_trefoil_3_2 (R : Type) [CommRing R] :
    Subsingleton (bracketHomology R trefoil 3 2) :=
  ((subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 3 2 (bracketPiece R trefoil (3 - 1) 2)
      (bracketPiece R trefoil 3 2) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_2_2
      trefoilGens_3_2 (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_2_2_complete
      trefoilGens_3_2_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_trefoil (3 + 1) 2 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      trefoilGens_2_2_injective trefoilGens_3_2_injective
      (![![1, 1, 0], ![0, 0, 1], ![-1, 0, 0], ![0, -1, -1], ![1, 0, 1], ![0, 1, 0]])
      (fun _ m => m.elim0) trefoilIncidence_2_2 (fun _ m => m.elim0) (![]) (![]) (![]) (![]) (![])
      (![![0, 0, -1, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]) (![]) (![]) (![]) (![])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => j.elim0)
    ).toEquiv.subsingleton_congr).2 (subsingleton_quotient_diagMap R _)

/-- Value. The homology of the bracket of Bar-Natan's trefoil at height `3` and degree `4` is the
coefficient ring modulo `2`. -/
theorem bracketHomology_trefoil_3_4 (R : Type) [CommRing R] :
    Nonempty
      (bracketHomology R trefoil 3 4 ≃ₗ[R] R ⧸ Ideal.span {((2 : ℤ) : R)}) :=
  ⟨(subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 3 4 (bracketPiece R trefoil (3 - 1) 4)
      (bracketPiece R trefoil 3 4) (fun _ => Iff.rfl) (fun _ => Iff.rfl) trefoilGens_2_4
      trefoilGens_3_4 (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_2_4_complete
      trefoilGens_3_4_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_trefoil (3 + 1) 4 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      trefoilGens_2_4_injective trefoilGens_3_4_injective (![![0, 1, 1], ![-1, -1, 0], ![1, 0, 1]])
      (fun _ m => m.elim0) trefoilIncidence_2_4 (fun _ m => m.elim0) (![2]) (![![0, 0, 1]])
      (![![1, -1, 1]]) (![![0, 0, 1]]) (![![1, 1, 1]]) (![![-1, -1, 0], ![1, 0, 0], ![0, 0, 0]])
      (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapOneEquiv R 2)⟩

/-- Value. The homology of the bracket of Bar-Natan's trefoil at height `3` and degree `6` is free
of rank one. -/
theorem bracketHomology_trefoil_3_6 (R : Type) [CommRing R] :
    Nonempty (bracketHomology R trefoil 3 6 ≃ₗ[R] R) :=
  ⟨(subquotientEquivOfDegrees (incidence trefoil) (differential R trefoil)
      (differential_apply R trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 3 6 (bracketPiece R trefoil (3 - 1) 6)
      (bracketPiece R trefoil 3 6) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Fin.elim0 : Fin 0 → EnhancedState trefoil) trefoilGens_3_6
      (Fin.elim0 : Fin 0 → EnhancedState trefoil)
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (3 - 1) 6 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_3_6_complete
      (fun x hx =>
        (forall_degree_iff_exists _ _ _ degrees_trefoil (3 + 1) 6 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x).1 hx)
      (fun r => r.elim0) trefoilGens_3_6_injective (fun r => r.elim0) (fun _ m => m.elim0)
      (fun r => r.elim0) (fun _ m => m.elim0) (![0]) (![![1]]) (![![1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![]) (![]) (![]) (![]) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun j => j.elim0)).trans
    (quotientDiagMapZeroEquiv R)⟩

/-- Value. Over the field with two elements the homology of the bracket of the trefoil at height `2`
and degree `4` is of dimension one. -/
theorem bracketHomology_trefoil_2_4_zmod :
    Nonempty (bracketHomology (ZMod 2) trefoil 2 4 ≃ₗ[ZMod 2] ZMod 2) :=
  ⟨(subquotientEquivOfDegreesCast (incidence trefoil) (differential (ZMod 2) trefoil)
      (differential_apply (ZMod 2) trefoil) EnhancedState.height EnhancedState.qDegree
      (fun _ _ h => incidence_ne_zero trefoil_isPlanar h) 2 4
      (bracketPiece (ZMod 2) trefoil (2 - 1) 4) (bracketPiece (ZMod 2) trefoil 2 4)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (Fin.elim0 : Fin 0 → EnhancedState trefoil)
      trefoilGens_2_4 trefoilGens_3_4
      (fun x =>
        forall_degree_iff_exists _ _ _ degrees_trefoil (2 - 1) 4 Fin.elim0 (fun r => r.elim0)
          (fun r => r.elim0) (by decide) x)
      trefoilGens_2_4_complete (fun x hx => (trefoilGens_3_4_complete x).1 hx) (fun r => r.elim0)
      trefoilGens_2_4_injective (fun r => r.elim0) (![![0, 1, 1], ![-1, -1, 0], ![1, 0, 1]])
      (fun r => r.elim0) trefoilIncidence_2_4 (![0]) (![![1, 1, 1]]) (![![0, 0, 1]]) (fun _ => ![])
      (fun _ => ![]) (fun _ => ![]) (![![0, 1, 1], ![1, 0, 1]]) (![![0, 1, 0], ![1, 0, 0]])
      (![1, 1]) (![![1, 0, 0], ![1, 1, 0]]) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (fun j x h => by
        have he := (by decide : ∀ j, (![1, 1] : Fin 2 → ℤ) j = 1) j
        rw [he] at h
        simpa using h)).trans
    (quotientDiagMapZeroEquiv (ZMod 2))⟩

/-! ### The shift and the homology of oriented diagrams -/

/-- The homology `H^{i,j}` of an oriented diagram with `n₊` positive and `n₋` negative crossings
is the homology of its bracket in height `i' = i + n₋` and degree `j' = j - n₊ + 2 n₋`. -/
noncomputable def homologyEquiv (R : Type) [CommRing R] (D : PD) (o : D.Orientation)
    (i j i' j' : ℤ)
    (hi : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = i')
    (hj : j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = j') :
    homology R D o i j ≃ₗ[R] bracketHomology R D i' j' := by
  subst hi hj
  exact LinearEquiv.refl R _

/-- The bidegree of an enhanced state occurs in the multiset of the bidegrees of all enhanced
states. -/
theorem degree_mem {D : PD} {M : Multiset (ℤ × ℤ)}
    (hM : (Finset.univ : Finset (EnhancedState D)).val.map (fun x => (x.height, x.qDegree)) = M)
    (x : EnhancedState D) : (x.height, x.qDegree) ∈ M :=
  hM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val x)

/-- The empty diagram has no crossings of either sign. -/
theorem card_sign_empty (o : (unlink 0).Orientation) (s : ℤ) :
    (Finset.univ.filter fun c : Fin (unlink 0).numCrossings => (unlink 0).sign o c = s).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)

/-- Value. The empty diagram has `Kh = 1`: its complex is `0 → R → 0`, so that the homology is
free of rank one in the bidegree `(0, 0)` and vanishes in every other bidegree. -/
theorem homology_empty (R : Type) [CommRing R] (o : (unlink 0).Orientation) :
    Nonempty (homology R (unlink 0) o 0 0 ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) → Subsingleton (homology R (unlink 0) o i j) := by
  have hc (s : ℤ) := card_sign_empty o s
  obtain ⟨e⟩ := bracketHomology_empty_0_0 R
  refine ⟨⟨(homologyEquiv R (unlink 0) o 0 0 0 0 (by rw [hc]; rfl)
    (by rw [hc, hc]; rfl)).trans e⟩, fun i j h => ?_⟩
  refine ((homologyEquiv R (unlink 0) o i j i j (by rw [hc]; simp)
    (by rw [hc, hc]; simp)).toEquiv.subsingleton_congr).2
    (subsingleton_bracketHomology R (unlink 0) i j fun x hx => ?_)
  have hmem := degree_mem degrees_empty x
  rw [hx.1, hx.2] at hmem
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  simp at hmem
  omega

/-- The round circle has no crossings of either sign. -/
theorem card_sign_unknot (o : unknot.Orientation) (s : ℤ) :
    (Finset.univ.filter fun c : Fin unknot.numCrossings => unknot.sign o c = s).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)

/-- Value. The round circle, with either orientation, has `Kh = q + q⁻¹`: the homology is free
of rank one in the bidegrees `(0, 1)` and `(0, -1)`. -/
theorem homology_unknot (R : Type) [CommRing R] (o : unknot.Orientation) :
    Nonempty (homology R unknot o 0 1 ≃ₗ[R] R) ∧
      Nonempty (homology R unknot o 0 (-1) ≃ₗ[R] R) := by
  obtain ⟨e1⟩ := bracketHomology_unknot_0_1 R
  obtain ⟨e2⟩ := bracketHomology_unknot_0_neg1 R
  have h (s : ℤ) := card_sign_unknot o s
  exact ⟨⟨(homologyEquiv R unknot o 0 1 0 1 (by rw [h]; rfl) (by rw [h, h]; rfl)).trans e1⟩,
    ⟨(homologyEquiv R unknot o 0 (-1) 0 (-1) (by rw [h]; rfl) (by rw [h, h]; rfl)).trans e2⟩⟩

/-- Value. The homology of the round circle vanishes in every other bidegree. -/
theorem homology_unknot_eq_zero (R : Type) [CommRing R] (o : unknot.Orientation) (i j : ℤ)
    (h : (i, j) ≠ (0, 1) ∧ (i, j) ≠ (0, -1)) : Subsingleton (homology R unknot o i j) := by
  have hc (s : ℤ) := card_sign_unknot o s
  refine ((homologyEquiv R unknot o i j i j (by rw [hc]; simp)
    (by rw [hc, hc]; simp)).toEquiv.subsingleton_congr).2
    (subsingleton_bracketHomology R unknot i j fun x hx => ?_)
  have hmem := degree_mem degrees_unknot x
  rw [hx.1, hx.2] at hmem
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  simp at hmem
  omega

/-- Value. The diagram of the unknot with one positive crossing has the homology of the round
circle, as the first Reidemeister move demands: free of rank one in the bidegrees `(0, 1)` and
`(0, -1)`, and trivial in the three other bidegrees that carry chains. -/
theorem homology_kink (R : Type) [CommRing R] :
    Nonempty (homology R kink kinkOrientation 0 1 ≃ₗ[R] R) ∧
      Nonempty (homology R kink kinkOrientation 0 (-1) ≃ₗ[R] R) ∧
      Subsingleton (homology R kink kinkOrientation 0 3) ∧
      Subsingleton (homology R kink kinkOrientation 1 1) ∧
      Subsingleton (homology R kink kinkOrientation 1 3) := by
  obtain ⟨e1⟩ := bracketHomology_kink_0_0 R
  obtain ⟨e2⟩ := bracketHomology_kink_0_neg2 R
  exact ⟨⟨(homologyEquiv R kink kinkOrientation 0 1 0 0 (by decide) (by decide)).trans e1⟩,
    ⟨(homologyEquiv R kink kinkOrientation 0 (-1) 0 (-2) (by decide) (by decide)).trans e2⟩,
    ((homologyEquiv R kink kinkOrientation 0 3 0 2 (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kink_0_2 R),
    ((homologyEquiv R kink kinkOrientation 1 1 1 0 (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kink_1_0 R),
    ((homologyEquiv R kink kinkOrientation 1 3 1 2 (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kink_1_2 R)⟩

/-- Value. The diagram of the unknot with one negative crossing: the homology in the bidegree
`(0, 1)` is free of rank one.  Here the shift by the negative crossing enters: the class lives in
height `1` and degree `3` of the bracket. -/
theorem homology_kinkNeg_zero_one (R : Type) [CommRing R] :
    Nonempty (homology R kinkNeg kinkNegOrientation 0 1 ≃ₗ[R] R) := by
  obtain ⟨e1⟩ := bracketHomology_kinkNeg_1_3 R
  exact ⟨(homologyEquiv R kinkNeg kinkNegOrientation 0 1 1 3 (by decide) (by decide)).trans e1⟩

/-- Value. The diagram of the unknot with one negative crossing has the homology of the round
circle as well: free of rank one in the bidegree `(0, -1)`, and trivial in the three other
bidegrees that carry chains. -/
theorem homology_kinkNeg (R : Type) [CommRing R] :
    Nonempty (homology R kinkNeg kinkNegOrientation 0 (-1) ≃ₗ[R] R) ∧
      Subsingleton (homology R kinkNeg kinkNegOrientation 0 (-3)) ∧
      Subsingleton (homology R kinkNeg kinkNegOrientation (-1) (-1)) ∧
      Subsingleton (homology R kinkNeg kinkNegOrientation (-1) (-3)) := by
  obtain ⟨e1⟩ := bracketHomology_kinkNeg_1_1 R
  exact ⟨⟨(homologyEquiv R kinkNeg kinkNegOrientation 0 (-1) 1 1 (by decide)
      (by decide)).trans e1⟩,
    ((homologyEquiv R kinkNeg kinkNegOrientation 0 (-3) 1 (-1) (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kinkNeg_1_neg1 R),
    ((homologyEquiv R kinkNeg kinkNegOrientation (-1) (-1) 0 1 (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kinkNeg_0_1 R),
    ((homologyEquiv R kinkNeg kinkNegOrientation (-1) (-3) 0 (-1) (by decide)
      (by decide)).toEquiv.subsingleton_congr).2 (bracketHomology_kinkNeg_0_neg1 R)⟩

/-- The two crossings of the Hopf link diagram are positive for the orientation
`hopfOrientation` and negative for `hopfOrientationNeg`, in which one component is reversed. -/
theorem card_sign_hopf :
    (Finset.univ.filter fun c : Fin hopf.numCrossings =>
        hopf.sign hopfOrientation c = 1).card = 2 ∧
      (Finset.univ.filter fun c : Fin hopf.numCrossings =>
        hopf.sign hopfOrientation c = -1).card = 0 ∧
      (Finset.univ.filter fun c : Fin hopf.numCrossings =>
        hopf.sign hopfOrientationNeg c = 1).card = 0 ∧
      (Finset.univ.filter fun c : Fin hopf.numCrossings =>
        hopf.sign hopfOrientationNeg c = -1).card = 2 := by
  decide

/-- Value. The Hopf link with two positive crossings has `Kh = 1 + q² + t²q⁴ + t²q⁶`: the
homology is free of rank one in the bidegrees `(0, 0)`, `(0, 2)`, `(2, 4)` and `(2, 6)`, and
trivial in the four other bidegrees that carry chains. -/
theorem homology_hopf (R : Type) [CommRing R] :
    Nonempty (homology R hopf hopfOrientation 0 0 ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientation 0 2 ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientation 2 4 ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientation 2 6 ≃ₗ[R] R) ∧
      Subsingleton (homology R hopf hopfOrientation 0 4) ∧
      Subsingleton (homology R hopf hopfOrientation 1 2) ∧
      Subsingleton (homology R hopf hopfOrientation 1 4) ∧
      Subsingleton (homology R hopf hopfOrientation 2 2) := by
  obtain ⟨hp, hn, -, -⟩ := card_sign_hopf
  obtain ⟨e1⟩ := bracketHomology_hopf_0_neg2 R
  obtain ⟨e2⟩ := bracketHomology_hopf_0_0 R
  obtain ⟨e3⟩ := bracketHomology_hopf_2_2 R
  obtain ⟨e4⟩ := bracketHomology_hopf_2_4 R
  have key (i j : ℤ) := homologyEquiv R hopf hopfOrientation i j i (j - 2)
    (by rw [hn]; simp) (by rw [hn, hp]; simp)
  exact ⟨⟨(key 0 0).trans e1⟩, ⟨(key 0 2).trans e2⟩, ⟨(key 2 4).trans e3⟩, ⟨(key 2 6).trans e4⟩,
    ((key 0 4).toEquiv.subsingleton_congr).2 (bracketHomology_hopf_0_2 R),
    ((key 1 2).toEquiv.subsingleton_congr).2 (bracketHomology_hopf_1_0 R),
    ((key 1 4).toEquiv.subsingleton_congr).2 (bracketHomology_hopf_1_2 R),
    ((key 2 2).toEquiv.subsingleton_congr).2 (bracketHomology_hopf_2_0 R)⟩

/-- Value. The same diagram with one component reversed has two negative crossings, and the
homology depends on the orientation through the shifts: it is free of rank one in the bidegrees
`(0, 0)`, `(0, -2)`, `(-2, -4)` and `(-2, -6)`, so that `Kh = 1 + q⁻² + t⁻²q⁻⁴ + t⁻²q⁻⁶`, and it
vanishes in the bidegree `(2, 4)`, where the first orientation has a class. -/
theorem homology_hopf_neg (R : Type) [CommRing R] :
    Nonempty (homology R hopf hopfOrientationNeg 0 0 ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientationNeg 0 (-2) ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientationNeg (-2) (-4) ≃ₗ[R] R) ∧
      Nonempty (homology R hopf hopfOrientationNeg (-2) (-6) ≃ₗ[R] R) ∧
      Subsingleton (homology R hopf hopfOrientationNeg 2 4) := by
  obtain ⟨-, -, hp, hn⟩ := card_sign_hopf
  obtain ⟨e1⟩ := bracketHomology_hopf_0_neg2 R
  obtain ⟨e2⟩ := bracketHomology_hopf_0_0 R
  obtain ⟨e3⟩ := bracketHomology_hopf_2_2 R
  obtain ⟨e4⟩ := bracketHomology_hopf_2_4 R
  have key (i j : ℤ) := homologyEquiv R hopf hopfOrientationNeg i j (i + 2) (j + 4)
    (by rw [hn]; simp) (by rw [hn, hp]; simp)
  refine ⟨⟨(key 0 0).trans e4⟩, ⟨(key 0 (-2)).trans e3⟩, ⟨(key (-2) (-4)).trans e2⟩,
    ⟨(key (-2) (-6)).trans e1⟩, ((key 2 4).toEquiv.subsingleton_congr).2
      (subsingleton_bracketHomology R hopf _ _ fun x hx => ?_)⟩
  have hmem := degree_mem degrees_hopf x
  rw [hx.1, hx.2] at hmem
  revert hmem
  decide

/-- The orientation of Bar-Natan's trefoil in which the lower strand enters every crossing at the
dart `0`, as in his symbols `X[i, j, k, l]`. -/
def trefoilOrientation : trefoil.Orientation :=
  ⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩

/-- The three crossings of the trefoil are positive: `(n₊, n₋) = (3, 0)`. -/
theorem sign_trefoilOrientation (c : trefoil.Crossing) :
    trefoil.sign trefoilOrientation c = 1 := by
  revert c
  decide

/-- The trefoil has three positive crossings. -/
theorem card_pos_trefoil :
    (Finset.univ.filter fun c : Fin trefoil.numCrossings =>
      trefoil.sign trefoilOrientation c = 1).card = 3 := by
  decide

/-- The trefoil has no negative crossing. -/
theorem card_neg_trefoil :
    (Finset.univ.filter fun c : Fin trefoil.numCrossings =>
      trefoil.sign trefoilOrientation c = -1).card = 0 := by
  decide

/-- Value (`Out[13]`, `Out[14]`). The homology of the right-handed trefoil is free of rank one in
the bidegrees `(0, 1)`, `(0, 3)`, `(2, 5)` and `(3, 9)`: `Kh = q + q³ + t²q⁵ + t³q⁹`. -/
theorem homology_trefoil (R : Type) [CommRing R] :
    Nonempty (homology R trefoil trefoilOrientation 0 1 ≃ₗ[R] R) ∧
      Nonempty (homology R trefoil trefoilOrientation 0 3 ≃ₗ[R] R) ∧
      Nonempty (homology R trefoil trefoilOrientation 2 5 ≃ₗ[R] R) ∧
      Nonempty (homology R trefoil trefoilOrientation 3 9 ≃ₗ[R] R) := by
  obtain ⟨e1⟩ := bracketHomology_trefoil_0_neg2 R
  obtain ⟨e2⟩ := bracketHomology_trefoil_0_0 R
  obtain ⟨e3⟩ := bracketHomology_trefoil_2_2 R
  obtain ⟨e4⟩ := bracketHomology_trefoil_3_6 R
  exact ⟨⟨(homologyEquiv R trefoil trefoilOrientation 0 1 0 (-2) (by decide) (by decide)).trans e1⟩,
    ⟨(homologyEquiv R trefoil trefoilOrientation 0 3 0 0 (by decide) (by decide)).trans e2⟩,
    ⟨(homologyEquiv R trefoil trefoilOrientation 2 5 2 2 (by decide) (by decide)).trans e3⟩,
    ⟨(homologyEquiv R trefoil trefoilOrientation 3 9 3 6 (by decide) (by decide)).trans e4⟩⟩

/-- Value. In the bidegree `(3, 7)` the homology of the trefoil is the coefficient ring modulo
`2`. -/
theorem homology_trefoil_three_seven (R : Type) [CommRing R] :
    Nonempty (homology R trefoil trefoilOrientation 3 7 ≃ₗ[R] R ⧸ Ideal.span {((2 : ℤ) : R)}) := by
  obtain ⟨e⟩ := bracketHomology_trefoil_3_4 R
  exact ⟨(homologyEquiv R trefoil trefoilOrientation 3 7 3 4 (by decide) (by decide)).trans e⟩

/-- Value. Over the integers the homology of the trefoil has the torsion group `ℤ/2` in the
bidegree `(3, 7)`. -/
theorem homology_trefoil_int :
    Nonempty (homology ℤ trefoil trefoilOrientation 3 7 ≃+ ZMod 2) := by
  obtain ⟨e⟩ := homology_trefoil_three_seven ℤ
  exact ⟨e.toAddEquiv.trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv⟩

/-- Value (`Out[16]`). Over the field with two elements the homology of the trefoil has dimension
one also in the bidegrees `(2, 7)` and `(3, 7)`: `Kh = q + q³ + t²q⁵ + t²q⁷ + t³q⁷ + t³q⁹`. -/
theorem homology_trefoil_zmod_two :
    Nonempty (homology (ZMod 2) trefoil trefoilOrientation 2 7 ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty (homology (ZMod 2) trefoil trefoilOrientation 3 7 ≃ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨e1⟩ := bracketHomology_trefoil_2_4_zmod
  obtain ⟨e2⟩ := homology_trefoil_three_seven (ZMod 2)
  refine ⟨⟨(homologyEquiv (ZMod 2) trefoil trefoilOrientation 2 7 2 4 (by decide)
    (by decide)).trans e1⟩, ⟨e2.trans (Submodule.quotEquivOfEqBot _ ?_)⟩⟩
  rw [Ideal.span_singleton_eq_bot]
  decide

/-- Value (`Out[14]`). Over a ring in which `2` is not a zero divisor, such as the rational
numbers, the homology of the trefoil vanishes in all bidegrees but `(0, 1)`, `(0, 3)`, `(2, 5)`,
`(3, 9)` and `(3, 7)`. -/
theorem homology_trefoil_eq_zero (R : Type) [CommRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (i j : ℤ) (h : (i, j) ∉ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9), (3, 7)]) :
    Subsingleton (homology R trefoil trefoilOrientation i j) := by
  refine ((homologyEquiv R trefoil trefoilOrientation i j i (j - 3)
    (by rw [card_neg_trefoil]; simp)
    (by rw [card_neg_trefoil, card_pos_trefoil]; simp)).toEquiv.subsingleton_congr).2 ?_
  by_cases hx : ∃ x : EnhancedState trefoil, x.height = i ∧ x.qDegree = j - 3
  · obtain ⟨x, hx1, hx2⟩ := hx
    have hmem := degree_mem degrees_trefoil x
    rw [hx1, hx2] at hmem
    clear hx1 hx2 x
    simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq, or_assoc] at hmem
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or, not_and] at h
    obtain ⟨h01, h03, h25, h39, h37⟩ := h
    rcases hmem with ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ |
      ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ |
      ⟨-, rfl, hj⟩
    · exact absurd (sub_eq_iff_eq_add.1 hj) (h01 rfl)
    · exact absurd (sub_eq_iff_eq_add.1 hj) (h03 rfl)
    · rw [hj]
      exact bracketHomology_trefoil_0_2 R
    · rw [hj]
      exact bracketHomology_trefoil_1_0 R
    · rw [hj]
      exact bracketHomology_trefoil_1_2 R
    · rw [hj]
      exact bracketHomology_trefoil_2_0 R
    · exact absurd (sub_eq_iff_eq_add.1 hj) (h25 rfl)
    · rw [hj]
      exact bracketHomology_trefoil_2_4 R h2
    · rw [hj]
      exact bracketHomology_trefoil_3_0 R
    · rw [hj]
      exact bracketHomology_trefoil_3_2 R
    · exact absurd (sub_eq_iff_eq_add.1 hj) (h37 rfl)
    · exact absurd (sub_eq_iff_eq_add.1 hj) (h39 rfl)
  · exact subsingleton_bracketHomology R trefoil i (j - 3) fun x hx' => hx ⟨x, hx'⟩

/-! ### General properties -/

/-- Property. For a planar diagram the homology of the bracket is the homology, in the sense of
Mathlib, of a cochain complex of modules: its module in height `i` is the module of the chains of
height `i` and degree `j`, and its differential is the Khovanov differential. -/
theorem bracketHomology_eq_homology_cochainComplex (R : Type) [CommRing R] (D : PD)
    (hD : D.IsPlanar) (j : ℤ) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ) (e : ∀ i, C.X i ≃ₗ[R] ↥(bracketPiece R D i j)),
      (∀ (i : ℤ) (x : C.X i),
        ((e (i + 1) ((C.d i (i + 1)).hom x) : ↥(bracketPiece R D (i + 1) j)) :
          EnhancedState D → R) = differential R D (e i x : ↥(bracketPiece R D i j))) ∧
      ∀ i, Nonempty (C.homology i ≃ₗ[R] bracketHomology R D i j) :=
  exists_cochainComplex_homology R hD j

/-- Property. Every diagram is planar, so the homology of the bracket of a diagram is the homology,
in the sense of Mathlib, of the cochain complex of its chains of degree `j` with the Khovanov
differential. -/
theorem bracketHomology_eq_homology_cochainComplex_diagram (R : Type) [CommRing R]
    (D : PD) (j : ℤ) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ) (e : ∀ i, C.X i ≃ₗ[R] ↥(bracketPiece R D i j)),
      (∀ (i : ℤ) (x : C.X i),
        ((e (i + 1) ((C.d i (i + 1)).hom x) : ↥(bracketPiece R D (i + 1) j)) :
          EnhancedState D → R) = differential R D (e i x : ↥(bracketPiece R D i j))) ∧
      ∀ i, Nonempty (C.homology i ≃ₗ[R] bracketHomology R D i j) :=
  HomologySanity.bracketHomology_eq_homology_cochainComplex R D D.isPlanar j

/-- Value (the axiom `⟦○ L⟧ = V ⊗ ⟦L⟧` of the source, on homology). The homology of the bracket
of a diagram with a disjoint circle added is two copies of the homology of the bracket of the
diagram, with the degree raised by one (the added circle labelled `1`) and lowered by one (the
added circle labelled `x`). -/
theorem bracketHomology_addLoop (R : Type) [CommRing R] (D : PD) (i j : ℤ) :
    Nonempty (bracketHomology R D.addLoop i j ≃ₗ[R]
      bracketHomology R D i (j - 1) × bracketHomology R D i (j + 1)) := by
  classical
  let φ : Bool → (EnhancedState D.addLoop → R) →ₗ[R] (EnhancedState D → R) :=
    fun ℓ => LinearMap.funLeft R R fun x : EnhancedState D => x.addLoop ℓ
  have hφ : ∀ ℓ f x, φ ℓ f x = f (x.addLoop ℓ) := fun _ _ _ => rfl
  let mkf : (EnhancedState D → R) → (EnhancedState D → R) → EnhancedState D.addLoop → R :=
    fun g h S => if S.loopLabel = true then h S.removeLoop else g S.removeLoop
  have hmkf : ∀ g h, φ false (mkf g h) = g ∧ φ true (mkf g h) = h := by
    intro g h
    constructor <;> funext x <;>
      simp [hφ, mkf, EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop]
  have hext : ∀ f f', φ false f = φ false f' → φ true f = φ true f' → f = f' := by
    intro f f' h0 h1
    funext S
    rw [← EnhancedState.addLoop_removeLoop S]
    cases S.loopLabel
    · exact congrFun h0 S.removeLoop
    · exact congrFun h1 S.removeLoop
  have hd : ∀ ℓ f, φ ℓ (differential R D.addLoop f) = differential R D (φ ℓ f) := by
    intro ℓ f
    funext x
    rw [hφ, differential_apply, differential_apply, EnhancedState.sum_addLoop]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [incidence_addLoop, incidence_addLoop]
    simp only [EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop, hφ]
    cases ℓ <;> simp
  have hdeg : ∀ (x : EnhancedState D) (ℓ : Bool), (x.addLoop ℓ).height = x.height ∧
      (x.addLoop ℓ).qDegree = x.qDegree + if ℓ = true then -1 else 1 := by
    intro x ℓ
    refine ⟨?_, ?_⟩
    · rw [← EnhancedState.height_removeLoop, EnhancedState.removeLoop_addLoop]
    · rw [EnhancedState.qDegree_eq_removeLoop, EnhancedState.removeLoop_addLoop,
        EnhancedState.loopLabel_addLoop]
  have hP : ∀ (a b : ℤ) f, f ∈ bracketPiece R D.addLoop a b ↔
      φ false f ∈ bracketPiece R D a (b - 1) ∧ φ true f ∈ bracketPiece R D a (b + 1) := by
    intro a b f
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := h (x.addLoop false) hx
        rw [(hdeg x false).1, (hdeg x false).2] at h1
        have h2 := h1.2
        simp only [Bool.false_eq_true, if_false] at h2
        exact ⟨h1.1, by omega⟩
      · have h1 := h (x.addLoop true) hx
        rw [(hdeg x true).1, (hdeg x true).2] at h1
        have h2 := h1.2
        simp only [if_true] at h2
        exact ⟨h1.1, by omega⟩
    · rintro ⟨h0, h1⟩ S hS
      obtain ⟨x, ℓ, rfl⟩ : ∃ x ℓ, S = EnhancedState.addLoop x ℓ :=
        ⟨S.removeLoop, S.loopLabel, (EnhancedState.addLoop_removeLoop S).symm⟩
      rw [(hdeg x ℓ).1, (hdeg x ℓ).2]
      cases ℓ
      · have h2 := h0 x hS
        have h3 := h2.2
        exact ⟨h2.1, by simp only [Bool.false_eq_true, if_false]; omega⟩
      · have h2 := h1 x hS
        have h3 := h2.2
        exact ⟨h2.1, by simp only [if_true]; omega⟩
  let Z' : Submodule R (EnhancedState D.addLoop → R) :=
    LinearMap.ker (differential R D.addLoop) ⊓ bracketPiece R D.addLoop i j
  let Z₀ : Submodule R (EnhancedState D → R) :=
    LinearMap.ker (differential R D) ⊓ bracketPiece R D i (j - 1)
  let Z₁ : Submodule R (EnhancedState D → R) :=
    LinearMap.ker (differential R D) ⊓ bracketPiece R D i (j + 1)
  have hZ : ∀ f, f ∈ Z' ↔ φ false f ∈ Z₀ ∧ φ true f ∈ Z₁ := by
    intro f
    simp only [Z', Z₀, Z₁, Submodule.mem_inf, LinearMap.mem_ker, hP i j f]
    constructor
    · rintro ⟨hf, h0, h1⟩
      exact ⟨⟨by rw [← hd, hf, map_zero], h0⟩, ⟨by rw [← hd, hf, map_zero], h1⟩⟩
    · rintro ⟨⟨hf0, h0⟩, ⟨hf1, h1⟩⟩
      refine ⟨hext _ _ ?_ ?_, h0, h1⟩
      · rw [hd, hf0, map_zero]
      · rw [hd, hf1, map_zero]
  let r₀ : ↥Z' →ₗ[R] ↥Z₀ :=
    ((φ false).comp Z'.subtype).codRestrict Z₀ fun f => ((hZ f.1).1 f.2).1
  let r₁ : ↥Z' →ₗ[R] ↥Z₁ :=
    ((φ true).comp Z'.subtype).codRestrict Z₁ fun f => ((hZ f.1).1 f.2).2
  let Q₀ : Submodule R ↥Z₀ :=
    ((bracketPiece R D (i - 1) (j - 1)).map (differential R D)).comap Z₀.subtype
  let Q₁ : Submodule R ↥Z₁ :=
    ((bracketPiece R D (i - 1) (j + 1)).map (differential R D)).comap Z₁.subtype
  let F : ↥Z' →ₗ[R] (↥Z₀ ⧸ Q₀) × (↥Z₁ ⧸ Q₁) := (Q₀.mkQ.comp r₀).prod (Q₁.mkQ.comp r₁)
  have hsurj : Function.Surjective F := by
    rintro ⟨a, b⟩
    obtain ⟨g, rfl⟩ := Q₀.mkQ_surjective a
    obtain ⟨h, rfl⟩ := Q₁.mkQ_surjective b
    have hm := hmkf g.1 h.1
    have hmem : mkf g.1 h.1 ∈ Z' := (hZ _).2 ⟨by rw [hm.1]; exact g.2, by rw [hm.2]; exact h.2⟩
    refine ⟨⟨mkf g.1 h.1, hmem⟩, Prod.ext ?_ ?_⟩
    · show Q₀.mkQ (r₀ ⟨_, hmem⟩) = Q₀.mkQ g
      congr 1
      exact Subtype.ext hm.1
    · show Q₁.mkQ (r₁ ⟨_, hmem⟩) = Q₁.mkQ h
      congr 1
      exact Subtype.ext hm.2
  have hker : ((bracketPiece R D.addLoop (i - 1) j).map (differential R D.addLoop)).comap
      Z'.subtype = LinearMap.ker F := by
    ext f
    have hF : F f = 0 ↔
        (∃ u ∈ bracketPiece R D (i - 1) (j - 1), differential R D u = φ false f.1) ∧
          ∃ v ∈ bracketPiece R D (i - 1) (j + 1), differential R D v = φ true f.1 := by
      rw [Prod.ext_iff]
      show (Q₀.mkQ (r₀ f) = 0 ∧ Q₁.mkQ (r₁ f) = 0) ↔ _
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.Quotient.mk_eq_zero]
      rfl
    rw [LinearMap.mem_ker, hF, Submodule.mem_comap, Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hwf⟩
      have hw' := (hP (i - 1) j w).1 hw
      have hwf' : differential R D.addLoop w = f.1 := hwf
      exact ⟨⟨φ false w, hw'.1, by rw [← hd, hwf']⟩, ⟨φ true w, hw'.2, by rw [← hd, hwf']⟩⟩
    · rintro ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
      have hm := hmkf u v
      refine ⟨mkf u v, (hP (i - 1) j _).2 ⟨by rw [hm.1]; exact hu, by rw [hm.2]; exact hv⟩,
        hext _ _ ?_ ?_⟩
      · rw [hd, hm.1, hu']
        rfl
      · rw [hd, hm.2, hv']
        rfl
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective hsurj)⟩

/-- Value (the axiom `⟦○ L⟧ = V ⊗ ⟦L⟧` of the source, for the round circle). The homology of the
bracket of two disjoint circles is `V ⊗ V`: at height `0` it is free of rank one in the degrees
`-2` and `2` and free of rank two in the degree `0`. -/
theorem bracketHomology_unlink_two (R : Type) [CommRing R] :
    Nonempty (bracketHomology R (unlink 2) 0 (-2) ≃ₗ[R] R) ∧
      Nonempty (bracketHomology R (unlink 2) 0 0 ≃ₗ[R] R × R) ∧
      Nonempty (bracketHomology R (unlink 2) 0 2 ≃ₗ[R] R) := by
  have hdeg : ∀ j : ℤ, j ≠ 1 → j ≠ -1 → Subsingleton (bracketHomology R unknot 0 j) := by
    intro j h1 h2
    refine subsingleton_bracketHomology R unknot 0 j fun x hx => ?_
    have hmem := degree_mem degrees_unknot x
    rw [hx.1, hx.2] at hmem
    simp at hmem
    omega
  obtain ⟨e1⟩ := bracketHomology_unknot_0_1 R
  obtain ⟨e2⟩ := bracketHomology_unknot_0_neg1 R
  obtain ⟨a⟩ := bracketHomology_addLoop R unknot 0 (-2)
  obtain ⟨b⟩ := bracketHomology_addLoop R unknot 0 0
  obtain ⟨c⟩ := bracketHomology_addLoop R unknot 0 2
  have s1 : Subsingleton (bracketHomology R unknot 0 (-2 - 1)) := hdeg _ (by decide) (by decide)
  have s2 : Subsingleton (bracketHomology R unknot 0 (2 + 1)) := hdeg _ (by decide) (by decide)
  let _ : Unique (bracketHomology R unknot 0 (-2 - 1)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let _ : Unique (bracketHomology R unknot 0 (2 + 1)) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨⟨a.trans (LinearEquiv.uniqueProd.trans e2)⟩, ⟨b.trans (e2.prodCongr e1)⟩,
    ⟨c.trans (LinearEquiv.prodUnique.trans e1)⟩⟩

/-- Two disjoint circles have no crossings of either sign. -/
theorem card_sign_unlink_two (o : (unlink 2).Orientation) (s : ℤ) :
    (Finset.univ.filter fun c : Fin (unlink 2).numCrossings => (unlink 2).sign o c = s).card = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0)

/-- Value. Two disjoint circles, with any orientations, have `Kh = (q + q⁻¹)²`: the homology is
free of rank one in the bidegrees `(0, -2)` and `(0, 2)` and free of rank two in the bidegree
`(0, 0)`. -/
theorem homology_unlink_two (R : Type) [CommRing R] (o : (unlink 2).Orientation) :
    Nonempty (homology R (unlink 2) o 0 (-2) ≃ₗ[R] R) ∧
      Nonempty (homology R (unlink 2) o 0 0 ≃ₗ[R] R × R) ∧
      Nonempty (homology R (unlink 2) o 0 2 ≃ₗ[R] R) := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := bracketHomology_unlink_two R
  have h (s : ℤ) := card_sign_unlink_two o s
  exact ⟨⟨(homologyEquiv R (unlink 2) o 0 (-2) 0 (-2) (by rw [h]; rfl)
      (by rw [h, h]; rfl)).trans e1⟩,
    ⟨(homologyEquiv R (unlink 2) o 0 0 0 0 (by rw [h]; rfl) (by rw [h, h]; rfl)).trans e2⟩,
    ⟨(homologyEquiv R (unlink 2) o 0 2 0 2 (by rw [h]; rfl) (by rw [h, h]; rfl)).trans e3⟩⟩

/-- Value. The homology of two disjoint circles vanishes in every other bidegree. -/
theorem homology_unlink_two_eq_zero (R : Type) [CommRing R] (o : (unlink 2).Orientation)
    (i j : ℤ) (h : (i, j) ≠ (0, -2) ∧ (i, j) ≠ (0, 0) ∧ (i, j) ≠ (0, 2)) :
    Subsingleton (homology R (unlink 2) o i j) := by
  have hc (s : ℤ) := card_sign_unlink_two o s
  refine ((homologyEquiv R (unlink 2) o i j i j (by rw [hc]; simp)
    (by rw [hc, hc]; simp)).toEquiv.subsingleton_congr).2
    (subsingleton_bracketHomology R (unlink 2) i j fun x hx => ?_)
  have hx' : ∀ x : EnhancedState (unlink 2),
      x.height = 0 ∧ (x.qDegree = -2 ∨ x.qDegree = 0 ∨ x.qDegree = 2) := by decide
  obtain ⟨h0, hq⟩ := hx' x
  rw [hx.1] at h0
  rw [hx.2] at hq
  simp only [ne_eq, Prod.mk.injEq, not_and] at h
  omega

/-- Property (the axiom of the source for a crossing, on chains: the bracket of a diagram is the
flattened complex `0 → ⟦0-smoothing⟧ → ⟦1-smoothing⟧{1} → 0`). Let `c` be a crossing of a planar
diagram `D`.  The chains of `D` are the direct sum of the chains of the two smoothings of `c`; a
chain of the `0`-smoothing keeps its height and degree, and a chain of the `1`-smoothing has both
raised by one; the differential maps the chains of the `1`-smoothing to themselves, by the
differential of the smoothed diagram if `c` is the last crossing; and the differential of a
chain of the `0`-smoothing is its differential in the smoothed diagram plus a chain of the
`1`-smoothing. -/
theorem bracket_crossing (R : Type) [CommRing R] (D : PD) (hD : D.IsPlanar) (c : D.Crossing) :
    IsCompl (LinearMap.range (resolveIncl R D c false))
        (LinearMap.range (resolveIncl R D c true)) ∧
      Function.Injective (resolveIncl R D c false) ∧
      Function.Injective (resolveIncl R D c true) ∧
      (∀ y i j, resolveIncl R D c false y ∈ bracketPiece R D i j ↔
        y ∈ bracketPiece R (D.resolve c false) i j) ∧
      (∀ y i j, resolveIncl R D c true y ∈ bracketPiece R D (i + 1) (j + 1) ↔
        y ∈ bracketPiece R (D.resolve c true) i j) ∧
      (∀ y, differential R D (resolveIncl R D c true y) ∈
        LinearMap.range (resolveIncl R D c true)) ∧
      ((∀ k, k ≤ c) → ∀ y, differential R D (resolveIncl R D c true y) =
        resolveIncl R D c true (differential R (D.resolve c true) y)) ∧
      ∀ y, differential R D (resolveIncl R D c false y) -
          resolveIncl R D c false (differential R (D.resolve c false) y) ∈
        LinearMap.range (resolveIncl R D c true) := by
  have hfalse : ∀ S : EnhancedState D, ¬ S.state c = true → S.state c = false := by
    intro S h
    cases hc : S.state c
    · rfl
    · exact absurd hc h
  refine ⟨⟨Submodule.disjoint_def.2 fun f h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun f => ?_⟩, resolveIncl_injective R,
    resolveIncl_injective R, fun y i j => ?_, fun y i j => ?_, fun y => ?_, fun hc y => ?_,
    fun y => ?_⟩
  · funext S
    by_contra hS
    have e0 := (mem_range_resolveIncl R).1 h0 S hS
    have e1 := (mem_range_resolveIncl R).1 h1 S hS
    rw [e0] at e1
    exact Bool.false_ne_true e1
  · refine ⟨fun S => if S.state c = false then f S else 0,
      fun S => if S.state c = true then f S else 0, ?_, ?_, ?_⟩
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · refine (mem_range_resolveIncl R).2 fun S hS => ?_
      by_contra h
      exact hS (if_neg h)
    · funext S
      show (if S.state c = false then f S else 0) + (if S.state c = true then f S else 0) = f S
      cases S.state c
      · rw [if_pos rfl, if_neg Bool.false_ne_true, add_zero]
      · rw [if_neg (Bool.false_ne_true ∘ Eq.symm), if_pos rfl, zero_add]
  · have h := resolveIncl_mem_bracketPiece_iff R (D := D) (c := c) (e := false) y i j
    simpa using h
  · have h := resolveIncl_mem_bracketPiece_iff R (D := D) (c := c) (e := true) y i j
    simpa using h
  · refine (mem_range_resolveIncl R).2 fun T hT => ?_
    by_contra h
    exact hT (differential_resolveIncl_true_apply R y (hfalse T h))
  · exact differential_resolveIncl_true_of_last R (isMergeSplit_of_isPlanar hD) hc y
  · refine (mem_range_resolveIncl R).2 fun T hT => ?_
    by_contra h
    refine hT ?_
    rw [Pi.sub_apply, differential_resolveIncl_apply R (isMergeSplit_of_isPlanar hD) 1
      (fun k => if_neg fun hh => Bool.false_ne_true hh.1) y (hfalse T h), Int.cast_one, one_mul,
      sub_self]

/-- Property. Every diagram is planar, so the axiom of the source for a crossing holds on the
chains of every diagram, in the form of `bracket_crossing`. -/
theorem bracket_crossing_diagram (R : Type) [CommRing R] (D : PD) (c : D.Crossing) :
    IsCompl (LinearMap.range (resolveIncl R D c false))
        (LinearMap.range (resolveIncl R D c true)) ∧
      Function.Injective (resolveIncl R D c false) ∧
      Function.Injective (resolveIncl R D c true) ∧
      (∀ y i j, resolveIncl R D c false y ∈ bracketPiece R D i j ↔
        y ∈ bracketPiece R (D.resolve c false) i j) ∧
      (∀ y i j, resolveIncl R D c true y ∈ bracketPiece R D (i + 1) (j + 1) ↔
        y ∈ bracketPiece R (D.resolve c true) i j) ∧
      (∀ y, differential R D (resolveIncl R D c true y) ∈
        LinearMap.range (resolveIncl R D c true)) ∧
      ((∀ k, k ≤ c) → ∀ y, differential R D (resolveIncl R D c true y) =
        resolveIncl R D c true (differential R (D.resolve c true) y)) ∧
      ∀ y, differential R D (resolveIncl R D c false y) -
          resolveIncl R D c false (differential R (D.resolve c false) y) ∈
        LinearMap.range (resolveIncl R D c true) :=
  HomologySanity.bracket_crossing R D D.isPlanar c

/-- Property. The homology of the bracket does not depend on the numbering of the crossings, by
which the signs of the differential are chosen, nor on the dart from which the four darts of a
crossing are counted: two planar codes of the same diagram have the same homology. -/
theorem bracketHomology_iso (R : Type) [CommRing R] (D D' : PD) (h : D.Iso D')
    (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j) :=
  nonempty_bracketHomologyEquiv_of_iso R h hD i j

/-- Property. Every diagram is planar, so two codes of the same diagram have the same homology of
the bracket. -/
theorem bracketHomology_iso_diagram (R : Type) [CommRing R] (D D' : PD) (h : D.Iso D')
    (i j : ℤ) :
    Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j) :=
  HomologySanity.bracketHomology_iso R D D' h D.isPlanar i j

/-- Property. The same for oriented diagrams: two planar codes of the same diagram whose
orientations correspond have the same homology. -/
theorem homology_isoCarrying (R : Type) [CommRing R] (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (h : PD.IsoCarrying D D' o.out o'.out) (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (homology R D' o' i j ≃ₗ[R] homology R D o i j) :=
  nonempty_homologyEquiv_of_isoCarrying R h hD i j

/-- Property. Every diagram is planar, so two codes of the same oriented diagram whose orientations
correspond have the same homology. -/
theorem homology_isoCarrying_diagram (R : Type) [CommRing R] (D D' : PD) (o : D.Orientation)
    (o' : D'.Orientation) (h : PD.IsoCarrying D D' o.out o'.out) (i j : ℤ) :
    Nonempty (homology R D' o' i j ≃ₗ[R] homology R D o i j) :=
  HomologySanity.homology_isoCarrying R D D' o o' h D.isPlanar i j

/-- Property (Section 1.1 of the source). The graded Euler characteristic of the homology of the
bracket of a planar diagram over a field, the sum of `(-1)ⁱ qʲ dim H^{i,j}`, is the Kauffman
bracket of the diagram in the normalization of the source: the sum of `(-1)ʳ qʳ (q + q⁻¹)ᵏ` over
the states, with `r` crossings smoothed by `1` and `k` circles. -/
theorem finsum_negOnePow_finrank_bracketHomology_eq (F : Type) [Field F] (D : PD)
    (hD : D.IsPlanar) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (Module.finrank F (bracketHomology F D p.1 p.2) : ℤ)) •
        (LaurentPolynomial.T p.2 : LaurentPolynomial ℤ) = LinkPoly.qBracket D :=
  finsum_negOnePow_finrank_bracketHomology_eq_qBracket F hD

/-- Property (Section 1.1 of the source). Every diagram is planar, so the graded Euler
characteristic of the homology of the bracket of a diagram over a field is its Kauffman bracket
in the normalization of the source. -/
theorem finsum_negOnePow_finrank_bracketHomology_eq_diagram (F : Type) [Field F] (D : PD) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (Module.finrank F (bracketHomology F D p.1 p.2) : ℤ)) •
        (LaurentPolynomial.T p.2 : LaurentPolynomial ℤ) = LinkPoly.qBracket D :=
  HomologySanity.finsum_negOnePow_finrank_bracketHomology_eq F D D.isPlanar

/-- Property. The graded Euler characteristic of the homology of a planar diagram over a field,
the sum of `(-1)ⁱ qʲ dim H^{i,j}`, is the unnormalized Jones polynomial of the diagram. -/
theorem finsum_negOnePow_finrank_homology_eq (F : Type) [Field F] (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (Module.finrank F (homology F D o p.1 p.2) : ℤ)) •
        (LaurentPolynomial.T p.2 : LaurentPolynomial ℤ) = LinkPoly.unnormalizedJones D o :=
  finsum_negOnePow_finrank_homology_eq_unnormalizedJones F hD o

/-- Property. Every diagram is planar, so the graded Euler characteristic of the homology of an
oriented diagram over a field is its unnormalized Jones polynomial. -/
theorem finsum_negOnePow_finrank_homology_eq_diagram (F : Type) [Field F] (D : PD)
    (o : D.Orientation) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) * (Module.finrank F (homology F D o p.1 p.2) : ℤ)) •
        (LaurentPolynomial.T p.2 : LaurentPolynomial ℤ) = LinkPoly.unnormalizedJones D o :=
  HomologySanity.finsum_negOnePow_finrank_homology_eq F D D.isPlanar o

/-- Property. No edge of the cube of a diagram contributes the zero map of the remaining case to
the differential: at every state `s` with the 0-smoothing at the crossing `c`, the differential of
the basis vector of some enhanced state over `s` has, at some enhanced state over the state with
the 1-smoothing at `c`, the sign of the edge as coefficient. -/
theorem exists_differential_single_eq_neg_one_pow (R : Type) [CommRing R] (D : PD)
    (s : D.State) (c : D.Crossing) (hs : s c = false) :
    ∃ x y : EnhancedState D, x.state = s ∧ y.state = Function.update s c true ∧
      differential R D (Pi.single x 1) y =
        (-1) ^ (Finset.univ.filter fun k => k < c ∧ s k = true).card := by
  obtain ⟨x, y, hx, hy, h⟩ := exists_differentialCoeff_eq_neg_one_pow D s c hs
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← differentialCoeff_eq_differential_single, h]
  push_cast
  rfl

end HomologySanity

end KhovanovB
