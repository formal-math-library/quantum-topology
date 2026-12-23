/-
Tests for the groupoid cardinality measure on the isomorphism classes of principal bundles.
-/
import Canon.FiniteGauge.IsoClassMeasure
import Canon.FiniteGauge.PartitionFunction.Sanity
import Canon.Lemmas.FiniteGauge.IsoClassCard
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the measure on the isomorphism classes of principal bundles

* The form of the source: the class of `P` has measure `1 / #Aut P`; isomorphic bundles have
  isomorphic groups of automorphisms; the measure is the only function on the classes with these
  values, and the partition function is the total measure.
* Values: over a connected base the measure of the class of `P` is the reciprocal of the order
  of the centraliser of the holonomy of `P`; it is `1 / #Γ` for a commutative group and over a
  simply connected base, `1` over the empty space, and the default `0` for an infinite group
  over a point. The source's kind of example: over the circle, for the group with two elements,
  there are two classes, of measure `1 / 2` each.
* What it is not: it is not the counting measure, and it is not constant `1 / #Γ`: if all the
  classes over the circle have measure `1 / #Γ`, the group is commutative, and for the symmetric
  group on three letters some class over the circle has another measure than `1 / 6`.
-/

namespace FiniteGauge.IsoClassMeasureSanity

universe u v

open CategoryTheory

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Property. The form of the source: the class of a bundle `P` has the measure `1 / #Aut P`. -/
theorem isoClassMeasure_mk (P : PrincipalBundleB Γ X) :
    isoClassMeasure (Quotient.mk (isIsomorphicSetoid _) P) = 1 / (Nat.card (Aut P) : ℚ) :=
  rfl

/-- Property. The reason of the source: isomorphic bundles have isomorphic groups of
automorphisms, and so the same number of automorphisms. -/
theorem nonempty_aut_mulEquiv_of_isIsomorphic {P Q : PrincipalBundleB Γ X}
    (h : IsIsomorphic P Q) :
    Nonempty (Aut P ≃* Aut Q) ∧ Nat.card (Aut P) = Nat.card (Aut Q) := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.conjAut⟩, Nat.card_congr e.conjAut.toEquiv⟩

/-- Property. The measure is the only function on the set of the isomorphism classes that gives
the class of every bundle `P` the value `1 / #Aut P`. -/
theorem eq_isoClassMeasure_of_forall_mk
    (ν : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → ℚ)
    (h : ∀ P : PrincipalBundleB Γ X,
      ν (Quotient.mk (isIsomorphicSetoid _) P) = 1 / (Nat.card (Aut P) : ℚ)) :
    ν = isoClassMeasure := by
  funext c
  induction c using Quotient.inductionOn with | h P =>
  exact h P

/-- Property. The partition function `FiniteGauge.partitionFunction` of the untwisted theory is
the total measure of the set of the isomorphism classes, its volume. -/
theorem partitionFunction_eq_finsum_isoClassMeasure (Γ : Type v) [Group Γ] (X : Type u)
    [TopologicalSpace X] :
    partitionFunction Γ X =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)), isoClassMeasure c :=
  rfl

/-- Value. Over a path-connected, locally path-connected base the measure of the class of `P`
is the reciprocal of the order of the centraliser of the image of the holonomy of `P`. -/
theorem isoClassMeasure_mk_eq_one_div_card_centralizer [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (P : PrincipalBundleB Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    isoClassMeasure (Quotient.mk (isIsomorphicSetoid _) P) =
      1 / (Nat.card (Subgroup.centralizer (Set.range (P.holonomy e))) : ℚ) :=
  mass_eq_one_div_card_centralizer P e

/-- Value. For a commutative group and a connected base every class has the measure `1 / #Γ`. -/
theorem isoClassMeasure_eq_one_div_card_of_commGroup {A : Type v} [CommGroup A]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (c : Quotient (isIsomorphicSetoid (PrincipalBundleB A X))) :
    isoClassMeasure c = 1 / (Nat.card A : ℚ) := by
  induction c using Quotient.inductionOn with | h P =>
  exact mass_eq_one_div_card_of_commGroup P

/-- Value. Over a simply connected, locally path-connected base, a point for example, every
class has the measure `1 / #Γ`. -/
theorem isoClassMeasure_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :
    isoClassMeasure c = 1 / (Nat.card Γ : ℚ) := by
  induction c using Quotient.inductionOn with | h P =>
  rw [isoClassMeasure_mk, P.card_aut_of_simplyConnectedSpace]

/-- Property. For a finite group and a connected base the measure of a class is positive, and
it is at most `1`. -/
theorem isoClassMeasure_pos_and_le_one [Finite Γ] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :
    0 < isoClassMeasure c ∧ isoClassMeasure c ≤ 1 := by
  induction c using Quotient.inductionOn with | h P =>
  refine ⟨mass_pos P, ?_⟩
  have := (finite_aut_and_card_aut_dvd P).1
  have h : (1 : ℚ) ≤ (Nat.card (Aut P) : ℚ) := by exact_mod_cast Nat.card_pos
  rw [isoClassMeasure_mk, div_le_one (by linarith)]
  exact h

/-- Non-example. The measure is not the counting measure: for a finite group with more than one
element and a simply connected base no class has the measure `1`. -/
theorem isoClassMeasure_ne_one [Finite Γ] [Nontrivial Γ] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :
    isoClassMeasure c ≠ 1 := by
  have h : (1 : ℚ) < Nat.card Γ := by exact_mod_cast Finite.one_lt_card
  rw [isoClassMeasure_of_simplyConnectedSpace c]
  intro h1
  rw [div_eq_iff (by positivity)] at h1
  linarith

end General

/-- Value. Over a point every class has the measure `1 / #Γ`. -/
theorem isoClassMeasure_punit (Γ : Type) [Group Γ]
    (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{1}))) :
    isoClassMeasure c = 1 / (Nat.card Γ : ℚ) :=
  isoClassMeasure_of_simplyConnectedSpace c

/-- Value. For an infinite group the class of the bundles over a point has the default measure
`0`: these bundles have infinitely many automorphisms. -/
theorem isoClassMeasure_punit_of_infinite (Γ : Type) [Group Γ] [Infinite Γ]
    (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ PUnit.{1}))) :
    isoClassMeasure c = 0 := by
  rw [isoClassMeasure_punit, Nat.card_eq_zero_of_infinite]
  simp

/-- Value. Over the empty space every class has the measure `1`, whatever the group is: the only
automorphism of a bundle over the empty space is the identity. -/
theorem isoClassMeasure_of_isEmpty (Γ : Type) [Group Γ] (X : Type) [TopologicalSpace X]
    [IsEmpty X] (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :
    isoClassMeasure c = 1 := by
  induction c using Quotient.inductionOn with | h P =>
  have hempty : IsEmpty P.TotalSpace := ⟨fun e => isEmptyElim (P.proj e)⟩
  have : Subsingleton (Aut P) :=
    ⟨fun a b => Iso.ext (PrincipalBundleB.Hom.ext (funext fun e => (hempty.false e).elim))⟩
  rw [isoClassMeasure_mk, Nat.card_unique]
  simp

/-- Example. The source's kind of example: over the circle, for the group with two elements,
there are exactly two isomorphism classes of bundles, each of measure `1 / 2`. -/
theorem isoClassMeasure_circle_zmod_two :
    Nat.card (Quotient (isIsomorphicSetoid
      (PrincipalBundleB (Multiplicative (ZMod 2)) Circle))) = 2 ∧
    ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB (Multiplicative (ZMod 2)) Circle)),
      isoClassMeasure c = 1 / 2 := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  refine ⟨?_, fun c => ?_⟩
  · rw [PrincipalBundleB.card_isoClass_circle,
      ← Nat.card_congr (ConjClasses.mkEquiv (α := Multiplicative (ZMod 2))),
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  · rw [isoClassMeasure_eq_one_div_card_of_commGroup c,
      Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)), Fintype.card_multiplicative,
      ZMod.card]
    norm_num

/-- Property. The measure is not `1 / #Γ` in general: if every class of bundles over the circle
has the measure `1 / #Γ`, for a finite group `Γ`, then `Γ` is commutative. -/
theorem mul_comm_of_forall_isoClassMeasure_circle_eq (Γ : Type) [Group Γ] [Finite Γ]
    (h : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle)),
      isoClassMeasure c = 1 / (Nat.card Γ : ℚ)) (a b : Γ) : a * b = b * a := by
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have hfin : Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle))) :=
    Nat.finite_of_card_ne_zero (by
      rw [PrincipalBundleB.card_isoClass_circle]
      exact Nat.card_pos.ne')
  have h1 : partitionFunction Γ Circle = 1 := partitionFunction_circle Γ
  have _ := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle)))
  rw [partitionFunction_eq_finsum_isoClassMeasure, finsum_congr h, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    PrincipalBundleB.card_isoClass_circle, nsmul_eq_mul] at h1
  have h2 : Nat.card (ConjClasses Γ) = Nat.card Γ := by
    have h3 : (Nat.card (ConjClasses Γ) : ℚ) = Nat.card Γ := by
      field_simp at h1
      exact h1
    exact_mod_cast h3
  have hinj : Function.Injective (ConjClasses.mk : Γ → ConjClasses Γ) :=
    (Function.Surjective.bijective_of_nat_card_le ConjClasses.mk_surjective h2.ge).1
  have h4 : b * a * b⁻¹ = a :=
    hinj (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨b, rfl⟩).symm)
  calc a * b = b * a * b⁻¹ * b := by rw [h4]
    _ = b * a := by group

/-- Non-example. For the symmetric group on three letters, of order six, some class of bundles
over the circle has a measure other than `1 / 6`: the measure is not constant. -/
theorem exists_isoClassMeasure_circle_perm_three_ne :
    ∃ c : Quotient (isIsomorphicSetoid (PrincipalBundleB (Equiv.Perm (Fin 3)) Circle)),
      isoClassMeasure c ≠ 1 / 6 := by
  by_contra hex
  have hne : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB (Equiv.Perm (Fin 3)) Circle)),
      isoClassMeasure c = 1 / 6 := fun c => by
    by_contra hc
    exact hex ⟨c, hc⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have h := mul_comm_of_forall_isoClassMeasure_circle_eq (Equiv.Perm (Fin 3))
    (fun c => by rw [hne c, hcard]; norm_num) (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact absurd h (by decide)

end FiniteGauge.IsoClassMeasureSanity
