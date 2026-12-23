import Canon.AlgebraicTopology.Cohomology.ClassifyingSpaceCohomology
import Canon.Lemmas.MilnorJoin.Cohomology
import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Topology.UniversalPrincipalBundle.Sanity
import Mathlib.Topology.Instances.ZMod

/-!
# Tests for the group cohomology of a topological group

The group `H^0(BG; F)` is the group of coefficients, for every group `G` with a topology. For a
trivial group the groups `H^k(BG; F)` vanish in positive degrees, and `H^0(BG; ℤ) = ℤ`. For a discrete group `G` the
group `H^1(BG; F)` is the group of the homomorphisms `G → F`: for the group with two elements
and the coefficients `ℤ/2` it has two elements, and for the infinite cyclic group and integer
coefficients it is infinite cyclic. The group cohomology of `G` is not the cohomology of the
underlying space of `G`, nor that of the total space `EG`: for the discrete group `ℤ/2` with
coefficients `ℤ/2`, the zeroth cohomology of the underlying space has four elements and
`H^0(BG; ℤ/2)` two, and the first cohomology of `EG` is trivial while `H^1(BG; ℤ/2)` is not.

The group cohomology does not depend on the model of the classifying space: the base of every
universal principal `G`-bundle of a topological group `G` has the same cohomology. So the group
cohomology of the group of the translations by integers is the cohomology of the circle, and
that of the contractible group `ℝ` vanishes in positive degrees.
-/

namespace AlgebraicTopology.ClassifyingSpaceCohomologySanity

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] (F : Type v) [AddCommGroup F]

/-- The zeroth group cohomology of a topological group is the group of coefficients:
`H^0(BG; F) ≃ F`. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_zero :
    Nonempty (classifyingSpaceCohomology G F 0 ≃+ F) :=
  MilnorJoin.nonempty_addEquiv_cohomology_zero G F

/-- The zeroth group cohomology of the group with two elements with coefficients `ℤ/2` is
`ℤ/2`. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_zero_zmod_two :
    Nonempty (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 0 ≃+ ZMod 2) :=
  nonempty_addEquiv_classifyingSpaceCohomology_zero (Multiplicative (ZMod 2)) (ZMod 2)

/-- The zeroth integral group cohomology of the trivial group is `ℤ`. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_zero_unit :
    Nonempty (classifyingSpaceCohomology Unit ℤ 0 ≃+ ℤ) :=
  nonempty_addEquiv_classifyingSpaceCohomology_zero Unit ℤ

/-- The group cohomology of a trivial group vanishes in positive degrees. -/
theorem subsingleton_classifyingSpaceCohomology_of_subsingleton [Subsingleton G] {k : ℕ}
    (hk : k ≠ 0) : Subsingleton (classifyingSpaceCohomology G F k) :=
  MilnorJoin.subsingleton_cohomology_of_subsingleton G F hk

/-- The first group cohomology of a discrete group `G` is the group of the homomorphisms from
`G` to the group of coefficients: `H^1(BG; F) ≃ Hom (G, F)`. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_one [DiscreteTopology G] :
    Nonempty (classifyingSpaceCohomology G F 1 ≃+ (Additive G →+ F)) :=
  MilnorJoin.nonempty_addEquiv_cohomology_one G F

/-- The group of the additive maps from `ℤ/2` to `ℤ/2` has two elements. -/
theorem card_addMonoidHom_zmod_two :
    Nat.card (Additive (Multiplicative (ZMod 2)) →+ ZMod 2) = 2 := by
  have e : (Additive (Multiplicative (ZMod 2)) →+ ZMod 2) ≃ ZMod 2 :=
    (AddEquiv.additiveMultiplicative (ZMod 2)).addMonoidHomCongrLeftEquiv.trans
      { toFun := fun f => f 1
        invFun := fun a => AddMonoidHom.mulLeft a
        left_inv := fun f => by
          ext x
          fin_cases x
          · exact (mul_zero (f 1)).trans (map_zero f).symm
          · exact mul_one (f 1)
        right_inv := fun a => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- The first group cohomology of the group with two elements with coefficients `ℤ/2` has two
elements: `H^1(B(ℤ/2); ℤ/2) = ℤ/2`. -/
theorem card_classifyingSpaceCohomology_one_zmod_two :
    Nat.card (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 1) = 2 := by
  obtain ⟨e⟩ := nonempty_addEquiv_classifyingSpaceCohomology_one (Multiplicative (ZMod 2)) (ZMod 2)
  rw [Nat.card_congr e.toEquiv, card_addMonoidHom_zmod_two]

/-- The first group cohomology of the group with two elements with coefficients `ℤ/2` is not
trivial. -/
theorem nontrivial_classifyingSpaceCohomology_one_zmod_two :
    Nontrivial (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 1) := by
  have h := card_classifyingSpaceCohomology_one_zmod_two
  have : Finite (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 1) :=
    Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  exact Finite.one_lt_card_iff_nontrivial.1 (by rw [h]; norm_num)

/-- The first integral group cohomology of the infinite cyclic group is infinite cyclic:
`H^1(Bℤ; ℤ) ≃ ℤ`. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_one_int :
    Nonempty (classifyingSpaceCohomology (Multiplicative ℤ) ℤ 1 ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_addEquiv_classifyingSpaceCohomology_one (Multiplicative ℤ) ℤ
  exact ⟨e.trans (((AddEquiv.additiveMultiplicative ℤ).symm.addMonoidHomCongrLeft).symm.trans
    (zmultiplesAddHom ℤ).symm)⟩

/-- The group cohomology of a topological group is not the cohomology of its underlying space:
for the discrete group with two elements and the coefficients `ℤ/2`, the zeroth cohomology of the
underlying space is not isomorphic to `H^0(B(ℤ/2); ℤ/2)`. -/
theorem isEmpty_addEquiv_classifyingSpaceCohomology_zero_zmod_two :
    IsEmpty (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 0 ≃+
      singularCohomologyB ℤ (Multiplicative (ZMod 2)) (ZMod 2) 0) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a⟩ := nonempty_addEquiv_classifyingSpaceCohomology_zero (Multiplicative (ZMod 2)) (ZMod 2)
  obtain ⟨b⟩ := nonempty_addEquiv_cohomology_zero_of_discreteTopology (Multiplicative (ZMod 2))
    (ZMod 2)
  have h := Nat.card_congr ((a.symm.trans e).trans b).toEquiv
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  revert h
  decide

/-- The group cohomology of a topological group is not the cohomology of the total space `EG`
of its universal bundle: for the discrete group with two elements and the coefficients `ℤ/2`,
the first cohomology of `EG` is not isomorphic to `H^1(B(ℤ/2); ℤ/2)`. -/
theorem isEmpty_addEquiv_classifyingSpaceCohomology_one_zmod_two :
    IsEmpty (classifyingSpaceCohomology (Multiplicative (ZMod 2)) (ZMod 2) 1 ≃+
      singularCohomologyB ℤ (MilnorJoin.Point (Multiplicative (ZMod 2))) (ZMod 2) 1) := by
  refine ⟨fun e => ?_⟩
  have := nontrivial_classifyingSpaceCohomology_one_zmod_two
  have := MilnorJoin.subsingleton_cohomology_point_one (Multiplicative (ZMod 2)) (ZMod 2)
  exact not_subsingleton _ e.toEquiv.subsingleton

/-- The group cohomology does not depend on the model of the classifying space: for every
universal principal `G`-bundle `Y → B` of a topological group `G`, the cohomology `H^k(B; F)` of
its base is isomorphic to the group cohomology `H^k(BG; F)`. -/
theorem nonempty_addEquiv_of_isUniversalPrincipalBundle [IsTopologicalGroup G] {Y : Type*}
    {B : Type u} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) (k : ℕ) :
    Nonempty (classifyingSpaceCohomology G F k ≃+ singularCohomologyB ℤ B F k) := by
  obtain ⟨e⟩ := IsUniversalPrincipalBundle.nonempty_homotopyEquiv
    (IsUniversalPrincipalBundle.milnorJoin_proj G) h
  exact ⟨(singularCohomologyB.equivOfHomotopyEquiv ℤ F k e).toAddEquiv⟩

/-- The circle is a classifying space of the group of the integers, by the universal covering
`ℝ → ℝ / ℤ`: the group cohomology of the group of the translations by integers is the cohomology
of the circle. -/
theorem nonempty_addEquiv_classifyingSpaceCohomology_zmultiples (k : ℕ) :
    Nonempty (classifyingSpaceCohomology (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) F k ≃+
      singularCohomologyB ℤ UnitAddCircle F k) :=
  nonempty_addEquiv_of_isUniversalPrincipalBundle _ F IsUniversalPrincipalBundle.addCircle_coe k

/-- The group cohomology of the contractible group of the real numbers vanishes in positive
degrees: a point is a classifying space. -/
theorem subsingleton_classifyingSpaceCohomology_real {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (classifyingSpaceCohomology (Multiplicative ℝ) F k) := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_isUniversalPrincipalBundle (Multiplicative ℝ) F
    IsUniversalPrincipalBundle.real_over_point k
  have := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{1} F hk
  exact e.toEquiv.subsingleton

end AlgebraicTopology.ClassifyingSpaceCohomologySanity
