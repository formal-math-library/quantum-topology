import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique.Sanity
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.Sanity
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Sanity
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.Lemmas.Checks.UnimodularSelfDual
import Canon.Lemmas.Hopf.FDRepFinite
import Canon.Lemmas.TensorCat.PairVec
import Canon.TensorCat.DistinguishedInvertible.Sanity

/-!
# Tests for unimodular tensor categories

* A finite tensor category with simple unit is unimodular exactly when the projective cover of its
  unit is self-dual: isomorphic to its dual, or dual to itself.
* A finite tensor category with simple projective unit is unimodular, as every semisimple one;
  so are the representations of the group of order two over the rational numbers and, not
  semisimple, over the field with two elements.
* All vector spaces are not unimodular, though their unit is the socle of its projective cover,
  as they are not finite; nor are pairs of vector spaces, whose unit is not simple, nor the
  representations of the monoid `{0, 1}`, which have no duals.
* The representations of Sweedler's algebra are a finite tensor category with simple unit that
  is not unimodular: the socle of the projective cover of the unit is the sign character.
-/

namespace CategoryTheory.UnimodularSanity

open MonoidalCategory Limits TensorCat.DistinguishedInvertibleSanity Canon.Models.RepZModTwoRat

/-- A finite tensor category with simple unit is unimodular if and only if the projective cover of
its unit is self-dual: isomorphic to its dual `P'`, and equally dual to itself. -/
theorem isUnimodularCategory_iff_selfDual (k : Type*) [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] {P : C} {p : P ⟶ 𝟙_ C}
    (hp : IsUniversalProjectiveCover p) (P' : C) [ExactPairing P' P] :
    (IsUnimodularCategory k C ↔ Nonempty (P ≅ P')) ∧
      (IsUnimodularCategory k C ↔ Nonempty (ExactPairing P P)) :=
  ⟨Checks.UnimodularSelfDual.isUnimodularCategory_iff_nonempty_iso k hp P',
    Checks.UnimodularSelfDual.isUnimodularCategory_iff_nonempty_exactPairing k hp⟩

/-- A finite tensor category with simple projective unit is unimodular. -/
theorem isUnimodularCategory_of_projective_unit (k : Type*) [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [Projective (𝟙_ C)] :
    IsUnimodularCategory k C :=
  ⟨inferInstance, inferInstance, (iff_of_projective_unit _).2 ⟨Iso.refl _⟩⟩

/-- The representations of the group of order two over the rational numbers are unimodular. -/
theorem isUnimodularCategory_rep_rat : IsUnimodularCategory ℚ (FDRep ℚ G2) :=
  haveI : Simple (𝟙_ (FDRep ℚ G2)) := simple_of (Representation.trivial ℚ G2 ℚ)
  haveI : Projective (𝟙_ (FDRep ℚ G2)) := projective _
  haveI : IsFiniteTensorCategory ℚ (FDRep ℚ G2) :=
    { toIsFiniteAbelian := isFiniteAbelian
      nonempty_hasLeftDual := nonempty_hasLeftDual
      nonempty_hasRightDual := nonempty_hasRightDual }
  isUnimodularCategory_of_projective_unit ℚ

/-- The representations of the group of order two over the field with two elements, whose unit is
not projective, are unimodular. -/
theorem isUnimodularCategory_rep_two :
    IsUnimodularCategory (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2))) ∧
      ¬ Projective (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2)))) := by
  refine ⟨⟨?_, DistinguishedObjectUniquenessSanity.simple_unit_and_isDistinguishedInvertibleObject_iff_two.1,
    ?_⟩, DistinguishedObjectSanity.isDistinguishedInvertibleObject_unit_two.2⟩
  · exact { toIsFiniteAbelian := isFiniteAbelian_two
            nonempty_hasLeftDual := nonempty_hasLeftDual
            nonempty_hasRightDual := nonempty_hasRightDual }
  · obtain ⟨P, p, hp, Y, hY, i, hYs, hi, hsoc⟩ :=
      DistinguishedObjectSanity.isDistinguishedInvertibleObject_unit_two.1
    exact of_iso (of_simple hp i hYs hi hsoc) (leftDualIso hY exactPairingUnit)

/-- All vector spaces over the rational numbers are not unimodular, as they are not finite,
although their unit is simple and is the socle of its projective cover. -/
theorem not_isUnimodularCategory_moduleCat :
    ¬ IsUnimodularCategory ℚ (ModuleCat.{0} ℚ) :=
  fun h => IsFiniteTensorCategory.not_moduleCat ℚ h.finite

/-- The representations of the multiplicative monoid `{0, 1}` are not unimodular, as they have no
duals, although they are a finite category and their unit is simple and projective. -/
theorem not_isUnimodularCategory_fdRep_monoid :
    ¬ IsUnimodularCategory ℚ (FDRep ℚ (ZMod 2)) :=
  fun h => (IsFiniteTensorCategory.not_fdRep_zmod_two ℚ).2 h.finite

/-- The representations of Sweedler's algebra over the rational numbers are not unimodular,
although they form a finite tensor category and their unit is simple. -/
theorem not_isUnimodularCategory_sweedler :
    letI := Hopf.FDRep.abelian ℚ (Hopf.Sweedler ℚ)
    ¬ IsUnimodularCategory ℚ (Hopf.FDRep ℚ (Hopf.Sweedler ℚ)) := by
  let := Hopf.FDRep.abelian ℚ (Hopf.Sweedler ℚ)
  exact fun h => not_isDistinguishedInvertible_unit h.distinguished

/-- Pairs of finite-dimensional vector spaces are not unimodular, as their unit is not simple. -/
theorem not_isUnimodularCategory_pairs :
    haveI := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{0} ℚ)
      (Discrete WalkingPair)
    haveI := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{0} ℚ) ℚ
      (Discrete WalkingPair)
    ¬ IsUnimodularCategory ℚ (Discrete WalkingPair ⥤ FGModuleCat.{0} ℚ) := by
  intro h
  have := TensorCat.functorCategory_monoidalPreadditive (C := FGModuleCat.{0} ℚ)
    (Discrete WalkingPair)
  have := TensorCat.functorCategory_monoidalLinear (C := FGModuleCat.{0} ℚ) ℚ
    (Discrete WalkingPair)
  exact TensorCat.pairFGModuleCat_not_simple_unit h.simple_unit

/-- Being unimodular is invariant under the identification of the unit with an isomorphic
object: any object isomorphic to the unit is then the distinguished invertible object. -/
theorem isDistinguishedInvertible_of_iso {k : Type*} [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsUnimodularCategory k C) {D : C} (e : 𝟙_ C ≅ D) :
    TensorCat.IsDistinguishedInvertible D :=
  of_iso h.distinguished e

end CategoryTheory.UnimodularSanity
