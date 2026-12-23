import Canon.DerivedGeometry.PerfectArtinStack
import Canon.DerivedGeometry.PerfectStack.Sanity
import Canon.DerivedGeometry.ArtinStack.Sanity
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.InfinityCat.ContractibleCompactlyGenerated

/-!
# Tests of perfect Artin stacks

Artin stacks that are perfect stacks are perfect Artin stacks, and a perfect Artin stack whose
dualisable sheaves are the perfect ones is a perfect stack.  In a perfect Artin stack some sheaf,
the unit, is compact, and every compact sheaf is perfect, so if the point over a nonzero ring is
one then not all its sheaves are compact.  The empty stack, whose points are the zero algebras,
is one, its sheaves forming a contractible category.  A prestack with two separate points over one
algebra is not one, nor is a prestack without points, although its sheaves are compactly generated
and all of them are compact and dualisable.
-/

namespace DerivedGeometry.PerfectArtinStackSanity

universe u

open CategoryTheory Simplicial SSet

variable {k : Type u} [CommRing k]

variable [Algebra ℚ k]

/-- An Artin stack is a perfect Artin stack when it is a perfect stack, and conversely when the
dualisable sheaves are the perfect ones. -/
theorem isPerfectStack_iff (Y : Prestack k) (hY : Prestack.IsArtinStack Y) :
    Prestack.IsPerfectStack Y ↔ Prestack.IsPerfectArtinStack Y ∧
      ∀ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsDualisable (Prestack.qcohProj Y) x ↔ Prestack.IsPerfectObject Y x :=
  ⟨fun h => ⟨⟨hY, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨hY.2.1, h.1.2.1, h.1.2.2, h.2⟩⟩

/-- The constant prestack with two points is not a perfect Artin stack. -/
theorem not_isPerfectArtinStack_twoPoints :
    ¬ Prestack.IsPerfectArtinStack (Prestack.twoPoints k) :=
  fun h => ArtinStackSanity.not_isArtinStack_twoPoints h.1

/-- A prestack without points is not a perfect Artin stack, though it is a perfect stack. -/
theorem not_isPerfectArtinStack_of_isEmpty (Y : Prestack k)
    (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) :
    Prestack.IsPerfectStack Y ∧ ¬ Prestack.IsPerfectArtinStack Y :=
  ⟨PerfectStackSanity.isPerfectStack_of_isEmpty Y hY,
    fun h => ArtinStackSanity.not_isArtinStack_of_isEmpty Y (hY 0) h.1⟩

/-- In a perfect Artin stack the compact sheaves are perfect at every point. -/
theorem isPerfectObject_of_isCardinalCompact {Y : Prestack k}
    (hY : Prestack.IsPerfectArtinStack Y) {x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact Cardinal.aleph0.{u} x) : Prestack.IsPerfectObject Y x :=
  Prestack.isPerfectObject_of_isDualisable Y ((hY.2.2 x).1 hx)

/-- In a perfect Artin stack some sheaf, the unit, is compact and perfect. -/
theorem exists_isCardinalCompact {Y : Prestack k} (hY : Prestack.IsPerfectArtinStack Y) :
    ∃ x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact Cardinal.aleph0.{u} x ∧ Prestack.IsPerfectObject Y x := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let C : InfinityCat.SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(Prestack.QCohTensor Y : SSet.{u + 1}), Prestack.qcohProj Y,
      Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  obtain ⟨x, hx⟩ := InfinityCat.DualisableTests.exists_isDualisable C
  exact ⟨x, (hY.2.2 x).2 hx, Prestack.isPerfectObject_of_isDualisable Y hx⟩

/-- If the point over a nonzero ring is a perfect Artin stack, some of its sheaves are not
compact. -/
theorem exists_not_isCardinalCompact_point [Nontrivial k]
    (h : Prestack.IsPerfectArtinStack (Prestack.point k)) :
    ∃ x : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      ¬ SSet.IsCardinalCompact Cardinal.aleph0.{u} x :=
  let ⟨x, hx⟩ := PerfectStackSanity.exists_not_isPerfectObject_point (k := k)
  ⟨x, fun hc => hx (isPerfectObject_of_isCardinalCompact h hc)⟩

/-- When sheaves form a contractible category they are compactly generated, and all of them are
compact and dualisable. -/
theorem compact_dualisable_of_contractible (Y : Prestack k)
    (h : trivialFibrations (CartesianMonoidalCategory.toUnit (Prestack.QCoh Y : SSet.{u + 1})))
    (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsCompactlyGenerated.{u} (Prestack.QCoh Y : SSet.{u + 1}) ∧
      ∀ z : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact Cardinal.aleph0.{u} z ∧
          InfinityCat.IsDualisable (Prestack.qcohProj Y) z := by
  have := quasicategory_dgAlgebra k
  exact ⟨InfinityCat.isCompactlyGenerated_of_contractible h x, fun z =>
    ⟨InfinityCat.isCardinalCompact_of_contractible h le_rfl z,
      InfinityCat.isDualisable_of_contractible ⟨_, Prestack.qcohProj Y,
        Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩ h z⟩⟩

/-- Example: the empty stack, whose points are the zero algebras, is a perfect Artin stack. -/
theorem isPerfectArtinStack_zeroLocus : Prestack.IsPerfectArtinStack
    (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k) := by
  obtain ⟨x⟩ := QCohSanity.nonempty_QCoh
    (⟨zeroLocus k, leftFibrations_zeroLocus k⟩ : Prestack k)
  have h := compact_dualisable_of_contractible _ (trivialFibrations_toUnit_qcoh_zeroLocus k) x
  exact ⟨ArtinStackSanity.isArtinStack_zeroLocus, h.1, fun z => iff_of_true (h.2 z).1 (h.2 z).2⟩

end DerivedGeometry.PerfectArtinStackSanity
