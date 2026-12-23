import Canon.Lemmas.ClassicalLanglands.KFlatDegree
import Canon.Lemmas.ClassicalLanglands.Mukai.SheafInDegreeLocal

/-!
# The structure sheaf in a degree, in a family

In a family of derived categories of quasi-coherent sheaves the structure sheaf in each degree is an
object of the value at a scheme.  The cohomology sheaves of a complex are determined by the object
that it gives, so the structure sheaf of a non-empty scheme in one degree is no sheaf in another
degree.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isPlacedSheaf_unit`: the structure sheaf in a
  degree.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.not_isPlacedSheaf_of_ne`: its degree is unique.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat Limits HomologicalComplex

noncomputable section

namespace AlgebraicGeometry.Scheme.IsDerivedQCohFamily

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}} {q : E ⟶ operatorBase P}
  {L : nerve (KFlatTuple P) ⟶ E} (h : IsDerivedQCohFamily P L q) {X : P.FullSubcategory}
include h

/-- A complex models the object that it gives. -/
theorem isModelledOn (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    IsModelledOn q L ((h.modelLocalization X).app (op ⦋0⦌) (nerveEquiv.symm K)) K :=
  (h.isRepresentedBy_iff _ K).2 ⟨SSet.Edge.id _, isInvertibleEdge_id _⟩

/-- The structure sheaf in each degree is an object of the value. -/
theorem exists_isPlacedSheaf_unit (X : P.FullSubcategory) (n : ℤ) :
    ∃ x, IsPlacedSheaf q L (X := X) (SheafOfModules.unit X.obj.left.ringCatSheaf) n x :=
  ⟨_, _, h.isModelledOn ⟨_, isKFlatQuasicoherent_single_unit_degree X.obj.left n⟩,
    fun m hm => (exactAt_iff_isZero_homology _ m).1 (exactAt_single_obj _ n _ m hm),
    ⟨singleObjHomologySelfIso _ n _⟩⟩

/-- The structure sheaf of a non-empty scheme in degree `n` is no sheaf in another degree. -/
theorem not_isPlacedSheaf_of_ne [Nonempty X.obj.left] {m n : ℤ} (hmn : m ≠ n)
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hx : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n x)
    (M : X.obj.left.Modules) : ¬ IsPlacedSheaf q L M m x := by
  obtain ⟨K, hK, -, ⟨i⟩⟩ := hx
  rintro ⟨K', hK', h₀, -⟩
  obtain ⟨j⟩ := h.nonempty_homology_iso hK hK' n
  exact not_isZero_structureSheaf (((h₀ n hmn.symm).of_iso j).of_iso i.symm)

end AlgebraicGeometry.Scheme.IsDerivedQCohFamily

end
