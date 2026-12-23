import Canon.DerivedGeometry.CotangentSpace
import Canon.InfinityCat.DerivedCategory.Proofs.Rectification
import Canon.Lemmas.DerivedGeometry.CotangentSpace.FieldComplexes
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The differential graded nerve of complexes of vector spaces is a localisation

Over a field every complex is fibrant, so the map from the nerve of the category of complexes and
chain maps to their differential graded nerve is the localisation at the quasi-isomorphisms.  It
is bijective on vertices.

## Main results

* `DerivedGeometry.toComplexes K`: the map, through which `simplicialModulesToComplexes K`
  factors.
* `DerivedGeometry.isLocalizationAt_toComplexes`, `DerivedGeometry.surjective_toComplexes`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The map from the nerve of complexes and chain maps to their differential graded nerve. -/
def toComplexes :
    (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1}) ⟶
      InfinityCat.dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ) :=
  nerveMap (EnrichedDGCategory.chainMapCycles (ModuleCat.{u} K)) ≫
    InfinityCat.nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)

/-- The map of simplicial modules to complexes is that of their normalised chains. -/
theorem simplicialModulesToComplexes_eq :
    simplicialModulesToComplexes K = nerveMap (normalisedChains K) ≫ toComplexes K :=
  rfl

/-- The map to the differential graded nerve is surjective on vertices. -/
theorem surjective_toComplexes : Function.Surjective ((toComplexes K).app (op ⦋0⦌)) := fun x =>
  ⟨ComposableArrows.mk₀ (DGNerve.Simplex.obj x 0),
    DerivedRectification.simplex_zero_ext (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl)⟩

variable {K}

/-- Over a field the map from the nerve of complexes to their differential graded nerve is the
localisation at the quasi-isomorphisms. -/
theorem isLocalizationAt_toComplexes (hK : IsField (K : Type u)) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} K)
      (ComplexShape.down ℤ))) (toComplexes K) := by
  let A := ModuleCat.{u} K
  let R : ChainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory :=
    (IsFibrantComplex A).lift (𝟭 _) fun M => isFibrantComplex_of_isField hK M
  have h := isLocalizationAt_nerveMap_comp_of_deformation
    (T := HomologicalComplex.quasiIso A (ComplexShape.down ℤ))
    (isLocalizationAt_derivedOfFibrant A) R (IsFibrantComplex A).ι
    (fun _ _ _ h => h) (fun _ _ _ h => h) (𝟙 _) (fun M => inferInstanceAs (QuasiIso (𝟙 M)))
    (𝟙 _) (fun M => inferInstanceAs (QuasiIso (𝟙 M.obj)))
  let incl : derivedInfinityCategory A ⟶ InfinityCat.dgNerve ℤ (ChainComplex A ℤ) :=
    SSet.Subcomplex.ι _
  have htop : InfinityCat.fullSubcomplex (InfinityCat.dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)} = ⊤ :=
    top_unique fun _ _ _ _ => isFibrantComplex_of_isField hK _
  have : IsIso incl := by
    change IsIso (InfinityCat.fullSubcomplex (InfinityCat.dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).ι
    rw [htop]
    infer_instance
  exact isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso incl)

end DerivedGeometry
