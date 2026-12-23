import Canon.Lemmas.ComplementaryLemmas.StableBridge.Complexes
import Canon.Lemmas.ComplementaryLemmas.StableBridge.HomotopyTStructure
import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits

/-!
# Compact objects and objects bounded below

A functor of stable infinity-categories that preserves small colimits takes all compact objects to
objects bounded below for a t-structure, if it does so for a compact generator.

The proof is by Neeman's theorem of 1992: every compact object is built from a compact generator by
shifts, cofibres and retracts.

## Main results

* `ComplementaryLemmas.exists_ge_app_of_isCompactObject`
* `ComplementaryLemmas.exists_ge_app_complexes`: for functors on complexes.
-/

universe u

open CategoryTheory Limits Simplicial Pretriangulated
open SSet InfinityCat DerivedGeometry
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace ComplementaryLemmas

/-- **The values of a continuous functor at compact objects are bounded below** if the value at an
object whose shifts detect zero objects is. -/
theorem exists_ge_app_of_isCompactObject {C D : SSet.{u + 1}} (hC : IsStableCategory C)
    (hco : SSet.IsCocomplete.{u} C) {z : C _⦋0⦌} [LocallySmall.{u} (hoFunctor.obj C)]
    (hfin : letI := hoPreadditive hC
      factorsFiniteSums.{u} (hoFunctor.obj C) (hoObj z))
    (hdet : ∀ X : hoFunctor.obj C, (∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n z y →
      Subsingleton ((hoObj y : hoFunctor.obj C) ⟶ X)) → IsZero X)
    (t : D.TStructure) {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{u} F)
    (hz : ∃ n, t.ge n (F.app _ z)) {x : C _⦋0⦌} (hx : SSet.IsCompactObject.{u} x) :
    ∃ n, t.ge n (F.app _ x) := by
  have hc := ((FurtherTheory.isCompactlyGenerated_of_shifts hC hco hfin hdet).2 x).1 hx
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n ↦ additive_shiftFunctor_hoFunctor hC n
  let φ := suspensionShiftIso hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC φ
  have : HasCoproducts.{u} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  have hD := isStableCategory_of_isStable t.isStable
  have := hD.quasicategory
  let _ : HasShift (hoFunctor.obj D) ℤ := suspensionHasShift hD
  let _ : Preadditive (hoFunctor.obj D) := hoPreadditive hD
  have := hasZeroObject_hoFunctor hD.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj D) n).Additive :=
    fun n ↦ additive_shiftFunctor_hoFunctor hD n
  let ψ := suspensionShiftIso hD
  let _ : Pretriangulated (hoFunctor.obj D) := cofiberPretriangulated hD ψ
  obtain ⟨T, -, hT⟩ := exists_triangulated_tStructure t ψ fun _ ↦ Iff.rfl
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
    (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl
  let G := (hoFunctor.map F).toFunctor
  have := plus_isStableUnderRetracts T
  have : (T.plus.inverseImage G).IsStableUnderRetracts :=
    ⟨fun r h ↦ ObjectProperty.prop_of_retract T.plus (r.map G) h⟩
  have := isTriangulated_of_isCofiberTriangle (φ := φ) hC fun _ ↦ Iff.rfl
  obtain ⟨n, hn⟩ := hz
  have hdet' (X : hoFunctor.obj C)
      (hX : ∀ (_ : PUnit.{u + 1}) (n : ℤ) (f : (hoObj z)⟦n⟧ ⟶ X), f = 0) : IsZero X :=
    hdet X fun n y hy ↦ by
      obtain ⟨e⟩ := (isShift_iff φ hC n z y).1 hy
      exact ⟨fun a b ↦ (cancel_epi e.hom).1 ((hX ⟨⟩ n _).trans (hX ⟨⟩ n _).symm)⟩
  obtain ⟨m, hm⟩ := prop_of_factorsFiniteSums.{u} (fun _ : PUnit.{u + 1} ↦ hoObj z)
    (T.plus.inverseImage G) (fun _ ↦ hfin) (fun _ ↦ ⟨n, ⟨(hT n _).2 hn⟩⟩) hdet' hc
  exact ⟨m, (hT m _).1 hm.ge⟩

/-- **The values of a continuous functor at compact complexes are bounded below** if the value at
the ring is. -/
theorem exists_ge_app_complexes {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {D : SSet.{u + 1}} (t : D.TStructure)
    {F : moduleCategory R ⟶ D} (hF : SSet.PreservesSmallColimits.{u} F)
    (hz : ∃ n, t.ge n (F.app _ (unitObject R))) {x : (moduleCategory R) _⦋0⦌}
    (hx : SSet.IsCompactObject.{u} x) : ∃ n, t.ge n (F.app _ x) :=
  have := FurtherNotions.PerfectModules.locallySmall_moduleCategory R
  exists_ge_app_of_isCompactObject (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
    (FurtherNotions.PerfectModules.isCocomplete_moduleCategory R)
    (FurtherNotions.PerfectModules.factorsFiniteSums_unit R)
    (fun _ hX ↦ FurtherNotions.PerfectModules.isZero_of_forall_isShift_unit R hX) t hF hz hx

end ComplementaryLemmas
