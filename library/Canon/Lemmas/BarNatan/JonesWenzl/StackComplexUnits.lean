/-
The identity tangle is a unit for products of complexes of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackSingle
import Canon.Lemmas.BarNatan.JonesWenzl.StackUnits
import Canon.Lemmas.Homology.SummandPart

/-!
# Unit laws for products of complexes of tangles

Naturally isomorphic additive functors on summands give isomorphic complexes; with the unit laws
of stacking this makes the complex of the identity tangle a two-sided unit.

## Main results

* `BarNatan.mapSummandsIso`: isomorphic functors on summands give isomorphic complexes.
* `BarNatan.nonempty_stackComplex_id_left`, `BarNatan.nonempty_stackComplex_id_right`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v} D]
  [Preadditive D] {sh : ComplexShape ℤ}

/-- Naturally isomorphic functors, applied to every summand, give isomorphic complexes. -/
def mapSummandsIso {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ≅ G)
    (K : HomologicalComplex (Mat_ C) sh) :
    (F.mapMat_.mapHomologicalComplex sh).obj K ≅ (G.mapMat_.mapHomologicalComplex sh).obj K :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun i x => η.app ((K.X i).X x))
    fun i j _ x y => η.hom.naturality (K.d i j x y)

/-- The identity functor, applied to every summand, keeps a complex. -/
def mapSummandsIdIso (K : HomologicalComplex (Mat_ C) sh) :
    ((𝟭 C).mapMat_.mapHomologicalComplex sh).obj K ≅ K :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun _ _ => Iso.refl _)
    fun _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm

variable {R : Type} [CommRing R] {a b : ℕ}

/-- **The identity tangle on top is a unit.** -/
theorem nonempty_stackComplex_id_left (hc : StepsByOne sh)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh)
    (hI : boundedAbove (diagramComplex R sh (Smoothing.ofDiagram (Diagram.id b))))
    (hK : boundedAbove K) :
    Nonempty (stackComplex hc (diagramComplex R sh (Smoothing.ofDiagram (Diagram.id b))) K hI hK ≅
      K) :=
  (nonempty_stackComplex_diagramComplex_top hc _ K hI hK).map
    (· ≪≫ mapSummandsIso stackTopIdIso K ≪≫ mapSummandsIdIso K)

/-- **The identity tangle below is a unit.** -/
theorem nonempty_stackComplex_id_right (hc : StepsByOne sh)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hK : boundedAbove K)
    (hI : boundedAbove (diagramComplex R sh (Smoothing.ofDiagram (Diagram.id a)))) :
    Nonempty (stackComplex hc K (diagramComplex R sh (Smoothing.ofDiagram (Diagram.id a))) hK hI ≅
      K) :=
  (nonempty_stackComplex_diagramComplex_bot hc _ K hK hI).map
    (· ≪≫ mapSummandsIso stackBotIdIso K ≪≫ mapSummandsIdIso K)

end BarNatan

end
