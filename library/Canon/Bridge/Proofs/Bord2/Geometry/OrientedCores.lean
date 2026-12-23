/-
The equations between cores of the comparison of the two oriented models.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedComparison
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelUnion

/-!
# Coherence of the maps of slabs of the comparison

The structure squares of disjoint union of Moore bordisms go to the squares on the maps of slabs of
their relabellings, whatever markings are used, and these maps fit with the identifications of
unions of slabs.  These are the equations between cores of a coherent comparison.

## Main results

* `Bridge.Bord2.orientedComparison_assoc_core`, `orientedComparison_left_core`,
  `orientedComparison_right_core`, `orientedComparison_braid_core`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

open Canon Canon.Bridge BordismPoints MooreBordism Oriented Oriented.CobBicat
open SymmetricMonoidalBicategoryData

/-- Two markings of a 1-morphism by mapping cylinders are equal. -/
theorem marked_eq {a b : CobBicat 0} {f : a ⟶ b} (m m' : (companions 0).Marked f)
    [hm : IsDiffeoCell m.iso.hom] [hm' : IsDiffeoCell m'.iso.hom] : m = m' := by
  obtain ⟨t, i⟩ := m
  obtain ⟨t', i'⟩ := m'
  have ht : t = t' := by
    obtain ⟨p, -⟩ := hm.out
    obtain ⟨q, -⟩ := hm'.out
    exact tight_eq_of_collarDiffeo (p.symm.trans q)
  subst ht
  exact congrArg (Companions.Marked.mk (K := companions 0) t)
    (Iso.ext (@isDiffeoCell_eq _ _ _ t _ _ hm hm'))

variable {a a' b b' c c' : BordismPoints ℤˣ}

/-- The image of the square of a relabelling between structure arcs is the square on its map of
slabs, for the markings of the images. -/
theorem isSquare_image_relabellingSquare {f : a ⟶ a'} {g : b ⟶ b'} (φ : Relabelling f g)
    (e : a.DiffeoRep b) (e' : a'.DiffeoRep b')
    (h : Set.EqOn φ.source.toFun e.toFun a.toSubmanifold.carrier)
    (h' : Set.EqOn φ.target.toFun e'.toFun a'.toSubmanifold.carrier)
    [IsStructural (arcsHom e)] [IsStructural (arcsHom e')] :
    (tensorCompanions 0).toCompanions.IsSquare
      (mx := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor) (arcsHom e))
      (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor) (arcsHom e'))
      (BicatSquare.mapPseudofunctor orientedSlabFunctor (relabellingSquare φ e e' h h'))
      (relabelSlab φ) := by
  have hm : ∀ {u v : BordismPoints ℤˣ} (d : u.DiffeoRep v) [IsStructural (arcsHom d)],
      @markedSlab u v (arcsHom d) (structuralMarking (arcsHom d)) =
        @markedSlab u v (arcsHom d) (markingArcs d) := fun d _ =>
    marked_eq _ _ (hm := @isDiffeoCell_markedSlab _ _ _ (structuralMarking (arcsHom d)))
      (hm' := @isDiffeoCell_markedSlab _ _ _ (markingArcs d))
  change (companions 0).IsSquare (mx := @markedSlab _ _ (arcsHom e) (structuralMarking (arcsHom e)))
    (mx' := @markedSlab _ _ (arcsHom e') (structuralMarking (arcsHom e')))
    (BicatSquare.mapPseudofunctor orientedSlabFunctor (relabellingSquare φ e e' h h') :
      slabHom f ≫ slabHom (arcsHom e') ≅ slabHom (arcsHom e) ≫ slabHom g) (relabelSlab φ)
  rw [hm e, hm e']
  exact isSquare_relabellingSquare φ e e' h h'

/-- The equation of the cores at the associativity. -/
theorem orientedComparison_assoc_core (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (associator a b c).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (associator a' b' c').hom)
        (BicatSquare.mapPseudofunctor orientedSlabFunctor (associatorNat f g h)) p ∧
      (tensorCompanions 0).transCore
          ((symMonCompanions 0).assoc.hom.core
            ((orientedSlabFunctor.map f ×ₘ orientedSlabFunctor.map g) ×ₘ orientedSlabFunctor.map h))
          ((tensorCompanions 0).transCore
            ((tensorCompanions 0).sumCore ((tensorCompanions 0).idCore (orientedSlabFunctor.map f))
              (orientedComparison.chiCore g h))
            (orientedComparison.chiCore f (tensorHom g h))) =
        (tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore (orientedComparison.chiCore f g)
            ((tensorCompanions 0).idCore (orientedSlabFunctor.map h)))
          ((tensorCompanions 0).transCore (orientedComparison.chiCore (tensorHom f g) h) p) := by
  refine ⟨relabelSlab (Relabelling.associator f g h),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ (Relabelling.associator f g h)
      (DiffeoRep.associator a b c) (DiffeoRep.associator a' b' c') (fun _ _ => rfl)
      (fun _ _ => rfl) (IsStructural.assoc a b c) (IsStructural.assoc a' b' c'),
    funext fun x => ?_⟩
  refine Eq.trans ?_ (relabelSlab_associator f g h x).symm
  rcases x with (z | z) | z <;> rfl

/-- The equation of the cores at the left unit. -/
theorem orientedComparison_left_core (f : a ⟶ a') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (leftUnitor a).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (leftUnitor a').hom)
        (BicatSquare.mapPseudofunctor orientedSlabFunctor (leftUnitorNat f)) p ∧
      (tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore orientedComparison.iotaCore
            ((tensorCompanions 0).idCore (orientedSlabFunctor.map f)))
          ((tensorCompanions 0).transCore (orientedComparison.chiCore (𝟙 unit) f) p) =
        (symMonCompanions 0).left.hom.core (orientedSlabFunctor.map f) := by
  refine ⟨relabelSlab (Relabelling.leftUnitor f),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ (Relabelling.leftUnitor f)
      (DiffeoRep.leftUnitor a) (DiffeoRep.leftUnitor a') (fun _ _ => rfl) (fun _ _ => rfl)
      (IsStructural.left a) (IsStructural.left a'),
    funext fun x => ?_⟩
  rcases x with z | z
  · exact IsEmpty.false (α := Slab (MooreBordism.id (BordismPoints.empty (ε := ℤˣ))))
      (unitSlab z) |>.elim
  · exact relabelSlab_leftUnitor f z

/-- The equation of the cores at the right unit. -/
theorem orientedComparison_right_core (f : a ⟶ a') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (rightUnitor a).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (rightUnitor a').hom)
        (BicatSquare.mapPseudofunctor orientedSlabFunctor (rightUnitorNat f)) p ∧
      p = (tensorCompanions 0).transCore
        ((symMonCompanions 0).right.inv.core (orientedSlabFunctor.map f))
        ((tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore ((tensorCompanions 0).idCore (orientedSlabFunctor.map f))
            orientedComparison.iotaCore)
          (orientedComparison.chiCore f (𝟙 unit))) := by
  refine ⟨relabelSlab (Relabelling.rightUnitor f),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ (Relabelling.rightUnitor f)
      (DiffeoRep.rightUnitor a).symm (DiffeoRep.rightUnitor a').symm (fun _ _ => rfl)
      (fun _ _ => rfl) (IsStructural.right a) (IsStructural.right a'),
    funext fun z => ?_⟩
  exact relabelSlab_rightUnitor f z

/-- The equation of the cores at the braiding. -/
theorem orientedComparison_braid_core (f : a ⟶ a') (g : b ⟶ b') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (braiding a b))
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := orientedSlabFunctor)
          (braiding a' b'))
        (BicatSquare.mapPseudofunctor orientedSlabFunctor (braidingNat f g)) p ∧
      (tensorCompanions 0).transCore (orientedComparison.chiCore f g) p =
        (tensorCompanions 0).transCore
          ((symMonCompanions 0).braid.hom.core
            (orientedSlabFunctor.map f ×ₘ orientedSlabFunctor.map g))
          (orientedComparison.chiCore g f) := by
  refine ⟨relabelSlab (Relabelling.braiding f g),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ (Relabelling.braiding f g)
      (DiffeoRep.braiding a b) (DiffeoRep.braiding a' b') (fun _ _ => rfl) (fun _ _ => rfl)
      (IsStructural.braid a b) (IsStructural.braid a' b'),
    funext fun x => ?_⟩
  refine (relabelSlab_braiding f g x).trans ?_
  rcases x with z | z <;> rfl

end Bridge.Bord2
