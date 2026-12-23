/-
The equations between cores of the comparison of the two unoriented models.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedComparison
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabelUnion

/-!
# Coherence of the maps of slabs of the unoriented comparison

Without orientations, too, the structure squares of disjoint union of Moore bordisms go to the
squares on the maps of slabs of their relabellings, whatever markings are used, and these maps
satisfy the equations between cores of a coherent comparison.

## Main results

* `Bridge.Bord2.Unsigned.comparison_assoc_core`, `comparison_left_core`, `comparison_right_core`,
  `comparison_braid_core`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Canon.Bridge BordismPoints MooreBordism Unoriented Unoriented.CobBicat
open SymmetricMonoidalBicategoryData

variable {ε : Type} [InvolutiveNeg ε]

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

variable {a a' b b' c c' : BordismPoints ε}

/-- The image of the square of a relabelling between structure arcs is the square on its map of
slabs, for the markings of the images. -/
theorem isSquare_image_relabellingSquare {f : a ⟶ a'} {g : b ⟶ b'} (φ : Relabelling f g)
    (e : a.DiffeoRep b) (e' : a'.DiffeoRep b')
    (h : Set.EqOn φ.source.toFun e.toFun a.toSubmanifold.carrier)
    (h' : Set.EqOn φ.target.toFun e'.toFun a'.toSubmanifold.carrier)
    [IsStructural (arcsHom e)] [IsStructural (arcsHom e')] :
    (tensorCompanions 0).toCompanions.IsSquare
      (mx := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor) (arcsHom e))
      (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
        (arcsHom e'))
      (BicatSquare.mapPseudofunctor unorientedSlabFunctor (relabellingSquare φ e e' h h'))
      (relabelSlab φ) := by
  have hm : ∀ {u v : BordismPoints ε} (d : u.DiffeoRep v) [IsStructural (arcsHom d)],
      @markedSlab ε _ u v (arcsHom d) (structuralMarking (arcsHom d)) =
        @markedSlab ε _ u v (arcsHom d) (markingArcs d) := fun d _ =>
    marked_eq _ _ (hm := @isDiffeoCell_markedSlab _ _ _ _ _ (structuralMarking (arcsHom d)))
      (hm' := @isDiffeoCell_markedSlab _ _ _ _ _ (markingArcs d))
  change (companions 0).IsSquare
      (mx := @markedSlab _ _ _ _ (arcsHom e) (structuralMarking (arcsHom e)))
    (mx' := @markedSlab _ _ _ _ (arcsHom e') (structuralMarking (arcsHom e')))
    (BicatSquare.mapPseudofunctor unorientedSlabFunctor (relabellingSquare φ e e' h h') :
      unorientedSlabHom f ≫ unorientedSlabHom (arcsHom e') ≅ unorientedSlabHom (arcsHom e) ≫
        unorientedSlabHom g) (relabelSlab φ)
  rw [hm e, hm e']
  exact isSquare_relabellingSquare φ e e' h h'

/-- The equation of the cores at the associativity. -/
theorem comparison_assoc_core (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (associator a b c).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (associator a' b' c').hom)
        (BicatSquare.mapPseudofunctor unorientedSlabFunctor (associatorNat f g h)) p ∧
      (tensorCompanions 0).transCore
          ((symMonCompanions 0).assoc.hom.core
            ((unorientedSlabFunctor.map f ×ₘ unorientedSlabFunctor.map g) ×ₘ
              unorientedSlabFunctor.map h))
          ((tensorCompanions 0).transCore
            ((tensorCompanions 0).sumCore
              ((tensorCompanions 0).idCore (unorientedSlabFunctor.map f))
              (comparison.chiCore g h))
            (comparison.chiCore f (tensorHom g h))) =
        (tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore (comparison.chiCore f g)
            ((tensorCompanions 0).idCore (unorientedSlabFunctor.map h)))
          ((tensorCompanions 0).transCore (comparison.chiCore (tensorHom f g) h) p) := by
  refine ⟨relabelSlab (Relabelling.associator f g h),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ _ _ (Relabelling.associator f g h)
      (DiffeoRep.associator a b c) (DiffeoRep.associator a' b' c') (fun _ _ => rfl)
      (fun _ _ => rfl) (IsStructural.assoc a b c) (IsStructural.assoc a' b' c'),
    funext fun x => ?_⟩
  refine Eq.trans ?_ (relabelSlab_associator f g h x).symm
  rcases x with (z | z) | z <;> rfl

/-- The equation of the cores at the left unit. -/
theorem comparison_left_core (f : a ⟶ a') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (leftUnitor a).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (leftUnitor a').hom)
        (BicatSquare.mapPseudofunctor unorientedSlabFunctor (leftUnitorNat f)) p ∧
      (tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore comparison.iotaCore
            ((tensorCompanions 0).idCore (unorientedSlabFunctor.map f)))
          ((tensorCompanions 0).transCore (comparison.chiCore (𝟙 unit) f) p) =
        (symMonCompanions 0).left.hom.core (unorientedSlabFunctor.map f) := by
  refine ⟨relabelSlab (Relabelling.leftUnitor f),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ _ _ (Relabelling.leftUnitor f)
      (DiffeoRep.leftUnitor a) (DiffeoRep.leftUnitor a') (fun _ _ => rfl) (fun _ _ => rfl)
      (IsStructural.left a) (IsStructural.left a'),
    funext fun x => ?_⟩
  rcases x with z | z
  · exact IsEmpty.false (α := Slab (MooreBordism.id (BordismPoints.empty (ε := ε))))
      (unitSlab z) |>.elim
  · exact relabelSlab_leftUnitor f z

/-- The equation of the cores at the right unit. -/
theorem comparison_right_core (f : a ⟶ a') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (rightUnitor a).hom)
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (rightUnitor a').hom)
        (BicatSquare.mapPseudofunctor unorientedSlabFunctor (rightUnitorNat f)) p ∧
      p = (tensorCompanions 0).transCore
        ((symMonCompanions 0).right.inv.core (unorientedSlabFunctor.map f))
        ((tensorCompanions 0).transCore
          ((tensorCompanions 0).sumCore ((tensorCompanions 0).idCore (unorientedSlabFunctor.map f))
            comparison.iotaCore)
          (comparison.chiCore f (𝟙 unit))) := by
  refine ⟨relabelSlab (Relabelling.rightUnitor f),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ _ _ (Relabelling.rightUnitor f)
      (DiffeoRep.rightUnitor a).symm (DiffeoRep.rightUnitor a').symm (fun _ _ => rfl)
      (fun _ _ => rfl) (IsStructural.right a) (IsStructural.right a'),
    funext fun z => ?_⟩
  exact relabelSlab_rightUnitor f z

/-- The equation of the cores at the braiding. -/
theorem comparison_braid_core (f : a ⟶ a') (g : b ⟶ b') :
    ∃ p, (tensorCompanions 0).toCompanions.IsSquare
        (mx := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (braiding a b))
        (mx' := ImageMarking.marked (K := tensorCompanions 0) (F := unorientedSlabFunctor)
          (braiding a' b'))
        (BicatSquare.mapPseudofunctor unorientedSlabFunctor (braidingNat f g)) p ∧
      (tensorCompanions 0).transCore (comparison.chiCore f g) p =
        (tensorCompanions 0).transCore
          ((symMonCompanions 0).braid.hom.core
            (unorientedSlabFunctor.map f ×ₘ unorientedSlabFunctor.map g))
          (comparison.chiCore g f) := by
  refine ⟨relabelSlab (Relabelling.braiding f g),
    @isSquare_image_relabellingSquare _ _ _ _ _ _ _ _ (Relabelling.braiding f g)
      (DiffeoRep.braiding a b) (DiffeoRep.braiding a' b') (fun _ _ => rfl) (fun _ _ => rfl)
      (IsStructural.braid a b) (IsStructural.braid a' b'),
    funext fun x => ?_⟩
  refine (relabelSlab_braiding f g x).trans ?_
  rcases x with z | z <;> rfl

end Bridge.Bord2.Unsigned
