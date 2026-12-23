import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.UnionLocality
import Canon.Lemmas.InfinityCat.PartsRestrict

/-!
# Locality along the members of a family of cones, from local parts

A diagram on a member of a family of cones as in `UnionLocality` lies in every set detected along
homeomorphisms on spectra that contains one of its points.  So a left fibration is local along the
member when each of its points lies in such a set that is local along it.

## Main results

* `DerivedGeometry.isLocalAlong_member_of_parts`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.LeftLocalization
open SSet (leftFibrations Edge)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {J : Type} [SmallCategory J] [IsPreconnected J]
  {S₀ : StrictSemifree k} {C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)}
  {η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star}

/-- **Locality from local parts**: every point lies in one that is detected on spectra. -/
theorem isLocalAlong_member_of_parts (hl : HasNilpotentRetractions C η)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥) (c : J)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom) {S : Under S₀}
    (h : ∀ x : W.left _⦋0⦌, ∃ Q : Set (W.left _⦋0⦌), x ∈ Q ∧ (∀ x y, Edge x y → x ∈ Q → y ∈ Q) ∧
      IsDetectedBySpectra W Q ∧ SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
        (Over.mk ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom))) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S))) W := by
  let i : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
      Over.mk (resolvedDiagram (C.obj S)) := Over.homMk (nerveMap (shapeIncl.{u} J)) rfl
  have : Mono i.left := mono_nerveMap_shapeIncl.{u} J
  refine SSet.isLocalAlong_of_restricts hW (restricts_of_parts i hW fun y => ?_)
  obtain ⟨Q, hy, hQ, hd, hloc⟩ :=
    h (y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c)))
  have hQW : leftFibrations ((InfinityCat.fullSubcomplex W.left Q).ι ≫ W.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι Q hQ) hW
  exact ⟨Q, forall_mem_of_mem hl hconn hd y c hy, (SSet.isLocalAlong_iff_restricts _ hQW).1 hloc,
    fun b hb => forall_mem_cone_of_forall_mem hl hconn hd c b hb⟩

end DerivedGeometry

end
