/-
Lemmas only: the moves of rigid marked diagrams join them by triangles, from isotopies and slides.
-/
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.StabilisationRelation
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.JoinedByTriangles

/-!
# Stabilisations and triangles

A stabilisation at any point is reached, as over the field with two elements, from the model at a
point of the region of a basepoint by diffeomorphisms and, across the upper circles, by pairs of
handleslides (Ozsváth and Szabó, Theorem 10.1).  So a rigid diagram is joined by triangles to its
stabilisations once the two sides of every handleslide are joined.

## Main results

* `FarFloer.Signs.areJoinedByTriangles_of_isStabilisation`: every stabilisation, from handleslides.
* `FarFloer.Signs.areJoinedByTriangles_of_isMove`: all moves, from isotopies and handleslides.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Stab PointedDiagram
open FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable
  (hslide : ∀ P Q : MarkedDiagram, IsRigid P.1 P.2 → IsRigid Q.1 Q.2 →
    IsHandleslide P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
      AreJoinedByTriangles P Q)
include hslide

/-- **Every stabilisation** of a rigid diagram is joined to it by triangles. -/
theorem areJoinedByTriangles_of_isStabilisation {D : PointedDiagram} {z : Finset D.Surface}
    (hR : IsRigid D z) {D' : PointedDiagram} {z' : Finset D'.Surface}
    (h : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    AreJoinedByTriangles ⟨D, z⟩ ⟨D', z'⟩ :=
  FollowsSlides.of_isStabilisation (Good := fun P => IsRigid P.1 P.2)
    { isAdmissible := fun hP => hP.isAdmissible
      notMem := fun hP => hP.notMem_range
      of_stabilisation := fun hP hS => hP.of_isMove (.inr (.inr (.inr (.inl hS))))
      of_handleslide := fun hP _ _ hS => hP.of_isMove (.inr (.inr (.inl hS)))
      symm := fun h => h.symm
      trans := fun h h' => h.trans h'
      diffeomorphic := fun hP hQ h => .diffeomorphic hP hQ h
      handleslide := fun hP hQ h => hslide _ _ hP hQ h } hR
    (fun c hc hdis z₁ hcz hreg hz₁ hR₁ => .model hR c hc hdis hcz hreg z₁ hz₁ hR₁) h

/-- **All moves** of rigid diagrams join them by triangles, from isotopies and handleslides. -/
theorem areJoinedByTriangles_of_isMove
    (hisotopy : ∀ P Q : MarkedDiagram, IsRigid P.1 P.2 → IsRigid Q.1 Q.2 →
      IsIsotopic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
        AreJoinedByTriangles P Q)
    {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreJoinedByTriangles P Q := by
  rcases h with h | h | h | h | h
  · exact .diffeomorphic hP hQ h
  · exact hisotopy P Q hP hQ h
  · exact hslide P Q hP hQ h
  · exact areJoinedByTriangles_of_isStabilisation hslide hP h
  · exact (areJoinedByTriangles_of_isStabilisation hslide hQ h).symm

end FarFloer.Signs

end
