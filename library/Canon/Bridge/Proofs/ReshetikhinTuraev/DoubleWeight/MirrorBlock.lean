/-
The linking matrix of a doubled link: circles, one link and a reflected one.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Basic
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FramedMirror
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The mirror block of the linking matrix of a doubled link

Reflection in the cutting plane, followed by running every component backwards, negates linking
numbers and keeps the circles.  So the circles have linking matrix zero, and in a doubled link the
block of the circles and the reflected half is minus the matrix of the circles and that half.

## Main definitions

* `Canon.doubledEquiv`: the components of a doubled link, the reflected half before the other.

## Main results

* `Canon.SpatialFramedLink.linkingMatrix_cutMirror`, `Canon.linkingMatrix_cutCircles`
* `Canon.linkingMatrix_doubledEquiv_inl`
-/

noncomputable section

open Real Matrix

namespace Canon

namespace SpatialFramedLink

/-- Reflection with reversal negates the linking matrix. -/
theorem linkingMatrix_cutMirror (F : SpatialFramedLink) (i j : Fin F.numComponents) :
    F.cutMirror.linkingMatrix i j = -F.linkingMatrix i j := by
  have hiso : F.mirrorImage.IsIsotopicVia (F.mirrorImage.stage (rotationIsotopy π) 1)
      (Equiv.refl _) :=
    ⟨rotationIsotopy π, fun _ => .id, fun _ _ => rfl,
      fun k => ((F.mirrorImage.stage (rotationIsotopy π) 1).isFraming k).homotopic_refl⟩
  refine ((F.mirrorImage.stage (rotationIsotopy π) 1).linkingMatrix_reverseComponents
    (fun _ => true) i j).trans ?_
  show ((-1 * -1 : ℤˣ) : ℤ) * _ = _
  rw [show ((-1 * -1 : ℤˣ) : ℤ) = 1 from rfl, one_mul]
  refine (hiso.linkingMatrix_eq i j).trans ?_
  exact congrFun (congrFun F.linkingMatrix_mirrorImage i) j

/-- A link that is apart from another has the same matrix within their union. -/
theorem linkingMatrix_join_inl {A B : SpatialFramedLink} (h : A.IsApart B)
    (a a' : Fin A.numComponents) :
    (A.join B h).linkingMatrix (joinEquiv h (.inl a)) (joinEquiv h (.inl a')) =
      A.linkingMatrix a a' :=
  linkingMatrix_eq_of_curves (by simp [(joinEquiv h).injective.eq_iff]) (join_curve_left h a)
    (join_curve_left h a') (join_framing_left h a)

end SpatialFramedLink

open SpatialFramedLink

/-- Reflection with reversal keeps the framings of the circles. -/
theorem cutReflection_cutCircles_framing {g : ℕ} (U : CutAxis g) (i : Fin g) (t : ℝ) :
    cutReflection ((cutCircles U).framing i (-t)) = (cutCircles U).framing i t := by
  ext j
  fin_cases j <;> simp [cutReflection, cutCircles]

/-- The circles have linking matrix zero. -/
theorem linkingMatrix_cutCircles {g : ℕ} (U : CutAxis g) : (cutCircles U).linkingMatrix = 0 := by
  ext (i : Fin g) (j : Fin g)
  have hc : ∀ k : Fin g, (cutCircles U).cutMirror.curve k = (cutCircles U).curve k := fun k =>
    funext fun t => ((cutCircles U).cutMirror_curve k t).trans (cutReflection_cutCircle _ _ t)
  have hf : (cutCircles U).cutMirror.framing i = (cutCircles U).framing i :=
    funext fun t => ((cutCircles U).cutMirror_framing i t).trans
      (cutReflection_cutCircles_framing U i t)
  have h : (cutCircles U).cutMirror.linkingMatrix i j = (cutCircles U).linkingMatrix i j :=
    linkingMatrix_eq_of_curves Iff.rfl (hc i) (hc j) hf
  have h₂ : -(cutCircles U).linkingMatrix i j = (cutCircles U).linkingMatrix i j :=
    ((cutCircles U).linkingMatrix_cutMirror i j).symm.trans h
  show (cutCircles U).linkingMatrix i j = 0
  omega

variable {g : ℕ} {U : CutAxis g} {L L' : SpatialFramedLink} (h : L.IsHalfLink U)
  (h' : L'.IsHalfLink U)

/-- The numbering of the components of a doubled link by the circles, the reflected half and the
other half. -/
def doubledEquiv :
    (Fin g ⊕ Fin L'.numComponents) ⊕ Fin L.numComponents ≃
      Fin (doubledLink h h').numComponents :=
  (Equiv.sumAssoc _ _ _).trans <| ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans
    (joinEquiv (h.isApart_cutMirror h')))).trans (joinEquiv (h.isApart_join h'))

/-- In a doubled link the block of the circles and the reflected half is minus the linking matrix
of the circles and that half. -/
theorem linkingMatrix_doubledEquiv_inl (a b : Fin g ⊕ Fin L'.numComponents) :
    (doubledLink h h').linkingMatrix (doubledEquiv h h' (.inl a)) (doubledEquiv h h' (.inl b)) =
      -((cutCircles U).join L' h'.apart).linkingMatrix (joinEquiv h'.apart a)
        (joinEquiv h'.apart b) := by
  rw [← linkingMatrix_cutMirror ((cutCircles U).join L' h'.apart)]
  have hc : ∀ k : Fin g ⊕ Fin L'.numComponents,
      (doubledLink h h').curve (doubledEquiv h h' (.inl k)) =
        ((cutCircles U).join L' h'.apart).cutMirror.curve (joinEquiv h'.apart k) := by
    rintro (k | k) <;> funext t <;>
      refine Eq.trans ?_ (cutMirror_curve _ _ t).symm
    · refine (congrFun (join_curve_left (h.isApart_join h') k) t).trans ?_
      exact ((congrArg cutReflection (congrFun (join_curve_left h'.apart k) (-t))).trans
        (cutReflection_cutCircle _ _ t)).symm
    · refine (congrFun ((join_curve_right (h.isApart_join h') _).trans
        (join_curve_right (h.isApart_cutMirror h') k)) t).trans ?_
      exact (cutMirror_curve _ _ t).trans
        (congrArg cutReflection (congrFun (join_curve_right h'.apart k) (-t))).symm
  have hf : ∀ k : Fin g ⊕ Fin L'.numComponents,
      (doubledLink h h').framing (doubledEquiv h h' (.inl k)) =
        ((cutCircles U).join L' h'.apart).cutMirror.framing (joinEquiv h'.apart k) := by
    rintro (k | k) <;> funext t <;>
      refine Eq.trans ?_ (cutMirror_framing _ _ t).symm
    · refine (congrFun (join_framing_left (h.isApart_join h') k) t).trans ?_
      exact ((congrArg cutReflection (congrFun (join_framing_left h'.apart k) (-t))).trans
        (cutReflection_cutCircles_framing U k t)).symm
    · refine (congrFun ((join_framing_right (h.isApart_join h') _).trans
        (join_framing_right (h.isApart_cutMirror h') k)) t).trans ?_
      exact (cutMirror_framing _ _ t).trans
        (congrArg cutReflection (congrFun (join_framing_right h'.apart k) (-t))).symm
  refine linkingMatrix_eq_of_curves ?_ (hc a) (hc b) (hf a)
  exact ((joinEquiv h'.apart).injective.eq_iff (a := a) (b := b)).trans
    (((doubledEquiv h h').injective.comp Sum.inl_injective).eq_iff (a := a) (b := b)).symm

/-- Within their union with a half link the circles still have linking matrix zero. -/
theorem linkingMatrix_cutCircles_join_inl (a b : Fin g) :
    ((cutCircles U).join L' h'.apart).linkingMatrix (joinEquiv h'.apart (.inl a))
      (joinEquiv h'.apart (.inl b)) = 0 :=
  (linkingMatrix_join_inl h'.apart a b).trans
    (congrFun (congrFun (linkingMatrix_cutCircles U) a) b)

end Canon

end
