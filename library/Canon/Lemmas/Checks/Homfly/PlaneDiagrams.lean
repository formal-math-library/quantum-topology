/-
Framed links over the plane and link diagrams.
-/
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Diagram.MoveCurls
import Canon.Lemmas.Homfly.LinkClass
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Homfly.Writhe.Projection
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Framed links over the plane and link diagrams

Diagrams in the plane with the framing of their parallel curves are the framed links over the
plane: aiston-morton-idempotents-hecke, p. 3.  Every framed link over the plane is isotopic to
one that a diagram shows with the vertical field, and two knot diagrams show isotopic framed
knots exactly when the second and third Reidemeister moves and the framed first move relate them.

## Main results

* `Checks.HomflyDiagrams.exists_isProjectionOf`: every framed link has a diagram.
* `Checks.HomflyDiagrams.mk_eq_iff`: the diagrams of one framed knot.
-/

open Set Homfly
open Diagram (PlaneDiagram)
open scoped Manifold

namespace Checks.HomflyDiagrams

/-- **Every framed link over the plane has a diagram.**  It is isotopic to a link in three-space
with the constant vertical field whose vertical projection is a plane diagram. -/
theorem exists_isProjectionOf (L : ClosedLink (univ : Set ℂ)) :
    ∃ (m : ℕ) (D : PlaneDiagram m) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
      D.IsProjectionOf K.toLink ∧ K.IsBlackboard ∧
        Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) L =
          Quot.mk _ (ofFramedLink K) := by
  obtain ⟨m, K, hK⟩ := exists_ofFramedLink_eq L
  obtain ⟨L₁, h01, hbr⟩ := K.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := K.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨_, w, C, hC, ⟨f, hf⟩, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  exact ⟨m, _, Braid.upright C hC, hf.isProjectionOf_planeDiagram, Braid.isBlackboard_upright C hC,
    hK.trans (mk_ofFramedLink_eq_of_isotopicB
      (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))))⟩

/-- The link under a framed link of three-space, seen over the plane. -/
theorem link_ofFramedLink {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    (ofFramedLink K).2.link = K.toLink :=
  Knot.Link.ext fun i t => congrArg (K.toFun i) (mul_div_cancel₀ t Real.two_pi_pos.ne')

/-- The writhe of a link over the plane with the vertical field is that of its diagram. -/
theorem writhe_ofFramedLink {m : ℕ} {D : PlaneDiagram m}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hD : D.IsProjectionOf K.toLink)
    (hK : K.IsBlackboard) : (ofFramedLink K).1.writhe = D.writhe := by
  have hv : (fun j => ((ofFramedLink K).1.2.2.2 j).2) = fun _ _ => Homfly.vertical :=
    funext₂ fun j t => (hK j _).trans Writhe.vertical_eq.symm
  have hf := (ofFramedLink K).2.isFramed
  rw [FramedCurves.writhe]
  rw [hv] at hf ⊢
  refine Writhe.writhe_vertical_eq hf ?_
  rwa [show hf.link = K.toLink from link_ofFramedLink K]

/-- **The diagrams of one framed knot.**  Two knot diagrams with the framing of their parallel
curves give the same isotopy class of framed links over the plane exactly when isotopies of the
plane, Reidemeister moves of the second and third type and framed first moves relate them. -/
theorem mk_eq_iff {D D' : PlaneDiagram 1} {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsProjectionOf K.toLink) (hK : K.IsBlackboard) (hD' : D'.IsProjectionOf K'.toLink)
    (hK' : K'.IsBlackboard) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (ofFramedLink K) =
      Quot.mk _ (ofFramedLink K') ↔ D.FramedReidemeisterEquivalent D' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hw := congrArg (Quot.lift (fun L : ClosedLink (univ : Set ℂ) => L.1.writhe)
      fun _ _ => writhe_eq_of_isotopic) h
    have hl := congrArg (Quot.lift (fun L : ClosedLink (univ : Set ℂ) => LinkClass.of L.2.link)
      fun _ _ h => Quot.sound (equivalent_link_of_isotopic h)) h
    change (ofFramedLink K).1.writhe = (ofFramedLink K').1.writhe at hw
    change LinkClass.of (ofFramedLink K).2.link = LinkClass.of (ofFramedLink K').2.link at hl
    rw [writhe_ofFramedLink hD hK, writhe_ofFramedLink hD' hK'] at hw
    have hiso := Knot.Link.equivalent_iff_isotopic.1 (LinkClass.of_eq_of_iff.1 hl)
    rw [link_ofFramedLink, link_ofFramedLink] at hiso
    exact (Diagram.orientedReidemeisterEquivalent_of_isotopic hD hD'
      hiso).framedReidemeisterEquivalent_of_writhe_eq hw
  · obtain ⟨ε₁, hε₁, e1⟩ := hD.exists_pos_linkingIntegral_add_vertical
    obtain ⟨ε₂, hε₂, e2⟩ := hD'.exists_pos_linkingIntegral_add_vertical
    refine mk_ofFramedLink_eq_of_isotopicB
      (Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq (h.isotopic hD hD')
        ⟨min ε₁ ε₂ / 2, half_pos (lt_min hε₁ hε₂), fun ε hε hle i => ?_⟩)
    have hlt : ε < min ε₁ ε₂ := hle.trans_lt (half_lt_self (lt_min hε₁ hε₂))
    rw [Subsingleton.elim i 0]
    have p1 : K.pushoff 0 ε = fun t => K.toLink 0 t + ε • Diagram.vertical :=
      funext fun t => congrArg (fun v => K.toFun 0 t + ε • v) (hK 0 t)
    have p2 : K'.pushoff 0 ε = fun t => K'.toLink 0 t + ε • Diagram.vertical :=
      funext fun t => congrArg (fun v => K'.toFun 0 t + ε • v) (hK' 0 t)
    rw [p1, p2]
    exact (e1 ε hε (hlt.trans_le (min_le_left _ _))).trans
      ((congrArg (fun w : ℤ => 4 * Real.pi * (w : ℝ)) h.writhe_eq.symm).trans
        (e2 ε hε (hlt.trans_le (min_le_right _ _))).symm)

end Checks.HomflyDiagrams
