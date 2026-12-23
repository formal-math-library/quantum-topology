/-
Arcs and crossings carried along by isotopies of the plane.
-/
import Canon.Bridge.Proofs.KhRTwo.PlanarColours
import Canon.Bridge.Proofs.KhRTwo.SweptStrands
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# Arcs and crossings along isotopies of the plane

While the picture of a cobordism is in general position its relabelling takes a crossing to the
crossing at the end of every path of crossings, and a marked point of an arc to one of the arc at
the end of every path that meets no crossing.

## Main results

* `KhRTwo.crossingPoint_of_path`: crossings.
* `KhRTwo.isOver_of_path`: arcs.
-/

noncomputable section

open Set
open Canon.LinkHomology (MarkedPoint)

namespace KhRTwo

variable {Z W : Canon.DrawnDiagram}

/-- **Arcs of a part of a link.**  If the other components do not meet the part over the plane, the
arcs of the part are arcs of the link. -/
theorem IsOver.of_part {e : Fin Z.link.numComponents → Fin W.link.numComponents}
    {g : Fin Z.link.numComponents → ℝ → ℝ}
    (hmono : ∀ i, StrictMono (g i)) (hsurj : ∀ i, Function.Surjective (g i))
    (H : ∀ i u, W.link.curve (e i) (g i u) = Z.link.curve i u)
    (hrest : ∀ j t i u, W.link.shadow j t = Z.link.shadow i u →
      ∃ k v, Z.link.curve k v = W.link.curve j t)
    {m : Fin Z.diagram.numCrossings → Fin W.diagram.numCrossings}
    {n : Fin Z.diagram.numFreeCircles → Fin W.diagram.numFreeCircles}
    (hsign : ∀ c, W.diagram.isPositive (m c) = Z.diagram.isPositive c)
    (hcross : ∀ c, W.drawing.crossingPoint (m c) = Z.drawing.crossingPoint c)
    (hcirc : ∀ k, W.drawing.circleSet (n k) = Z.drawing.circleSet k)
    {q : MarkedPoint Z.diagram.toUnorientedDiagram} {y : ℝ × ℝ} (hq : IsOver Z q y) :
    IsOver W (q.map (Prod.map m id) n) y := by
  have hsh : ∀ i u, W.link.shadow (e i) (g i u) = Z.link.shadow i u := fun i u =>
    congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) (H i u)
  have hstrand : ∀ x, W.link.curve (W.drawing.strand (m x.1, x.2)).1
      (W.drawing.strand (m x.1, x.2)).2 =
        Z.link.curve (Z.drawing.strand x).1 (Z.drawing.strand x).2 := fun ⟨c, b⟩ => by
    have hz := Z.drawing.higher c
    obtain ⟨h₁, h₀⟩ := sameParam_strand W.drawing (c := m c)
      (p := (e (Z.drawing.strand (c, true)).1, g _ (Z.drawing.strand (c, true)).2))
      (q := (e (Z.drawing.strand (c, false)).1, g _ (Z.drawing.strand (c, false)).2))
      ((hsh _ _).trans ((shadow_strand Z.drawing (c, true)).trans (hcross c).symm))
      ((hsh _ _).trans ((shadow_strand Z.drawing (c, false)).trans (hcross c).symm))
      (by rw [H, H]; exact fun h => hz.ne (congrArg (fun x => x 2) h).symm)
      (by rw [H, H]; exact hz.le)
    cases b
    exacts [(curve_eq_of_sameParam h₀).trans (H _ _), (curve_eq_of_sameParam h₁).trans (H _ _)]
  have hdp : ∀ i u, W.link.IsDoublePoint (e i, g i u) ↔ Z.link.IsDoublePoint (i, u) := by
    intro i u
    rw [isDoublePoint_iff_exists_ne, isDoublePoint_iff_exists_ne, H, hsh]
    refine ⟨fun ⟨j, t, h, hne⟩ => ?_, fun ⟨j, v, h, hne⟩ =>
      ⟨e j, g j v, (hsh j v).trans h, fun h' => hne ((H j v).symm.trans h')⟩⟩
    obtain ⟨k, v, hk⟩ := hrest j t i u h
    exact ⟨k, v, (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hk).trans h, fun h' => hne (hk ▸ h')⟩
  obtain ⟨i, s, hs, hd, hcol⟩ := hq
  refine ⟨e i, g i s, (hsh i s).trans hs, (hdp i s).not.2 hd, fun col circ h => ?_⟩
  have hmark : markColour W col circ (q.map (Prod.map m id) n) = markColour Z col circ q := by
    rcases q with ⟨x, o⟩ | k
    · refine congrArg col (Prod.ext (hstrand (x, _)) ?_)
      show W.diagram.isOutgoing (m x, o) = Z.diagram.isOutgoing (x, o)
      rw [Canon.LinkDiagram.isOutgoing, Canon.LinkDiagram.isOutgoing, hsign]
    · exact congrArg circ (hcirc k)
  have hc := h.comap (S := id) hmono hsurj hdp fun i u => (H i u).symm
  simp only [image_id] at hc
  rw [hmark, H]
  exact hcol _ _ hc

/-- Marked points lie over the same places in all drawings of one link. -/
theorem IsOver.of_curve_eq {e : Fin Z.link.numComponents → Fin W.link.numComponents}
    (he : Function.Surjective e) {g : Fin Z.link.numComponents → ℝ → ℝ}
    (hmono : ∀ i, StrictMono (g i)) (hsurj : ∀ i, Function.Surjective (g i))
    (H : ∀ i u, W.link.curve (e i) (g i u) = Z.link.curve i u)
    {m : Fin Z.diagram.numCrossings → Fin W.diagram.numCrossings}
    {n : Fin Z.diagram.numFreeCircles → Fin W.diagram.numFreeCircles}
    (hsign : ∀ c, W.diagram.isPositive (m c) = Z.diagram.isPositive c)
    (hcross : ∀ c, W.drawing.crossingPoint (m c) = Z.drawing.crossingPoint c)
    (hcirc : ∀ k, (W.drawing.freeCircle (n k)).1 = e (Z.drawing.freeCircle k).1)
    {q : MarkedPoint Z.diagram.toUnorientedDiagram} {y : ℝ × ℝ} (hq : IsOver Z q y) :
    IsOver W (q.map (Prod.map m id) n) y :=
  hq.of_part hmono hsurj H (fun j t _ _ _ => by
    obtain ⟨k, rfl⟩ := he j
    obtain ⟨v, rfl⟩ := hsurj k t
    exact ⟨k, v, (H k v).symm⟩) hsign hcross fun k => by
      show range (W.link.curve (W.drawing.freeCircle (n k)).1) = _
      rw [hcirc, ← (hsurj _).range_comp]
      exact congrArg range (funext fun u => H _ u)

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {a b : ℝ}
  {M : Z.diagram.Relabelling W.diagram} {P : ℝ → ℝ × ℝ}

/-- **A relabelling follows every path of crossings.** -/
theorem crossingPoint_of_path (h : T.IsPlanarIsotopyPiece a b Z.drawing W.drawing M)
    (hP : ContinuousOn P (Icc a b))
    (hcross : ∀ σ ∈ Icc a b, ∃ x y, (x, σ) ∈ T.carrier ∧ (y, σ) ∈ T.carrier ∧ x ≠ y ∧
      (x 0, x 1) = P σ ∧ (y 0, y 1) = P σ)
    {x : Fin Z.diagram.numCrossings} (hx : Z.drawing.crossingPoint x = P a) :
    W.drawing.crossingPoint (M.crossing x) = P b := by
  obtain ⟨γ, V, hc, -⟩ := h
  rw [← (hc x).2.2]
  refine crossingPoint_eq_of_path (fun c => (hc c).1) γ.le hP (fun σ hσ => ?_)
    ((hc x).2.1.trans hx)
  obtain ⟨p, q, hp, hq, hne, hpP, hqP⟩ := hcross σ hσ
  have hmem : ∀ p, (p, σ) ∈ T.carrier → ∃ i s, (γ.link σ).curve i s = p := fun p hp => by
    simpa [Canon.Link.image] using (Set.ext_iff.1 (γ.isSliceAt σ hσ).1 p).1 hp
  obtain ⟨i, s, rfl⟩ := hmem p hp
  obtain ⟨j, t, rfl⟩ := hmem q hq
  obtain ⟨y, hy⟩ := (isDoublePoint_iff_strand (V σ)).1
    (isDoublePoint_iff_exists_ne.2 ⟨j, t, hqP.trans hpP.symm, hne.symm⟩)
  exact ⟨y.1, (shadow_strand (V σ) y).symm.trans
    ((congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) (curve_eq_of_sameParam hy)).trans hpP)⟩

/-- **A relabelling follows every path of points that are no crossings**, with their arcs. -/
theorem isOver_of_path (h : T.IsPlanarIsotopyPiece a b Z.drawing W.drawing M)
    (hP : ContinuousOn P (Icc a b))
    (hfree : ∀ σ ∈ Icc a b, ∃! x : EuclideanSpace ℝ (Fin 3),
      (x, σ) ∈ T.carrier ∧ ((x 0, x 1) : ℝ × ℝ) = P σ)
    {q : MarkedPoint Z.diagram.toUnorientedDiagram} (hq : IsOver Z q (P a)) :
    IsOver W (M.point q) (P b) := by
  obtain ⟨γ, V, hc, hk⟩ := h
  obtain ⟨p, hpa, hpb⟩ := exists_isOver_of_path (fun c => (hc c).1) γ.le hP (fun k => (hk k).1)
    fun σ hσ => by
      obtain ⟨x, ⟨hx, hxP⟩, huniq⟩ := hfree σ hσ
      have hmem := fun p => Set.ext_iff.1 (γ.isSliceAt σ hσ).1 p
      obtain ⟨i, s, rfl⟩ : ∃ i s, (γ.link σ).curve i s = x := by
        simpa [Canon.Link.image] using (hmem x).1 hx
      refine ⟨i, s, hxP, fun hd => ?_⟩
      obtain ⟨j, t, he, hne⟩ := isDoublePoint_iff_exists_ne.1 hd
      exact hne (huniq _ ⟨(hmem _).2 (mem_iUnion.2 ⟨j, t, rfl⟩), he.trans hxP⟩)
  have hq' : IsOver ⟨γ.link a, Z.diagram, V a⟩ q (P a) := by
    simpa using hq.of_curve_eq (W := ⟨γ.link a, Z.diagram, V a⟩) (γ.component a).surjective
      (fun _ => strictMono_id) (fun _ => Function.surjective_id) γ.start_eq (m := id) (n := id)
      (fun _ => rfl) (fun c => (hc c).2.1) fun k => (hk k).1 a (left_mem_Icc.2 γ.le)
  have hb := hpb.of_samePlace (hpa.samePlace hq')
  choose g hg using γ.final_eq
  have hmono : ∀ i, StrictMono (g i).toFun := fun i => strictMono_of_deriv_pos (g i).deriv_pos
  refine IsOver.of_curve_eq (Z := ⟨γ.link b, Z.diagram, V b⟩)
    (γ.final.surjective.comp (γ.component b).symm.surjective)
    (g := fun j => (g ((γ.component b).symm j)).toFun) (fun _ => hmono _) (fun j => ?_)
    (fun j u => ?_) M.isPositive_eq (fun c => (hc c).2.2.symm) (fun k => ?_) hb
  · let f : CircleDeg1Lift := ⟨⟨_, (hmono ((γ.component b).symm j)).monotone⟩, (g _).map_add_one⟩
    exact (g _).smooth.continuous.surjective f.tendsto_atTop f.tendsto_atBot
  · exact (hg _ u).trans (by rw [Equiv.apply_symm_apply])
  · rw [(hk k).2]
    show _ = γ.final ((γ.component b).symm ((V b).freeCircle k).1)
    rw [(hk k).1 b (right_mem_Icc.2 γ.le), Equiv.symm_apply_apply]

end KhRTwo

end
