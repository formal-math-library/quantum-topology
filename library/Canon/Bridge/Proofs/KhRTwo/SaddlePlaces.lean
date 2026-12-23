/-
Marked points before and after a saddle over one point of the plane.
-/
import Canon.Bridge.Proofs.BarNatan.BandReading
import Canon.Bridge.Proofs.BarNatan.SaddleBandCircles
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Bridge.Proofs.Knot.Movie.RestingEdges
import Canon.Bridge.Proofs.Knot.Movie.SaddleTracks
import Canon.Bridge.Proofs.LevineZemke.SaddlePlaces

/-!
# Places of a saddle over the plane

A marked point before a saddle and one after it that lie over one point of the plane name one place,
or the first names an end of the band and the second a side.

## Main results

* `KhRTwo.IsOver.exists_liesOn`: a marked point lies on the arc over its point of the plane.
* `KhRTwo.samePlace_or_of_isSaddleStep`.
-/

noncomputable section

open Canon.LinkHomology Canon.LinkDiagram Canon.LinkDiagram.Drawing Knot Set

/-- A saddle keeps the places away from the ends of its band. -/
theorem Canon.LinkDiagram.SaddleBand.samePlace_point {C : Canon.LinkDiagram} (b : C.SaddleBand)
    {p q : MarkedPoint C.toUnorientedDiagram} (h : C.SamePlace p q) (hq : ¬ b.IsEndPlace q) :
    (C.saddle b).SamePlace (b.point p) (b.point q) := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact .inl rfl
  · have hz : ¬ b.IsEndPlace (.inl (C.edge z)) := fun he => hq <| (b.isEndPlace_iff _).2 <|
      ((b.isEndPlace_iff _).1 he).imp (·.trans (.inr ⟨z, rfl, rfl⟩)) (·.trans (.inr ⟨z, rfl, rfl⟩))
    exact .inr ⟨z, b.point_inl z, (b.point_inl _).trans (congrArg Sum.inl
      (not_not.1 fun he => hz ((b.isEndPlace_inl_iff _).2 (.inl he))).symm)⟩

/-- Places with points over one point of the plane that is no crossing are one place. -/
theorem Canon.LinkDiagram.Drawing.samePlace_of_shadow_eq {D : Canon.LinkDiagram} {L : Canon.Link}
    (V : D.Drawing L) {r r' : MarkedPoint D.toUnorientedDiagram} {q q' : Fin L.numComponents × ℝ}
    (h : V.LiesOn r q) (h' : V.LiesOn r' q') (hs : L.shadow q'.1 q'.2 = L.shadow q.1 q.2)
    (hd : ¬ L.IsDoublePoint q) : D.SamePlace r r' := by
  refine V.samePlace_of_liesOn h (liesOn_of_curve_eq h' (by_contra fun hne => ?_))
  exact hd (KhRTwo.isDoublePoint_iff_exists_ne.2 ⟨_, _, hs, hne⟩)

namespace KhRTwo

/-- The parameters on the edge by which a strand leaves its crossing. -/
theorem liesOn_outSlot {D : Canon.LinkDiagram} {L : Canon.Link} (V : D.Drawing L)
    (x : Fin D.numCrossings × Bool) {p : Fin L.numComponents × ℝ} :
    V.LiesOn (.inl (x.1, D.outSlot x.1 x.2)) p ↔ p.1 = (V.strand x).1 ∧ ∃ δ, 0 < δ ∧
      (∃ k : ℤ, p.2 = (V.strand x).2 + δ + k) ∧
        ∀ ε ∈ Ioc 0 δ, ¬L.IsDoublePoint (p.1, (V.strand x).2 + ε) := by
  obtain ⟨c, b⟩ := x
  have hb : decide (D.outSlot c b = 1 ∨ D.outSlot c b = 3) = b := by
    cases b <;> cases h : D.isPositive c <;> simp [Canon.LinkDiagram.outSlot, h]
  simp only [Canon.LinkDiagram.Drawing.LiesOn, hb, if_true, one_mul]

/-- A marked point over a point of the plane lies on the arc there. -/
theorem IsOver.exists_liesOn {Z : Canon.DrawnDiagram} {y : ℝ × ℝ}
    {p : MarkedPoint Z.diagram.toUnorientedDiagram} (h : IsOver Z p y) :
    ∃ q, Z.drawing.LiesOn p q ∧ Z.link.shadow q.1 q.2 = y ∧ ¬ Z.link.IsDoublePoint q := by
  obtain ⟨i, s, rfl, hd, -⟩ := id h
  refine ⟨(i, s), Z.drawing.liesOn_samePlace ((isOver_pointAt hd).samePlace h) ?_, rfl, hd⟩
  rcases exists_freeCircle_or_isLast i s with ⟨k, rfl⟩ | ⟨x, hx⟩
  · rw [pointAt_freeCircle]
    rfl
  · rw [pointAt_of_isLast hx]
    obtain ⟨t, ht, hxt, hgap⟩ := hx
    have hlt : t < s := ht.lt_of_ne fun e => hd (e ▸ (isDoublePoint_iff_strand _).2 ⟨x, hxt⟩)
    obtain ⟨rfl, k, hk⟩ := hxt
    obtain rfl : t = (Z.drawing.strand x).2 + k := hk
    refine (liesOn_outSlot Z.drawing x).2 ⟨rfl, s - _, sub_pos.2 hlt, ⟨k, ?_⟩, fun ε hε hε' =>
      hgap ((Z.drawing.strand x).2 + ε + k) ⟨by linarith [hε.1], by linarith [hε.2]⟩
        ((isDoublePoint_add_int k).2 hε')⟩
    change s = (Z.drawing.strand x).2 + _ + _
    ring

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- **Marked points before and after a saddle** over one point of the plane: the place is kept, or
it is an end of the band before and a side after. -/
theorem samePlace_or_of_isSaddleStep (h : IsSaddleStep F G E s) {A : Set (ℝ × ℝ)}
    {C : Canon.LinkDiagram} {b : C.SaddleBand} {pre : (X.1.toLinkDiagram X.2).Relabelling C}
    {post : (C.saddle b).Relabelling (Y.1.toLinkDiagram Y.2)}
    (hund : DressedStep.Underlies ⟨C, C.saddle b, pre, .saddle C b, post⟩ s) (hA : IsClosed A)
    (hag : F.toDrawing.AgreesOff G.toDrawing A)
    (hFG : ∀ k, G.toDrawing.crossingPoint (post.crossing (pre.crossing k)) =
      F.toDrawing.crossingPoint k)
    (hoff : ∀ k, F.toDrawing.crossingPoint k ∉ A)
    (hF : ∀ p, F.toDrawing.MeetsOver A p ↔ b.IsEndPlace (pre.point p))
    (hG : ∀ p, G.toDrawing.MeetsOver A (post.point p) ↔ b.IsSidePlace p)
    {y : ℝ × ℝ} {p : MarkedPoint (X.1.toLinkDiagram X.2).toUnorientedDiagram}
    {p' : MarkedPoint (C.saddle b).toUnorientedDiagram}
    (hp : IsOver F.drawnDiagram p y) (hp' : IsOver G.drawnDiagram (post.point p') y) :
    (C.saddle b).SamePlace (b.point (pre.point p)) p' ∨
      b.IsEndPlace (pre.point p) ∧ b.IsSidePlace p' := by
  obtain ⟨q, hq, hqy, hqd⟩ := hp.exists_liesOn
  obtain ⟨q', hq', hqy', hqd'⟩ := hp'.exists_liesOn
  have hshadow : ∀ {K K' : Canon.Link} {a : Fin K.numComponents × ℝ}
      {a' : Fin K'.numComponents × ℝ}, K'.curve a'.1 a'.2 = K.curve a.1 a.2 →
        K'.shadow a'.1 a'.2 = K.shadow a.1 a.2 :=
    fun e => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) e
  by_cases hm : F.toDrawing.MeetsOver A p
  · refine .inr ⟨(hF p).1 hm, (hG p').1 (by_contra fun hn => ?_)⟩
    obtain ⟨r, hr, htwin⟩ := hag.symm.exists_twin hA hn
    obtain ⟨q₁, hq₁, e⟩ := htwin q' hq'
    exact hr (hm.congr (F.toDrawing.samePlace_of_shadow_eq hq hq₁
      ((hshadow e).trans (hqy'.trans hqy.symm)) hqd))
  · suffices hl : ∃ q₁, G.toDrawing.LiesOn (post.point (b.point (pre.point p))) q₁ ∧
        G.link.toPeriodOne.shadow q₁.1 q₁.2 = y by
      obtain ⟨q₁, hq₁, e⟩ := hl
      have := (G.toDrawing.samePlace_of_shadow_eq hq' hq₁ (e.trans hqy'.symm) hqd').symm.map
        post.inverse
      exact .inl ((congrArg₂ (C.saddle b).SamePlace (post.point_inverse_point _)
        (post.point_inverse_point _)).mp this)
    have hend : ¬ b.IsEndPlace (pre.point p) := mt (hF p).2 hm
    rcases p with x | k
    · obtain ⟨c, t, hx⟩ := exists_outSlot_samePlace (D := X.1.toLinkDiagram X.2) x
      obtain ⟨q₁, hq₁, e⟩ := (h.restsOver c).exists_twin_on_outSlot (hFG c) hag hA (hoff c)
        (fun e => hm (e.congr hx.symm)) (F.toDrawing.liesOn_samePlace hx hq)
      refine ⟨q₁, G.toDrawing.liesOn_samePlace
        ((b.samePlace_point (hx.symm.map pre) hend).map post) ?_, (hshadow e).trans hqy⟩
      refine (congrArg (G.toDrawing.LiesOn · q₁) ?_).mpr hq₁
      refine (congrArg post.point (b.point_inl _)).trans (congrArg Sum.inl (Prod.ext rfl ?_))
      have hpos : (Y.1.toLinkDiagram Y.2).isPositive (post.crossing (pre.crossing c)) =
          (X.1.toLinkDiagram X.2).isPositive c :=
        (post.isPositive_eq _).trans (pre.isPositive_eq c)
      simp only [Prod.map, id, Canon.LinkDiagram.outSlot, hpos]
    · obtain ⟨l, hl, -⟩ := b.exists_point_of_not_isEndPlace hend
      obtain ⟨u, hu⟩ := (h.range_shadow_eq hund hend hl).superset ⟨q.2, rfl⟩
      refine ⟨((G.loop (post.circle l)).1, u), (congrArg (fun r => G.toDrawing.LiesOn
        (post.point r) _) hl).mpr rfl, hu.trans (Eq.trans ?_ hqy)⟩
      exact congrArg (F.link.toPeriodOne.shadow · q.2) (show q.1 = _ from hq).symm

end KhRTwo

end
