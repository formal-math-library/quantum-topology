/-
The graph of the cobordism with the coupon, drawn by the graph with the coupon in the cube.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeShownGraph
import Canon.DGGPR.Proofs.ClosedInvariant.TradeTangle

/-!
# The coupon inserted in the cube

Let a drawing in the open set give the graph of a trade and a framed link the core.  A graph that is
the one with the link outside the cube and the tangle of the coupon in the column is a picture of
every drawing in the open set of the graph of the cobordism with the coupon.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.isPictureOf_insert`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open RibbonSkein.OtherBridge (frame3 isPositiveFrame_frame3_euclidean_iff isPictureOf_embedded
  isPictureOf_of_ribbons labelArrow IsPictureOf)
open Canon (IsPositiveFrame SpatialFramedLink CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint columnBox closedBox)
open Canon.Skein.RibbonLevel (ClosedGraph)

noncomputable section

universe v u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two points of the ribbons of a graph at one point agree up to the length of the direction. -/
private theorem exists_smul_of_proj_eq {T : Canon.Skein.RibbonTangle.Tangle C (CouponColour C)}
    {q q' : RibbonPoint C (𝓡 3) E3}
    (hq : q ∈ (RibbonPicture.ofGraph T).ribbons) (hq' : q' ∈ (RibbonPicture.ofGraph T).ribbons)
    (e : q.framed.proj = q'.framed.proj) :
    q.colour = q'.colour ∧ ∃ r : ℝ, 0 < r ∧ (q.direction.2 : E3) = r • q'.direction.2 := by
  obtain ⟨a, t, ht, r, hr, rfl⟩ := hq
  obtain ⟨a', t', ht', r', hr', rfl⟩ := hq'
  obtain ⟨rfl, -⟩ := T.exists_shift_of_curve_eq ht ht' e
  refine ⟨rfl, r / r', div_pos hr hr', ?_⟩
  show (r • T.velocity a t : E3) = (r / r') • (r' • T.velocity a t' : E3)
  rw [smul_smul, div_mul_cancel₀ _ hr'.ne', T.velocity_eq_of_curve_eq ht ht' e]

/-- A change of parameter that survives an injective map. -/
private theorem isSameCoupon_of_injOn {X Y : Type*} {g : X → Y} {O : Set X} (hg : InjOn g O)
    {u w : unitSquare → X} (hu : ∀ q, u q ∈ O) (hw : ∀ q, w q ∈ O)
    (h : IsSameCoupon (g ∘ u) (g ∘ w)) : IsSameCoupon u w :=
  let ⟨ρ, h₁, h₂⟩ := h
  ⟨ρ, fun q => hg (hw q) (hu _) (h₁ q), h₂⟩

/-- The coupon of the figure of a coupon in the column. -/
private theorem columnFigure_coupon_snd (a a' : C × Bool)
    (f₀ : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a')) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a'))) :
    (columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.tensor (.of a) (.of a'))
        (FreeMonoidalCategory.tensor (.of a) (.of a')) f₀)).2 =
      {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of a'))).hom ≫
          f₀ ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of a) (.of a'))).inv))} := by
  simp [columnFigure, RibbonDiagramB.figure, RibbonDiagramB.legFigure, Prod.snd_iSup]

/-- Every vector of the coordinates is a differential. -/
private theorem exists_fderiv_columnCoords_eq (v : E3) (w : ℝ × ℝ × ℝ) :
    ∃ a : E3, fderiv ℝ columnCoords v a = w := by
  obtain ⟨A, hA, B, hB, K, hK, hd⟩ := exists_fderiv_columnCoords v
  refine ⟨!₂[w.2.1 / B, w.2.2 / K, w.1 / A], ?_⟩
  rw [hd]
  simp [hA.ne', hB.ne', hK.ne', mul_div_cancel₀]

/-- The coordinates keep the sign of a determinant. -/
private theorem det_pos_of_fderiv_columnCoords (v a b c : E3)
    (h : 0 < det3 (fderiv ℝ columnCoords v a) (fderiv ℝ columnCoords v b)
      (fderiv ℝ columnCoords v c)) :
    IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun v) (frame3 (x := v) a b c) := by
  refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 ?_
  obtain ⟨A, hA, B, hB, K, hK, hd⟩ := exists_fderiv_columnCoords v
  simp only [hd, det3] at h
  refine pos_of_mul_pos_right ?_ (mul_pos (mul_pos hA hB) hK).le
  linear_combination h

/-- The cube is in the ball of the reading. -/
private theorem mem_ball_of_mem_closedBox {x : E3} (hx : x ∈ closedBox) : x ∈ ball (0 : E3) 4 :=
  closedBall_subset_ball (by norm_num) (columnBox_subset_closedBall
    (Canon.Skein.closedBox_subset_columnBox one_pos.le hx))

/-- Positive frames stay positive under the changes of a point of a ribbon. -/
private theorem isPositiveFrame_combine (x d ν n : E3) {α β : ℝ} (w : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun x) (frame3 (x := x) d ν n)) :
    IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun x)
      (frame3 (x := x) (α • d) ν (β • n + w • d)) := by
  have h' := (isPositiveFrame_frame3_euclidean_iff _ _ _ _).1 h
  refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 ?_
  refine lt_of_lt_of_eq (mul_pos (mul_pos hα hβ) h') ?_
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

namespace IsSurgeryTrade

variable {S S' : DecoratedSurface C} {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
  (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
    graph rest)
  {g : E3 → V.toBordismB.carrier} {O : Set E3}
  (hg : ∀ x ∈ O, MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) g x ∧
    Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x))
  (hginj : InjOn g O)
  (hgerm : ∀ v ∈ ball (0 : E3) 4, v ∈ O ∧ g =ᶠ[𝓝 v] χ ∘ columnCoords)

include h

/-- The differential of the chart is injective. -/
theorem injective_mfderiv_chart {x : ℝ × ℝ × ℝ} (hx : x ∈ U) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ x) := by
  obtain ⟨k, hk, -⟩ := h.preservesAt _ hx
  exact fun u w e => k.injective (by rw [hk, hk]; exact e)

include hgerm

/-- A coloured point read on a pushed point of the coordinates has the vectors read there. -/
theorem fderiv_eq_of_pushPoint_eq {x : E3} (hx : x ∈ ball (0 : E3) 4) {a b : E3} {c : C}
    {z₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h₀ : z₀.1 = columnCoords x)
    (e : pushPoint χ z₀ = ⟨g x, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x a,
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x b, c⟩) :
    fderiv ℝ columnCoords x a = z₀.2.1 ∧ fderiv ℝ columnCoords x b = z₀.2.2.1 ∧
      z₀.2.2.2 = c := by
  have hi := h.injective_mfderiv_chart (h.columnCoords_mem x)
  obtain ⟨y, u, w, c₀⟩ := z₀
  obtain rfl : y = columnCoords x := h₀
  rw [(hgerm x hx).2.self_of_nhds] at e
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₃
  exact ⟨hi (((h.mfderiv_reading hgerm hx a).symm.trans e₂.symm :)),
    hi (((h.mfderiv_reading hgerm hx b).symm.trans e₃.symm :)), e₄⟩

/-- The pushed point of the differentials is read on the point. -/
theorem pushPoint_fderiv {x : E3} (hx : x ∈ ball (0 : E3) 4) (a b : E3) (c : C) :
    pushPoint χ (columnCoords x, fderiv ℝ columnCoords x a, fderiv ℝ columnCoords x b, c) =
      ⟨g x, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x a, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x b, c⟩ :=
  figurePoint_ext (hgerm x hx).2.self_of_nhds.symm (h.mfderiv_reading hgerm hx a).symm
    (h.mfderiv_reading hgerm hx b).symm c

variable (P : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
  (hP : P.chart '' P.diagram.support ⊆ O)
  (hfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (g ∘ P.chart) P.diagram.figure = graph)
  (R : P.diagram.Realisation)

include hg hginj hP hfig

variable
  (K : SpatialFramedLink) (fr : Fin K.numComponents → ℝ → E3)
  (hKO : ∀ i u, K.curve i u ∈ O)
  (hcore : ∀ ζ, ζ ∈ (coreFigure (τ 0) G).1 ↔ ∃ i u, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ w : ℝ,
    ζ = ⟨g (K.curve i u),
      α • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (deriv (K.curve i) u),
      β • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (fr i u) +
        w • mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g (K.curve i u) (deriv (K.curve i) u), G⟩)
  (hframe : ∀ i u, IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun (K.curve i u))
    (frame3 (x := K.curve i u) (deriv (K.curve i) u) (K.framing i u) (fr i u)))
  (hd : Disjoint K.toFramedLink.image (R.embedded P.diagram.colourLabelling P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty).1.image)
  (box : CouponColour C [(G, true), p] [(G, true), p])
  (harrow : labelArrow (⟨[(G, true), p], [(G, true), p], box⟩ :
      Canon.CouponLabel C (CouponColour C)) =
    Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫
      f ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv))
  {S₀ : Canon.Skein.RibbonTangle.Tangle C (CouponColour C)}
  (hS₁ : ∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q.framed.proj ∈ closedBox →
    ∃ z ∈ (columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f)).1,
      z.1 = columnCoords q.framed.proj)
  (hS₂ : ∀ z ∈ (columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f)).1,
    ∀ v ∈ closedBox, z.1 = columnCoords v →
      ∃ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q.framed.proj = v ∧ q.colour = z.2.2.2 ∧
        (∃ r : ℝ, 0 < r ∧ fderiv ℝ columnCoords v q.direction.2 = r • z.2.1) ∧
        0 < det3 (fderiv ℝ columnCoords v q.direction.2) (fderiv ℝ columnCoords v q.framed.2)
          z.2.2.1)
  (hS₃ : ∀ c, S₀.label c = ⟨[(G, true), p], [(G, true), p], box⟩ ∧
    (∀ q ∈ Icc (0 : ℝ × ℝ) 1, S₀.coupon c q ∈ closedBox) ∧
    IsSameCoupon (fun q : unitSquare => RibbonDiagramB.square q)
      fun q : unitSquare => columnCoords (S₀.coupon c q))
  (hS₄ : 0 < S₀.numCoupons)
  {RX : ClosedGraph C}
  (hout : (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ =
    (RibbonPicture.ofGraph (Canon.RibbonValue.withLoops (R.embedded P.diagram.colourLabelling
      P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty) K.toFramedLink
        (fun _ => G) hd).1).restrict closedBoxᶜ)
  (hin : (RibbonPicture.ofGraph RX.1).restrict (columnBox (-(1 + 1)) (1 + 1)) =
    RibbonPicture.ofGraph S₀)
  (Q : InManifold.Drawing C (Manifold.Orientation.euclidean 3))
  (hQ : Q.chart '' Q.diagram.support ⊆ O)
  (hQfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (g ∘ Q.chart) Q.diagram.figure =
    V.graph.figure)

include hQ hQfig

omit hP hfig in
/-- Outside the cube the drawing of the cobordism is the graph with the core. -/
private theorem mem_strands_off {x : E3} (hx : x ∈ O) (hb : x ∉ closedBox) {a b : E3} {c : C} :
    (⟨x, a, b, c⟩ : Σ x : E3, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈
        Q.graph.strands ↔
      (⟨g x, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x a, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g x b, c⟩ :
        Σ y : V.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) ∈
        (graph ⊔ coreFigure (τ 0) G).1 := by
  refine (mem_strands_iff_of_image_eq hg hginj Q hQ hQfig hx a b c).trans
    (h.mem_figure_iff_of_notMem (B := columnCoords '' closedBox)
      (fun z hz => columnFigure_coupon_eq_off (G, true) p f hz) ?_)
  rintro ⟨_, ⟨v, hv, rfl⟩, e⟩
  exact hb
    (IsSurgeryTrade.eq_of_reading_eq hginj hgerm hx (mem_ball_of_mem_closedBox hv) e.symm ▸ hv)

include hout hin

omit h hg hginj hgerm hP hfig hQ hQfig hin in
/-- The ribbons outside and in the column. -/
private theorem mem_ribbons_off (q : RibbonPoint C (𝓡 3) E3) (hq : q.framed.proj ∉ closedBox) :
    q ∈ (RibbonPicture.ofGraph RX.1).ribbons ↔ q ∈ (RibbonPicture.ofGraph
      (Canon.RibbonValue.withLoops (R.embedded P.diagram.colourLabelling P.isEmbeddingOn
        P.support_subset_nhd P.diagram.not_isFree_empty) K.toFramedLink (fun _ => G) hd).1
      ).ribbons := by
  have e := Set.ext_iff.1 (congrArg RibbonPicture.ribbons hout) q
  exact ⟨fun hm => (e.1 ⟨hm, hq⟩).1, fun hm => (e.2 ⟨hm, hq⟩).1⟩

include hKO hcore hframe hS₂ in
private theorem exists_ribbon_of_strand (x : E3) (a b : E3) (c : C)
    (hz : (⟨x, a, b, c⟩ : Σ x : E3, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈
      Q.graph.strands) :
    ∃ q ∈ (RibbonPicture.ofGraph RX.1).ribbons, q.framed.proj = x ∧ q.colour = c ∧
      (∃ r : ℝ, 0 < r ∧ a = r • (q.direction.2 : E3)) ∧
      IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun x)
        (frame3 (x := x) a q.framed.2 b) := by
  set G₁ := R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty
  have hpicP : IsPictureOf G₁ P.graph := isPictureOf_embedded P R P.isEmbeddingOn
  have hout' := mem_ribbons_off (hout := hout)
  have hin' : ∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q ∈ (RibbonPicture.ofGraph RX.1).ribbons :=
    fun q hq => ((Set.ext_iff.1 (congrArg RibbonPicture.ribbons hin) q).2 hq).1
  have hx := fst_mem_of_mem_strands Q hQ hz
  by_cases hb : x ∈ closedBox
  · have hm := (mem_strands_iff_of_image_eq hg hginj Q hQ hQfig hx a b c).1 hz
    obtain ⟨z₀, hz₀, h₁, e⟩ :=
      (h.mem_figure_iff_of_mem ((hgerm x (mem_ball_of_mem_closedBox hb)).2.self_of_nhds)).1 hm
    obtain ⟨ea, eb, ec⟩ := h.fderiv_eq_of_pushPoint_eq hgerm (mem_ball_of_mem_closedBox hb) h₁ e
    obtain ⟨q, hq, hp, hc, ⟨r, hr, hdir⟩, hdet⟩ := hS₂ z₀ hz₀ x hb h₁
    obtain ⟨w, hw⟩ : ∃ w : E3, w = q.direction.2 := ⟨_, rfl⟩
    have ha : a = r⁻¹ • w := by
      obtain ⟨A, hA, B, hB, K', hK, hd'⟩ := exists_fderiv_columnCoords x
      have e' : fderiv ℝ columnCoords x (r⁻¹ • w) = fderiv ℝ columnCoords x a := by
        rw [map_smul, hw, hdir, inv_smul_smul₀ hr.ne', ea]
      simp only [hd', Prod.mk.injEq] at e'
      ext i
      fin_cases i
      · simpa [hB.ne'] using e'.2.1.symm
      · simpa [hK.ne'] using e'.2.2.symm
      · simpa [hA.ne'] using e'.1.symm
    refine ⟨q, hin' q hq, hp, hc.trans ec,
      ⟨r⁻¹, inv_pos.2 hr, ha.trans (congrArg (fun y : E3 => r⁻¹ • y) hw)⟩, ?_⟩
    rw [← eb, ← hw] at hdet
    have hpos := (isPositiveFrame_frame3_euclidean_iff _ _ _ _).1
      (det_pos_of_fderiv_columnCoords x w q.framed.2 b hdet)
    refine (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 ?_
    have := mul_pos (inv_pos.2 hr) hpos
    simp only [ha, PiLp.smul_apply, smul_eq_mul]
    linarith
  · rcases (h.mem_strands_off hg hginj hgerm Q hQ hQfig hx hb).1 hz with hm | hm
    · have hzP := (mem_strands_iff_of_image_eq hg hginj P hP hfig hx a b c).2 hm
      obtain ⟨q, hq, hp, hrest⟩ := hpicP.exists_ribbon hzP
      exact ⟨q, (hout' q (hp.symm ▸ hb)).2 (ribbons_subset_withLoops G₁ K _ hd hq), hp, hrest⟩
    · obtain ⟨i, u, α, hα, β, hβ, w, e⟩ := (hcore _).1 hm
      obtain rfl : x = K.curve i u := hginj hx (hKO i u) (congrArg Sigma.fst e :)
      obtain ⟨e₂, e₃⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₃
      have ha : a = α • deriv (K.curve i) u :=
        (hg _ hx).2 (e₂.trans (map_smul _ _ _).symm)
      have hb' : b = β • fr i u + w • deriv (K.curve i) u :=
        (hg _ hx).2 (e₃.trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _)
          (map_smul _ _ _))).symm)
      obtain ⟨q, hq, hp, hf, hdir, hc⟩ := exists_ribbon_withLoops G₁ K (fun _ => G) hd i u
      refine ⟨q, (hout' q (hp.symm ▸ hb)).2 hq, hp, hc.trans e₄.symm,
        ⟨α, hα, ha.trans (congrArg (fun y : E3 => α • y) hdir.symm)⟩, ?_⟩
      rw [show (q.framed.2 : E3) = K.framing i u from hf, ha, hb']
      exact isPositiveFrame_combine _ _ _ _ w hα hβ (hframe i u)

include hKO hcore hS₁ hS₂ in
private theorem exists_strand_of_ribbon (q : RibbonPoint C (𝓡 3) E3)
    (hq : q ∈ (RibbonPicture.ofGraph RX.1).ribbons) :
    ∃ z ∈ Q.graph.strands, q.framed.proj = z.1 ∧ q.colour = z.2.2.2 ∧
      ∃ r : ℝ, 0 < r ∧ (z.2.1 : E3) = r • q.direction.2 := by
  set G₁ := R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty
  have hpicP : IsPictureOf G₁ P.graph := isPictureOf_embedded P R P.isEmbeddingOn
  have hball : ∀ x ∈ closedBox, x ∈ ball (0 : E3) 4 := fun _ hx => mem_ball_of_mem_closedBox hx
  have hcube : closedBox ⊆ columnBox (-(1 + 1)) (1 + 1) :=
    Canon.Skein.closedBox_subset_columnBox one_pos.le
  have hout' := mem_ribbons_off (hout := hout)
  by_cases hb : q.framed.proj ∈ closedBox
  · have hq₀ : q ∈ (RibbonPicture.ofGraph S₀).ribbons :=
      (Set.ext_iff.1 (congrArg RibbonPicture.ribbons hin) q).1 ⟨hq, hcube hb⟩
    obtain ⟨z₀, hz₀, h₁⟩ := hS₁ q hq₀ hb
    obtain ⟨q', hq', hp, hc, ⟨r, hr, hdir⟩, -⟩ := hS₂ z₀ hz₀ _ hb h₁
    obtain ⟨hcol, r', hr', he⟩ := exists_smul_of_proj_eq hq₀ hq' hp.symm
    obtain ⟨b, hb₂⟩ := exists_fderiv_columnCoords_eq q.framed.proj z₀.2.2.1
    obtain ⟨w, hw⟩ : ∃ w : E3, w = q'.direction.2 := ⟨_, rfl⟩
    rw [← hw] at hdir
    set a : E3 := r⁻¹ • w with ha
    have hm : pushPoint χ z₀ ∈ V.graph.figure.1 := h.figure_eq ▸ Or.inr ⟨z₀, hz₀, rfl⟩
    have e : pushPoint χ z₀ = ⟨g q.framed.proj, mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g q.framed.proj a,
        mfderiv (𝓡 3) (𝓡∂ (2 + 1)) g q.framed.proj b, z₀.2.2.2⟩ := by
      rw [← h.pushPoint_fderiv hgerm (hball _ hb)]
      refine congrArg (pushPoint χ) (Prod.ext h₁ (Prod.ext ?_ (Prod.ext hb₂.symm rfl)))
      show z₀.2.1 = fderiv ℝ columnCoords q.framed.proj a
      rw [ha, map_smul, hdir, inv_smul_smul₀ hr.ne']
    refine ⟨_, (mem_strands_iff_of_image_eq hg hginj Q hQ hQfig (hgerm _ (hball _ hb)).1 a b
      z₀.2.2.2).2 (e ▸ hm), rfl, hcol.trans hc, (r * r')⁻¹, by positivity, ?_⟩
    show a = (r * r')⁻¹ • (q.direction.2 : E3)
    obtain ⟨v, hv⟩ : ∃ v : E3, v = q.direction.2 := ⟨_, rfl⟩
    refine Eq.trans ?_ (congrArg (fun y : E3 => (r * r')⁻¹ • y) hv)
    rw [show v = r' • w from hv.trans (he.trans (congrArg (fun y : E3 => r' • y) hw.symm)),
      ha, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hr'.ne', mul_one]
  · rcases exists_of_mem_ribbons_withLoops G₁ K _ hd ((hout' q hb).1 hq) with
      ⟨i, u, hp, -, ⟨r, hr, hdir⟩, hc⟩ | hq'
    · refine ⟨_, (h.mem_strands_off hg hginj hgerm Q hQ hQfig (hKO i u) (hp ▸ hb)
        (a := deriv (K.curve i) u) (b := fr i u) (c := G)).2
        (Or.inr ((hcore _).2 ⟨i, u, 1, one_pos, 1, one_pos, 0, ?_⟩)), hp, hc,
        r⁻¹, inv_pos.2 hr, ?_⟩
      · exact figurePoint_ext rfl (one_smul ℝ _).symm
          (by rw [one_smul, zero_smul, add_zero]) G
      · exact ((inv_smul_smul₀ hr.ne' _).symm.trans
          (congrArg (fun y : E3 => r⁻¹ • y) hdir.symm))
    · obtain ⟨⟨x, a, b, c⟩, hz, hp, hc, hdir, -⟩ := hpicP.exists_of_ribbon hq'
      have hx := fst_mem_of_mem_strands P hP hz
      have hb' : x ∉ closedBox := fun hx' => hb (Eq.mpr (congrArg (· ∈ closedBox) hp) hx')
      exact ⟨_, (h.mem_strands_off hg hginj hgerm Q hQ hQfig hx hb').2
        (Or.inl ((mem_strands_iff_of_image_eq hg hginj P hP hfig hx a b c).1 hz)), hp, hc, hdir⟩

include harrow hS₃ hS₄ in
private theorem coupons_insert :
    Q.graph.coupons = {w | ∃ c, w.2 = labelArrow (RX.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => RX.1.coupon c q) w.1} := by
  set G₁ := R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty
  set H := Canon.RibbonValue.withLoops G₁ K.toFramedLink (fun _ => G) hd
  have hpicP : IsPictureOf G₁ P.graph := isPictureOf_embedded P R P.isEmbeddingOn
  have hball : ∀ x ∈ closedBox, x ∈ ball (0 : E3) 4 := fun _ hx => mem_ball_of_mem_closedBox hx
  have hcube : closedBox ⊆ columnBox (-(1 + 1)) (1 + 1) :=
    Canon.Skein.closedBox_subset_columnBox one_pos.le
  have hfigure : V.graph.figure.2 = rest.2 ∪ {w | ∃ w₀ ∈ (columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f)).2,
      w.2 = w₀.2 ∧ IsSameCoupon (χ ∘ w₀.1) w.1} := congrArg Prod.snd h.figure_eq
  have hHc : (RibbonPicture.ofGraph H.1).coupons = (RibbonPicture.ofGraph G₁.1).coupons :=
    coupons_withLoops G₁ K _ hd
  have hmem : ∀ {q : ℝ × ℝ}, q ∈ unitSquare → q ∈ Icc (0 : ℝ × ℝ) 1 := fun hq =>
    RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  have hreading : ∀ c₀, IsSameCoupon (χ ∘ unitSquare.domRestrict RibbonDiagramB.square)
      (g ∘ fun q : unitSquare => S₀.coupon c₀ q) := fun c₀ => by
    rw [show (g ∘ fun q : unitSquare => S₀.coupon c₀ q) =
      χ ∘ fun q : unitSquare => columnCoords (S₀.coupon c₀ q) from funext fun q =>
        (hgerm _ (hball _ ((hS₃ c₀).2.1 _ (hmem q.2)))).2.self_of_nhds]
    exact (hS₃ c₀).2.2.comp_left χ
  ext w
  constructor
  · intro hw
    have hwO := apply_mem_of_mem_coupons Q hQ hw
    have hm := (mem_coupons_iff_of_image_eq hg hginj Q hQ hQfig hwO).1 hw
    rw [hfigure] at hm
    rcases hm with hm | ⟨w₀, hw₀, hl, hs⟩
    · obtain ⟨b, hl, hs⟩ := hpicP.coupons_eq.subset
        ((mem_coupons_iff_of_image_eq hg hginj P hP hfig hwO).2
          (h.graph_coupons_eq.symm ▸ hm :))
      have hb : ((fun q : Icc (0 : ℝ × ℝ) 1 => G₁.1.coupon b q), G₁.1.label b) ∈
          ((RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ).coupons := by
        rw [hout]
        refine ⟨hHc ▸ ⟨b, rfl⟩, ⟨0, by simp⟩, fun hbox => ?_⟩
        exact h.coupon_notMem_columnBox hg hginj hgerm P hP hfig R b 0 (by simp) (hcube hbox)
      obtain ⟨b', hb'⟩ := hb.1
      refine ⟨b', hl.trans (congrArg labelArrow (congrArg Prod.snd hb').symm), ?_⟩
      rw [show (fun q : unitSquare => RX.1.coupon b' q) = fun q : unitSquare => G₁.1.coupon b q
        from funext fun q => congrFun (congrArg Prod.fst hb') ⟨q, hmem q.2⟩]
      exact hs
    · rw [columnFigure_coupon_snd, mem_singleton_iff] at hw₀
      subst hw₀
      obtain ⟨c₀⟩ : Nonempty (Fin S₀.numCoupons) := ⟨⟨0, hS₄⟩⟩
      have hsame := isSameCoupon_of_injOn hginj
        (fun q => (hgerm _ (hball _ ((hS₃ c₀).2.1 _ (hmem q.2)))).1) hwO
        ((hreading c₀).symm.trans hs)
      obtain ⟨⟨b', hb'⟩, -⟩ : ((fun q : Icc (0 : ℝ × ℝ) 1 => S₀.coupon c₀ q), S₀.label c₀) ∈
          ((RibbonPicture.ofGraph RX.1).restrict (columnBox (-(1 + 1)) (1 + 1))).coupons :=
        hin.symm ▸ ⟨c₀, rfl⟩
      refine ⟨b', hl.trans ?_, ?_⟩
      · exact harrow.symm.trans (congrArg labelArrow
          ((congrArg Prod.snd hb').trans (hS₃ c₀).1).symm)
      · rw [show (fun q : unitSquare => RX.1.coupon b' q) = fun q : unitSquare => S₀.coupon c₀ q
          from funext fun q => congrFun (congrArg Prod.fst hb') ⟨q, hmem q.2⟩]
        exact hsame
  · rintro ⟨b', hl, hs⟩
    by_cases hmeet : ∃ q : Icc (0 : ℝ × ℝ) 1, RX.1.coupon b' q ∈ columnBox (-(1 + 1)) (1 + 1)
    · obtain ⟨c₀, hc₀⟩ : ((fun q : Icc (0 : ℝ × ℝ) 1 => RX.1.coupon b' q), RX.1.label b') ∈
          (RibbonPicture.ofGraph S₀).coupons := hin ▸ ⟨⟨b', rfl⟩, hmeet⟩
      rw [show (fun q : unitSquare => RX.1.coupon b' q) = fun q : unitSquare => S₀.coupon c₀ q
        from funext fun q => (congrFun (congrArg Prod.fst hc₀) ⟨q, hmem q.2⟩).symm] at hs
      have hwO : ∀ q, w.1 q ∈ O := fun q => by
        obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self (f := w.1) q)
        exact hq' ▸ (hgerm _ (hball _ ((hS₃ c₀).2.1 _ (hmem q'.2)))).1
      refine (mem_coupons_iff_of_image_eq hg hginj Q hQ hQfig hwO).2 ?_
      rw [hfigure]
      refine Or.inr ⟨_, (columnFigure_coupon_snd (G, true) p f).symm ▸ mem_singleton _, ?_,
        (hreading c₀).trans (hs.comp_left g)⟩
      exact hl.trans ((congrArg labelArrow ((congrArg Prod.snd hc₀).symm.trans (hS₃ c₀).1)).trans
        harrow)
    · have hb : ((fun q : Icc (0 : ℝ × ℝ) 1 => RX.1.coupon b' q), RX.1.label b') ∈
          ((RibbonPicture.ofGraph H.1).restrict closedBoxᶜ).coupons :=
        hout ▸ ⟨⟨b', rfl⟩, ⟨0, by simp⟩, fun hbox => hmeet ⟨⟨0, by simp⟩, hcube hbox⟩⟩
      obtain ⟨b, hb₁⟩ := (hHc ▸ hb.1 :)
      have hwP : w ∈ P.graph.coupons := by
        refine hpicP.coupons_eq.superset
          ⟨b, hl.trans (congrArg labelArrow (congrArg Prod.snd hb₁).symm), ?_⟩
        rw [show (fun q : unitSquare => G₁.1.coupon b q) = fun q : unitSquare => RX.1.coupon b' q
          from funext fun q => congrFun (congrArg Prod.fst hb₁) ⟨q, hmem q.2⟩]
        exact hs
      have hwO := apply_mem_of_mem_coupons P hP hwP
      refine (mem_coupons_iff_of_image_eq hg hginj Q hQ hQfig hwO).2 ?_
      rw [hfigure]
      exact Or.inl (h.graph_coupons_eq ▸
        (mem_coupons_iff_of_image_eq hg hginj P hP hfig hwO).1 hwP)

include hKO hcore hframe hS₁ hS₂ hS₃ hS₄ harrow in
/-- **The picture of the graph with the coupon.** -/
theorem isPictureOf_insert : IsPictureOf RX Q.graph :=
  isPictureOf_of_ribbons
    (fun z hz => h.exists_ribbon_of_strand hg hginj hgerm P hP hfig R K fr hKO hcore hframe hd
      hS₂ hout hin Q hQ hQfig z.1 z.2.1 z.2.2.1 z.2.2.2 hz)
    (fun q hq => h.exists_strand_of_ribbon hg hginj hgerm P hP hfig R K fr hKO hcore hd hS₁ hS₂
      hout hin Q hQ hQfig q hq)
    (h.coupons_insert hg hginj hgerm P hP hfig R K hd box harrow hS₃ hS₄ hout hin Q hQ hQfig)

end IsSurgeryTrade

end DGGPR.Spanning

end
