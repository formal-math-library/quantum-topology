/-
The halves of a flat reading picture the pieces of a separating cut.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CollarTwins
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumHalves

/-!
# The lift of the two halves of a separating cut

A flat reading of a graph cut along a separating sphere splits into a far and a near half, each
closed by a coupon.  Through the readings of the pieces they picture the graphs of the pieces with
their coupons pushed into the collars.

## Main results

* `DGGPR.SphereSum.IsSumFigureCut.isPicturedAlong_farHalf`
* `DGGPR.SphereSum.IsSumFigureCut.isPicturedAlong_nearHalf`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB
open DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour collarShell)
open Canon.Skein (RibbonPicture flatCoupon)
open RibbonSkein.OtherBridge (labelArrow frame3)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier} {TX : InManifold C M.orientation}
  {T₁ T₁' : InManifold C N₁.orientation} {T₂ T₂' : InManifold C N₂.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ u' : rowObj row ⟶ 𝟙_ C}
  {v₀ v' : 𝟙_ C ⟶ rowObj row} {w k : ℝ → ℝ} {b : E3 → E3} {FX : E3 → M.carrier}
  {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G H K : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}
  {f : CouponColour C row []} {g : CouponColour C [] row}

section Collar

variable (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u₀)
  (cupFigure row hrow v₀))
include h

private theorem isCollarPair : IsCollarPair φ₁ φ₂ e₁ e₂ T₁.strands T₂.strands
    (capFigure row hrow u₀) (cupFigure row hrow v₀) where
  smooth₁ v := (h.chart₁.1 v).mdifferentiableAt (by simp)
  smooth₂ v := (h.chart₂.1 v).mdifferentiableAt (by simp)
  injective₁ := h.cut.injective₁
  injective₂ := h.cut.injective₂
  exterior₁ v hv := (h.cut.exterior₁.isLocalDiffeomorphAt _ (by
    rintro ⟨y, hy, e'⟩
    exact (mem_closedBall_zero_iff.1 (h.cut.injective₁ e' ▸ hy)).not_gt hv.1)).mdifferentiableAt
      (by simp)
  exterior₂ v hv := (h.cut.exterior₂.isLocalDiffeomorphAt _ (by
    rintro ⟨y, hy, e'⟩
    exact (mem_closedBall_zero_iff.1 (h.cut.injective₂ e' ▸ hy)).not_gt hv.1)).mdifferentiableAt
      (by simp)
  turn := h.cut.turn
  ball₁ := congrArg Prod.fst h.ball₁
  ball₂ := congrArg Prod.fst h.ball₂

/-- Two points of the exteriors with one image are the two readings of a point of the collar. -/
private theorem exists_collar {p : N₁.carrier} (hp : p ∉ φ₁ '' closedBall 0 1) {q : N₂.carrier}
    (hq : q ∉ φ₂ '' closedBall 0 1) (he : e₁ p = e₂ q) :
    ∃ v ∈ collarShell, p = φ₁ v ∧ q = φ₂ (Canon.sphereTurn v) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := h.cut.overlap ⟨mem_image_of_mem e₁ hp, q, hq, he.symm⟩
  have hv₁ : φ₁ v ∉ φ₁ '' closedBall 0 1 := by
    rintro ⟨y, hy, e'⟩
    exact (mem_closedBall_zero_iff.1 (h.cut.injective₁ e' ▸ hy)).not_gt hv.1
  have hv₂ : φ₂ (Canon.sphereTurn v) ∉ φ₂ '' closedBall 0 1 := by
    rintro ⟨y, hy, e'⟩
    exact (mem_closedBall_zero_iff.1 (h.cut.injective₂ e' ▸ hy)).not_gt
      (Canon.sphereTurn_mem_collarShell hv).1
  exact ⟨v, hv, (h.cut.injOn₁ hv₁ hp hv').symm,
    h.cut.injOn₂ hq hv₂ (he.symm.trans (hv'.symm.trans (h.cut.turn v hv)))⟩

end Collar

section Square

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The square with the lower left corner `(-1/2, a, 0)` and height `r` lies below the middle,
and the box carries it to the radii between those of its two bases. -/
private theorem square_mem (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k) {a r : ℝ}
    (ha : -5 ≤ a) (hr : 0 ≤ r) (har : a + r ≤ -(1 / 2)) (q : unitSquare) :
    flatCoupon !₂[-(1 / 2), a, 0] 1 r q ∈ closedBall (0 : E3) 10 ∧
      ‖sumBox w k (flatCoupon !₂[-(1 / 2), a, 0] 1 r q)‖ ∈
        Icc (11 / 5 * -k (a + r)) (11 / 5 * -k a) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  set x := -(1 / 2 : ℝ) + (q : ℝ × ℝ).1
  set y := a + r * (q : ℝ × ℝ).2 with hy
  have hpt : flatCoupon !₂[-(1 / 2), a, 0] 1 r q = (!₂[x, y, 0] : E3) := by
    ext i
    fin_cases i <;> simp [flatCoupon, x, y]
  have hx : |x| ≤ 1 / 2 := abs_le.2 ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  have hy1 : a ≤ y := by nlinarith
  have hy2 : y ≤ a + r := by nlinarith
  rw [hpt, norm_sumBox_radial hw hk hx (hy2.trans har)]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    simp [Fin.sum_univ_three]
    nlinarith
  · linarith [hk.strictMono.monotone hy2]
  · linarith [hk.strictMono.monotone hy1]

end Square

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Points of strands with one image have images with one direction. -/
private theorem dir_eq {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] {e : N → M.carrier}
    {z : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} {x : M.carrier} {a n : E3}
    {col : C} (he : pushStrand e z = ⟨x, a, n, col⟩) : dmap e z.1 z.2.1 = a :=
  congrArg (fun z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
    (z.2.1 : E3)) he

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Points of strands with one image have one colour. -/
private theorem colour_eq {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] {e : N → M.carrier}
    {z : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} {x : M.carrier} {a n : E3}
    {col : C} (he : pushStrand e z = ⟨x, a, n, col⟩) : z.2.2.2 = col :=
  congrArg (fun z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
    z.2.2.2) he

/-- The coupons pictured through a map are one family, matched one way and the other. -/
private theorem coupons_eq_of_match {N : BordismB.ClosedOrientedManifold 3}
    {T : InManifold C N.orientation}
    {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3} {F : E3 → N.carrier}
    (hto : ∀ z ∈ T.coupons, ∃ c, z.2 = labelArrow (S.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => F (S.1.coupon c q)) z.1)
    (hfrom : ∀ c, ∃ z ∈ T.coupons, z.2 = labelArrow (S.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => F (S.1.coupon c q)) z.1) :
    T.coupons = {z | ∃ c, z.2 = labelArrow (S.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => F (S.1.coupon c q)) z.1} := by
  refine Subset.antisymm hto fun z ⟨c, hl, hs⟩ => ?_
  obtain ⟨z₀, hz₀, hl₀, hs₀⟩ := hfrom c
  exact T.mem_coupons_of_isSameCoupon (w := z₀.1) (f := z.2) (by rw [hl, ← hl₀]; exact hz₀)
    (hs₀.symm.trans hs)

/-- **The far half pictures the first piece.** -/
theorem IsSumFigureCut.isPicturedAlong_farHalf
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u₀)
      (cupFigure row hrow v₀))
    (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) (hH : IsFarHalf b G H row f)
    (hf : labelArrow (⟨row, [], f⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk u')
    (hs : T₁'.strands = {z ∈ T₁.strands | z.1 ∉ φ₁ '' ball 0 (99 / 50)})
    (hc : T₁'.coupons = {z ∈ T₁.coupons | ∀ q, z.1 q ∉ φ₁ '' closedBall 0 4} ∪
      {z | z.2 = Arrow.mk u' ∧ IsSameCoupon (fun q : unitSquare => φ₁ (sumBox w k
        (flatCoupon !₂[-(1 / 2), -(9 / 10), 0] 1 (1 / 5) q))) z.1}) :
    IsPicturedAlong F₁ H T₁' := by
  have himage : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons, d.framed.proj ∈ G.1.image :=
    fun d hd => RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, hd, rfl⟩
  have hval : ∀ u ∈ G.1.image, 1 < ‖b u‖ → ∀ p ∉ φ₁ '' closedBall 0 1, e₁ p = FX u → F₁ u = p :=
    fun u hu h1 p hp he =>
      h.cut.injOn₁ (hG.exterior₁ u hu h1).1 hp
        ((hG.exterior₁ u hu h1).2.1.self_of_nhds.symm.trans he.symm)
  -- a point of the first exterior seen from the inside is one of the collar
  have hnear : ∀ u ∈ G.1.image, ‖b u‖ ≤ 1 → ∀ p ∉ φ₁ '' closedBall 0 1, e₁ p = FX u →
      p = φ₁ (b u) := by
    intro u hu h1 p hp he
    obtain ⟨hB, heq, -, hcl⟩ := hG.exterior₂ u hu (h1.trans_lt (by norm_num))
    obtain ⟨v, hv, rfl, hv₂⟩ := exists_collar h hp hB (he.trans heq.self_of_nhds)
    rw [hcl _ (Canon.sphereTurn_mem_collarShell hv) hv₂, Canon.sphereTurn_sphereTurn]
  refine isPicturedAlong_of_lift (oM := M.orientation) (FX := FX)
    (A := (φ₁ '' closedBall 0 1)ᶜ) h.cut.injOn₁
    (fun p hp => h.cut.exterior₁.isLocalDiffeomorphAt p hp)
    (fun p hp => h.cut.exterior₁.positive p hp) (fun d hd => ?_) (fun z hz => ?_) (fun d hd => ?_)
    (coupons_eq_of_match (fun z hz => ?_) fun c => ?_)
  · obtain ⟨hdG, hn⟩ := hH.ribbons.subset hd
    obtain ⟨h1, h2, h3, -⟩ := hG.exterior₁ _ (himage d hdG) (lt_of_lt_of_le (by norm_num) hn)
    exact ⟨h1, h2.symm, h3, hG.mdifferentiableAt _ (himage d hdG)⟩
  · obtain ⟨hzT, hzk⟩ := hs.subset hz
    have hzB : z.1 ∉ φ₁ '' closedBall 0 1 := fun hm =>
      hzk (image_mono (closedBall_subset_ball (by norm_num)) hm)
    obtain ⟨i, t, ht, r, hr, h1, h2, h3, h4⟩ :=
      hG.pictured.exists_strand _ (h.strands.ge (.inl (mem_image_of_mem _ ⟨hzT, hzB⟩)))
    have hd : (G.1.band i t, (⟨G.1.curve i t, r • G.1.velocity i t⟩ : TangentBundle (𝓡 3) E3),
        G.1.strandColour i) ∈ (RibbonPicture.ofGraph G.1).ribbons := ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨hzB, _, hH.ribbons.ge ⟨hd, ?_⟩, h1, h2, h3, h4⟩
    show 99 / 50 ≤ ‖b (G.1.curve i t)‖
    by_contra! hlt
    refine hzk ⟨_, mem_ball_zero_iff.2 hlt, Eq.symm ?_⟩
    rcases le_or_gt ‖b (G.1.curve i t)‖ 1 with hle | hgt
    · exact hnear _ (himage _ hd) hle _ hzB h1
    · rw [← hval _ (himage _ hd) hgt _ hzB h1]
      exact (hG.chart₁ _ (mem_ball_zero_iff.2 (hlt.trans (by norm_num)))).self_of_nhds
  · obtain ⟨hdG, hn⟩ := hH.ribbons.subset hd
    have hgt : 1 < ‖b d.framed.proj‖ := lt_of_lt_of_le (by norm_num) hn
    have hu := himage d hdG
    obtain ⟨hB, heq, -, hcl⟩ := hG.exterior₁ _ hu hgt
    have hkept : ∀ z ∈ T₁.strands, z.1 = F₁ d.framed.proj → z ∈ T₁'.strands := by
      refine fun z hz he => hs.ge ⟨hz, ?_⟩
      rintro ⟨v, hv, e'⟩
      have hv' := mem_ball_zero_iff.1 hv
      rw [hcl v (mem_closedBall_zero_iff.2 (by linarith)) (he.symm.trans e'.symm)] at hn
      linarith
    obtain ⟨i, t, ht, r, hr, rfl⟩ := hdG
    obtain ⟨n, hn'⟩ := hG.pictured.strand_mem i t ht r hr
    rcases h.strands.subset hn' with ⟨z, ⟨hzT, hzB⟩, he⟩ | ⟨z, ⟨hzT, hzB⟩, he⟩
    · have he1 : e₁ z.1 = FX (G.1.curve i t) := congrArg Sigma.fst he
      exact ⟨z, hkept z hzT (hval _ hu hgt _ hzB he1).symm, he1,
        dir_eq he,
        colour_eq he⟩
    · have he1 : e₂ z.1 = FX (G.1.curve i t) := congrArg Sigma.fst he
      obtain ⟨v, hv, hv₁, hv₂⟩ :=
        exists_collar h hB hzB (heq.self_of_nhds.symm.trans he1.symm)
      obtain ⟨-, z', hz', hz'v, hk1, hk2, hk3⟩ :=
        (isCollarPair h).exists_twin₂ hzT (Canon.sphereTurn_mem_collarShell hv) hv₂
      rw [Canon.sphereTurn_sphereTurn] at hz'v
      exact ⟨z', hkept z' hz' (hz'v.trans hv₁.symm), hk1.trans he1, hk2.trans
        (dir_eq he), hk3.trans
        (colour_eq he)⟩
  · rcases hc.subset hz with ⟨hzT, hout⟩ | ⟨hl, hsame⟩
    · have hout1 : ∀ q, z.1 q ∉ φ₁ '' closedBall 0 1 := fun q hm =>
        hout q (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
      obtain ⟨c₀, hl, ρ, hρ, hb⟩ := hG.pictured.coupons_eq.subset
        (h.coupons.ge (show (e₁ ∘ z.1, z.2) ∈ _ from
          .inl ⟨z, hzT, hout1, rfl, IsSameCoupon.refl _⟩))
      have hu : ∀ q, G.1.coupon c₀ (ρ q : ℝ × ℝ) ∈ G.1.image := fun q =>
        .inr (mem_iUnion.2 ⟨c₀, _, mem_Icc_of_unitSquare _, rfl⟩)
      have hfar : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 99 / 25 < ‖b (G.1.coupon c₀ q)‖ := by
        refine (hG.coupons c₀).resolve_left fun hn => ?_
        obtain ⟨q⟩ : Nonempty unitSquare := ⟨⟨(0, 0), by simp [unitSquare]⟩⟩
        have hlt := hn _ (mem_Icc_of_unitSquare (ρ q))
        refine hout q ⟨b (G.1.coupon c₀ (ρ q : ℝ × ℝ)),
          mem_closedBall_zero_iff.2 (by linarith), Eq.symm ?_⟩
        rcases le_or_gt ‖b (G.1.coupon c₀ (ρ q : ℝ × ℝ))‖ 1 with hle | hgt
        · exact hnear _ (hu q) hle _ (hout1 q) (hρ q)
        · rw [← hval _ (hu q) hgt _ (hout1 q) (hρ q)]
          exact (hG.chart₁ _ (mem_ball_zero_iff.2 (by linarith))).self_of_nhds
      obtain ⟨c, hc'⟩ := hH.coupons.ge (.inl ⟨⟨c₀, rfl⟩, fun p => hfar p.1 p.2⟩)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
      refine ⟨c, by rw [h2]; exact hl, ρ, fun q => ?_, hb⟩
      show z.1 q = F₁ (H.1.coupon c (ρ q : ℝ × ℝ))
      rw [show H.1.coupon c (ρ q : ℝ × ℝ) = G.1.coupon c₀ (ρ q : ℝ × ℝ) from
        congrFun h1 ⟨_, mem_Icc_of_unitSquare (ρ q)⟩]
      exact (hval _ (hu q) (lt_trans (by norm_num) (hfar _ (mem_Icc_of_unitSquare _))) _
        (hout1 q) (hρ q)).symm
    · obtain ⟨c, hc'⟩ := hH.coupons.ge (.inr rfl)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
      refine ⟨c, by rw [hl, h2, hf], ?_⟩
      convert hsame using 1
      funext q
      obtain ⟨h10, hn⟩ := square_mem hw hk (a := -(9 / 10)) (r := 1 / 5) (by norm_num)
        (by norm_num) (by norm_num) q
      rw [hk.nearCoupon.1] at hn
      rw [show H.1.coupon c q = flatCoupon _ _ _ q from congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩,
        (hG.chart₁ _ (by
          rw [hG.coordinates h10, mem_ball_zero_iff]
          linarith [hn.2])).self_of_nhds]
      simp only [hG.coordinates h10]
  · rcases hH.coupons.subset ⟨c, rfl⟩ with ⟨⟨c₀, hc₀⟩, hfar⟩ | hsq
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hc₀
      have hq : ∀ q : unitSquare, H.1.coupon c q = G.1.coupon c₀ q := fun q =>
        (congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩).symm
      have hu : ∀ q : unitSquare, G.1.coupon c₀ q ∈ G.1.image := fun q =>
        .inr (mem_iUnion.2 ⟨c₀, _, mem_Icc_of_unitSquare _, rfl⟩)
      have hgt : ∀ q : unitSquare, 99 / 25 < ‖b (G.1.coupon c₀ q)‖ := fun q =>
        hq q ▸ hfar ⟨_, mem_Icc_of_unitSquare q⟩
      rcases h.coupons.subset (hG.pictured.coupons_eq.ge
        (show ((fun q : unitSquare => FX (G.1.coupon c₀ q)), labelArrow (G.1.label c₀)) ∈ _ from
          ⟨c₀, rfl, IsSameCoupon.refl _⟩)) with ⟨z, hz, hout, hl, ρ, hρ, hb⟩ |
            ⟨z, hz, hout, -, ρ, hρ, -⟩
      · refine ⟨z, hc.ge (.inl ⟨hz, fun q hm => ?_⟩), by rw [← h2]; exact hl.symm,
          IsSameCoupon.symm ⟨ρ, fun q => ?_, hb⟩⟩
        · obtain ⟨v, hv, hvq⟩ := hm
          refine h.collar₁ z hz q ⟨v, ⟨hv, fun hball => hout q ⟨v, ?_, hvq⟩⟩, hvq⟩
          exact ball_subset_closedBall hball
        · show F₁ (H.1.coupon c q) = z.1 (ρ q)
          rw [hq q]
          exact hval _ (hu q) (lt_trans (by norm_num) (hgt q)) _ (hout _) (hρ q).symm
      · obtain ⟨q⟩ : Nonempty unitSquare := ⟨⟨(0, 0), by simp [unitSquare]⟩⟩
        obtain ⟨hB, heq, -, -⟩ := hG.exterior₁ _ (hu q) (lt_trans (by norm_num) (hgt q))
        obtain ⟨v, hv, -, hv₂⟩ :=
          exists_collar h hB (hout (ρ q)) (heq.self_of_nhds.symm.trans (hρ q))
        obtain ⟨hv1, hv4⟩ := Canon.sphereTurn_mem_collarShell hv
        exact (h.collar₂ z hz (ρ q) ⟨_, ⟨mem_closedBall_zero_iff.2 hv4.le,
          fun hball => (mem_ball_zero_iff.1 hball).not_gt hv1⟩, hv₂.symm⟩).elim
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hsq
      refine ⟨(_, Arrow.mk u'), hc.ge (.inr ⟨rfl, IsSameCoupon.refl _⟩), by rw [h2, hf], ?_⟩
      convert IsSameCoupon.refl _ using 1
      funext q
      obtain ⟨h10, hn⟩ := square_mem hw hk (a := -(9 / 10)) (r := 1 / 5) (by norm_num)
        (by norm_num) (by norm_num) q
      rw [hk.nearCoupon.1] at hn
      rw [show H.1.coupon c q = flatCoupon _ _ _ q from congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩,
        (hG.chart₁ _ (by
          rw [hG.coordinates h10, mem_ball_zero_iff]
          linarith [hn.2])).self_of_nhds]
      simp only [hG.coordinates h10]

/-- **The near half pictures the second piece.** -/
theorem IsSumFigureCut.isPicturedAlong_nearHalf
    (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u₀)
      (cupFigure row hrow v₀))
    (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) (hK : IsNearHalf b G K row g)
    (hg : labelArrow (⟨[], row, g⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk v')
    (hs : T₂'.strands = {z ∈ T₂.strands | z.1 ∉ φ₂ '' ball 0 (100 / 77)})
    (hc : T₂'.coupons = {z ∈ T₂.coupons | ∀ q, z.1 q ∉ φ₂ '' closedBall 0 4} ∪
      {z | z.2 = Arrow.mk v' ∧ IsSameCoupon (fun q : unitSquare => φ₂ (Canon.sphereTurn (sumBox w k
        (flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) q)))) z.1}) :
    IsPicturedAlong F₂ K T₂' := by
  have himage : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons, d.framed.proj ∈ G.1.image :=
    fun d hd => RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, hd, rfl⟩
  have hval : ∀ u ∈ G.1.image, ‖b u‖ < 4 → ∀ p ∉ φ₂ '' closedBall 0 1, e₂ p = FX u → F₂ u = p :=
    fun u hu h1 p hp he =>
      h.cut.injOn₂ (hG.exterior₂ u hu h1).1 hp
        ((hG.exterior₂ u hu h1).2.1.self_of_nhds.symm.trans he.symm)
  -- a point of the second exterior is seen inside the ball of radius four
  have hnear : ∀ u ∈ G.1.image, ∀ p ∉ φ₂ '' closedBall 0 1, e₂ p = FX u → ‖b u‖ < 4 := by
    intro u hu p hp he
    by_contra! h4
    obtain ⟨hB, heq, -, hcl⟩ := hG.exterior₁ u hu (lt_of_lt_of_le (by norm_num) h4)
    obtain ⟨v, hv, hv₁, -⟩ := exists_collar h hB hp (heq.self_of_nhds.symm.trans he.symm)
    rw [hcl v (mem_closedBall_zero_iff.2 hv.2.le) hv₁] at h4
    linarith [hv.2]
  refine isPicturedAlong_of_lift (oM := M.orientation) (FX := FX)
    (A := (φ₂ '' closedBall 0 1)ᶜ) h.cut.injOn₂
    (fun p hp => h.cut.exterior₂.isLocalDiffeomorphAt p hp)
    (fun p hp => h.cut.exterior₂.positive p hp) (fun d hd => ?_) (fun z hz => ?_) (fun d hd => ?_)
    (coupons_eq_of_match (fun z hz => ?_) fun c => ?_)
  · obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
    obtain ⟨h1, h2, h3, -⟩ := hG.exterior₂ _ (himage d hdG) (hn.trans_lt (by norm_num))
    exact ⟨h1, h2.symm, h3, hG.mdifferentiableAt _ (himage d hdG)⟩
  · obtain ⟨hzT, hzk⟩ := hs.subset hz
    have hzB : z.1 ∉ φ₂ '' closedBall 0 1 := fun hm =>
      hzk (image_mono (closedBall_subset_ball (by norm_num)) hm)
    obtain ⟨i, t, ht, r, hr, h1, h2, h3, h4⟩ :=
      hG.pictured.exists_strand _ (h.strands.ge (.inr (mem_image_of_mem _ ⟨hzT, hzB⟩)))
    have hd : (G.1.band i t, (⟨G.1.curve i t, r • G.1.velocity i t⟩ : TangentBundle (𝓡 3) E3),
        G.1.strandColour i) ∈ (RibbonPicture.ofGraph G.1).ribbons := ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨hzB, _, hK.ribbons.ge ⟨hd, ?_⟩, h1, h2, h3, h4⟩
    show ‖b (G.1.curve i t)‖ ≤ 77 / 25
    by_contra! hgt
    refine hzk ⟨Canon.sphereTurn (b (G.1.curve i t)), mem_ball_zero_iff.2 ?_, Eq.symm ?_⟩
    · rw [Canon.norm_sphereTurn, div_lt_iff₀ (by linarith)]
      linarith
    · rw [← hval _ (himage _ hd) (hnear _ (himage _ hd) _ hzB h1) _ hzB h1]
      exact (hG.chart₂ _ (lt_trans (by norm_num) hgt)).self_of_nhds
  · obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
    have hlt : ‖b d.framed.proj‖ < 4 := hn.trans_lt (by norm_num)
    have hu := himage d hdG
    obtain ⟨hB, heq, -, hcl⟩ := hG.exterior₂ _ hu hlt
    have hkept : ∀ z ∈ T₂.strands, z.1 = F₂ d.framed.proj → z ∈ T₂'.strands := by
      refine fun z hz he => hs.ge ⟨hz, ?_⟩
      rintro ⟨v, hv, e'⟩
      have hv' := mem_ball_zero_iff.1 hv
      have hv1 : 1 < ‖v‖ := not_le.1 fun hle =>
        hB ⟨v, mem_closedBall_zero_iff.2 hle, e'.trans he⟩
      rw [hcl v ⟨hv1, by linarith⟩ (he.symm.trans e'.symm), Canon.norm_sphereTurn,
        div_le_iff₀ (by linarith)] at hn
      linarith
    obtain ⟨i, t, ht, r, hr, rfl⟩ := hdG
    obtain ⟨n, hn'⟩ := hG.pictured.strand_mem i t ht r hr
    rcases h.strands.subset hn' with ⟨z, ⟨hzT, hzB⟩, he⟩ | ⟨z, ⟨hzT, hzB⟩, he⟩
    · have he1 : e₁ z.1 = FX (G.1.curve i t) := congrArg Sigma.fst he
      obtain ⟨v, hv, hv₁, hv₂⟩ := exists_collar h hzB hB (he1.trans heq.self_of_nhds)
      obtain ⟨-, z', hz', hz'v, hk1, hk2, hk3⟩ := (isCollarPair h).exists_twin₁ hzT hv hv₁
      exact ⟨z', hkept z' hz' (hz'v.trans hv₂.symm), hk1.trans he1, hk2.trans
        (dir_eq he), hk3.trans
        (colour_eq he)⟩
    · have he1 : e₂ z.1 = FX (G.1.curve i t) := congrArg Sigma.fst he
      exact ⟨z, hkept z hzT (hval _ hu hlt _ hzB he1).symm, he1,
        dir_eq he,
        colour_eq he⟩
  · rcases hc.subset hz with ⟨hzT, hout⟩ | ⟨hl, hsame⟩
    · have hout1 : ∀ q, z.1 q ∉ φ₂ '' closedBall 0 1 := fun q hm =>
        hout q (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
      obtain ⟨c₀, hl, ρ, hρ, hb⟩ := hG.pictured.coupons_eq.subset
        (h.coupons.ge (show (e₂ ∘ z.1, z.2) ∈ _ from
          .inr ⟨z, hzT, hout1, rfl, IsSameCoupon.refl _⟩))
      have hu : ∀ q, G.1.coupon c₀ (ρ q : ℝ × ℝ) ∈ G.1.image := fun q =>
        .inr (mem_iUnion.2 ⟨c₀, _, mem_Icc_of_unitSquare _, rfl⟩)
      have hn : ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ‖b (G.1.coupon c₀ q)‖ < 11 / 10 := by
        refine (hG.coupons c₀).resolve_right fun hf' => ?_
        obtain ⟨q⟩ : Nonempty unitSquare := ⟨⟨(0, 0), by simp [unitSquare]⟩⟩
        have hgt := hf' _ (mem_Icc_of_unitSquare (ρ q))
        have hlt := hnear _ (hu q) _ (hout1 q) (hρ q)
        refine hout q ⟨Canon.sphereTurn (b (G.1.coupon c₀ (ρ q : ℝ × ℝ))),
          mem_closedBall_zero_iff.2 ?_, Eq.symm ?_⟩
        · rw [Canon.norm_sphereTurn, div_le_iff₀ (by linarith)]
          linarith
        · rw [← hval _ (hu q) hlt _ (hout1 q) (hρ q)]
          exact (hG.chart₂ _ (lt_trans (by norm_num) hgt)).self_of_nhds
      obtain ⟨c, hc'⟩ := hK.coupons.ge (.inl ⟨⟨c₀, rfl⟩, fun p => hn p.1 p.2⟩)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
      refine ⟨c, by rw [h2]; exact hl, ρ, fun q => ?_, hb⟩
      show z.1 q = F₂ (K.1.coupon c (ρ q : ℝ × ℝ))
      rw [show K.1.coupon c (ρ q : ℝ × ℝ) = G.1.coupon c₀ (ρ q : ℝ × ℝ) from
        congrFun h1 ⟨_, mem_Icc_of_unitSquare (ρ q)⟩]
      exact (hval _ (hu q) ((hn _ (mem_Icc_of_unitSquare _)).trans (by norm_num)) _
        (hout1 q) (hρ q)).symm
    · obtain ⟨c, hc'⟩ := hK.coupons.ge (.inr rfl)
      obtain ⟨h1, h2⟩ := Prod.mk.inj hc'
      refine ⟨c, by rw [hl, h2, hg], ?_⟩
      convert hsame using 1
      funext q
      obtain ⟨h10, hn⟩ := square_mem hw hk (a := -(16 / 5)) (r := 2 / 5) (by norm_num)
        (by norm_num) (by norm_num) q
      rw [show -(16 / 5 : ℝ) + 2 / 5 = -(14 / 5) by norm_num, hk.farCoupon.2] at hn
      rw [show K.1.coupon c q = flatCoupon _ _ _ q from congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩,
        (hG.chart₂ _ (by rw [hG.coordinates h10]; linarith [hn.1])).self_of_nhds]
      simp only [hG.coordinates h10]
  · rcases hK.coupons.subset ⟨c, rfl⟩ with ⟨⟨c₀, hc₀⟩, hnr⟩ | hsq
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hc₀
      have hq : ∀ q : unitSquare, K.1.coupon c q = G.1.coupon c₀ q := fun q =>
        (congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩).symm
      have hu : ∀ q : unitSquare, G.1.coupon c₀ q ∈ G.1.image := fun q =>
        .inr (mem_iUnion.2 ⟨c₀, _, mem_Icc_of_unitSquare _, rfl⟩)
      have hlt : ∀ q : unitSquare, ‖b (G.1.coupon c₀ q)‖ < 4 := fun q =>
        (show ‖b (G.1.coupon c₀ q)‖ < 11 / 10 from
          (congrArg (fun x => ‖b x‖ < 11 / 10) (hq q)).mp (hnr ⟨_, mem_Icc_of_unitSquare q⟩)).trans
            (by norm_num)
      rcases h.coupons.subset (hG.pictured.coupons_eq.ge
        (show ((fun q : unitSquare => FX (G.1.coupon c₀ q)), labelArrow (G.1.label c₀)) ∈ _ from
          ⟨c₀, rfl, IsSameCoupon.refl _⟩)) with ⟨z, hz, hout, -, ρ, hρ, -⟩ |
            ⟨z, hz, hout, hl, ρ, hρ, hb⟩
      · obtain ⟨q⟩ : Nonempty unitSquare := ⟨⟨(0, 0), by simp [unitSquare]⟩⟩
        obtain ⟨hB, heq, -, -⟩ := hG.exterior₂ _ (hu q) (hlt q)
        obtain ⟨v, hv, hv₁, -⟩ :=
          exists_collar h (hout (ρ q)) hB ((hρ q).symm.trans heq.self_of_nhds)
        exact (h.collar₁ z hz (ρ q) ⟨v, ⟨mem_closedBall_zero_iff.2 hv.2.le,
          fun hball => (mem_ball_zero_iff.1 hball).not_gt hv.1⟩, hv₁.symm⟩).elim
      · refine ⟨z, hc.ge (.inl ⟨hz, fun q hm => ?_⟩), by rw [← h2]; exact hl.symm,
          IsSameCoupon.symm ⟨ρ, fun q => ?_, hb⟩⟩
        · obtain ⟨v, hv, hvq⟩ := hm
          refine h.collar₂ z hz q ⟨v, ⟨hv, fun hball => hout q ⟨v, ?_, hvq⟩⟩, hvq⟩
          exact ball_subset_closedBall hball
        · show F₂ (K.1.coupon c q) = z.1 (ρ q)
          rw [hq q]
          exact hval _ (hu q) (hlt q) _ (hout _) (hρ q).symm
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hsq
      refine ⟨(_, Arrow.mk v'), hc.ge (.inr ⟨rfl, IsSameCoupon.refl _⟩), by rw [h2, hg], ?_⟩
      convert IsSameCoupon.refl _ using 1
      funext q
      obtain ⟨h10, hn⟩ := square_mem hw hk (a := -(16 / 5)) (r := 2 / 5) (by norm_num)
        (by norm_num) (by norm_num) q
      rw [show -(16 / 5 : ℝ) + 2 / 5 = -(14 / 5) by norm_num, hk.farCoupon.2] at hn
      rw [show K.1.coupon c q = flatCoupon _ _ _ q from congrFun h1 ⟨_, mem_Icc_of_unitSquare q⟩,
        (hG.chart₂ _ (by rw [hG.coordinates h10]; linarith [hn.1])).self_of_nhds]
      simp only [hG.coordinates h10]

end DGGPR.SphereSum

end
