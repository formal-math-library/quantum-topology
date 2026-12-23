/-
The halves of a flat reading exist.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumHalves
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.StraightPair
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue

/-!
# The halves of a flat reading exist

A flat reading and two coupons joined straight show the same near a depth of the lanes, so the one
outside that depth and the other inside make a closed graph.  Cutting between the depths of the
square and of the first lanes gives the far half; cutting between those of the last lanes and of
the square gives the near half.

## Main results

* `DGGPR.SphereSum.IsFlatPicture.exists_farHalf`
* `DGGPR.SphereSum.IsFlatPicture.exists_nearHalf`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB
open DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open Canon.Skein (RibbonPicture RibbonPoint flatCoupon exists_straightPair)
open Canon.Skein.RibbonLevel (lineRibbons lineFraming)
open Canon.Skein.RibbonExamples (framedPoint)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier}
  {φ₂ : E3 → N₂.carrier} {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : InManifold C M.orientation} {row : List (C × Bool)} {w k : ℝ → ℝ} {b : E3 → E3}
  {FX : E3 → M.carrier} {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- The place on the middle line of the lane `j`. -/
private def lanePlace (row : List (C × Bool)) (j : Fin row.length) : ℝ :=
  legPlace row.length j - 1 / 2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem abs_lanePlace (j : Fin row.length) : |lanePlace row j| ≤ 1 / 2 := by
  have h0 : 0 ≤ legPlace row.length j := by unfold legPlace; positivity
  have h1 : legPlace row.length j ≤ 1 := by
    unfold legPlace
    rw [div_le_one (by positivity)]
    have : ((j : ℕ) : ℝ) + 1 ≤ row.length := by exact_mod_cast j.2
    linarith
  exact abs_le.2 ⟨by unfold lanePlace; linarith, by unfold lanePlace; linarith⟩

/-- A point of the middle plane down to the depth five is as far as its depth says. -/
private theorem norm_b (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {x y : ℝ} (hx : |x| ≤ 1 / 2)
    (hy : y ∈ Icc (-5 : ℝ) (-(1 / 2))) : ‖b !₂[x, y, 0]‖ = 11 / 5 * -k y := by
  rw [hG.coordinates (mem_closedBall_zero_iff.2 ?_), norm_sumBox_radial hw hk hx hy.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_three]
  nlinarith [sq_abs x, abs_nonneg x, hy.1, hy.2]

/-- At the depths of the lanes the ribbons are exactly the lanes. -/
private theorem mem_ribbons_iff
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {d : RibbonPoint C (𝓡 3) E3}
    (hd : ‖b d.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25)) :
    d ∈ (RibbonPicture.ofGraph G.1).ribbons ↔
      d ∈ lineRibbons row (lanePlace row) (Icc (-5) (-(1 / 2))) := by
  constructor
  · intro hmem
    obtain ⟨j, y, c, hy, hc, hp, hf, hv, hcol⟩ := hG.lane d hmem hd
    have hdir : d.direction.proj = d.framed.proj := by
      obtain ⟨e, t, ht, r, hr, rfl⟩ := hmem
      rfl
    refine ⟨j, y, hy, c, hc, ?_⟩
    obtain ⟨⟨p, v⟩, ⟨p', v'⟩, col⟩ := d
    simp only at hp hf hv hcol hdir
    subst hp hdir hf hcol
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show (⟨_, v'⟩ : TangentBundle (𝓡 3) E3) = _
    have hv' : v' = ((bif (row.get j).2 then c else -c) • EuclideanSpace.single 1 1 : E3) := by
      rw [hv, Canon.Skein.rowSign]
      change @Eq E3 _ _
      ext i
      generalize (row.get j).2 = u
      fin_cases i <;> cases u <;> simp
    rw [hv']
    rfl
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    obtain ⟨d₀, hd₀, hp₀⟩ := hG.covered j y hy
    have hn : ‖b d₀.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25) := by
      rw [show d₀.framed.proj = _ from hp₀]
      exact hd
    obtain ⟨j', y', c, hy', hc, hp, hf, hv, hcol⟩ := hG.lane d₀ hd₀ hn
    have e := hp₀.symm.trans hp
    have e0 := congrArg (fun z : E3 => z 0) e
    have e1 := congrArg (fun z : E3 => z 1) e
    simp at e0 e1
    obtain rfl : j = j' := (strictMono_legPlace row.length).injective (by linarith)
    subst e1
    obtain ⟨e', t, ht, ρ, hρ, rfl⟩ := hd₀
    refine ⟨e', t, ht, ρ * (r / c), mul_pos hρ (div_pos hr hc), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ hcol.symm)
    · exact Bundle.TotalSpace.ext hp₀.symm (heq_of_eq hf.symm)
    · refine Bundle.TotalSpace.ext hp₀.symm (heq_of_eq ?_)
      show ((bif (row.get j).2 then r else -r) • EuclideanSpace.single 1 1 : E3) = _
      rw [mul_comm, mul_smul]
      refine Eq.trans ?_ (congrArg (fun z : E3 => (r / c) • z) hv).symm
      rw [Canon.Skein.rowSign]
      ext i
      generalize (row.get j).2 = u
      fin_cases i <;> cases u <;> simp [hc.ne']

/-- The point of a line is as far as its depth says. -/
private theorem norm_of_mem_line (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {J : Set ℝ}
    (hJ : J ⊆ Icc (-5) (-(1 / 2))) {d : RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ lineRibbons row (lanePlace row) J) :
    ∃ j, ∃ y ∈ J, d.framed.proj = !₂[lanePlace row j, y, 0] ∧
      ‖b d.framed.proj‖ = 11 / 5 * -k y := by
  obtain ⟨j, y, hy, r, hr, rfl⟩ := hd
  exact ⟨j, y, hy, rfl, norm_b hw hk hG (abs_lanePlace j) (hJ hy)⟩

/-- Near a depth inside the interval `J` the graph and the lines over `J` show the same. -/
private theorem mem_ribbons_iff_line (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {lo hi : ℝ}
    (hlo : (-5 : ℝ) ≤ lo) (hhi : hi ≤ -(1 / 2)) {d : RibbonPoint C (𝓡 3) E3}
    (hd : ‖b d.framed.proj‖ ∈ Icc (11 / 5 * -k hi) (11 / 5 * -k lo))
    (hd' : ‖b d.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25)) :
    d ∈ (RibbonPicture.ofGraph G.1).ribbons ↔
      d ∈ lineRibbons row (lanePlace row) (Icc lo hi) := by
  rw [mem_ribbons_iff hG hd']
  constructor
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    change ‖b !₂[lanePlace row j, y, 0]‖ ∈ _ at hd
    rw [norm_b hw hk hG (abs_lanePlace j) hy] at hd
    exact ⟨j, y, ⟨hk.strictMono.le_iff_le.1 (by linarith [hd.2]),
      hk.strictMono.le_iff_le.1 (by linarith [hd.1])⟩, r, hr, rfl⟩
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    exact ⟨j, y, ⟨hlo.trans hy.1, hy.2.trans hhi⟩, r, hr, rfl⟩

/-- The flat coupon of full width between two depths is as far as these say. -/
private theorem norm_flatCoupon (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {a h : ℝ} (h0 : 0 ≤ h)
    (ha : (-5 : ℝ) ≤ a) (hah : a + h ≤ -(1 / 2)) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ‖b (flatCoupon !₂[-(1 / 2), a, 0] 1 h p)‖ ∈
      Icc (11 / 5 * -k (a + h)) (11 / 5 * -k a) := by
  obtain ⟨⟨p0, p1⟩, q0, q1⟩ := hp
  simp at p0 p1 q0 q1
  have e : flatCoupon !₂[-(1 / 2), a, 0] 1 h p = !₂[-(1 / 2) + p.1, a + h * p.2, 0] := by
    ext i
    fin_cases i <;> simp [flatCoupon]
  have hy : a + h * p.2 ∈ Icc a (a + h) := by constructor <;> nlinarith
  rw [e, norm_b hw hk hG (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨ha.trans hy.1, hy.2.trans hah⟩]
  constructor <;> linarith [hk.strictMono.monotone hy.1, hk.strictMono.monotone hy.2]

/-- The graph and the straight pair cut at the depth `y₀`: the closures of their inner parts meet
them only at the points of the lanes at that depth. -/
private theorem closure_subset (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {P : Set E3}
    {r y₀ : ℝ} (hy₀ : 11 / 5 * -k y₀ = r)
    (hP : ∀ u ∈ P, ‖b u‖ = r → ∃ j, ∃ y ∈ Icc (-5 : ℝ) (-(1 / 2)),
      u = !₂[lanePlace row j, y, 0]) :
    closure (P ∩ b ⁻¹' ball 0 r) ∩ P ⊆ b ⁻¹' ball 0 r ∪
      ↑(Finset.univ.image fun j => (!₂[lanePlace row j, y₀, 0] : E3)) := by
  rintro u ⟨hu, huP⟩
  have hle : ‖b u‖ ≤ r := closure_minimal
    (fun v hv => (mem_ball_zero_iff.1 hv.2).le)
    (isClosed_le (hG.injective.2.norm) continuous_const) hu
  rcases hle.lt_or_eq with h | h
  · exact .inl (mem_ball_zero_iff.2 h)
  obtain ⟨j, y, hy, rfl⟩ := hP u huP h
  rw [norm_b hw hk hG (abs_lanePlace j) hy] at h
  obtain rfl : y = y₀ := hk.strictMono.injective (by linarith)
  exact .inr (by simp)

private theorem not_mem_of_norm_ne (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {r y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (-5 : ℝ) (-(1 / 2))) (hr : 11 / 5 * -k y₀ = r) {u : E3} (hu : r < ‖b u‖) :
    u ∉ b ⁻¹' ball 0 r ∪ ↑(Finset.univ.image fun j => (!₂[lanePlace row j, y₀, 0] : E3)) := by
  rintro (h | h)
  · exact lt_irrefl r (hu.trans (mem_ball_zero_iff.1 h))
  · obtain ⟨j, rfl⟩ : ∃ j, (!₂[lanePlace row j, y₀, 0] : E3) = u := by simpa using h
    rw [norm_b hw hk hG (abs_lanePlace j) hy₀] at hu
    linarith

private theorem disjoint_cut (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {r y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (-5 : ℝ) (-(1 / 2))) (hr : 11 / 5 * -k y₀ = r) :
    Disjoint (↑(Finset.univ.image fun j => (!₂[lanePlace row j, y₀, 0] : E3)) : Set E3)
      (b ⁻¹' ball 0 r) := by
  refine Set.disjoint_left.2 fun u hu h => ?_
  obtain ⟨j, rfl⟩ : ∃ j, (!₂[lanePlace row j, y₀, 0] : E3) = u := by simpa using hu
  have := mem_ball_zero_iff.1 h
  rw [norm_b hw hk hG (abs_lanePlace j) hy₀] at this
  linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem lanePlace_eq (row : List (C × Bool)) :
    (fun j : Fin row.length => -(1 / 2 : ℝ) + 1 * (((j : ℕ) + 1 : ℝ) / (row.length + 1))) =
      lanePlace row := by
  funext j
  simp only [lanePlace, legPlace]
  ring

/-- A point of the graph at a depth of the lanes lies on one. -/
private theorem exists_lane (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {r : ℝ}
    (hr : r ∈ Icc (11 / 10 : ℝ) (99 / 25)) :
    ∀ u ∈ (RibbonPicture.ofGraph G.1).ribbonSet, ‖b u‖ = r →
      ∃ j, ∃ y ∈ Icc (-5 : ℝ) (-(1 / 2)), u = !₂[lanePlace row j, y, 0] := by
  rintro u ⟨d, hd, rfl⟩ h
  obtain ⟨j, y, c, hy, -, hp, -⟩ := hG.lane d hd (h.symm ▸ hr)
  exact ⟨j, y, hy, hp⟩

/-- **The far half.** The part of a flat reading not nearer than the square at the depth nine
tenths and that square are a closed graph. -/
theorem IsFlatPicture.exists_farHalf (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) (g : CouponColour C [] row)
    (f : CouponColour C row []) : ∃ H, IsFarHalf b G H row f := by
  classical
  obtain ⟨S, hSc, hSr⟩ := exists_straightPair (Coupon := CouponColour C) (s := row) g f
    (c := -(1 / 2)) (a := -4) (a' := -(9 / 10)) (r := 1) (h := 1 / 5) (h' := 1 / 5) one_pos
    (by norm_num) (by norm_num) (by norm_num)
  rw [lanePlace_eq, show (-4 : ℝ) + 1 / 5 = -(19 / 5) by norm_num] at hSr
  obtain ⟨hk8, hk14⟩ := hk.farCoupon
  obtain ⟨hk9, hk7⟩ := hk.nearCoupon
  have hk5 := hk.floor
  have hk1 := hk.bottom
  have hk4 : k (-4) ≤ k (-(19 / 5)) := hk.strictMono.monotone (by norm_num)
  have hk19 : k (-(19 / 5)) < -(8 / 5) := hk8 ▸ hk.strictMono (by norm_num)
  obtain ⟨y₀, hy₀, hky₀⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -(9 / 10))
    hk.contDiff.continuous.continuousOn (show -(21 / 22 : ℝ) ∈ Icc (k (-1)) (k (-(9 / 10))) by
      rw [hk1, hk9]; norm_num)
  have hy₀' : y₀ ∈ Icc (-5 : ℝ) (-(1 / 2)) := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hr : 11 / 5 * -k y₀ = 21 / 10 := by rw [hky₀]; norm_num
  have hJ : Icc (-(19 / 5) : ℝ) (-(9 / 10)) ⊆ Icc (-5) (-(1 / 2)) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  set U := b ⁻¹' ball (0 : E3) (21 / 10)
  set X := Finset.univ.image fun j => (!₂[lanePlace row j, y₀, 0] : E3)
  have hcp : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c p ∉ U ∪ X := by
    intro c
    have hc : ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c p), S.1.label c) ∈
        (RibbonPicture.ofGraph S.1).coupons := ⟨c, rfl⟩
    rw [hSc] at hc
    rcases hc with hc | hc
    · refine .inr fun p hp => ?_
      have e : S.1.coupon c p = _ := congrFun (congrArg Prod.fst hc) ⟨p, hp⟩
      rw [e]
      refine not_mem_of_norm_ne hw hk hG hy₀' hr ?_
      have := (norm_flatCoupon hw hk hG (a := -4) (h := 1 / 5) (by norm_num) (by norm_num)
        (by norm_num) hp).1
      norm_num at this hk19 ⊢
      linarith
    · refine .inl fun p hp => mem_ball_zero_iff.2 ?_
      have e : S.1.coupon c p = _ := congrFun (congrArg Prod.fst hc) ⟨p, hp⟩
      rw [e]
      have := (norm_flatCoupon hw hk hG (a := -(9 / 10)) (h := 1 / 5) (by norm_num) (by norm_num)
        (by norm_num) hp).2
      norm_num [hk9] at this ⊢
      linarith
  obtain ⟨H, hH⟩ := RibbonPicture.exists_glue G S.1 (isOpen_ball.preimage hG.injective.2) X
    (disjoint_cut hw hk hG hy₀' hr)
    (closure_subset hw hk hG hr (exists_lane hG (by norm_num)))
    (closure_subset hw hk hG hr (by
      rintro u ⟨d, hd, rfl⟩ -
      obtain ⟨j, y, hy, e, -⟩ := norm_of_mem_line hw hk hG hJ (hSr ▸ hd)
      exact ⟨j, y, hJ hy, e⟩))
    (fun c => (hG.coupons c).imp
      (fun h p hp => mem_ball_zero_iff.2 ((h p hp).trans (by norm_num)))
      (fun h p hp => not_mem_of_norm_ne hw hk hG hy₀' hr (lt_trans (by norm_num) (h p hp))))
    hcp (fun i b' q _ => (Fin.cast S.2 q).elim0)
    (fun x hx => by
      refine ⟨(fun u => ‖b u‖) ⁻¹' Ioo (99 / 50) 3, isOpen_Ioo.preimage hG.injective.2.norm, ?_,
        fun d hd => ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, (!₂[lanePlace row j, y₀, 0] : E3) = x := by simpa [X] using hx
        rw [mem_preimage, norm_b hw hk hG (abs_lanePlace j) hy₀', hr]
        norm_num
      · rw [hSr]
        refine mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num) ?_ ?_
        · rw [hk9]
          exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
        · exact ⟨by linarith [hd.1], by linarith [hd.2]⟩)
  refine ⟨H, ?_, ?_⟩
  · rw [hH]
    ext d
    constructor
    · rintro (⟨hd, hu⟩ | ⟨hd, hu⟩)
      · refine ⟨hd, ?_⟩
        have : (21 / 10 : ℝ) ≤ ‖b d.framed.proj‖ := not_lt.1 fun h => hu (mem_ball_zero_iff.2 h)
        linarith
      · rw [hSr] at hd
        obtain ⟨j, y, hy, -, e⟩ := norm_of_mem_line hw hk hG hJ hd
        have h9 : (99 / 50 : ℝ) ≤ ‖b d.framed.proj‖ := by
          rw [e]
          linarith [hk.strictMono.monotone hy.2]
        have hlt := mem_ball_zero_iff.1 hu
        exact ⟨(mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num)
          (by rw [hk9]; exact ⟨by linarith, by linarith⟩)
          ⟨by linarith, by linarith⟩).2 hd, h9⟩
    · rintro ⟨hd, h9⟩
      by_cases hlt : ‖b d.framed.proj‖ < 21 / 10
      · refine .inr ⟨?_, mem_ball_zero_iff.2 hlt⟩
        rw [hSr]
        exact (mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num)
          (by rw [hk9]; exact ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩).1 hd
      · exact .inl ⟨hd, fun h => hlt (mem_ball_zero_iff.1 h)⟩
  · rw [hH]
    ext q
    constructor
    · rintro (⟨⟨c, rfl⟩, p, hp⟩ | ⟨hq, p, hp⟩)
      · refine .inl ⟨⟨c, rfl⟩, ?_⟩
        rcases hG.coupons c with h | h
        · exact absurd (mem_ball_zero_iff.2 ((h p p.2).trans (by norm_num))) hp
        · exact fun p => h p p.2
      · rw [hSc] at hq
        rcases hq with rfl | hq
        · have := (norm_flatCoupon hw hk hG (a := -4) (h := 1 / 5) (by norm_num) (by norm_num)
            (by norm_num) p.2).1
          have h2 := mem_ball_zero_iff.1 hp
          norm_num at this h2 hk19
          linarith
        · exact .inr hq
    · rintro (⟨hq, h⟩ | hq)
      · refine .inl ⟨hq, ⟨0, left_mem_Icc.2 zero_le_one⟩, fun h' => ?_⟩
        linarith [h ⟨0, left_mem_Icc.2 zero_le_one⟩, mem_ball_zero_iff.1 h']
      · refine .inr ⟨hSc.symm ▸ .inr hq, ⟨0, left_mem_Icc.2 zero_le_one⟩, mem_ball_zero_iff.2 ?_⟩
        rw [show q = _ from hq]
        have := (norm_flatCoupon hw hk hG (a := -(9 / 10)) (h := 1 / 5) (p := 0) (by norm_num)
          (by norm_num) (by norm_num) (left_mem_Icc.2 zero_le_one)).2
        norm_num [hk9] at this ⊢
        linarith

/-- **The near half.** The part of a flat reading not further than the square at the depth
fourteen fifths and that square are a closed graph. -/
theorem IsFlatPicture.exists_nearHalf (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) (g : CouponColour C [] row)
    (f : CouponColour C row []) : ∃ K, IsNearHalf b G K row g := by
  classical
  obtain ⟨S, hSc, hSr⟩ := exists_straightPair (Coupon := CouponColour C) (s := row) g f
    (c := -(1 / 2)) (a := -(16 / 5)) (a' := -(7 / 10)) (r := 1) (h := 2 / 5) (h' := 1 / 5)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  rw [lanePlace_eq, show (-(16 / 5) : ℝ) + 2 / 5 = -(14 / 5) by norm_num] at hSr
  obtain ⟨hk8, hk14⟩ := hk.farCoupon
  obtain ⟨hk9, hk7⟩ := hk.nearCoupon
  obtain ⟨y₀, hy₀, hky₀⟩ := intermediate_value_Icc (by norm_num : (-(14 / 5) : ℝ) ≤ -(16 / 15))
    hk.contDiff.continuous.continuousOn
    (show -(29 / 22 : ℝ) ∈ Icc (k (-(14 / 5))) (k (-(16 / 15))) by
      rw [hk14, hk.below]; norm_num)
  have hy₀' : y₀ ∈ Icc (-5 : ℝ) (-(1 / 2)) := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hr : 11 / 5 * -k y₀ = 29 / 10 := by rw [hky₀]; norm_num
  have hJ : Icc (-(14 / 5) : ℝ) (-(7 / 10)) ⊆ Icc (-5) (-(1 / 2)) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  set U := b ⁻¹' ball (0 : E3) (29 / 10)
  set X := Finset.univ.image fun j => (!₂[lanePlace row j, y₀, 0] : E3)
  have hcp : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c p ∉ U ∪ X := by
    intro c
    have hc : ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c p), S.1.label c) ∈
        (RibbonPicture.ofGraph S.1).coupons := ⟨c, rfl⟩
    rw [hSc] at hc
    rcases hc with hc | hc
    · refine .inr fun p hp => ?_
      have e : S.1.coupon c p = _ := congrFun (congrArg Prod.fst hc) ⟨p, hp⟩
      rw [e]
      refine not_mem_of_norm_ne hw hk hG hy₀' hr ?_
      have := (norm_flatCoupon hw hk hG (a := -(16 / 5)) (h := 2 / 5) (by norm_num) (by norm_num)
        (by norm_num) hp).1
      norm_num [hk14] at this ⊢
      linarith
    · refine .inl fun p hp => mem_ball_zero_iff.2 ?_
      have e : S.1.coupon c p = _ := congrFun (congrArg Prod.fst hc) ⟨p, hp⟩
      rw [e]
      have := (norm_flatCoupon hw hk hG (a := -(7 / 10)) (h := 1 / 5) (by norm_num) (by norm_num)
        (by norm_num) hp).2
      norm_num [hk7] at this ⊢
      linarith
  obtain ⟨K, hK⟩ := RibbonPicture.exists_glue S G.1 (isOpen_ball.preimage hG.injective.2) X
    (disjoint_cut hw hk hG hy₀' hr)
    (closure_subset hw hk hG hr (by
      rintro u ⟨d, hd, rfl⟩ -
      obtain ⟨j, y, hy, e, -⟩ := norm_of_mem_line hw hk hG hJ (hSr ▸ hd)
      exact ⟨j, y, hJ hy, e⟩))
    (closure_subset hw hk hG hr (exists_lane hG (by norm_num)))
    hcp
    (fun c => (hG.coupons c).imp
      (fun h p hp => mem_ball_zero_iff.2 ((h p hp).trans (by norm_num)))
      (fun h p hp => not_mem_of_norm_ne hw hk hG hy₀' hr (lt_trans (by norm_num) (h p hp))))
    (fun i b' q _ => (Fin.cast G.2 q).elim0)
    (fun x hx => by
      refine ⟨(fun u => ‖b u‖) ⁻¹' Ioo 2 (77 / 25), isOpen_Ioo.preimage hG.injective.2.norm, ?_,
        fun d hd => ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, (!₂[lanePlace row j, y₀, 0] : E3) = x := by simpa [X] using hx
        rw [mem_preimage, norm_b hw hk hG (abs_lanePlace j) hy₀', hr]
        norm_num
      · rw [hSr]
        refine (mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num) ?_ ?_).symm
        · rw [hk7, hk14]
          exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
        · exact ⟨by linarith [hd.1], by linarith [hd.2]⟩)
  refine ⟨K, ?_, ?_⟩
  · rw [hK]
    ext d
    constructor
    · rintro (⟨hd, hu⟩ | ⟨hd, hu⟩)
      · rw [hSr] at hd
        obtain ⟨j, y, hy, -, e⟩ := norm_of_mem_line hw hk hG hJ hd
        have h7 : ‖b d.framed.proj‖ ≤ 77 / 25 := by
          rw [e]
          linarith [hk.strictMono.monotone hy.1]
        have hge : (29 / 10 : ℝ) ≤ ‖b d.framed.proj‖ :=
          not_lt.1 fun h => hu (mem_ball_zero_iff.2 h)
        exact ⟨(mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num)
          (by rw [hk7, hk14]; exact ⟨by linarith, by linarith⟩)
          ⟨by linarith, by linarith⟩).2 hd, h7⟩
      · exact ⟨hd, (mem_ball_zero_iff.1 hu).le.trans (by norm_num)⟩
    · rintro ⟨hd, h7⟩
      by_cases hlt : ‖b d.framed.proj‖ < 29 / 10
      · exact .inr ⟨hd, mem_ball_zero_iff.2 hlt⟩
      · refine .inl ⟨?_, fun h => hlt (mem_ball_zero_iff.1 h)⟩
        rw [hSr]
        exact (mem_ribbons_iff_line hw hk hG (by norm_num) (by norm_num)
          (by rw [hk7, hk14]; exact ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩).1 hd
  · rw [hK]
    ext q
    constructor
    · rintro (⟨hq, p, hp⟩ | ⟨⟨c, rfl⟩, p, hp⟩)
      · rw [hSc] at hq
        rcases hq with hq | rfl
        · exact .inr hq
        · refine absurd (mem_ball_zero_iff.2 ?_) hp
          have := (norm_flatCoupon hw hk hG (a := -(7 / 10)) (h := 1 / 5) (by norm_num)
            (by norm_num) (by norm_num) p.2).2
          norm_num [hk7] at this ⊢
          linarith
      · refine .inl ⟨⟨c, rfl⟩, ?_⟩
        rcases hG.coupons c with h | h
        · exact fun p => h p p.2
        · exact absurd (h p p.2) (by linarith [mem_ball_zero_iff.1 hp])
    · rintro (⟨hq, h⟩ | hq)
      · refine .inr ⟨hq, ⟨0, left_mem_Icc.2 zero_le_one⟩, mem_ball_zero_iff.2 ?_⟩
        exact (h _).trans (by norm_num)
      · refine .inl ⟨hSc.symm ▸ .inl hq, ⟨0, left_mem_Icc.2 zero_le_one⟩, fun h' => ?_⟩
        rw [show q = _ from hq] at h'
        have := (norm_flatCoupon hw hk hG (a := -(16 / 5)) (h := 2 / 5) (p := 0) (by norm_num)
          (by norm_num) (by norm_num) (left_mem_Icc.2 zero_le_one)).1
        have h2 := mem_ball_zero_iff.1 h'
        norm_num [hk14] at this h2
        linarith

end DGGPR.SphereSum

end
