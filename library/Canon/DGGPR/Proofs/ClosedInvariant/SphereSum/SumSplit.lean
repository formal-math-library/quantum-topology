/-
The value of a flat reading of a cut graph split into those of its halves.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CouponDrawing
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SplitValue
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumHalves

/-!
# The value of a flat reading split into halves

A flat reading of a cut graph with red links off the ball of radius four and inside the unit ball
has as value the sum, over dual families of the row, of the products of the values of the far
halves with the first link and of the near halves with the second.

## Main results

* `DGGPR.SphereSum.IsFlatPicture.isAdmissibleGraph_halves`
* `DGGPR.SphereSum.IsFlatPicture.graphValue_split`
-/

open CategoryTheory MonoidalCategory Limits Set Function Metric
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel DGGPR.Spanning
open Lyubashenko.Bichrome (IsAdmissibleGraph graphValue prop_lineObj)
open RibbonExamples (framedPoint)
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR.SphereSum

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Geometry

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : RibbonGraphB.InManifold C M.orientation} {row : List (C × Bool)} {w k : ℝ → ℝ}
  {b : E3 → E3} {FX : E3 → M.carrier} {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G H K : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- The place of a lane is that of a leg of the unit square about zero. -/
private theorem portLane_eq (n : ℕ) (j : Fin n) :
    portLane (-(1 / 2)) 1 n j = legPlace n j - 1 / 2 := by
  simp only [portLane, legPlace]
  ring

private theorem abs_lane (n : ℕ) (j : Fin n) : |legPlace n j - 1 / 2| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := legPlace_mem_Ioo n j
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem square_mem {a h : ℝ} (hh : 0 ≤ h) (p : Icc (0 : ℝ × ℝ) 1) :
    ∃ x y, (flatCoupon !₂[-(1 / 2), a, 0] 1 h p : E3) = !₂[x, y, 0] ∧ |x| ≤ 1 / 2 ∧
      y ∈ Icc a (a + h) := by
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := p.2
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  refine ⟨-(1 / 2) + p.1.1, a + h * p.1.2, ?_, abs_le.2 ⟨by linarith, by linarith⟩,
    by nlinarith, by nlinarith⟩
  ext i
  fin_cases i <;> simp [flatCoupon]

set_option linter.unusedSectionVars false

variable (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
  (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G)
include hw hk hG

/-- The coordinates carry a point of a vertical line below the middle to a distance that depends
on its height alone. -/
private theorem norm_apply_vertical {x y : ℝ} (hx : |x| ≤ 1 / 2)
    (hy : y ∈ Icc (-5 : ℝ) (-(1 / 2))) : ‖b !₂[x, y, 0]‖ = 11 / 5 * -k y := by
  rw [hG.coordinates, norm_sumBox_radial hw hk hx hy.2]
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  simp [Fin.sum_univ_three]
  nlinarith [sq_abs x, abs_nonneg x, hy.1, hy.2]

/-- The squares of the halves go into the collar. -/
theorem IsFlatPicture.norm_square_mem {a h : ℝ}
    (ha : (a = -(9 / 10) ∧ h = 1 / 5) ∨ (a = -(16 / 5) ∧ h = 2 / 5)) (p : Icc (0 : ℝ × ℝ) 1) :
    ‖b (flatCoupon !₂[-(1 / 2), a, 0] 1 h p)‖ ∈ Icc (1 : ℝ) 4 := by
  have hh : 0 ≤ h := by rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := a) hh p
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [he, norm_apply_vertical hw hk hG hx ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  · have h1 := hk.strictMono.monotone hy.1
    have h2 := hk.strictMono.monotone (show y ≤ -(7 / 10) by linarith [hy.2])
    rw [hk.nearCoupon.1] at h1
    rw [hk.nearCoupon.2] at h2
    constructor <;> linarith
  · have h1 := hk.strictMono.monotone hy.1
    have h2 := hk.strictMono.monotone (show y ≤ -(14 / 5) by linarith [hy.2])
    rw [hk.farCoupon.1] at h1
    rw [hk.farCoupon.2] at h2
    constructor <;> linarith

/-- A ribbon point is nearer, further, or on a lane. -/
private theorem cases_ribbon {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G.1).ribbons) :
    (‖b d.framed.proj‖ < 11 / 10 ∧ d.framed.proj ∈ Canon.Skein.modelBox) ∨
    (99 / 25 < ‖b d.framed.proj‖ ∧ d.framed.proj ∉ columnBox (-(16 / 15)) (16 / 15)) ∨
    ∃ (j : Fin row.length) (y c : ℝ), y ∈ Icc (-5 : ℝ) (-(1 / 2)) ∧ 0 < c ∧
      d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] ∧
      ‖b d.framed.proj‖ = 11 / 5 * -k y ∧
      (d.framed.2 : E3) = lineFraming (row.get j).2 ∧
      (d.direction.2 : E3) = c • !₂[0, rowSign (row.get j), 0] ∧ d.colour = (row.get j).1 := by
  have hu : d.framed.proj ∈ G.1.image := RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, hd, rfl⟩
  rcases lt_or_ge ‖b d.framed.proj‖ (11 / 10) with h | h
  · exact .inl ⟨h, hG.near _ hu h⟩
  rcases lt_or_ge (99 / 25) ‖b d.framed.proj‖ with h' | h'
  · exact .inr (.inl ⟨h', hG.far _ hu h'⟩)
  obtain ⟨j, y, c, hy, hc, hp, hrest⟩ := hG.lane d hd ⟨h, h'⟩
  exact .inr (.inr ⟨j, y, c, hy, hc, hp, by rw [hp, norm_apply_vertical hw hk hG (abs_lane _ j) hy],
    hrest⟩)

/-- A point of a coupon is in the cube or off its collar. -/
private theorem cases_coupon {q : (Icc (0 : ℝ × ℝ) 1 → E3) × CouponLabel C (CouponColour C)}
    (hq : q ∈ (RibbonPicture.ofGraph G.1).coupons) :
    ((∀ p, ‖b (q.1 p)‖ < 11 / 10) ∧ ∀ p, q.1 p ∈ Canon.Skein.modelBox) ∨
    ((∀ p, 99 / 25 < ‖b (q.1 p)‖) ∧ ∀ p, q.1 p ∉ columnBox (-(16 / 15)) (16 / 15)) := by
  obtain ⟨c, rfl⟩ := hq
  have hu : ∀ p : Icc (0 : ℝ × ℝ) 1, G.1.coupon c p ∈ G.1.image := fun p =>
    G.1.coupon_mem_image c p.2
  rcases hG.coupons c with h | h
  · exact .inl ⟨fun p => h p p.2, fun p => hG.near _ (hu p) (h p p.2)⟩
  · exact .inr ⟨fun p => h p p.2, fun p => hG.far _ (hu p) (h p p.2)⟩

/-- The lane at a place and height has a ribbon point, pointed as the end there. -/
private theorem exists_lane_ribbon (j : Fin row.length) {y : ℝ} (hy : y ∈ Icc (-5 : ℝ) (-(1 / 2))) :
    ∃ d ∈ (RibbonPicture.ofGraph G.1).ribbons, ∃ c : ℝ, 0 < c ∧
      d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] ∧
      ‖b d.framed.proj‖ = 11 / 5 * -k y ∧
      (d.framed.2 : E3) = lineFraming (row.get j).2 ∧
      (d.direction.2 : E3) = c • !₂[0, rowSign (row.get j), 0] ∧ d.colour = (row.get j).1 := by
  obtain ⟨d, hd, hp : d.framed.proj = _⟩ := hG.covered j y hy
  have hn : ‖b d.framed.proj‖ = 11 / 5 * -k y := by
    rw [hp, norm_apply_vertical hw hk hG (abs_lane _ j) hy]
  have h5 := hk.strictMono.monotone hy.1
  have h2 := hk.strictMono.monotone hy.2
  rw [hk.floor] at h5
  rw [hk.middle] at h2
  obtain ⟨i, y', c, -, hc, hp', hf, hdir, hcol⟩ := hG.lane d hd
    (by rw [hn]; constructor <;> linarith)
  obtain rfl : i = j := by
    refine (strictMono_legPlace row.length).injective ?_
    simpa using congrArg (fun v : E3 => v 0) (hp'.symm.trans hp)
  exact ⟨d, hd, c, hc, hp, hn, hf, hdir, hcol⟩

/-- Between two heights of the lanes a set of ribbons of the graph that lie there is that of the
lines of the row. -/
private theorem eq_lineRibbons {a a' : ℝ} (ha : -5 ≤ a) (ha' : a' ≤ -(1 / 2))
    {S : Set (Canon.Skein.RibbonPoint C (𝓡 3) E3)}
    (hSG : ∀ d ∈ S, d ∈ (RibbonPicture.ofGraph G.1).ribbons ∧ ∃ j y, y ∈ Icc a a' ∧
      d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0])
    (hGS : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons, ∀ j y, y ∈ Icc a a' →
      d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] → d ∈ S) :
    S = lineRibbons row (portLane (-(1 / 2)) 1 row.length) (Icc a a') := by
  have hdir : ∀ (e : C × Bool) (c : ℝ), c • (!₂[0, rowSign e, 0] : E3) =
      (bif e.2 then c else -c) • EuclideanSpace.single 1 1 := fun e c => by
    ext i
    fin_cases i <;> rcases e with ⟨_, _ | _⟩ <;> simp [rowSign]
  have hpt : ∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons, ∀ j y, y ∈ Icc a a' →
      d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] → ∃ c : ℝ, 0 < c ∧
      d = (framedPoint !₂[legPlace row.length j - 1 / 2, y, 0] (lineFraming (row.get j).2),
        framedPoint !₂[legPlace row.length j - 1 / 2, y, 0]
          ((bif (row.get j).2 then c else -c) • EuclideanSpace.single 1 1), (row.get j).1) :=
    fun d hd j y hy hp => by
    have hy' : y ∈ Icc (-5 : ℝ) (-(1 / 2)) := ⟨ha.trans hy.1, hy.2.trans ha'⟩
    have hn : ‖b d.framed.proj‖ = 11 / 5 * -k y := by
      rw [hp, norm_apply_vertical hw hk hG (abs_lane _ j) hy']
    have h5 := hk.strictMono.monotone hy'.1
    have h2 := hk.strictMono.monotone hy'.2
    rw [hk.floor] at h5
    rw [hk.middle] at h2
    obtain ⟨i, y', c, -, hc, hp', hf, hd', hcol⟩ := hG.lane d hd
      (by rw [hn]; constructor <;> linarith)
    obtain rfl : i = j := by
      refine (strictMono_legPlace row.length).injective ?_
      simpa using congrArg (fun v : E3 => v 0) (hp'.symm.trans hp)
    have hpd : d.direction.proj = d.framed.proj := RibbonPicture.direction_proj G.1 d hd
    refine ⟨c, hc, Prod.ext ?_ (Prod.ext ?_ hcol)⟩
    · exact Bundle.TotalSpace.ext hp (heq_of_eq hf)
    · exact Bundle.TotalSpace.ext (hpd.trans hp) (heq_of_eq (hd'.trans (hdir _ _)))
  ext d
  constructor
  · intro hd
    obtain ⟨hdG, j, y, hy, hp⟩ := hSG d hd
    obtain ⟨c, hc, rfl⟩ := hpt d hdG j y hy hp
    exact ⟨j, y, hy, c, hc, by rw [portLane_eq]⟩
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    simp only [portLane_eq]
    obtain ⟨d, hd, -, -, hp, -⟩ :=
      exists_lane_ribbon hw hk hG j (y := y) ⟨ha.trans hy.1, hy.2.trans ha'⟩
    obtain ⟨c, hc, rfl⟩ := hpt d hd j y hy hp
    obtain ⟨i, t, ht, s, hs, he⟩ := hd
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨he2, he3⟩ := Prod.mk.inj he2
    refine hGS _ ⟨i, t, ht, r / c * s, by positivity, ?_⟩ j y hy rfl
    refine Prod.ext he1 (Prod.ext (Bundle.TotalSpace.ext
      (show (!₂[legPlace row.length j - 1 / 2, y, 0] : E3) = G.1.curve i t from
        congrArg (fun v : TangentBundle (𝓡 3) E3 => v.proj) he2) (heq_of_eq ?_)) he3)
    show (bif (row.get j).2 then r else -r) • EuclideanSpace.single 1 1 =
      ((r / c * s) • G.1.velocity i t : E3)
    rw [← smul_smul, show (s • G.1.velocity i t : E3) = _ from
      (congrArg (fun v : TangentBundle (𝓡 3) E3 => (v.2 : E3)) he2).symm]
    show _ = (r / c) • ((bif (row.get j).2 then c else -c) • EuclideanSpace.single 1 (1 : ℝ))
    rw [smul_smul]
    cases (row.get j).2 <;> simp [hc.ne']

/-- In the cube the far half is the square with the legs below it. -/
private theorem restrict_farHalf {f : CouponColour C row []} (hH : IsFarHalf b G H row f) :
    (RibbonPicture.ofGraph H.1).restrict closedBox =
      ((lineRibbons row (portLane (-(1 / 2)) 1 row.length) (Icc (-1) (-(9 / 10))) ∪
          lineRibbons ([] : List (C × Bool)) (portLane (-(1 / 2)) 1 0)
            (Icc (-(7 / 10)) 1),
        {(fun p : Icc (0 : ℝ × ℝ) 1 =>
            flatCoupon !₂[-(1 / 2), -(9 / 10), 0] 1 (-(7 / 10) - -(9 / 10)) p,
          (⟨row, [], f⟩ : CouponLabel C (CouponColour C)))}) :
        SpacePicture C (CouponColour C)) := by
  have hmodel : ∀ {z : E3}, z ∈ closedBox → z ∈ columnBox (-(16 / 15)) (16 / 15) := fun {z} hz =>
    ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩
  have hempty : lineRibbons ([] : List (C × Bool)) (portLane (-(1 / 2)) 1 0)
      (Icc (-(7 / 10)) 1) = ∅ := eq_empty_of_forall_notMem fun d ⟨i, _⟩ => i.elim0
  rw [show (-(7 / 10) - -(9 / 10) : ℝ) = 1 / 5 by norm_num, hempty, union_empty]
  refine Prod.ext (eq_lineRibbons hw hk hG (by norm_num) (by norm_num) (fun d hd => ?_)
    fun d hd j y hy hp => ?_) (Set.ext fun q => ?_)
  · obtain ⟨hd, hb⟩ := hd
    obtain ⟨hdG, hn⟩ := hH.ribbons.subset hd
    refine ⟨hdG, ?_⟩
    rcases cases_ribbon hw hk hG hdG with ⟨h, -⟩ | ⟨-, h⟩ | ⟨j, y, c, hy, -, hp, hn', -⟩
    · linarith
    · exact absurd (hmodel hb) h
    refine ⟨j, y, ⟨?_, ?_⟩, hp⟩
    · have := abs_le.1 (hb 1)
      rw [hp] at this
      simpa using this.1
    · rw [hn'] at hn
      refine hk.strictMono.le_iff_le.1 ?_
      rw [hk.nearCoupon.1]
      linarith
  · refine ⟨hH.ribbons.ge ⟨hd, ?_⟩, fun i => ?_⟩
    · rw [hp, norm_apply_vertical hw hk hG (abs_lane _ j) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      have := hk.strictMono.monotone hy.2
      rw [hk.nearCoupon.1] at this
      linarith
    · rw [hp]
      have := abs_lane row.length j
      fin_cases i
      · simp; linarith
      · simp [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · simp
  · constructor
    · rintro ⟨hq, p, hp⟩
      rcases hH.coupons.subset hq with ⟨hqG, hn⟩ | h
      · rcases cases_coupon hw hk hG hqG with ⟨h, -⟩ | ⟨-, h⟩
        · linarith [h p, hn p]
        · exact absurd (hmodel hp) (h p)
      · exact h
    · intro h
      refine ⟨hH.coupons.ge (.inr h), ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
      rw [mem_singleton_iff.1 h]
      obtain ⟨x, y, he, hx, hy⟩ :=
        square_mem (a := -(9 / 10)) (h := 1 / 5) (by norm_num) ⟨0, left_mem_Icc.2 zero_le_one⟩
      show flatCoupon _ _ _ _ ∈ closedBox
      rw [he]
      intro i
      fin_cases i
      · simp; linarith
      · simp [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · simp

/-- Outside the cube the far half is the graph. -/
private theorem restrict_farHalf_compl {f : CouponColour C row []} (hH : IsFarHalf b G H row f) :
    (RibbonPicture.ofGraph H.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ := by
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨(hH.ribbons.subset hd.1).1, hd.2⟩,
    fun ⟨hd, hb⟩ => ⟨hH.ribbons.ge ⟨hd, ?_⟩, hb⟩⟩) (Set.ext fun q => ⟨?_, ?_⟩)
  · rcases cases_ribbon hw hk hG hd with ⟨-, h⟩ | ⟨h, -⟩ | ⟨j, y, c, hy, -, hp, hn, -⟩
    · exact absurd (fun i => (h i).le) hb
    · linarith
    · rw [hn]
      have hy1 : y ≤ -(9 / 10) := not_lt.1 fun hlt => hb fun i => by
        rw [hp]
        have := abs_lane row.length j
        fin_cases i
        · simp; linarith
        · simp [abs_le]; constructor <;> linarith [hy.2]
        · simp
      have := hk.strictMono.monotone hy1
      rw [hk.nearCoupon.1] at this
      linarith
  · rintro ⟨hq, p, hp⟩
    rcases hH.coupons.subset hq with ⟨hqG, -⟩ | h
    · exact ⟨hqG, p, hp⟩
    · refine absurd ?_ hp
      rw [mem_singleton_iff.1 h]
      obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(9 / 10)) (h := 1 / 5) (by norm_num) p
      show flatCoupon _ _ _ _ ∈ closedBox
      rw [he]
      intro i
      fin_cases i
      · simp; linarith
      · simp [abs_le]; constructor <;> linarith [hy.1, hy.2]
      · simp
  · rintro ⟨hq, p, hp⟩
    refine ⟨hH.coupons.ge (.inl ⟨hq, ?_⟩), p, hp⟩
    rcases cases_coupon hw hk hG hq with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd (fun i => (h p i).le) hp
    · exact h

/-- In the cube the near half is the graph. -/
private theorem restrict_nearHalf {g : CouponColour C [] row} (hK : IsNearHalf b G K row g) :
    (RibbonPicture.ofGraph K.1).restrict closedBox =
      (RibbonPicture.ofGraph G.1).restrict closedBox := by
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨(hK.ribbons.subset hd.1).1, hd.2⟩,
    fun ⟨hd, hb⟩ => ⟨hK.ribbons.ge ⟨hd, ?_⟩, hb⟩⟩) (Set.ext fun q => ⟨?_, ?_⟩)
  · rcases cases_ribbon hw hk hG hd with ⟨h, -⟩ | ⟨-, h⟩ | ⟨j, y, c, hy, -, hp, hn, -⟩
    · linarith
    · exact absurd ⟨hb 0, hb 2, by linarith [(abs_le.1 (hb 1)).1],
        by linarith [(abs_le.1 (hb 1)).2]⟩ h
    · rw [hn]
      have h1 := (abs_le.1 (hb 1)).1
      rw [hp] at h1
      simp at h1
      have := hk.strictMono.monotone h1
      rw [hk.bottom] at this
      linarith
  · rintro ⟨hq, p, hp⟩
    rcases hK.coupons.subset hq with ⟨hqG, -⟩ | h
    · exact ⟨hqG, p, hp⟩
    · rw [mem_singleton_iff.1 h] at hp
      obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
      change flatCoupon _ _ _ _ ∈ closedBox at hp
      rw [he] at hp
      have := (abs_le.1 (hp 1)).1
      simp at this
      linarith [hy.2]
  · rintro ⟨hq, p, hp⟩
    refine ⟨hK.coupons.ge (.inl ⟨hq, ?_⟩), p, hp⟩
    rcases cases_coupon hw hk hG hq with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd ⟨hp 0, hp 2, by linarith [(abs_le.1 (hp 1)).1],
        by linarith [(abs_le.1 (hp 1)).2]⟩ (h p)

/-- The points of the near half are in the column down to the depth four. -/
private theorem points_nearHalf {g : CouponColour C [] row} (hK : IsNearHalf b G K row g) :
    K.1.image ⊆ columnBox (-4) 1 := by
  have hmodel : ∀ {z : E3}, z ∈ Canon.Skein.modelBox → z ∈ columnBox (-4) 1 := fun {z} hz =>
    ⟨(hz 0).le, (hz 2).le, by linarith [(abs_lt.1 (hz 1)).1], (abs_lt.1 (hz 1)).2.le⟩
  have hline : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → y ∈ Icc (-(16 / 5) : ℝ) (-(1 / 2)) →
      (!₂[x, y, 0] : E3) ∈ columnBox (-4) 1 := fun {x y} hx hy =>
    ⟨by simp; linarith, by simp, by simp; constructor <;> linarith [hy.1, hy.2]⟩
  rw [← RibbonPicture.points_ofGraph]
  rintro z (⟨d, hd, rfl⟩ | hz)
  · obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
    rcases cases_ribbon hw hk hG hdG with ⟨-, h⟩ | ⟨h, -⟩ | ⟨j, y, c, hy, -, hp, hn', -⟩
    · exact hmodel h
    · linarith
    · rw [show (fun d : Canon.Skein.RibbonPoint C (𝓡 3) E3 => d.framed.proj) d = _ from hp]
      refine hline (abs_lane _ j) ⟨?_, hy.2⟩
      by_contra hlt
      have := hk.strictMono (show y < -(14 / 5) by linarith [not_le.1 hlt])
      rw [hk.farCoupon.2] at this
      rw [hn'] at hn
      linarith
  · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
    rcases hK.coupons.subset hq with ⟨hqG, hn⟩ | h
    · rcases cases_coupon hw hk hG hqG with ⟨-, h⟩ | ⟨h, -⟩
      · exact hmodel (h p)
      · linarith [h p, hn p]
    · rw [mem_singleton_iff.1 h]
      obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
      show flatCoupon _ _ _ _ ∈ columnBox (-4) 1
      rw [he]
      exact hline hx ⟨hy.1, by linarith [hy.2]⟩

/-- Below the cube the near half is the square with the legs above it. -/
private theorem restrict_nearHalf_low {g : CouponColour C [] row} (hK : IsNearHalf b G K row g) :
    (RibbonPicture.ofGraph K.1).restrict (columnBox (-4) (-2)) =
      ((lineRibbons row (portLane (-(1 / 2)) 1 row.length) (Icc (-(14 / 5)) (-2)),
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) p,
          (⟨[], row, g⟩ : CouponLabel C (CouponColour C)))}) :
        SpacePicture C (CouponColour C)) := by
  refine Prod.ext (eq_lineRibbons hw hk hG (by norm_num) (by norm_num) (fun d hd => ?_)
    fun d hd j y hy hp => ?_) (Set.ext fun q => ?_)
  · obtain ⟨hd, hb⟩ := hd
    obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
    refine ⟨hdG, ?_⟩
    rcases cases_ribbon hw hk hG hdG with ⟨-, h⟩ | ⟨h, -⟩ | ⟨j, y, c, hy, -, hp, hn', -⟩
    · linarith [(abs_lt.1 (h 1)).1, hb.2.2.2]
    · linarith
    refine ⟨j, y, ⟨?_, ?_⟩, hp⟩
    · rw [hn'] at hn
      refine hk.strictMono.le_iff_le.1 ?_
      rw [hk.farCoupon.2]
      linarith
    · have := hb.2.2.2
      rw [hp] at this
      simpa using this
  · refine ⟨hK.ribbons.ge ⟨hd, ?_⟩, ?_⟩
    · rw [hp, norm_apply_vertical hw hk hG (abs_lane _ j) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      have := hk.strictMono.monotone hy.1
      rw [hk.farCoupon.2] at this
      linarith
    · rw [hp]
      have := abs_lane row.length j
      exact ⟨by simp; linarith, by simp, by simp; constructor <;> linarith [hy.1, hy.2]⟩
  · constructor
    · rintro ⟨hq, p, hp⟩
      rcases hK.coupons.subset hq with ⟨hqG, hn⟩ | h
      · rcases cases_coupon hw hk hG hqG with ⟨-, h⟩ | ⟨h, -⟩
        · linarith [(abs_lt.1 (h p 1)).1, hp.2.2.2]
        · linarith [h p, hn p]
      · exact h
    · intro h
      refine ⟨hK.coupons.ge (.inr h), ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
      rw [mem_singleton_iff.1 h]
      obtain ⟨x, y, he, hx, hy⟩ :=
        square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) ⟨0, left_mem_Icc.2 zero_le_one⟩
      show flatCoupon _ _ _ _ ∈ columnBox (-4) (-2)
      rw [he]
      exact ⟨by simp; linarith, by simp, by simp; constructor <;> linarith [hy.1, hy.2]⟩

/-- The near half runs straight down to the depth two. -/
private theorem straight_nearHalf {g : CouponColour C [] row} (hK : IsNearHalf b G K row g) :
    IsStraightRow (RibbonPicture.ofGraph K.1) row (fun j => legPlace row.length j - 1 / 2)
      (-2) (-1) := by
  refine ⟨fun i j h => sub_lt_sub_right (strictMono_legPlace _ h) _,
    fun j => (abs_lane _ j).trans_lt (by norm_num), ?_, fun j y hy => ?_, fun d hd hm => ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro q ⟨hq, p, hp⟩
    rcases hK.coupons.subset hq with ⟨hqG, hn⟩ | h
    · rcases cases_coupon hw hk hG hqG with ⟨-, h⟩ | ⟨h, -⟩
      · linarith [(abs_lt.1 (h p 1)).1, hp.2.2.2]
      · linarith [h p, hn p]
    · rw [mem_singleton_iff.1 h] at hp
      obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
      change flatCoupon _ _ _ _ ∈ columnBox (-2) (-1) at hp
      rw [he] at hp
      have := hp.2.2.1
      simp at this
      linarith [hy.2]
  · obtain ⟨d, hd, c, hc, hp, hn, -⟩ :=
      exists_lane_ribbon hw hk hG j (y := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨d, hK.ribbons.ge ⟨hd, ?_⟩, hp⟩
    rw [hn]
    have := hk.strictMono.monotone (show -(14 / 5) ≤ y by linarith [hy.1])
    rw [hk.farCoupon.2] at this
    linarith
  · obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
    rcases cases_ribbon hw hk hG hdG with ⟨-, h⟩ | ⟨h, -⟩ | ⟨j, y, c, hy, hc, hp, -, hf, hdir, hcol⟩
    · linarith [(abs_lt.1 (h 1)).1, hm.2.2.2]
    · linarith
    refine ⟨j, by rw [hp]; rfl, by rw [hp]; rfl, ?_, ⟨hcol, ?_⟩, ?_, ?_⟩
    · refine ⟨?_, ?_⟩ <;> simp only [coord, hf, hdir, PiLp.proj_apply] <;>
        generalize row.get j = e <;> rcases e with ⟨_, _ | _⟩ <;>
        simp [lineFraming, rowSign] <;> linarith
    · simp only [coord, hdir, PiLp.proj_apply]
      generalize row.get j = e
      rcases e with ⟨_, _ | _⟩ <;> simp [rowSign] <;> linarith
    · simp [coord, hdir]
    · simp [coord, hdir]

/-- Above and far below the near half there is nothing. -/
private theorem empty_nearHalf {g : CouponColour C [] row} (hK : IsNearHalf b G K row g) {a a' : ℝ}
    (h : a' ≤ -4 ∨ 1 ≤ a) :
    IsStraightRow (RibbonPicture.ofGraph K.1) ([] : List (C × Bool)) Fin.elim0 a a' := by
  have hpts : ∀ z ∈ (RibbonPicture.ofGraph K.1).points, z ∉ columnBox a a' := fun z hz hm => by
    have h4 := points_nearHalf hw hk hG hK ((RibbonPicture.points_ofGraph _).le hz)
    rcases h with h | h
    · have hz4 : -(16 / 5) ≤ z 1 := by
        rcases hz with ⟨d, hd, rfl⟩ | hz
        · obtain ⟨hdG, hn⟩ := hK.ribbons.subset hd
          rcases cases_ribbon hw hk hG hdG with ⟨-, h'⟩ | ⟨h', -⟩ | ⟨j, y, c, hy, -, hp, hn', -⟩
          · linarith [(abs_lt.1 (h' 1)).1]
          · linarith
          · show _ ≤ d.framed.proj 1
            rw [hp]
            by_contra hlt
            simp at hlt
            have := hk.strictMono (show y < -(14 / 5) by linarith)
            rw [hk.farCoupon.2] at this
            rw [hn'] at hn
            linarith
        · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
          rcases hK.coupons.subset hq with ⟨hqG, hn⟩ | h'
          · rcases cases_coupon hw hk hG hqG with ⟨-, h'⟩ | ⟨h', -⟩
            · linarith [(abs_lt.1 (h' p 1)).1]
            · linarith [h' p, hn p]
          · rw [mem_singleton_iff.1 h']
            obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
            show _ ≤ flatCoupon _ _ _ _ 1
            rw [he]
            simpa using hy.1
      linarith [hm.2.2.2]
    · rcases hz with ⟨d, hd, rfl⟩ | hz
      · obtain ⟨hdG, -⟩ := hK.ribbons.subset hd
        have h' := hm.2.2.1
        rcases cases_ribbon hw hk hG hdG with ⟨-, h''⟩ | ⟨h'', -⟩ | ⟨j, y, c, hy, -, hp, -⟩
        · linarith [(abs_lt.1 (h'' 1)).2]
        · linarith [(hK.ribbons.subset hd).2]
        · rw [show (fun d : Canon.Skein.RibbonPoint C (𝓡 3) E3 => d.framed.proj) d = _
            from hp] at h'
          simp at h'
          linarith [hy.2]
      · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hz
        rcases hK.coupons.subset hq with ⟨hqG, hn⟩ | h'
        · rcases cases_coupon hw hk hG hqG with ⟨-, h'⟩ | ⟨h', -⟩
          · linarith [(abs_lt.1 (h' p 1)).2, hm.2.2.1]
          · linarith [h' p, hn p]
        · rw [mem_singleton_iff.1 h'] at hm
          obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
          change flatCoupon _ _ _ _ ∈ columnBox a a' at hm
          rw [he] at hm
          have := hm.2.2.1
          simp at this
          linarith [hy.2]
  refine ⟨fun j => j.elim0, fun j => j.elim0, eq_empty_of_forall_notMem ?_, fun j => j.elim0,
    fun d hd hm => absurd hm (hpts _ (.inl ⟨d, hd, rfl⟩))⟩
  rintro q ⟨hq, p, hp⟩
  exact hpts _ (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩)) hp

/-- Above the cube the graph is empty. -/
private theorem empty_above :
    IsStraightRow (RibbonPicture.ofGraph G.1) ([] : List (C × Bool)) Fin.elim0 1
      (1 + 1 / 20) := by
  have hsub : columnBox 1 (1 + 1 / 20) ⊆ columnBox (-(16 / 15)) (16 / 15) :=
    columnBox_subset (by norm_num) (by norm_num)
  refine ⟨fun j => j.elim0, fun j => j.elim0, eq_empty_of_forall_notMem ?_, fun j => j.elim0,
    fun d hd hm => ?_⟩
  · rintro q ⟨hq, p, hp⟩
    rcases cases_coupon hw hk hG hq with ⟨-, h⟩ | ⟨-, h⟩
    · linarith [(abs_lt.1 (h p 1)).2, hp.2.2.1]
    · exact h p (hsub hp)
  · rcases cases_ribbon hw hk hG hd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, y, c, hy, -, hp, -⟩
    · linarith [(abs_lt.1 (h 1)).2, hm.2.2.1]
    · exact absurd (hsub hm) h
    · rw [hp] at hm
      have := hm.2.2.1
      simp at this
      linarith [hy.2]

/-- The graph is collared along the cube. -/
private theorem isCollared : RibbonTangle.IsCollared id G (1 / 20) := by
  refine RibbonTangle.isCollared_iff.2 ⟨by norm_num, fun d hd z hz he => ?_,
    fun q hq p z hz he => ?_⟩
  · change d.framed.proj = z at he
    subst he
    have hcol : ∀ y ∈ Icc (-(16 / 15) : ℝ) (16 / 15), d.framed.proj 1 = y →
        d.framed.proj ∈ columnBox (-(16 / 15)) (16 / 15) := fun y hy e =>
      ⟨hz 0, hz 2, e ▸ hy⟩
    rcases cases_ribbon hw hk hG hd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, y, c, hy, hc, hp, -, hf, hdir, -⟩
    · refine ⟨h 0, h 2, (abs_lt.1 (h 1)).2, fun hle => ?_⟩
      obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨-, hend⟩, -, -⟩ := hG.straight.straight d hd
        ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith⟩
      refine ⟨h2, (d.direction.2 : E3), (d.framed.2 : E3), by rw [mfderiv_id]; rfl,
        by rw [mfderiv_id]; rfl, fun h0' => ?_, hl0, hl⟩
      rw [show coord 1 d.direction = 0 from h0'] at hend
      simp at hend
    · exact absurd (hcol _ ⟨by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩
        rfl) h
    · have hj := abs_lane row.length j
      refine ⟨by rw [hp]; simp; linarith, by rw [hp]; simp, by rw [hp]; simp; linarith [hy.2],
        fun _ => ⟨by rw [hp]; rfl, (d.direction.2 : E3), (d.framed.2 : E3),
          by rw [mfderiv_id]; rfl, by rw [mfderiv_id]; rfl, ?_, ?_, ?_⟩⟩ <;>
        simp only [hdir, hf] <;>
        generalize row.get j = e <;> rcases e with ⟨_, _ | _⟩ <;> simp [lineFraming, rowSign] <;>
        first | exact hc.ne' | linarith
  · change q.1 p = z at he
    subst he
    rcases cases_coupon hw hk hG hq with ⟨-, h⟩ | ⟨-, h⟩
    · refine ⟨h p, not_le.1 fun hle => ?_⟩
      exact eq_empty_iff_forall_notMem.1 hG.straight.coupons _
        ⟨hq, p, hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith⟩
    · exact absurd ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1],
        by linarith [(abs_le.1 (hz 1)).2]⟩ (h p)

/-- Just below the cube and above it the far half is the graph. -/
private theorem restrict_farHalf_sides {f : CouponColour C row []} (hH : IsFarHalf b G H row f)
    {δ : ℝ} (hle : δ ≤ 1 / 20) :
    (RibbonPicture.ofGraph H.1).restrict (columnBox (-(1 + δ)) (-1)) =
        (RibbonPicture.ofGraph G.1).restrict (columnBox (-(1 + δ)) (-1)) ∧
      (RibbonPicture.ofGraph H.1).restrict (columnBox 1 (1 + δ)) =
        (RibbonPicture.ofGraph G.1).restrict (columnBox 1 (1 + δ)) := by
  have hsub : columnBox (-(1 + δ)) (-1) ⊆ columnBox (-(16 / 15)) (16 / 15) :=
    columnBox_subset (by linarith) (by norm_num)
  have hrowG : IsStraightRow (RibbonPicture.ofGraph G.1) row
      (fun j => legPlace row.length j - 1 / 2) (-(1 + δ)) (-1) :=
    hG.straight.mono (by linarith) (by norm_num)
  have htopG : IsStraightRow (RibbonPicture.ofGraph G.1) ([] : List (C × Bool)) Fin.elim0 1
      (1 + δ) := (empty_above hw hk hG).mono le_rfl (by linarith)
  constructor
  · refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨(hH.ribbons.subset hd.1).1, hd.2⟩,
      fun ⟨hd, hb⟩ => ⟨hH.ribbons.ge ⟨hd, ?_⟩, hb⟩⟩) (Set.ext fun q => ⟨?_, ?_⟩)
    · rcases cases_ribbon hw hk hG hd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, y, c, hy, -, hp, hn, -⟩
      · linarith [(_root_.abs_lt.1 (h 1)).1, hb.2.2.2]
      · exact absurd (hsub hb) h
      · rw [hn]
        have hy1 : y ≤ -1 := by
          have := hb.2.2.2
          rw [hp] at this
          simpa using this
        have := hk.strictMono.monotone hy1
        rw [hk.bottom] at this
        linarith
    · rintro ⟨hq, p, hp⟩
      rcases hH.coupons.subset hq with ⟨hqG, -⟩ | h
      · exact ⟨hqG, p, hp⟩
      · rw [mem_singleton_iff.1 h] at hp
        obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(9 / 10)) (h := 1 / 5) (by norm_num) p
        change flatCoupon _ _ _ _ ∈ columnBox _ _ at hp
        rw [he] at hp
        have := hp.2.2.2
        simp at this
        linarith [hy.1]
    · rintro ⟨hq, p, hp⟩
      exact (eq_empty_iff_forall_notMem.1 hrowG.coupons _ ⟨hq, p, hp⟩).elim
  · refine Prod.ext (Set.ext fun d => ⟨fun hd => ⟨(hH.ribbons.subset hd.1).1, hd.2⟩,
      fun hd => ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
    · obtain ⟨i, -⟩ := htopG.straight d hd.1 hd.2
      exact i.elim0
    · rintro ⟨hq, p, hp⟩
      rcases hH.coupons.subset hq with ⟨hqG, -⟩ | h
      · exact ⟨hqG, p, hp⟩
      · rw [mem_singleton_iff.1 h] at hp
        obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(9 / 10)) (h := 1 / 5) (by norm_num) p
        change flatCoupon _ _ _ _ ∈ columnBox _ _ at hp
        rw [he] at hp
        have := hp.2.2.1
        simp at this
        linarith [hy.2]
    · rintro ⟨hq, p, hp⟩
      exact (eq_empty_iff_forall_notMem.1 htopG.coupons _ ⟨hq, p, hp⟩).elim

/-- The far half draws its coupon in the cube. -/
private theorem isDrawing_farHalf {f : CouponColour C row []} (hH : IsFarHalf b G H row f) :
    IsDrawing ((RibbonPicture.ofGraph H.1).restrict closedBox)
      (SlicedTangle.couponDiagram (s := row) (t := []) f) := by
  rw [restrict_farHalf hw hk hG hH]
  exact isDrawing_straightCoupon (t := ([] : List (C × Bool))) f one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The halves are admissible.** -/
theorem IsFlatPicture.isAdmissibleGraph_halves {red : C → Prop} {I : ObjectProperty C}
    (hblue : ∀ a ∈ row, ¬ red a.1) {e₀ : C × Bool} (he₀ : e₀ ∈ row) (heI : I e₀.1)
    (hGA : IsAdmissibleGraph red I G) :
    (∀ {f : CouponColour C row []}, IsFarHalf b G H row f → IsAdmissibleGraph red I H) ∧
      ∀ {g : CouponColour C [] row}, IsNearHalf b G K row g → IsAdmissibleGraph red I K := by
  obtain ⟨j, hj⟩ := List.get_of_mem he₀
  have main : ∀ (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3),
      (∀ q ∈ (RibbonPicture.ofGraph S.1).coupons,
        q ∈ (RibbonPicture.ofGraph G.1).coupons ∨ ∀ a ∈ q.2.bottom ++ q.2.top, a ∈ row) →
      (∃ d ∈ (RibbonPicture.ofGraph S.1).ribbons, d.colour = e₀.1) →
      IsAdmissibleGraph red I S := by
    rintro S hc ⟨d, ⟨e, t, -, r, -, hd'⟩, hd⟩
    refine ⟨fun c a ha => ?_, e, ?_⟩
    · rcases hc _ ⟨c, rfl⟩ with ⟨c', hc'⟩ | h
      · have e' : G.1.label c' = S.1.label c := congrArg Prod.snd hc'
        exact hGA.1 c' a (e' ▸ ha)
      · exact hblue a (h a ha)
    · rw [hd'] at hd
      have hd'' : S.1.strandColour e = e₀.1 := hd
      rw [hd'']
      exact ⟨hblue e₀ he₀, heI⟩
  constructor
  · intro f hH
    refine main H (fun q hq => ?_) ?_
    · rcases hH.coupons.subset hq with ⟨hqG, -⟩ | h
      · exact .inl hqG
      · rw [mem_singleton_iff.1 h]
        exact .inr fun a ha => by simpa using ha
    · obtain ⟨d, hd, c, hc, hp, hn, -, -, hcol⟩ :=
        exists_lane_ribbon hw hk hG j (y := -1) (by norm_num)
      exact ⟨d, hH.ribbons.ge ⟨hd, by rw [hn, hk.bottom]; norm_num⟩, by rw [hcol, hj]⟩
  · intro g hK
    refine main K (fun q hq => ?_) ?_
    · rcases hK.coupons.subset hq with ⟨hqG, -⟩ | h
      · exact .inl hqG
      · rw [mem_singleton_iff.1 h]
        exact .inr fun a ha => by simpa using ha
    · obtain ⟨d, hd, c, hc, hp, hn, -, -, hcol⟩ :=
        exists_lane_ribbon hw hk hG j (y := -1) (by norm_num)
      exact ⟨d, hK.ribbons.ge ⟨hd, by rw [hn, hk.bottom]; norm_num⟩, by rw [hcol, hj]⟩

end Geometry

section Shift

variable {C : Type u} {Coupon : List (C × Bool) → List (C × Bool) → Type v}

/-- A square with vertical lines moved up by three. -/
private theorem map_heightShift_square {row : List (C × Bool)} (P : Fin row.length → ℝ)
    (l : CouponLabel C Coupon) :
    (RibbonPicture.map (Canon.Skein.heightShift 3) ((lineRibbons row P (Icc (-(14 / 5)) (-2)),
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 2), -(16 / 5), 0] 1 (2 / 5) p, l)}) :
        SpacePicture C Coupon) : SpacePicture C Coupon) =
      ((lineRibbons row P (Icc (1 / 5) 1),
        {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(1 / 2), -(1 / 5), 0] 1 (2 / 5) p, l)}) :
        SpacePicture C Coupon) := by
  have hshift : ∀ x y : ℝ, Canon.Skein.heightShift 3 (!₂[x, y, 0] : E3) = !₂[x, y + 3, 0] :=
    fun x y => by
    ext i
    fin_cases i <;> simp [Canon.Skein.heightShift]
  have hvec : ∀ (x y : ℝ) (v : E3), tangentMap (𝓡 3) (𝓡 3) (Canon.Skein.heightShift 3)
      (framedPoint !₂[x, y, 0] v) = framedPoint !₂[x, y + 3, 0] v := fun x y v => by
    refine (tangentMap_axisAffine _ _ _ v).trans ?_
    refine Bundle.TotalSpace.ext (hshift x y) (heq_of_eq ?_)
    show ((axisScale fun _ => 1) v : E3) = v
    ext i
    simp [axisScale_apply]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨_, ⟨i, y, hy, r, hr, rfl⟩, rfl⟩
    exact ⟨i, y + 3, ⟨by linarith [hy.1], by linarith [hy.2]⟩, r, hr,
      Prod.ext (hvec _ _ _) (Prod.ext (hvec _ _ _) rfl)⟩
  · rintro ⟨i, y, hy, r, hr, rfl⟩
    refine ⟨_, ⟨i, y - 3, ⟨by linarith [hy.1], by linarith [hy.2]⟩, r, hr, rfl⟩,
      Prod.ext ((hvec _ _ _).trans ?_) (Prod.ext ((hvec _ _ _).trans ?_) rfl)⟩ <;>
        rw [sub_add_cancel]
  · show _ '' _ = _
    rw [image_singleton]
    congr 1
    refine Prod.ext (funext fun p => ?_) rfl
    ext i
    fin_cases i <;> simp [Canon.Skein.heightShift, flatCoupon]
    ring

end Shift

section Near

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : RibbonGraphB.InManifold C M.orientation} {row : List (C × Bool)} {w k : ℝ → ℝ}
  {b : E3 → E3} {FX : E3 → M.carrier} {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G K : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- The near half, moved up, draws its coupon in the cube. -/
private theorem isDrawing_nearHalf (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) {g : CouponColour C [] row}
    (hK : IsNearHalf b G K row g) :
    IsDrawing
      ((((RibbonPicture.ofGraph K.1).restrict (columnBox (-4) (-2))).map
        (Canon.Skein.heightShift 3)) : SpacePicture C (CouponColour C))
      (SlicedTangle.couponDiagram (s := []) (t := row) g) := by
  rw [restrict_nearHalf_low hw hk hG hK, map_heightShift_square]
  have := isDrawing_straightCoupon (s := ([] : List (C × Bool))) g (c := -(1 / 2))
    one_pos (by norm_num) (by norm_num) (a' := -(1 / 5)) (b' := 1 / 5) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show lineRibbons ([] : List (C × Bool)) (portLane (-(1 / 2)) 1 ([] : List (C × Bool)).length)
    (Icc (-1) (-(1 / 5))) = ∅ from eq_empty_of_forall_notMem fun d ⟨i, _⟩ => i.elim0, empty_union,
    show (1 / 5 : ℝ) - -(1 / 5) = 2 / 5 by norm_num] at this
  exact this

end Near

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {R : Type w} [Field R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
  (tr : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[R] R)
  (htr : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    tr P (f ≫ g) = tr Q (g ≫ f))
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier}
  {TX : RibbonGraphB.InManifold C M.orientation} {row : List (C × Bool)} {w k : ℝ → ℝ}
  {b : E3 → E3} {FX : E3 → M.carrier} {F₁ : E3 → N₁.carrier} {F₂ : E3 → N₂.carrier}
  {G : ClosedGraph C}

include hj hI htr in
/-- **The value of a flat reading.**  With a link beyond the ball of radius four and one inside the
unit ball, the value of a flat reading is the sum over dual families of the row of the products of
those of the far halves with the first link and of the near halves with the second. -/
theorem IsFlatPicture.graphValue_split (hw : IsPlaceProfile row.length w) (hk : IsDepthProfile k)
    (hG : IsFlatPicture φ₁ φ₂ e₁ e₂ TX row w k b FX F₁ F₂ G) (hblue : ∀ a ∈ row, ¬ red a.1)
    {e₀ : C × Bool} (he₀ : e₀ ∈ row) (heI : I e₀.1) (hGA : IsAdmissibleGraph red I G)
    {A : Type*} [Fintype A] (x : A → (𝟙_ C ⟶ lineObj row)) (y : A → (lineObj row ⟶ 𝟙_ C))
    (hy : ∀ v : lineObj row ⟶ 𝟙_ C,
      v = ∑ n, tr ⟨lineObj row, prop_lineObj hI he₀ heI⟩ (v ≫ x n) • y n)
    {H K : A → ClosedGraph C} (hH : ∀ n, IsFarHalf b G (H n) row (y n))
    (hK : ∀ n, IsNearHalf b G (K n) row (x n))
    (L₁ L₂ : FramedLink (𝓡 3) E3) (c₁ : Fin L₁.numComponents → C)
    (c₂ : Fin L₂.numComponents → C) (hL₁ : ∀ z ∈ L₁.image, 4 < ‖b z‖)
    (hL₂ : ∀ z ∈ L₂.image, ‖b z‖ < 1) (hd₁ : Disjoint L₁.image G.1.image)
    (hd₁₂ : Disjoint L₂.image (RibbonValue.withLoops G L₁ c₁ hd₁).1.image) :
    ∃ (hdH : ∀ n, Disjoint L₁.image (H n).1.image) (hdK : ∀ n, Disjoint L₂.image (K n).1.image),
      graphValue j α red (fun P f => tr P f)
        (RibbonValue.withLoops (RibbonValue.withLoops G L₁ c₁ hd₁) L₂ c₂ hd₁₂) =
      ∑ n, graphValue j α red (fun P f => tr P f) (RibbonValue.withLoops (H n) L₁ c₁ (hdH n)) *
        graphValue j α red (fun P f => tr P f) (RibbonValue.withLoops (K n) L₂ c₂ (hdK n)) := by
  have hb10 : ∀ {z : E3}, z ∈ columnBox (-4) (16 / 15) → z ∈ closedBall (0 : E3) 10 :=
    fun {z} hz => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_three]
    nlinarith [abs_le.1 hz.1, abs_le.1 hz.2.1, hz.2.2.1, hz.2.2.2, sq_abs (z 0), sq_abs (z 2),
      abs_nonneg (z 0), abs_nonneg (z 2), hz.1, hz.2.1]
  have hsub : columnBox (-(16 / 15)) (16 / 15) ⊆ columnBox (-4) (16 / 15) :=
    columnBox_subset (by norm_num) le_rfl
  have hL₁col : Disjoint L₁.image (columnBox (-(16 / 15)) (16 / 15)) :=
    disjoint_left.2 fun z hz hm => by
      have h4 := hL₁ z hz
      rw [hG.coordinates (hb10 (hsub hm))] at h4
      linarith [mem_ball_zero_iff.1 (sumBox_mem_ball hw hk hm)]
  have hsubbox : (closedBox : Set E3) ⊆ columnBox (-(16 / 15)) (16 / 15) := fun z hz =>
    ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩
  have hL₁box : Disjoint L₁.image closedBox := hL₁col.mono_right hsubbox
  have hL₂box : L₂.image ⊆ Canon.Skein.modelBox := fun z hz => by
    obtain ⟨u, hu, he⟩ := closedBall_subset_sumBox hw hk (mem_closedBall_zero_iff.2 (hL₂ z hz).le)
    have hu' : u ∈ closedBall (0 : E3) 10 := hb10 ⟨(hu 0).le, (hu 2).le,
      by linarith [(_root_.abs_lt.1 (hu 1)).1], by linarith [(_root_.abs_lt.1 (hu 1)).2]⟩
    rwa [← hG.injective.1 ((hG.coordinates hu').trans he)]
  have hlane : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → y ∈ Icc (-5 : ℝ) (-(1 / 2)) →
      ‖b !₂[x, y, 0]‖ = 11 / 5 * -k y := fun hx hy => norm_apply_vertical hw hk hG hx hy
  have hdH : ∀ n, Disjoint L₁.image (H n).1.image := fun n => disjoint_left.2 fun z hz hm => by
    rw [← RibbonPicture.points_ofGraph] at hm
    rcases hm with ⟨d, hd, rfl⟩ | hm
    · exact disjoint_left.1 hd₁ hz
        (RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, ((hH n).ribbons.subset hd).1, rfl⟩)
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hm
      rcases (hH n).coupons.subset hq with ⟨hqG, -⟩ | h
      · exact disjoint_left.1 hd₁ hz
          (RibbonPicture.points_ofGraph G.1 ▸ .inr (mem_iUnion₂.2 ⟨q, hqG, p, rfl⟩))
      · refine disjoint_left.1 hL₁col hz ?_
        rw [mem_singleton_iff.1 h]
        obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(9 / 10)) (h := 1 / 5) (by norm_num) p
        show flatCoupon _ _ _ _ ∈ columnBox _ _
        rw [he]
        exact ⟨by simp; linarith, by simp, by simp; constructor <;> linarith [hy.1, hy.2]⟩
  have hdG₂ : Disjoint L₂.image G.1.image := hd₁₂.mono_right (by
    rw [RibbonValue.image_withLoops]; exact subset_union_right)
  have hdK : ∀ n, Disjoint L₂.image (K n).1.image := fun n => disjoint_left.2 fun z hz hm => by
    rw [← RibbonPicture.points_ofGraph] at hm
    rcases hm with ⟨d, hd, rfl⟩ | hm
    · exact disjoint_left.1 hdG₂ hz
        (RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d, ((hK n).ribbons.subset hd).1, rfl⟩)
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hm
      rcases (hK n).coupons.subset hq with ⟨hqG, -⟩ | h
      · exact disjoint_left.1 hdG₂ hz
          (RibbonPicture.points_ofGraph G.1 ▸ .inr (mem_iUnion₂.2 ⟨q, hqG, p, rfl⟩))
      · have hm := hL₂box hz
        rw [mem_singleton_iff.1 h] at hm
        obtain ⟨x, y, he, hx, hy⟩ := square_mem (a := -(16 / 5)) (h := 2 / 5) (by norm_num) p
        change flatCoupon _ _ _ _ ∈ Canon.Skein.modelBox at hm
        rw [he] at hm
        have := (_root_.abs_lt.1 (hm 1)).1
        simp at this
        linarith [hy.2]
  refine ⟨hdH, hdK, ?_⟩
  have hHA : ∀ n, IsAdmissibleGraph red I (H n) := fun n =>
    (hG.isAdmissibleGraph_halves hw hk (H := H n) (K := K n) hblue he₀ heI hGA).1 (hH n)
  have hKA : ∀ n, IsAdmissibleGraph red I (K n) := fun n =>
    (hG.isAdmissibleGraph_halves hw hk (H := H n) (K := K n) hblue he₀ heI hGA).2 (hK n)
  -- the collar
  set G₁ := RibbonValue.withLoops G L₁ c₁ hd₁
  set G₂ := RibbonValue.withLoops G₁ L₂ c₂ hd₁₂
  have hG₁box : (RibbonPicture.ofGraph G₁.1).restrict closedBox =
      (RibbonPicture.ofGraph G.1).restrict closedBox :=
    Lyubashenko.Bichrome.restrict_withLoops _ _ _ _ hL₁box
  obtain ⟨δ, hle, hcol⟩ := Lyubashenko.Bichrome.exists_isCollared_withLoops
    ((isCollared hw hk hG).of_restrict_eq (T := G₁) (by rw [image_id]; exact hG₁box)) L₂ hL₂box c₂
    hd₁₂
  have hδ := hcol.pos
  have hlowsub : columnBox (-(1 + δ)) (-1) ⊆ columnBox (-(16 / 15)) (16 / 15) :=
    columnBox_subset (by linarith) (by norm_num)
  have hhighsub : columnBox 1 (1 + δ) ⊆ columnBox (-(16 / 15)) (16 / 15) :=
    columnBox_subset (by norm_num) (by linarith)
  have hL₂low : Disjoint L₂.image (columnBox (-(1 + δ)) (-1)) :=
    (RibbonTangle.disjoint_column_cube (.inl le_rfl)).symm.mono_left hL₂box
  have hL₂high : Disjoint L₂.image (columnBox 1 (1 + δ)) :=
    (RibbonTangle.disjoint_column_cube (.inr le_rfl)).symm.mono_left hL₂box
  have hrowG : IsStraightRow (RibbonPicture.ofGraph G.1) row
      (fun j => legPlace row.length j - 1 / 2) (-(1 + δ)) (-1) :=
    hG.straight.mono (by linarith) (by norm_num)
  have htopG : IsStraightRow (RibbonPicture.ofGraph G.1) ([] : List (C × Bool)) Fin.elim0 1
      (1 + δ) := (empty_above hw hk hG).mono le_rfl (by linarith)
  have hunion : ∀ (S : ClosedGraph C) (hS : Disjoint L₂.image S.1.image) (U : Set E3),
      (RibbonPicture.ofGraph (RibbonValue.withLoops S L₂ c₂ hS).1).restrict U =
        ((RibbonPicture.ofGraph
          (L₂.toRibbonGraph (Coupon := CouponColour C) c₂).1).restrict U).union
          ((RibbonPicture.ofGraph S.1).restrict U) := fun S hS U => by
    simp only [RibbonValue.withLoops]
    rw [RibbonPicture.ofGraph_union, RibbonPicture.restrict_union]
  have hL₂K : ∀ {U : Set E3}, Disjoint U Canon.Skein.modelBox → Disjoint L₂.image U := fun hU =>
    hU.symm.mono_left hL₂box
  have hrow₁ : IsStraightRow (RibbonPicture.ofGraph G₂.1) row
      (fun i => legPlace row.length i - 1 / 2) (-(1 + δ)) (-1) :=
    Lyubashenko.Bichrome.isStraightRow_withLoops
      (Lyubashenko.Bichrome.isStraightRow_withLoops hrowG (hL₁col.mono_right hlowsub)) hL₂low
  have htop₁ : IsStraightRow (RibbonPicture.ofGraph G₂.1) ([] : List (C × Bool)) Fin.elim0 1
      (1 + δ) :=
    Lyubashenko.Bichrome.isStraightRow_withLoops
      (Lyubashenko.Bichrome.isStraightRow_withLoops htopG (hL₁col.mono_right hhighsub)) hL₂high
  have hHout : ∀ n, (RibbonPicture.ofGraph (RibbonValue.withLoops (H n) L₁ c₁ (hdH n)).1).restrict
      closedBoxᶜ = (RibbonPicture.ofGraph G₂.1).restrict closedBoxᶜ := fun n => by
    rw [show (RibbonPicture.ofGraph G₂.1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph G₁.1).restrict closedBoxᶜ from
      Lyubashenko.Bichrome.restrict_withLoops G₁ L₂ c₂ hd₁₂
        (hL₂K (disjoint_compl_left.mono_right RibbonTangle.modelBox_subset_closedBox))]
    simp only [G₁, RibbonValue.withLoops]
    rw [RibbonPicture.ofGraph_union, RibbonPicture.ofGraph_union, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union, restrict_farHalf_compl hw hk hG (hH n)]
  have hHin : ∀ n, IsDrawing
      ((RibbonPicture.ofGraph (RibbonValue.withLoops (H n) L₁ c₁ (hdH n)).1).restrict closedBox)
      (SlicedTangle.couponDiagram (s := row) (t := []) (y n)) := fun n => by
    rw [Lyubashenko.Bichrome.restrict_withLoops _ _ _ _ hL₁box]
    exact isDrawing_farHalf hw hk hG (hH n)
  have hKin : ∀ n, (RibbonPicture.ofGraph (RibbonValue.withLoops (K n) L₂ c₂ (hdK n)).1).restrict
      closedBox = (RibbonPicture.ofGraph G₂.1).restrict closedBox := fun n => by
    rw [hunion, show (RibbonPicture.ofGraph G₂.1).restrict closedBox = _ from hunion G₁ hd₁₂ _,
      restrict_nearHalf hw hk hG (hK n), hG₁box]
  have hKimage : ∀ n, (RibbonValue.withLoops (K n) L₂ c₂ (hdK n)).1.image ⊆ columnBox (-4) 1 :=
    fun n => by
    rw [RibbonValue.image_withLoops]
    exact union_subset (hL₂box.trans fun z hz => ⟨(hz 0).le, (hz 2).le,
      by linarith [(_root_.abs_lt.1 (hz 1)).1], (_root_.abs_lt.1 (hz 1)).2.le⟩)
      (points_nearHalf hw hk hG (hK n))
  have hKlow : ∀ n, IsDrawing
      ((((RibbonPicture.ofGraph (RibbonValue.withLoops (K n) L₂ c₂ (hdK n)).1).restrict
        (columnBox (-4) (-2))).map (Canon.Skein.heightShift 3)) : SpacePicture C (CouponColour C))
      (SlicedTangle.couponDiagram (s := []) (t := row) (x n)) := fun n => by
    rw [Lyubashenko.Bichrome.restrict_withLoops _ _ _ _
      (hL₂K (RibbonTangle.disjoint_column_cube (.inl (by norm_num))))]
    exact isDrawing_nearHalf hw hk hG (hK n)
  refine Lyubashenko.Bichrome.graphValue_eq_sum_mul_of_cube (s := row) (p := fun i =>
      legPlace row.length i - 1 / 2) hj hI tr htr hblue he₀ heI x y hy
    ((hGA.withLoops _ _ _).withLoops _ _ _) hδ hcol hrow₁ htop₁
    _ _ (fun n => (hHA n).withLoops _ _ _) (fun n => (hKA n).withLoops _ _ _)
    hHout hHin
    (fun n => Lyubashenko.Bichrome.isStraightRow_withLoops (hrowG.congr
      (restrict_farHalf_sides hw hk hG (hH n) hle).1)
      (hL₁col.mono_right hlowsub))
    (fun n => Lyubashenko.Bichrome.isStraightRow_withLoops (htopG.congr
      (restrict_farHalf_sides hw hk hG (hH n) hle).2)
      (hL₁col.mono_right hhighsub))
    hKin hKimage hKlow (fun n => ⟨?_, ?_, ?_⟩)
  · exact Lyubashenko.Bichrome.isStraightRow_withLoops
      (empty_nearHalf hw hk hG (hK n) (.inl le_rfl))
      (hL₂K (RibbonTangle.disjoint_column_cube (.inl (by norm_num))))
  · exact Lyubashenko.Bichrome.isStraightRow_withLoops (straight_nearHalf hw hk hG (hK n))
      (hL₂K (RibbonTangle.disjoint_column_cube (.inl le_rfl)))
  · exact Lyubashenko.Bichrome.isStraightRow_withLoops
      (empty_nearHalf hw hk hG (hK n) (.inr le_rfl))
      (hL₂K (RibbonTangle.disjoint_column_cube (.inr le_rfl)))

end Value

end DGGPR.SphereSum

end
