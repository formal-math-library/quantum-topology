/-
The piece in the middle of the cut interval in the uncut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.Existence.PieceChange
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripNet

/-!
# The piece in the middle of the interval

The edge passes the middle of the strip inside a rectangle which it enters and leaves across the
lower side: that rectangle is the coupon of the pairing.

## Main definitions

* `DefectTQFT.FRS.middleAngle`: the two directions of the edge at the middle.

## Main results

* `DefectTQFT.FRS.IsChordCollar.exists_chordMiddle`: the piece.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open RibbonGraphB (outward unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar dir box)

/-- The two directions of the edge at the middle, ahead and back. -/
def middleAngle : Fin 2 → ℝ := ![0, π]

theorem injective_dir_middleAngle : Function.Injective fun j => dir (middleAngle j) := by
  intro i j h
  have e0 := congrArg (fun v : Plane => v 0) h
  fin_cases i <;> fin_cases j <;> simp [middleAngle] at e0 ⊢ <;> linarith

/-- The rays at the middle are the straight line. -/
theorem mem_middleRays_iff {z : Plane}
    (hz : z ∈ closedBall (!₂[10, 0] : Plane) (5 / 2)) :
    z ∈ Net.rays !₂[10, 0] (fun j (_ : ℝ) => middleAngle j) (5 / 2) ↔
      |-10 + 1 * z 0| = 10 ∨ z 1 = 0 := by
  have hd := mem_closedBall.1 hz
  have h0 := (PiLp.dist_apply_le (p := 2) z (!₂[10, 0] : Plane) 0).trans hd
  simp only [Matrix.cons_val_zero, Real.dist_eq] at h0
  obtain ⟨h0a, h0b⟩ := abs_le.1 h0
  have hne : |-10 + 1 * z 0| ≠ 10 := fun h => by
    rcases (abs_eq (by norm_num)).1 h with h | h <;> linarith
  simp only [hne, false_or]
  constructor
  · intro hm
    rcases mem_insert_iff.1 hm with rfl | hm
    · rfl
    obtain ⟨j, ρ, -, rfl⟩ := mem_iUnion.1 hm
    fin_cases j <;> simp [polar, middleAngle]
  · intro h
    refine mem_insert_of_mem _ (mem_iUnion.2 ?_)
    rcases le_total 10 (z 0) with hs | hs
    · refine ⟨0, z 0 - 10, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [polar, middleAngle, h]
    · refine ⟨1, 10 - z 0, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [polar, middleAngle, h]

namespace IsEdgeHeight

variable {e : ℝ → ℝ} (he : IsEdgeHeight e)

include he

/-- **The edge at the middle**: over the rectangle it is inside between `±1/2`. -/
theorem middle :
    edgeHeightFrom e true (1 / 2) = 14 ∧ edgeHeightFrom e true (-(1 / 2)) = 14 ∧
      deriv e (41 / 2) < 0 ∧ 0 < deriv e (39 / 2) ∧
      (∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), edgeHeightFrom e true t ∈ Ioo (14 : ℝ) 16) ∧
      ∀ t : ℝ, |t| ∈ Ioc (1 / 2 : ℝ) (3 / 2) → edgeHeightFrom e true t < 14 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.atPair
  simp only [edgeHeightFrom, show side true = 1 from rfl, _root_.one_mul]
  refine ⟨?_, ?_, h4, h3, fun t ht => ?_, fun t ht => ?_⟩
  · norm_num [h2]
  · norm_num [h1]
  · have := h5 (20 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    constructor <;> linarith [this.1, this.2]
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      linarith [h7 (20 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    · rw [abs_of_nonpos h] at ht
      linarith [h6 (20 + t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]

end IsEdgeHeight

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ b : ℝ}

namespace IsChordCollar

variable (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hf : IsIntervalCollar X f ε M N) (hb : b ∈ Ioc 0 (φ₁ / 100))
  {e : ℝ → ℝ} {G : Set X.carrier}
  (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
    ∃ u ∈ Icc (10 : ℝ) 30, c.push (f z) = f (stripPoint b (u, e u))))
  (he : IsEdgeHeight e)

include hc hr hφ₁ hf hb hG he in
omit [RightRigidCategory C] in
/-- **The piece in the middle of the interval.** -/
theorem exists_chordMiddle :
    ∃ (W : Disc X.carrier) (P : Piece c G (stripRegion c f b true (-3) 3) ∅ W.centrePt W
        (fun j (_ : ℝ) => middleAngle j)),
      W.centre = !₂[10, 0] ∧ W.radius = 5 / 2 ∧
      Net.IsStar G W (fun j (_ : ℝ) => middleAngle j) ∧
      c.push W.centrePt = f (stripPoint b (20, e 20)) ∧
      W.carrier ⊆ stripRegion c f b true (-3) 3 ∧ P.part.HasTwists ∧
      IsEmpty P.part.Inner ∧ (∀ j, P.a j = 1 / 2) ∧ (∀ j, P.out j = false) ∧
      (∀ d, ∀ q ∈ unitSquare, P.part.plaque d q =
        stripDraw f b true !₂[3 * q.1 - 3 / 2, 14 + 2 * q.2]) ∧
      ∀ z ∈ closedBall (!₂[10, 0] : Plane) (5 / 2) ∩ Net.upper,
        c.push (W.coord.symm z) =
          stripDraw f b true (edgeShear (edgeHeightFrom e true) (-10) 1 z) := by
  obtain ⟨hm1, hm2, hd1, hd2, hin, hout⟩ := he.middle
  set h := edgeHeightFrom e true with hh
  obtain ⟨W, hWc, hWR, hS, hWpush⟩ := hc.exists_edgeDisc hr hφ₁ hf hb hG he true
    (q := -10) (s := 1) (p₀ := 10) (_root_.one_mul 1) (Or.inr (by norm_num))
    (fun t ht _ => by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      have h3 : |(-10 : ℝ) + 1 * t| < 10 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact ⟨h3.le, iff_of_false h3.ne (by linarith)⟩)
    two_pos middleAngle (fun _ h => absurd h (by norm_num)) injective_dir_middleAngle
    fun z hz => mem_middleRays_iff hz.1
  rw [← hh] at hWpush
  have hcar : ∀ {x}, x ∈ W.carrier → ∃ z ∈ closedBall (!₂[10, 0] : Plane) (5 / 2) ∩ Net.upper,
      W.coord.symm z = x := fun {x} hx => by
    rwa [W.carrier_eq_image, hWc, hWR] at hx
  have hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hcar hx
    rw [← ModelWithCorners.compl_boundary]
    obtain ⟨hp, h0, h1⟩ := hWpush z hz
    intro hb'
    have h2 := (hc.mem_iff hr hφ₁ hf hb hG he hp h0 h1).2.1 hb'
    simp only [edgeShear, Matrix.cons_val_zero] at h2
    have hd := (PiLp.dist_apply_le (p := 2) z (!₂[10, 0] : Plane) 0).trans (mem_closedBall.1 hz.1)
    simp only [Matrix.cons_val_zero, Real.dist_eq] at hd
    obtain ⟨hd3, hd4⟩ := abs_le.1 hd
    rcases (abs_eq (by norm_num)).1 h2 with h3 | h3 <;> linarith
  have hcarU : W.carrier ⊆ stripRegion c f b true (-3) 3 := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hcar hx
    obtain ⟨hp, -, h1⟩ := hWpush z hz
    refine mem_stripRegion hp ?_ h1
    have hd := (PiLp.dist_apply_le (p := 2) z (!₂[10, 0] : Plane) 0).trans (mem_closedBall.1 hz.1)
    simp only [Matrix.cons_val_zero, Real.dist_eq] at hd
    obtain ⟨hd3, hd4⟩ := abs_le.1 hd
    simp only [edgeShear, Matrix.cons_val_zero]
    constructor <;> linarith
  have hhs : ContDiff ℝ ∞ h := he.contDiff_from true
  set g : Plane → Plane := fun x => !₂[10 + x 0, (15 - x 1 - h (x 0)) / 20] with hg
  set g' : Plane → Plane := fun z => !₂[z 0 - 10, 15 - h (z 0 - 10) - 20 * z 1] with hg'
  have hgs : ContDiff ℝ ∞ g := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun x : Plane => 10 + x 0
      fun_prop
    · show ContDiff ℝ ∞ fun x : Plane => (15 - x 1 - h (x 0)) / 20
      exact ((contDiff_const.sub (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiff).sub
        (hhs.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff)).div_const 20
  have hgs' : ContDiff ℝ ∞ g' := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · show ContDiff ℝ ∞ fun z : Plane => z 0 - 10
      fun_prop
    · show ContDiff ℝ ∞ fun z : Plane => 15 - h (z 0 - 10) - 20 * z 1
      exact (contDiff_const.sub (hhs.comp (by fun_prop))).sub (by fun_prop)
  have hl : Function.LeftInverse g' g := fun x => by
    ext i
    fin_cases i <;> simp [hg, hg']
    ring
  have hr' : Function.RightInverse g' g := fun z => by
    ext i
    fin_cases i <;> simp [hg, hg']
    ring
  have hball : MapsTo g (box (8 / 5) (11 / 10)) (ball W.centre W.radius) := fun x hx => by
    obtain ⟨hx0, hx1⟩ := hx
    rw [hWc, hWR, mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)]
    simp only [Fin.sum_univ_two, hg, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq,
      sq_abs, add_sub_cancel_left, sub_zero]
    obtain ⟨h1, h2⟩ := abs_le.1 hx0
    obtain ⟨h3, h4⟩ := abs_le.1 hx1
    obtain ⟨h5, h6⟩ := abs_lt.1 (he.abs_from_lt true (x 0))
    rw [← hh] at h5 h6
    have h7 : x 0 ^ 2 ≤ (8 / 5) ^ 2 := by nlinarith
    have h8 : ((15 - x 1 - h (x 0)) / 20) ^ 2 ≤ (351 / 200) ^ 2 := by nlinarith
    linarith
  have hray : ∀ ρ : ℝ, g' (polar W.centre ρ (middleAngle 0)) = !₂[ρ, 15 - h ρ] ∧
      g' (polar W.centre ρ (middleAngle 1)) = !₂[-ρ, 15 - h (-ρ)] := fun ρ => by
    constructor <;> ext i <;> fin_cases i <;>
      simp [hg', hWc, polar, middleAngle]
  set xs : Fin 2 → ℝ := ![1 / 2, -(1 / 2)] with hxs
  have hcross : ∀ j, g' (polar W.centre (1 / 2) (middleAngle j)) = !₂[xs j, 1] := fun j => by
    fin_cases j
    · refine (hray _).1.trans ?_
      rw [hm1]
      norm_num [hxs]
    · refine (hray _).2.trans ?_
      rw [hm2]
      norm_num [hxs]
  have htrans : ∀ j, 0 < derivWithin (fun ρ => g' (polar W.centre ρ (middleAngle j)))
      (Icc 0 W.radius) (1 / 2) 1 := fun j => by
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < W.radius by rw [hWR]; norm_num) (1 / 2)
      ⟨by norm_num, by rw [hWR]; norm_num⟩
    have hd : ∀ (y : ℝ → Plane), DifferentiableAt ℝ y (1 / 2) → ∀ d : ℝ,
        HasDerivAt (fun ρ => y ρ 1) d (1 / 2) → derivWithin y (Icc 0 W.radius) (1 / 2) 1 = d := by
      intro y hy d hd
      rw [hy.derivWithin hu]
      have hp : HasFDerivAt (fun z : Plane => z 1)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)) (y (1 / 2)) :=
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt
      exact (hp.comp_hasDerivAt (1 / 2) hy.hasDerivAt).unique hd
    have hdiff : ∀ φ : ℝ, DifferentiableAt ℝ (fun ρ => g' (polar W.centre ρ φ)) (1 / 2) :=
      fun φ => (hgs'.differentiable (by simp) _).comp _ (by unfold polar; fun_prop)
    fin_cases j
    · rw [hd _ (hdiff _) (-deriv e (41 / 2))]
      · linarith
      · have h1 := (he.hasDerivAt_from true (1 / 2)).const_sub (15 : ℝ)
        rw [← hh] at h1
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun ρ => ?_)
        · norm_num [side]
        · show g' (polar W.centre ρ (middleAngle 0)) 1 = 15 - h ρ
          rw [(hray ρ).1]
          simp
    · rw [hd _ (hdiff _) (deriv e (39 / 2))]
      · exact hd2
      · have h0 := (he.hasDerivAt_from true (-(1 / 2))).comp (1 / 2 : ℝ) (hasDerivAt_neg (1 / 2))
        have h1 := h0.const_sub (15 : ℝ)
        rw [← hh] at h1
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun ρ => ?_)
        · norm_num [side]
        · show g' (polar W.centre ρ (middleAngle 1)) 1 = 15 - h (-ρ)
          rw [(hray ρ).2]
          simp
  obtain ⟨P, hPa, hPout, hPpl, hPin⟩ := exists_piece_square c hS hint true rfl hgs hgs' hl hr'
    (L := 3 / 2) (h := 1) (L' := 8 / 5) (h' := 11 / 10) (by norm_num) one_pos (by norm_num)
    (by norm_num) (a := fun _ => 1 / 2) (x := xs) hball
    (fun _ => by rw [hWR]; constructor <;> norm_num)
    (fun j => by fin_cases j <;> norm_num [hxs, abs_lt])
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [hxs] at hij ⊢ <;> norm_num at hij)
    hcross
    (fun j ρ hρ => by
      have hρ0 := hρ.1
      have hρ1 : ρ < 1 / 2 := hρ.2
      fin_cases j
      · obtain ⟨h1, h2⟩ := hin ρ ⟨by linarith, hρ1⟩
        simp only [Fin.zero_eta, (hray ρ).1, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · obtain ⟨h1, h2⟩ := hin (-ρ) ⟨by linarith, by linarith⟩
        simp only [Fin.mk_one, (hray ρ).2, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    (fun j ρ hρ hmem => by
      have hρ0 : 1 / 2 < ρ := hρ.1
      obtain ⟨hb0, hb1⟩ := hmem
      fin_cases j
      · simp only [Fin.zero_eta, (hray ρ).1, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
        linarith [hout ρ ⟨by rw [abs_of_pos (by linarith)]; exact hρ0, hb0⟩, (abs_le.1 hb1).2]
      · simp only [Fin.mk_one, (hray ρ).2, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
        linarith [hout (-ρ) ⟨by rw [abs_neg, abs_of_pos (by linarith)]; exact hρ0, hb0⟩,
          (abs_le.1 hb1).2])
    htrans
  have hbox : ∀ q ∈ unitSquare, ∀ s : ℝ, |s| = 1 →
      c.push (W.coord.symm (g (boxSquare (3 / 2) 1 s (outward (!true)) q))) =
        stripDraw f b true (affineSquare !₂[-(3 / 2 * s), 14] !₂[3 * s, 0] !₂[0, 2] q) := by
    intro q hq s hs
    have hz : boxSquare (3 / 2) 1 s (outward (!true)) q ∈ box (8 / 5) (11 / 10) := by
      obtain ⟨h1, h2⟩ := abs_boxSquare hs (show |outward (!true)| = 1 by simp [outward])
        (show (0 : ℝ) < 3 / 2 by norm_num) one_pos q
      obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hq
      have e1 : |2 * q.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |2 * q.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩
    have hw : g (boxSquare (3 / 2) 1 s (outward (!true)) q) ∈
        closedBall (!₂[10, 0] : Plane) (5 / 2) ∩ Net.upper := by
      refine ⟨hWc ▸ hWR ▸ ball_subset_closedBall (hball hz), ?_⟩
      show (0 : ℝ) ≤ g (boxSquare (3 / 2) 1 s (outward (!true)) q) 0
      simp only [hg, Matrix.cons_val_zero]
      linarith [(abs_le.1 hz.1).1]
    rw [(hWpush _ hw).1]
    congr 1
    ext i
    fin_cases i <;> simp [hg, edgeShear, boxSquare_apply, affineSquare, outward] <;> ring
  have hplaque : ∀ d, ∀ q ∈ unitSquare, P.part.plaque d q =
      stripDraw f b true !₂[3 * q.1 - 3 / 2, 14 + 2 * q.2] := by
    intro d
    obtain ⟨s, hs, hq⟩ := hPpl d
    obtain ⟨hD, hpos⟩ := stripDrawing hφ₁ hf hb true
    set Q := affineSquare !₂[-(3 / 2 * s), 14] !₂[3 * s, 0] !₂[0, 2] with hQ
    have heq : EqOn (P.part.plaque d) (stripDraw f b true ∘ Q) unitSquare := fun q hmem =>
      (hq q hmem).trans (hbox q hmem s hs)
    have hQw : MapsTo Q unitSquare stripWindow := fun q hmem => by
      obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hmem
      have h0 : |Q q 0| = 3 / 2 * |2 * q.1 - 1| := by
        rw [show Q q 0 = 3 / 2 * s * (2 * q.1 - 1) by simp [hQ, affineSquare]; ring,
          abs_mul, abs_mul, hs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), _root_.mul_one]
      refine ⟨?_, ?_⟩
      · rw [h0]
        linarith [abs_le.2 (⟨by linarith, by linarith⟩ : -1 ≤ 2 * q.1 - 1 ∧ 2 * q.1 - 1 ≤ 1)]
      · rw [show Q q 1 = 14 + 2 * q.2 by simp [hQ, affineSquare]; ring, abs_lt]
        constructor <;> linarith
    have hq0 : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
    have hp := P.part.plaque_positive d _ hq0
    have hsd : ∀ v, squareDeriv (P.part.plaque d) (1 / 2, 1 / 2) v =
        squareDeriv (stripDraw f b true ∘ Q) (1 / 2, 1 / 2) v := fun v => by
      unfold squareDeriv
      rw [mfderivWithin_congr heq (heq hq0)]
      rfl
    rw [hsd, hsd, hD.squareDeriv_affineSquare hQw hq0, hD.squareDeriv_affineSquare hQw hq0,
      heq hq0] at hp
    have harea := (hpos _ (hQw hq0) _ _).1 hp
    simp [area] at harea
    have hs1 : s = 1 := by
      rcases (abs_eq zero_le_one).1 hs with h1 | h1
      · exact h1
      · linarith
    intro q hmem
    rw [heq hmem, Function.comp_apply, hQ, hs1]
    congr 1
    ext i
    fin_cases i <;> simp [affineSquare] <;> ring
  refine ⟨W, P.enlarge (W.openPart_subset_carrier.trans hcarU), hWc, hWR, hS, ?_, hcarU, ?_,
    hPin, fun j => congrFun hPa j, hPout, hplaque, fun z hz => (hWpush z hz).1⟩
  · have hc0 : (!₂[10, 0] : Plane) ∈ closedBall (!₂[10, 0] : Plane) (5 / 2) ∩ Net.upper :=
      ⟨mem_closedBall_self (by norm_num), show (0 : ℝ) ≤ 10 by norm_num⟩
    rw [Disc.centrePt, hWc, (hWpush _ hc0).1]
    simp [stripDraw, edgeShear, hh, edgeHeightFrom, side]
  · exact Piece.hasTwists _ fun β hβ => by
      have h1 := hint (W.openPart_subset_carrier W.centrePt_mem_openPart)
      rw [← ModelWithCorners.compl_boundary] at h1
      exact h1 (hβ ▸ X.bdryPt_boundary β)

end IsChordCollar

end DefectTQFT.FRS

end
