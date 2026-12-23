/-
The two-point drawing carried into the tube about the diameter of the ball.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Diagram
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Squeeze

/-!
# The two-point drawing in the tube

The plane of the disc, squeezed towards its vertical axis, is the middle plane of the tube about
the diameter of the ball.  The curves and squares of the two-point drawing give so a drawing in the
cube with two ends on the top face.

## Main definitions

* `DefectTQFT.TwoPointFilling.place`: the parameters in the tube of a point of the plane.
* `DefectTQFT.TwoPointFilling.tubeDiagram`: the drawing.
-/

open CategoryTheory MonoidalCategory CGP.UnitBall RibbonGraphB Set Filter
open DefectTQFT.TwoPointDisc DefectTQFT.ArcBall
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.TwoPointFilling

/-- The parameters in the tube of the point of the plane with the given coordinates. -/
def place (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2 * stretchFactor (-(p.1 / 3)), 0, -(p.1 / 3))

/-- The point of the cube. -/
def draw (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cupTube (place p)

/-- The points of the disc that are drawn: near the centre or on the axis. -/
def drawn : Set (ℝ × ℝ) :=
  {p | lenSq p ≤ 1 / 10 ∨ p.1 = 0 ∧ |p.2| ≤ 1}

theorem contDiff_place : ContDiff ℝ ∞ place := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => -(p.1 / 3) := by fun_prop
  exact (contDiff_snd.mul (contDiff_stretchFactor.comp h)).prodMk (contDiff_const.prodMk h)

theorem contDiff_draw : ContDiff ℝ ∞ draw := contDiff_cupTube.comp contDiff_place

theorem stretchFactor_zero : stretchFactor 0 = 1 := by simp [stretchFactor]

theorem place_axis (y : ℝ) : place (0, y) = (y, 0, 0) := by
  simp [place, stretchFactor_zero]

/-- Near the centre the stretch undoes the bend of the tube. -/
theorem place_bounds {p : ℝ × ℝ} (h : lenSq p ≤ 1 / 10) :
    |(place p).1| ≤ 3 / 8 ∧ (place p).2.2 ^ 2 < (1 / 8) ^ 2 ∧
      (place p).1 * Real.sqrt (1 - (place p).2.2 ^ 2) = p.2 := by
  have h' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 10 := h
  set w := -(p.1 / 3) with hw
  have hw2 : w ^ 2 ≤ 1 / 90 := by rw [hw]; nlinarith [sq_nonneg p.2]
  have habs : |w| ≤ 1 / 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hf : stretchFactor w = (Real.sqrt (1 - w ^ 2))⁻¹ := by
    rw [stretchFactor, bendCap_of_abs_le habs, mul_one]
  have hs : 25 / 26 ≤ Real.sqrt (1 - w ^ 2) := (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hf' : stretchFactor w ≤ 26 / 25 := by
    rw [hf]
    calc (Real.sqrt (1 - w ^ 2))⁻¹ ≤ (25 / 26 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs
      _ = 26 / 25 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · show |p.2 * stretchFactor w| ≤ 3 / 8
    have hy : |p.2| ≤ 1 / 3 := abs_le.2
      ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
    rw [abs_mul, abs_of_pos (stretchFactor_pos _)]
    nlinarith [stretchFactor_pos w, abs_nonneg p.2]
  · show w ^ 2 < (1 / 8) ^ 2
    linarith
  · show p.2 * stretchFactor w * Real.sqrt (1 - w ^ 2) = p.2
    rw [hf, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]

theorem place_mem {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) : place p ∈ tubeDomain := by
  rcases hp with hp | ⟨hx, -⟩
  · obtain ⟨h1, h2, -⟩ := place_bounds hp
    exact ⟨lt_of_le_of_lt h1 (by norm_num), by
      show (0 : ℝ) ^ 2 + (place p).2.2 ^ 2 < (1 / 8) ^ 2
      simpa using h2⟩
  · obtain ⟨x, y⟩ := p
    obtain rfl : x = 0 := hx
    rw [place_axis]
    have hy : y ^ 2 < 1 := by simpa [lenSq] using h
    exact axis_mem (by rwa [← sq_lt_one_iff_abs_lt_one])

/-- In the turned ball the drawn point is the squeezed one. -/
theorem rotation_lineTube_place {p : ℝ × ℝ} (hp : p ∈ drawn) :
    rotation (lineTube (place p)) = ((squeeze p).1, 0, (squeeze p).2) := by
  rcases hp with hp | ⟨hx, -⟩
  · obtain ⟨h1, -, h3⟩ := place_bounds hp
    have h0 : (place p).2.1 = 0 := rfl
    rw [lineTube_of_abs_le h1, h0, ArcBall.rotation_apply,
      squeeze_of_le (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4 from le_trans hp (by norm_num))]
    have h3' : (place p).1 * Real.sqrt (1 - (0 : ℝ) ^ 2 - (place p).2.2 ^ 2) = p.2 := by
      simpa using h3
    rw [h3']
    simp [place]
  · obtain ⟨x, y⟩ := p
    obtain rfl : x = 0 := hx
    rw [place_axis, lineTube_axis, squeeze_axis, ArcBall.rotation_apply]
    simp

theorem place_injective : Function.Injective place := fun p q h => by
  simp only [place, Prod.mk.injEq] at h
  obtain ⟨h1, -, h2⟩ := h
  have hx : p.1 = q.1 := by linarith
  refine Prod.ext hx ?_
  rw [hx] at h1
  exact mul_right_cancel₀ (stretchFactor_pos _).ne' h1

/-- The differential of the parameters. -/
theorem fderiv_place (p v : ℝ × ℝ) :
    fderiv ℝ place p v =
      (v.2 * stretchFactor (-(p.1 / 3)) + p.2 * (deriv stretchFactor (-(p.1 / 3)) * (-(v.1 / 3))),
        0, -(v.1 / 3)) := by
  have hw : HasFDerivAt (fun q : ℝ × ℝ => -(q.1 / 3))
      (-((1 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (1 / 3 : ℝ)).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    simp only [Pi.neg_apply]
    ring
  have hs := ((contDiff_stretchFactor.differentiable (by simp) (-(p.1 / 3))).hasDerivAt).comp_hasFDerivAt
    p hw
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hs).prodMk
    ((hasFDerivAt_const (0 : ℝ) p).prodMk hw)
  rw [(show HasFDerivAt place _ p from h).fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem hasFDerivAt_draw (p : ℝ × ℝ) :
    HasFDerivAt draw ((fderiv ℝ cupTube (place p)).comp (fderiv ℝ place p)) p :=
  ((contDiff_cupTube.differentiable (by simp)) _).hasFDerivAt.comp p
    ((contDiff_place.differentiable (by simp)) p).hasFDerivAt

theorem fderiv_draw (p v : ℝ × ℝ) :
    fderiv ℝ draw p v = fderiv ℝ cupTube (place p) (fderiv ℝ place p v) := by
  rw [(hasFDerivAt_draw p).fderiv]
  rfl

theorem fderiv_place_injective (p : ℝ × ℝ) : Function.Injective (fderiv ℝ place p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_place] at hv
  simp only [Prod.mk_eq_zero] at hv
  obtain ⟨h1, -, h2⟩ := hv
  have hx : v.1 = 0 := by linarith
  rw [hx] at h1
  simp [(stretchFactor_pos _).ne'] at h1
  exact Prod.ext hx h1

/-- The drawing has the framing across its plane. -/
theorem fderiv_draw_independent {p v : ℝ × ℝ} (hp : p ∈ drawn) (hv : v ≠ 0)
    (hb : lenSq p < 1 ∨ v.1 = 0 ∧ v.2 ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ draw p v, ((0, 1, 0) : ℝ × ℝ × ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  suffices ha : a = 0 by
    subst ha
    simp [Prod.ext_iff] at hab
    exact ⟨rfl, hab⟩
  rcases lt_or_ge (lenSq p) 1 with hlt | hge
  · have hk : fderiv ℝ cupTube (place p) (a • fderiv ℝ place p v + b • (0, 1, 0)) = 0 := by
      rw [map_add, map_smul, map_smul, fderiv_cupTube_two, ← fderiv_draw]
      exact hab
    have h0 := injective_of_det3_pos _ (det3_fderiv_cupTube_pos (place_mem hp hlt))
      (hk.trans (map_zero _).symm)
    by_contra ha
    refine hv (fderiv_place_injective p ?_)
    rw [fderiv_place] at h0 ⊢
    simp [Prod.ext_iff, ha] at h0 ⊢
    exact ⟨h0.1, h0.2.2⟩
  · obtain ⟨hv1, hv2⟩ := hb.resolve_left (not_lt.2 hge)
    rcases hp with hp | ⟨hx, hy⟩
    · linarith
    obtain ⟨x, y⟩ := p
    obtain rfl : x = 0 := hx
    have hy1 : |y| = 1 := by
      refine le_antisymm hy ?_
      have : 1 ≤ y ^ 2 := by simpa [lenSq] using hge
      nlinarith [abs_nonneg y, sq_abs y]
    have e3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hab
    have hd : deriv bendCap y = 0 := by
      have e : bendCap =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(continuous_abs.tendsto y).eventually
          (Ioi_mem_nhds (show 1 / 2 < |y| by rw [hy1]; norm_num))] with x hx
        exact bendCap_of_le_abs (le_of_lt hx)
      rw [e.deriv_eq, deriv_const]
    have hshift : shift y = y := by
      have : y ^ 2 = 1 := by rw [← sq_abs, hy1, one_pow]
      simp [shift, this]
    have hlin : fderiv ℝ draw (0, y) v = v.2 • fderiv ℝ cupTube (y, 0, 0) (1, 0, 0) := by
      rw [fderiv_draw, fderiv_place, hv1, place_axis, ← map_smul]
      simp [stretchFactor_zero]
    rw [hlin, fderiv_cupTube_one, CGP.UnitBall.fderiv_cubeTube_one] at e3
    simp [hshift, hd] at e3
    rcases (abs_eq zero_le_one).1 hy1 with rfl | rfl <;> norm_num [hv2] at e3 <;> exact e3

theorem draw_mem_openCube {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) : draw p ∈ openCube :=
  cubeTube_mem_openCube (mem_tubeDomain_shift (place_mem hp h))

theorem draw_mem_tubeNhd {p : ℝ × ℝ} (hp : p ∈ drawn) (h : lenSq p < 1) : draw p ∈ tubeNhd :=
  ⟨_, mem_tubeDomain_shift (place_mem hp h), rfl⟩

/-- Near a pole the drawing is vertical. -/
theorem draw_axis_of_le_abs {y : ℝ} (h : 17 / 20 ≤ |y|) (h' : |y| ≤ 1) :
    draw (0, y) =
      (1 / 2 - (if 0 < y then 1 else -1) / 4, 1 / 2, 1 / 2 + shift y ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := le_abs_shift h h'
  rw [draw, place_axis]
  have hside : bendSide (shift y) = if 0 < y then (1 : ℝ) else -1 := by
    split_ifs with hy
    · rw [bendSide_of_ge (by rwa [abs_of_pos (h2.2 hy)] at h1)]
    · rw [bendSide_of_le (by rw [abs_of_nonpos (not_lt.1 fun hc => hy (h2.1 hc))] at h1; linarith)]
  simp only [cupTube, cubeTube, hside, bendCap_of_le_abs h1]
  ext <;> simp
  split_ifs <;> ring

theorem draw_pole (b : Bool) :
    draw (0, if b then 1 else -1) = (1 / 2 - (if b then 1 else -1) / 4, 1 / 2, 1) := by
  cases b <;> rw [draw_axis_of_le_abs (by norm_num) (by norm_num)] <;> norm_num [shift]

/-- Drawn points of the disc are drawn apart. -/
theorem draw_injOn : InjOn draw {p | p ∈ drawn ∧ lenSq p ≤ 1} := by
  intro p ⟨hp, hp1⟩ q ⟨hq, hq1⟩ h
  have pole : ∀ z ∈ drawn, lenSq z = 1 → ∃ b : Bool, z = (0, if b then 1 else -1) := by
    rintro ⟨x, y⟩ hz h1
    rcases hz with hz | ⟨hx, -⟩
    · linarith
    obtain rfl : x = 0 := hx
    have : y ^ 2 = 1 := by simpa [lenSq] using h1
    rcases sq_eq_one_iff.1 this with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  rcases hp1.eq_or_lt with e | e <;> rcases hq1.eq_or_lt with e' | e'
  · obtain ⟨b, rfl⟩ := pole p hp e
    obtain ⟨b', rfl⟩ := pole q hq e'
    rw [draw_pole, draw_pole] at h
    cases b <;> cases b' <;> first | rfl | (simp at h; norm_num at h)
  · obtain ⟨b, rfl⟩ := pole p hp e
    have := (draw_mem_openCube hq e').2.2
    rw [← h, draw_pole] at this
    exact absurd this (lt_irrefl _)
  · obtain ⟨b, rfl⟩ := pole q hq e'
    have := (draw_mem_openCube hp e).2.2
    rw [h, draw_pole] at this
    exact absurd this (lt_irrefl _)
  · exact place_injective (injOn_cupTube (place_mem hp e) (place_mem hq e') h)

/-! ### The curves and squares -/

theorem polarPt_mem_drawn {δ t : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 25)) : polarPt δ t ∈ drawn := by
  have hu := sin_sq_mem t
  refine Or.inl ?_
  rw [polarPt, lenSq_radial (lenSq_cos_sin _) (radiusSq_pos_of_nonneg hδ.1 hu).le, radiusSq]
  nlinarith [loopSq_le hu.2, loopSq_pos hu.2, hδ.1, hδ.2]

theorem stroke_mem_drawn (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : stroke 1 i s ∈ drawn := by
  have hleg : ∀ b, legPt 1 b s ∈ drawn := fun b => by
    obtain ⟨hδ, hδ'⟩ := legParam_attach_mem (L := 1) ⟨by norm_num, le_rfl⟩ b hs
    rcases le_or_gt (legParam 1 (attachParam (legSlope b)) s) (1 / 25) with h | h
    · exact polarPt_mem_drawn ⟨hδ'.1.le, h⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [legPt, legAngle_of_ge b h.le]
        cases b <;> simp [polarPt, radial]
      · have := (lenSq_legPt (L := 1) ⟨by norm_num, le_rfl⟩ b hs).1
        exact abs_le_one_iff_mul_self_le_one.2 (by
          unfold lenSq at this
          nlinarith [sq_nonneg (legPt 1 b s).1])
  have harc : ∀ b, arcPt b s ∈ drawn := fun b => polarPt_mem_drawn ⟨le_rfl, by norm_num⟩
  rcases fin_four_eq i with rfl | rfl | rfl | rfl <;> simp only [stroke, Matrix.cons_val]
  exacts [hleg true, hleg false, harc true, harc false]

theorem squarePt_lenSq {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    lenSq (squarePt c q) ≤ 1 / 100 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := squarePt_bounds (c := c) hq
  unfold lenSq
  rcases fin_two_eq c with rfl | rfl <;> simp [squareHeight] at b0 b1 <;> nlinarith

theorem squarePt_mem_drawn {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ unitSquare) : squarePt c q ∈ drawn :=
  Or.inl ((squarePt_lenSq hq).trans (by norm_num))

theorem isFree_and_pole {r : Fin 4} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, discGraph.IsFree (r, e) → s ≠ level e) : lenSq (stroke 1 r s) < 1 :=
  (stroke_mem ⟨by norm_num, le_rfl⟩ r hs).2 <| by
    rcases lt_or_ge r 2 with hr | hr
    · exact Or.inr (Or.inl (h false ((isFree_discGraph r false).2 ⟨hr, rfl⟩)))
    · exact Or.inr (Or.inr hr)

theorem fderiv_draw_squarePt (c : Fin 2) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => draw (squarePt c q)) q v =
      fderiv ℝ draw (squarePt c q) (v.1 / 100, -(v.2 / 100)) := by
  rw [show (fun q => draw (squarePt c q)) = draw ∘ squarePt c from rfl,
    ((hasFDerivAt_draw _).comp q ((contDiff_squarePt c).differentiable (by simp) q).hasFDerivAt).fderiv]
  show fderiv ℝ cupTube _ (fderiv ℝ place _ (fderiv ℝ (squarePt c) q v)) = _
  rw [fderiv_squarePt, fderiv_draw]

theorem squareDraw_upward (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => draw (squarePt c q)) q (0, 1)).2.2 := by
  set p := squarePt c q with hp
  obtain ⟨h1, h2, -⟩ := place_bounds ((squarePt_lenSq (c := c) hq).trans (by norm_num) :
    lenSq p ≤ 1 / 10)
  obtain ⟨u1, u2⟩ := abs_le.1 h1
  have ht : shift (place p).1 < 0 := by
    have : |(place p).1| ≤ 1 / 5 := by
      have hl := squarePt_lenSq (c := c) hq
      rw [← hp] at hl
      have hy : |p.2| ≤ 1 / 10 := abs_le.2
        ⟨by unfold lenSq at hl; nlinarith [sq_nonneg p.1],
          by unfold lenSq at hl; nlinarith [sq_nonneg p.1]⟩
      have hf : stretchFactor (-(p.1 / 3)) ≤ 2 := by
        unfold lenSq at hl
        have hw : |(-(p.1 / 3))| ≤ 1 / 4 :=
          abs_le.2 ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
        rw [stretchFactor, bendCap_of_abs_le hw, mul_one]
        calc (Real.sqrt (1 - (-(p.1 / 3)) ^ 2))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) ((Real.le_sqrt' (by norm_num)).2
                (by nlinarith [sq_nonneg p.2]))
          _ = 2 := by norm_num
      show |p.2 * stretchFactor _| ≤ 1 / 5
      rw [abs_mul, abs_of_pos (stretchFactor_pos _)]
      nlinarith [stretchFactor_pos (-(p.1 / 3)), abs_nonneg p.2]
    obtain ⟨a, b⟩ := abs_le.1 this
    unfold shift
    nlinarith
  have hd : 0 ≤ deriv bendCap (shift (place p).1) := by
    have hm : MonotoneOn bendCap (Iic 0) := fun x hx y hy hxy => by
      rw [← bendCap_neg x, ← bendCap_neg y]
      exact antitoneOn_bendCap (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy)))
        (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx))) (neg_le_neg hxy)
    have h := hm.derivWithin_nonneg (x := shift (place p).1)
    rwa [derivWithin_of_mem_nhds (Iic_mem_nhds ht)] at h
  have hv : fderiv ℝ place p ((0 : ℝ) / 100, -((1 : ℝ) / 100)) =
      (-(stretchFactor (-(p.1 / 3)) / 100)) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    rw [fderiv_place]
    simp
    ring
  rw [fderiv_draw_squarePt, ← hp, fderiv_draw, hv, map_smul, fderiv_cupTube_one,
    CGP.UnitBall.fderiv_cubeTube_one]
  simp only [Prod.smul_snd, smul_eq_mul]
  have hf := stretchFactor_pos (-(p.1 / 3))
  have hN : 0 < 1 + 4 / 5 * (place p).1 := by linarith
  have hin : shift (place p).1 - (1 / 4 + (place p).2.2) * deriv bendCap (shift (place p).1) < 0 := by
    have : |(place p).2.2| < 1 / 8 := abs_lt_of_sq_lt_sq h2 (by norm_num)
    nlinarith [(abs_lt.1 this).1]
  nlinarith [mul_pos hf (mul_pos hN (neg_pos.2 hin))]

theorem squareDraw_leftwards {c : Fin 2} {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < det3 (fderiv ℝ (fun q => draw (squarePt c q)) q (1, 0))
      (fderiv ℝ (fun q => draw (squarePt c q)) q (0, 1)) (0, 1, 0) := by
  have hm := place_mem (squarePt_mem_drawn (c := c) hq)
    (lt_of_le_of_lt (squarePt_lenSq hq) (by norm_num))
  have hd := det3_fderiv_cupTube_pos hm
  rw [fderiv_cupTube_two] at hd
  rw [fderiv_draw_squarePt, fderiv_draw_squarePt, fderiv_draw, fderiv_draw, fderiv_place,
    fderiv_place]
  set p := squarePt c q
  have key : ∀ α β γ δ : ℝ, det3 (fderiv ℝ cupTube (place p) (α, 0, γ))
      (fderiv ℝ cupTube (place p) (β, 0, δ)) (0, 1, 0) = (γ * β - α * δ) *
        det3 (fderiv ℝ cupTube (place p) (1, 0, 0)) (0, 1, 0)
          (fderiv ℝ cupTube (place p) (0, 0, 1)) := fun α β γ δ => by
    have hlin : ∀ α γ : ℝ, fderiv ℝ cupTube (place p) (α, 0, γ) =
        α • fderiv ℝ cupTube (place p) (1, 0, 0) + γ • fderiv ℝ cupTube (place p) (0, 0, 1) :=
      fun α γ => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
    rw [hlin α γ, hlin β δ]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [key]
  refine mul_pos ?_ hd
  simp
  nlinarith [stretchFactor_pos (-(p.1 / 3))]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3)

/-- **The two-point drawing in the tube.** -/
def tubeDiagram : Diagram (Boundary.empty : Boundary C) (topPoints ![o 0, o 1]) where
  graph := discGraph
  colouring := discColouring o f g
  strand r s := draw (stroke 1 r s)
  framing _ _ := (0, 1, 0)
  plaque c q := draw (squarePt c q)
  boundary_covered top a ha := by
    cases top
    · simp [Boundary.empty] at ha
    · obtain ⟨r, rfl⟩ := ha
      obtain ⟨a0, a1, -, -⟩ := stroke_zero (L := 1) (by norm_num)
      have hr : radiusSq 1 1 = 1 := by simp [radiusSq]
      fin_cases r
      · refine ⟨((0 : Fin 4), false), (isFree_discGraph _ _).2 ⟨by decide, rfl⟩, ?_⟩
        show draw (stroke 1 0 0) = _
        rw [a0, hr, Real.sqrt_one]
        refine (draw_pole true).trans ?_
        simp [topPoint, level, ribbonSign]
      · refine ⟨((1 : Fin 4), false), (isFree_discGraph _ _).2 ⟨by decide, rfl⟩, ?_⟩
        show draw (stroke 1 1 0) = _
        rw [a1, hr, Real.sqrt_one]
        refine (draw_pole false).trans ?_
        simp [topPoint, level, ribbonSign]
  plaque_upward c q hq := squareDraw_upward c hq
  strand_contDiff r := contDiff_draw.comp (contDiff_stroke one_pos r)
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_draw.comp (contDiff_squarePt c)
  framing_independent r s hs := by
    have hd := (contDiff_stroke one_pos r).differentiable (by simp) s |>.hasDerivAt
    rw [show deriv (fun s => draw (stroke 1 r s)) s = _ from
      ((hasFDerivAt_draw _).comp_hasDerivAt s hd).deriv]
    rw [← (hasFDerivAt_draw (stroke 1 r s)).fderiv]
    have hne := deriv_stroke_ne_zero (L := 1) ⟨by norm_num, le_rfl⟩ r hs
    refine fderiv_draw_independent (stroke_mem_drawn r hs) hne ?_
    by_cases hp : lenSq (stroke 1 r s) < 1
    · exact Or.inl hp
    refine Or.inr ?_
    have h0 : s = 0 ∧ r < 2 := by
      by_contra hc
      refine hp ((stroke_mem ⟨by norm_num, le_rfl⟩ r hs).2 ?_)
      by_cases hs0 : s = 0
      · exact Or.inr (Or.inr (not_lt.1 fun h => hc ⟨hs0, h⟩))
      · exact Or.inr (Or.inl hs0)
    have hev : ∀ᶠ t in 𝓝 s, (stroke 1 r t).1 = 0 := by
      obtain ⟨rfl, hr⟩ := h0
      have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ), (legPt 1 b t).1 = 0 := fun b => by
        have h := (contDiff_legParam 1 (attachParam (legSlope b))).continuous.continuousAt
          (x := 0) |>.eventually (lt_mem_nhds (show 1 / 25 < legParam 1
            (attachParam (legSlope b)) 0 by rw [legParam_zero]; norm_num))
        filter_upwards [h] with t ht
        rw [legPt, legAngle_of_ge b ht.le]
        cases b <;> simp [polarPt, radial]
      rcases fin_four_eq r with rfl | rfl | rfl | rfl
      · exact hb true
      · exact hb false
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
    have h1 : (deriv (stroke 1 r) s).1 = 0 := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).unique ?_
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    exact ⟨h1, fun h2 => hne (Prod.ext h1 h2)⟩
  plaque_immersion c q hq := by
    intro v w hvw
    rw [fderiv_draw_squarePt, fderiv_draw_squarePt, fderiv_draw, fderiv_draw] at hvw
    have h := fderiv_place_injective _ (injective_of_det3_pos _ (det3_fderiv_cupTube_pos
      (place_mem (squarePt_mem_drawn hq) (lt_of_le_of_lt (squarePt_lenSq hq) (by norm_num)))) hvw)
    simp [Prod.ext_iff] at h
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' h := by
    have hL : (1 : ℝ) ∈ Icc (1 / 25 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    obtain ⟨h1, h2⟩ := stroke_injective hL hs hs'
      (draw_injOn ⟨stroke_mem_drawn r hs, (stroke_mem hL r hs).1⟩
        ⟨stroke_mem_drawn r' hs', (stroke_mem hL r' hs').1⟩ h)
    exact ⟨h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' h := squarePt_injective hq hq'
    (draw_injOn ⟨squarePt_mem_drawn hq, (squarePt_lenSq hq).trans (by norm_num)⟩
      ⟨squarePt_mem_drawn hq', (squarePt_lenSq hq').trans (by norm_num)⟩ h)
  strand_plaque r c s q hs hq h := by
    have hL : (1 : ℝ) ∈ Icc (1 / 25 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    exact stroke_squarePt_legs hL hs hq
      (draw_injOn ⟨stroke_mem_drawn r hs, (stroke_mem hL r hs).1⟩
        ⟨squarePt_mem_drawn hq, (squarePt_lenSq hq).trans (by norm_num)⟩ h)
  legs_attached c top := by
    have key : ∀ (b : Fin 4 × Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → b ∈ discLegs c top →
        stroke 1 b.1 (level b.2) = squarePt c (x, level top) →
        IsLegAt (fun s => draw (stroke 1 b.1 s)) (fun _ => (0, 1, 0))
          (fun q => draw (squarePt c q)) b.2 top x := by
      intro b x hxI hb hx
      have hq : (x, level top) ∈ unitSquare :=
        ⟨hxI, by cases top <;> simp [level], by cases top <;> simp [level]⟩
      refine ⟨congrArg draw hx, ?_, squareDraw_leftwards hq⟩
      obtain ⟨a, β, hβ, hv⟩ := exists_leg_velocity (L := 1) (by norm_num) hb
      refine ⟨a, β, hβ, ?_⟩
      rw [show deriv (fun s => draw (stroke 1 b.1 s)) (level b.2) = _ from
        ((hasFDerivAt_draw _).comp_hasDerivAt (level b.2)
          ((contDiff_stroke one_pos b.1).differentiable (by simp) _ |>.hasDerivAt)).deriv,
        ← (hasFDerivAt_draw (stroke 1 b.1 (level b.2))).fderiv, fderiv_draw_squarePt,
        fderiv_draw_squarePt, hx, ← map_smul, hv, map_add, map_smul, map_smul]
      norm_num
    obtain ⟨a0, a1, a2, a3⟩ := stroke_zero (L := 1) (by norm_num)
    obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := 1) (by norm_num)
    refine ⟨if top then [1 / 2] else [1 / 2, 3 / 4], ?_, ?_, ?_⟩
    · cases top <;> norm_num [List.sortedLT_iff_pairwise]
    · cases top <;> norm_num
    · have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h3 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases fin_two_eq c with rfl | rfl <;> cases top <;>
        simp only [discLegs, if_true, if_false, Bool.false_eq_true, Matrix.cons_val]
      · exact .cons (key (3, true) _ h2 (by simp [discLegs]) b3)
          (.cons (key (0, true) _ h3 (by simp [discLegs]) b0) .nil)
      · exact .cons (key (2, false) _ h2 (by simp [discLegs]) a2) .nil
      · exact .cons (key (2, true) _ h2 (by simp [discLegs]) b2)
          (.cons (key (1, true) _ h3 (by simp [discLegs]) b1) .nil)
      · exact .cons (key (3, false) _ h2 (by simp [discLegs]) a3) .nil
  strand_mem_openCube r s hs h :=
    draw_mem_openCube (stroke_mem_drawn r hs) (isFree_and_pole hs h)
  plaque_mem_openCube c q hq := draw_mem_openCube (squarePt_mem_drawn hq)
    (lt_of_le_of_lt (squarePt_lenSq hq) (by norm_num))
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨hr, rfl⟩ := (isFree_discGraph r e).1 hb
    obtain ⟨a0, a1, -, -⟩ := stroke_zero (L := 1) (by norm_num)
    have hr1 : radiusSq 1 1 = 1 := by simp [radiusSq]
    have hev : ∀ b, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, (draw (legPt 1 b s)).1 =
        1 / 2 - (if b then 1 else -1) / 4 ∧ (draw (legPt 1 b s)).2.1 = 1 / 2 := fun b => by
      have h := (contDiff_legParam 1 (attachParam (legSlope b))).continuous.continuousAt
        (x := 0) |>.eventually (lt_mem_nhds (show 1 / 25 < legParam 1
          (attachParam (legSlope b)) 0 by rw [legParam_zero]; norm_num))
      have hy := (contDiff_legPt one_pos b).continuous.snd.continuousAt (x := 0)
      rw [ContinuousAt, legPt_zero (by norm_num) b, hr1, Real.sqrt_one] at hy
      have hn : ∀ᶠ s in 𝓝 (0 : ℝ), |(legPt 1 b s).2 - (if b then 1 else -1)| < 1 / 10 := by
        have := hy.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 10 by norm_num))
        filter_upwards [this] with s hs
        cases b <;> simpa [Real.dist_eq] using hs
      filter_upwards [mem_nhdsWithin_of_mem_nhds h, mem_nhdsWithin_of_mem_nhds hn,
        self_mem_nhdsWithin] with s hs hs' hI
      have hx : legPt 1 b s = (0, (legPt 1 b s).2) := by
        refine Prod.ext ?_ rfl
        rw [legPt, legAngle_of_ge b hs.le]
        cases b <;> simp [polarPt, radial]
      have hle : |(legPt 1 b s).2| ≤ 1 := by
        have := (lenSq_legPt (L := 1) ⟨by norm_num, le_rfl⟩ b hI).1
        exact abs_le_one_iff_mul_self_le_one.2 (by
          unfold lenSq at this
          nlinarith [sq_nonneg (legPt 1 b s).1])
      obtain ⟨l1, l2⟩ := abs_lt.1 hs'
      rw [hx]
      cases b
      · simp only [Bool.false_eq_true, if_false] at l1 l2 ⊢
        rw [draw_axis_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith) hle,
          if_neg (by linarith)]
        exact ⟨rfl, rfl⟩
      · simp only [if_true] at l1 l2 ⊢
        rw [draw_axis_of_le_abs (by rw [abs_of_pos (by linarith)]; linarith) hle,
          if_pos (by linarith)]
        exact ⟨rfl, rfl⟩
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> simp at hr
    · refine ⟨true, topPoint ![o 0, o 1] 0, mem_range_self (0 : Fin 2), rfl, rfl, ?_, rfl, ?_⟩
      · show draw (stroke 1 0 0) = _
        rw [a0, hr1, Real.sqrt_one]
        refine (draw_pole true).trans ?_
        simp [topPoint, level, ribbonSign]
      · filter_upwards [hev true] with s hs
        refine ⟨hs.1.trans ?_, hs.2, rfl⟩
        simp [topPoint, ribbonSign]
    · refine ⟨true, topPoint ![o 0, o 1] 1, mem_range_self (1 : Fin 2), rfl, rfl, ?_, rfl, ?_⟩
      · show draw (stroke 1 1 0) = _
        rw [a1, hr1, Real.sqrt_one]
        refine (draw_pole false).trans ?_
        simp [topPoint, level, ribbonSign]
      · filter_upwards [hev false] with s hs
        refine ⟨hs.1.trans ?_, hs.2, rfl⟩
        simp [topPoint, ribbonSign]

end DefectTQFT.TwoPointFilling

end
