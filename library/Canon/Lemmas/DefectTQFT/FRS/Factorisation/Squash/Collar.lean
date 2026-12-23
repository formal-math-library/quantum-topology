/-
A germ of collar made vertical over the middle of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Ball
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Lens
import Canon.Lemmas.DefectTQFT.Manifold.RegionCollar

/-!
# Vertical germs over caps

Over a lens which contains the half of the ball on the side `b`, a germ of collar of the level
`t² = h` is blended, in ball coordinates, with the vertical germ which lowers the height over the
cap at a given speed.  The germ so changed agrees with the given one off the lens over
`side b * z ≥ 1/8`, is vertical over `x² + y² ≤ 1/2`, and still has positive rate.

## Main definitions

* `DefectTQFT.FlatDisc.capWeight b`: the weight of the vertical germ.

## Main results

* `DefectTQFT.FlatDisc.IsLensChart.exists_verticalGerm`: the changed germ.
-/

open Set Filter Function TopologicalSpace Manifold
open DefectTQFT.FRS (side side_eq chordRadius)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FlatDisc

/-- The defect `1 - x² - y² - z²` of a point from the unit sphere. -/
def ballDefect (q : ℝ × ℝ × ℝ) : ℝ :=
  1 - (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)

/-- The defect of a weighted mean is at least the mean of the defects. -/
theorem ballDefect_mean_le {χ : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (a v : ℝ × ℝ × ℝ) :
    (1 - χ) * ballDefect a + χ * ballDefect v ≤ ballDefect ((1 - χ) • a + χ • v) := by
  simp only [ballDefect, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))
    (add_nonneg (add_nonneg (sq_nonneg (a.1 - v.1)) (sq_nonneg (a.2.1 - v.2.1)))
      (sq_nonneg (a.2.2 - v.2.2)))]

/-- The weight of the vertical germ: `1` for `x² + y² ≤ 1/2` and `side b * z ≥ 1/2`, `0` unless
`x² + y² < 3/4` and `side b * z > 1/4`. -/
def capWeight (b : Bool) (q : ℝ × ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * (q.1 ^ 2 + q.2.1 ^ 2 - 1 / 2))) *
    Real.smoothTransition (4 * (side b * q.2.2 - 1 / 4))

theorem contDiff_capWeight (b : Bool) : ContDiff ℝ ∞ (capWeight b) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem capWeight_mem (b : Bool) (q : ℝ × ℝ × ℝ) : capWeight b q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (Real.smoothTransition.nonneg _),
    mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem capWeight_eq_one {b : Bool} {q : ℝ × ℝ × ℝ} (h : q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 / 2)
    (hz : 1 / 2 ≤ side b * q.2.2) : capWeight b q = 1 := by
  rw [capWeight, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_zero, mul_one]

theorem capWeight_eq_zero {b : Bool} {q : ℝ × ℝ × ℝ} (h : side b * q.2.2 ≤ 1 / 4) :
    capWeight b q = 0 := by
  rw [capWeight, Real.smoothTransition.zero_of_nonpos
    (x := 4 * (side b * q.2.2 - 1 / 4)) (by linarith), mul_zero]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace IsLensChart

variable {h : X → ℝ} {G : Carrier → X} {κ : Carrier → ℝ} {J : Set ℝ}
  (hL : IsLensChart h G κ J)

include hL

/-- Over the disc the coordinates of a lens point are the given ones, in the ball or not. -/
theorem lensCoord_lensPoint {q : ℝ × ℝ × ℝ} (hd : (q.1, q.2.2) ∈ disc) (hJ : q.2.2 ∈ J) :
    lensCoord G κ J (lensPoint G κ q) = q := by
  have hx : flatPt (q.1, q.2.2) ∈ heightPart J := by
    show (flatCoord (flatPt (q.1, q.2.2))).2 ∈ J
    rwa [flatCoord_flatPt hd]
  simp only [lensCoord, lensPoint]
  rw [hL.injOn.leftInvOn_invFunOn hx, flatCoord_flatPt hd,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (hL.height _ hx).1).ne']

/-- Over the part every point is the lens point of its coordinates. -/
theorem lensPoint_lensCoord {w : X × ℝ} (hw : w.1 ∈ G '' heightPart J) :
    lensPoint G κ (lensCoord G κ J w) = w ∧
      ((lensCoord G κ J w).1, (lensCoord G κ J w).2.2) ∈ disc ∧
      (lensCoord G κ J w).2.2 ∈ J := by
  obtain ⟨x, hx, hxw⟩ := hw
  obtain ⟨hpos, -⟩ := hL.height x hx
  have he : lensCoord G κ J w = ((flatCoord x).1, w.2 / Real.sqrt (κ x), (flatCoord x).2) := by
    simp only [lensCoord]
    rw [← hxw, hL.injOn.leftInvOn_invFunOn hx]
  rw [he]
  exact ⟨by simp only [lensPoint, Prod.mk.eta, flatPt_flatCoord,
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hpos).ne', hxw], flatCoord_mem x, hx⟩

/-- Over the part the function `h - t²` is the factor times the defect from the sphere. -/
theorem regionFun_eq {w : X × ℝ} (hw : w.1 ∈ G '' heightPart J) :
    regionFun h w = κ (invFunOn G (heightPart J) w.1) * ballDefect (lensCoord G κ J w) := by
  obtain ⟨x, hx, hxw⟩ := hw
  obtain ⟨hpos, hh⟩ := hL.height x hx
  simp only [regionFun, lensCoord, ballDefect]
  rw [← hxw, hL.injOn.leftInvOn_invFunOn hx, hh, flatHeight, div_pow, Real.sq_sqrt hpos.le]
  field_simp
  ring

/-- The lens points are smooth up to the edge of the disc. -/
theorem contMDiffWithinAt_lensPoint {q : ℝ × ℝ × ℝ} (hd : (q.1, q.2.2) ∈ disc)
    (hJ : q.2.2 ∈ J) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (lensPoint G κ)
      {q | (q.1, q.2.2) ∈ disc} q := by
  have hP : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => flatPt (q.1, q.2.2))
      {q | (q.1, q.2.2) ∈ disc} q :=
    ContMDiffWithinAt.comp q (contMDiffOn_flatPt _ hd) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt.contMDiffWithinAt fun _ h => h
  have hx : flatPt (q.1, q.2.2) ∈ heightPart J := by
    show (flatCoord (flatPt (q.1, q.2.2))).2 ∈ J
    rwa [flatCoord_flatPt hd]
  refine ((hL.isLocalDiffeomorphAt _ hx).contMDiffAt.comp_contMDiffWithinAt q hP).prodMk ?_
  exact ((show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 by fun_prop).contMDiff.contMDiffAt
    |>.contMDiffWithinAt).mul
    ((Real.contDiffAt_sqrt (hL.height _ hx).1.ne').contMDiffAt.comp_contMDiffWithinAt q
      ((hL.contMDiffOn.contMDiffAt (hL.isOpen_heightPart.mem_nhds hx)).comp_contMDiffWithinAt q
        hP))

variable [T2Space X]

/-- The part over `side b * z ≥ a` has a closed image. -/
theorem isClosed_image_top {b : Bool} {a : ℝ} (hJ : ∀ z, a ≤ side b * z → z ∈ J) :
    IsClosed (G '' heightPart {z | a ≤ side b * z}) := by
  refine (IsCompact.image_of_continuousOn ?_ fun x hx =>
    (hL.isLocalDiffeomorphAt x (hJ _ hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  exact ((isClosed_le continuous_const (continuous_const.mul continuous_id)).preimage
    (continuous_snd.comp contMDiff_flatCoord.continuous)).isCompact

variable [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X]
  {T : Type*} [TopologicalSpace T] [CompactSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  [IsManifold (𝓡 2) ∞ T] {i : T → X × ℝ}

omit [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡 2) ∞ T] in
/-- **A germ of collar made vertical over the middle of the cap of the side `b`.** -/
theorem exists_verticalGerm (b : Bool) (hJ : ∀ z, 0 < side b * z → z ∈ J)
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i)
    (hlevel : ∀ y, (i y).2 ^ 2 = h (i y).1)
    {g : EuclideanHalfSpace 1 × T → X × ℝ}
    (hg : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g)
    (hg0 : ∀ y, g (halfLineMk 0, y) = i y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ g) (halfLineMk 0, y))
    {ν : ℝ} (hν : 0 < ν) :
    ∃ (g' : EuclideanHalfSpace 1 × T → X × ℝ) (η : ℝ), 0 < η ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g' ∧
      (∀ y, g' (halfLineMk 0, y) = i y) ∧
      (∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun h ∘ g') (halfLineMk 0, y)) ∧
      (∀ σ ∈ Icc 0 η, ∀ y, (i y).1 ∉ G '' heightPart {z | 1 / 8 ≤ side b * z} →
        g' (halfLineMk σ, y) = g (halfLineMk σ, y)) ∧
      ∀ σ ∈ Icc 0 η, ∀ x z : ℝ, x ^ 2 + z ^ 2 ≤ 1 / 2 → ∀ y,
        i y = lensPoint G κ (x, z, side b * chordRadius x z) →
          g' (halfLineMk σ, y) = lensPoint G κ (x, z, side b * (chordRadius x z - ν * σ)) := by
  classical
  have hs2 : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
  set H := G '' heightPart J with hH
  set K : Set X := G '' heightPart {z | 1 / 8 ≤ side b * z} with hK
  have hsub : heightPart {z | 1 / 8 ≤ side b * z} ⊆ heightPart J := fun x hx =>
    hJ _ (lt_of_lt_of_le (by norm_num) (show 1 / 8 ≤ side b * (flatCoord x).2 from hx))
  have hKH : K ⊆ H := image_mono hsub
  have hKcl : IsClosed K := hL.isClosed_image_top fun z hz =>
    hJ z (lt_of_lt_of_le (by norm_num) hz)
  -- coordinates over the part
  set q : X × ℝ → ℝ × ℝ × ℝ := lensCoord G κ J with hq
  have hqc : ∀ w : X × ℝ, w.1 ∈ H →
      ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ q w := fun w hw =>
    hL.contMDiffAt_lensCoord hw
  have hK_mem : ∀ w : X × ℝ, w.1 ∈ H → (w.1 ∈ K ↔ 1 / 8 ≤ side b * (q w).2.2) := by
    rintro ⟨_, t⟩ ⟨x, hx, rfl⟩
    have hqx : (q (G x, t)).2.2 = (flatCoord x).2 := by
      simp only [hq, lensCoord, hL.injOn.leftInvOn_invFunOn hx]
    rw [hqx]
    exact ⟨fun ⟨x', hx', e⟩ => hL.injOn (hsub hx') hx e ▸ hx', fun h => ⟨x, h, rfl⟩⟩
  set Ω : Set (X × ℝ) := {w | w.1 ∈ H ∧ 0 < side b * (q w).2.2} with hΩ
  have hΩo : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun w ⟨hw, hpos⟩ => inter_mem
      ((hL.isOpen_image.preimage continuous_fst).mem_nhds hw) ?_
    exact (continuous_const.mul ((continuous_snd.comp continuous_snd :
      Continuous fun q : ℝ × ℝ × ℝ => q.2.2))).continuousAt.comp (hqc w hw).continuousAt
        |>.preimage_mem_nhds (Ioi_mem_nhds hpos)
  -- the depth up to which the given germ stays over the half
  have hKT : IsCompact {y | (i y).1 ∈ K} :=
    (hKcl.preimage (continuous_fst.comp hi.continuous)).isCompact
  obtain ⟨u, v, hu, -, hu0, hKv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (halfLineMk 0 : EuclideanHalfSpace 1))) hKT
    (hΩo.preimage hg.continuous) (by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      obtain rfl : t = halfLineMk 0 := ht
      show g (halfLineMk 0, y) ∈ Ω
      rw [hg0]
      exact ⟨hKH hy, lt_of_lt_of_le (by norm_num) ((hK_mem _ (hKH hy)).1 hy)⟩)
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hu0 rfl)
  set c₀ := min ε (1 / (4 * ν)) with hc₀def
  have hc₀ : 0 < c₀ := lt_min hε (by positivity)
  obtain ⟨φ, hφ, hφd, hφid, hφlt⟩ := exists_contDiff_squeeze hc₀
  have hφ0 : φ 0 = 0 := hφid 0 (by positivity)
  have hφnn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht =>
    hφ0 ▸ (strictMono_of_deriv_pos hφd).monotone ht
  set sq : EuclideanHalfSpace 1 × T → EuclideanHalfSpace 1 × T :=
    fun p => (halfLineMap φ p.1, p.2) with hsq
  have hsqs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ sq :=
    ((contMDiff_halfLineMap hφ hφnn).comp contMDiff_fst).prodMk contMDiff_snd
  have hcoord : ∀ p, halfLineCoord (sq p).1 = φ (halfLineCoord p.1) := fun p =>
    halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _))
  have hin : ∀ p : EuclideanHalfSpace 1 × T, (i p.2).1 ∈ K → g (sq p) ∈ Ω := fun p hp =>
    huv ⟨hεu _ (show halfLineCoord (sq p).1 < ε by
      rw [hcoord]; exact (hφlt _).trans_le (min_le_left _ _)), hKv hp⟩
  have hspeed : ∀ p, ν * halfLineCoord (sq p).1 ∈ Ico (0 : ℝ) (1 / 4) := fun p => by
    refine ⟨mul_nonneg hν.le (halfLineCoord_nonneg _), ?_⟩
    rw [hcoord]
    calc ν * φ (halfLineCoord p.1) < ν * (1 / (4 * ν)) :=
          mul_lt_mul_of_pos_left ((hφlt _).trans_le (min_le_right _ _)) hν
      _ = 1 / 4 := by field_simp
  -- the blended germ
  set vert : EuclideanHalfSpace 1 × T → ℝ × ℝ × ℝ := fun p =>
    ((q (i p.2)).1, (q (i p.2)).2.1,
      (q (i p.2)).2.2 - side b * (ν * halfLineCoord (sq p).1)) with hvert
  set χ : EuclideanHalfSpace 1 × T → ℝ := fun p => capWeight b (q (i p.2)) with hχ
  set mix : EuclideanHalfSpace 1 × T → ℝ × ℝ × ℝ := fun p =>
    (1 - χ p) • q (g (sq p)) + χ p • vert p with hmix
  set g' : EuclideanHalfSpace 1 × T → X × ℝ := fun p =>
    if (i p.2).1 ∈ K then lensPoint G κ (mix p) else g (sq p) with hg'
  have hiJ : ∀ y, (i y).1 ∈ H → ((q (i y)).1, (q (i y)).2.2) ∈ disc := fun y hy =>
    (hL.lensPoint_lensCoord hy).2.1
  have hmix_mem : ∀ p, (i p.2).1 ∈ H → g (sq p) ∈ Ω →
      ((mix p).1, (mix p).2.2) ∈ disc ∧ 0 < side b * (mix p).2.2 := by
    intro p hp hpΩ
    obtain ⟨hΩ1, hΩ2⟩ := hpΩ
    obtain ⟨-, hd, -⟩ := hL.lensPoint_lensCoord hΩ1
    rcases eq_or_ne (χ p) 0 with h0 | h0
    · simpa [hmix, h0] using And.intro hd hΩ2
    have hz : 1 / 4 < side b * (q (i p.2)).2.2 := not_le.1 fun hle => h0 (capWeight_eq_zero hle)
    obtain ⟨hχ0, hχ1⟩ := capWeight_mem b (q (i p.2))
    obtain ⟨hs0, hs1⟩ := hspeed p
    have hvz : side b * (vert p).2.2 =
        side b * (q (i p.2)).2.2 - ν * halfLineCoord (sq p).1 := by
      simp only [hvert]
      rw [mul_sub, ← mul_assoc, hs2, one_mul]
    have hvd : (vert p).1 ^ 2 + (vert p).2.2 ^ 2 ≤ 1 := by
      have h1 : (q (i p.2)).1 ^ 2 + (q (i p.2)).2.2 ^ 2 ≤ 1 := hiJ _ hp
      have h2 : (vert p).2.2 ^ 2 = (side b * (vert p).2.2) ^ 2 := by
        rw [mul_pow, pow_two (side b), hs2, one_mul]
      have h3 : (q (i p.2)).2.2 ^ 2 = (side b * (q (i p.2)).2.2) ^ 2 := by
        rw [mul_pow, pow_two (side b), hs2, one_mul]
      rw [h2, hvz, show (vert p).1 = (q (i p.2)).1 from rfl]
      nlinarith
    have ha : (q (g (sq p))).1 ^ 2 + (q (g (sq p))).2.2 ^ 2 ≤ 1 := hd
    refine ⟨?_, ?_⟩
    · show (mix p).1 ^ 2 + (mix p).2.2 ^ 2 ≤ 1
      simp only [hmix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hχ0 (sub_nonneg.2 hχ1))
        (add_nonneg (sq_nonneg ((q (g (sq p))).1 - (vert p).1))
          (sq_nonneg ((q (g (sq p))).2.2 - (vert p).2.2))),
        mul_nonneg hχ0 (sub_nonneg.2 hvd),
        mul_nonneg (sub_nonneg.2 hχ1) (sub_nonneg.2 ha)]
    · show 0 < side b * (mix p).2.2
      simp only [hmix, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hv0 : 0 < side b * (vert p).2.2 := by rw [hvz]; linarith
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hΩ2) (sub_nonneg.2 hχ1),
        mul_pos (hχ0.lt_of_ne' h0) hv0]
  have hflat : ∀ p, χ p = 0 → g (sq p) ∈ Ω → lensPoint G κ (mix p) = g (sq p) :=
    fun p h0 hp => by
      rw [show mix p = q (g (sq p)) by simp [hmix, h0]]
      exact (hL.lensPoint_lensCoord hp.1).1
  have hχK : ∀ p, (i p.2).1 ∈ H → (i p.2).1 ∉ K → χ p = 0 := fun p hp hpK =>
    capWeight_eq_zero (by
      have := lt_of_not_ge fun h => hpK ((hK_mem _ hp).2 h)
      linarith)
  -- smoothness
  have hi2 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : EuclideanHalfSpace 1 × T => i p.2 := hi.comp contMDiff_snd
  have hgsq : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (g ∘ sq) := hg.comp hsqs
  have hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g' := fun p => by
    by_cases hO : (i p.2).1 ∈ H ∧ 1 / 8 < side b * (q (i p.2)).2.2
    · obtain ⟨hp, hp8⟩ := hO
      have hOn : ∀ᶠ z in 𝓝 p, (i z.2).1 ∈ K := by
        have hc : ContinuousAt (fun z : EuclideanHalfSpace 1 × T => side b * (q (i z.2)).2.2) p :=
          (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousAt.comp
            ((hqc _ hp).continuousAt.comp (f := fun z : EuclideanHalfSpace 1 × T => i z.2)
            hi2.continuous.continuousAt)
        filter_upwards [(continuous_fst.comp hi2.continuous).continuousAt.preimage_mem_nhds
          (hL.isOpen_image.mem_nhds hp), hc.preimage_mem_nhds (Ioi_mem_nhds hp8)] with z hz hz8
        exact (hK_mem _ hz).2 (le_of_lt hz8)
      have hpK : (i p.2).1 ∈ K := hOn.self_of_nhds
      have hqi : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun z : EuclideanHalfSpace 1 × T => q (i z.2)) p := (hqc _ hp).comp p (hi2 p)
      have hqg : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun z : EuclideanHalfSpace 1 × T => q (g (sq z))) p :=
        (hqc _ (hin p hpK).1).comp p (hgsq p)
      have hχs : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ χ p :=
        (contDiff_capWeight b).contMDiff.contMDiffAt.comp p hqi
      have hpr1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          (fun z => halfLineCoord (sq z).1) p :=
        (contMDiff_halfLineCoord.comp (contMDiff_fst.comp hsqs)) p
      have hvs : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ vert p :=
        (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffAt).comp p
          hqi).prodMk_space
          ((((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
            contDiff_snd).contMDiff.contMDiffAt.comp p hqi).prodMk_space
          ((((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp
            contDiff_snd).contMDiff.contMDiffAt.comp p hqi).sub
          (contMDiffAt_const.mul (contMDiffAt_const.mul hpr1))))
      have hms : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ mix p :=
        ((contMDiffAt_const.sub hχs).smul hqg).add (hχs.smul hvs)
      have hev : ∀ᶠ z in 𝓝 p, mix z ∈ {q : ℝ × ℝ × ℝ | (q.1, q.2.2) ∈ disc} :=
        hOn.mono fun z hz => (hmix_mem z (hKH hz) (hin z hz)).1
      obtain ⟨hd, hpos⟩ := hmix_mem p hp (hin p hpK)
      exact (ContMDiffWithinAt.comp p (hL.contMDiffWithinAt_lensPoint hd (hJ _ hpos))
        (s := mix ⁻¹' {q : ℝ × ℝ × ℝ | (q.1, q.2.2) ∈ disc}) hms.contMDiffWithinAt
        fun _ h => h).contMDiffAt hev
        |>.congr_of_eventuallyEq (hOn.mono fun z hz => if_pos hz)
    · have hev : ∀ᶠ z in 𝓝 p, g' z = g (sq z) := by
        by_cases hpK : (i p.2).1 ∈ K
        · have hp := hKH hpK
          have hle : side b * (q (i p.2)).2.2 < 1 / 4 := by
            have := not_lt.1 fun h => hO ⟨hp, h⟩
            linarith
          have hc : ContinuousAt
              (fun z : EuclideanHalfSpace 1 × T => side b * (q (i z.2)).2.2) p :=
            (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousAt.comp
              ((hqc _ hp).continuousAt.comp (f := fun z : EuclideanHalfSpace 1 × T => i z.2)
            hi2.continuous.continuousAt)
          filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hle)] with z hz
          simp only [hg']
          split_ifs with hzK
          · exact hflat z (capWeight_eq_zero (le_of_lt hz)) (hin z hzK)
          · rfl
        · filter_upwards [(hKcl.isOpen_compl.preimage
            (continuous_fst.comp hi2.continuous)).mem_nhds hpK] with z hz
          exact if_neg hz
      exact (hgsq p).congr_of_eventuallyEq hev
  -- near the bottom the squeeze is the identity
  have hsmall : ∀ σ ∈ Icc 0 (c₀ / 4), ∀ y,
      sq (halfLineMk σ, y) = (halfLineMk σ, y) := fun σ hσ y => by
    simp only [hsq]
    rw [halfLineMap_mk _ hσ.1, hφid σ hσ.2]
  have h00 : (0 : ℝ) ∈ Icc 0 (c₀ / 4) := ⟨le_rfl, by positivity⟩
  have hvert0 : ∀ y, vert (halfLineMk 0, y) = q (i y) := fun y => by
    simp [hvert, hsmall 0 h00]
  refine ⟨g', c₀ / 4, by positivity, hsmooth, fun y => ?_, fun y => ?_,
    fun σ hσ y hy => ?_, fun σ hσ x z hxz y hy => ?_⟩
  · simp only [hg']
    split_ifs with hy
    · rw [show mix (halfLineMk 0, y) = q (i y) by
        simp only [hmix, hvert0, hsmall 0 h00, hg0]
        rw [← add_smul, sub_add_cancel, one_smul]]
      exact (hL.lensPoint_lensCoord (hKH hy)).1
    · rw [hsmall 0 h00, hg0]
  · -- the rate
    have hf := hasDerivWithinAt_halfLine ((contMDiff_regionFun hs).comp hsmooth) le_rfl y
    have ha := hasDerivWithinAt_halfLine ((contMDiff_regionFun hs).comp hg) le_rfl y
    have hslope : ∀ {F : ℝ → ℝ} {d : ℝ}, F 0 = 0 → HasDerivWithinAt F d (Ici 0) 0 →
        Tendsto (fun σ => F σ / σ) (𝓝[>] 0) (𝓝 d) := fun {F d} h0 hF =>
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (hF.mono Ioi_subset_Ici_self)).congr fun σ => by
          rw [slope_def_field, h0, sub_zero, sub_zero]
    have hev0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Icc 0 (c₀ / 4) :=
      mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < c₀ / 4 by positivity))))
        fun σ hσ => ⟨le_of_lt hσ.1, hσ.2⟩
    have hlev : regionFun h (i y) = 0 := by rw [regionFun, hlevel, sub_self]
    have hzero : ∀ {k : EuclideanHalfSpace 1 × T → X × ℝ}, k (halfLineMk 0, y) = i y →
        (regionFun h ∘ k) (halfLineMk 0, y) = 0 := fun {k} hk => by
      rw [Function.comp_apply, hk, hlev]
    by_cases hy : (i y).1 ∈ K
    swap
    · have hf0 : (regionFun h ∘ g') (halfLineMk 0, y) = 0 :=
        hzero (by simp only [hg', if_neg hy, hsmall 0 h00, hg0])
      refine lt_of_lt_of_eq (hrate y) (tendsto_nhds_unique (hslope (hzero (hg0 y)) ha)
        ((hslope hf0 hf).congr' (hev0.mono fun σ hσ => ?_)))
      simp only [Function.comp_apply, hg', if_neg hy, hsmall σ hσ y]
    have hyH := hKH hy
    set κG : X → ℝ := fun x => κ (invFunOn G (heightPart J) x) with hκG
    have hκc : ∀ x ∈ H, ContinuousAt κG x := fun x hx =>
      (hL.contMDiffOn.contMDiffAt (hL.isOpen_heightPart.mem_nhds (invFunOn_mem hx))).continuousAt
        |>.comp (hL.contMDiffAt_invFunOn hx).continuousAt
    have hκpos : ∀ x ∈ H, 0 < κG x := fun x hx => (hL.height _ (invFunOn_mem hx)).1
    have hg'0 : g' (halfLineMk 0, y) = i y := by
      simp only [hg', if_pos hy, hmix, hvert0, hsmall 0 h00, hg0]
      rw [← add_smul, sub_add_cancel, one_smul]
      exact (hL.lensPoint_lensCoord hyH).1
    set w := q (i y) with hw
    set μ := capWeight b w with hμ
    obtain ⟨hμ0, hμ1⟩ : 0 ≤ μ ∧ μ ≤ 1 := capWeight_mem b w
    have hball : w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = 1 := by
      have := hL.regionFun_eq hyH
      rw [hlev, ballDefect] at this
      linarith [(mul_eq_zero.1 this.symm).resolve_left (hκpos _ hyH).ne']
    set L : ℝ → ℝ := fun σ => κG (g' (halfLineMk σ, y)).1 *
      ((1 - μ) * ((regionFun h ∘ g) (halfLineMk σ, y) / σ) / κG (g (halfLineMk σ, y)).1 +
        μ * (2 * (side b * w.2.2) * ν - ν ^ 2 * σ)) with hLdef
    have hcont : ∀ {k : EuclideanHalfSpace 1 × T → X × ℝ}, Continuous k →
        k (halfLineMk 0, y) = i y →
        Tendsto (fun σ => κG (k (halfLineMk σ, y)).1) (𝓝[>] 0) (𝓝 (κG (i y).1)) :=
      fun {k} hk hk0 => by
        have h1 : Tendsto (fun σ => (k (halfLineMk σ, y)).1) (𝓝[>] (0 : ℝ)) (𝓝 (i y).1) :=
          hk0 ▸ ((continuous_fst.comp (hk.comp
            (continuous_halfLineMk.prodMk continuous_const))).tendsto 0).mono_left
            nhdsWithin_le_nhds
        exact (hκc _ hyH).tendsto.comp h1
    have hLlim : Tendsto L (𝓝[>] 0) (𝓝 (κG (i y).1 *
        ((1 - μ) * halfLineRate (I := 𝓡 2) (regionFun h ∘ g) (halfLineMk 0, y) / κG (i y).1 +
          μ * (2 * (side b * w.2.2) * ν - ν ^ 2 * 0)))) :=
      (hcont hsmooth.continuous hg'0).mul ((((hslope (hzero (hg0 y)) ha).const_mul (1 - μ)).div
        (hcont hg.continuous (hg0 y)) (hκpos _ hyH).ne').add
          (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (ν ^ 2) |>.const_sub _).const_mul
            μ))
    have hle : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        L σ ≤ (regionFun h ∘ g') (halfLineMk σ, y) / σ := by
      filter_upwards [hev0, self_mem_nhdsWithin] with σ hσ hσpos
      have hσ0 : (0 : ℝ) < σ := hσpos
      have hgΩ' := hin (halfLineMk σ, y) hy
      have hgΩ : g (halfLineMk σ, y) ∈ Ω := by rwa [hsmall σ hσ y] at hgΩ'
      set a := q (g (halfLineMk σ, y)) with ha'
      obtain ⟨hmd, hmz⟩ := hmix_mem (halfLineMk σ, y) hyH hgΩ'
      have hv : vert (halfLineMk σ, y) = (w.1, w.2.1, w.2.2 - side b * (ν * σ)) := by
        simp only [hvert, hsmall σ hσ y, halfLineCoord_mk_of_nonneg hσ.1, ← hw]
      have hm : mix (halfLineMk σ, y) =
          (1 - μ) • a + μ • (w.1, w.2.1, w.2.2 - side b * (ν * σ)) := by
        simp only [hmix, hv, hsmall σ hσ y, hχ, ← hw, ← hμ, ← ha']
      have hfval : g' (halfLineMk σ, y) = lensPoint G κ (mix (halfLineMk σ, y)) := if_pos hy
      have hgH : (g' (halfLineMk σ, y)).1 ∈ H := hfval ▸ mem_image_of_mem G (by
        show (flatCoord (flatPt _)).2 ∈ J
        rw [flatCoord_flatPt hmd]
        exact hJ _ hmz)
      have e1 : (regionFun h ∘ g') (halfLineMk σ, y) =
          κG (g' (halfLineMk σ, y)).1 * ballDefect (mix (halfLineMk σ, y)) := by
        rw [Function.comp_apply, hL.regionFun_eq hgH]
        congr 1
        rw [hfval, hL.lensCoord_lensPoint hmd (hJ _ hmz)]
      have e2 : (regionFun h ∘ g) (halfLineMk σ, y) =
          κG (g (halfLineMk σ, y)).1 * ballDefect a := hL.regionFun_eq hgΩ.1
      have e3 : ballDefect (w.1, w.2.1, w.2.2 - side b * (ν * σ)) =
          σ * (2 * (side b * w.2.2) * ν - ν ^ 2 * σ) := by
        simp only [ballDefect]
        linear_combination -hball - (ν * σ) ^ 2 * hs2
      have hmono := ballDefect_mean_le hμ0 hμ1 a (w.1, w.2.1, w.2.2 - side b * (ν * σ))
      rw [← hm, e3] at hmono
      have hka := hκpos _ hgΩ.1
      rw [hLdef, e1, le_div_iff₀ hσ0]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmono (hκpos _ hgH).le)
      simp only [e2]
      field_simp
    refine lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto hLlim (hslope (hzero hg'0) hf) hle)
    refine mul_pos (hκpos _ hyH) ?_
    rw [mul_zero, sub_zero]
    rcases eq_or_ne μ 0 with h0 | h0
    · rw [h0, sub_zero, one_mul, zero_mul, add_zero]
      exact div_pos (hrate y) (hκpos _ hyH)
    · have hz : 1 / 4 < side b * w.2.2 := not_le.1 fun hle' => h0 (capWeight_eq_zero hle')
      exact add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg (sub_nonneg.2 hμ1) (hrate y).le) (hκpos _ hyH).le)
        (mul_pos (hμ0.lt_of_ne' h0) (mul_pos (mul_pos two_pos (by linarith)) hν))
  · simp only [hg', if_neg hy, hsmall σ hσ y]
  · have hR : 1 / 2 ≤ chordRadius x z := Real.le_sqrt_of_sq_le (by linarith)
    have hsR : side b * (side b * chordRadius x z) = chordRadius x z := by
      rw [← mul_assoc, hs2, one_mul]
    have hmem : (x, side b * chordRadius x z) ∈ disc := by
      show x ^ 2 + (side b * chordRadius x z) ^ 2 ≤ 1
      rw [mul_pow, pow_two (side b), hs2, one_mul,
        show chordRadius x z ^ 2 = 1 - x ^ 2 - z ^ 2 from Real.sq_sqrt (by linarith)]
      linarith [sq_nonneg z]
    have hzJ : side b * chordRadius x z ∈ J := hJ _ (by rw [hsR]; linarith)
    have hqy : q (i y) = (x, z, side b * chordRadius x z) := by
      rw [hy]
      exact hL.lensCoord_lensPoint hmem hzJ
    have hyH : (i y).1 ∈ H := hy ▸ mem_image_of_mem G (by
      show (flatCoord (flatPt _)).2 ∈ J
      rw [flatCoord_flatPt hmem]
      exact hzJ)
    have hyK : (i y).1 ∈ K := (hK_mem _ hyH).2 (by rw [hqy, hsR]; linarith)
    have hone : capWeight b (x, z, side b * chordRadius x z) = 1 :=
      capWeight_eq_one hxz (by rw [hsR]; exact hR)
    simp only [hg', if_pos hyK, hmix, hχ, hqy, hone, hvert, hsmall σ hσ y,
      halfLineCoord_mk_of_nonneg hσ.1, sub_self, zero_smul, one_smul, zero_add]
    rw [mul_sub]

end IsLensChart

end DefectTQFT.FlatDisc

end
