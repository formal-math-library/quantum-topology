/-
Coordinates of the middle plane from below the holes up along the legs to the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.DeepPoints
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.RimStrip

/-!
# Plane coordinates along the legs

In the coordinates `(s, y)` with `x = s H y` the legs are the lines of constant `s`.  A second
coordinate `t ≤ 1` is read as the height `t / 2 - 13 / 25` for `t ≤ -9 / 10`, below the holes, and
as the height at which the ray of slope `s` has the depth `w - t` for `-1 / 2 ≤ t`, so that the
points of a slot with `t ≤ 0` lie in the core at depth `w`.

## Main definitions

* `Canon.BHMVPlanar.planeShare t`: the change over.
* `Canon.BHMVPlanar.planeHeight g w s t`: the height of the point `(s, t)`.
* `Canon.BHMVPlanar.legPlane g w s t`: the point.

## Main results

* `Canon.BHMVPlanar.deriv_planeHeight_pos`, `Canon.BHMVPlanar.legPlane_injOn`
* `Canon.BHMVPlanar.planePoint_mem_openCore`
-/

noncomputable section

open Set Function Real
open GilmerMasbaum (rimCollar rimRadius sectorHeight sectorPoint openCore)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {w s t : ℝ}

/-- The change over from the levels below the holes to the depths. -/
def planeShare (t : ℝ) : ℝ := smoothTransition ((10 * t + 9) / 4)

theorem contDiff_planeShare : ContDiff ℝ ∞ planeShare :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem planeShare_eq_zero (h : t ≤ -(9 / 10)) : planeShare t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem planeShare_eq_one (h : -(1 / 2) ≤ t) : planeShare t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem planeShare_mem (t : ℝ) : planeShare t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem deriv_planeShare_nonneg (t : ℝ) : 0 ≤ deriv planeShare t :=
  (smoothTransition.monotone.comp fun _ _ h => by linarith).deriv_nonneg

/-- The height of the point of slope `s` and time `t`. -/
def planeHeight (g : ℕ) (w s t : ℝ) : ℝ :=
  (1 - planeShare t) * (t / 2 - 13 / 25) + planeShare t * sectorHeight g (w - t) s

/-- The point of the plane of slope `s` and time `t`. -/
def legPlane (g : ℕ) (w s t : ℝ) : ℝ × ℝ :=
  (s * legLevel g (planeHeight g w s t), planeHeight g w s t)

theorem planeHeight_of_le (h : t ≤ -(9 / 10)) : planeHeight g w s t = t / 2 - 13 / 25 := by
  simp [planeHeight, planeShare_eq_zero h]

theorem planeHeight_of_ge (h : -(1 / 2) ≤ t) :
    planeHeight g w s t = sectorHeight g (w - t) s := by
  simp [planeHeight, planeShare_eq_one h]

theorem sectorHeight_pos (g : ℕ) (w s : ℝ) : 0 < sectorHeight g w s :=
  div_pos (GilmerMasbaum.rimRadius_spec g w).1 (GilmerMasbaum.sqrt_one_add_sq_pos s)

theorem contDiff_planeHeight (w : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => planeHeight g w p.1 p.2 := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => sectorHeight g (w - p.2) p.1 :=
    (((GilmerMasbaum.contDiff_rimRadius g).comp (contDiff_const.sub contDiff_snd)).div
      ((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun p => by positivity)
      fun p => (GilmerMasbaum.sqrt_one_add_sq_pos p.1).ne')
  have hc := contDiff_planeShare.comp (contDiff_snd (E := ℝ) (F := ℝ))
  exact ((contDiff_const.sub hc).mul
    ((contDiff_snd.div_const 2).sub contDiff_const)).add (hc.mul hd)

/-- The plane coordinates are smooth. -/
theorem contDiff_legPlane (w : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => legPlane g w p.1 p.2 :=
  (contDiff_fst.mul ((contDiff_legLevel g).comp (contDiff_planeHeight w))).prodMk
    (contDiff_planeHeight w)

/-- The height rises with the time. -/
theorem deriv_planeHeight_pos (ht : t ≤ 1) :
    0 < deriv (planeHeight g w s) t := by
  have hr := ((GilmerMasbaum.contDiff_rimRadius g).differentiable (by simp) (w - t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_sub w)
  have hl := (contDiff_planeShare.differentiable (by simp) t).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => t / 2 - 13 / 25) (1 / 2) t :=
    ((hasDerivAt_id t).div_const 2).sub_const _
  have h := ((hl.const_sub 1).mul hlin).add
    (hl.mul (hr.div_const (√(1 + s ^ 2))))
  have e : (fun t => (1 - planeShare t) * (t / 2 - 13 / 25) +
      planeShare t * (rimRadius g (w - t) / √(1 + s ^ 2))) = planeHeight g w s := rfl
  rw [(h.congr_of_eventuallyEq (.of_eq e.symm)).deriv]
  obtain ⟨h0, h1⟩ := planeShare_mem t
  have hd := deriv_planeShare_nonneg t
  have hσ := sectorHeight_pos g (w - t) s
  rw [sectorHeight] at hσ
  have hgap : 0 < rimRadius g (w - t) / √(1 + s ^ 2) - (t / 2 - 13 / 25) := by linarith
  have hfall : 0 < -deriv (rimRadius g) (w - t) / √(1 + s ^ 2) :=
    div_pos (neg_pos.2 (GilmerMasbaum.deriv_rimRadius_neg g _)) (GilmerMasbaum.sqrt_one_add_sq_pos s)
  have hmix : 0 < (1 - planeShare t) * (1 / 2) +
      planeShare t * (-deriv (rimRadius g) (w - t) / √(1 + s ^ 2)) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h hfall
      nlinarith
  have hlast := mul_nonneg hd hgap.le
  simp only [comp_apply] at *
  rw [show -deriv (rimRadius g) (w - t) / √(1 + s ^ 2) =
    -(deriv (rimRadius g) (w - t) / √(1 + s ^ 2)) from neg_div _ _] at hmix
  ring_nf at hmix hlast ⊢
  linarith

/-- The height rises strictly up to the time one. -/
theorem strictMonoOn_planeHeight :
    StrictMonoOn (planeHeight g w s) (Iic 1) :=
  strictMonoOn_of_deriv_pos (convex_Iic 1)
    ((contDiff_planeHeight w).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    fun t ht => deriv_planeHeight_pos (interior_subset (s := Iic (1 : ℝ)) ht : t ∈ Iic (1 : ℝ))

/-- The plane coordinates are injective up to the time one. -/
theorem legPlane_injOn (w : ℝ) :
    InjOn (fun p : ℝ × ℝ => legPlane g w p.1 p.2) {p | p.2 ≤ 1} := by
  rintro ⟨s, t⟩ ht ⟨s', t'⟩ ht' h
  simp only [legPlane, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  rw [hy] at hx
  obtain rfl := mul_right_cancel₀ (legLevel_pos g _).ne' hx
  exact Prod.ext rfl ((strictMonoOn_planeHeight).injOn ht ht' hy)

/-- A point of the middle plane. -/
def planePoint (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[q.1, q.2, 1 / 2]

/-- A point of the middle plane below the holes and inside the rim is beyond all windows. -/
theorem le_factor_of_below {q : ℝ × ℝ} (hx : q.1 ∈ Icc (-(1 / 100) : ℝ) (3 * g + 63 / 50))
    (hy : q.2 ∈ Icc (-(151 / 100) : ℝ) (-(101 / 100))) (k : Option (Fin g)) :
    crossWindow g ≤ HandlebodyProfile.factor g k (planePoint q) := by
  have hw := (crossWindow_mem g).2
  have hy2 : q.2 ^ 2 ≤ (151 / 100) ^ 2 := by nlinarith [hy.1, hy.2]
  have hy1 : (101 / 100 : ℝ) ^ 2 ≤ q.2 ^ 2 := by nlinarith [hy.2]
  cases k with
  | none =>
    have hx2 : q.1 ^ 2 ≤ (3 * (g : ℝ) + 63 / 50) ^ 2 := by
      nlinarith [hx.1, hx.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    simp only [HandlebodyProfile.factor, planePoint, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  | some i =>
    simp only [HandlebodyProfile.factor, planePoint, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (q.1 - 3 * ((i : ℕ) + 1))]

variable {S : BordismB.ClosedOrientedManifold 2}
  {e : S.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}

/-- **The points below the seam are in the open core**: below the holes over the whole row, and
up to the time zero over the slots. -/
theorem planePoint_mem_openCore
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e)
    (hw : ∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2)
    (h : (t ∈ Icc (-(99 / 50) : ℝ) (-(49 / 50)) ∧
        s * crossHeight g ∈ Icc (-(1 / 100) : ℝ) (3 * g + 63 / 50)) ∨
      (t ∈ Ico (-(49 / 50) : ℝ) 0 ∧ s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g))) :
    planePoint (legPlane g w s t) ∈ openCore (rimCollar e) w := by
  have hww := hw w (by linarith)
  obtain ⟨hy0, hy0'⟩ := crossHeight_mem g
  obtain ⟨hcw, hcw'⟩ := crossWindow_mem g
  rcases h with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · have hy : planeHeight g w s t = t / 2 - 13 / 25 := planeHeight_of_le (by linarith [ht.2])
    refine GilmerMasbaum.mem_openCore_of_le_factor e he hww rfl
      (le_factor_of_below ?_ ⟨?_, ?_⟩)
    · simpa only [legPlane, legLevel_of_le (.inl (show planeHeight g w s t ≤ 4 / 5 by
        rw [hy]; linarith [ht.2]))] using hs
    all_goals simp only [legPlane, hy]; linarith [ht.1, ht.2]
  · set y := planeHeight g w s t with hy
    have hlt : y < sectorHeight g w s := by
      have := strictMonoOn_planeHeight (g := g) (w := w) (s := s)
        (mem_Iic.2 (show t ≤ 1 by linarith [ht.2])) (mem_Iic.2 zero_le_one) ht.2
      rwa [planeHeight_of_ge (t := 0) (by norm_num), sub_zero] at this
    obtain ⟨hσ, hσ'⟩ := abs_lt.1 (GilmerMasbaum.abs_sectorHeight_sub_lt hs hww)
    have hlow : -(101 / 100) ≤ y := by
      have := (strictMonoOn_planeHeight (g := g) (w := w) (s := s)).monotoneOn
        (mem_Iic.2 (show -(49 / 50 : ℝ) ≤ 1 by norm_num))
        (mem_Iic.2 (show t ≤ 1 by linarith [ht.2])) ht.1
      rw [planeHeight_of_le (by norm_num), ← hy] at this
      linarith
    rcases le_or_gt (crossHeight g - crossWindow g) y with hin | hout
    · have habs : |y - crossHeight g| ≤ crossWindow g := abs_le.2 ⟨by linarith, by linarith⟩
      have e0 : planePoint (legPlane g w s t) = sectorPoint s y := by
        rw [planePoint, legPlane, ← hy, legLevel_of_abs_le habs]; rfl
      exact e0 ▸ (GilmerMasbaum.sectorPoint_mem_openCore_iff he habs).2 hlt
    · refine GilmerMasbaum.mem_openCore_of_le_factor e he hww rfl fun k => ?_
      obtain ⟨hxl, hxr⟩ := leg_mem hs y
      cases k with
      | none =>
        simp only [HandlebodyProfile.factor, planePoint, legPlane, ← hy, PiLp.toLp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases le_or_gt (-(4 / 5)) y with h4 | h4
        · linarith [sq_leg_lt hs h4 hout.le]
        · have hy2 : y ^ 2 ≤ (101 / 100) ^ 2 := by nlinarith
          have hx2 : (s * legLevel g y) ^ 2 ≤ (3 * (g : ℝ) + 3 / 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hxr.le 2
          nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      | some i =>
        have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
        simp only [HandlebodyProfile.factor, planePoint, legPlane, ← hy, PiLp.toLp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hx1 : 6 / 5 < s * legLevel g y - 3 * ((i : ℕ) + 1) := by linarith
        nlinarith [sq_nonneg y]

end Canon.BHMVPlanar

end
