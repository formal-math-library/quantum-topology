/-
The collar of the standard handlebody along the radii at height one half.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LineCollar
import Canon.Bridge.Proofs.GilmerMasbaum.Position.RimArcs
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar

/-!
# The collar is radial near the rim

Near the outer circle the profile of the standard handlebody depends on the radius alone, so the
normal lines at the rim are the radii: at height one half the collar runs from the rim inwards
along the radii, at a depth which is a function of the radius alone.

## Main definitions

* `GilmerMasbaum.rimAt g φ`: the point of the rim at the angle `φ`.

## Main results

* `GilmerMasbaum.exists_rimDepth`: the depth along the radii.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace GilmerMasbaum

open Canon Canon.HandlebodyProfile
open Canon.RegularFunction (incl toFun_incl)
open Canon.StandardPair (height height_lt_iff)

/-- The point of the rim of the standard surface at the angle `φ`. -/
def rimAt (g : ℕ) (φ : ℝ) : Surface g :=
  ⟨!₂[(3 * (g : ℝ) + 2) * Real.cos φ, (3 * (g : ℝ) + 2) * Real.sin φ, 0], rounded_rim g φ⟩

/-- The rounded profile near the rim at height zero, as a function of the radius. -/
private def rimValue (g : ℕ) (r : ℝ) : ℝ := edge - bump (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - r ^ 2))

private theorem rounded_radius {g : ℕ} {r : ℝ} (φ : ℝ)
    (h : (3 * (g : ℝ) + 2) ^ 2 - r ^ 2 < 1 / 2) :
    rounded g !₂[r * Real.cos φ, r * Real.sin φ, 0] = rimValue g r := by
  have hf : factor g none !₂[r * Real.cos φ, r * Real.sin φ, 0] =
      (3 * (g : ℝ) + 2) ^ 2 - r ^ 2 := by
    simp [factor, mul_pow]
    linear_combination (r ^ 2) * Real.cos_sq_add_sin_sq φ
  rw [rounded, profile_eq_of_factor_lt (k := none) (by rwa [hf]), hf]
  simp [rimValue]

/-- At the rim the gradient points to the axis with one length. -/
theorem gradient_rimAt (g : ℕ) (φ : ℝ) :
    StandardCollar.gradient g (incl (rimAt g φ)) =
      (-(4 * (3 * (g : ℝ) + 2) * deriv bump 1)) • !₂[Real.cos φ, Real.sin φ, 0] := by
  set R : ℝ := 3 * (g : ℝ) + 2
  set q : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.cos φ, R * Real.sin φ, 0] with hq
  have hev : rounded g =ᶠ[𝓝 q] fun y => edge - bump (1 - 2 * (R ^ 2 - (y 0 ^ 2 + y 1 ^ 2))) -
      y 2 ^ 2 := by
    have h0 : factor g none q < 1 / 2 := by
      simp [factor, hq, mul_pow, R]
      nlinarith [Real.cos_sq_add_sin_sq φ]
    filter_upwards [(contDiff_factor g none).continuous.continuousAt.eventually_lt
      continuousAt_const h0] with y hy
    rw [rounded, profile_eq_of_factor_lt hy]
    rfl
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hd : ∀ i, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i ^ 2) ((2 * q i) • pr i) q :=
    fun i => ((pr i).hasFDerivAt.pow 2).congr_fderiv (by ext; simp [pr])
  have hR : R ^ 2 - (q 0 ^ 2 + q 1 ^ 2) = 0 := by
    simp [hq]; linear_combination (-R ^ 2) * Real.cos_sq_add_sin_sq φ
  have hb : HasDerivAt bump (deriv bump 1) (1 - 2 * (R ^ 2 - (q 0 ^ 2 + q 1 ^ 2))) := by
    rw [hR, mul_zero, sub_zero]
    exact ((contDiff_bump.differentiable (by simp)) 1).hasDerivAt
  have h := ((hb.comp_hasFDerivAt q
    ((((hd 0).add (hd 1)).const_sub (R ^ 2)).const_mul 2 |>.const_sub 1)).const_sub edge).sub (hd 2)
  have hfd : fderiv ℝ (rounded g) q = _ := hev.fderiv_eq.trans h.fderiv
  ext i
  show fderiv ℝ (rounded g) q (EuclideanSpace.single i 1) = _
  rw [hfd]
  fin_cases i <;> simp [pr, hq, R] <;> ring

/-- **The depth along the radii.**  For some radius `r₀` inside the rim the collar sends the point
of the rim at the angle `φ` and the height of the depth `δ r` to the point of radius `r` at the
angle `φ` and the height one half, for `r₀ ≤ r` inside the rim; `δ` takes every depth up to
`δ r₀` there, decreasing strictly. -/
theorem exists_rimDepth (g : ℕ) : ∃ (r₀ : ℝ) (δ : ℝ → ℝ),
    3 * (g : ℝ) + 3 / 2 < r₀ ∧ r₀ < 3 * g + 2 ∧ StrictAntiOn δ (Ico r₀ (3 * g + 2)) ∧
      (∀ r ∈ Ico r₀ (3 * (g : ℝ) + 2), ∀ φ,
        (StandardCollar.collar g (rimAt g φ, height (δ r)) : EuclideanSpace ℝ (Fin 3)) =
          !₂[r * Real.cos φ, r * Real.sin φ, 1 / 2]) ∧
      ∀ s ≤ δ r₀, ∃ r ∈ Ico r₀ (3 * (g : ℝ) + 2), δ r = s := by
  classical
  set R : ℝ := 3 * (g : ℝ) + 2 with hR
  set G : ℝ := 4 * R * deriv bump 1 with hG
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG0 : 0 < G := by
    have := deriv_bump_pos one_pos
    positivity
  have hw := (StandardCollar.width_spec g).1
  have hL := (StandardCollar.level_spec g).1
  have hc : Continuous (rimValue g) := by
    exact continuous_const.sub (contDiff_bump.continuous.comp (by fun_prop))
  have hvR : rimValue g R = 0 := by simp [rimValue, edge, R]
  -- a radius from which the radii lie in the band
  have hev : ∀ᶠ r in 𝓝[<] R, 3 * (g : ℝ) + 3 / 2 < r ∧ R ^ 2 - r ^ 2 < 1 / 2 ∧
      (R - r) / G < StandardCollar.width g ∧ rimValue g r < StandardCollar.level g := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (eventually_gt_nhds (by simp only [R]; linarith)).and ((ContinuousAt.eventually_lt
      (by fun_prop) continuousAt_const (by norm_num)).and ((ContinuousAt.eventually_lt
      (by fun_prop) continuousAt_const (by simpa using hw)).and
      (hc.continuousAt.eventually_lt continuousAt_const (by rw [hvR]; exact hL))))
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := R)).1 hev
  set r₀ := (l + R) / 2
  have hr₀ : r₀ < R := by simp only [r₀]; linarith [mem_Iio.1 hl]
  have hmem : ∀ r ∈ Ico r₀ R, 3 * (g : ℝ) + 3 / 2 < r ∧ R ^ 2 - r ^ 2 < 1 / 2 ∧
      (R - r) / G < StandardCollar.width g ∧ rimValue g r < StandardCollar.level g := fun r hr =>
    hsub ⟨by simp only [r₀, mem_Ico] at hr; linarith [mem_Iio.1 hl, hr.1], hr.2⟩
  have hanti : StrictAntiOn (rimValue g) (Icc r₀ R) := fun r hr r' hr' h => by
    have e : ∀ x ∈ Icc r₀ R, 0 ≤ x ∧ 0 ≤ 1 - 2 * (R ^ 2 - x ^ 2) := fun x hx => by
      have := hmem r₀ ⟨le_rfl, hr₀⟩
      have hx0 : 0 ≤ r₀ := by linarith [this.1]
      exact ⟨hx0.trans hx.1, by nlinarith [hx.1, this.2.1]⟩
    refine sub_lt_sub_left (strictMonoOn_bump (e r hr).2 (e r' hr').2 ?_) _
    nlinarith [(e r hr).1]
  -- the depth
  have hpos : ∀ r ∈ Ico r₀ R, 0 < rimValue g r := fun r hr => by
    rw [← hvR]
    exact hanti (Ico_subset_Icc_self hr) ⟨hr₀.le, le_rfl⟩ hr.2
  have hδ : ∀ r ∈ Ico r₀ R, ∃ s, (height s : ℝ) = 1 - rimValue g r / StandardCollar.level g :=
    fun r hr => by
    have h1 : rimValue g r / StandardCollar.level g < 1 := (div_lt_one hL).2 (hmem r hr).2.2.2
    have h0 : 0 < rimValue g r / StandardCollar.level g := div_pos (hpos r hr) hL
    obtain ⟨s, hs⟩ := exists_height_eq ⟨1 - rimValue g r / StandardCollar.level g,
      by linarith, by linarith⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  let δ : ℝ → ℝ := fun r => if hr : r ∈ Ico r₀ R then (hδ r hr).choose else 0
  have hδs : ∀ r ∈ Ico r₀ R, (height (δ r) : ℝ) = 1 - rimValue g r / StandardCollar.level g :=
    fun r hr => by
      simp only [δ, dif_pos hr]
      exact (hδ r hr).choose_spec
  have hδa : StrictAntiOn δ (Ico r₀ R) := fun r hr r' hr' h => by
    refine height_lt_iff.1 (show (height (δ r) : ℝ) < height (δ r') from ?_)
    rw [hδs r hr, hδs r' hr']
    have := div_lt_div_of_pos_right
      (hanti (Ico_subset_Icc_self hr) (Ico_subset_Icc_self hr') h) hL
    linarith
  refine ⟨r₀, δ, (hmem r₀ ⟨le_rfl, hr₀⟩).1, hr₀, hδa, fun r hr φ => ?_, fun s hs => ?_⟩
  · obtain ⟨-, h2, h3, -⟩ := hmem r hr
    set q : EuclideanSpace ℝ (Fin 3) := !₂[r * Real.cos φ, r * Real.sin φ, 0] with hq
    set y : Surface g × ℝ := (rimAt g φ, (R - r) / G)
    have ht : 0 < (R - r) / G := div_pos (by linarith [hr.2]) hG0
    have hy : y ∈ StandardCollar.band g :=
      ⟨mem_univ _, by linarith, by linarith⟩
    have hny : StandardCollar.normalMap g y = q := by
      have hne : G ≠ 0 := hG0.ne'
      simp only [StandardCollar.normalMap, y, gradient_rimAt]
      ext i
      fin_cases i <;> simp [incl, rimAt, hq, ← hR, ← hG] <;> field_simp <;> ring
    have hlp : StandardCollar.levelPoint g (rimAt g φ, height (δ r)) =
        StandardCollar.climb g y := by
      refine Prod.ext rfl ?_
      show StandardCollar.level g * (1 - (height (δ r) : ℝ)) =
        rounded g (StandardCollar.normalMap g y)
      rw [hδs r hr, hny, hq, rounded_radius φ h2, sub_sub_cancel, mul_div_cancel₀ _ hL.ne']
    show HandlebodyProfile.squeeze g (StandardCollar.normalMap g (StandardCollar.sink g _)) = _
    rw [hlp, StandardCollar.sink, (StandardCollar.injOn_climb g).leftInvOn_invFunOn hy, hny]
    ext i
    fin_cases i <;> simp [HandlebodyProfile.squeeze, hq]
  · have hv : StandardCollar.level g * (1 - (height s : ℝ)) ∈
        Ioc (rimValue g R) (rimValue g r₀) := by
      refine ⟨hvR ▸ mul_pos hL (sub_pos.2 (height s).2.2), ?_⟩
      have h1 : (height (δ r₀) : ℝ) ≤ height s := by
        rcases hs.lt_or_eq with h | rfl
        · exact (height_lt_iff.2 h).le
        · exact le_rfl
      rw [hδs r₀ ⟨le_rfl, hr₀⟩] at h1
      calc _ ≤ StandardCollar.level g * (rimValue g r₀ / StandardCollar.level g) :=
            mul_le_mul_of_nonneg_left (by linarith) hL.le
        _ = rimValue g r₀ := mul_div_cancel₀ _ hL.ne'
    obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc' hr₀.le hc.continuousOn (Ioc_subset_Icc_self hv)
    have hr' : r ∈ Ico r₀ R := ⟨hr.1, lt_of_le_of_ne hr.2 fun e => hv.1.ne (by rw [← hrv, e])⟩
    refine ⟨r, hr', StandardPair.height_injective (Subtype.ext ?_)⟩
    rw [hδs r hr', hrv, mul_div_cancel_left₀ _ hL.ne']
    ring

end GilmerMasbaum

end
