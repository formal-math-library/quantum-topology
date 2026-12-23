/-
Lifts of discs in an annulus to the strip of its band coordinates.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.BandCut
import Canon.Lemmas.FloerAnalysis.TRI.PolygonIndexJumps

/-!
# Discs in a band

Band coordinates are a covering of the annulus by the strip `|t| < 1`, a local homeomorphism.
So a disc in the annulus lifts to the strip.  Along a connected part of the disc that the lift
keeps over a set of isolated angles its angle is constant.

## Main results

* `FloerAnalysis.Isotopy.IsBand.isLocalHomeomorph_strip`: the local homeomorphism.
* `FloerAnalysis.Isotopy.IsBand.exists_discLift`: the lift of a disc.
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}

/-- Membership in the strip. -/
theorem mem_bandStrip {p : ℝ × ℝ} : p ∈ bandStrip ↔ |p.2| < 1 := by
  simp [bandStrip, abs_lt]

/-- The strip is convex. -/
theorem convex_bandStrip : Convex ℝ bandStrip :=
  convex_univ.prod (convex_Ioo _ _)

/-- Band coordinates are a local homeomorphism on the strip. -/
theorem IsBand.isLocalHomeomorph_strip (hG : IsBand G) :
    IsLocalHomeomorph fun p : bandStrip => G p := by
  have h : IsLocalHomeomorphOn G bandStrip := IsLocalHomeomorphOn.mk G bandStrip fun p hp => by
    obtain ⟨Φ, hpΦ, hΦ⟩ := hG.isLocalDiffeomorphAt p (mem_bandStrip.1 hp)
    exact ⟨Φ.toOpenPartialHomeomorph, hpΦ, fun x hx => hΦ hx⟩
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    (h.comp isOpen_bandStrip.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun p _ => p.2)

/-- The image of the strip is open. -/
theorem IsBand.isOpen_image_strip (hG : IsBand G) : IsOpen (G '' bandStrip) := by
  have h := hG.isLocalHomeomorph_strip.isOpenMap.isOpen_range
  convert h using 1
  ext x
  simp

/-- **The lift of a disc in a band.**  A map of the closed disc into the annulus has a continuous
lift to the strip with any given value over one point. -/
theorem IsBand.exists_discLift (hG : IsBand G) {f : ℂ → S}
    (hf : ContinuousOn f (closedBall 0 1)) (hfm : MapsTo f (closedBall 0 1) (G '' bandStrip))
    {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ bandStrip)
    (h₀ : G p₀ = f z₀) :
    ∃ w : ℂ → ℝ × ℝ, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) bandStrip ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, G (w z) = f z) ∧ w z₀ = p₀ := by
  classical
  choose! P hP hPx using fun (x : S) (hx : x ∈ G '' bandStrip) => hx
  -- the angle and the height are continuous on the annulus
  have hc : ∀ x ∈ G '' bandStrip,
      ContinuousAt (fun x => Complex.exp ((P x).1 * Complex.I)) x ∧
        ContinuousAt (fun x => (P x).2) x := by
    intro x hx
    obtain ⟨Φ, hpΦ, hΦ⟩ := hG.isLocalDiffeomorphAt (P x) (mem_bandStrip.1 (hP x hx))
    set e := Φ.toOpenPartialHomeomorph
    have hxe : e (P x) = x := (hΦ hpΦ).symm.trans (hPx x hx)
    have htgt : x ∈ e.target := hxe ▸ e.map_source hpΦ
    have hinv : ContinuousAt e.symm x := e.continuousAt_symm htgt
    have hback : e.symm x = P x := (congrArg e.symm hxe.symm).trans (e.left_inv hpΦ)
    have hnear : ∀ᶠ y in 𝓝 x, (P y).2 = (e.symm y).2 ∧
        Complex.exp ((P y).1 * Complex.I) = Complex.exp ((e.symm y).1 * Complex.I) := by
      filter_upwards [hG.isOpen_image_strip.mem_nhds hx, e.open_target.mem_nhds htgt,
        hinv.preimage_mem_nhds (isOpen_bandStrip.mem_nhds (hback.symm ▸ hP x hx))] with y hy hyt hys
      obtain ⟨h2, k, hk⟩ := hG.injective (P y) (e.symm y) (mem_bandStrip.1 (hP y hy)) (mem_bandStrip.1 hys)
        ((hPx y hy).trans ((e.right_inv hyt).symm.trans (hΦ (e.map_target hyt)).symm))
      refine ⟨h2, Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩⟩
      rw [sub_eq_iff_eq_add] at hk
      rw [hk]
      push_cast
      ring
    constructor
    · refine ContinuousAt.congr ?_ (hnear.mono fun y hy => hy.2.symm)
      exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).cexp
        |>.continuousAt.comp hinv
    · exact (continuous_snd.continuousAt.comp hinv).congr (hnear.mono fun y hy => hy.1.symm)
  have hfc1 : ContinuousOn (fun z => Complex.exp ((P (f z)).1 * Complex.I)) (closedBall 0 1) :=
    fun z hz => (hc _ (hfm hz)).1.comp_continuousWithinAt (hf z hz)
  have hfc2 : ContinuousOn (fun z => (P (f z)).2) (closedBall 0 1) :=
    fun z hz => (hc _ (hfm hz)).2.comp_continuousWithinAt (f := f) (hf z hz)
  obtain ⟨φ, hφc, hφ⟩ := Polygon.exists_argument_of_convex (convex_closedBall (0 : ℂ) 1) hfc1
    fun z _ => Complex.exp_ne_zero _
  have hφz : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ n : ℤ, φ z = (P (f z)).1 + n * (2 * π) := fun z hz => by
    have h := hφ z hz
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simpa using h2
  have hper : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ n : ℤ,
      G (φ z + n * (2 * π), (P (f z)).2) = f z := fun z hz n => by
    obtain ⟨m, hm⟩ := hφz z hz
    rw [hm, add_assoc, ← add_mul, ← Int.cast_add, hG.periodic_int]
    exact hPx _ (hfm hz)
  obtain ⟨h2, k, hk⟩ := hG.injective p₀ (φ z₀ + (0 : ℤ) * (2 * π), (P (f z₀)).2)
    (mem_bandStrip.1 hp₀) (mem_bandStrip.1 (hP _ (hfm hz₀))) (h₀.trans (hper z₀ hz₀ 0).symm)
  refine ⟨fun z => (φ z + k * (2 * π), (P (f z)).2), (hφc.add continuousOn_const).prodMk hfc2,
    fun z hz => hP _ (hfm hz), fun z hz => hper z hz k, Prod.ext ?_ h2.symm⟩
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  show φ z₀ + k * (2 * π) = p₀.1
  linarith

end FloerAnalysis.Isotopy
