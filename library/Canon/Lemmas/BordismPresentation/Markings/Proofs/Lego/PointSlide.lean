/-
Sliding the point of a curve of a marking along it.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Model
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Bicollar
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Sliding a point along its curve

A turn of a two-sided annulus around a curve of a marking, damped to the identity at its two
ends, is isotopic to the identity; it keeps the curve, fixes the other curves and carries the
point of the curve to any other point of it.

## Main result

* `BordismPresentation.Markings.exists_pointSlide`
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- **Sliding a point along its curve.**  For a point `p` on a curve `c` of a marking there is an
isotopy which keeps `c`, carries the chosen point of `c` to `p` and fixes every other curve. -/
theorem exists_pointSlide (M : Marking X) {c : Set S} (hc : c ∈ M.curves) {p : S} (hp : p ∈ c) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧ (h : S ≃ₜ S) '' c = c ∧
      (∀ q ∈ M.points, q ∈ c → (h : S ≃ₜ S) q = p) ∧
      ∀ d ∈ M.curves, d ≠ c → ∀ x ∈ d, (h : S ≃ₜ S) x = x := by
  obtain ⟨s, t, hst⟩ := exists_areOpposite hc
  set ψ := hst.bicollar
  set K := Twist.annulus (0 : ℂ) (9 / 10) (11 / 10)
  have hKb : K ⊆ biAnnulus := fun w hw => by
    obtain ⟨h₁, h₂⟩ := hw
    rw [sub_zero] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  have hψc : ContinuousOn ψ K := hst.continuousOn_bicollar.mono hKb
  have hψi : InjOn ψ K := hst.injOn_bicollar.mono hKb
  have hopen : IsOpen (ψ '' {z | 9 / 10 < ‖z - 0‖ ∧ ‖z - 0‖ < 11 / 10}) := by
    have hsub : {z : ℂ | 9 / 10 < ‖z - 0‖ ∧ ‖z - 0‖ < 11 / 10} ⊆ biAnnulus := fun z hz =>
      hKb ⟨hz.1.le, hz.2.le⟩
    exact isOpen_image_of_injOn
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
      (hst.continuousOn_bicollar.mono hsub) (hst.injOn_bicollar.mono hsub)
      fun z hz => hst.isPlanarAt_bicollar (hsub hz)
  -- the image of the annulus meets neither the boundary nor another curve
  have hoff : ∀ x ∈ ψ '' K, x ∉ I.boundary S ∧ ∀ d ∈ M.curves, d ≠ c → x ∉ d := by
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · have hr := subset_region t.1.2 ((hst.bicollar_mem_pants (hKb hw)).2 h)
      exact ⟨(mem_region.1 hr).1, fun d hd _ => (mem_region.1 hr).2 d hd⟩
    · have hwc := hst.bicollar_mem_curve h
      exact ⟨disjoint_left.1 (M.disjoint_boundary c hc) hwc,
        fun d hd hne => disjoint_left.1 (M.pairwise_disjoint hc hd (Ne.symm hne)) hwc⟩
    · have hr := subset_region s.1.2 ((hst.bicollar_mem_pants (hKb hw)).1 h)
      exact ⟨(mem_region.1 hr).1, fun d hd _ => (mem_region.1 hr).2 d hd⟩
  -- the chosen point and the target on the unit circle
  have hcirc : ∀ x ∈ c, ∃ w : ℂ, ‖w‖ = 1 ∧ ψ w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hst.curve_subset hx
    exact ⟨w, hst.norm_eq_one_of_mem (interior_subset hw) hx, rfl⟩
  obtain ⟨q₀, ⟨hq₀, hq₀c⟩, hu⟩ := M.existsUnique_point c hc
  obtain ⟨w₀, hw₀, hψ₀⟩ := hcirc q₀ hq₀c
  obtain ⟨w₁, hw₁, hψ₁⟩ := hcirc p hp
  set θ := Complex.arg (w₁ / w₀) with hθ
  set f : ℝ → ℝ := fun ρ => θ * max 0 (1 - 10 * |ρ - 1|) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have hend : ∀ u : unitInterval, ((u : ℝ) • f) (9 / 10) = 0 ∧ ((u : ℝ) • f) (11 / 10) = 0 :=
    fun u => by norm_num [hf]
  let D : unitInterval → S ≃ₜ S := fun u => Twist.carryHomeo hψc hψi hopen ((u : ℝ) • f)
    (hfc.const_smul (u : ℝ)) (by rw [(hend u).1, Circle.exp_zero])
    (by rw [(hend u).2, Circle.exp_zero])
  have hDc : Continuous fun x : unitInterval × S => D x.1 x.2 :=
    Twist.continuous_carry_family hψc hψi hopen (fun u : unitInterval => (u : ℝ) • f)
      ((continuous_subtype_val.comp continuous_fst).smul (hfc.comp continuous_snd))
      (fun u => by rw [(hend u).1, Circle.exp_zero]) fun u => by rw [(hend u).2, Circle.exp_zero]
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => by
    show Twist.carry ψ 0 (9 / 10) (11 / 10) (((0 : unitInterval) : ℝ) • f) x = x
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, Twist.carry_zero hψi]
  have hfix : ∀ u, ∀ x ∈ I.boundary S, D u x = x := fun u x hx =>
    Twist.carry_of_notMem _ fun h => (hoff x h).1 hx
  let h : homeoGroup X.orientation (∅ : Set S) :=
    ⟨D 1, Surface.mem_homeoGroup_of_isotopy hDc hD0 hfix 1⟩
  have hval : ∀ w : ℂ, ‖w‖ = 1 →
      (h : S ≃ₜ S) (ψ w) = ψ (w * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro w hw
    show Twist.carry ψ 0 (9 / 10) (11 / 10) (((1 : unitInterval) : ℝ) • f) (ψ w) = _
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul,
      Twist.carry_apply hψi _ (show w ∈ K from ⟨by simp [hw]; norm_num, by simp [hw]; norm_num⟩)]
    simp [Twist.rotate, hf, hw]
  refine ⟨h, ?_, ?_, ?_, fun d hd hne x hx =>
    Twist.carry_of_notMem _ fun hxK => (hoff x hxK).2 d hd hne hx⟩
  · refine (Homeomorph.IsotopicThrough.symm ?_)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => D x.1 x.2, hDc⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hfix u, fun x => rfl⟩⟩
  · have hrot : ∀ w : ℂ, ‖w * Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hcirc x hx
      rw [hval w hw]
      exact hst.bicollar_mem_curve ((hrot w).trans hw)
    · obtain ⟨w, hw, rfl⟩ := hcirc x hx
      have hw' : ‖w * Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, hw]
      refine ⟨_, hst.bicollar_mem_curve hw', (hval _ hw').trans ?_⟩
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · intro q hq hqc
    rw [hu q ⟨hq, hqc⟩, ← hψ₀, hval w₀ hw₀, ← hψ₁]
    congr 1
    have h₀ : w₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hw₀]; exact one_ne_zero)
    have he : Complex.exp ((θ : ℂ) * Complex.I) = w₁ / w₀ := by
      have := Complex.norm_mul_exp_arg_mul_I (w₁ / w₀)
      rw [norm_div, hw₁, hw₀, div_one, Complex.ofReal_one, one_mul] at this
      rw [hθ, this]
    rw [he, mul_div_cancel₀ _ h₀]

end BordismPresentation.Markings
