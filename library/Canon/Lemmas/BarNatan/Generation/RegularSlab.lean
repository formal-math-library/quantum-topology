/-
The part of a cobordism between two heights, all heights between being regular.
-/
import Canon.Lemmas.BarNatan.Generation.Elementary
import Canon.Lemmas.BarNatan.Generation.ShortSlab

/-!
# Slabs of regular levels

If all levels between two heights are regular, then the part of the surface between them is composed
of traces of isotopies of the disc.

## Main results

* `BarNatan.DiskCob3.IsDefining.slab_mem_of_regular`
-/

open Set Metric Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ} {a b : ℝ}

/-- A transitive relation between the numbers of an interval that holds between near numbers holds
between all numbers. -/
theorem rel_of_forall_near {R : ℝ → ℝ → Prop} (hab : a < b)
    (htrans : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → R x y → R y z → R x z)
    (hloc : ∀ x ∈ Icc a b, ∃ δ > 0, ∀ s ∈ ball x δ, ∀ t ∈ ball x δ, a ≤ s → s < t → t ≤ b → R s t) :
    R a b := by
  choose! δ hδ h using hloc
  obtain ⟨ρ, hρ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc a b)
    (c := fun x : Icc a b => ball (x : ℝ) (δ x)) isCompact_Icc (fun _ => isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ x hx)⟩
  have near : ∀ x y, a ≤ x → x < y → y ≤ b → y < x + ρ → R x y := fun x y hx hxy hy hyρ => by
    obtain ⟨i, hi⟩ := hball x ⟨hx, hxy.le.trans hy⟩
    refine h i i.2 x (hi (mem_ball_self hρ)) y (hi ?_) hx hxy hy
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have key : ∀ n : ℕ, ∀ y, a < y → y ≤ b → y < a + n * (ρ / 2) → R a y := by
    intro n
    induction n with
    | zero =>
      intro y hy _ hy'
      rw [Nat.cast_zero, zero_mul, add_zero] at hy'
      exact absurd hy' hy.not_gt
    | succ n ih =>
      intro y hy hyb hy'
      rcases lt_or_ge y (a + ρ) with h1 | h1
      · exact near a y le_rfl hy hyb h1
      · push_cast at hy'
        refine htrans a (y - ρ / 2) y le_rfl (by linarith) (by linarith) hyb
          (ih _ (by linarith) (by linarith) (by linarith)) (near _ _ (by linarith) (by linarith) hyb
            (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (ρ / 2))
  refine key n b hab le_rfl ?_
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

/-- The gradient of a function of the plane. -/
def planeGradient (f : ℂ → ℝ) (z : ℂ) : ℂ := ⟨fderiv ℝ f z 1, fderiv ℝ f z Complex.I⟩

theorem fderiv_planeGradient_ne_zero {f : ℂ → ℝ} {z : ℂ} (h : fderiv ℝ f z ≠ 0) :
    fderiv ℝ f z (planeGradient f z) ≠ 0 := by
  have e : ∀ w : ℂ, fderiv ℝ f z w = w.re * fderiv ℝ f z 1 + w.im * fderiv ℝ f z Complex.I :=
    fun w => by
      conv_lhs => rw [← Complex.re_add_im w, ← mul_one (w.re : ℂ), ← Complex.real_smul,
        ← Complex.real_smul, map_add, map_smul, map_smul]
      rfl
  intro h0
  rw [e] at h0
  have h1 : fderiv ℝ f z 1 = 0 := by
    change fderiv ℝ f z 1 * fderiv ℝ f z 1 + fderiv ℝ f z Complex.I * fderiv ℝ f z Complex.I = 0
      at h0
    nlinarith [mul_self_nonneg (fderiv ℝ f z 1), mul_self_nonneg (fderiv ℝ f z Complex.I)]
  have h2 : fderiv ℝ f z Complex.I = 0 := by
    change fderiv ℝ f z 1 * fderiv ℝ f z 1 + fderiv ℝ f z Complex.I * fderiv ℝ f z Complex.I = 0
      at h0
    nlinarith [mul_self_nonneg (fderiv ℝ f z 1), mul_self_nonneg (fderiv ℝ f z Complex.I)]
  exact h (ContinuousLinearMap.ext fun w => by rw [e, h1, h2]; simp)

theorem contDiff_planeGradient {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeGradient f) := by
  have h : ∀ v, ContDiff ℝ ∞ fun z => fderiv ℝ f z v := fun v =>
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have : planeGradient f = fun z => (fderiv ℝ f z 1 : ℂ) + fderiv ℝ f z Complex.I * Complex.I :=
    funext fun z => (Complex.re_add_im (planeGradient f z)).symm
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (h 1)).add
    ((Complex.ofRealCLM.contDiff.comp (h Complex.I)).mul contDiff_const)

/-- **Slabs of regular levels** are composed of traces. -/
theorem IsDefining.slab_mem_of_regular (hF : IsDefining B r ε F) (ha : IsRegularLevel F a)
    (hb : IsRegularLevel F b) (hab : a < b) (h : ∀ t ∈ Icc a b, IsRegularLevel F t) :
    (elementary B).multiplicativeClosure (hF.slab ha hb hab) := by
  refine rel_of_forall_near (R := fun x y => ∀ (hx : IsRegularLevel F x) (hy : IsRegularLevel F y)
    (hxy : x < y), (elementary B).multiplicativeClosure (hF.slab hx hy hxy)) hab
    (fun x y z hx hxy hyz hz h1 h2 hx' hz' _ => ?_) (fun x hx => ?_) ha hb hab
  · have hy' := h y ⟨hx.trans hxy.le, hyz.le.trans hz⟩
    rw [← hF.slab_comp_slab hx' hy' hz' hxy hyz]
    exact MorphismProperty.comp_mem _ _ _ (h2 hy' hz' hyz) (h1 hx' hy' hxy)
  · set v := planeGradient fun w => F (w, x) with hv
    have hvs : ContDiff ℝ ∞ v := contDiff_planeGradient (hF.contDiff_level x)
    have hcont : Continuous fun p : ℝ × ℂ => fderiv ℝ (fun w => F (w, p.1)) p.2 (v p.2) := by
      have h1 : Continuous fun p : ℝ × ℂ => fderiv ℝ F (p.2, p.1) (v p.2, 0) :=
        ((hF.contDiff.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
          ((hvs.continuous.comp continuous_snd).prodMk continuous_const)
      refine h1.congr fun p => ?_
      rw [fderiv_level (hF.contDiff.differentiable (by simp) _)]
      rfl
    have hnear : ∀ᶠ t in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) r, F (z, t) = 0 →
        fderiv ℝ (fun w => F (w, t)) z (v z) ≠ 0 := by
      refine (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually fun z _ => ?_
      by_cases h0 : F (z, x) = 0
      · have h1 := fderiv_planeGradient_ne_zero (h x hx z h0)
        filter_upwards [hcont.continuousAt.eventually_ne (x := (x, z)) h1] with p hp _ using hp
      · have : Continuous fun p : ℝ × ℂ => F (p.2, p.1) := hF.contDiff.continuous.comp (by fun_prop)
        filter_upwards [this.continuousAt.eventually_ne (x := (x, z)) h0] with p hp h'
        exact absurd h' hp
    obtain ⟨δ, hδ, hball⟩ := eventually_nhds_iff_ball.1 hnear
    refine ⟨δ, hδ, fun s hs t ht _ hst _ hs' ht' _ => ?_⟩
    obtain ⟨g, hg, e⟩ := hF.exists_slab_eq_traceIso hs' ht' hst hvs fun u hu z hz h0 =>
      hball u ((convex_ball x δ).ordConnected.out hs ht hu) z (mem_closedBall_zero_iff.2 hz) h0
    rw [e]
    exact .of _ (.ofCarries hg)

end BarNatan.DiskCob3
