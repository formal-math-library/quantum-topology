/-
Pulling a transversal closure picture onto vertical lines at the crossings of the faces.
-/
import Canon.Lemmas.Aarhus.Closure.Transversal
import Canon.Lemmas.Tangle.JunctionPull

/-!
# Closure pictures that are vertical at the faces

Where a transversal closure picture crosses a face the height is a parameter along the curve, so
a pull towards the vertical line through the crossing (`TangleB.IsPull`) keeps the curves
embedded. It keeps the heights and the plane `y = 0`, hence the two conditions of a picture.

* `Aarhus.Closure.IsVerticalAt γ e τ`: near the time `τ` the curve runs down the vertical line
  through `e`.
* `Aarhus.Closure.IsClosurePicture.exists_vertical`: the pulled picture.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Near the time `τ` the curve runs downwards on the vertical line `x = x₀` of the plane
`y = 0`. -/
def IsVerticalAt (γ : ℝ → ℝ × ℝ × ℝ) (x₀ τ : ℝ) : Prop :=
  deriv (height γ) τ < 0 ∧ ∀ᶠ t in 𝓝 τ, (γ t).1 = x₀ ∧ (γ t).2.1 = 0

namespace IsClosurePicture

variable {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {a b : Fin n → ℝ}

/-- A transversal closure picture is isotopic to one that is vertical at the crossings. -/
theorem exists_vertical (hP : IsClosurePicture p h γ a b)
    (ht : ∀ i, deriv (height (γ i)) (a i) < 0 ∧ deriv (height (γ i)) (b i) < 0) :
    ∃ (γ' : Fin n → ℝ → ℝ × ℝ × ℝ) (hP' : IsClosurePicture p h γ' a b),
      hP.tangle.FixedEndIsotopic hP'.tangle ∧ CurveIsotopic γ γ' ∧
        ∀ i, IsVerticalAt (γ' i) (p i) (a i) ∧ IsVerticalAt (γ' i) (p i) (b i) := by
  classical
  set τ : Fin n × Bool → ℝ := fun e => bif e.2 then b e.1 else a e.1 with hτ
  set E : Fin n × Bool → ℝ × ℝ × ℝ := fun e => γ e.1 (τ e) with hE
  have hEp : ∀ e, (E e).1 = p e.1 ∧ (E e).2.1 = 0 := by
    rintro ⟨i, _ | _⟩
    · simp [hE, hτ, hP.top]
    · simp [hE, hτ, hP.bottom]
  have hEinj : Injective E := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ he <;>
      simp only [hE, hτ, cond_false, cond_true, hP.top, hP.bottom, Prod.mk.injEq] at he
    · rw [hP.inj he.1]
    · exact absurd he.2.2 hP.height_pos.ne'
    · exact absurd he.2.2.symm hP.height_pos.ne'
    · rw [hP.inj he.1]
  have hcZ : ∀ i, Continuous (deriv (height (γ i))) := fun i =>
    (contDiff_height (hP.isLink.contDiff i)).continuous_deriv (by simp)
  -- times at which the height decreases
  have hε : ∀ e : Fin n × Bool, ∃ ε : ℝ, 0 < ε ∧
      ∀ t, |t - τ e| < ε → deriv (height (γ e.1)) t < 0 := by
    intro e
    have he : deriv (height (γ e.1)) (τ e) < 0 := by
      obtain ⟨i, _ | _⟩ := e
      exacts [(ht i).1, (ht i).2]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcZ e.1).continuousAt.eventually_lt_const he)
    exact ⟨ε, hε, fun t ht' => hball (by rwa [Real.dist_eq])⟩
  choose ε hεp hε using hε
  -- a radius inside which the height separates the points
  have hρ : ∀ e : Fin n × Bool, ∃ ρ : ℝ, 0 < ρ ∧ ∀ q, dist q (E e) < ρ → ∀ j t, γ j t = q →
      j = e.1 ∧ ∃ k : ℤ, |t - k * (2 * π) - τ e| < ε e := fun e => by
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (hP.isLink.eventually_param e.1 (τ e) (hεp e))
    exact ⟨ρ, hρ, fun q hq => hball hq⟩
  choose ρ hρp hρ using hρ
  obtain ⟨δ, hδ, hδsep⟩ := TangleB.exists_pos_forall_le_dist_of_injective hEinj
  obtain ⟨r, hr, hrρ, hrsep, hrp⟩ : ∃ r : ℝ, 0 < r ∧ (∀ e, 3 * r ≤ ρ e) ∧ 6 * r ≤ δ ∧
      ∀ e : Fin n × Bool, 3 * r < p e.1 ∧ 3 * r < 1 - p e.1 := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), (∀ e, 3 * r ≤ ρ e) ∧ 6 * r ≤ δ ∧
        ∀ e : Fin n × Bool, 3 * r < p e.1 ∧ 3 * r < 1 - p e.1 := by
      have hlin : ∀ c : ℝ, Tendsto (fun r : ℝ => c * r) (𝓝 0) (𝓝 0) := fun c =>
        (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero c)
      refine (eventually_all.2 fun e => (hlin 3).eventually_le_const (hρp e)).and
        (((hlin 6).eventually_le_const hδ).and (eventually_all.2 fun e => ?_))
      exact ((hlin 3).eventually_lt_const (hP.mem e.1).1).and
        ((hlin 3).eventually_lt_const (sub_pos.2 (hP.mem e.1).2))
    obtain ⟨r, hr, hr0⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr.1, hr.2⟩
  obtain ⟨H, hH⟩ := TangleB.exists_isPull E hr fun e e' hne =>
    hrsep.trans (hδsep e e' hne)
  have hparam : ∀ e j t, dist (γ j t) (E e) < 3 * r → j = e.1 ∧
      ∃ t', |t' - τ e| < ε e ∧ γ j t' = γ j t ∧ deriv (γ j) t' = deriv (γ j) t := by
    intro e j t hd
    obtain ⟨hj, k, hk⟩ := hρ e _ (hd.trans_le (hrρ e)) j t rfl
    refine ⟨hj, t - k * (2 * π), hk, (hP.isLink.periodic j).sub_int_mul_eq k,
      (deriv_periodic (hP.isLink.periodic j)).sub_int_mul_eq k⟩
  have hfar : ∀ q, (¬ ∃ e, dist q (E e) < 3 * r) → ∀ e, 2 * r ≤ dist q (E e) := fun q hq e => by
    have := not_lt.1 fun hlt => hq ⟨e, hlt⟩
    linarith
  set Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i t => H u (γ i t) with hΓ
  have hΓc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    hH.contDiff.comp (contDiff_fst.prodMk ((hP.isLink.contDiff i).comp contDiff_snd))
  have hpic : ∀ u ∈ Icc (0 : ℝ) 1, IsClosurePicture p h (Γ u) a b := by
    intro u hu
    have hkeep : ∀ q : ℝ × ℝ × ℝ, (H u q = q ∨ ∃ e, dist q (E e) < 3 * r ∧ ∃ k ∈ Icc (0 : ℝ) 1,
        H u q = (q.1 - k * (q.1 - p e.1), q.2.1 - k * q.2.1, q.2.2)) := by
      intro q
      by_cases hq : ∃ e, dist q (E e) < 3 * r
      · obtain ⟨e, he⟩ := hq
        obtain ⟨l, hl0, hl1, -, e1⟩ := hH.near u q e he
        refine Or.inr ⟨e, he, u * l, ⟨mul_nonneg hu.1 hl0, mul_le_one₀ hu.2 hl0 hl1⟩, ?_⟩
        rw [e1, (hEp e).1, (hEp e).2, sub_zero]
      · exact Or.inl (hH.off u q (hfar q hq))
    refine ⟨⟨fun i => (hH.contDiff_stage u).comp (hP.isLink.contDiff i),
      fun i t => congrArg (H u) (hP.isLink.periodic i t), fun i t hd => ?_,
      fun i j s t he => ?_⟩, hP.height_pos, hP.inj, hP.mem, hP.a_lt_b, hP.b_lt,
      fun i => ?_, fun i => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
    · have hD : HasDerivAt (Γ u i) (fderiv ℝ (H u) (γ i t) (deriv (γ i) t)) t :=
        (((hH.contDiff_stage u).differentiable (by simp)) (γ i t)).hasFDerivAt.comp_hasDerivAt t
          (((hP.isLink.contDiff i).differentiable (by simp)) t).hasDerivAt
      rw [hD.deriv] at hd
      by_cases hq : ∃ e, dist (γ i t) (E e) < 3 * r
      · obtain ⟨e, he⟩ := hq
        obtain ⟨rfl, t', ht', -, hdt⟩ := hparam e i t he
        have h1 := hε e t' ht'
        rw [deriv_height (hP.isLink.contDiff e.1), hdt, ← hH.fderiv_snd_snd u (γ e.1 t), hd] at h1
        exact absurd h1 (lt_irrefl 0)
      · have hev : H u =ᶠ[𝓝 (γ i t)] fun q => q := by
          have hn : ∀ᶠ q in 𝓝 (γ i t), ∀ e, 2 * r < dist q (E e) := eventually_all.2 fun e =>
            (continuous_id.dist continuous_const).continuousAt.eventually_const_lt
              (show 2 * r < dist (γ i t) (E e) by
                linarith [not_lt.1 fun hlt => hq ⟨e, hlt⟩])
          filter_upwards [hn] with q hq' using hH.off u q fun e => (hq' e).le
        rw [hev.fderiv_eq, fderiv_fun_id] at hd
        exact hP.isLink.deriv_ne i t hd
    · have hz : height (γ i) s = height (γ j) t := by
        rw [height, height, ← hH.snd_snd u (γ i s), ← hH.snd_snd u (γ j t)]
        exact congrArg (fun q => q.2.2) he
      refine hP.isLink.injective i j s t ?_
      by_cases hq : ∃ e, dist (γ i s) (E e) < 3 * r
      · obtain ⟨e, hes⟩ := hq
        have het : dist (γ j t) (E e) < 3 * r := by
          by_contra hcon
          have h1 := hH.dist_apply_lt hu hes
          have h2 := hH.le_dist_apply hu (not_lt.1 hcon)
          rw [show H u (γ i s) = H u (γ j t) from he] at h1
          linarith
        obtain ⟨rfl, s', hs', hes', -⟩ := hparam e i s hes
        obtain ⟨rfl, t', ht', het', -⟩ := hparam e j t het
        have hanti : StrictAntiOn (height (γ e.1)) (Ioo (τ e - ε e) (τ e + ε e)) := by
          refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
            (contDiff_height (hP.isLink.contDiff e.1)).continuous.continuousOn fun x hx => ?_
          rw [interior_Ioo] at hx
          exact hε e x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        rw [abs_lt] at hs' ht'
        have := hanti.injOn (show s' ∈ Ioo _ _ from ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)
          (show t' ∈ Ioo _ _ from ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
          (by rw [height, height, hes', het']; exact hz)
        rw [← hes', ← het', this]
      · have hqt : ¬ ∃ e, dist (γ j t) (E e) < 3 * r := by
          rintro ⟨e, het⟩
          have h1 := hH.dist_apply_lt hu het
          have h2 := hH.le_dist_apply hu (not_lt.1 fun hlt => hq ⟨e, hlt⟩)
          rw [show H u (γ i s) = H u (γ j t) from he] at h2
          linarith
        simpa [hΓ, hH.off u _ (hfar _ hq), hH.off u _ (hfar _ hqt)] using he
    · have := hH.apply_self u (i, false)
      simpa [hΓ, hE, hτ, hP.top] using this
    · have := hH.apply_self u (i, true)
      simpa [hΓ, hE, hτ, hP.bottom] using this
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP.inside i t ht
      rcases hkeep (γ i t) with e1 | ⟨e, -, k, hk, e1⟩
      · simp only [hΓ, e1]
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      · have hx := TangleB.sub_mul_sub_mem_Ioo ⟨h1, h2⟩ (hP.mem e.1) hk.1 hk.2
        simp only [hΓ, e1]
        refine ⟨hx.1, hx.2, ?_, ?_, h5, h6⟩ <;> nlinarith [hk.1, hk.2]
    · obtain ⟨hy, ho⟩ := hP.outside i t ht
      rcases hkeep (γ i t) with e1 | ⟨e, he, k, hk, e1⟩
      · simp only [hΓ, e1]
        exact ⟨hy, ho⟩
      · simp only [hΓ, e1]
        refine ⟨by rw [hy, mul_zero, sub_zero], fun hcon => ho ⟨?_, hcon.2⟩⟩
        have hd := (TangleB.dist_lt_iff.1 he).1
        rw [(hEp e).1, abs_lt] at hd
        exact ⟨by linarith [(hrp e).1], by linarith [(hrp e).2]⟩
  obtain ⟨hT, hI⟩ := IsClosurePicture.isotopic_of_family hΓc hpic
  have h00 : Γ 0 = γ := funext fun i => funext fun t => hH.zero _
  have hstart : hP.tangle.IsReparam (hpic 0 ⟨le_rfl, zero_le_one⟩).tangle :=
    TangleB.isReparam_of_eqOn rfl rfl
      (fun i t _ => by simp only [IsClosurePicture.tangle_arc, h00]) fun j => j.elim0
  refine ⟨Γ 1, hpic 1 ⟨zero_le_one, le_rfl⟩, hstart.fixedEndIsotopic.trans hT, h00 ▸ hI,
    fun i => ?_⟩
  have key : ∀ e : Fin n × Bool, IsVerticalAt (Γ 1 e.1) (p e.1) (τ e) := by
    intro e
    refine ⟨?_, ?_⟩
    · have : height (Γ 1 e.1) = height (γ e.1) := funext fun t => hH.snd_snd 1 _
      rw [this]
      exact hε e (τ e) (by rw [sub_self, abs_zero]; exact hεp e)
    · have hn : ∀ᶠ t in 𝓝 (τ e), dist (γ e.1 t) (E e) < r :=
        ((hP.isLink.contDiff e.1).continuous.dist continuous_const).continuousAt.eventually_lt_const
          (show dist (γ e.1 (τ e)) (E e) < r by simpa [hE] using hr)
      filter_upwards [hn] with t ht'
      simp only [hΓ, hH.apply_one ht'.le, hEp e, and_self]
  exact ⟨key (i, false), key (i, true)⟩

end IsClosurePicture

end Aarhus.Closure

end
