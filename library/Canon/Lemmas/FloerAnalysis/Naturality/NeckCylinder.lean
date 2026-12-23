/-
The neck of a connected sum as a cylinder inserted between the two surfaces.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation

/-!
# The neck of a connected sum is a cylinder

Ozsváth and Szabó insert a cylinder `[-L, L] × S¹` between two Riemann surfaces without a disc.  The
connected sum whose neck is glued by `z w = ε` is this surface for `ε = e ^ (-2 L)`.

## Main results

* `FloerAnalysis.isPlumbing_iff_exists_cylinder`
* `FloerAnalysis.StabilisationDatum.exists_cylinder`
-/

open scoped Manifold
open HeegaardFloer Metric Set

namespace FloerAnalysis

variable {S T S' : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace S']
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {L t : ℝ}

/-- The points of the cylinder lie in the annulus of the disc. -/
theorem norm_exp_mul (ht : t ∈ Ioo (-L) L) (u : Circle) :
    Real.exp (-2 * L) < ‖(Real.exp (-(L + t)) * u : ℂ)‖ ∧
      ‖(Real.exp (-(L + t)) * u : ℂ)‖ < 1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp, Real.exp_lt_one_iff]
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The points of the cylinder are off the smaller disc. -/
theorem symm_exp_mul_notMem (hz : closedBall 0 1 ⊆ z.target) (ht : t ∈ Ioo (-L) L) (u : Circle) :
    z.symm (Real.exp (-(L + t)) * u) ∉ z.symm '' closedBall 0 (Real.exp (-2 * L)) := by
  rintro ⟨a, ha, hab⟩
  have h := norm_exp_mul ht u
  rw [mem_closedBall_zero_iff] at ha
  have hz' : ∀ {b : ℂ}, ‖b‖ < 1 → b ∈ z.target := fun hb => hz (mem_closedBall_zero_iff.2 hb.le)
  rw [← z.symm.injOn (hz' (ha.trans_lt (h.1.trans h.2))) (hz' h.2) hab] at h
  exact ha.not_gt h.1

/-- The points of the disc off the smaller disc are those of the cylinder. -/
theorem exists_eq_symm_exp_mul {x : S} (hx : x ∈ z.symm '' ball 0 1)
    (hx' : x ∉ z.symm '' closedBall 0 (Real.exp (-2 * L))) :
    ∃ t ∈ Ioo (-L) L, ∃ u : Circle, x = z.symm (Real.exp (-(L + t)) * u) := by
  obtain ⟨b, hb, rfl⟩ := hx
  have hb' : Real.exp (-2 * L) < ‖b‖ :=
    not_le.1 fun h => hx' ⟨b, mem_closedBall_zero_iff.2 h, rfl⟩
  have h0 : 0 < ‖b‖ := (Real.exp_pos _).trans hb'
  have h1 : Real.log ‖b‖ < 0 := Real.log_neg h0 (mem_ball_zero_iff.1 hb)
  have h2 : -2 * L < Real.log ‖b‖ := (Real.lt_log_iff_exp_lt h0).2 hb'
  refine ⟨-L - Real.log ‖b‖, ⟨by linarith, by linarith⟩, ⟨b / ‖b‖, ?_⟩, congrArg z.symm ?_⟩
  · simp [Submonoid.unitSphere, h0.ne']
  · rw [show -(L + (-L - Real.log ‖b‖)) = Real.log ‖b‖ by ring, Real.exp_log h0]
    exact (mul_div_cancel₀ b (Complex.ofReal_ne_zero.2 h0.ne')).symm

/-- The coordinates of a point of the cylinder in the two discs. -/
theorem exp_mul_mul_exp_mul (L t : ℝ) (u : Circle) :
    (Real.exp (-(L + t)) * (u⁻¹ : Circle) : ℂ) * (Real.exp (-(L + -t)) * u) =
      (Real.exp (-2 * L) : ℝ) := by
  have h : ((u⁻¹ : Circle) : ℂ) * u = 1 := by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [mul_mul_mul_comm, h, mul_one, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

variable [ChartedSpace ℂ S] [ChartedSpace ℂ T] [ChartedSpace ℂ S']

/-- **The neck of a connected sum is a cylinder.**  Let `e₁` and `e₂` be holomorphic maps to `S'`,
defined on `S` and on `T` without the closed discs of radius `e ^ (-2 L)`.  By these maps `S'` is
the connected sum of `S` and `T` with neck parameter `e ^ (-2 L)` if and only if it consists of the
two surfaces without their open unit discs and a cylinder `(-L, L) × S¹` between them, whose
coordinate `t + i θ` is `-L - log z` in the one disc and `L + log w` in the other. -/
theorem isPlumbing_iff_exists_cylinder (hz : closedBall 0 1 ⊆ z.target)
    (hw : closedBall 0 1 ⊆ w.target) (hL : 0 < L) {e₁ : OpenPartialHomeomorph S S'}
    {e₂ : OpenPartialHomeomorph T S'}
    (h₁ : e₁.source = (z.symm '' closedBall 0 (Real.exp (-2 * L)))ᶜ)
    (h₂ : e₂.source = (w.symm '' closedBall 0 (Real.exp (-2 * L)))ᶜ)
    (d₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source)
    (d₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source) :
    IsPlumbing z w (Real.exp (-2 * L)) e₁ e₂ ↔ ∃ c : ℝ × Circle → S',
      InjOn c (Ioo (-L) L ×ˢ univ) ∧
      Disjoint (e₁ '' (z.symm '' ball 0 1)ᶜ) (e₂ '' (w.symm '' ball 0 1)ᶜ) ∧
      c '' (Ioo (-L) L ×ˢ univ) =
        (e₁ '' (z.symm '' ball 0 1)ᶜ ∪ e₂ '' (w.symm '' ball 0 1)ᶜ)ᶜ ∧
      ∀ t ∈ Ioo (-L) L, ∀ u : Circle,
        c (t, u) = e₁ (z.symm (Real.exp (-(L + t)) * (u⁻¹ : Circle))) ∧
        c (t, u) = e₂ (w.symm (Real.exp (-(L - t)) * u)) := by
  simp only [sub_eq_add_neg]
  have hball : closedBall (0 : ℂ) (Real.exp (-2 * L)) ⊆ ball 0 1 :=
    closedBall_subset_ball (Real.exp_lt_one_iff.2 (by linarith))
  have hneg : ∀ {t : ℝ}, t ∈ Ioo (-L) L → -t ∈ Ioo (-L) L := fun ht =>
    ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩
  have hT₁ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle), (Real.exp (-(L + t)) * u : ℂ) ∈ z.target :=
    fun ht u => hz (mem_closedBall_zero_iff.2 (norm_exp_mul ht u).2.le)
  have hT₂ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle), (Real.exp (-(L + t)) * u : ℂ) ∈ w.target :=
    fun ht u => hw (mem_closedBall_zero_iff.2 (norm_exp_mul ht u).2.le)
  have in₁ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
      z.symm (Real.exp (-(L + t)) * u) ∈ e₁.source := fun ht u => h₁ ▸ symm_exp_mul_notMem hz ht u
  have in₂ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
      w.symm (Real.exp (-(L + t)) * u) ∈ e₂.source := fun ht u => h₂ ▸ symm_exp_mul_notMem hw ht u
  have off₁ : (z.symm '' ball 0 1)ᶜ ⊆ e₁.source :=
    h₁ ▸ compl_subset_compl.2 (image_mono hball)
  have off₂ : (w.symm '' ball 0 1)ᶜ ⊆ e₂.source :=
    h₂ ▸ compl_subset_compl.2 (image_mono hball)
  constructor
  · rintro ⟨-, -, -, -, hcov, hglue⟩
    have key : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
        e₁ (z.symm (Real.exp (-(L + t)) * (u⁻¹ : Circle))) =
          e₂ (w.symm (Real.exp (-(L + -t)) * u)) := fun ht u => by
      refine (hglue _ (in₁ ht _) _ (in₂ (hneg ht) _)).2 ⟨z.map_target (hT₁ ht _),
        w.map_target (hT₂ (hneg ht) _), ?_, ?_⟩
      · rw [z.right_inv (hT₁ ht _)]
        exact (norm_exp_mul ht _).2
      · rw [z.right_inv (hT₁ ht _), w.right_inv (hT₂ (hneg ht) _), exp_mul_mul_exp_mul]
    refine ⟨fun p => e₁ (z.symm (Real.exp (-(L + p.1)) * (p.2⁻¹ : Circle))), ?_, ?_, ?_,
      fun t ht u => ⟨rfl, key ht u⟩⟩
    · rintro ⟨t, u⟩ ⟨ht, -⟩ ⟨t', u'⟩ ⟨ht', -⟩ h
      have h' := z.symm.injOn (hT₁ ht _) (hT₁ ht' _) (e₁.injOn (in₁ ht _) (in₁ ht' _) h)
      have hn := congrArg norm h'
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp, Real.exp_eq_exp, neg_inj, add_right_inj] at hn
      subst hn
      have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) h'
      exact Prod.ext rfl (inv_injective (Circle.coe_injective h3))
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨h3, -, h4, -⟩ := (hglue x (off₁ hx) y (off₂ hy)).1 hxy.symm
      exact hx ⟨z x, mem_ball_zero_iff.2 h4, z.left_inv h3⟩
    · ext s
      constructor
      · rintro ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩ (⟨x, hx, hxs⟩ | ⟨y, hy, hys⟩)
        · rw [e₁.injOn (off₁ hx) (in₁ ht _) hxs] at hx
          exact hx ⟨_, mem_ball_zero_iff.2 (norm_exp_mul ht _).2, rfl⟩
        · rw [e₂.injOn (off₂ hy) (in₂ (hneg ht) _) (hys.trans (key ht u))] at hy
          exact hy ⟨_, mem_ball_zero_iff.2 (norm_exp_mul (hneg ht) _).2, rfl⟩
      · intro hs
        rcases hcov.ge (mem_univ s) with h | h
        · obtain ⟨x, hx, rfl⟩ := e₁.image_source_eq_target.ge h
          by_cases hx' : x ∈ z.symm '' ball 0 1
          · obtain ⟨t, ht, u, rfl⟩ := exists_eq_symm_exp_mul hx' (h₁ ▸ hx)
            exact ⟨(t, u⁻¹), ⟨ht, mem_univ _⟩, by simp⟩
          · exact absurd (.inl ⟨x, hx', rfl⟩) hs
        · obtain ⟨y, hy, rfl⟩ := e₂.image_source_eq_target.ge h
          by_cases hy' : y ∈ w.symm '' ball 0 1
          · obtain ⟨t, ht, u, rfl⟩ := exists_eq_symm_exp_mul hy' (h₂ ▸ hy)
            exact ⟨(-t, u), ⟨hneg ht, mem_univ _⟩, (key (hneg ht) u).trans (by rw [neg_neg])⟩
          · exact absurd (.inr ⟨y, hy', rfl⟩) hs
  · rintro ⟨c, hinj, hdisj, himg, hc⟩
    have hc₁ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
        e₁ (z.symm (Real.exp (-(L + t)) * u)) = c (t, u⁻¹) := fun ht u => by
      rw [(hc _ ht u⁻¹).1, inv_inv]
    have hc₂ : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
        e₂ (w.symm (Real.exp (-(L + t)) * u)) = c (-t, u) := fun ht u => by
      rw [(hc _ (hneg ht) u).2, neg_neg]
    have hmem : ∀ {t} (_ : t ∈ Ioo (-L) L) (u : Circle),
        c (t, u) ∉ e₁ '' (z.symm '' ball 0 1)ᶜ ∪ e₂ '' (w.symm '' ball 0 1)ᶜ := fun ht u =>
      himg.le ⟨_, ⟨ht, mem_univ u⟩, rfl⟩
    refine ⟨h₁, h₂, d₁, d₂, eq_univ_of_forall fun s => ?_, fun x hx y hy => ⟨fun h => ?_, ?_⟩⟩
    · by_cases hs : s ∈ e₁ '' (z.symm '' ball 0 1)ᶜ ∪ e₂ '' (w.symm '' ball 0 1)ᶜ
      · exact hs.imp (fun ⟨x, hx, h⟩ => h ▸ e₁.map_source (off₁ hx))
          fun ⟨y, hy, h⟩ => h ▸ e₂.map_source (off₂ hy)
      · obtain ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩ := himg.ge hs
        exact .inl ((hc t ht u).1 ▸ e₁.map_source (in₁ ht _))
    · by_cases hx' : x ∈ z.symm '' ball 0 1
      · obtain ⟨t, ht, u, rfl⟩ := exists_eq_symm_exp_mul hx' (h₁ ▸ hx)
        by_cases hy' : y ∈ w.symm '' ball 0 1
        · obtain ⟨t', ht', u', rfl⟩ := exists_eq_symm_exp_mul hy' (h₂ ▸ hy)
          rw [hc₁ ht, hc₂ ht'] at h
          obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 (hinj ⟨ht, mem_univ _⟩ ⟨hneg ht', mem_univ _⟩ h)
          obtain rfl : t = -t' := h3
          refine ⟨z.map_target (hT₁ ht _), w.map_target (hT₂ ht' _), ?_, ?_⟩
          · rw [z.right_inv (hT₁ ht _)]
            exact (norm_exp_mul ht _).2
          · rw [z.right_inv (hT₁ ht _), w.right_inv (hT₂ ht' _)]
            simpa only [inv_inv, neg_neg] using exp_mul_mul_exp_mul L (-t') u⁻¹
        · exact absurd (.inr ⟨y, hy', h.symm.trans (hc₁ ht u)⟩) (hmem ht u⁻¹)
      · by_cases hy' : y ∈ w.symm '' ball 0 1
        · obtain ⟨t', ht', u', rfl⟩ := exists_eq_symm_exp_mul hy' (h₂ ▸ hy)
          exact absurd (.inl ⟨x, hx', h.trans (hc₂ ht' u')⟩) (hmem (hneg ht') u')
        · exact absurd ⟨y, hy', h.symm⟩ (disjoint_left.1 hdisj ⟨x, hx', rfl⟩)
    · rintro ⟨hx', hy', hlt, hmul⟩
      obtain ⟨t, ht, u, rfl⟩ := exists_eq_symm_exp_mul
        ⟨z x, mem_ball_zero_iff.2 hlt, z.left_inv hx'⟩ (h₁ ▸ hx)
      rw [z.right_inv (hT₁ ht _)] at hmul
      have h3 := exp_mul_mul_exp_mul L t u⁻¹
      rw [inv_inv, ← hmul] at h3
      rw [hc₁ ht, (hc t ht u⁻¹).2, mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2
        (Real.exp_ne_zero _)) u.coe_ne_zero) h3, w.left_inv hy']

/-- **Stretched stabilisations insert a cylinder**: the connected sum with neck parameter
`e ^ (-2 L)` consists of the surface of the diagram and the torus, without their open discs, and a
cylinder `(-L, L) × S¹` between them. -/
theorem StabilisationDatum.exists_cylinder {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum D J) (hL : Real.exp (-2 * L) ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ c : ℝ × Circle → K.ConnectedSum ⟨_, hL⟩, InjOn c (Ioo (-L) L ×ˢ univ) ∧
      Disjoint (K.oldPart ⟨_, hL⟩ '' (K.chart.symm '' ball 0 1)ᶜ)
        (K.newPart ⟨_, hL⟩ '' (K.torusChart.symm '' ball 0 1)ᶜ) ∧
      c '' (Ioo (-L) L ×ˢ univ) = (K.oldPart ⟨_, hL⟩ '' (K.chart.symm '' ball 0 1)ᶜ ∪
        K.newPart ⟨_, hL⟩ '' (K.torusChart.symm '' ball 0 1)ᶜ)ᶜ ∧
      ∀ t ∈ Ioo (-L) L, ∀ u : Circle,
        c (t, u) = K.oldPart ⟨_, hL⟩ (K.chart.symm (Real.exp (-(L + t)) * (u⁻¹ : Circle))) ∧
        c (t, u) = K.newPart ⟨_, hL⟩ (K.torusChart.symm (Real.exp (-(L - t)) * u)) := by
  have h0 : Real.exp (-2 * L) < 1 := hL.2.trans (by norm_num)
  have h := K.isPlumbing ⟨_, hL⟩
  exact (isPlumbing_iff_exists_cylinder K.closedBall_subset K.closedBall_subset_torusChart
    (by linarith [Real.exp_lt_one_iff.1 h0]) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 h

end FloerAnalysis
