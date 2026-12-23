/-
Fields of linear maps that carry `i` to a family of complex structures on the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.StructureGauge
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeNear

/-!
# Filling in fields of linear maps

On the strip a family of complex structures `κ a` is given which is `i` for one parameter and stands
still at early and at late times.  Fields on the edges and at the ends that carry `i` to these
structures are continued to the strip: a field with these values is replaced by its part that
intertwines.  Where nothing moves it is one, so it is invertible near this parameter.

## Main results

* `FarFloer.Signs.exists_structureFill`: the fields on the strip.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A smooth step from zero at `-R` to one at `R`. -/
def endStep (R t : ℝ) : ℝ := Real.smoothTransition ((t / R + 1) / 2)

/-- It is smooth. -/
theorem contDiff_endStep (R : ℝ) : ContDiff ℝ ∞ (endStep R) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.div_const R).add contDiff_const).div_const 2)

/-- It is zero before `-R`. -/
theorem endStep_of_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ -R) : endStep R t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : t / R ≤ -1 := by rw [div_le_iff₀ hR]; linarith
  linarith

/-- It is one after `R`. -/
theorem endStep_of_ge {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) : endStep R t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 ≤ t / R := by rw [le_div_iff₀ hR]; linarith
  linarith

/-- The field that is `m` and `n` at the ends, bent to the values `u` and `v` on the edges. -/
def edgeFill (R : ℝ) (u v m n : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((1 - endStep R p.2) • m p.1 + endStep R p.2 • n p.1) +
    (1 - p.1) • (u p.2 - ((1 - endStep R p.2) • m 0 + endStep R p.2 • n 0)) +
    p.1 • (v p.2 - ((1 - endStep R p.2) • m 1 + endStep R p.2 • n 1))

/-- **Filling in.** Let the structures `κ a` on the strip be `i` for `a = a₀` and stand still late.
Fields on the edges and at the ends that carry `i` to them and fit together are the values of such
a field on the strip, which is invertible for `a` near `a₀`. -/
theorem exists_structureFill {a₀ : ℝ} {κ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {u v m n : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ} (hR : 0 < R)
    (hκc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => κ q.1 q.2) (univ ×ˢ strip))
    (hκs : ∀ a, ContDiffOn ℝ ∞ (κ a) strip) (hκ : ∀ a, ∀ p ∈ strip, κ a p * κ a p = -1)
    (hκ₀ : ∀ p ∈ strip, κ a₀ p = Gauge.mulI d)
    (hκR : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → κ a (s, t) = κ a (s, -R)) ∧
      (R ≤ t → κ a (s, t) = κ a (s, R)))
    (huc : Continuous fun q : ℝ × ℝ => u q.1 q.2) (hus : ∀ a, ContDiff ℝ ∞ (u a))
    (hu : ∀ a t, κ a (0, t) * u a t = u a t * Gauge.mulI d) (hu₀ : ∀ t, u a₀ t = 1)
    (huR : ∀ a t, (t ≤ -R → u a t = m a 0) ∧ (R ≤ t → u a t = n a 0))
    (hvc : Continuous fun q : ℝ × ℝ => v q.1 q.2) (hvs : ∀ a, ContDiff ℝ ∞ (v a))
    (hv : ∀ a t, κ a (1, t) * v a t = v a t * Gauge.mulI d) (hv₀ : ∀ t, v a₀ t = 1)
    (hvR : ∀ a t, (t ≤ -R → v a t = m a 1) ∧ (R ≤ t → v a t = n a 1))
    (hmc : Continuous fun q : ℝ × ℝ => m q.1 q.2) (hms : ∀ a, ContDiff ℝ ∞ (m a))
    (hm : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, κ a (s, -R) * m a s = m a s * Gauge.mulI d)
    (hm₀ : ∀ s, m a₀ s = 1)
    (hnc : Continuous fun q : ℝ × ℝ => n q.1 q.2) (hns : ∀ a, ContDiff ℝ ∞ (n a))
    (hn : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, κ a (s, R) * n a s = n a s * Gauge.mulI d)
    (hn₀ : ∀ s, n a₀ s = 1) :
    ∃ G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (univ ×ˢ strip) ∧
      (∀ a, ContDiffOn ℝ ∞ (G a) strip) ∧
      (∀ a, ∀ p ∈ strip, κ a p * G a p = G a p * Gauge.mulI d) ∧ (∀ p ∈ strip, G a₀ p = 1) ∧
      (∀ a t, G a (0, t) = u a t ∧ G a (1, t) = v a t) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → G a (s, t) = m a s) ∧
        (R ≤ t → G a (s, t) = n a s)) ∧
      ∀ᶠ a in 𝓝 a₀, ∀ p ∈ strip, IsUnit (G a p) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set E : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a =>
    edgeFill R (u a) (v a) (m a) (n a) with hE
  have hstep := contDiff_endStep R
  have hEc : Continuous fun q : ℝ × (ℝ × ℝ) => E q.1 q.2 := by
    have hs : Continuous fun q : ℝ × (ℝ × ℝ) => endStep R q.2.2 :=
      hstep.continuous.comp (continuous_snd.comp continuous_snd)
    have e : ∀ {f : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g : ℝ × (ℝ × ℝ) → ℝ},
        (Continuous fun q : ℝ × ℝ => f q.1 q.2) → Continuous g →
          Continuous fun q : ℝ × (ℝ × ℝ) => f q.1 (g q) := fun hf hg =>
      hf.comp (continuous_fst.prodMk hg)
    have ht : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.2 := continuous_snd.comp continuous_snd
    have hσ : Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 := continuous_fst.comp continuous_snd
    have hb : ∀ {g : ℝ × (ℝ × ℝ) → ℝ}, Continuous g → Continuous fun q : ℝ × (ℝ × ℝ) =>
        (1 - endStep R q.2.2) • m q.1 (g q) + endStep R q.2.2 • n q.1 (g q) := fun hg =>
      ((continuous_const.sub hs).smul (e hmc hg)).add (hs.smul (e hnc hg))
    exact ((hb hσ).add ((continuous_const.sub hσ).smul ((e huc ht).sub (hb continuous_const)))).add
      (hσ.smul ((e hvc ht).sub (hb continuous_const)))
  have hEs : ∀ a, ContDiff ℝ ∞ (E a) := fun a => by
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => endStep R q.2 := hstep.comp contDiff_snd
    have hb : ∀ {f g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - endStep R q.2) • f q + endStep R q.2 • g q :=
      fun hf hg => ((contDiff_const.sub hs).smul hf).add (hs.smul hg)
    exact ((hb ((hms a).comp contDiff_fst) ((hns a).comp contDiff_fst)).add
      ((contDiff_const.sub contDiff_fst).smul (((hus a).comp contDiff_snd).sub
        (hb contDiff_const contDiff_const)))).add
      (contDiff_fst.smul (((hvs a).comp contDiff_snd).sub (hb contDiff_const contDiff_const)))
  have hE₀ : ∀ p, E a₀ p = 1 := fun p => by
    simp only [hE, edgeFill, hu₀, hv₀, hm₀, hn₀]
    module
  have hE0 : ∀ a t, E a (0, t) = u a t := fun a t => by
    simp only [hE, edgeFill]
    module
  have hE1 : ∀ a t, E a (1, t) = v a t := fun a t => by
    simp only [hE, edgeFill]
    module
  have hEm : ∀ a s t, t ≤ -R → E a (s, t) = m a s := fun a s t ht => by
    simp only [hE, edgeFill, endStep_of_le hR ht, (huR a t).1 ht, (hvR a t).1 ht]
    module
  have hEn : ∀ a s t, R ≤ t → E a (s, t) = n a s := fun a s t ht => by
    simp only [hE, edgeFill, endStep_of_ge hR ht, (huR a t).2 ht, (hvR a t).2 ht]
    module
  set G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun a p =>
    intertwinePart (κ a p) (E a p) with hG
  have hGc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (univ ×ˢ strip) :=
    ContinuousOn.const_smul (g := fun q : ℝ × (ℝ × ℝ) =>
      E q.1 q.2 - κ q.1 q.2 * E q.1 q.2 * Gauge.mulI d)
      (hEc.continuousOn.sub ((hκc.mul hEc.continuousOn).mul continuousOn_const)) (1 / 2 : ℝ)
  have hGm : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → G a (s, t) = m a s) ∧
      (R ≤ t → G a (s, t) = n a s) := fun a s hs t => by
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · simp only [hG, hEm a s t ht, (hκR a s hs t).1 ht]
      exact intertwinePart_eq_self (hm a s hs)
    · simp only [hG, hEn a s t ht, (hκR a s hs t).2 ht]
      exact intertwinePart_eq_self (hn a s hs)
  have hG₀ : ∀ p ∈ strip, G a₀ p = 1 := fun p hp => by
    simp only [hG, hE₀, hκ₀ p hp]
    exact intertwinePart_eq_self (by rw [mul_one, one_mul])
  refine ⟨G, hGc, fun a => ?_, fun a p hp => mul_intertwinePart (hκ a p hp) _, hG₀, fun a t => ?_,
    hGm, ?_⟩
  · exact ((hEs a).contDiffOn.sub (((hκs a).mul (hEs a).contDiffOn).mul
      contDiffOn_const)).const_smul _
  · simp only [hG, hE0, hE1]
    exact ⟨intertwinePart_eq_self (hu a t), intertwinePart_eq_self (hv a t)⟩
  · set π : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 p.1), p.2)
    have hπs : ∀ p, π p ∈ strip := fun p =>
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
    have hπc : Continuous fun q : ℝ × (ℝ × ℝ) => G q.1 (π q.2) := by
      refine continuousOn_univ.1 (hGc.comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1, π q.2)) ?_
        fun q _ => ⟨mem_univ _, hπs _⟩)
      fun_prop
    have key : ∀ᶠ a in 𝓝 a₀, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R, IsUnit (G a (π p)) := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
      refine hπc.continuousAt.eventually_mem (Units.isOpen.mem_nhds ?_)
      show IsUnit (G a₀ (π p))
      rw [hG₀ _ (hπs p)]
      exact isUnit_one
    filter_upwards [key] with a ha
    rintro ⟨s, t⟩ ⟨hs, -⟩
    have e : ∀ t', t' ∈ Icc (-R) R → IsUnit (G a (s, t')) := fun t' ht' => by
      have h := ha (s, t') ⟨hs, ht'⟩
      rwa [show π (s, t') = (s, t') from Prod.ext
        ((congrArg (max 0) (min_eq_right hs.2)).trans (max_eq_right hs.1)) rfl] at h
    rcases le_total t (-R) with h | h
    · rw [((hGm a s hs t).1 h).trans ((hGm a s hs (-R)).1 le_rfl).symm]
      exact e _ ⟨le_rfl, by linarith⟩
    rcases le_total R t with h' | h'
    · rw [((hGm a s hs t).2 h').trans ((hGm a s hs R).2 le_rfl).symm]
      exact e _ ⟨by linarith, le_rfl⟩
    · exact e t ⟨h, h'⟩

end FarFloer.Signs
