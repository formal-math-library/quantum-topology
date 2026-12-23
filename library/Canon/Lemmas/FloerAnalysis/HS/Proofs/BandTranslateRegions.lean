/-
The regions of the small waves in bands at the crossings of a family with the cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion

/-!
# Regions of small waves in bands

Let a curve family cross the cores of finitely many bands off the zeros of `sin (s - ψ)`.  Every
crossing has a neighbourhood such that, for all small `η > 0`, a point there of its circle and of
the graph of `η sin (s - ψ)` is the vertex of a region of a small translate, whose third vertex is
the zero at which the graph rises in the positive band.

## Main results

* `FloerAnalysis.HS.exists_bandTranslateRegions`: neighbourhoods and regions for all small waves.
-/

noncomputable section

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3 FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerAnalysis.HS

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

omit [RiemannSurface S] in
/-- The region does not depend on where the parameters of the second and third curve start. -/
theorem IsTranslateRegion.of_rotate {A : Set S} {α β γ : Circle → S} {w : Circle} {K E : Set S}
    {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (h : IsTranslateRegion A α (fun u => β (u * w)) (fun u => γ (u * w)) K E Φ Ψ φ) :
    IsTranslateRegion A α β γ K E Φ Ψ φ := by
  have hr : ∀ f : Circle → S, (range fun u => f (u * w)) = range f := fun f =>
    (Surjective.range_comp (fun u => ⟨u * w⁻¹, by simp⟩) f)
  have hv : ∀ (f : Circle → S) (u : Circle),
      chartVelocity φ (fun u => f (u * w)) u = chartVelocity φ f (u * w) := fun f u => by
    simp only [chartVelocity, mul_right_comm u _ w]
  obtain ⟨σa, σb, σc, La, Lb, Lc, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h.directions
  refine { h with region := ?_, directions := ?_ }
  · have := h.region
    rwa [hr β, hr γ] at this
  · exact ⟨σa, fun t => σb t * w, fun t => σc t * w, La, Lb, Lc, k1, k2, k3, k4, k5, k6, k7,
      fun t ht => by rw [← hv]; exact k8 t ht, fun t ht => by rw [← hv]; exact k9 t ht, k10⟩

/-- **Regions of small waves.**  In the oriented band the region stays within the height of the
wave. -/
theorem exists_bandTranslateRegions [CompactSpace S] [PreconnectedSpace S]
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hbG : ∀ i s, b i (Circle.exp s) = G i (s, 0)) {ψ : ℝ}
    (hzeros : ∀ i s, Real.sin (s - ψ) = 0 → G i (s, 0) ∉ circleSet a) :
    ∃ U : S → Set S, (∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c : Fin d → Circle → S,
        (∀ i s, c i (Circle.exp s) = G i (s, η * Real.sin (s - ψ))) →
        ∀ i k, ∀ p ∈ range (a k) ∩ range (b i), ∀ v ∈ U p, v ∈ range (a k) ∩ range (c i) →
          ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
            IsTranslateRegion (circleSet a) (a k) (b i) (c i) K E Φ Ψ φ ∧
            K ⊆ G i '' {q | |q.2| ≤ η ∧ |q.2| < 1} ∧
            Ψ (-I) = p ∧ Ψ I = v ∧ Ψ (-1) = orientedBand (G i) (ψ, 0) := by
  classical
  have key : ∀ p ∈ circleSet a ∩ circleSet b, ∃ U ∈ 𝓝 p, ∃ τ > 0, ∀ η ∈ Ioo 0 τ,
      ∀ c : Fin d → Circle → S, (∀ i s, c i (Circle.exp s) = G i (s, η * Real.sin (s - ψ))) →
      ∀ i k, p ∈ range (a k) ∩ range (b i) → ∀ v ∈ U, v ∈ range (a k) ∩ range (c i) →
        ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
          IsTranslateRegion (circleSet a) (a k) (b i) (c i) K E Φ Ψ φ ∧
          K ⊆ G i '' {q | |q.2| ≤ η ∧ |q.2| < 1} ∧
          Ψ (-I) = p ∧ Ψ I = v ∧ Ψ (-1) = orientedBand (G i) (ψ, 0) := by
    rintro p ⟨hpa, hpb⟩
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hpa
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hpb
    obtain ⟨u₀, rfl⟩ := hk₀
    obtain ⟨v₀, hv₀⟩ := hi₀
    obtain ⟨s', rfl⟩ := Circle.exp_surjective v₀
    rw [hbG] at hv₀
    obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (G i₀)
    have hsin : ∀ s, Real.sin (s + α - ψ) = e * Real.sin (s - ψ) := fun s => by
      rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        simp [add_sub_right_comm, Real.sin_add_pi]
    set s₀ := toIocMod Real.two_pi_pos (ψ - π) (s' - α) with hs₀
    obtain ⟨hlo, hhi⟩ := toIocMod_mem_Ioc Real.two_pi_pos (ψ - π) (s' - α)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, s₀ + α = s' + (m : ℝ) * (2 * π) := by
      refine ⟨-toIocDiv Real.two_pi_pos (ψ - π) (s' - α), ?_⟩
      rw [hs₀, toIocMod, zsmul_eq_mul]
      push_cast
      ring
    have hG₀ : orientedBand (G i₀) (s₀, 0) = a k₀ u₀ := by
      rw [hval, mul_zero, hm, (hG i₀).periodic_int, hv₀]
    have hsin₀ : Real.sin (s₀ - ψ) ≠ 0 := fun h => hzeros i₀ (s₀ + α)
      (by rw [hsin, h, mul_zero]) (by
      rw [hm, (hG i₀).periodic_int, hv₀]
      exact hpa)
    have hne : s₀ ≠ ψ := fun h => hsin₀ (by rw [h, sub_self, Real.sin_zero])
    have hs₀' : s₀ ∈ Ioo (ψ - π) (ψ + π) := by
      refine ⟨hlo, lt_of_le_of_ne (by linarith) fun h => hsin₀ ?_⟩
      rw [h, add_sub_cancel_left, Real.sin_pi]
    set β : Circle → S := fun u => b i₀ (u * Circle.exp α) with hβdef
    have hβ : ∀ s, β (Circle.exp s) = orientedBand (G i₀) (s, 0) := fun s => by
      simp only [hβdef]
      rw [← Circle.exp_add, hbG, hval, mul_zero]
    have hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => β (Circle.exp θ) := by
      simp only [hβdef, ← Circle.exp_add]
      exact (hb.contMDiff i₀).comp (contDiff_id.add contDiff_const).contMDiff
    have htr : (conj (velocity (a k₀) u₀) * velocity β (Circle.exp s₀)).im ≠ 0 := by
      have e1 : velocity β (Circle.exp s₀) = bandDeriv (G i₀) (s₀ + α, 0) (1, 0) :=
        (hG i₀).velocity_eq hβ1 (q := fun s => (s + α, 0))
          (((hasDerivAt_id s₀).add_const α).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
          (Eventually.of_forall fun s => by rw [hβ, hval, mul_zero])
      have e2 : velocity (b i₀) (Circle.exp (s₀ + α)) = bandDeriv (G i₀) (s₀ + α, 0) (1, 0) :=
        (hG i₀).velocity_eq (hb.contMDiff i₀) (q := fun s => (s, 0))
          ((hasDerivAt_id (s₀ + α)).prodMk (hasDerivAt_const (s₀ + α) (0 : ℝ)))
          (Eventually.of_forall (hbG i₀))
      rw [e1, ← e2]
      refine hab k₀ i₀ _ _ ?_
      rw [hbG, hm, (hG i₀).periodic_int, hv₀]
    obtain ⟨N, hN, τ, hτ, hreg⟩ := exists_translateRegion (isBand_orientedBand (hG i₀))
      (isPositive_orientedBand (hG i₀)) ha k₀ hβ1 hβ hG₀.symm htr (lo := ψ - π) (hi := ψ + π)
      (by linarith) (θ := ψ) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hs₀' hne
    rw [hG₀] at hN
    refine ⟨N, hN, τ, hτ, fun η hη c hc i k hik v hvN hv => ?_⟩
    obtain rfl : k = k₀ := by
      by_contra h
      exact disjoint_left.1 (ha.disjoint h) hik.1 (mem_range_self u₀)
    obtain rfl : i = i₀ := by
      by_contra h
      exact disjoint_left.1 (hb.disjoint h) hik.2 ⟨Circle.exp s', (hbG _ _).trans hv₀⟩
    set f : ℝ → ℝ := fun s => η * Real.sin (s - ψ)
    have hfd : ∀ s, HasDerivAt f (η * Real.cos (s - ψ)) s := fun s => by
      simpa [f] using (((hasDerivAt_id s).sub_const ψ).sin).const_mul η
    have hle : ∀ {x : ℝ}, |x| ≤ 1 → |η * x| ≤ η := fun hx => by
      rw [abs_mul, abs_of_pos hη.1]
      exact mul_le_of_le_one_right hη.1.le hx
    have hγ : ∀ s, (fun u => c i (u * Circle.exp α)) (Circle.exp s) =
        orientedBand (G i) (s, f s) := fun s => by
      simp only
      rw [← Circle.exp_add, hc, hval, hsin, mul_left_comm]
    have hv' : v ∈ range (a k) ∩ range fun u => c i (u * Circle.exp α) := by
      obtain ⟨w, hw⟩ := hv.2
      exact ⟨hv.1, w * (Circle.exp α)⁻¹, by simpa using hw⟩
    obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hx, hI', hy⟩ := hreg f
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)))
      (fun s => by simp only [f, add_sub_right_comm, Real.sin_add_two_pi])
      (fun s => (hle (Real.abs_sin_le_one _)).trans_lt hη.2)
      (fun s => by rw [(hfd s).deriv]; exact (hle (Real.abs_cos_le_one _)).trans_lt hη.2)
      (by simp [f]) (by rw [(hfd ψ).deriv]; simpa using hη.1)
      (fun s hs hsψ => mul_ne_zero hη.1.ne' (by
        rcases lt_or_gt_of_ne hsψ with h | h
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hs.1])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.2])).ne'))
      _ hγ v hv' hvN
    refine ⟨K, E, Φ, Ψ, φ, hR.of_rotate, hK.trans ?_, hx.trans hG₀, hI', hy⟩
    rintro _ ⟨q, ⟨-, hq, hq1⟩, rfl⟩
    have he : |e * q.2| = |q.2| := by
      rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
    exact ⟨(q.1 + α, e * q.2),
      ⟨he.trans_le (hq.trans (hle (Real.abs_sin_le_one _))), he.trans_lt hq1⟩, (hval q).symm⟩
  choose! U hU τ hτ hreg using key
  refine ⟨U, hU, ?_⟩
  have hfin : (circleSet a ∩ circleSet b).Finite := finite_curves_inter ha hb hab
  filter_upwards [eventually_mem_nhdsWithin, ((hfin.eventually_all.2 fun p hp =>
    eventually_lt_nhds (hτ p hp)).filter_mono nhdsWithin_le_nhds)] with η hη hητ c hc i k p hp v
  have hp' : p ∈ circleSet a ∩ circleSet b := ⟨mem_iUnion.2 ⟨k, hp.1⟩, mem_iUnion.2 ⟨i, hp.2⟩⟩
  exact hreg p hp' η ⟨hη, hητ p hp'⟩ c hc i k hp v

end FloerAnalysis.HS
