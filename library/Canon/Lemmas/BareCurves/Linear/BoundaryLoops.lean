/-
The boundary circles of a Riemann surface: loops, and maps to the circle that turn along one circle.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.CircleInvolution

/-!
# Boundary loops

Loops that run once along the boundary circles of a compact Riemann surface are maps of the circle.
Each loop in the boundary is homotopic to a power of one of them.  A map of the boundary to the
circle that is one outside a small neighbourhood of a point, and turns there, has degree `-1` on
the circle of this point.

## Main results

* `SkeinsOnBranes.IsBoundaryLoops.exists_circles`: loops in the boundary.
* `SkeinsOnBranes.IsBoundaryLoops.exists_degree_eq`: maps to the circle that turn near a point.
-/

open BareCurves Set Topology
open scoped Manifold

namespace SkeinsOnBranes

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ} {γ : Fin n → ℝ → S}

/-- **Loops in the boundary** are homotopic to powers of the boundary loops. -/
theorem IsBoundaryLoops.exists_circles (hγ : IsBoundaryLoops γ) :
    ∃ c : Fin n → C(Circle, (𝓡∂ 2).boundary S),
      (∀ k t, (c k (Circle.exp (2 * Real.pi * t)) : S) = γ k t) ∧
      ∀ δ : C(Circle, (𝓡∂ 2).boundary S), ∃ k, ∃ m : ℤ,
        δ.Homotopic ((c k).comp ⟨fun z => z ^ m, continuous_zpow m⟩) := by
  have h2 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hc (k) : ∃ c : C(Circle, (𝓡∂ 2).boundary S),
      ∀ t, (c (Circle.exp (2 * Real.pi * t)) : S) = γ k t := by
    let F : C(ℝ, (𝓡∂ 2).boundary S) :=
      (boundaryLoop hγ k).comp ⟨fun s => s / (2 * Real.pi), by fun_prop⟩
    have hF : Function.FactorsThrough F Circle.exp := fun a b hab => by
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
      have hp : Function.Periodic (γ k) 1 := fun θ => ((hγ.1 k).2 θ).1
      refine Subtype.ext ((congrArg (γ k) ?_).trans (hp.int_mul m (b / (2 * Real.pi))))
      change (b + m * (2 * Real.pi)) / (2 * Real.pi) = b / (2 * Real.pi) + m * 1
      field_simp
    refine ⟨Manifold.isQuotientMap_circleExp.lift F hF, fun t => ?_⟩
    refine (congrArg (fun g : C(ℝ, (𝓡∂ 2).boundary S) => (g (2 * Real.pi * t) : S))
      (Manifold.isQuotientMap_circleExp.lift_comp F hF)).trans (congrArg (γ k) ?_)
    exact mul_div_cancel_left₀ t h2
  choose c hc using hc
  refine ⟨c, hc, fun δ => ?_⟩
  have hexp (z : Circle) : ∃ t, Circle.exp (2 * Real.pi * t) = z := by
    obtain ⟨t, rfl⟩ := Manifold.isQuotientMap_circleExp.surjective z
    exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ h2]⟩
  let Φ (x : Σ _ : Fin n, Circle) : (𝓡∂ 2).boundary S := c x.1 x.2
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, fun p => ?_⟩
    · rintro ⟨k, z⟩ ⟨j, w⟩ h
      obtain ⟨s, rfl⟩ := hexp z
      obtain ⟨t, rfl⟩ := hexp w
      obtain ⟨rfl, m, rfl⟩ := hγ.eq_iff
        ((hc k s).symm.trans ((congrArg Subtype.val h).trans (hc j t)))
      exact congrArg (Sigma.mk k) (Circle.exp_eq_exp.2 ⟨m, by ring⟩)
    · obtain ⟨⟨k, t⟩, h, -⟩ := hγ.2 p p.2
      exact ⟨⟨k, Circle.exp (2 * Real.pi * t)⟩, Subtype.ext ((hc k t).trans h.2)⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ)
    (continuous_sigma fun k => (c k).continuous)
  obtain ⟨k, g, hg, h⟩ := (e.symm.continuous.comp δ.continuous).exists_lift_sigma
  refine ⟨k, Circle.degree ⟨g, hg⟩, ?_⟩
  have h3 := (ContinuousMap.Homotopic.refl (c k)).comp (Circle.homotopic_of_degree_eq
    (f := ⟨g, hg⟩) (Circle.degree_zpow (Circle.degree ⟨g, hg⟩)).symm)
  convert h3 using 1
  ext z
  exact congrArg Subtype.val ((e.apply_symm_apply (δ z)).symm.trans (congrArg e (congrFun h z)))

/-- **Maps to the circle that turn near a point of the boundary** and are constant elsewhere. -/
theorem IsBoundaryLoops.exists_degree_eq (hγ : IsBoundaryLoops γ)
    {c : Fin n → C(Circle, (𝓡∂ 2).boundary S)}
    (hc : ∀ k t, (c k (Circle.exp (2 * Real.pi * t)) : S) = γ k t) (k : Fin n) :
    ∃ N ∈ 𝓝 (γ k 0), ∀ d : C((𝓡∂ 2).boundary S, Circle), (d (c k 1) : ℂ) = -1 →
      (∀ p, d p = 1 ∨ (p : S) = γ k 0 ∨ (p : S) ∈ N ∧
        0 < ((chartCoord (γ k 0) p).re - (chartCoord (γ k 0) (γ k 0)).re) * (d p : ℂ).im) →
      Circle.degree (d.comp (c k)) = -1 ∧ ∀ j ≠ k, ∀ z, d (c j z) = 1 := by
  let x (t : ℝ) : ℝ := (chartCoord (γ k 0) (γ k t)).re
  have hx : 0 < deriv x 0 := by
    have := ((hγ.1 k).2 0).2.2
    rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ] at this
    exact this
  obtain ⟨η, hη, hη4, hpos⟩ : ∃ η > 0, η ≤ 1 / 4 ∧ ∀ t, |t| < η → t ≠ 0 → 0 < (x t - x 0) * t := by
    have h := (hasDerivAt_iff_tendsto_slope.1 (differentiableAt_of_deriv_ne_zero hx.ne').hasDerivAt
      ).eventually (lt_mem_nhds hx)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    refine ⟨min ε (1 / 4), by positivity, min_le_right _ _, fun t ht ht0 => ?_⟩
    have h2 := h1 (y := t) (by simpa using ht.trans_le (min_le_left _ _)) ht0
    rw [slope_def_field, sub_zero] at h2
    have h3 := mul_pos h2 (mul_self_pos.2 ht0)
    rwa [← mul_assoc, div_mul_cancel₀ _ ht0] at h3
  let C : Set S := γ k '' Icc η (1 - η) ∪ ⋃ j ∈ {j | j ≠ k}, range fun z => (c j z : S)
  have hC : IsClosed C := ((isCompact_Icc.image (hγ.1 k).1.continuous).union
    ((Set.toFinite _).isCompact_biUnion fun j _ =>
      isCompact_range (continuous_subtype_val.comp (c j).continuous))).isClosed
  have hexp (z : Circle) : ∃ t, |t| ≤ 1 / 2 ∧ Circle.exp (2 * Real.pi * t) = z := by
    refine ⟨Complex.arg z / (2 * Real.pi), ?_, ?_⟩
    · rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith [Complex.abs_arg_le_pi (z : ℂ)]
    · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have hother {j} (hj : j ≠ k) (z) : (c j z : S) ≠ γ k 0 := fun h => by
    obtain ⟨t, -, rfl⟩ := hexp z
    exact hj (hγ.eq_iff ((hc j t).symm.trans h)).1
  refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds ?_, fun d hd1 hd => ⟨?_, fun j hj z => ?_⟩⟩
  · rintro (⟨t, ht, h⟩ | h)
    · obtain ⟨-, m, hm⟩ := hγ.eq_iff h
      have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      norm_cast at this
      omega
    · simp only [mem_iUnion, mem_range] at h
      obtain ⟨j, hj, z, h⟩ := h
      exact hother hj z h
  · have h1 := Circle.degree_eq_one_of_forall_apply_ne (f := (⟨fun z => z ^ (-1 : ℤ),
      continuous_zpow _⟩ : C(Circle, Circle)).comp (d.comp (c k))) fun z hz => ?_
    · rw [Circle.degree_comp, Circle.degree_zpow] at h1
      omega
    obtain ⟨t, ht, rfl⟩ := hexp z
    have hz' : d (c k (Circle.exp (2 * Real.pi * t))) = (Circle.exp (2 * Real.pi * t))⁻¹ :=
      inv_eq_iff_eq_inv.1 ((zpow_neg_one _).symm.trans hz)
    have hne {t : ℝ} (h : Circle.exp (2 * Real.pi * t) = 1)
        (h' : d (c k (Circle.exp (2 * Real.pi * t))) = (Circle.exp (2 * Real.pi * t))⁻¹) :
        False := by
      rw [h, inv_one] at h'
      rw [h'] at hd1
      norm_num at hd1
    have hp := hd (c k (Circle.exp (2 * Real.pi * t)))
    rw [hc] at hp
    obtain h | h | ⟨hN, h⟩ := hp
    · exact hne (inv_eq_one.1 (hz'.symm.trans h)) hz'
    · obtain ⟨-, m, rfl⟩ := hγ.eq_iff h
      exact hne (Circle.exp_eq_one.2 ⟨m, by ring⟩) hz'
    · have ht' : |t| < η := lt_of_not_ge fun h' => hN (.inl (by
        have h2 := abs_le.1 ht
        obtain h3 | h3 := le_abs.1 h'
        · exact ⟨t, ⟨h3, by linarith⟩, rfl⟩
        · exact ⟨t + 1, ⟨by linarith, by linarith⟩, ((hγ.1 k).2 t).1⟩))
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp at h
      have h3 : 0 < Real.sin (2 * Real.pi * t) * t := by
        have h4 := abs_lt.1 (ht'.trans_le hη4)
        obtain h5 | h5 := ht0.lt_or_gt
        · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt
            (mul_neg_of_pos_of_neg Real.two_pi_pos h5) (by nlinarith [Real.pi_pos])) h5
        · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos h5)
            (by nlinarith [Real.pi_pos])) h5
      have h4 : ((Circle.exp (2 * Real.pi * t))⁻¹ : Circle).1.im = -Real.sin (2 * Real.pi * t) := by
        rw [← Circle.exp_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      rw [hz'] at h
      change 0 < (x t - x 0) * ((Circle.exp (2 * Real.pi * t))⁻¹ : Circle).1.im at h
      rw [h4] at h
      linarith [mul_pos (hpos t ht' ht0) h3, mul_pos h (mul_self_pos.2 ht0)]
  · obtain h | h | h := hd (c j z)
    · exact h
    · exact absurd h (hother hj z)
    · exact absurd (.inr (mem_biUnion hj ⟨z, rfl⟩)) h.1

end SkeinsOnBranes
