/-
Isotopies of circles read as periodic curves, and transversality of circles as point sets.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphSystems
import Canon.FloerAnalysis.Moves

/-!
# Isotopies as periodic curves

An isotopy through disjoint circles, read in the angle, is a smooth family of circle systems.
Whether a system is transverse to fixed curves depends on the point sets of its circles alone, so
the ends of the isotopy are transverse when they are the circles of transverse diagrams.

## Main results

* `FloerAnalysis.Isotopy.isCircleSystem_comp_exp`: embedded disjoint circles as a system.
* `FloerAnalysis.Isotopy.exists_periodic_isotopy`: an isotopy as periodic curves.
* `FloerAnalysis.Isotopy.IsTransverse.of_range_eq`: transversality depends on the point sets.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n n' m : Type*}

/-- Disjoint smoothly embedded circles off a set form a circle system. -/
theorem isCircleSystem_comp_exp [RiemannSurface S] {K : Set S} {c : n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hK : ∀ i, Disjoint (range (c i)) K) : IsCircleSystem K fun i => c i ∘ Circle.exp where
  contMDiff i := ((hc i).comp_circleExp (by simp)).1
  periodic i := ((hc i).comp_circleExp (by simp)).2.1
  velocity_ne_zero i θ h0 :=
    ((hc i).comp_circleExp (by simp)).2.2.1 θ (ContinuousLinearMap.ext_ring h0)
  injective i := ((hc i).comp_circleExp (by simp)).2.2.2
  disjoint i j h := (hd h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  notMem i θ h := disjoint_left.1 (hK i) ⟨_, rfl⟩ h

/-- An isotopy through disjoint circles off a set, as periodic curves. -/
theorem exists_periodic_isotopy [RiemannSurface S] {K : Set S} {p q : ℕ}
    {γ : Fin p → Circle → S} {γ' : Fin q → Circle → S} (h : IsSmoothCircleIsotopy K γ γ') :
    ∃ c : Fin p → ℝ × ℝ → S, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      (∀ i t θ, c i (t, θ + 2 * π) = c i (t, θ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsCircleSystem K fun i θ => c i (t, θ)) ∧
      (range fun i => range fun θ => c i (0, θ)) = range (range ∘ γ) ∧
      (range fun i => range fun θ => c i (1, θ)) = range (range ∘ γ') := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hexp : ∀ i t, (range fun θ : ℝ => F i (t, Circle.exp θ)) = range fun u => F i (t, u) :=
    fun i t => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩)
      (fun u => F i (t, u))
  refine ⟨fun i w => F i (w.1, Circle.exp w.2), fun i => ?_,
    fun i t θ => by simp only [Circle.periodic_exp θ], fun t hIcc => ?_,
    by simpa only [hexp] using h0, by simpa only [hexp] using h1⟩
  · exact (hF i).comp (contDiff_fst.contMDiff.prodMk
      (contMDiff_circleExp.comp contDiff_snd.contMDiff))
  · exact isCircleSystem_comp_exp (fun i => ((ht t hIcc).1 i).1) (ht t hIcc).2
      fun i => ((ht t hIcc).1 i).2

/-- **Transversality depends on the point sets of the circles alone.** -/
theorem IsTransverse.of_range_eq [RiemannSurface S] [SigmaCompactSpace S] [Finite n] {K K' : Set S}
    {α : m → ℝ → S} {γ : n → ℝ → S} {γ' : n' → ℝ → S} (h : IsTransverse α γ)
    (hγ : IsCircleSystem K γ) (hγ' : IsCircleSystem K' γ')
    (hr : ∀ i, ∃ j, range (γ' i) = range (γ j)) : IsTransverse α γ' := by
  obtain ⟨G, hG, hG0, -, -⟩ := exists_isBand hγ.contMDiff hγ.periodic hγ.velocity_ne_zero
    hγ.injective hγ.disjoint (isClosed_empty) fun i => disjoint_empty _
  intro l i σ s hs
  obtain ⟨j, hj⟩ := hr i
  have hcore : ∀ u, ∃ θ, γ' i u = G j (θ, 0) := fun u => by
    obtain ⟨θ, hθ⟩ := hj.le (mem_range_self u)
    exact ⟨θ, hθ.symm.trans (hG0 j θ).symm⟩
  obtain ⟨θ, hθ⟩ := hcore s
  obtain ⟨Q, hQ, hQs, hev, hψ⟩ := (hG j).exists_lift (g := fun _ => (0 : ℝ)) (fun _ => rfl)
    (hγ'.contMDiff i) (q := (θ, 0)) (by simp) hθ.symm
  have hflat : (fun u => (Q u).2) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hψ] with u hu
    obtain ⟨θ', hθ'⟩ := hcore u
    rw [hθ', (hG j).shiftThrough_apply (fun _ => rfl) (q := (θ', 0)) (by simp)] at hu
    simpa using hu.symm
  set v := deriv Q s
  have hQd : HasDerivAt Q v s := (hQ.differentiableAt (by simp)).hasDerivAt
  have hv : v.2 = 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hQd).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hflat)
  have hcv : curveVelocity (γ' i) s = v.1 • curveVelocity (γ j) θ := by
    rw [(hG j).curveVelocity_eq hQd hev,
      (hG j).curveVelocity_eq (γ := γ j) (q := fun u => (u, 0))
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0))
        (Eventually.of_forall fun u => (hG0 j u).symm), hQs, ← map_smul]
    congr 1
    ext <;> simp [hv]
  have hv1 : v.1 ≠ 0 := fun h0 => hγ'.velocity_ne_zero i s (by rw [hcv, h0, zero_smul])
  rw [hcv, signedArea_smul_right]
  exact mul_ne_zero hv1 (h l j σ θ (hs.trans (hθ.trans (hG0 j θ))))

end Isotopy

end FloerAnalysis
