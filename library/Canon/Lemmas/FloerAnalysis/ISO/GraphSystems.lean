/-
Systems of disjoint circles given by graphs in bands, and their crossings with fixed curves.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphCurves
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Circle systems

A circle system is a finite family of disjoint embedded circles that avoids a set, the circles
being given by curves of period `2π`.  Small graphs in disjoint bands form a circle system; a
curve crosses such a graph transversally exactly when it crosses it so in the parameter of the
band, and then only countably often.

## Main results

* `FloerAnalysis.Isotopy.IsCircleSystem K γ`, `FloerAnalysis.Isotopy.IsTransverse α γ`.
* `FloerAnalysis.Isotopy.isCircleSystem_graph`: small graphs in disjoint bands.
* `FloerAnalysis.Isotopy.IsBand.countable_setOf_mem_graph`: transverse crossings are countable.
* `FloerAnalysis.Isotopy.IsCircleSystem.isSmoothEmbedding_circleDescent`: the embedded circles.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

/-- The curves `γ i` are disjoint embedded circles, parametrised by an angle, off the set `K`. -/
structure IsCircleSystem (K : Set S) (γ : n → ℝ → S) : Prop where
  /-- The curves are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i)
  /-- The parameter is an angle. -/
  periodic : ∀ i, Periodic (γ i) (2 * π)
  /-- The curves are regular. -/
  velocity_ne_zero : ∀ i θ, curveVelocity (γ i) θ ≠ 0
  /-- The circles are simple. -/
  injective : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * π)
  /-- The circles are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))
  /-- The circles avoid the set. -/
  notMem : ∀ i θ, γ i θ ∉ K

/-- At every common point of a curve of `α` and a curve of `γ` their velocities are independent
over the reals. -/
def IsTransverse (α : m → ℝ → S) (γ : n → ℝ → S) : Prop :=
  ∀ j i σ θ, α j σ = γ i θ → signedArea (curveVelocity (α j) σ) (curveVelocity (γ i) θ) ≠ 0

variable {G : ℝ × ℝ → S} {h g : ℝ → ℝ}

/-- The velocity of a graph in a parameter of its own is a multiple of that in the parameter of
the band. -/
theorem IsBand.curveVelocity_reparam_graph (hG : IsBand G) (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (θ : ℝ) :
    curveVelocity (fun s => G (h s, g (h s))) θ =
      deriv h θ • curveVelocity (fun u => G (u, g u)) (h θ) := by
  have h1 := ((hh.differentiable (by simp)) θ).hasDerivAt
  have h2 := ((hg.differentiable (by simp)) (h θ)).hasDerivAt
  rw [hG.curveVelocity_eq (γ := fun s => G (h s, g (h s))) (q := fun s => (h s, g (h s)))
      (h1.prodMk (h2.comp θ h1)) EventuallyEq.rfl,
    hG.curveVelocity_eq (γ := fun u => G (u, g u)) (q := fun u => (u, g u))
      ((hasDerivAt_id _).prodMk h2) EventuallyEq.rfl, ← map_smul]
  congr 1
  simp [Prod.smul_mk, mul_comm]

/-- The area spanned with a real multiple. -/
theorem signedArea_smul_right (u v : ℂ) (r : ℝ) :
    signedArea u (r • v) = r * signedArea u v := by
  simp [signedArea]
  ring

/-- A curve crosses a graph in a parameter of its own transversally exactly when it does so in
the parameter of the band. -/
theorem IsBand.signedArea_reparam_graph (hG : IsBand G) (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (u : ℂ) (θ : ℝ) :
    signedArea u (curveVelocity (fun s => G (h s, g (h s))) θ) =
      deriv h θ * signedArea u (curveVelocity (fun v => G (v, g v)) (h θ)) := by
  rw [hG.curveVelocity_reparam_graph hh hg, signedArea_smul_right]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The small graph in the parameter of the band has the same points. -/
theorem range_reparam_graph (hh : Surjective h) :
    range (fun s => G (h s, g (h s))) = range fun u => G (u, g u) :=
  hh.range_comp fun u => G (u, g u)

/-- **Small graphs in disjoint bands form a circle system.** -/
theorem isCircleSystem_graph [RiemannSurface S] {K : Set S} {G : n → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hK : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) {ε : ℝ} (hε : ε ≤ 1) {γ : n → ℝ → S}
    (hγ : ∀ i, IsSmallGraph (G i) ε (γ i)) : IsCircleSystem K γ := by
  have hmem : ∀ i θ, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G i p = γ i θ := fun i θ => by
    obtain ⟨h, g, -, -, -, -, -, hb, -, he⟩ := hγ i
    exact ⟨(h θ, g (h θ)), (hb _).trans_le hε, (he θ).symm⟩
  refine ⟨fun i => ?_, fun i => ?_, fun i θ => ?_, fun i s t hst => ?_, fun i j hij => ?_,
    fun i θ => ?_⟩
  all_goals try obtain ⟨h, g, hh, hhd, hhp, hg, hgp, hb, -, he⟩ := hγ i
  · rw [show γ i = fun θ => G i (h θ, g (h θ)) from funext he]
    exact (hG i).contMDiff.comp (hh.prodMk (hg.comp hh)).contMDiff
  · intro θ
    rw [he, he, hhp, hgp, (hG i).periodic]
  · rw [show γ i = fun θ => G i (h θ, g (h θ)) from funext he,
      (hG i).curveVelocity_reparam_graph hh hg]
    exact smul_ne_zero (hhd θ).ne' ((graphCurve_spec (hG i).contMDiff (hG i).periodic
      (hG i).isLocalDiffeomorphAt (hG i).injective hg hgp
      fun v => (hb v).trans_le hε).2.2.1 (h θ))
  · rw [he, he] at hst
    obtain ⟨-, k, hk⟩ := (hG i).injective (h s, g (h s)) (h t, g (h t)) ((hb _).trans_le hε)
      ((hb _).trans_le hε) hst
    refine ⟨k, ?_⟩
    have hper : Periodic (fun x => h x - x) (2 * π) := fun x => by simp [hhp x]
    have := hper.int_mul k t
    simp only at hk this
    have hst' : h s = h (t + k * (2 * π)) := by linarith
    linarith [(strictMono_of_deriv_pos hhd).injective hst']
  · rw [disjoint_left]
    rintro x ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨p, hp, hpe⟩ := hmem j t
    exact hij (hd i j (h s, g (h s)) p ((hb _).trans_le hε) hp
      ((he s).symm.trans (ht.symm.trans hpe.symm)))
  · rw [he]
    exact hK i _ ((hb _).trans_le hε)

/-- The set where a function takes a value with non-zero derivative is countable. -/
theorem countable_of_deriv_ne_zero {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, f x = c ∧ deriv f x ≠ 0) : s.Countable := by
  have : DiscreteTopology s := by
    refine discreteTopology_subtype_iff.2 fun x hx => ?_
    have h1 := (differentiableAt_of_deriv_ne_zero (h x hx).2).hasDerivAt.eventually_ne (c := c)
      (h x hx).2
    rw [inf_principal_eq_bot]
    filter_upwards [h1] with y hy hys
    exact hy (h y hys).1
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- **Transverse crossings with a graph are countable.** -/
theorem IsBand.countable_setOf_mem_graph (hG : IsBand G) (hg : ContDiff ℝ ∞ g)
    (hgp : Periodic g (2 * π)) (hgb : ∀ θ, |g θ| < 1) {α : ℝ → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α)
    (ht : ∀ σ θ, α σ = G (θ, g θ) →
      signedArea (curveVelocity α σ) (curveVelocity (fun u => G (u, g u)) θ) ≠ 0) :
    {σ | ∃ θ, α σ = G (θ, g θ)}.Countable := by
  refine countable_of_deriv_ne_zero (f := fun σ => shiftThrough G g (α σ)) (c := 0) ?_
  rintro σ ⟨θ, hσ⟩
  refine ⟨?_, fun h0 => ht σ θ hσ ?_⟩
  · show shiftThrough G g (α σ) = 0
    rw [hσ, hG.shiftThrough_apply (q := (θ, g θ)) hgp (hgb θ)]
    ring
  obtain ⟨Q, hQ, hQσ, hev, hψ⟩ := hG.exists_lift hgp hα (hgb θ) (q := (θ, g θ)) hσ.symm
  set v := deriv Q σ
  have hQd : HasDerivAt Q v σ := (hQ.differentiableAt (by simp)).hasDerivAt
  have hgd : HasDerivAt g (deriv g θ) θ := ((hg.differentiable (by simp)) θ).hasDerivAt
  have hψd : HasDerivAt (fun s => shiftThrough G g (α s)) (v.2 - deriv g θ * v.1) σ := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQd
    have h2 := hgd.comp_of_eq σ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ hQd) (by simp [hQσ])
    exact (h1.sub h2).congr_of_eventuallyEq hψ
  rw [hψd.deriv] at h0
  rw [hG.curveVelocity_eq hQd hev,
    hG.curveVelocity_eq (γ := fun u => G (u, g u)) (q := fun u => (u, g u))
    ((hasDerivAt_id θ).prodMk hgd) EventuallyEq.rfl, hQσ, signedArea_map,
    show v.1 * deriv g θ - v.2 * 1 = 0 by linarith, zero_mul]

/-- **The circles of a system are smoothly embedded.** -/
theorem IsCircleSystem.isSmoothEmbedding_circleDescent [RiemannSurface S] {K : Set S}
    {γ : n → ℝ → S} (hγ : IsCircleSystem K γ) (i : n) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent (γ i)) :=
  Manifold.isSmoothEmbedding_circleDescent (by simp) (hγ.contMDiff i) (hγ.periodic i)
    (fun t h0 => hγ.velocity_ne_zero i t (by rw [curveVelocity, h0]; rfl)) (hγ.injective i)

/-- **Transversality of the embedded circles.** -/
theorem IsTransverse.velocity_circleDescent [RiemannSurface S] {K K' : Set S} {α : m → ℝ → S}
    {γ : n → ℝ → S} (h : IsTransverse α γ) (hα : IsCircleSystem K α)
    (hγ : IsCircleSystem K' γ) (j : m) (i : n) (s t : Circle)
    (hst : Manifold.circleDescent (α j) s = Manifold.circleDescent (γ i) t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (Manifold.circleDescent (α j)) s) *
      HeegaardFloer.velocity (Manifold.circleDescent (γ i)) t).im ≠ 0 := by
  obtain ⟨σ, rfl⟩ : ∃ σ, Circle.exp σ = s := ⟨_, Circle.exp_arg s⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = t := ⟨_, Circle.exp_arg t⟩
  have e1 := funext fun u => Manifold.circleDescent_exp (hα.periodic j) u
  have e2 := funext fun u => Manifold.circleDescent_exp (hγ.periodic i) u
  have d1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun u : ℝ => Manifold.circleDescent (α j) (Circle.exp u) := by
    rw [e1]; exact (hα.contMDiff j).of_le (by simp)
  have d2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      fun u : ℝ => Manifold.circleDescent (γ i) (Circle.exp u) := by
    rw [e2]; exact (hγ.contMDiff i).of_le (by simp)
  rw [← RegionIndex.curveVelocity_comp_exp d1, ← RegionIndex.curveVelocity_comp_exp d2, e1, e2]
  rw [Manifold.circleDescent_exp (hα.periodic j), Manifold.circleDescent_exp (hγ.periodic i)]
    at hst
  have e : ∀ u v : ℂ, ((starRingEnd ℂ) u * v).im = signedArea u v := fun u v => by
    simp [signedArea]
    ring
  rw [e]
  exact h j i σ θ hst

end Isotopy

end FloerAnalysis
