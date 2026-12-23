/-
Smooth families of almost complex structures in the norm of another structure.
-/
import Canon.Lemmas.BareCurves.NearbyTimes

/-!
# Nearby members of a smooth family

The distance of endomorphisms is measured by an almost complex structure that a symplectic form
tames.  In this norm a smooth family of structures is uniformly continuous on compact sets.

## Main result

* `BareCurves.IsSmoothFamily.eventually_forall_isWithin`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

/-- Smooth families are uniformly continuous on compact sets, also for the norm of another
structure. -/
theorem IsSmoothFamily.eventually_forall_isWithin {Q : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {J' : Q → EndoField E X} {a : Q} (h : IsSmoothFamily J' a)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {K : Set X} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ b in 𝓝 a, ∀ x ∈ K, IsWithin σ J ε x (J' b x) (J' a x) := by
  obtain ⟨O, hO, -, hs⟩ := h
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  let A (b : Q) : EndoField E X := fun x => J x + (J' b x - J' a x)
  have hA : A a = J := funext fun x => by simp [A]
  have h1 : ContinuousAt (fun q : Q × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (A q.1 q.2)) (a, x) := by
    have h2 := ((continuousAt_hom_bundle _ _).1 (hJ.contMDiff x).continuousAt).2
    have h3 := ((continuousAt_hom_bundle _ _).1
      (hs.contMDiffAt (x := (a, x)) (prod_mem_nhds hO univ_mem)).continuousAt).2
    refine (continuousAt_hom_bundle _ _).2 ⟨continuousAt_snd, ((ContinuousAt.comp
      (f := fun q : Q × X => q.2) h2 continuousAt_snd).add (h3.sub (ContinuousAt.comp
        (f := fun q : Q × X => (a, q.2)) h3 (by fun_prop)))).congr (.of_forall fun q => ?_)⟩
    ext v
    simp [ContinuousLinearMap.inCoordinates, A]
  have h2 := eventually_isWithin_of_continuousAt (σ := σ) h1 (hA ▸ hσ) hε
  rw [hA] at h2
  filter_upwards [h2] with q hq v
  simpa [A] using hq v

end BareCurves
