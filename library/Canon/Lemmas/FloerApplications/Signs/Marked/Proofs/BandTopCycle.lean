/-
Lemmas only: the last top of a band model is a cycle of the blocked signed differential.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerMaps
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# The top of two waves and the further points

In a pair of two waves in bands off the basepoints and the further points, every further point
lies in the region of a basepoint, so the classes that avoid the basepoints avoid the further
points.  Hence the blocked differential is the signed hat one, whose top is a cycle of a system
chosen before the paths (Ozsváth and Szabó, Proposition 9.4, with signs).

## Main results

* `FarFloer.Signs.isBlockedClass_iff_of_waves`: the blocked classes are the hat classes.
* `FarFloer.Signs.hasWaveTopCycle`, `FarFloer.Signs.hasBandTopCycle`: the cycles.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

/-- **The blocked classes of two waves** in bands off the basepoints and the further points are
the classes of index one that avoid the basepoints. -/
theorem isBlockedClass_iff_of_waves {E : PointedDiagram} {z : Finset E.Surface}
    {G : Fin E.d → ℝ × ℝ → E.Surface} (hG : IsBandFamily (range E.w ∪ (z : Set E.Surface)) G)
    {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (E.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (E.upper i) = range (bandCurve G v' i)) (x y : E.Generator)
    (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
      (x : SymmetricProductSpace E.Surface E.d) y) :
    IsBlockedClass E z x y φ ↔ Based.IsHatClass (toBasedDiagram E) x y φ := by
  rw [← isBlockedClass_empty_iff]
  refine ⟨fun h => ⟨h.1, h.2.1, fun p hp => absurd hp (Finset.notMem_empty p)⟩,
    fun h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
  obtain ⟨G', hG', hpos, h0, h1, -, -⟩ := hG.exists_waveBands hv hv' hne
  have hpair : IsBandPair E G' :=
    ⟨⟨hG'.isBand, hG'.eq_of_apply_eq, fun i q hq hw => hG'.notMem i q hq (Or.inl hw)⟩, hpos,
      fun i => (hl i).trans (h0 i).symm, fun i => (hu i).trans (h1 i).symm⟩
  obtain ⟨hoff, m, hm⟩ := hpair.exists_w_mem_component (x := p) fun i q hq he =>
    hG'.notMem i q (hq.trans (by norm_num)) (he ▸ Or.inr hp)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfw : f (E.w m) = 0 := ((hf _ (E.w_notMem m) 0).1 ((h.2.1 m 0).2 rfl)).symm
  have hfp : f p = 0 := (hf.eq_of_mem_connectedComponentIn (fun k => (E.isClosed_circles k).1)
    (fun k => (E.isClosed_circles k).2) hoff hm).symm.trans hfw
  exact fun n => (hf _ hoff n).trans (by rw [hfp])

/-- **The top of two waves is a cycle** of some system at paths in every generic set and every
neighbourhood of the complex structure. -/
theorem hasWaveTopCycle : HasWaveTopCycle := by
  intro D z G v v' hG hv hv' hne hl hu A θ hθ Good hGood O hO
  obtain ⟨o, ho⟩ := Based.Isotopy.exists_system_topCycle (D := toBasedDiagram D) (G := G)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i q hq hw => hG.notMem i q hq (Or.inl hw)⟩ hv hv' hne hl hu
    (toBasedData A) ⟨θ, mem_univ _⟩ hθ
  obtain ⟨J, hJO, hJ, hJG, hcyc⟩ := ho Good hGood O hO
  refine ⟨J, hJO, hJ, hJG, o, Finsupp.ext fun y => ?_⟩
  have h0 := DFunLike.congr_fun hcyc ⟨y, mem_univ y⟩
  rw [Based.hatSigned_single_apply, Finsupp.zero_apply] at h0
  rw [blockedDifferential_single_apply, Finsupp.zero_apply]
  exact (congrArg (o.signedCount J θ y) (funext fun ψ => propext
    (isBlockedClass_iff_of_waves hG hv hv' hne hl hu θ y ψ))).trans h0

/-- **The last top of a band model** is such a cycle. -/
theorem hasBandTopCycle : HasBandTopCycle := fun _ z _ G _ _ _ _ h _ Δ Good hGood O hO =>
  hasWaveTopCycle ((bandQuadruple h).pair 1 3 (by decide)) z G _ _
    ⟨h.bands.isBand, h.bands.eq_of_apply_eq, fun i q hq hk => h.bands.notMem i q hq (Or.inl hk)⟩
    (h.small 0) (h.small 2) (h.wave_ne (by decide)) (fun _ => rfl) (fun _ => rfl)
    (Δ.pairData 1 3 (by decide)) (bandTop h 0 2) rfl Good hGood O hO

end FarFloer.Signs

end
