/-
A chart across the orbits where two discs of a side flow cross.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic

/-!
# Crossings in the cut

Where the disc out of a zero of index one of a side flow meets that into one of index two, the
flow's chart with its coordinates in the opposite order begins with a function that rises along
the orbits, and on its zero set one disc is in a line and the other contains the second line.

## Main results

* `Canon.Sutured.SideFlow.exists_crossingChart`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- At a point of a connection a chart begins with a function with rate, on whose zero set the
disc out of the one zero is in a line and that into the other contains the second. -/
theorem exists_crossingChart (F : SideFlow o h s) {i j : Fin F.size} {p : N}
    (hp : p ∈ F.connection i j) :
    ∃ (f : N → ℝ) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))),
      rateAlong F.field f p ≠ 0 ∧ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N ∧ p ∈ c.source ∧
      c p = 0 ∧ ∀ z ∈ c.source, 0 < h z ∧ c z 0 = f z ∧
        (f z = 0 → (z ∈ unstableIn h F.field (F.low i) → c z 1 = 0) ∧
          (c z 2 = 0 → z ∈ stableIn h F.field (F.high j))) := by
  obtain ⟨e, he, hpe, hp0, -, hv, hsets⟩ := F.transverse i j p hp
  set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toContinuousLinearEquiv
  have hL : ∀ y k, L y k = y (Equiv.swap (0 : Fin 3) 2 k) := fun y k => by
    simp [L]
  let c := e.transHomeomorph L.toHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
    (e.transHomeomorph L.toHomeomorph).mem_maximalAtlas_of_contMDiffOn
      (L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
        L.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)
  have hcz : ∀ z k, c z k = e z (Equiv.swap (0 : Fin 3) 2 k) := fun z k => hL (e z) k
  refine ⟨fun z => e z 2, c, ?_, hc, hpe, ?_, fun z hz => ?_⟩
  · let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e p :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hpe)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) p π.differentiableAt.mdifferentiableAt hd
      (F.field p)
    rw [mfderiv_eq_fderiv (f := π), π.fderiv, (hv p hpe).2] at h1
    intro h0
    have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := h1.symm.trans h0
    simp at h2
  · show L (e p) = 0
    rw [hp0, map_zero]
  · obtain ⟨hu, hs', -⟩ := hsets z hz
    refine ⟨(hv z hz).1, (hcz z 0).trans (by simp), fun _ => ⟨fun hm => ?_, fun h2 => ?_⟩⟩
    · rw [hcz, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact hu.1 hm
    · rw [hcz, Equiv.swap_apply_right] at h2
      exact hs'.2 h2

end Canon.Sutured.SideFlow

end
