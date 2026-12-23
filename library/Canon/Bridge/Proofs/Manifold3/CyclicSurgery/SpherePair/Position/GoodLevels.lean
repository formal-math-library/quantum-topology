import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Minimal.Compression
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Position.Discs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Position.Squeeze
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Position.Transverse

/-!
# Good levels from spheres that do not separate

Spheres that do not separate and meet the cores least often become, in squeezed tubes, minimal
levels, the one in the source made transverse to the other. Then neither leaves a trivial arc on
the other.

## Main results

* `Canon.SpherePair.Gluing.exists_goodLevels`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

/-- Among the spheres that do not separate, moved to meet thin tubes in meridian discs, one does so
over the fewest points. -/
theorem exists_least_sphere {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {f : Circle × ℂ → M}
    (hf : IsOpenEmbedding f) (hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hex : ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ ∧ ∃ (Z : Finset Circle) (ε : ℝ), 0 < ε ∧
        (∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) ∧
        ∀ c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c' →
          IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c' →
          IsPreconnected (range fun y => c' (y, 0))ᶜ → ∀ (Z' : Finset Circle) (ε' : ℝ), 0 < ε' →
            (∀ z w, ‖w‖ < ε' → (f (z, w) ∈ range (fun y => c' (y, 0)) ↔ z ∈ Z')) →
            Z.card ≤ Z'.card := by
  classical
  have h : ∃ n, ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ ∧ ∃ (Z : Finset Circle) (ε : ℝ), 0 < ε ∧
        (∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) ∧ Z.card = n := by
    obtain ⟨c, hc, hd, hn⟩ := hex
    obtain ⟨c', Z, ε, hc', hd', ⟨Ψ, hΨ⟩, hε, hZ⟩ :=
      exists_collar_meeting_tube_in_discs hf hfd hc hd
    refine ⟨Z.card, c', hc', hd', ?_, Z, ε, hε, hZ, rfl⟩
    rw [hΨ, ← Ψ.image_compl]
    exact hn.image _ Ψ.continuous.continuousOn
  obtain ⟨c, hc, hd, hn, Z, ε, hε, hZ, hcard⟩ := Nat.find_spec h
  refine ⟨c, hc, hd, hn, Z, ε, hε, hZ, fun c' hc' hd' hn' Z' ε' hε' hZ' => ?_⟩
  rw [hcard]
  exact Nat.find_min' h ⟨c', hc', hd', hn', Z', ε', hε', hZ', rfl⟩

namespace Gluing

variable (S : Gluing)

/-- The map carries the part of a level off the knot to its trace off the dual knot. -/
theorem image_trace (L : SphereLevel S.tube) :
    S.map '' ((coreCircle S.tube)ᶜ ∩ {x | L.side x = 0}) =
      (coreCircle S.dualTube)ᶜ ∩ {q | L.side (S.invMap q) = 0} := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨S.image_map.subset
    (mem_image_of_mem _ hx.1), ?_⟩) fun q hq =>
      ⟨_, ⟨S.invMap_notMem hq.1, hq.2⟩, S.map_invMap hq.1⟩
  show L.side (S.invMap (S.map x)) = 0
  rw [S.invMap_map hx.1]
  exact hx.2

/-- Transversality read in the other manifold. -/
theorem transverse_symm {L : SphereLevel S.tube} {Q : SphereLevel S.dualTube}
    (h : ∀ x ∉ coreCircle S.tube, L.side x = 0 → Q.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, Q.side (S.map y))) x))
    {q : S.target.carrier} (hq : q ∉ coreCircle S.dualTube) (hQ : Q.side q = 0)
    (hL : L.side (S.invMap q) = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (Q.side y, L.side (S.invMap y))) q) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hx := S.invMap_notMem hq
  have hQ' : Q.side (S.map (S.invMap q)) = 0 := by rwa [S.map_invMap hq]
  set P := fun y => (L.side y, Q.side (S.map y))
  have hsurj := h _ hx hL hQ'
  have hP : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) P (S.invMap q) :=
    ((L.contMDiffAt_side (L.mem_range_of_side_eq_zero hL)).prodMk_space
      (contMDiffAt_side_map Q ⟨hx, Q.mem_range_of_side_eq_zero hQ'⟩)).mdifferentiableAt hn
  have hi := (S.isLocalDiffeomorphAt_invMap hq)
  let e : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have h1 := (e.hasMFDerivAt.comp q (hP.hasMFDerivAt.comp q
    (hi.mdifferentiableAt hn).hasMFDerivAt))
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (Q.side y, L.side (S.invMap y))) q _ :=
    h1.congr_of_eventuallyEq (by
      filter_upwards [(S.symm.isOpen_compl_coreCircle).mem_nhds hq] with y hy
      exact Prod.ext (congrArg Q.side (S.map_invMap hy).symm) rfl)
  rw [h2.mfderiv]
  exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).surjective.comp
    (hsurj.comp (hi.mfderivToContinuousLinearEquiv hn).surjective)

/-- **Good levels.** If each manifold has a sphere that does not separate, and every such sphere
meets thin tubes about its core over two or more points, then squeezed tubes have good levels by
spheres the first of which does not separate. -/
theorem exists_goodLevels
    (hsrc : ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → S.source.carrier,
      IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ)
    (htgt : ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → S.target.carrier,
      IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun y => c (y, 0))ᶜ)
    (h2 : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → S.source.carrier,
      IsOpenEmbedding c → IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c →
      IsPreconnected (range fun y => c (y, 0))ᶜ → ∀ (Z : Finset Circle) (ε : ℝ), 0 < ε →
        (∀ z w, ‖w‖ < ε → (S.tube (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) → 1 < Z.card)
    (h2' : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → S.target.carrier,
      IsOpenEmbedding c → IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c →
      IsPreconnected (range fun y => c (y, 0))ᶜ → ∀ (Z : Finset Circle) (ε : ℝ), 0 < ε →
        (∀ z w, ‖w‖ < ε → (S.dualTube (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) → 1 < Z.card) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (L : (S.squeeze hδ).GoodLevels),
      IsPreconnected (range fun y => L.level.collar (y, 0))ᶜ := by
  obtain ⟨c, hc, hd, hn, Z, ε, hε, hZ, hmin⟩ :=
    exists_least_sphere S.tube_isOpenEmbedding S.tube_isLocalDiffeomorph hsrc
  obtain ⟨c', hc', hd', hn', Z', ε', hε', hZ', hmin'⟩ :=
    exists_least_sphere S.dualTube_isOpenEmbedding S.dualTube_isLocalDiffeomorph htgt
  set δ := min ε ε'
  have hδ : 0 < δ := lt_min hε hε'
  have hcard := h2 c hc hd hn Z ε hε hZ
  have hcard' := h2' c' hc' hd' hn' Z' ε' hε' hZ'
  have ht := fun z w (hw : ‖w‖ < δ) => hZ z w (hw.trans_le (min_le_left _ _))
  have ht' := fun z w (hw : ‖w‖ < δ) => hZ' z w (hw.trans_le (min_le_right _ _))
  set L₀ := SphereLevel.ofThin (f := S.tube) hc hd hcard hδ ht
  set Q := SphereLevel.ofThin (f := S.dualTube) hc' hd' hcard' hδ ht'
  have hLmin : L₀.IsMinimal := SphereLevel.isMinimal_ofThin hc hd hcard hδ ht hn hmin
  have hQmin : Q.IsMinimal := SphereLevel.isMinimal_ofThin hc' hd' hcard' hδ ht' hn' hmin'
  obtain ⟨L, hpts, ⟨Ψ, hΨ⟩, htr⟩ := (S.squeeze hδ).exists_transverse_level L₀ Q
    (SphereLevel.side_ofThin_eq_zero_iff hc hd hcard hδ ht)
    (SphereLevel.side_ofThin_eq_zero_iff hc' hd' hcard' hδ ht')
  have hpre : IsPreconnected (range fun y => L.collar (y, 0))ᶜ := by
    rw [hΨ, ← Ψ.image_compl]
    exact hn.image _ Ψ.continuous.continuousOn
  have hL : L.IsMinimal := ⟨hpre, fun d hd hdd hdn W η hη hW => by
    rw [hpts]
    exact hLmin.2 d hd hdd hdn W η hη hW⟩
  refine ⟨δ, hδ, ⟨L, Q, htr, fun D => (S.squeeze hδ).not_isTrivialArc hQmin htr D, fun D => ?_⟩,
    hpre⟩
  rw [image_trace]
  exact (S.squeeze hδ).symm.not_isTrivialArc (L := Q) (Q := L) hL
    (fun q hq hQ0 hL0 => (S.squeeze hδ).transverse_symm htr hq hQ0 hL0) D

end Gluing

end Canon.SpherePair

end
