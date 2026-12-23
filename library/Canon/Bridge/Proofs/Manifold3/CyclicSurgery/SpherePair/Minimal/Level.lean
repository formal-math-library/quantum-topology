import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting

/-!
# Nonseparating spheres that meet a core least often

A sphere level is minimal when it does not separate and no collared sphere that does not separate
meets thin tubes about the core in fewer meridian discs. Such a sphere cannot be moved by a
diffeomorphism to meet the core less often.

## Main definitions

* `Canon.SpherePair.SphereLevel.IsMinimal`

## Main results

* `Canon.SpherePair.SphereLevel.IsMinimal.card_le_of_diffeomorph`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.SpherePair.SphereLevel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : Circle × ℂ → M}

/-- A sphere level that does not separate and has as few points as any collared sphere that does
not separate and meets thin tubes about the core in meridian discs. -/
def IsMinimal (L : SphereLevel f) : Prop :=
  IsPreconnected (range fun y => L.collar (y, 0))ᶜ ∧
    ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c →
      IsPreconnected (range fun y => c (y, 0))ᶜ →
      ∀ (Z : Finset Circle) (ε : ℝ), 0 < ε →
        (∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) →
        L.points.card ≤ Z.card

/-- A diffeomorphism that moves the core to meet a minimal sphere only at some of the points, near
which it is still, keeps all of them. -/
theorem IsMinimal.card_le_of_diffeomorph [T2Space M] {L : SphereLevel f} (hL : L.IsMinimal)
    (hf : Continuous f) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {Z : Finset Circle}
    (hsub : Z ⊆ L.points) (hfix : ∀ z ∈ Z, ∀ᶠ p in 𝓝 (f (z, 0)), Φ p = p)
    (hmiss : ∀ z, Φ (f (z, 0)) ∈ range (fun y => L.collar (y, 0)) → z ∈ Z) :
    L.points.card ≤ Z.card := by
  classical
  set c := Φ.symm ∘ L.collar
  have hc : range (fun y => c (y, 0)) =
      Φ.toHomeomorph.symm '' range fun y => L.collar (y, 0) := by
    rw [← range_comp]; rfl
  have hmem : ∀ p, p ∈ range (fun y => c (y, 0)) ↔ Φ p ∈ range fun y => L.collar (y, 0) :=
    fun p => by rw [hc, Homeomorph.image_symm]; rfl
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z ∈ (univ : Set Circle),
      (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z₀ _ => ?_
    simp only [hmem]
    have hT : Tendsto (fun q : ℂ × Circle => f (q.2, q.1)) (𝓝 (0, z₀)) (𝓝 (f (z₀, 0))) :=
      (hf.comp (by fun_prop)).tendsto _
    have h2 : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), q.2 ∉ (L.points.erase z₀ : Set Circle) :=
      ((L.points.erase z₀).finite_toSet.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (Finset.notMem_erase z₀ L.points)
    by_cases hz : z₀ ∈ Z
    · have hsmall : ∀ᶠ q : ℂ × Circle in 𝓝 (0, z₀), ‖q.1‖ ≤ 1 :=
        continuous_fst.norm.continuousAt.eventually (Iic_mem_nhds (by simp))
      filter_upwards [hT.eventually (hfix z₀ hz), h2, hsmall] with q hq hq2 hq1
      rw [hq, L.tube_mem_middle_iff _ _ hq1]
      refine ⟨fun h => ?_, fun h => hsub h⟩
      rwa [show q.2 = z₀ from by_contra fun hne => hq2 (Finset.mem_erase.2 ⟨hne, h⟩)]
    · filter_upwards [hT.eventually ((L.isClosed_middle.isOpen_compl.preimage
        Φ.continuous).mem_nhds fun h => hz (hmiss z₀ h)), h2] with q hq hq2
      refine iff_of_false hq fun h => ?_
      exact hz ((show q.2 = z₀ from by_contra fun hne =>
        hq2 (Finset.mem_erase.2 ⟨hne, hsub h⟩)) ▸ h)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine hL.2 c (Φ.toHomeomorph.symm.isOpenEmbedding.comp L.collar_isOpenEmbedding)
    (fun q => (L.collar_isLocalDiffeomorph q).comp _ _ (Φ.symm.isLocalDiffeomorph _)) ?_ Z ε hε
    fun z w hw => hball (by rwa [dist_zero_right]) z (mem_univ z)
  rw [hc, ← Φ.toHomeomorph.symm.image_compl]
  exact hL.1.image _ Φ.toHomeomorph.symm.continuous.continuousOn

end Canon.SpherePair.SphereLevel

end
