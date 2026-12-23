import Canon.Bridge.Proofs.Manifold3.SeifertLinks.EndTori
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.LinearShell
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Core

/-!
# Tubes with linear fibres about the components of a link with Seifert fibred complement

In the tube of each component a fibred torus bounds a smaller tube with the same core, and near
the boundary of that tube the fibres are made linear.

## Main results

* `Manifold3.SeifertFibration.exists_linearTubes`.
-/

noncomputable section

open Set Topology Metric
open Canon
open scoped Function

namespace Manifold3.SeifertFibration

variable {U : Set SphereThree}

/-- The closures of the regions cut off in the tubes are tubes with linear shells. -/
theorem exists_linearTubes (S : SeifertFibration ↥U) {n : ℕ} (f : Fin n → Circle × ℂ → SphereThree)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hd : Pairwise (Disjoint on fun i => range (f i)))
    (hU : U = (⋃ i, range fun w => f i (w, 0))ᶜ) :
    ∃ (g : Fin n → Circle × ℂ → SphereThree) (a b : Fin n → ℤ),
      (∀ i, IsOpenEmbedding (g i)) ∧ Pairwise (Disjoint on fun i => range (g i)) ∧
      (∀ i, (range fun w => g i (w, 0)) = range fun w => f i (w, 0)) ∧
      (∀ i, IsCoprime (a i) (b i)) ∧
      ∀ i, S.HasLinearShell (g i) (a i) (b i) (Ioo (1 / 2) 2) := by
  have hone : ∀ i, ∃ (g : Circle × ℂ → SphereThree) (a b : ℤ), IsOpenEmbedding g ∧
      range g ⊆ range (f i) ∧ (range fun w => g (w, 0)) = (range fun w => f i (w, 0)) ∧
      IsCoprime a b ∧ S.HasLinearShell g a b (Ioo (1 / 2) 2) := by
    intro i
    obtain ⟨e, Ω, he, her, hed, hΩ, hΩc, hKΩ, hΩf, hfr, hside, -⟩ := S.exists_endTori hf hd hU i
    have hsub : f i '' (univ ×ˢ ball 0 1) ⊆ range (f i) := image_subset_range _ _
    have hV : IsCompact (closure Ω) := isClosed_closure.isCompact
    have hint : Ω ⊆ interior (closure Ω) := interior_maximal subset_closure hΩ
    have hfrV : frontier (closure Ω) = range fun x => e (x, 0) := by
      refine Subset.antisymm ((frontier_closure_subset).trans_eq hfr) ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨subset_closure ((hside (x, 0)).2 le_rfl), fun hx => ?_⟩
      obtain ⟨t, ht, hmem⟩ : ∃ t < (0 : ℝ), e (x, t) ∈ closure Ω := by
        have hc : Continuous fun t : ℝ => e (x, t) :=
          he.isOpenEmbedding.continuous.comp (Continuous.prodMk_right x)
        have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), e (x, t) ∈ interior (closure Ω) :=
          nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hx))
        obtain ⟨t, htc, ht⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ⟨t, ht, interior_subset htc⟩
      exact absurd ((hside (x, t)).1 hmem) (not_le.2 ht)
    obtain ⟨g₁, hg₁, hg₁V, hg₁0⟩ := TubeTorus.exists_tube_core (hf i) he.isOpenEmbedding hV
      hΩc.isPreconnected.closure (hΩf.trans hsub) (fun z => hint (hKΩ ⟨z, rfl⟩)) hside hfrV
    have hg₁K : (range fun w => g₁ (w, 0)) = range fun w => f i (w, 0) :=
      congrArg range (funext hg₁0)
    obtain ⟨g₂, a, b, hg₂, hg₂r, hg₂K, -, hab, hg₂s⟩ := S.exists_linearShell hg₁ he
      (hg₁K.symm ▸ hed) (by rw [hg₁V, hfrV]) (by rw [hg₁V]; exact hside)
    refine ⟨g₂, a, b, hg₂, hg₂r.subset.trans ?_, hg₂K.trans hg₁K, hab, hg₂s⟩
    rw [hg₁V]
    exact union_subset (hΩf.trans hsub) (her.trans hsub)
  choose g a b hg hgr hgK hab hgs using hone
  exact ⟨g, a, b, hg, fun i j hij => (hd hij).mono (hgr i) (hgr j), hgK, hab, hgs⟩

end Manifold3.SeifertFibration

end
