/-
Circles moved by a diffeotopy.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Circles moved by a diffeotopy

A diffeotopy of a surface that fixes a set carries a family of disjoint circles off the set by an
isotopy of families off the set.

## Main results

* `FarFloer.Signs.isSmoothCircleIsotopy_of_diffeotopy`: the isotopy of the circles.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {A : Set S}

/-- The circles carried by a diffeotopy move by an isotopy. -/
theorem isSmoothCircleIsotopy_of_diffeotopy {γ : Fin n → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hA : ∀ i, Disjoint (range (γ i)) A) (Φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hfix : ∀ s, ∀ x ∈ A, Φ s x = x) :
    IsSmoothCircleIsotopy A γ fun i => Φ 1 ∘ γ i := by
  refine ⟨fun i p => Φ p.1 (γ i p.2),
    fun i => hΦ.comp (contMDiff_fst.prodMk ((hγ i).contMDiff.comp contMDiff_snd)), ?_, rfl,
    fun t _ => ⟨fun i => ⟨(hγ i).diffeomorph_comp (Φ t), ?_⟩, fun i j hij => ?_⟩⟩
  · simp only [h0]
    rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    have he : Φ t (γ i u) = γ i u := (Φ t).injective (hfix t _ hu)
    exact disjoint_left.1 (hA i) (mem_range_self u) (he ▸ hu)
  · change Disjoint (range (⇑(Φ t) ∘ γ i)) (range (⇑(Φ t) ∘ γ j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (Φ t).injective (hd hij)

end FarFloer.Signs

end
