import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ArcMove
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleGeneration

/-!
# Generation by the twists about a system and its duals

A class of diffeomorphisms of a connected surface which is closed under composition and inversion
and holds the isotopies, the maps supported off a system of curves that does not separate, and the
twists about the curves of the system and of a dual system, holds every orientation-preserving
diffeomorphism with compact support.

## Main results

* `CobordismLow.mem_of_system_twists`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {o : ManifoldOrientation (𝓡 2) F}
  {G : (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) → Prop}

/-- The diffeomorphisms of a class with the handle twists exhaust the orientation-preserving ones
with compact support: the moves of duals are supplied by `exists_dual_move`. -/
theorem mem_of_system_twists {g : ℕ} {a b : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : IsSystemIn univ a) (hab : ∀ i, (a i).IsTransverse (b i))
    (hab1 : ∀ i, ((a i).range ∩ (b i).range).ncard = 1)
    (hba : ∀ i j, j ≠ i → Disjoint (a j).range (b i).range)
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) (hsymm : ∀ φ, G φ → G φ.symm)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    (hsupp : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ →
      HasCompactSupportIn (⋃ i, (a i).range)ᶜ φ → G φ)
    (htwist : ∀ (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (n : ℤ) (e : ℝ × ℝ → F) (i : Fin g),
      IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = (a i).range ∨ range (fun x ↦ e (x, 0)) = (b i).range) →
      ⇑φ = Band.twist e n → G φ)
    {f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hf : IsOrientationPreserving o o f)
    (hfc : HasCompactSupportIn univ f) : G f := by
  refine mem_of_handle_moves ha hab hab1 hba htrans hsymm hiso hsupp htwist
    (fun i c hct hc1 hc ↦ ?_) hf hfc
  obtain ⟨s, hs, hso, ⟨K, hK, hKs⟩, hsb⟩ := exists_dual_move o a ha.disjoint G hiso hsupp htrans
    (fun n e he hcore ↦ htwist _ n e i he (.inl hcore) rfl) (hab i) (hab1 i) (hba i) hct hc1 hc
  exact ⟨s, hs, hso, ⟨K, hK, subset_univ K, hKs⟩, hsb⟩

end CobordismLow
