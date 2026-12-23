/-
Proof that diffeomorphisms of the boundary extend over one-handlebodies.
-/
import Canon.HandleCalculus.OneHandlebody.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Main.Handlebody
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly

/-!
# Proof of the extension theorem for 1-handlebodies

* `HandleCalculus.exists_diffeomorph_extending_boundary_proved`
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Diffeomorphisms extend over 4-dimensional 1-handlebodies**, proved.

Route: `Gamma4.markingEquiv_refl` gives Cerf's `Γ₄ = 0`, by a valuation of balls in space through
horizontal cuts in place of Cerf's proof; `IsRound.extends_of_criterion` is the case without
handles; `HandleStep.extends_of_transitive` and `exists_replacement` replace the sphere theorem of
Laudenbach and the generators of the mapping class group of connected sums of copies of `S² × S¹`
by innermost-disc surgery of spheres and an induction on the handles. -/
theorem exists_diffeomorph_extending_boundary_proved (k : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] (hW : IsOneHandlebody k W)
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (j : M → W)
    (hj : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡∂ 4) ∞ j)
    (hrange : Set.range j = (𝓡∂ 4).boundary W) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, ∀ x, Φ (j x) = j (φ x) :=
  exists_diffeomorph_extending_boundary_of_criterion
    (fun _ hk hb => Gamma4.markingEquiv_refl hk hb) hW hj hrange φ

end HandleCalculus
