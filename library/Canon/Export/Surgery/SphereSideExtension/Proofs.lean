import Canon.Export.Surgery.SphereSideExtension.Statements
import Canon.Bridge.Proofs.Export.Surgery.SideExtension

/-!
# Proof of the extension over sides
-/

open scoped Manifold ContDiff
open Metric Function

noncomputable section

namespace Export

/-- A diffeomorphism carrying a maximal cut system null-homotopic in one closed side to curves
null-homotopic in the other extends over the closed sides.

Route: Hempel's handlebody argument is `Canon.IsSideCollar.exists_extension_sphere` (loop theorem,
discs on the cut curves, extension over the ball left), applied by
`Export.SideExtension.exists_extension`, which orients the surfaces from their collars and turns
null-homotopies into disc maps.  `Export.SideExtension.exists_cutVertex` makes the circles
curves of period one and carries maximality over. -/
theorem exists_extension_sphere_proved
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (C : S × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (C' : S' × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (V V' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hC : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C V)
    (hC' : Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C' V')
    (α : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') {g : ℕ} (γ : Fin g → Circle → S)
    (hγ : Surface.IsMaximalCutSystem (𝓡 2) γ)
    (hnull : ∀ i, ∃ f : C(Circle, closure V), (∀ z, (f z).1 = C (γ i z, 0)) ∧ f.Nullhomotopic)
    (hnull' : ∀ i, ∃ f : C(Circle, closure V'),
      (∀ z, (f z).1 = C' (α (γ i z), 0)) ∧ f.Nullhomotopic) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (ε : ℝ),
      0 < ε ∧ closure V ⊆ Ψ.source ∧ Ψ '' closure V = closure V' ∧
      ∀ p t, |t| < ε → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (α p, t) := by
  obtain ⟨hC₀, hC₁, hV, hVfr, hVside⟩ := hC
  obtain ⟨hC'₀, hC'₁, hV', hV'fr, hV'side⟩ := hC'
  obtain ⟨hγ, hdisj, hconn, hmax⟩ := hγ
  obtain ⟨x, hx⟩ := SideExtension.exists_cutVertex hC₀ hγ hdisj hconn hmax
  refine SideExtension.exists_extension ⟨hC₀, hC₁, hVside, hV, hVfr⟩
    ⟨hC'₀, hC'₁, hV'side, hV', hV'fr⟩ α x (fun i => ?_) fun i => ?_
  · obtain ⟨f, hfx, hf⟩ := hnull i
    exact ⟨f, hf, fun t => by rw [hx]; exact hfx _⟩
  · obtain ⟨f, hfx, hf⟩ := hnull' i
    exact ⟨f, hf, fun t => by rw [hx]; exact hfx _⟩

end Export

end
