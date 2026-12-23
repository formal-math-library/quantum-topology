import Canon.Bridge.Proofs.BarNatan.DressedTwist
import Canon.Bridge.Proofs.BarNatan.MoveReading

/-!
# Dressed steps that differ in the step alone

When the maps of two steps between the same two codes differ by the twists of where their colours
differ, so do the maps of the two steps dressed with the same relabellings.

## Main results

* `Canon.LinkHomology.DressedStep.eq_colourTwist_of_step`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan

variable {D D' A A' : LinkDiagram}

/-- A colouring is a left colouring when it is one read through a relabelling. -/
theorem isLeftColouring_of_point {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c₁ : MarkedPoint A.toUnorientedDiagram → Bool} (M : D.Relabelling A)
    (hc : D.IsLeftColouring c) (h : ∀ p, c₁ (M.point p) = c p) : A.IsLeftColouring c₁ := by
  have e : c₁ = fun p => c (M.inverse.point p) := funext fun p => by
    have hp : M.point (M.inverse.point p) = p := by
      rcases p with ⟨a, i⟩ | k
      · exact congrArg Sum.inl (Prod.ext (M.crossing.apply_symm_apply a) rfl)
      · exact congrArg Sum.inr (M.circle.apply_symm_apply k)
    rw [← h, hp]
  rw [e]
  exact hc.comp_point M.inverse

namespace DressedStep

/-- Steps whose maps differ by the twists give dressed steps whose maps do. -/
theorem eq_colourTwist_of_step (pre : D.Relabelling A) (post : A'.Relabelling D')
    (step step₂ : MovieStep A A') (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hstep : ∀ (h₁ : (VirtualTangleDiagram.ofLinkDiagram A).IsPlanar)
      (h₂ : (VirtualTangleDiagram.ofLinkDiagram A').IsPlanar) (χ χ₂ : _)
      (c e : MarkedPoint A.toUnorientedDiagram → Bool)
      (c' e' : MarkedPoint A'.toUnorientedDiagram → Bool) (hc : A.IsLeftColouring c)
      (he : A.IsLeftColouring e) (hc' : A'.IsLeftColouring c') (he' : A'.IsLeftColouring e'),
      step.IsFormalStepMap ℤ h₁ h₂ χ → step₂.IsFormalStepMap ℤ h₁ h₂ χ₂ → step.Compat c c' →
      step₂.Compat e e' → (toKobUpToSign ℤ).map χ =
        colourTwist h₁ hc he ≫ (toKobUpToSign ℤ).map χ₂ ≫ colourTwist h₂ hc' he')
    {g g₂ : _} {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' e' : MarkedPoint D'.toUnorientedDiagram → Bool} (hc : D.IsLeftColouring c)
    (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c') (he' : D'.IsLeftColouring e')
    (hg : (DressedStep.mk A A' pre step post).IsKobMap hD hD' g)
    (hg₂ : (DressedStep.mk A A' pre step₂ post).IsKobMap hD hD' g₂)
    (hcc : (DressedStep.mk A A' pre step post).Compat c c')
    (hee : (DressedStep.mk A A' pre step₂ post).Compat e e') :
    g = colourTwist hD hc he ≫ g₂ ≫ colourTwist hD' hc' he' := by
  obtain ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩ := hg
  obtain ⟨_, _, φ₂, χ₂, ψ₂, hφ₂, hχ₂, hψ₂, rfl⟩ := hg₂
  obtain ⟨c₁, c₂, hp, hs, hq⟩ := hcc
  obtain ⟨e₁, e₂, hp', hs', hq'⟩ := hee
  have hc₁ := isLeftColouring_of_point pre hc hp
  have he₁ := isLeftColouring_of_point pre he hp'
  have hc₂ : A'.IsLeftColouring c₂ := by
    have := hc'.comp_point post
    rwa [funext hq] at this
  have he₂ : A'.IsLeftColouring e₂ := by
    have := he'.comp_point post
    rwa [funext hq'] at this
  have k₁ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc.isPieceLabelling he) (hc₁.isPieceLabelling he₁) hφ
    (show (MovieStep.relabel pre).Compat _ _ from fun p => congrArg₂ _ (hp p) (hp' p))
  have k₃ := MovieStep.IsFormalStepMap.toKobUpToSign_map_comp_twistHom
    (hc₂.isPieceLabelling he₂) (hc'.isPieceLabelling he') hψ
    (show (MovieStep.relabel post).Compat _ _ from fun p => congrArg₂ _ (hq p) (hq' p))
  have k₂ := hstep h₁ h₂ χ χ₂ c₁ e₁ c₂ e₂ hc₁ he₁ hc₂ he₂ hχ hχ₂ hs hs'
  have eφ := toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy hφ₂))
  have eψ := toKobUpToSign_map_eq (.inl (hψ.nonempty_homotopy hψ₂))
  simp only [colourTwist, Functor.map_comp, Category.assoc] at k₁ k₂ k₃ ⊢
  rw [eφ, eψ] at *
  rw [k₂]
  simp only [Category.assoc]
  rw [← Category.assoc ((toKobUpToSign ℤ).map φ₂), k₁, Category.assoc, ← k₃]

end DressedStep

end Canon.LinkHomology

end
