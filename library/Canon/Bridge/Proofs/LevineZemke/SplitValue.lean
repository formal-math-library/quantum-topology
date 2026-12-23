/-
The formal values of a cobordism that splits off a circle without crossings.
-/
import Canon.Bridge.Proofs.LevineZemke.RibbonValue
import Canon.Bridge.Proofs.LevineZemke.SplitPullback

/-!
# Splitting off a circle without crossings and back

Let a cobordism split a circle without crossings off one component of a drawn link.  Its formal
value followed by that of its reverse acts on homology as a multiple of the dot on this component,
and the multiple is not zero.

## Main results

* `TopologicalFour.BallSurfaces.exists_eqOnHomology_signedDot_of_split`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (EqOnHomology formalChains componentAction componentPoint signedDot
  khovanovDifferential)
open ClarkMorrisonWalker (gaussianChain realChain)
open Knot

attribute [local instance] Mat_.linear

namespace TopologicalFour.BallSurfaces

/-- A multiple of a variable acts on chains with real coefficients by that multiple of the dot. -/
private theorem componentAction_smul_X (X : Canon.DrawnDiagram) (i : Fin X.link.numComponents)
    (c : ℤ) (y : Canon.LinkHomology.Chains ℤ X.diagram) :
    componentAction GaussianInt X (c • MvPolynomial.X i) (gaussianChain _ y) =
      gaussianChain _ ((c • signedDot ℤ X (componentPoint X i)) y) := by
  simp only [map_zsmul, Canon.LinkHomology.componentAction_X, LinearMap.smul_apply, signedDot,
    ClarkMorrisonWalker.gaussianChain_pointDot]

variable {Z W : Σ P : Diagram.PD, P.Orientation} {F : Frame Z} {G : Frame W}
  {S : Knot.LinkCobordism F.link G.link}

/-- **A split of a circle without crossings and back is a dot**: the formal values of the cobordism
and of its reverse compose to a multiple of the dot on the component that splits, and the multiple
is not zero. -/
theorem exists_eqOnHomology_signedDot_of_split (hS : S.HasRibbonHeight) (hbot : S.MeetsBottom)
    (hS' : S.reverse.HasRibbonHeight) (hbot' : S.reverse.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1)
    {k : Fin F.n → Fin G.n} (hk : Function.Injective k) {l : Fin G.n} (hkl : ∀ m, k m ≠ l)
    (hfree : ∀ x, (G.drawnDiagram.drawing.strand x).1 ≠ l) {i : Fin F.n}
    (hcon : ∀ m, ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link m a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link (k m) b, (1 : ℝ)) ∈ C)
    (hconl : ∃ C ⊆ S.surface, IsPreconnected C ∧ (∃ a, (F.link i a, (0 : ℝ)) ∈ C) ∧
      ∃ b, (G.link l b, (1 : ℝ)) ∈ C) :
    ∃ (φ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram)
      (φ' : drawnBracket G.drawnDiagram ⟶ drawnBracket F.drawnDiagram) (c : ℤ), c ≠ 0 ∧
      S.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map φ) ∧
      S.reverse.toSlab.IsFormalValue G.toDrawing F.toDrawing ((toKobUpToSign ℤ).map φ') ∧
      EqOnHomology ℤ (formalChains ℤ φ' ∘ₗ formalChains ℤ φ)
        (c • signedDot ℤ F.drawnDiagram (componentPoint F.drawnDiagram i)) := by
  have hP : ∀ {Z W : Σ P : Diagram.PD, P.Orientation} {F : Frame Z} {G : Frame W}
      {S : Knot.LinkCobordism F.link G.link}, S.HasRibbonHeight → IsPulledBack F G S := fun h =>
    isMovieClosed_isPulledBack.of_isotopicB_of_forall_hessian_pos (.refl _)
      fun V ψ h' q hq h0 => (h V ψ h' q hq h0).2
  obtain ⟨g, hl, -, he, φ, φ', σ, hφ, hφ', hq⟩ := hP hS
  obtain ⟨g', hl', -, he', ψ, ψ', σ', hψ, hψ', hr⟩ := hP hS'
  rw [LinkCobordism.reverse_reverse] at hψ'
  obtain ⟨τ, hτ⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq GaussianInt (hψ'.eq hφ)
  obtain ⟨τ', hτ'⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq GaussianInt (hψ.eq hφ')
  have hsmul : ∀ {A B : Canon.DrawnDiagram} (χ : drawnBracket A ⟶ drawnBracket B) (s : ℤˣ),
      khovanovDifferential GaussianInt B.diagram ∘ₗ ((s : ℤ) • formalChains GaussianInt χ) =
        ((s : ℤ) • formalChains GaussianInt χ) ∘ₗ khovanovDifferential GaussianInt A.diagram :=
    fun χ s => by
      rw [LinearMap.comp_smul, LinearMap.smul_comp, khovanovDifferential_comp_formalChains]
  obtain ⟨c, hc, h1⟩ := exists_pullback_one_eq_smul_X hbot hbot' hχ hk hkl hfree hcon hconl hl he
    hl' he' (khovanovDifferential_comp_formalChains φ) (hsmul φ' σ) (ε := σ * τ * τ' * σ')
    (fun q => (EqOnHomology.of_eq (LinearMap.smul_comp _ _ _)).trans (hq q)) fun q => by
    have hF := Canon.LinkHomology.khovanovDifferential_comp_componentAction GaussianInt
      F.drawnDiagram q
    have e₁ := hτ'.comp_left (k := formalChains GaussianInt ψ' ∘ₗ
      componentAction GaussianInt F.drawnDiagram q) (by
        rw [← LinearMap.comp_assoc, khovanovDifferential_comp_formalChains, LinearMap.comp_assoc,
          hF, LinearMap.comp_assoc])
    have e₂ := hτ.comp_right (k := componentAction GaussianInt F.drawnDiagram q ∘ₗ
      ((τ' : ℤ) • formalChains GaussianInt φ')) (by
        rw [← LinearMap.comp_assoc, hF, LinearMap.comp_assoc, hsmul, LinearMap.comp_assoc])
    have e := e₂.symm.trans ((EqOnHomology.of_eq (LinearMap.comp_assoc _ _ _).symm).trans
      (e₁.symm.trans (.of_eq (LinearMap.comp_assoc _ _ _))))
    refine EqOnHomology.trans (.of_eq ?_) ((e.zsmul ((σ * τ * τ' : ℤˣ) : ℤ)).trans
      (EqOnHomology.trans (.of_eq ?_) ((hr q).zsmul ((σ * τ * τ' * σ' : ℤˣ) : ℤ))))
    · rcases Int.units_eq_one_or τ with rfl | rfl <;>
        rcases Int.units_eq_one_or τ' with rfl | rfl <;>
        simp [LinearMap.comp_smul]
    · rcases Int.units_eq_one_or σ' with rfl | rfl <;> simp
  refine ⟨φ, φ', σ * c, mul_ne_zero (Units.ne_zero σ) hc, hφ, hφ', fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := hq 1 (gaussianChain _ y)
    ((ClarkMorrisonWalker.khovanovDifferential_gaussianChain y).trans
      ((congrArg _ hy).trans (map_zero _)))
  have hact := (congrArg (componentAction GaussianInt F.drawnDiagram · (gaussianChain _ y))
    h1).trans (componentAction_smul_X F.drawnDiagram i c y)
  have hround : (σ : ℤ) • formalChains ℤ φ' (formalChains ℤ φ y) -
      (c • signedDot ℤ F.drawnDiagram (componentPoint F.drawnDiagram i)) y ∈
        LinearMap.range (khovanovDifferential ℤ F.drawnDiagram.diagram) := by
    refine ⟨realChain _ u, (ClarkMorrisonWalker.realChain_khovanovDifferential u).symm.trans
      ((congrArg _ hu).trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) ?_
        ((congrArg _ hact).trans (ClarkMorrisonWalker.realChain_gaussianChain _)))))⟩
    rw [map_one, LinearMap.smul_apply, map_zsmul]
    exact congrArg ((σ : ℤ) • ·) ((realChain_formalChains φ' _).trans (congrArg _
      ((realChain_formalChains φ _).trans
        (congrArg _ (ClarkMorrisonWalker.realChain_gaussianChain y)))))
  convert zsmul_mem hround (σ : ℤ) using 1
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [sub_eq_add_neg, add_comm]

end TopologicalFour.BallSurfaces

end
