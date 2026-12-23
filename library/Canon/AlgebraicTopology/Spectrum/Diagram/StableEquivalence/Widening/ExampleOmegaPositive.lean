import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Models.DiagramSpectrumLoopModels

noncomputable section

namespace MatrixGroupSpectrum.OmegaSpectrumExample

open CategoryTheory OnePoint MatrixGroupSpectrum.LoopModels

/-- A continuous map with a two-sided inverse is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

/-- Every level `n > 0` of `S⁰` concentrated in degree `0` is a single point. -/
theorem pointZero_subsingleton {n : ℕ} (hn : 0 < n) : Subsingleton (pointZero.X n) :=
  ⟨fun a b => Subtype.ext ((a.2.resolve_left hn.ne').trans (b.2.resolve_left hn.ne').symm)⟩

/-- Constructed example: `S⁰` concentrated in degree `0` is a positive Ω-spectrum. For `n > 0`
both `Xₙ` and `ΩᵐXₙ₊ₘ` are one point, so every `σ̃ : Xₙ → ΩᵐXₙ₊ₘ` is a weak homotopy
equivalence.
Catalogue: ht-def-spectrum-10. -/
theorem pointZero_adjointStructureMap_isWeakHomotopyEquiv {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (pointZero.adjointStructureMap n m).IsWeakHomotopyEquiv :=
  haveI := pointZero_subsingleton hn
  haveI : Subsingleton (pointZero.X (n + m)) := pointZero_subsingleton (by omega)
  haveI : Subsingleton (SphereLoopSpace m (pointZero.base (n + m))) :=
    ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  isWeakHomotopyEquiv_of_inverse _ ⟨fun _ => pointZero.base n, continuous_const⟩
    (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _

/-- Constructed example: `S⁰` concentrated in degree `0` is not an Ω-spectrum. Its level `0` is
the discrete two-point space and `ΩX₁` is one point, so `σ̃ : X₀ → ΩX₁` is not injective on `π₀`.
Catalogue: ht-def-spectrum-10. -/
theorem pointZero_adjointStructureMap_zero_one_not_isWeakHomotopyEquiv :
    ¬ (pointZero.adjointStructureMap 0 1).IsWeakHomotopyEquiv := by
  intro h
  have : Subsingleton (pointZero.X 1) := pointZero_subsingleton one_pos
  have e := h.1.1
    (a₁ := ZerothHomotopy.mk (⟨true, Or.inl rfl⟩ : pointZero.X 0))
    (a₂ := ZerothHomotopy.mk (pointZero.base 0))
    (congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)))
  obtain ⟨γ⟩ := Quotient.exact e
  have := @PreconnectedSpace.constant unitInterval _ (pointZero.X 0) _
    (discreteTopology_pointZero 0) inferInstance γ.toFun γ.continuous_toFun 0 1
  exact pointZero_true_ne_base (γ.source.symm.trans (this.trans γ.target))

/-- A value of `σ̃`: on `S⁰` concentrated in degree `0`, `σ̃ : X₀ → Ω¹X₁` sends the non-base
point `true` to the constant loop at the base point of `X₁` (for `v ≠ ∞`, `σ(true, v)` lies in
the one-point level `1`).
Catalogue: ht-def-spectrum-10. -/
theorem pointZero_adjointStructureMap_true :
    (pointZero.adjointStructureMap 0 1 ⟨true, Or.inl rfl⟩).1 =
      ContinuousMap.const _ (pointZero.base 1) := by
  have : Subsingleton (pointZero.X 1) := pointZero_subsingleton one_pos
  exact ContinuousMap.ext fun _ => Subsingleton.elim _ _

/-- A value of `Ω¹`: the loop space `Ω¹S¹` of `S¹ = OnePoint ℝ` based at `∞` has two distinct
elements, the identity loop and the constant loop (they differ at `0`).
Catalogue: ht-def-spectrum-10. -/
theorem sphereLoopSpace_one_id_ne_const :
    (⟨ContinuousMap.id _, rfl⟩ : SphereLoopSpace 1 (∞ : OnePoint (Fin 1 → ℝ))) ≠
      ⟨ContinuousMap.const _ ∞, rfl⟩ := fun h =>
  OnePoint.coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun ω : SphereLoopSpace 1 (∞ : OnePoint (Fin 1 → ℝ)) =>
      ω.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)

end MatrixGroupSpectrum.OmegaSpectrumExample
