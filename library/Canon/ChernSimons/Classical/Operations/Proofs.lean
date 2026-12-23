/-
Proof of naturality and gluing of the exponentiated Chern–Simons action.
-/
import Canon.ChernSimons.Classical.Operations.Proofs.FieldActions
import Canon.ChernSimons.Classical.Operations.Statements
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherNotions.ClassicalLine.Isometry

/-!
# Naturality and gluing of the action: proof

## Main results

* `ChernSimons.chernSimons_action_natural_gluing_of_data`: the lines with their maps, reversals and
  products, and the naturality, gluing, multiplicativity and closed values of the action.
* `ChernSimons.chernSimons_action_natural_gluing_proved`: the same, with the existence of
  universal data.
-/

open Bundle MulOpposite FurtherNotions.ClassicalLine
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- The lines of fields on surfaces with their maps, reversals and products, and the naturality,
gluing, multiplicativity and closed values of the action.

Route: the source quotes the properties of the integral of a cocycle (Freed and Quinn,
Proposition B.1); here naturality is `ChernSimons.isActionOf_natural`, the product
`ChernSimons.isUnionProduct_apply_action` and gluing `ChernSimons.isGluingTrace_apply_action`. Each
line consists of the multiples of a section of modulus one, so a section is fixed by one value, and
a map of lines by its values at split cycles (`ChernSimons.isActionOf_natural`). A
disjoint union gives, by the inverse function theorem at interior and boundary points, a
diffeomorphism of manifolds along which chains and fundamental cycles split uniquely, so products
of sections are sections; the boundary of a cut splits in the same way into three parts. A relative
fundamental chain of the cut manifold goes to one of the manifold, the two copies of a cycle of the
surface cancelling in the image, which gives gluing (`ChernSimons.existsUnique_isGluingTrace`,
`ChernSimons.isGluingTrace_apply_action`); chains of a disjoint union are sums, which gives the
product (`ChernSimons.isUnionProduct_apply_action`). On a closed manifold the value of the cochain
is the pulled back character, whose curvature is the pulled back Chern–Weil form
(`ChernSimons.isHolonomy_of_isActionOf`), and by a homotopy to a constant map along the segment of
connections given by a section it is the integral of the Chern–Simons form
(`ChernSimons.isSectionAction_of_isActionOf`). -/
theorem chernSimons_action_natural_gluing_of_data :
    (∀ S : SurfaceField I G, Module.finrank ℂ (D.line S.surface.orientation S.connection) = 1 ∧
      ∃ u : D.line S.surface.orientation S.connection, IsUnitVector D u) ∧
    (∀ (S' S : SurfaceField I G) (h : S'.Iso S),
      ∃ Ψ, IsPushforwardOf D h Ψ ∧ IsIsometry D Ψ) ∧
    (∀ S : SurfaceField I G,
      (∃ Φ, IsReversal D S Φ ∧ IsIsometry D Φ) ∧
      ∀ (S' : SurfaceField I G) (h : S'.Iso S) Ψ Ψr Φ Φ',
        IsPushforwardOf D h Ψ → IsPushforwardOf D h.reverse Ψr →
        IsReversal D S Φ → IsReversal D S' Φ' → ∀ s, Φ (Ψr s) = Ψ (Φ' s)) ∧
    (∀ (S₁ S₂ S : SurfaceField I G) (h₁ : S₁.Hom S) (h₂ : S₂.Hom S),
      SurfaceField.IsUnion h₁ h₂ →
      (∃ μ, IsUnionProduct D h₁ h₂ μ ∧ Function.Bijective (TensorProduct.lift μ) ∧
        ∀ s₁ s₂, IsUnitVector D s₁ → IsUnitVector D s₂ → IsUnitVector D (μ s₁ s₂)) ∧
      ∀ (S₁' S₂' S' : SurfaceField I G) (h₁' : S₁'.Hom S') (h₂' : S₂'.Hom S'),
        SurfaceField.IsUnion h₁' h₂' →
        ∀ (g : S'.Iso S) (g₁ : S₁'.Iso S₁) (g₂ : S₂'.Iso S₂),
          g.map ∘ h₁'.map = h₁.map ∘ g₁.map → g.map ∘ h₂'.map = h₂.map ∘ g₂.map →
          ∀ μ μ' Ψ Ψ₁ Ψ₂, IsUnionProduct D h₁ h₂ μ → IsUnionProduct D h₁' h₂' μ' →
            IsPushforwardOf D g Ψ → IsPushforwardOf D g₁ Ψ₁ → IsPushforwardOf D g₂ Ψ₂ →
            ∀ s₁ s₂, μ (Ψ₁ s₁) (Ψ₂ s₂) = Ψ (μ' s₁ s₂)) ∧
    (∀ S : SurfaceField I G, IsEmpty S.surface.carrier →
      ∃ e : D.line S.surface.orientation S.connection ≃ₗ[ℂ] ℂ, ∀ s F y, s.1 F y = e s) ∧
    (∀ W : ThreeManifoldField I G,
      ∃ s, IsActionOf D W s ∧ (∀ s', IsActionOf D W s' → s' = s) ∧ IsUnitVector D s ∧
        (IsEmpty W.boundary.surface.carrier → ∃ z : Circle, (∀ F y, s.1 F y = z) ∧
          IsHolonomy D W z ∧
            ((∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
              ∀ p, W.bundle.proj (σ p) = p) → IsSectionAction D W z))) ∧
    (∀ (W' W : ThreeManifoldField I G) (φ : W'.Iso W) Ψ s' s,
      IsPushforwardOf D φ.boundary Ψ → IsActionOf D W' s' → IsActionOf D W s → Ψ s' = s) ∧
    (∀ (W : ThreeManifoldField I G) (S : SurfaceField I G) (C : W.Cut S),
      (∃! Tr, IsGluingTrace D C Tr) ∧
      ∀ Tr s sc, IsGluingTrace D C Tr → IsActionOf D W s → IsActionOf D C.cut sc →
        Tr sc = s) ∧
    (∀ (W₁ W₂ W : ThreeManifoldField I G) (h₁ : W₁.Hom W) (h₂ : W₂.Hom W),
      ThreeManifoldField.IsUnion h₁ h₂ → ∀ μ s₁ s₂ s,
        IsUnionProduct D h₁.boundary h₂.boundary μ → IsActionOf D W₁ s₁ → IsActionOf D W₂ s₂ →
        IsActionOf D W s → μ s₁ s₂ = s) := by
  refine ⟨fun S => ?_, fun S' S h => ?_,
    fun S => ⟨exists_isReversal D S, fun S' h Ψ Ψr Φ Φ' hΨ hΨr hΦ hΦ' =>
      hΦ.natural hΦ' hΨ hΨr⟩,
    fun S₁ S₂ S h₁ h₂ hS => ⟨exists_isUnionProduct D hS,
      fun S₁' S₂' S' h₁' h₂' hS' g g₁ g₂ e₁ e₂ μ μ' Ψ Ψ₁ Ψ₂ hμ hμ' hΨ hΨ₁ hΨ₂ =>
        hμ.natural e₁ e₂ hμ' hΨ hΨ₁ hΨ₂⟩,
    fun S hS => exists_lineEquiv_of_isEmpty D hS,
    fun W => ?_,
    fun W' W φ Ψ s' s => isActionOf_natural,
    fun W S C => ⟨existsUnique_isGluingTrace D C, fun Tr s sc => isGluingTrace_apply_action⟩,
    fun W₁ W₂ W h₁ h₂ hW μ s₁ s₂ s => isUnionProduct_apply_action hW⟩
  · obtain ⟨u, hu, -⟩ := exists_isUnitVector D S
    exact ⟨finrank_hermitianLine D S, u, hu⟩
  · obtain ⟨Ψ, hΨ⟩ := exists_pushforwardIsometry D h
    exact ⟨Ψ.toLinearEquiv.toLinearMap, (hΨ _).2 rfl, IsIsometry.of_norm_eq Ψ.bijective
      fun s F y F' y' => (norm_hermitianLine D (Ψ s) F y).symm.trans
        ((Ψ.norm_map s).trans (norm_hermitianLine D s F' y'))⟩
  · obtain ⟨s, hs, huniq, hunit⟩ := exists_isActionOf D W
    refine ⟨s, hs, huniq, hunit, fun hW => ?_⟩
    obtain ⟨z, hz⟩ := exists_number_of_isActionOf hs
    exact ⟨z, hz, isHolonomy_of_isActionOf hs hz, isSectionAction_of_isActionOf hs hz⟩

end ChernSimons

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- The action is natural, multiplicative and glues, and universal data exist.

Route: universal data exist by `ChernSimons.Universal.nonempty_universalData`. For the universal
connection of Narasimhan and Ramanan, which the source assumes, the frames of `ℓ²` of a faithful
unitary representation pull back every connection
(`ChernSimons.Universal.connectionMaps_frameBundle_nonempty`) and two pull backs are homotopic
(`ChernSimons.Universal.exists_connectionFamily_frameBundle`). Departures: the base is not
finite-dimensional, and the form of the level is not taken from the Chern–Weil isomorphism: on the
frames of each `ℂ^N` de Rham's theorem (`Manifold.PeriodRealisation.exists_closedForm_of_isCompact`)
and a transgression (`ChernSimons.Universal.exists_transgression`) give an invariant form with the
periods of the level, and one form serves all `N` (`ChernSimons.Universal.exists_form_periods`), so
the cochain refinement exists because `ℝ` is divisible. For given data, in place of Proposition B.1
of the source on the integral of a cocycle, naturality is `ChernSimons.isActionOf_natural`, the
product `ChernSimons.isUnionProduct_apply_action` and gluing
`ChernSimons.isGluingTrace_apply_action`
(`ChernSimons.chernSimons_action_natural_gluing_of_data`). Freed's proof for simply connected groups
describes the lines by sections of the bundles and the Wess–Zumino term of a change of section;
neither is used, since over other groups bundles need not have sections. -/
theorem chernSimons_action_natural_gluing_proved (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    let L := fun S : SurfaceField I G => D.line S.surface.orientation S.connection
    (∀ S : SurfaceField I G, Module.finrank ℂ (L S) = 1 ∧ ∃ u : L S, IsUnitVector D u) ∧
    (∀ (S' S : SurfaceField I G) (h : S'.Iso S),
      ∃ Ψ : L S' →ₗ[ℂ] L S, IsPushforwardOf D h Ψ ∧ IsIsometry D Ψ) ∧
    (∀ S : SurfaceField I G,
      (∃ Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S, IsReversal D S Φ ∧ IsIsometry D Φ) ∧
      ∀ (S' : SurfaceField I G) (h : S'.Iso S) (Ψ : L S' →ₗ[ℂ] L S)
          (Ψr : L S'.reverse →ₗ[ℂ] L S.reverse) (Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S)
          (Φ' : L S'.reverse →ₛₗ[starRingEnd ℂ] L S'),
        IsPushforwardOf D h Ψ → IsPushforwardOf D h.reverse Ψr →
        IsReversal D S Φ → IsReversal D S' Φ' → ∀ s : L S'.reverse, Φ (Ψr s) = Ψ (Φ' s)) ∧
    (∀ (S₁ S₂ S : SurfaceField I G) (h₁ : S₁.Hom S) (h₂ : S₂.Hom S),
      SurfaceField.IsUnion h₁ h₂ →
      (∃ μ : L S₁ →ₗ[ℂ] L S₂ →ₗ[ℂ] L S,
        IsUnionProduct D h₁ h₂ μ ∧ Function.Bijective (TensorProduct.lift μ) ∧
        ∀ (s₁ : L S₁) (s₂ : L S₂),
          IsUnitVector D s₁ → IsUnitVector D s₂ → IsUnitVector D (μ s₁ s₂)) ∧
      ∀ (S₁' S₂' S' : SurfaceField I G) (h₁' : S₁'.Hom S') (h₂' : S₂'.Hom S'),
        SurfaceField.IsUnion h₁' h₂' →
        ∀ (g : S'.Iso S) (g₁ : S₁'.Iso S₁) (g₂ : S₂'.Iso S₂),
          g.map ∘ h₁'.map = h₁.map ∘ g₁.map → g.map ∘ h₂'.map = h₂.map ∘ g₂.map →
          ∀ (μ : L S₁ →ₗ[ℂ] L S₂ →ₗ[ℂ] L S) (μ' : L S₁' →ₗ[ℂ] L S₂' →ₗ[ℂ] L S')
            (Ψ : L S' →ₗ[ℂ] L S) (Ψ₁ : L S₁' →ₗ[ℂ] L S₁) (Ψ₂ : L S₂' →ₗ[ℂ] L S₂),
              IsUnionProduct D h₁ h₂ μ → IsUnionProduct D h₁' h₂' μ' →
            IsPushforwardOf D g Ψ → IsPushforwardOf D g₁ Ψ₁ → IsPushforwardOf D g₂ Ψ₂ →
            ∀ (s₁ : L S₁') (s₂ : L S₂'), μ (Ψ₁ s₁) (Ψ₂ s₂) = Ψ (μ' s₁ s₂)) ∧
    (∀ S : SurfaceField I G, IsEmpty S.surface.carrier →
      ∃ e : L S ≃ₗ[ℂ] ℂ, ∀ (s : L S) F y, s.1 F y = e s) ∧
    (∀ W : ThreeManifoldField I G,
      ∃ s : L W.boundary, IsActionOf D W s ∧ (∀ s' : L W.boundary,
        IsActionOf D W s' → s' = s) ∧ IsUnitVector D s ∧
        (IsEmpty W.boundary.surface.carrier → ∃ z : Circle, (∀ F y, s.1 F y = z) ∧
          IsHolonomy D W z ∧
            ((∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
              ∀ p, W.bundle.proj (σ p) = p) → IsSectionAction D W z))) ∧
    (∀ (W' W : ThreeManifoldField I G) (φ : W'.Iso W) (Ψ : L W'.boundary →ₗ[ℂ] L W.boundary)
        (s' : L W'.boundary) (s : L W.boundary),
      IsPushforwardOf D φ.boundary Ψ → IsActionOf D W' s' → IsActionOf D W s → Ψ s' = s) ∧
    (∀ (W : ThreeManifoldField I G) (S : SurfaceField I G) (C : W.Cut S),
      (∃! Tr : L C.cut.boundary →ₗ[ℂ] L W.boundary, IsGluingTrace D C Tr) ∧
      ∀ (Tr : L C.cut.boundary →ₗ[ℂ] L W.boundary) (s : L W.boundary) (sc : L C.cut.boundary),
        IsGluingTrace D C Tr → IsActionOf D W s → IsActionOf D C.cut sc →
        Tr sc = s) ∧
    (∀ (W₁ W₂ W : ThreeManifoldField I G) (h₁ : W₁.Hom W) (h₂ : W₂.Hom W),
      ThreeManifoldField.IsUnion h₁ h₂ →
        ∀ (μ : L W₁.boundary →ₗ[ℂ] L W₂.boundary →ₗ[ℂ] L W.boundary)
          (s₁ : L W₁.boundary) (s₂ : L W₂.boundary) (s : L W.boundary),
        IsUnionProduct D h₁.boundary h₂.boundary μ → IsActionOf D W₁ s₁ → IsActionOf D W₂ s₂ →
        IsActionOf D W s → μ s₁ s₂ = s) :=
  ⟨Universal.nonempty_universalData I hξ lam, chernSimons_action_natural_gluing_of_data⟩

end ChernSimons
