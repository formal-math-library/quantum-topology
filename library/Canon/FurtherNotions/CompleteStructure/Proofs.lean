import Canon.Lemmas.CompleteStructure.DevelopingMap
import Canon.FurtherNotions.CompleteStructure.Statements

/-!
# Completeness by the developing map and by orbit spaces: the proof
-/

open Hyperbolic Topology

namespace ComparisonTheorems.Developing

open CompleteStructure

universe u v w

/-- **Thurston's completeness is uniformisation by an orbit space.**

Route: Thurston, §3.5. The universal covering exists by
`CompleteStructure.exists_universalCovering`. That a chart continues analytically along every path,
and that the continuation is a chart followed by an isometry, is
`CompleteStructure.exists_continuation` with `CompleteStructure.eventually_continuation_eq`; the
continuations fit together to one map on the universal covering space by
`existsUnique_isDevelopingMap`. Its uniqueness up to an isometry is
`Hyperbolic.exists_isometry_forall_dev_eq`, and the holonomy is
`CompleteStructure.existsUnique_hol`. That a covering developing map is a homeomorphism is
`CompleteStructure.isCoveringMap_iff_isHomeomorph`, and that it identifies the manifold with the
orbit space of the holonomy group is `CompleteStructure.exists_completeStructure_of_isCoveringMap`.
Departure: the source continues the chart path by path; here the developing map is found first, as a
section of the covering space of the germs of charts over the simply connected covering space, and
then seen to be the continuation along each path. -/
theorem isComplete_iff_orbitSpace_proved {X : Type u} [TopologicalSpace X] [ConnectedSpace X] :
    (∀ H : HyperbolicStructure X,
      (∀ x₀ : X, ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, X)) (e₀ : E),
        IsUniversalCovering p e₀ x₀) ∧
      ∀ {E : Type v} [TopologicalSpace E] (p : C(E, X)) (e₀ : E),
        IsUniversalCovering p e₀ (p e₀) → ∀ φ₀ : ChartAt H (p e₀),
          ∃! D : E → H3, IsDevelopingMap H p e₀ φ₀ D) ∧
    (∀ (H : HyperbolicStructure X) {E : Type v} [TopologicalSpace E] (p : C(E, X)) (e₀ : E)
      (φ₀ : ChartAt H (p e₀)) (D : E → H3), IsDevelopingMap H p e₀ φ₀ D →
        IsLocalHomeomorph D ∧
        (∀ (e : E) (φ : ChartAt H (p e)), ∃ g : H3 ≃ᵢ H3,
          ∀ᶠ e' in 𝓝 e, D e' = g (φ.chart (p e'))) ∧
        (∃! h, IsHolonomy H p D h) ∧
        (∀ (e₁ : E) (φ₁ : ChartAt H (p e₁)) (D₁ : E → H3), IsDevelopingMap H p e₁ φ₁ D₁ →
          ∃ g : H3 ≃ᵢ H3, D₁ = g ∘ D) ∧
        (IsCoveringMap D ↔ IsComplete H) ∧
        (IsCoveringMap D ↔ IsHomeomorph D) ∧
        (IsCoveringMap D ↔ ∃ S : CompleteStructure X, projection S ∘ D = p) ∧
        ∀ S : CompleteStructure X, projection S ∘ D = p → ∀ h, IsHolonomy H p D h →
          h.range = S.Γ) ∧
    ((∃ H : HyperbolicStructure X, IsComplete H) ↔ Nonempty (CompleteStructure X)) ∧
    ∀ {Y : Type w} [TopologicalSpace Y] (S : CompleteStructure Y), ConnectedSpace Y ∧
      ∃ H : HyperbolicStructure Y,
        {φ : OpenPartialHomeomorph Y H3 | ∀ y ∈ φ.source, projection S (φ y) = y} = H.atlas ∧
          IsComplete H := by
  refine ⟨fun H => ⟨fun x₀ => ?_, fun p e₀ hp φ₀ => existsUnique_isDevelopingMap hp φ₀⟩, ?_, ?_,
    fun S => ⟨S.proj_isQuotientCoveringMap.surjective.connectedSpace
      S.proj_isQuotientCoveringMap.continuous, exists_isComplete S⟩⟩
  · obtain ⟨E, _, p, hp, hs, hE⟩ := exists_universalCovering H.exists_mem_atlas
    obtain ⟨e₀, he₀⟩ := hs x₀
    exact ⟨E, inferInstance, ⟨p, hp.continuous⟩, e₀, hp, hE, he₀⟩
  · intro H E _ p e₀ φ₀ D hD
    have := H.t2Space
    obtain ⟨⟨hp, hE, -⟩, hdev, -⟩ := isDevelopingMap_iff.1 hD
    have hs := surjective_of_isCoveringMap hp H.exists_mem_atlas
    obtain ⟨hol, hhol, huniq⟩ := existsUnique_hol hp H.exists_mem_atlas hdev
    refine ⟨hD.isLocalHomeomorph, fun e φ => hdev φ.chart φ.mem_atlas e φ.mem_source,
      ⟨hol, ⟨⟨e₀, φ₀, hD⟩, fun T => funext (hhol T)⟩, fun h hh => huniq h fun T e =>
        congrFun (hh.comp_eq T) e⟩, fun e₁ φ₁ D₁ hD₁ => ?_, hD.isCoveringMap_iff_isComplete,
      isCoveringMap_iff_isHomeomorph, ?_, fun S hS h hh => ?_⟩
    · obtain ⟨g, hg⟩ := exists_isometry_forall_dev_eq hp.isLocalHomeomorph H.exists_mem_atlas hdev
        (isDevelopingMap_iff.1 hD₁).2.1
      exact ⟨g, funext hg⟩
    · refine (isCoveringMap_iff_exists_completeStructure hp hs hhol
        hD.isLocalHomeomorph.continuous).trans (exists_congr fun S => funext_iff.symm)
    · exact (Γ_eq_range_hol hp (fun T e => congrFun (hh.comp_eq T) e)
        hD.isLocalHomeomorph.continuous S (congrFun hS)).symm
  · constructor
    · rintro ⟨H, hH⟩
      obtain ⟨E, _, p, e₀, φ₀, D, hD, hc⟩ := isComplete_iff_exists.1 hH
      have := H.t2Space
      obtain ⟨⟨hp, hE, -⟩, hdev, -⟩ := isDevelopingMap_iff.1 hD
      obtain ⟨hol, hhol, -⟩ := existsUnique_hol hp H.exists_mem_atlas hdev
      obtain ⟨S, -⟩ := exists_completeStructure_of_isCoveringMap hp
        (surjective_of_isCoveringMap hp H.exists_mem_atlas) hhol hc
      exact ⟨S⟩
    · rintro ⟨S⟩
      obtain ⟨H, -, hH⟩ := exists_isComplete S
      exact ⟨H, hH⟩

end ComparisonTheorems.Developing
