import Canon.DGGPR.StateSpace
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.DGGPR.EmptyUnique
import Canon.Lemmas.DGGPR.Parts
import Canon.Lemmas.FurtherTheory.DGGPR.EmptyGluing

/-!
# The values of connected closed cobordisms

A connected closed composite is one of its parts, up to weight. So the values of a connected closed
cobordism are those of its graph.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.exists_diffeomorph`
* `DGGPR.IsClosedValue.eq_or_exists`
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace DGGPR

namespace DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A part that is everything is diffeomorphic to the whole, with its graph. -/
theorem IsPart.exists_diffeomorph
    {X P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier} (h : X.IsPart P j) (hj : range j = univ) :
    ∃ ψ : P.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
      P.toBordismB.orientation.Preserves X.toBordismB.orientation ψ ∧
        P.graph.figure.map ψ = X.graph.figure :=
  ⟨IsLocalDiffeomorph.diffeomorphOfBijective h.isLocalDiffeomorph
    ⟨h.injective, range_eq_univ.1 hj⟩, h.preserves, h.figure.symm.trans (by
      rw [hj, BordismFigure.part_univ])⟩

/-- A connected closed composite is one of its parts, and the other part has no points. -/
theorem IsGluing.exists_diffeomorph {S : DecoratedSurface C} (hS : S = DecoratedSurface.empty)
    {M N X : DecoratedCobordism S S} (h : M.IsGluing N X) [ConnectedSpace X.toBordismB.carrier] :
    (IsEmpty M.toBordismB.carrier ∧
      ∃ ψ : N.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
        N.toBordismB.orientation.Preserves X.toBordismB.orientation ψ ∧
          N.graph.figure.map ψ = X.graph.figure) ∨
    (IsEmpty N.toBordismB.carrier ∧
      ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier,
        M.toBordismB.orientation.Preserves X.toBordismB.orientation ψ ∧
          M.graph.figure.map ψ = X.graph.figure) := by
  subst hS
  obtain ⟨j₁, j₂, h₁, h₂, hc, -⟩ := h.exists_isPart
  rcases isClopen_iff.1 (⟨(isCompact_range h₁.isLocalDiffeomorph.contMDiff.continuous).isClosed,
    h₁.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩ : IsClopen (range j₁)) with
    h0 | h0
  · exact .inl ⟨range_eq_empty_iff.1 h0, h₂.exists_diffeomorph (by rw [hc, h0, compl_empty])⟩
  · exact .inr ⟨range_eq_empty_iff.1 (by rw [hc, h0, compl_univ]), h₁.exists_diffeomorph h0⟩

end DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- **The values of connected closed cobordisms** are those of their graphs, times `δ^n`, and those
of the cobordisms without points are `δ^n`. -/
theorem IsClosedValue.eq_or_exists (hδ : δ ≠ 0)
    {X : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {z : k} (h : IsClosedValue k θ hF Λ t D δ X z) :
    (IsEmpty X.toDecorated.toBordismB.carrier → z = δ ^ X.toDecorated.weight) ∧
      (ConnectedSpace X.toDecorated.toBordismB.carrier →
        ∃ (T : InManifold (BichromeColour C) X.toDecorated.toBordismB.orientation) (V : C) (y : k),
          X.toDecorated.HasClosedGraph T ∧ IsRenormalizedValueAt k θ hF Λ t D δ T V y ∧
            z = δ ^ X.toDecorated.weight * y) := by
  have hE : (DecoratedSurface.empty : DecoratedSurface C).blue = DecoratedSurface.empty :=
    DecoratedSurface.ext_of_isEmpty _ _ rfl
  induction h with
  | empty X h => exact ⟨fun _ => rfl, fun h' => (h.false (Classical.arbitrary _)).elim⟩
  | connected X h T hT V z hz =>
    exact ⟨fun h' => (h'.false (Classical.arbitrary _)).elim, fun _ => ⟨T, V, z, hT, hz, rfl⟩⟩
  | union M N X y z hM hN h ihM ihN =>
    rw [h.weight_eq_add, zpow_add₀ hδ]
    refine ⟨fun hX => ?_, fun hX => ?_⟩
    · obtain ⟨j₁, j₂, -⟩ := id h
      rw [ihM.1 ⟨fun x => hX.false (j₁ x)⟩, ihN.1 ⟨fun x => hX.false (j₂ x)⟩]
    · rcases h.exists_diffeomorph hE with ⟨h0, ψ, hψ, hfig⟩ | ⟨h0, ψ, hψ, hfig⟩
      · obtain ⟨T, V, y', hT, ⟨hR, n, L, Tb, φ, G, κ, x, hp, hr, hx, rfl⟩, rfl⟩ := ihN.2
          (ψ.symm.surjective.connectedSpace ψ.symm.continuous)
        refine ⟨T.mapDiffeomorph ψ hψ, V, _, (congrArg (BordismFigure.map ψ) hT).trans hfig,
          ⟨hR, n, L, Tb, _, G, κ, x, hp.comp_diffeomorph ψ hψ, hr, hx, rfl⟩, ?_⟩
        rw [ihM.1 h0]
        ring
      · obtain ⟨T, V, y', hT, ⟨hR, n, L, Tb, φ, G, κ, x, hp, hr, hx, rfl⟩, rfl⟩ := ihM.2
          (ψ.symm.surjective.connectedSpace ψ.symm.continuous)
        refine ⟨T.mapDiffeomorph ψ hψ, V, _, (congrArg (BordismFigure.map ψ) hT).trans hfig,
          ⟨hR, n, L, Tb, _, G, κ, x, hp.comp_diffeomorph ψ hψ, hr, hx, rfl⟩, ?_⟩
        rw [ihN.1 h0]
        ring

end DGGPR

end
