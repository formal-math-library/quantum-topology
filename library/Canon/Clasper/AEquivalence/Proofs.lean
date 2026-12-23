/-
The group of string links in a thickened surface modulo `A_k`-equivalence: proof.
-/
import Canon.Clasper.AEquivalence.Statements
import Canon.Bridge.Proofs.Clasper.StringLink.SimpleMoves

/-!
# String links in a thickened surface modulo `A_k`-equivalence: proof

Composition of string links makes the `A_k`-classes a finitely generated nilpotent group.
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Clasper

/-- String links in a thickened surface form, up to `A_k`-equivalence, a finitely generated
nilpotent group under composition.

Route: Habiro derives the group from his calculus of claspers. Here string links are pushed into
tangles in a slab over a planar model of the surface (`Canon.exists_slabModel`), where box moves
take the place of that calculus: their levels, up to the weight `2 * k` from which they are
`A_k`-equivalences (`Canon.SlabMap.rel_of_isCongruent_two_mul`), give the inverse, the nilpotency
and the finite generation (`Canon.SurfaceStringLink.exists_group_of_slabMap_rel`). A box move
becomes surgery on simple admissible trees through maps between hairpin charts and star charts,
after straightening (`Clasper.CylinderLink.isClassGroup_of_models`); a surface not modelled on the
plane is first moved to one that is (`Clasper.isClassGroup_of_planar`). -/
theorem exists_group_stringLink_aEquivalent_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (T : Surface.CompactConnectedOriented I S) {n : ℕ} (x : Fin n → S)
    (hx : Injective x) (hint : ∀ i, x i ∈ I.interior S) (k : ℕ) (hk : 1 ≤ k) :
    ∃ _G : Group (StringLinkAClass T.orientation x k),
      (∀ γ γ' γ'' : StringLink I x, IsComposition γ γ' γ'' →
        StringLinkAClass.mk T.orientation k γ * StringLinkAClass.mk T.orientation k γ' =
          StringLinkAClass.mk T.orientation k γ'') ∧
      (∀ a b : StringLinkAClass T.orientation x k, ∃ γ γ' γ'' : StringLink I x,
        StringLinkAClass.mk T.orientation k γ = a ∧ StringLinkAClass.mk T.orientation k γ' = b ∧
          IsComposition γ γ' γ'') ∧
      Group.IsNilpotent (StringLinkAClass T.orientation x k) ∧
      Group.FG (StringLinkAClass T.orientation x k) := by
  obtain ⟨μ, hm⟩ := ModelBridge.exists_backModel_isCarrying
  exact isClassGroup_of_planar T x hint fun e o hor hx' =>
    ⟨Link.MoveEquivalent (Link.IsAMove o k),
      fun _ _ => Link.aEquivalent_mapDiffeomorph_iff _ _ hor hor.diffeomorph_symm,
      CylinderLink.isClassGroup_of_models _ hm ModelBridge.backModel_axis ModelBridge.forthModel e
        hor hx' hx (Link.isSurgeryMove_isAMove o k) k fun l γ γ' hl ⟨G, γ₁, hadm, _, h⟩ =>
          .rel _ _ (.inl (Link.IsAMove.of_le hk hl ⟨G, γ₁, hadm, h⟩))⟩

end Clasper
