/-
The universal covering of a pointed space is the pointed covering with the universal property.
-/
import Canon.Topology.UniversalCover
import Canon.Lemmas.Covering.SimplyConnectedCover

/-!
# Universal coverings by their universal property

`IsUniversalCovering` asks the total space of a covering to be simply connected. Over a space with
a good theory of coverings (path-connected, locally path-connected, and such that small loops can
be shrunk in the whole space) the universal covering is also singled out by what it does: a
pointed covering space is universal exactly when it maps, in exactly one way, to every pointed
covering space of the base (`Checks.UniversalCovering.isUniversalCovering_iff_existsUnique`).
-/

open scoped Topology

namespace Checks.UniversalCovering

universe u

/-- A pointed covering space of a path-connected and locally path-connected space, in which every
point has a neighbourhood whose loops at the point can be shrunk in the whole space, is universal
exactly when for every covering space `Y` of the base and every point `y₀` of `Y` over the base
point there is exactly one map of covering spaces to `Y` that sends the base point to `y₀`. -/
theorem isUniversalCovering_iff_existsUnique {X E : Type u} [TopologicalSpace X]
    [TopologicalSpace E] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x))
    {p : E → X} (hp : IsCoveringMap p) {e₀ : E} {x₀ : X} (h₀ : p e₀ = x₀) :
    IsUniversalCovering p e₀ x₀ ↔
      ∀ (Y : Type u) [TopologicalSpace Y] (q : Y → X), IsCoveringMap q → ∀ y₀, q y₀ = x₀ →
        ∃! f : C(E, Y), q ∘ f = p ∧ f e₀ = y₀ := by
  constructor
  · rintro ⟨-, hE, -⟩ Y _ q hq y₀ hy₀
    have := hp.locallyPathConnectedSpace
    obtain ⟨f, ⟨hf₀, hf⟩, hu⟩ :=
      hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₀ y₀ (hy₀.trans h₀.symm)
    exact ⟨f, ⟨hf, hf₀⟩, fun g hg => hu g hg.symm⟩
  · intro h
    obtain ⟨Y, _, q, hq, hsurj, hY⟩ :=
      (SemilocallySimplyConnected.of_loops hX).exists_isCoveringMap_simplyConnectedSpace
    have := hq.locallyPathConnectedSpace
    obtain ⟨y₀, hy₀⟩ := hsurj x₀
    obtain ⟨f, ⟨hf, hf₀⟩, -⟩ := h Y q hq y₀ hy₀
    obtain ⟨g, ⟨hg₀, hg⟩, -⟩ :=
      hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ y₀ e₀ (h₀.trans hy₀.symm)
    have hgf : g.comp f = ContinuousMap.id E :=
      (h E p hp e₀ h₀).unique
        ⟨funext fun a => (congrFun hg (f a)).trans (congrFun hf a), (congrArg g hf₀).trans hg₀⟩
        ⟨rfl, rfl⟩
    have hfg : f ∘ g = id :=
      hq.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
        (funext fun a => (congrFun hf (g a)).trans (congrFun hg a)) y₀
        ((congrArg f hg₀).trans hf₀)
    let φ : E ≃ₜ Y :=
      { toFun := f
        invFun := g
        left_inv := fun a => congrArg (fun k : C(E, E) => k a) hgf
        right_inv := congrFun hfg }
    exact ⟨hp, φ.toHomotopyEquiv.simplyConnectedSpace, h₀⟩

end Checks.UniversalCovering
