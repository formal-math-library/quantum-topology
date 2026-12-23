/-
Isotopy classes of homeomorphisms as path components.
-/
import Canon.Topology.IsotopyClasses
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected

/-!
# Isotopy classes as path components

Let `G` be a group of self-homeomorphisms of a locally compact space, with the compact-open
topology.  An isotopy through `G` is a path in `G`.  So the members of `G` isotopic to the identity
form the path component of the identity, and the group of isotopy classes is the set `π₀(G)`.

* `Checks.IsotopyComponents.isotopicThrough_iff_joined`: isotopies are paths.
* `Checks.IsotopyComponents.coe_isotopicToOne`: the path component of the identity.
* `Checks.IsotopyComponents.exists_equiv_zerothHomotopy`: the isotopy classes are the path
  components.
-/

open Homeomorph

namespace Checks.IsotopyComponents

variable {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)}

/-- The compact-open topology on a group of self-homeomorphisms. -/
local instance compactOpen : TopologicalSpace G :=
  .induced (fun k : G => ((k : X ≃ₜ X) : C(X, X))) inferInstance

variable [LocallyCompactSpace X]

/-- **Isotopies through a group of homeomorphisms are paths in the group.** -/
theorem isotopicThrough_iff_joined {f g : G} : IsotopicThrough G f g ↔ Joined f g := by
  constructor
  · rintro ⟨F⟩
    choose k hk hkF using F.prop
    have hk₀ (t : unitInterval) (h : X ≃ₜ X) (hF : ∀ x, F (t, x) = h x) : k t = h :=
      Homeomorph.ext fun x => (congrArg (fun φ : C(X, X) => φ x) (hkF t)).trans (hF x)
    exact ⟨⟨⟨fun t => ⟨k t, hk t⟩, continuous_induced_rng.2
      (F.toHomotopy.curry.continuous.congr fun t => (hkF t).symm)⟩,
      Subtype.ext (hk₀ 0 f F.apply_zero), Subtype.ext (hk₀ 1 g F.apply_one)⟩⟩
  · rintro ⟨γ⟩
    have hγ : Continuous fun t => ((γ t : X ≃ₜ X) : C(X, X)) :=
      continuous_induced_dom.comp γ.continuous
    refine isotopicThrough_iff.2 ⟨ContinuousMap.uncurry ⟨_, hγ⟩, fun x => ?_, fun x => ?_,
      fun t => ⟨γ t, (γ t).2, fun x => rfl⟩⟩
    · exact congrArg (fun k : G => (k : X ≃ₜ X) x) γ.source
    · exact congrArg (fun k : G => (k : X ≃ₜ X) x) γ.target

/-- The members of the group isotopic to the identity form the path component of the identity. -/
theorem coe_isotopicToOne : (isotopicToOne G : Set G) = pathComponent 1 :=
  Set.ext fun k => (isotopicThrough_iff_joined (f := k) (g := 1)).trans ⟨Joined.symm, Joined.symm⟩

/-- **The isotopy classes are the path components of the group.** -/
theorem exists_equiv_zerothHomotopy :
    ∃ e : G ⧸ isotopicToOne G ≃ ZerothHomotopy G,
      ∀ k : G, e (QuotientGroup.mk k) = ZerothHomotopy.mk k :=
  ⟨Quotient.congrRight fun _ _ => Quotient.eq.symm.trans
    (mk_eq_mk_iff_isotopicThrough.trans isotopicThrough_iff_joined), fun _ => rfl⟩

end Checks.IsotopyComponents
