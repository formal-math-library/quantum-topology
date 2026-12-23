import Canon.CobordismSingularities.Proofs.Excision.Product.Exchangeable
import Mathlib.Topology.UnitInterval

/-!
# Zones where a family is a product

A zone of a family in a split fibre space is where a function `φ` is less than one: there the
points with one label exchange their components, and the times are in the first piece.  A
smoothing with feet in the family keeps a zone when, where `φ` is small at the foot, the other
component is exactly that of the foot, exchanged points are points of the smoothing and the
projections onto the tangent spaces are blocks, the first one that of the smoothing, the other
that of the family.

## Main definitions

* `CobordismSingularities.Product.IsProductZone`, `IsSymmetry`: the conditions on a family.
* `CobordismSingularities.Product.footPoint g z`: the foot of a point of a smoothing.
* `CobordismSingularities.Product.IsNearSmoothing`, `IsZoneProduct`, `IsEquivariant`: the
  conditions on a smoothing.

## Main results

* `CobordismSingularities.Product.IsZoneProduct.exchange_self`
-/

open Set Filter HigherBord Canon.Bordism
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Product

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {F : Bool → Type}
  [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)] {Λ : Type*}

/-- A zone of a family: where `φ` is less than one the points with one label exchange their
components in a split keeping the form, with the times in the first piece. -/
structure IsProductZone (β : E →L[ℝ] E →L[ℝ] ℝ) (τ : E →L[ℝ] T) (S B : Set (E × V))
    (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a) (φ : E × V → ℝ) (lam : E × V → Λ) : Prop where
  /-- The space is split. -/
  isSplitting : IsSplitting i π
  /-- The form is the sum of forms of the pieces. -/
  form : ∃ βa : ∀ a, F a →L[ℝ] F a →L[ℝ] ℝ, ∀ x y, β x y = ∑ a, βa a (π a x) (π a y)
  /-- The times are in the first piece. -/
  time : ∀ y, τ (i false y) = 0
  /-- The function of the zone is continuous. -/
  continuousOn : ContinuousOn φ B
  /-- The components are exchanged. -/
  exchangeable : IsExchangeable i π S {q ∈ B | φ q < 1} lam

/-- A linear isometry keeping the times, the form and the family. -/
structure IsSymmetry (β : E →L[ℝ] E →L[ℝ] ℝ) (τ : E →L[ℝ] T) (S : Set (E × V)) (L : E ≃L[ℝ] E) :
    Prop where
  /-- The times are kept. -/
  time : ∀ x, τ (L x) = τ x
  /-- The form is kept. -/
  form : ∀ x y, β (L x) (L y) = β x y
  /-- The map does not expand. -/
  norm_le : ‖(L : E →L[ℝ] E)‖ ≤ 1
  /-- Nor does its inverse. -/
  norm_symm_le : ‖(L.symm : E →L[ℝ] E)‖ ≤ 1
  /-- The family is kept. -/
  mem_iff : ∀ e s, (L e, s) ∈ S ↔ (e, s) ∈ S

/-- The foot of a point of a smoothing. -/
def footPoint (g : E × V → E) (z : E × (V × I)) : E × V :=
  (z.1 - g (z.1, z.2.1), z.2.1)

variable (S : Set (E × V)) (g : E × V → E) (Z : Set (E × (V × I)))
  (P : E × (V × I) → E →L[ℝ] E)

/-- A smoothing in the domain of a defect whose points are near their feet, as prescribed by `G`,
with projections injective on the tangent spaces at the feet. -/
structure IsNearSmoothing (W : Set (E × V)) (G : Set ((E × V) × E)) : Prop where
  /-- The points are in the domain of the defect. -/
  mem : ∀ z ∈ Z, (z.1, z.2.1) ∈ W
  /-- The feet are near the points. -/
  near : ∀ z ∈ Z, (footPoint g z, z.1) ∈ G
  /-- The projections are injective on the tangent spaces at the feet. -/
  injOn : ∀ z ∈ Z, InjOn (P z)
    (Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2.1) ∈ S} (footPoint g z).1))

/-- A smoothing keeps a zone: with a foot deep in it, the other component is that of the foot and
the points exchanged with a point of the family of the same label and first component are points of
the smoothing, with that foot and a block projection. -/
structure IsZoneProduct (i : ∀ a, F a →L[ℝ] E) (π : ∀ a, E →L[ℝ] F a) (φ : E × V → ℝ)
    (lam : E × V → Λ) : Prop where
  /-- The other component is that of the foot. -/
  proj_false : ∀ z ∈ Z, φ (footPoint g z) < 1 / 4 → π false (g (z.1, z.2.1)) = 0
  /-- Exchanged points are points of the smoothing, with block projections. -/
  exchange_mem : ∀ z ∈ Z, φ (footPoint g z) < 1 / 4 → ∀ e, (e, z.2.1) ∈ S →
    φ (e, z.2.1) < 1 / 4 → lam (e, z.2.1) = lam (footPoint g z) →
    π true e = π true (footPoint g z).1 →
      (exchange i π true e z.1, z.2) ∈ Z ∧
      footPoint g (exchange i π true e z.1, z.2) = (e, z.2.1) ∧
      (∀ a, P (exchange i π true e z.1, z.2) (i true a) = i true (π true (P z (i true a)))) ∧
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e' | (e', z.2.1) ∈ S} e),
        P (exchange i π true e z.1, z.2) (i false (π false v)) = i false (π false v)

/-- A smoothing with its feet and projections follows a linear change of the fibre space. -/
structure IsEquivariant (L : E ≃L[ℝ] E) : Prop where
  /-- The points follow. -/
  mem : ∀ z ∈ Z, (L z.1, z.2) ∈ Z
  /-- The feet follow. -/
  footPoint_eq : ∀ z ∈ Z, footPoint g (L z.1, z.2) = (L (footPoint g z).1, z.2.1)
  /-- The projections follow. -/
  proj_eq : ∀ z ∈ Z, ∀ v, P (L z.1, z.2) (L v) = L (P z v)

variable {S g Z P}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The point exchanged with its own foot is the point. -/
theorem IsZoneProduct.exchange_self {i : ∀ a, F a →L[ℝ] E} {π : ∀ a, E →L[ℝ] F a}
    {φ : E × V → ℝ} {lam : E × V → Λ} (h : IsZoneProduct S g Z P i π φ lam)
    (hs : IsSplitting i π) {z : E × (V × I)} (hz : z ∈ Z) (hφ : φ (footPoint g z) < 1 / 4) :
    exchange i π true (footPoint g z).1 z.1 = z.1 := by
  have h₀ := hs.sum_eq (g (z.1, z.2.1))
  rw [Fintype.sum_bool, h.proj_false z hz hφ, map_zero, add_zero] at h₀
  simp only [footPoint, exchange, sub_sub_cancel, h₀, sub_add_cancel]

end CobordismSingularities.Product
