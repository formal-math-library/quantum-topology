import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap

/-!
# Morphisms with iterated adjoints

A 1-morphism of a bisimplicial space is adjointable when it lies in a set of 1-morphisms each of
which is, up to paths, a left adjoint and a right adjoint of members of the set: so all its
iterated adjoints exist. These are the 1-morphisms of the largest part with adjoints.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.IsAdjointable`: the property.
* `IsAdjointable.congr`, `IsAdjointable.map`, `IsAdjointable.of_map`: invariance.
* `IsAdjointable.exists_right`, `IsAdjointable.exists_left`: the adjoints are adjointable.
* `isAdjointable_degenerate`: identity morphisms are adjointable.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

variable (Y) in
/-- The 1-morphism lies in a set of 1-morphisms which, up to paths, are left and right adjoints
of members of the set. -/
def IsAdjointable (f : levelPoint Y 1) : Prop :=
  ∃ S : Set (levelPoint Y 1), f ∈ S ∧ ∀ g ∈ S,
    (∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk g ∧ edgeOf Y ω 2 3 ∈ S) ∧
    ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk g ∧ edgeOf Y ω 1 2 ∈ S

/-- The property only depends on the path component. -/
theorem IsAdjointable.congr {f g : levelPoint Y 1} (e : SSet.π₀.mk f = SSet.π₀.mk g)
    (hf : IsAdjointable Y f) : IsAdjointable Y g := by
  obtain ⟨S, hfS, hS⟩ := hf
  refine ⟨{x | ∃ y ∈ S, SSet.π₀.mk y = SSet.π₀.mk x}, ⟨f, hfS, e⟩, ?_⟩
  rintro x ⟨y, hy, hyx⟩
  obtain ⟨⟨ω, h, h₁, h₂⟩, ⟨ω', h', h₁', h₂'⟩⟩ := hS y hy
  exact ⟨⟨ω, h, h₁.trans hyx, _, h₂, rfl⟩, ⟨ω', h', h₁'.trans hyx, _, h₂', rfl⟩⟩

/-- An adjointable morphism is a left adjoint, with an adjointable right adjoint. -/
theorem IsAdjointable.exists_right {f : levelPoint Y 1} (hf : IsAdjointable Y f) :
    ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk f ∧ IsAdjointable Y (edgeOf Y ω 2 3) := by
  obtain ⟨S, hfS, hS⟩ := hf
  obtain ⟨ω, h, h₁, h₂⟩ := (hS f hfS).1
  exact ⟨ω, h, h₁, S, h₂, hS⟩

/-- An adjointable morphism is a right adjoint, with an adjointable left adjoint. -/
theorem IsAdjointable.exists_left {f : levelPoint Y 1} (hf : IsAdjointable Y f) :
    ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk f ∧ IsAdjointable Y (edgeOf Y ω 1 2) := by
  obtain ⟨S, hfS, hS⟩ := hf
  obtain ⟨ω, h, h₁, h₂⟩ := (hS f hfS).2
  exact ⟨ω, h, h₁, S, h₂, hS⟩

/-- Maps of bisimplicial spaces preserve adjointable morphisms. -/
theorem IsAdjointable.map (φ : Y ⟶ Y') {f : levelPoint Y 1} (hf : IsAdjointable Y f) :
    IsAdjointable Y' (mapPoint φ f) := by
  obtain ⟨S, hfS, hS⟩ := hf
  refine ⟨mapPoint φ '' S, ⟨f, hfS, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have key : ∀ {i j : Fin 5} {ω : levelPoint Y 4}, SSet.π₀.mk (edgeOf Y ω i j) = SSet.π₀.mk g →
      SSet.π₀.mk (edgeOf Y' (mapPoint φ ω) i j) = SSet.π₀.mk (mapPoint φ g) := fun h => by
    rw [π₀_mk_edgeOf_map φ, h, SSet.mapπ₀_mk]
  obtain ⟨⟨ω, h, h₁, h₂⟩, ⟨ω', h', h₁', h₂'⟩⟩ := hS g hg
  exact ⟨⟨_, UnitCounitCell.map φ h, key h₁, _, h₂, (edgeOf_map φ ω 2 3).symm⟩,
    ⟨_, UnitCounitCell.map φ h', key h₁', _, h₂', (edgeOf_map φ ω' 1 2).symm⟩⟩

/-- Levelwise weak equivalences of bisimplicial spaces with Kan levels reflect adjointable
morphisms. -/
theorem IsAdjointable.of_map (φ : Y ⟶ Y') (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b)) {f : levelPoint Y 1}
    (hf : IsAdjointable Y' (mapPoint φ f)) : IsAdjointable Y f := by
  refine ⟨{g | IsAdjointable Y' (mapPoint φ g)}, hf, fun g hg => ?_⟩
  have key : ∀ {a b c d : Fin 5} {ω' : levelPoint Y' 4},
      AdmitsAdjoints.IsAdjunctionCell Y' ω' →
      SSet.π₀.mk (edgeOf Y' ω' a b) = SSet.π₀.mk (mapPoint φ g) →
      IsAdjointable Y' (edgeOf Y' ω' c d) →
      ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
        SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk g ∧
        IsAdjointable Y' (mapPoint φ (edgeOf Y ω c d)) := by
    intro a b c d ω' hω' e he
    obtain ⟨x, hx⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
    obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk] at hx
    have h : ∀ i j, SSet.π₀.mk (edgeOf Y' ω' i j) = SSet.π₀.mk (mapPoint φ (edgeOf Y ω i j)) := by
      intro i j
      have hx' := congrArg (SSet.mapπ₀
        ((Y'.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).app (op ⦋0⦌))) hx
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hx'
      exact hx'.symm.trans (congrArg SSet.π₀.mk (edgeOf_map φ ω i j))
    refine ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ
      (isAdjunctionCell_of_π₀_eq hY' hx.symm hω'),
      (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_, he.congr (h c d)⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (h a b).symm.trans e
  obtain ⟨ω, h, h₁, h₂⟩ := IsAdjointable.exists_right hg
  obtain ⟨ω', h', h₁', h₂'⟩ := IsAdjointable.exists_left hg
  exact ⟨key h h₁ h₂, key h' h₁' h₂'⟩

/-- An edge of a degenerate simplex is the degenerate edge. -/
theorem edgeOf_degenerateSimplex (x : levelPoint Y 0) (i j : Fin 5) :
    edgeOf Y (degenerateSimplex Y 4 x) i j = degenerateSimplex Y 1 x := by
  refine (map_op_map_op (Y := Y) _ _ x).trans ?_
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (Subsingleton.elim _ _)

/-- Identity morphisms are adjointable. -/
theorem isAdjointable_degenerate (x : levelPoint Y 0) :
    IsAdjointable Y (degenerateSimplex Y 1 x) := by
  refine ⟨{degenerateSimplex Y 1 x}, rfl, ?_⟩
  rintro _ rfl
  exact ⟨⟨_, unitCounitCell_degenerateSimplex x, by rw [edgeOf_degenerateSimplex],
      edgeOf_degenerateSimplex x 2 3⟩,
    ⟨_, unitCounitCell_degenerateSimplex x, by rw [edgeOf_degenerateSimplex],
      edgeOf_degenerateSimplex x 1 2⟩⟩

end CobordismLow.DimensionTwo.DualPart
