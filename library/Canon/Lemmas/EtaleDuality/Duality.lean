import Canon.Lemmas.EtaleDuality.Engine.GeometricPoint
import Canon.Lemmas.EtaleDuality.Engine.PuncturedLine
import Canon.Lemmas.EtaleDuality.ProjectiveLine
import Canon.Lemmas.EtaleDuality.PurityToLine

/-!
# Duality for projective lines

Let `κ` be a finite field of characteristic `ℓ`. We prove Poincaré duality for the projective lines
over the noetherian schemes over an algebraically closed field in which `ℓ` is invertible: the
direct image of étale sheaves of vector spaces over `κ` has the right adjoint `N ↦ (f^* N)⟦2⟧`.

## Main results

* `EtaleComplex.exists_projectiveLine_duality`: duality for projective lines.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

/-- An open subscheme of a noetherian scheme is noetherian. -/
theorem AlgebraicGeometry.isNoetherian_of_isOpenImmersion {U X : Scheme.{u}} [IsNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] : IsNoetherian U := by
  have := isLocallyNoetherian_of_isOpenImmersion j
  have := QuasiCompact.compactSpace_of_compactSpace j
  exact {}

/-- A projective line over a noetherian scheme is noetherian. -/
theorem ComparisonTheorems.GeometricCanonicalBasis.ProjectiveLine.isNoetherian {P S : Scheme.{u}}
    [IsNoetherian S] {f : P ⟶ S} (L : ProjectiveLine f) : IsNoetherian P := by
  have := L.isProper
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- **Duality for projective lines**: let `f : P ⟶ S` be a projective line over a noetherian scheme
over an algebraically closed field in which `ℓ` is invertible, and `K` a complex of étale sheaves on
`P`. There is a morphism `η` from `K` to the shift of `f^* f_* K`, by which the morphisms
`f_* K ⟶ N` are the morphisms `K ⟶ (f^* N)⟦2⟧`, for all complexes `N` on `S`. -/
theorem exists_projectiveLine_duality {P S : Scheme.{u}} [IsNoetherian S] (s : S ⟶ Spec (.of k))
    {f : P ⟶ S} (L : ProjectiveLine f) (K : EtaleComplex κ P) :
    ∃ η : K ⟶ ((pull κ f).obj ((push κ f).obj K))⟦(2 : ℤ)⟧, ∀ N, Function.Bijective
      fun g : (push κ f).obj K ⟶ N ↦ η ≫ ((pull κ f).map g)⟦(2 : ℤ)⟧' := by
  refine exists_unit (fun X ↦ IsNoetherian X ∧ Nonempty (X ⟶ Spec (.of k)))
    (fun {_ _ f} L ⟨_, ⟨s⟩⟩ ↦ ⟨L.isNoetherian, ⟨f ≫ s⟩⟩)
    (fun j _ ⟨_, ⟨s⟩⟩ ↦ ⟨isNoetherian_of_isOpenImmersion j, ⟨j ≫ s⟩⟩)
    (fun {_ _ _ f _ _} L sq ⟨_, ⟨s⟩⟩ K ↦ ?_) (fun ⟨_, ⟨s⟩⟩ K ↦ isIso_unit_line hℓ s K)
    (fun L ⟨_, ⟨s⟩⟩ ↦ exists_isDirectSum s L (isIso_unit_line hℓ s) (exists_unitSumLocus hℓ))
    L ⟨‹_›, ⟨s⟩⟩ K
  have := L.isNoetherian
  have := L.smoothOfRelativeDimension
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact isIso_baseChange_smooth hℓ s sq K

end EtaleDuality.EtaleComplex
