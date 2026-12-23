import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Statements used to construct the oriented cobordism category

Composition in the cobordism category is gluing along collars. This file records, as propositions,
the statements through which the construction passes: first the inputs from differential topology
(Euclidean neighbourhood retractions, existence of collars, and their uniqueness up to
diffeomorphism), then the existence of gluings and of units for them.
Cobordisms of dimension `n + 1` are modelled on `ℝⁿ × [0, ∞)`.
-/

noncomputable section

open Set Topology
open Manifold ClosedOrientedManifold
open scoped ContDiff Manifold

universe u

local notation "𝓑" d:max =>
  ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)
local notation "ℍ" d:max =>
  ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)

namespace BordismConstruction

variable (n : ℕ)

/-! ### Background from differential topology -/

/-- The half line's point whose coordinate is `|t|`, that is,
whose distance to the wall is `|t|`. -/
def hp (t : ℝ) :
    EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 |t|, by simp⟩

/-- Inverse function theorem for manifolds with boundary. Let a map between manifolds of equal
dimension be smooth on an open set, where it sends boundary points, and only those, to boundary
points. Then it is a local diffeomorphism at each point of the set where its derivative is
injective. -/
def LocalDiffeo : Prop :=
  ∀ (P Q : Type u)
    [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]
    [TopologicalSpace Q] [ChartedSpace (ℍ n) Q] [IsManifold (𝓑 n) ∞ Q]
    (g : P → Q) (V : Set P) (p : P),
    IsOpen V → p ∈ V →
    ContMDiffOn (𝓑 n) (𝓑 n) ∞ g V →
    Function.Injective (mfderiv (𝓑 n) (𝓑 n) g p) →
    (∀ q ∈ V, q ∈ (𝓑 n).boundary P ↔ g q ∈ (𝓑 n).boundary Q) →
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ g p

/-- Each closed manifold maps smoothly into a Euclidean space in such a way that some open
neighbourhood of the image retracts smoothly onto the manifold. -/
def Retract : Prop :=
  ∀ M : ClosedOrientedManifold.{u} n, ∃ (k : ℕ)
      (i : M → EuclideanSpace ℝ (Fin k)) (V : Set (EuclideanSpace ℝ (Fin k)))
      (ρ : V → M),
      ContMDiff (𝓡 n) (𝓡 k) ∞ i ∧ IsOpen V ∧
      ∃ hV : ∀ y, i y ∈ V,
        (∀ y, ρ ⟨i y, hV y⟩ = y) ∧
        ∀ (_pt : M), ∃ ρ' : EuclideanSpace ℝ (Fin k) → M,
          (∀ v : V, ρ' v = ρ v) ∧ ContMDiffOn (𝓡 k) (𝓡 n) ∞ ρ' V

/-! ### Collars of the ends -/

/-- The partial diffeomorphism `κ` is a collar of `e` if it is defined on the whole of
`M × [0, ∞)` and its values on the wall are those of `e`. -/
def IsCollar
    {M : ClosedOrientedManifold.{u} n} {Z : Type u}
    [TopologicalSpace Z] [ChartedSpace (ℍ n) Z] (e : M → Z)
    (κ : PartialDiffeomorph (𝓑 n) (𝓑 n)
      (M × EuclideanHalfSpace 1) Z ∞) : Prop :=
  κ.source = univ ∧ ∀ p, κ (p, 0) = e p

/-- Collars exist and can be made small: every open set containing a nonempty incoming or outgoing
end of a cobordism contains a collar of that end. -/
def Collar1 : Prop :=
  ∀ (Y₀ Y₁ : ClosedOrientedManifold.{u} n) (X : Cobordism Y₀ Y₁) (V : Set X.W), IsOpen V →
    (Nonempty Y₀ → range X.inclIn ⊆ V →
      ∃ κ, IsCollar n X.inclIn κ ∧ κ.target ⊆ V) ∧
    (Nonempty Y₁ → range X.inclOut ⊆ V →
      ∃ κ, IsCollar n X.inclOut κ ∧ κ.target ⊆ V)

/-- Uniqueness of collars: given two collars of the same end and an open set around that end, some
orientation preserving diffeomorphism, equal to the identity off the open set, carries the first
collar to the second close to the wall. -/
def Match : Prop :=
  ∀ (Y : ClosedOrientedManifold.{u} n) (X : Type u)
    [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X] [T2Space X]
    (o : TangentOrientation (𝓑 n) X (n + 1)) (ι : Y → X) κ κ',
    IsCollar n ι κ → IsCollar n ι κ' →
    ∀ V : Set X, IsOpen V → range ι ⊆ V →
    ∃ ψ : Diffeomorph (𝓑 n) (𝓑 n) X X ∞,
      o.IsPreservedBy o ψ ∧ (∀ x ∉ V, ψ x = x) ∧
      ∃ δ > (0 : ℝ), ∀ y s, |s| ≤ δ → ψ (κ (y, hp s)) = κ' (y, hp s)

/-! ### Gluings and units -/

/-- `T` is obtained from `P` and `Q` by gluing, with `l` and `r` as the inclusions of the
pieces. Both maps are smooth closed embeddings with injective derivatives and preserve
orientations; their images together fill `T` and intersect exactly in the shared end, on which the
maps agree; and the remaining ends of the pieces become the ends of `T`. -/
def Glued
    {M₀ M₁ M₂ : ClosedOrientedManifold.{u} n}
    (P : Cobordism M₀ M₁) (Q : Cobordism M₁ M₂) (T : Cobordism M₀ M₂)
    (l : P.W → T.W) (r : Q.W → T.W) : Prop :=
  ContMDiff (𝓑 n) (𝓑 n) ∞ l ∧
  IsClosedEmbedding l ∧
  (∀ p, Function.Injective (mfderiv (𝓑 n) (𝓑 n) l p)) ∧
  ContMDiff (𝓑 n) (𝓑 n) ∞ r ∧
  IsClosedEmbedding r ∧
  (∀ p, Function.Injective (mfderiv (𝓑 n) (𝓑 n) r p)) ∧
  P.orientation.IsPreservedBy T.orientation l ∧
  Q.orientation.IsPreservedBy T.orientation r ∧
  range l ∪ range r = univ ∧
  range l ∩ range r = range (l ∘ P.inclOut) ∧
  l ∘ P.inclOut = r ∘ Q.inclIn ∧
  l ∘ P.inclIn = T.inclIn ∧
  r ∘ Q.inclOut = T.inclOut

/-- When the end along which two cobordisms are glued is nonempty, it has a bicollar in the result:
a copy of `Y₁ × ℝ` whose two halves are collars in the first and in the second piece. -/
def BicollarNE : Prop :=
  ∀ (Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n)
    (X₁ : Cobordism Y₀ Y₁) (X₂ : Cobordism Y₁ Y₂) (X : Cobordism Y₀ Y₂) i₁ i₂,
    Nonempty Y₁ → Glued n X₁ X₂ X i₁ i₂ →
    ∃ (β : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) X.W ∞) (κ₁ κ₂ : _),
      β.source = univ ∧ IsCollar n X₁.inclOut κ₁ ∧ IsCollar n X₂.inclIn κ₂ ∧
      ∀ y s,
        (s ≤ 0 → β (y, s) = i₁ (κ₁ (y, hp s))) ∧
        (0 ≤ s → β (y, s) = i₂ (κ₂ (y, hp s)))

/-- Any two cobordisms that share a middle end can be glued along it. -/
def GlueEx : Prop :=
  ∀ (Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n)
    (X₁ : Cobordism Y₀ Y₁) (X₂ : Cobordism Y₁ Y₂),
    ∃ X : Cobordism Y₀ Y₂, X₁.IsGluing X₂ X

/-- For each closed manifold there is a cobordism from it to itself such that gluing it to any
cobordism, on the left or on the right, gives that cobordism back. -/
def Units : Prop :=
  ∀ Y : ClosedOrientedManifold.{u} n, ∃ E : Cobordism Y Y,
    (∀ Z (X : Cobordism Y Z), E.IsGluing X X) ∧
    ∀ Z (X : Cobordism Z Y), X.IsGluing E X

end BordismConstruction
