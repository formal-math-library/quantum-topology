import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

open CategoryTheory MonoidalCategory

noncomputable section

universe v u₁ v₁

variable (K : Type v) [Field K]

/-- Path integral data (candidate TQFT data) `Y` on a monoidal category `B` of bordisms
(`⊗ = ⊔`, unit `∅`) over the field `K`: a `K`-vector space `Y(E)` for every object `E`, with
`Y(∅) ≅ K`; a linear map `Y(M) : K → Y(E)` (a state) for every bordism `M : ∅ → E`; and for all
objects `E`, `F` an isomorphism `Y(E ⊔ F) ≅ Y(E) ⊗_K Y(F)`. This is the data suggested by the path
integral before any functoriality is assumed; no compatibility between the pieces is required.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §2.3,
unnumbered.
Catalogue: qt-def-path-integral-data-y-candidate-tqft-data. -/
structure PathIntegralData (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] where
  /-- The state space `Y(E)` of an object `E`. -/
  space : B → ModuleCat.{v} K
  /-- `Y(∅) = K`: the state space of the empty object is the line `K`. -/
  unitIso : space (𝟙_ B) ≅ 𝟙_ (ModuleCat.{v} K)
  /-- The state `Y(M) : K → Y(E)` of a bordism `M : ∅ → E`. -/
  state : ∀ {E : B}, (𝟙_ B ⟶ E) → (𝟙_ (ModuleCat.{v} K) ⟶ space E)
  /-- The gluing isomorphism `Y(E ⊔ F) ≅ Y(E) ⊗ Y(F)`. -/
  tensorIso : ∀ E F : B, space (E ⊗ F) ≅ space E ⊗ space F
