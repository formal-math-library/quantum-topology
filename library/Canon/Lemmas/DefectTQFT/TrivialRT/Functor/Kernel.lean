/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT

/-!
# The state sums as transfer maps between marked ends

The state sums of the bordisms give for every morphism and every numbering of the sheets at the
ends a linear map between the functions on colourings, which composes, is the identity on the
empty object, multiplies under disjoint union and follows renumberings.  These properties are all
that the construction of the trivial theory uses.

## Main definitions

* `DefectTQFT.TransferMaps k`: linear maps for morphisms and markings of the ends;
* `DefectTQFT.IsStateSumTransfer`: they are the state sums and have these properties.
-/

open CategoryTheory

universe u

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

/-- Linear maps between the functions on colourings, one for each morphism and markings of its
ends. -/
abbrev TransferMaps : Type (u + 1) :=
  ∀ (X Y : DefectObj (trivialRTData k)), (X ⟶ Y) → ObjectMarking X.complex →
    ObjectMarking Y.complex →
      ((ObjectColouring X.complex → k) →ₗ[k] (ObjectColouring Y.complex → k))

variable {k}

/-- The maps are the state sums of bordisms, compose, are the identity on the empty object,
multiply under disjoint union and follow renumberings. -/
structure IsStateSumTransfer (K : TransferMaps k) : Prop where
  /-- The map of a bordism is the state sum of each of its decorations. -/
  map_eq : ∀ (X Y : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex)
    (ν : ObjectMarking Y.complex) (W : DefectBordism X Y)
    (d : Decoration W.complex W.inMap W.outMap μ ν), K X Y W.toHom μ ν = d.stateSumMap
  /-- Composites go to composites, whatever the marking in the middle. -/
  map_comp : ∀ (X Y P : DefectObj (trivialRTData k)) (φ : X ⟶ Y) (ψ : Y ⟶ P)
    (μ : ObjectMarking X.complex) (ν : ObjectMarking Y.complex) (π : ObjectMarking P.complex),
    K X P (φ ≫ ψ) μ π = K Y P ψ ν π ∘ₗ K X Y φ μ ν
  /-- The identity of the empty object goes to the identity. -/
  map_id_empty : ∀ m m', ∀ (g : ObjectColouring (DefectObj.empty (trivialRTData k)).complex → k),
    K _ _ (𝟙 (DefectObj.empty (trivialRTData k))) m m' g = g
  /-- Disjoint unions go to products, through pairs of colourings. -/
  map_tensor : ∀ (X Y X' Y' : DefectObj (trivialRTData k)) (φ : X ⟶ Y) (ψ : X' ⟶ Y')
    (μ : ObjectMarking X.complex) (μ' : ObjectMarking X'.complex) (ν : ObjectMarking Y.complex)
    (ν' : ObjectMarking Y'.complex) (ρ : ObjectMarking (X.tensor X').complex)
    (σ : ObjectMarking (Y.tensor Y').complex)
    (e : ObjectColouring X.complex × ObjectColouring X'.complex ≃
      ObjectColouring (X.tensor X').complex)
    (e' : ObjectColouring Y.complex × ObjectColouring Y'.complex ≃
      ObjectColouring (Y.tensor Y').complex),
    (∀ a b c, RestrictsToParts X X' μ μ' ρ a b c ↔ e (a, b) = c) →
    (∀ a b c, RestrictsToParts Y Y' ν ν' σ a b c ↔ e' (a, b) = c) →
    ∀ (g : ObjectColouring X.complex → k) (h : ObjectColouring X'.complex → k)
      (a : ObjectColouring Y.complex) (b : ObjectColouring Y'.complex),
      K _ _ (DefectObj.tensorMor φ ψ) ρ σ (fun c => g (e.symm c).1 * h (e.symm c).2) (e' (a, b)) =
        K X Y φ μ ν g a * K X' Y' ψ μ' ν' h b
  /-- A renumbering carries the map of the identity along it. -/
  map_renameHom : ∀ (X Y : DefectObj (trivialRTData k)) (f : ℕ → ℕ)
    (hf : Set.InjOn f X.complex.vertices) (hY : Y.complex = X.complex.map f)
    (μ : ObjectMarking X.complex) (ν : ObjectMarking Y.complex)
    (b : ObjectColouring X.complex) (b' : ObjectColouring Y.complex), AgreeAlong f μ b ν b' →
    ∀ g, K X Y (DefectObj.renameHom f hf hY) μ ν g b' = K X X (𝟙 X) μ μ g b

end DefectTQFT
