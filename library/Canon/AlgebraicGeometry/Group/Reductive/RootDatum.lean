import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

open TensorProduct Pointwise

noncomputable section

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The pairing `⟨ , ⟩ : X × Y → ℤ` of a root datum extended to `ℚ ⊗ X × ℚ ⊗ Y → ℚ`,
`⟨a ⊗ x, c ⊗ y⟩ = a c ⟨x, y⟩`; used to say that `ψ^*` and `ψ_*` are transpose to one another.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 1.12.1.
Catalogue: nt-def-isogeny-of-root-data. -/
def rationalPairing (P : RootPairing ι ℤ X Y) : ℚ ⊗[ℤ] X →ₗ[ℚ] Module.Dual ℚ (ℚ ⊗[ℤ] Y) :=
  AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℚ _ (Module.Dual.baseChange ℚ ∘ₗ P.toLinearMap))

/-- The `ℚ`-line `ℚ · α ⊆ X ⊗ ℚ` spanned by the root `α = P.root i`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 1.12.1.
Catalogue: nt-def-isogeny-of-root-data. -/
def rootLine (P : RootPairing ι ℤ X Y) (i : ι) : Submodule ℚ (ℚ ⊗[ℤ] X) :=
  ℚ ∙ ((1 : ℚ) ⊗ₜ[ℤ] P.root i)

variable (X) in
/-- The lattice `X` inside `X ⊗ ℚ`, as the image of `x ↦ 1 ⊗ x`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
def rationalLattice : AddSubgroup (ℚ ⊗[ℤ] X) :=
  (TensorProduct.mk ℤ ℚ X 1).range.toAddSubgroup

/-- The three subsets `X`, `Φ`, `Δ` of `X ⊗ ℚ` attached to a based root datum `(P, b)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
def rationalData (P : RootPairing ι ℤ X Y) (b : P.Base) : Set (Set (ℚ ⊗[ℤ] X)) :=
  {(rationalLattice X : Set (ℚ ⊗[ℤ] X)), Set.range fun i => (1 : ℚ) ⊗ₜ[ℤ] P.root i,
    (fun i => (1 : ℚ) ⊗ₜ[ℤ] P.root i) '' b.support}

variable {ι₁ ι₂ X₁ Y₁ X₂ Y₂ : Type*} [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂]
  [AddCommGroup Y₂]

/-- An isogeny of (based) root data `(X₁, Y₁, Φ₁, Φ₁^∨, Δ₁) → (X₂, Y₂, Φ₂, Φ₂^∨, Δ₂)`: isomorphisms
`ψ^* : X₂ ⊗ ℚ ≅ X₁ ⊗ ℚ` and `ψ_* : Y₁ ⊗ ℚ ≅ Y₂ ⊗ ℚ`, transpose to one another, such that `ψ^*`
maps the lines `ℚ α₂` (`α₂ ∈ Φ₂`) bijectively onto the lines `ℚ α₁` (`α₁ ∈ Φ₁`), simple lines onto
simple lines, and `ψ_*` does the same for coroot lines from `1` to `2`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 1.12.1.
Catalogue: nt-def-isogeny-of-root-data. -/
structure Isogeny (P₁ : RootPairing ι₁ ℤ X₁ Y₁) (b₁ : P₁.Base) (P₂ : RootPairing ι₂ ℤ X₂ Y₂)
    (b₂ : P₂.Base) where
  /-- `ψ^* : X^*(T₂) ⊗ ℚ ≅ X^*(T₁) ⊗ ℚ`. -/
  weightEquiv : ℚ ⊗[ℤ] X₂ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁
  /-- `ψ_* : X_*(T₁) ⊗ ℚ ≅ X_*(T₂) ⊗ ℚ`. -/
  coweightEquiv : ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₂
  /-- `⟨ψ^* x, y⟩₁ = ⟨x, ψ_* y⟩₂`. -/
  pairing_weightEquiv : ∀ x y,
    P₁.rationalPairing (weightEquiv x) y = P₂.rationalPairing x (coweightEquiv y)
  map_rootLines : Submodule.map (weightEquiv : ℚ ⊗[ℤ] X₂ →ₗ[ℚ] ℚ ⊗[ℤ] X₁) '' Set.range P₂.rootLine =
    Set.range P₁.rootLine
  map_simpleRootLines : Submodule.map (weightEquiv : ℚ ⊗[ℤ] X₂ →ₗ[ℚ] ℚ ⊗[ℤ] X₁) ''
    (P₂.rootLine '' b₂.support) = P₁.rootLine '' b₁.support
  map_corootLines : Submodule.map (coweightEquiv : ℚ ⊗[ℤ] Y₁ →ₗ[ℚ] ℚ ⊗[ℤ] Y₂) ''
    Set.range P₁.flip.rootLine = Set.range P₂.flip.rootLine
  map_simpleCorootLines : Submodule.map (coweightEquiv : ℚ ⊗[ℤ] Y₁ →ₗ[ℚ] ℚ ⊗[ℤ] Y₂) ''
    (P₁.flip.rootLine '' b₁.flip.support) = P₂.flip.rootLine '' b₂.flip.support

namespace Isogeny

variable {P₁ : RootPairing ι₁ ℤ X₁ Y₁} {b₁ : P₁.Base} {P₂ : RootPairing ι₂ ℤ X₂ Y₂}
  {b₂ : P₂.Base} (ψ : Isogeny P₁ b₁ P₂ b₂)

/-- A prime `p` is good for `ψ^*` if it divides neither `|X₁ / (X₁ ∩ ψ^* X₂)|` nor
`|ψ^* X₂ / (ψ^* X₂ ∩ X₁)|`, the lattices being compared inside `X^*(T₁) ⊗ ℚ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
def IsGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧
    ¬ p ∣ ((rationalLattice X₂).map ψ.weightEquiv.toLinearMap.toAddMonoidHom).relIndex
      (rationalLattice X₁) ∧
    ¬ p ∣ (rationalLattice X₁).relIndex
      ((rationalLattice X₂).map ψ.weightEquiv.toLinearMap.toAddMonoidHom)

/-- A field `k` has good characteristic for `ψ^*` if `char k = 0` or `char k` is a good prime.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
def IsGoodChar (k : Type*) [Field k] : Prop :=
  ringChar k = 0 ∨ ψ.IsGoodPrime (ringChar k)

/-- `Out_{1,2}`: pairs `(θ, θ^∨)` of automorphisms of `X^*(T₁) ⊗ ℚ` and `X_*(T₁) ⊗ ℚ`, dual to each
other (`⟨θ x, θ^∨ y⟩ = ⟨x, y⟩`), with `θ` stabilising `X₁, Φ₁, Δ₁` and `ψ^*(X₂), ψ^*(Φ₂), ψ^*(Δ₂)`,
and `θ^∨` stabilising `Y₁, Φ₁^∨, Δ₁^∨` and `ψ_*⁻¹(Y₂), ψ_*⁻¹(Φ₂^∨), ψ_*⁻¹(Δ₂^∨)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12.5, unnumbered.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
def outGroup : Subgroup ((ℚ ⊗[ℤ] X₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] X₁) × (ℚ ⊗[ℤ] Y₁ ≃ₗ[ℚ] ℚ ⊗[ℤ] Y₁)) :=
  { carrier := {g | ∀ x y, P₁.rationalPairing (g.1 x) (g.2 y) = P₁.rationalPairing x y}
    one_mem' := fun _ _ => rfl
    mul_mem' := fun {g h} hg hh x y => (hg (h.1 x) (h.2 y)).trans (hh x y)
    inv_mem' := fun {g} hg x y => by
      rw [← hg (g⁻¹.1 x) (g⁻¹.2 y)]
      change P₁.rationalPairing (g.1 (g.1.symm x)) (g.2 (g.2.symm y)) = _
      simp only [LinearEquiv.apply_symm_apply] } ⊓
  (⨅ S ∈ P₁.rationalData b₁ ∪ (ψ.weightEquiv '' ·) '' P₂.rationalData b₂,
    (MulAction.stabilizer _ S).comap (MonoidHom.fst _ _)) ⊓
  (⨅ S ∈ P₁.flip.rationalData b₁.flip ∪ (ψ.coweightEquiv.symm '' ·) '' P₂.flip.rationalData b₂.flip,
    (MulAction.stabilizer _ S).comap (MonoidHom.snd _ _))

end Isogeny

/-- The discriminant `D_G = ∏_{α ∈ Φ} dα ∈ k[𝔱] = Sym_k(X^*(T) ⊗ k)`, `dα = α ⊗ 1` the differential
of the character `α : T → 𝔾_m` (a linear form on `𝔱 = X_*(T) ⊗ k`); the product is over all roots.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, prose (before Lemme 1.10.1).
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
def discriminant (P : RootPairing ι ℤ X Y) [Fintype ι] (k : Type*) [CommRing k] :
    SymmetricAlgebra k (k ⊗[ℤ] X) :=
  ∏ i, SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)

end RootPairing
