import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Ising
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian
import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

noncomputable section

universe v u

open CategoryTheory CategoryTheory.MonoidalCategory

/-- A *d-number*: a nonzero algebraic integer `α` such that `σ α / α` is a unit of the ring of
algebraic integers for every automorphism `σ` of the field of algebraic numbers.  In other words,
the ideal that `α` generates in that ring is mapped to itself by all of them.  Here `σ` runs over
the automorphisms of `ℂ`; their restrictions are all the automorphisms of the field of algebraic
numbers.  The number `0`, for which the quotients make no sense, is left out.

See more: ostrik-pivotal-fusion-categories p.5
See more: jones-morrison-snyder-index-5 p.35 -/
def IsDNumber (α : ℂ) : Prop :=
  IsIntegral ℤ α ∧ α ≠ 0 ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, IsIntegral ℤ (σ α / α) ∧ IsIntegral ℤ (α / σ α)

def PreModularFunctor.HasGluingFormula {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : PreModularFunctor L) : Prop :=
  ∀ {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LabeledExtendedSurface L}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ), Y.IsGluingVia τ Z.toExtendedSurface e →
      Nonempty (V.space Z ≃ₗ[ℂ] DirectSum (Y.GluingLabelings τ Z e) fun m => V.space ⟨Y, m.1⟩)

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def epsilonPairCreation (e m e' m' : C) [ExactPairing e e'] [ExactPairing m m'] :
    𝟙_ C ⟶ (e ⊗ m) ⊗ (m' ⊗ e') :=
  η_ (e ⊗ m) (m' ⊗ e')

def epsilonPairAnnihilation (e m e' m' : C) [ExactPairing e e'] [ExactPairing m m'] :
    (m' ⊗ e') ⊗ (e ⊗ m) ⟶ 𝟙_ C :=
  ε_ (e ⊗ m) (m' ⊗ e')

variable (C) in
structure AnyonLabelSet [Limits.HasZeroMorphisms C] [Simple (𝟙_ C)] [RightRigidCategory C]
    [Finite (SimpleClass C)] extends LabelSet (SimpleClass C) where
  unit_eq : unit = SimpleClass.unit
  dual_eq : ∀ i, (dual i).1 = dualClass i.1

def IsAbelianAnyon [Limits.HasZeroMorphisms C] (X : C) : Prop :=
  Simple X ∧ ∀ Y : C, Simple Y → Simple (X ⊗ Y)

variable [BraidedCategory C]

def strandBraiding (X : C) :
    (m : ℕ) → ℕ → (tensorList (List.replicate m X) ≅ tensorList (List.replicate m X))
  | 0, _ => Iso.refl _
  | 1, _ => Iso.refl _
  | m + 2, 0 => match m with
    | 0 => β_ X X
    | m + 1 => (α_ X X (tensorList (List.replicate (m + 1) X))).symm ≪≫
        whiskerRightIso (β_ X X) _ ≪≫ α_ X X _
  | m + 2, i + 1 => whiskerLeftIso X (strandBraiding X (m + 1) i)

variable [Preadditive C] [Linear ℂ C]

abbrev conformalBlock (X a : C) (m : ℕ) : Type v := a ⟶ tensorList (List.replicate m X)

def conformalBlockBraid (X a : C) (m : ℕ) (i : Fin (m - 1)) :
    conformalBlock X a m ≃ₗ[ℂ] conformalBlock X a m :=
  Linear.homCongr ℂ (Iso.refl a) (strandBraiding X m i)

def IsConformalBlockRep (X a : C) (m : ℕ)
    (ρ : BraidGroup m →* (conformalBlock X a m ≃ₗ[ℂ] conformalBlock X a m)) : Prop :=
  ∀ i, ρ (BraidGroup.sigma i) = conformalBlockBraid X a m i

def braidImage (X a : C) (m : ℕ) : Subgroup (conformalBlock X a m ≃ₗ[ℂ] conformalBlock X a m) :=
  Subgroup.closure (Set.range (conformalBlockBraid X a m))

def HasPropertyF (X : C) : Prop :=
  ∀ (m : ℕ) (a : C), Simple a → (SetLike.coe (braidImage X a m)).Finite

variable (C) in
def _root_.CategoryTheory.BraidedCategory.HasPropertyF : Prop :=
  ∀ X : C, MonoidalCategory.HasPropertyF X

/-- The states of two qudits in the sparse encoding: `k + k` anyons `X` of total charge `t₂`, each
block of `k` anyons having the total charge `t₁`. -/
def twoQuditSpace (X t₁ t₂ : C) (k : ℕ) : Submodule ℂ (conformalBlock X t₂ (k + k)) :=
  Submodule.span ℂ {φ | ∃ (ψ : t₂ ⟶ t₁ ⊗ t₁) (f g : conformalBlock X t₁ k),
    φ = ψ ≫ (f ⊗ₘ g) ≫ (tensorListAppendIso _ _).inv ≫
      eqToHom (by rw [List.replicate_append_replicate])}

def HasLeakage (X t₁ t₂ : C) (k : ℕ) (i : Fin (k + k - 1)) : Prop :=
  ∃ x ∈ twoQuditSpace X t₁ t₂ k, conformalBlockBraid X t₂ (k + k) i x ∉ twoQuditSpace X t₁ t₂ k

def IsIrreducibleBraidSubspace (X a : C) (m : ℕ) (W : Submodule ℂ (conformalBlock X a m)) :
    Prop :=
  (∀ g ∈ braidImage X a m, ∀ x ∈ W, g x ∈ W) ∧ W ≠ ⊥ ∧ ∀ W' : Submodule ℂ (conformalBlock X a m),
    (∀ g ∈ braidImage X a m, ∀ x ∈ W', g x ∈ W') → W' ≤ W → W' = ⊥ ∨ W' = W

def braidMatrixImage {X a : C} {m : ℕ} {W : Submodule ℂ (conformalBlock X a m)} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ W) : Set (Matrix ι ι ℂ) :=
  {M | ∃ g ∈ braidImage X a m, ∃ h : ∀ x ∈ W, g x ∈ W,
    M = LinearMap.toMatrix b b (g.toLinearMap.restrict h)}

def IsBraidingUniversal (X : C) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∃ W, IsIrreducibleBraidSubspace X (tensorList (List.replicate n X)) n W ∧
      2 ≤ Module.finrank ℂ W) ∧
    ∀ W, IsIrreducibleBraidSubspace X (tensorList (List.replicate n X)) n W →
      ∃ b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W,
        braidMatrixImage b ⊆ SetLike.coe (Matrix.unitaryGroup _ ℂ) ∧
          SetLike.coe (Matrix.specialUnitaryGroup _ ℂ) ⊆ closure (braidMatrixImage b)

end CategoryTheory.MonoidalCategory
