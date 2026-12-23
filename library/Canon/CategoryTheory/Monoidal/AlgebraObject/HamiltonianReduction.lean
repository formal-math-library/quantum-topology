/-
Hamiltonian reduction of two algebras along maps out of a third.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Hamiltonian reduction in a monoidal category

Let `φ : R ⟶ B` and `ψ : R ⟶ C` be maps of algebras in a monoidal category, where `C` is to be
thought of as the opposite of the algebra that is tensored with `B`.  The relative tensor
product `B ⊗_R C` is a bimodule over `B` and `C` with the class of the two units, and its
invariants, the maps out of the unit object, multiply through the bimodule endomorphisms that
they determine: `B` in its own order and `C` in the opposite one.  When `R` is the coend algebra of a
braided category and `φ`, `ψ` are quantum moment maps, the algebra of invariants is the quantum
Hamiltonian reduction.

## Main definitions

* `Bimod.restrictRight φ`, `Bimod.restrictLeft ψ`: an algebra as a bimodule, one side
  restricted along a map of algebras.
* `Bimod.relTensor φ ψ`: the bimodule `B ⊗_R C`.
* `Bimod.IsInvariantProduct φ ψ f g h`: `h` is the product of the invariants `f` and `g`.
* `Bimod.IsInvariantAlgebra k 𝔸 φ ψ`: the algebra `𝔸` is the algebra of invariants.
* `Bimod.IsHamiltonianReduction k 𝔸 φ ψ`: the algebra `𝔸` is the Hamiltonian reduction.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Bimod

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {R B C : Mon 𝒞}

/-- An algebra `B` as a bimodule over itself and over `R`, which acts on the right through a
map of algebras to `B`. -/
def restrictRight (φ : R ⟶ B) : Bimod B R where
  X := B.X
  actLeft := μ
  one_actLeft := one_mul B.X
  left_assoc := mul_assoc B.X
  actRight := B.X ◁ φ.hom ≫ μ
  actRight_one := by rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, mul_one]
  right_assoc := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp, Category.assoc,
      mul_assoc_flip, MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
    simp only [← whisker_exchange_assoc]
  middle_assoc := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc, whiskerLeft_comp, Category.assoc,
      associator_naturality_right_assoc]

/-- An algebra `C` as a bimodule over `R`, which acts on the left through a map of algebras to
`C`, and over itself. -/
def restrictLeft (ψ : R ⟶ C) : Bimod R C where
  X := C.X
  actLeft := ψ.hom ▷ C.X ≫ μ
  one_actLeft := by rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, one_mul]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight, Category.assoc,
      mul_assoc, MonoidalCategory.tensorHom_def', comp_whiskerRight]
    simp only [whiskerLeft_comp, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      associator_naturality_left_assoc, whisker_exchange_assoc]
  actRight := μ
  actRight_one := mul_one C.X
  right_assoc := mul_assoc_flip C.X
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]

variable [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The relative tensor product `B ⊗_R C` of two algebras over maps of algebras out of `R`,
as a bimodule over `B` and `C`: the coequalizer of `B ⊗ R ⊗ C ⇉ B ⊗ C`, where `R` acts on
`B` on the right by `b · φ(z)` and on `C` on the left by `ψ(z) · c`. -/
def relTensor (φ : R ⟶ B) (ψ : R ⟶ C) : Bimod B C :=
  (restrictRight φ).tensorBimod (restrictLeft ψ)

/-- The class of the two units in `B ⊗_R C`. -/
def relTensorOne (φ : R ⟶ B) (ψ : R ⟶ C) : 𝟙_ 𝒞 ⟶ (relTensor φ ψ).X :=
  (λ_ (𝟙_ 𝒞)).inv ≫ (η[B.X] ⊗ₘ η[C.X]) ≫ coequalizer.π _ _

/-- The invariant `h` is the product of the invariants `f` and `g`: some endomorphism of the
bimodule `B ⊗_R C` takes the class of the units to `g` and takes `f` to `h`.  For
`f = Σ b ⊗ c` and `g = Σ b' ⊗ c'` this is `h = Σ b b' ⊗ c' c`. -/
def IsInvariantProduct (φ : R ⟶ B) (ψ : R ⟶ C) (f g h : 𝟙_ 𝒞 ⟶ (relTensor φ ψ).X) : Prop :=
  ∃ e : relTensor φ ψ ⟶ relTensor φ ψ, relTensorOne φ ψ ≫ e.hom = g ∧ f ≫ e.hom = h

/-- The `k`-algebra `𝔸` is the algebra of invariants of `B ⊗_R C`: a `k`-linear bijection from
`𝔸` to the maps out of the unit into `B ⊗_R C` turns products into products of invariants. -/
def IsInvariantAlgebra (k : Type*) [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞]
    (𝔸 : Type*) [Semiring 𝔸] [Algebra k 𝔸] (φ : R ⟶ B) (ψ : R ⟶ C) : Prop :=
  ∃ e : 𝔸 ≃ₗ[k] (𝟙_ 𝒞 ⟶ (relTensor φ ψ).X),
    ∀ (a b : 𝔸) (h : 𝟙_ 𝒞 ⟶ (relTensor φ ψ).X),
      IsInvariantProduct φ ψ (e a) (e b) h ↔ h = e (a * b)

/-- The `k`-algebra `𝔸` is the quantum Hamiltonian reduction of `B` along the quantum moment map
`φ` with `C` along the quantum moment map `ψ`, both out of the coend algebra `F` of the braided
category: tensoring over `F` along the two maps and then taking invariants.  So `𝔸` is the
algebra `Hom(𝟙, B ⊗_F C)` with the product `(Σ b ⊗ c) · (Σ b' ⊗ c') = Σ b b' ⊗ c' c`.  Along any two
quantum moment maps there is such an algebra, the opposite of the algebra of endomorphisms of the
bimodule `B ⊗_F C`, and it is the only one up to isomorphism:
`Bimod.isHamiltonianReduction_iff_nonempty_algEquiv_end`.

Convention: `B`, `C` and their moment maps `φ`, `ψ` are general, the source's being `A_{S°}` with `μ` and `End(N)` with `ρ`, or `𝟙` with `ε`; `C` carries the opposite product of `End(N)`, as `F` acts on it from the left; only the algebra is defined, no isomorphism with an `End` is claimed. 

For `A_{S°}` and `End(N)`, with `N` projective over the coefficients, this is the algebra of the
source, which has its product from the endomorphisms of the object `i_{x*} N`: an algebra is the
reduction exactly when it is isomorphic to `End(i_{x*} N)`
(`FactorizationHomology.isHamiltonianReduction_iff_end_inserted`,
`FactorizationHomology.isHamiltonianReduction_iff_end_tensor`; with `ε` for `ρ` it is
`FactorizationHomology.isHamiltonianReduction_iff_end_distinguished`). For some other compact `N`
the isomorphism of the source, as we read it, fails: `FactorizationHomology.not_forall_isHamiltonianReduction`.

See more: bzbj-quantum-character-varieties p.31 ; bzbj-quantum-character-varieties p.5 -/
def IsHamiltonianReduction (k : Type*) [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞]
    [BraidedCategory 𝒞] {F : BraidedCategory.CoendAlgebra 𝒞}
    (𝔸 : Type*) [Semiring 𝔸] [Algebra k 𝔸] (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C) : Prop :=
  F.IsQuantumMomentMap φ.hom ∧ F.IsQuantumMomentMap ψ.hom ∧ IsInvariantAlgebra k 𝔸 φ ψ

end Bimod

end
