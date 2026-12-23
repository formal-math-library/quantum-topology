import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule
import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

universe u v

open CategoryTheory Limits HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

variable (G : Type v) [Group G]

/-- A flat `G`-cofibration of `G`-symmetric spectra: a `G`-map with the left lifting property
against every `G`-map whose underlying map of symmetric spectra is a flat trivial fibration (has
the right lifting property against all flat cofibrations, i.e. HSS's `S`-cofibrations). The
source takes `G` finite; the definition is stated for every group.
See more: Schwede, Symmetric spectra, Chapter III, Definition 6.6.
Catalogue: ht-def-flat-and-projective-g-cofibration-of-g-symmetric-spectra. -/
def flatGCofibrations [toSymmetricSequence.{u}.IsRightAdjoint] :
    MorphismProperty (Action SSet.SymmetricSpectrum.{u} G) :=
  (sCofibrations.{u}.rlp.inverseImage (Action.forget _ G)).llp

/-- A projective `G`-cofibration of `G`-symmetric spectra: a `G`-map with the left lifting
property against every `G`-map whose underlying map is a projective trivial fibration, i.e. a
level trivial fibration (every `fₙ` a Kan fibration and a weak equivalence). The source takes
`G` finite; the definition is stated for every group.
See more: Schwede, Symmetric spectra, Chapter III, Definition 6.6.
Catalogue: ht-def-flat-and-projective-g-cofibration-of-g-symmetric-spectra. -/
def projectiveGCofibrations : MorphismProperty (Action SSet.SymmetricSpectrum.{u} G) :=
  (levelTrivialFibrations.{u}.inverseImage (Action.forget _ G)).llp

end SSet.SymmetricSpectrum

namespace FinInjOmega

/-- An `I`-functor with `Σₘ`-action: a covariant functor `F : I → ℤΣₘ-mod`, a `ℤΣₘ`-module
being an abelian group with a `Σₘ`-action.
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
abbrev IFunctorWithAction (m : ℕ) : Type 1 :=
  FinitePart ⥤ Action AddCommGrpCat.{0} (Equiv.Perm (Fin m))

/-- The block sum `σ + α : m + n ↪ m + k` of `σ ∈ Σₘ` and an injection `α : n ↪ k`,
`σ` on the first `m` letters and `α` shifted by `m` on the rest (`Equiv.Perm.blockSum` when `α`
is a permutation).
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
def blockSumEmb (m : ℕ) {n k : ℕ} (σ : Equiv.Perm (Fin m)) (α : Fin n ↪ Fin k) :
    Fin (m + n) ↪ Fin (m + k) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((σ.toEmbedding.sumMap α).trans finSumFinEquiv.toEmbedding)

/-- The block sum read through `Fin (m + n) ≃ Fin m ⊕ Fin n`.
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
@[simp]
lemma blockSumEmb_apply (m : ℕ) {n k : ℕ} (σ : Equiv.Perm (Fin m)) (α : Fin n ↪ Fin k)
    (i : Fin (m + n)) :
    blockSumEmb m σ α i = finSumFinEquiv (Sum.map σ α (finSumFinEquiv.symm i)) := rfl

/-- The functor `+ : I × Σₘ → I`, `(n, ∗) ↦ m + n`, `(α, σ) ↦ σ + α`, along which `▷ₘ` induces.
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
def blockSumFunctor (m : ℕ) : FinitePart × SingleObj (Equiv.Perm (Fin m)) ⥤ FinitePart where
  obj p := Nat.add m p.1
  map {p q} f :=
    ⟨blockSumEmb m (show Equiv.Perm (Fin m) from f.2) (show Fin p.1 ↪ Fin q.1 from f.1.hom)⟩
  map_id p := InducedCategory.hom_ext <| Function.Embedding.ext fun i => by
    change finSumFinEquiv (Sum.map (⇑(1 : Equiv.Perm (Fin m))) id (finSumFinEquiv.symm i)) = i
    rw [Equiv.Perm.coe_one, Sum.map_id_id]
    exact finSumFinEquiv.apply_symm_apply i
  map_comp {p q r} f g := InducedCategory.hom_ext <| Function.Embedding.ext fun i => by
    change blockSumEmb m ((show Equiv.Perm (Fin m) from g.2) * show Equiv.Perm (Fin m) from f.2)
        ((show Fin p.1 ↪ Fin q.1 from f.1.hom).trans (show Fin q.1 ↪ Fin r.1 from g.1.hom)) i =
      blockSumEmb m g.2 g.1.hom (blockSumEmb m f.2 f.1.hom i)
    have key {a b c : ℕ} (σ τ : Equiv.Perm (Fin m)) (α : Fin a ↪ Fin b) (β : Fin b ↪ Fin c)
        (x : Fin (m + a)) :
        blockSumEmb m (τ * σ) (α.trans β) x = blockSumEmb m τ β (blockSumEmb m σ α x) := by
      simp only [blockSumEmb_apply, Equiv.symm_apply_apply, Sum.map_map]
      rfl
    exact key _ _ _ _ i

/-- The induced `I`-functor `▷ₘ F` of an `I`-functor `F` with `Σₘ`-action: the left Kan
extension of `F` (as a functor on `I × Σₘ`) along `+ : I × Σₘ → I`. It is `0` at `k < m`, and
`ℤΣ_{m+n} ⊗_{Σₘ×Σₙ} F(n)` at `m + n`, with `α_*(τ ⊗ x) = γ(τ + 1) ⊗ ι_*(x)`.
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
noncomputable def inducedIFunctor (m : ℕ) (F : IFunctorWithAction m) : IFunctor :=
  (blockSumFunctor m).leftKanExtension
    (Functor.uncurry.obj (F ⋙ (Action.functorCategoryEquivalence AddCommGrpCat.{0} _).functor))

/-- The unit `F(n) → (▷ₘ F)(m + n)`, `x ↦ 1 ⊗ x`, of the induction.
See more: Schwede, Symmetric spectra, Exercise E.I.55, opening definition (E.I.56).
Catalogue: ht-con-induced-i-functor-m-f-from-an-i-functor-with-m-action. -/
noncomputable def inducedIFunctorUnit (m : ℕ) (F : IFunctorWithAction m) (n : FinitePart) :
    (F.obj n).V ⟶ (inducedIFunctor m F).obj ((blockSumFunctor m).obj (n, SingleObj.star _)) :=
  ((blockSumFunctor m).leftKanExtensionUnit (Functor.uncurry.obj
    (F ⋙ (Action.functorCategoryEquivalence AddCommGrpCat.{0} _).functor))).app
      (n, SingleObj.star _)

end FinInjOmega
