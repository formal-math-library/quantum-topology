/-
The product of two identity bimodules is the identity bimodule.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.PairMonoidal
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.IdentityBimodule
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.FurtherTheorems.SymmetricCentre

/-!
# The product of two identity bimodules

For a presentation of the braided category `B` as the product of `A` and `A'`, the functor
`(a, a') ↦ a ⊠ a'` presents the identity bimodule of `B` as the product of those of `A` and `A'`
(`FurtherTheorems.SymmetricCentre.BimoduleProduct.identity`). The comparison
`(a ⊗ b) ⊠ (a' ⊗ b') ≅ (a ⊠ a') ⊗ (b ⊠ b')` is the tensorator of that functor; that it respects the
half-braidings and the tensor products is the compatibility of the functor with the braidings.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CentreMonoidality

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding

variable {k : Type w} [Field k]

/-- The functor of a braided product is a braided functor for the componentwise braiding. -/
@[instance_reducible]
def BraidedProduct.functorBraided {A A' B : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] [Category.{v} A'] [Preadditive A'] [Linear k A']
    [MonoidalCategory A'] [BraidedCategory A'] [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] (S : BraidedProduct k A A' B) : S.functor.Braided where
  braided p q := S.isProdBraided p.1 q.1 p.2 q.2

attribute [local instance] BraidedProduct.functorBraided

variable {A A' B : LinearMonoidalCat.{w, v, u} k} [BraidedCategory A]
  [∀ X : A, PreservesFiniteColimits (tensorLeft X)] [BraidedCategory A']
  [∀ X : A', PreservesFiniteColimits (tensorLeft X)] [BraidedCategory B]
  [∀ X : B, PreservesFiniteColimits (tensorLeft X)]

/-- The functor of a braided product between the carriers of the identity bimodules. -/
def BraidedProduct.carrierFunctor (S : BraidedProduct k A A' B) :
    (CentralBimodule.identity A).carrier.carrier × (CentralBimodule.identity A').carrier.carrier ⥤
      (CentralBimodule.identity B).carrier.carrier :=
  S.functor

instance BraidedProduct.monoidalCarrierFunctor (S : BraidedProduct k A A' B) :
    S.carrierFunctor.Monoidal :=
  S.monoidal

/-- The identity bimodule of a product of braided categories is the product of the identity
bimodules. -/
def BimoduleProduct.identity (S : BraidedProduct k A A' B) :
    BimoduleProduct S S (CentralBimodule.identity A) (CentralBimodule.identity A')
      (CentralBimodule.identity B) where
  functor := S.carrierFunctor
  isDeligneTensorProduct := S.isDeligneTensorProduct
  centralIso := NatIso.ofComponents
    (fun p => (Functor.Monoidal.μIso S.functor (p.1.1, p.2.1) (p.1.2, p.2.2)).symm)
    fun f => (δ_natural S.functor (Prod.mkHom f.1.1 f.2.1) (Prod.mkHom f.1.2 f.2.2)).symm
  centralIso_isMonoidal := by
    refine isMonoidal_of_pair _ ?_ ?_
    · rw [ε_identity, ε_identity, ε_identity]
      change ε S.functor ≫ S.functor.map (λ_ (𝟙_ (A.carrier × A'.carrier))).inv ≫
        δ S.functor (𝟙_ _) (𝟙_ _) = (λ_ (𝟙_ B.carrier)).inv ≫ (ε S.functor ⊗ₘ ε S.functor)
      rw [Functor.Monoidal.map_leftUnitor_inv]
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']
    · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩
      rw [μ_identity, μ_identity, μ_identity]
      exact μ_map_tensorμ_δ S.functor (a, a') (b, b') (c, c') (d, d')
  centralIso_halfBraiding := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ x x'
    refine (congrArg (fun t => δ S.functor (a, a') (b, b') ▷ S.functor.obj (x, x') ≫ t)
      (halfBraiding_identity B _ _ _)).trans
        ((δ_exchange S.functor (a, a') (b, b') (x, x')).trans ?_)
    refine congrArg (fun t => μ S.functor (a ⊗ b, a' ⊗ b') (x, x') ≫ S.functor.map t ≫
      δ S.functor (x, x') (a ⊗ b, a' ⊗ b') ≫ S.functor.obj (x, x') ◁ δ S.functor (a, a') (b, b')) ?_
    exact Prod.ext (halfBraiding_identity A a b x).symm (halfBraiding_identity A' a' b' x').symm

end FurtherTheorems.SymmetricCentre
