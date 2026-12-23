/-
Field theories with values in Cauchy complete linear categories are classified by modular
categories with a root of the anomaly in each factor.
-/
import Canon.Bordism.SignatureCircle
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.FurtherTheorems.CauchyTarget
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Signature field theories with values in `2Vect_k`

* `FurtherTheorems.CauchyTarget.exists_classification`: over an algebraically closed field `k`, the
  symmetric monoidal homomorphisms from the componentwise-signature bordism bicategory to the
  Cauchy complete `k`-linear categories correspond, up to equivalence, to the modular categories
  with a square root of the anomaly in each factor.
-/

open CategoryTheory Bicategory TensorCat Bordism HandleCalculus.CompletedTensor

namespace FurtherTheorems.CauchyTarget

/-- **Signature field theories with values in `2Vect_k`.**  Let `k` be an algebraically closed
field.  There are a componentwise-signature bordism bicategory `B` and a symmetric monoidal
bicategory `V` of Cauchy complete `k`-linear categories, `k`-linear functors and natural
transformations with the Deligne tensor product, the Cauchy completion of the tensor product over
`k`.  For all such `B` and `V` the following holds.

* Every symmetric monoidal homomorphism `Z : B → V` takes values in finite semisimple `k`-linear
  categories.
* The circle is a balanced pseudomonoid `P` of `B`, with the pair of pants and the disc, and it is
  part of a modular object `D`.
* Send `Z` to the modular tensor category with a square root of the anomaly in each factor which is
  associated to it: the category `Z(S¹)` with the structure of the circle, and the scalars by which
  the anomaly on the cylinder acts on the factors.  This is a bijection from the equivalence classes
  of symmetric monoidal homomorphisms `B → V` to the equivalence classes of modular tensor
  categories over `k`, unit not necessarily simple, with a square root of the anomaly in each
  factor: every `Z` has an associated one, every one is associated to some `Z`, and two
  homomorphisms are equivalent exactly when the modular categories with roots associated to them
  are.

Convention: collars, gluings and the tensor product are choices; the claim is made for all of them.

Catalogue: qt-thm-w-part-tqft-2-1-1

See more: bdsv-modular-categories-bordism p.45 -/
theorem exists_classification (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty ComponentwiseSignatureBordismBicategory ∧ Nonempty (CompletedSymMonBicat k) ∧
      ∀ B : ComponentwiseSignatureBordismBicategory,
        (∀ (V : CompletedSymMonBicat k)
          (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
          (a : B.toSymMonBicat.carrier), IsFiniteSemisimpleCategory (value V Z a).carrier k) ∧
        (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
          ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
            ∃ D : ModularObjectData B.toSymMonBicat, IsModularObjectOn P D ∧
              ∀ V : CompletedSymMonBicat k,
                (∀ Z, ∃ Q : AnomalyRootedModularCat.{0, 0, 1} k, IsModularCategoryOf V Z D Q) ∧
                (∀ Q : AnomalyRootedModularCat.{0, 0, 1} k, ∃ Z, IsModularCategoryOf V Z D Q) ∧
                ∀ (Z Z' : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat)
                  (Q Q' : AnomalyRootedModularCat.{0, 0, 1} k),
                  IsModularCategoryOf V Z D Q → IsModularCategoryOf V Z' D Q' →
                    (Z.IsEquivalentTo Z' ↔ Q.IsEquivalent Q') :=
  sorry

end FurtherTheorems.CauchyTarget
