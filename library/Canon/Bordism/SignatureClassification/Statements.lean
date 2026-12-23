/-
Field theories on the componentwise-signature bordism bicategory are classified by modular
tensor categories with a root of the anomaly in each factor.
-/
import Canon.Bordism.SignatureCircle
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.TensorCat.ModularCat
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Signature field theories of dimension three and modular categories with roots of the anomaly

* `exists_classification_anomalyRootedModularCat`, in the namespace
  `Bordism.ComponentwiseSignatureBordismBicategory`: over an algebraically closed field, the
  symmetric monoidal homomorphisms from the componentwise-signature bordism bicategory to the
  finite semisimple linear categories, up to equivalence, correspond to the modular tensor
  categories with a square root of the anomaly in each factor, up to equivalence, by the
  category of the circle.
-/

open CategoryTheory Bicategory TensorCat

namespace Bordism

namespace ComponentwiseSignatureBordismBicategory

/-- Linear representations of the componentwise-signature bordism bicategory are classified by
modular tensor categories with a square root of the anomaly in each factor.  Over an
algebraically closed field `k` there are a componentwise-signature bordism bicategory and a
symmetric monoidal bicategory of finite semisimple `k`-linear categories with the Deligne
product.  For every such bordism bicategory `B` and every such bicategory `V` of linear
categories, `B` has a balanced pseudomonoid which is the circle with the pair of pants and the
disc, and for every such pseudomonoid `P` there is a map `Φ` from the symmetric monoidal
homomorphisms `Z : B → V` to the pairs of a modular tensor category over `k`, whose unit object
need not be simple, and a choice in each of its factors of a square root of the anomaly, such
that

* the category of `Φ Z` is the category of `Z` on the circle with the braided monoidal structure
  and the twist which `Z` makes of `P`;
* `Z` and `Z'` are equivalent, by a symmetric monoidal pseudonatural equivalence, exactly when
  the pairs `Φ Z` and `Φ Z'` are equivalent: there is a `k`-linear braided monoidal equivalence
  which preserves the twist and carries the roots of the factors to the roots of the matching
  factors;
* every such pair is equivalent to some `Φ Z`.

So `Φ` gives a bijection from the classes of homomorphisms to the classes of pairs.  The zero
category, which has no factor, is a modular tensor category here.

Convention: the passage leaves the construction of Bord^{c,sig} and 2Vect_k to choices (collars, gluings, a Deligne product), which fix each up to equivalence; `ComponentwiseSignatureBordismBicategory` and `DeligneSymMonBicat` carry them for every choice: each is claimed to exist, and the bijection for all.

Catalogue: qt-thm-classification-of-3-dimensional-tqfts-by-modular-tensor-cate
First proved or stated (we believe): Bartlett, Douglas, Schommer-Pries, Vicary (2015), Modular categories as representations of the 3-dimensional bordism 2-category [stated, conditional on two papers of the series that have not appeared]; Lim (2026) [proof, without the presentation theorem]. -/
theorem exists_classification_anomalyRootedModularCat (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty ComponentwiseSignatureBordismBicategory ∧
      Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k) ∧
      ∀ (B : ComponentwiseSignatureBordismBicategory)
        (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k),
        (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
          ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
            ∃ Φ : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat →
                AnomalyRootedModularCat.{0, 0, 0} k,
              (∀ Z, V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
              (∀ Z Z', Z.IsEquivalentTo Z' ↔ (Φ Z).IsEquivalent (Φ Z')) ∧
              ∀ Q : AnomalyRootedModularCat.{0, 0, 0} k, ∃ Z, (Φ Z).IsEquivalent Q :=
  sorry

end ComponentwiseSignatureBordismBicategory

end Bordism
