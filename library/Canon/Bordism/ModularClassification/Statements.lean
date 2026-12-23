/-
Oriented extended field theories of dimension three are classified by anomaly-free modular
tensor categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.FurtherNotions.CirclePseudomonoid
import Canon.TensorCat.ModularCat
import Canon.TensorCat.RibbonEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Oriented extended field theories of dimension three and anomaly-free modular categories

* `BordismB.BordismBicat.exists_classification_anomalyFree_modularCat`: over an algebraically
  closed field, the symmetric monoidal homomorphisms from the oriented bordism bicategory of
  dimensions one, two and three to the finite semisimple linear categories, up to equivalence,
  correspond to the anomaly-free modular tensor categories, up to equivalence, by the category
  of the circle.
-/

open CategoryTheory Bicategory TensorCat

namespace BordismB

namespace BordismBicat

/-- Oriented extended field theories of dimension three are classified by anomaly-free modular
tensor categories.  Let `k` be algebraically closed and let `B` be the oriented bordism
bicategory of dimensions one, two and three.  Finite semisimple `k`-linear categories have a
symmetric monoidal structure given by the Deligne product, and `B` has a balanced pseudomonoid
which is the circle with the pair of pants and the disc.  For every such structure `V`, giving
the symmetric monoidal bicategory `LinCat^ss_k`, and every such pseudomonoid `P` there is a map
`Φ` from the symmetric monoidal homomorphisms `Z : B → LinCat^ss_k` to the modular tensor
categories over `k`, whose unit object need not be simple, such that

* `Φ Z` is anomaly-free, and it is the category of `Z` on the circle with the braided monoidal
  structure and the twist which `Z` makes of `P`;
* `Z` and `Z'` are equivalent, by a symmetric monoidal pseudonatural equivalence, exactly when
  `Φ Z` and `Φ Z'` are equivalent by a `k`-linear braided monoidal equivalence which preserves
  the twist;
* every anomaly-free modular tensor category over `k` is equivalent in this way to some `Φ Z`.

So `Φ` gives a bijection from the classes of homomorphisms to the classes of anomaly-free
modular tensor categories.

Convention: Bord_{3,2,1} is `BordismBicat 1`, whose bordisms carry their collars, and LinCat^ss_k is any `DeligneSymMonBicat k`, the Deligne product and its cells being fixed only up to equivalence: one is claimed to exist, and the bijection holds for each.

Catalogue: qt-thm-classification-of-oriented-3-dimensional-tqfts-by-anomaly-fr
First proved or stated (we believe): Bartlett, Douglas, Schommer-Pries, Vicary (2015), Modular categories as representations of the 3-dimensional bordism 2-category [stated, conditional on a paper of the series that has not appeared]; Lim (2026) [proof, without the presentation theorem]. -/
theorem exists_classification_anomalyFree_modularCat (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k) ∧
      (∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k)
        (P : BalancedPseudomonoid (BordismBicat 1)), FurtherNotions.IsCirclePseudomonoid P →
        ∃ Φ : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat →
            ModularCat.{0, 0, 0} k,
          (∀ Z, IsAnomalyFree k (Φ Z).twist ∧
            V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
          (∀ Z Z', Z.IsEquivalentTo Z' ↔
            IsRibbonEquivalent k (Φ Z).twist (Φ Z').twist) ∧
          ∀ C : ModularCat.{0, 0, 0} k, IsAnomalyFree k C.twist →
            ∃ Z, IsRibbonEquivalent k (Φ Z).twist C.twist :=
  sorry

end BordismBicat

end BordismB
