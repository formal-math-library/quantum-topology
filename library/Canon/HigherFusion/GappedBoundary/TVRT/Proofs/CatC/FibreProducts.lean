/-
Kelly products of a family of categories over the fibres of maps of finite pointed sets.
-/
import Canon.CategoryTheory.Monoidal.Module.Rex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.PushDiagrams
import Canon.Lemmas.CategoryTheory.Abelian.Pi

/-!
# Kelly products over fibres

A family of `m` finitely cocomplete `ℂ`-linear categories has Kelly products over the fibres of the
maps `⟨m⟩ ⟶ ⟨k⟩` of finite pointed sets. Families of objects of these products move along maps of
finite pointed sets by functors that are right exact in the variables over each point.

## Main definitions

* `FurtherProofs.CatC.FibreProducts A`: chosen Kelly products over all fibres.
* `FurtherProofs.CatC.FibreProducts.Fam`: families of objects of the products over the fibres of
  a map.
* `FurtherProofs.CatC.FibreProducts.IsStep`: functors between them over a map.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC

variable {m : SegalGamma}

/-- Kelly products of a family of categories over the fibres of the maps `⟨m⟩ ⟶ ⟨k⟩`. -/
structure FibreProducts (A : Fin m → RexCat.{0, 0, 0} ℂ) where
  /-- The product over a fibre. -/
  prod : ∀ {k : SegalGamma} (_ : m ⟶ k), Fin k → RexCat.{0, 0, 0} ℂ
  /-- The universal functor. -/
  box : ∀ {k : SegalGamma} (r : m ⟶ k) (j : Fin k), (∀ i, A i) ⥤ prod r j
  isKelly : ∀ {k : SegalGamma} (r : m ⟶ k) (j : Fin k),
    IsKelly {i | r.hom.toFun i.succ = j.succ} (box r j)

namespace FibreProducts

variable {A : Fin m → RexCat.{0, 0, 0} ℂ} (K : FibreProducts A)

/-- The families of objects of the products over the fibres of a map. -/
abbrev Fam {k : SegalGamma} (r : m ⟶ k) : Type :=
  ∀ j, K.prod r j

/-- The families of products of objects. -/
abbrev gen {k : SegalGamma} (r : m ⟶ k) : (∀ i, A i) ⥤ K.Fam r :=
  Functor.pi' (K.box r)

/-- The functors over a map that are right exact in the variables over each point and do not depend
on the others. -/
def IsStep {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l) (T : K.Fam r ⥤ K.Fam (r ≫ g)) : Prop :=
  ∀ j, IsMultiRex {i | g.hom.toFun i.succ = j.succ} (T ⋙ Pi.eval _ j)

attribute [local instance] PiAbelian.preadditive

/-- Families of objects form a linear category, pointwise. -/
@[implicit_reducible]
def linear {k : SegalGamma} (r : m ⟶ k) : Linear ℂ (K.Fam r) where
  homModule x y := inferInstanceAs (Module ℂ (∀ i, x i ⟶ y i))
  smul_comp _ _ _ z f g := funext fun i => Linear.smul_comp _ _ _ z (f i) (g i)
  comp_smul _ _ _ f z g := funext fun i => Linear.comp_smul _ _ _ (f i) z (g i)

end FibreProducts

end FurtherProofs.CatC
