import Canon.CobordismGeneral.Algebras.Proofs.FamilyExtension
import Canon.CobordismGeneral.Algebras.Proofs.FamilySegalMap
import Canon.CobordismGeneral.Algebras.Proofs.Nerve
import Canon.CobordismGeneral.Algebras.Proofs.PointChain
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The objects of algebras

A family over `⟨1⟩` with no steps has one algebra, that of its chain at the single label, and is
determined by it up to isomorphism.  Every algebra gets such a family; for algebras of countable
dimension its algebra is isomorphic to the given one.

## Main definitions and results

* `CobordismGeneral.Algebras.Family.objAlg F`: the algebra of a family over `⟨1⟩` with no steps.
* `CobordismGeneral.Algebras.objFamily A`: the family of an algebra.
* `CobordismGeneral.Algebras.objFamilyEquiv`: its algebra is the given one.
* `CobordismGeneral.Algebras.Family.isoObjFamily`: every family is the one of its algebra.
* `CobordismGeneral.Algebras.algPoint A`: the object of the model given by an algebra; every
  object is equivalent to one of these (`exists_isEquivalentObj_algPoint`).
-/

open CategoryTheory Simplicial Opposite Morita HigherCat
open scoped Cardinal

noncomputable section

namespace CobordismGeneral.Algebras

open Labels

variable {k : Type} [Field k]

namespace Family

/-- The algebra of a family over `⟨1⟩` with no steps: that of its chain at the single label. -/
abbrev objAlg (F : Family k 1 0) : Alg2.{0} k :=
  (F.chain (single (0 : Fin 1))).vertexAlg 0

/-- The algebra of a family has countable dimension. -/
theorem rank_objAlg_le (F : Family k 1 0) : Module.rank k F.objAlg.carrier ≤ ℵ₀ :=
  Chain.rank_vertexAlg_le _ 0

/-- Families over `⟨1⟩` with no steps with isomorphic algebras are isomorphic. -/
def isoOfAlgEquiv {F G : Family k 1 0} (e : F.objAlg.carrier ≃ₐ[k] G.objAlg.carrier) : F ≅ G :=
  (evalAt k (single (0 : Fin 1))).preimageIso (pointIso e)

end Family

open Classical in
/-- The chain with no steps of an algebra: the constant one for countable dimension, and that of
the ground field otherwise. -/
def objChain (A : Alg2.{0} k) : Chain k 0 :=
  if h : Module.rank k A.carrier ≤ ℵ₀ then constChain A h 0
  else constChain ⟨k⟩ rank_self_le_aleph0 0

/-- For countable dimension the chain of an algebra is the constant one. -/
theorem objChain_eq {A : Alg2.{0} k} (hA : Module.rank k A.carrier ≤ ℵ₀) :
    objChain A = constChain A hA 0 :=
  dif_pos hA

/-- The family over `⟨1⟩` with no steps of an algebra. -/
def objFamily (A : Alg2.{0} k) : Family k 1 0 :=
  familyOfChains fun _ : Fin 1 => objChain A

/-- The algebra of the family of an algebra of countable dimension is that algebra. -/
def objFamilyEquiv (A : Alg2.{0} k) (hA : Module.rank k A.carrier ≤ ℵ₀) :
    A.carrier ≃ₐ[k] (objFamily A).objAlg.carrier :=
  (constChainEquiv A hA 0).trans (Chain.Hom.vertexEquiv
    (eqToHom (objChain_eq hA).symm ≫ (familyOfChainsSingle (fun _ : Fin 1 => objChain A) 0).inv) 0)

/-- Every family over `⟨1⟩` with no steps is isomorphic to the family of its algebra. -/
def Family.isoObjFamily (F : Family k 1 0) : F ≅ objFamily F.objAlg :=
  Family.isoOfAlgEquiv (objFamilyEquiv F.objAlg F.rank_objAlg_le)

section Points

/-- An isomorphism of objects at `[0]` of a simplicial category joins the two objects of its
nerve by an edge, so these are equivalent. -/
theorem isEquivalentObj_doubleNervePoint_of_iso (G : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0})
    {a b : G.obj (op ⦋0⦌)} (e : a ≅ b) :
    IsEquivalentObj (doubleNerve G) (doubleNervePoint G a) (doubleNervePoint G b) :=
  isEquivalentObj_of_nonempty_edge _
    ⟨nerve.edgeMk (⟨ComposableArrows.isoMk₀ e⟩ :
      Core.mk (ComposableArrows.mk₀ a) ⟶ Core.mk (ComposableArrows.mk₀ b))⟩

/-- The object of the model given by an algebra. -/
def algPoint (A : Alg2.{0} k) : ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).Obj :=
  doubleNervePoint _ (objFamily A)

/-- Every object of the model is equivalent to that of an algebra of countable dimension. -/
theorem exists_isEquivalentObj_algPoint
    (x : ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).Obj) :
    ∃ A : Alg2.{0} k, Module.rank k A.carrier ≤ ℵ₀ ∧
      IsEquivalentObj ((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)) x (algPoint A) := by
  obtain ⟨F, rfl⟩ := (bijective_doubleNervePoint ((familyFunctor k).obj (1 : ℕ))).2 x
  exact ⟨F.objAlg, Family.rank_objAlg_le F,
    isEquivalentObj_doubleNervePoint_of_iso _ (Family.isoObjFamily F)⟩

end Points

end CobordismGeneral.Algebras
