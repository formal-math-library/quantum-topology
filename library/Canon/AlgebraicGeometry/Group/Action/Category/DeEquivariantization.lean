import Canon.DerivedGeometry.CechPrestack
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.ModuleExteriorProduct
import Canon.InfinityCat.UnitVertex

/-!
# Algebraic groups acting on DG categories, and de-equivariantization

Let `G = Spec H` be an affine algebraic group over a field of characteristic zero and
`π : pt ⟶ pt/G` the trivial torsor.  The representations of `G` are the quasi-coherent sheaves on
`pt/G`, and pullback along `π` is the forgetful functor to complexes, the sheaves on the point.
The terms `pt ×_{pt/G} ⋯ ×_{pt/G} pt` of the Čech nerve of `π` are the powers of `G`, so this
simplicial prestack is the bar construction `BG_•`.

A DG category acted on by `G` is a cosimplicial module over the sheaves on `BG_•` in which every
transition is a base change.  The de-equivariantization of a module `C` over the representations is
the tensor product of the complexes and `C` over the representations.  Both are notions of modules
over symmetric monoidal infinity-categories, with all their coherence: a functor on the tensor
product is a functor of pairs *together with* an identification of its values at `(v ⊗ r, c)` and
`(v, r ⊗ c)` that is compatible with the tensor products of representations `r`.  Without this
compatibility the complexes would be their own de-equivariantization for every group, where the
sheaves on `G` are.

## Main definitions

* `ComplementaryLemmas.IsModuleBaseChange`: a functor exhibits a module as the base change of another.
* `AlgebraicGeometry.AffineQCoh.GroupActionDGCat`: DG categories acted on by `G`.
* `SSet.MonoidalDGCatCont.DeEquivariantization`: the de-equivariantization of a module, with
  `DeEquivariantization.IsInduced` for the functor `c ↦ 𝟙 ⊠ c` to it.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry

namespace ComplementaryLemmas

variable {V W M N : SSet.{u}}

/-- Let `f : V ⟶ W` be a symmetric monoidal functor, `(s, r)` a module `M` over `V` and `(t, c)` a
module `N` over `W`.  A functor `F : M ⟶ N` *exhibits `N` as the base change* `W ⊗_V M` if it
preserves colimits and is linear along `f`, and for every module `E` over `W` in presentable
infinity-categories precomposition with `F` is an equivalence from the infinity-category of
colimit-preserving functors `N ⟶ E` linear over `W` to that of colimit-preserving functors `M ⟶ E`
linear along `f`.

See more: lurie-ha p.601
Convention: base change is left adjoint to restriction; it is given here by this universal property, among modules in presentable infinity-categories and their colimit-preserving linear functors; small means `w`-small, and the maps may be any. -/
def IsModuleBaseChange (q : W ⟶ NFin.{u}) (f : V ⟶ W) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (t : N ⟶ NMarked.{u} Unit) (c : N ⟶ W) (F : M ⟶ N) : Prop :=
  IsCocontinuousModuleFunctor.{w} s (r ≫ f) t c F ∧
    ∀ (E : SSet.{u}) (sE : E ⟶ NMarked.{u} Unit) (rE : E ⟶ W),
      IsPresentableCommutativeModule.{w} q sE rE →
        ∃ R : (cocontinuousModuleFunctors.{w} t c sE rE : SSet.{u}) ⟶
            cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE,
          R ≫ (cocontinuousModuleFunctors.{w} s (r ≫ f) sE rE).ι =
              (cocontinuousModuleFunctors.{w} t c sE rE).ι ≫ (MonoidalClosed.pre F).app E ∧
            IsEquivalence R

end ComplementaryLemmas

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}

namespace AlgebraicGeometry.AffineQCoh

/-- A *DG category acted on by* the affine algebraic group `G = Spec H`: a cosimplicial category
`C_•` tensored over the quasi-coherent sheaves on the bar construction `BG_•` whose transitions
`C_m ⟶ C_n` exhibit `C_n` as the base change `QCoh(BG_n) ⊗_{QCoh(BG_m)} C_m`.  It is regarded as a
structure on the plain DG category `C_0`.

See more: arinkin-gaitsgory-singular-support p.127
Convention: `BG_•` is the Čech nerve of the trivial torsor `pt ⟶ pt/G`; the cosimplicial category is a strict diagram of total spaces of presentable, hence stable, modules; base change is asked along the degeneracies too, where it follows from that along the faces. -/
structure GroupActionDGCat [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    (hπ : IsTrivialTorsorPoint k H η π) where
  /-- The total space of the module `C_n`. -/
  cat (n : SimplexCategory) : SSet.{u + 1}
  /-- The map of `C_n` to the sets with a marked point. -/
  toMarked (n : SimplexCategory) : cat n ⟶ NMarked.{u + 1} Unit
  /-- The map of `C_n` to the sheaves on `BG_n`, which act on it. -/
  toSheaves (n : SimplexCategory) :
    cat n ⟶ (Prestack.QCohTensor ((cechNerve π).obj (op n)) : SSet.{u + 1})
  /-- `C_n` is a module in presentable infinity-categories over the sheaves on `BG_n`. -/
  isPresentable (n : SimplexCategory) :
    IsPresentableCommutativeModule.{u} (Prestack.qcohProj _) (toMarked n) (toSheaves n)
  /-- The transitions. -/
  map {m n : SimplexCategory} (θ : m ⟶ n) : cat m ⟶ cat n
  map_id (n : SimplexCategory) : map (𝟙 n) = 𝟙 _
  map_comp {l m n : SimplexCategory} (θ : l ⟶ m) (θ' : m ⟶ n) : map (θ ≫ θ') = map θ ≫ map θ'
  /-- The transitions are base changes. -/
  isBaseChange {m n : SimplexCategory} (θ : m ⟶ n) :
    ComplementaryLemmas.IsModuleBaseChange.{u} (Prestack.qcohProj _)
      (Prestack.pullback ((cechNerve π).map θ.op)) (toMarked m) (toSheaves m) (toMarked n)
      (toSheaves n) (map θ)

end AlgebraicGeometry.AffineQCoh

namespace SSet.MonoidalDGCatCont

/-- The complexes, on which the representations of `G` act through the forgetful functor: the map
of this module to the sets with a marked point. -/
noncomputable abbrev forgetfulBase (π : Prestack.point k ⟶ Z) :
    functorModule (Prestack.qcohProj (Prestack.point k)) (Prestack.pullback π) ⟶
      NMarked.{u + 1} Unit :=
  functorModule.toBase (Prestack.qcohProj (Prestack.point k)) (Prestack.pullback π)

/-- The map of this module to the representations of `G`, the sheaves on `pt/G`. -/
noncomputable abbrev forgetfulScalars (π : Prestack.point k ⟶ Z) :
    functorModule (Prestack.qcohProj (Prestack.point k)) (Prestack.pullback π) ⟶
      (Prestack.QCohTensor Z : SSet.{u + 1}) :=
  functorModule.toAlgebra (Prestack.qcohProj (Prestack.point k)) (Prestack.pullback π)

/-- The *de-equivariantization* `Vect ⊗_{Rep(G)} C` of a module category `C`, given by `(s, r)`,
over the representations of the affine algebraic group `G = Spec H`: a module with a functor
`(c, v) ↦ v ⊠ c` of pairs that exhibits it as the tensor product, over the representations, of the
complexes, on which they act through the forgetful functor, and `C`.

See more: arinkin-gaitsgory-singular-support p.127
See more: gaitsgory-sheaves-of-categories p.63
Convention: the representations are the sheaves on the classifying stack and the forgetful functor is pullback along the trivial torsor; the result is given with its action of the representations, without its structure of a category acted on by `G`. -/
structure DeEquivariantization [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    (hπ : IsTrivialTorsorPoint k H η π) {C : SSet.{u + 1}} (s : C ⟶ NMarked.{u + 1} Unit)
    (r : C ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})) where
  /-- The total space of the de-equivariantization, as a module over the representations. -/
  cat : SSet.{u + 1}
  /-- Its map to the sets with a marked point. -/
  toMarked : cat ⟶ NMarked.{u + 1} Unit
  /-- Its map to the representations, which act on it. -/
  toRep : cat ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})
  /-- The functor `(c, v) ↦ v ⊠ c`. -/
  pair : modulePairs s r (forgetfulBase π) (forgetfulScalars π) ⟶ cat
  /-- It exhibits the tensor product over the representations. -/
  isModuleTensorProduct : IsModuleTensorProduct.{u} (Prestack.qcohProj Z) s r (forgetfulBase π)
    (forgetfulScalars π) toMarked toRep pair

namespace DeEquivariantization

variable [Algebra.FiniteType k H] {hη : IsClassifyingStack k H η}
  {hπ : IsTrivialTorsorPoint k H η π} {C : SSet.{u + 1}} {s : C ⟶ NMarked.{u + 1} Unit}
  {r : C ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})}

/-- A functor from `C` to its de-equivariantization, on the underlying infinity-categories, *is the
induced one* if it is `c ↦ 𝟙 ⊠ c`, for the unit complex `𝟙`.  Here `T` is the functor of two
variables `(c, v) ↦ v ⊠ c`, and `x` the unit complex as an object of the module of complexes.

See more: arinkin-gaitsgory-singular-support p.127
Convention: the unit and the functor of two variables are determined up to equivalence, so the induced functor is, and it is given as a condition. -/
def IsInduced (D : DeEquivariantization hη hπ s r)
    (F : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⟶ fibre D.toMarked (NMarked.pt 0)) : Prop :=
  ∃ (h : D.pair ≫ D.toMarked =
      bilinearDomain.toBase s r (forgetfulBase π) (forgetfulScalars π) ≫
        NMarked.relabel NMarked.keepBoth)
    (T : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⊗
      (fibre (forgetfulBase π) (NMarked.pt 0) : SSet.{u + 1}) ⟶ fibre D.toMarked (NMarked.pt 0))
    (x : (fibre (forgetfulBase π) (NMarked.pt 0) : SSet.{u + 1}) _⦋0⦌),
    AreNaturallyEquivalent
        (fibreMapOver (NMarked.relabel NMarked.keepBoth) D.pair h
          (NMarked.pt.{u + 1} (ι := Fin 2) 0))
        (bilinearDomain.ends s r (forgetfulBase π) (forgetfulScalars π) ≫ T) ∧
      IsUnitVertex (Prestack.qcohProj (Prestack.point k))
        ((functorModule.arrow (Prestack.qcohProj (Prestack.point k)) (Prestack.pullback π) (𝟙 _) ≫
          arrowEnd _ 0).app _ x.1) ∧
      AreNaturallyEquivalent F (lift (𝟙 _) (SSet.const x) ≫ T)

end DeEquivariantization

end SSet.MonoidalDGCatCont
