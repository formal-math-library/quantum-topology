import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The homology of discrete simplicial sets

The homology of a constant simplicial set is the free module on its points, in degree zero.

## Main definitions and results

* `ComplementaryLemmas.PeriodicHomology.constHomologyIso`: the homology in degree zero.
* `ComplementaryLemmas.PeriodicHomology.isZero_constHomology`: it vanishes in other degrees.
-/

universe u

open CategoryTheory Limits Simplicial StatementNotions.ChainPairing

noncomputable section

namespace ComplementaryLemmas.PeriodicHomology

section ZeroClass

variable {C : Type*} [Category C] [Preadditive C] [CategoryWithHomology C] {X Y : ChainComplex C ℕ}

/-- The homology class of a chain of degree zero. -/
def zeroClass (X : ChainComplex C ℕ) : X.X 0 ⟶ X.homology 0 :=
  X.pOpcycles 0 ≫ X.isoHomologyι₀.inv

/-- The homology class of a chain of degree zero is natural. -/
theorem zeroClass_naturality (f : X ⟶ Y) :
    f.f 0 ≫ zeroClass Y = zeroClass X ≫ HomologicalComplex.homologyMap f 0 := by
  rw [zeroClass, zeroClass, Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality,
    HomologicalComplex.p_opcyclesMap_assoc]

/-- Without boundaries, the chains of degree zero are the homology. -/
theorem isIso_zeroClass (h : X.d 1 0 = 0) : IsIso (zeroClass X) :=
  have := X.isIso_pOpcycles 1 0 (by simp) h
  IsIso.comp_isIso

end ZeroClass

variable (R : Type u) [CommRing R]

/-- The constant simplicial set. -/
abbrev const : Type u ⥤ SSet.{u} := Functor.const SimplexCategoryᵒᵖ

/-- The chains of degree zero are free on the vertices. -/
def zeroChains (K : SSet.{u}) :
    (ModuleCat.free R).obj (K _⦋0⦌) ≅ (K.chainComplex (ModuleCat.of R R)).X 0 where
  hom := ModuleCat.freeDesc (↾fun x => simplexChain R x)
  inv := ModuleCat.ofHom (chainLift R fun x => ModuleCat.freeMk x)
  hom_inv_id := ModuleCat.free_hom_ext fun x =>
    (congrArg (chainLift R fun x => ModuleCat.freeMk x) (ModuleCat.freeDesc_apply _ x)).trans
      (chainLift_simplexChain R _ x)
  inv_hom_id := ModuleCat.hom_ext (chain_ext R fun x =>
    (congrArg (ModuleCat.freeDesc (↾fun x => simplexChain R x))
      (chainLift_simplexChain R _ x)).trans (ModuleCat.freeDesc_apply _ x))

/-- The chains of degree zero are naturally free on the vertices. -/
theorem zeroChains_hom_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    (ModuleCat.free R).map (f.app (.op ⦋0⦌)) ≫ (zeroChains R L).hom =
      (zeroChains R K).hom ≫ (SSet.chainComplexMap f (ModuleCat.of R R)).f 0 :=
  ModuleCat.free_hom_ext fun x => by
    refine (congrArg (zeroChains R L).hom (ModuleCat.free_map_apply _ _)).trans ?_
    refine (ModuleCat.freeDesc_apply _ _).trans ?_
    exact ((congrArg ((SSet.chainComplexMap f (ModuleCat.of R R)).f 0)
      (ModuleCat.freeDesc_apply _ x)).trans (chainComplexMap_simplexChain R f x)).symm

/-- The boundary of an edge of a constant simplicial set is zero. -/
theorem const_d_eq_zero (T : Type u) :
    ((const.obj T).chainComplex (ModuleCat.of R R)).d 1 0 = 0 :=
  ModuleCat.hom_ext (chain_ext R fun σ => by
    refine (d_simplexChain R σ).trans ?_
    rw [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    exact add_neg_cancel _)

/-- The homology of a discrete simplicial set in degree zero is free on its points, naturally. -/
def constHomologyIso :
    ModuleCat.free R ≅ const ⋙ SSet.homologyFunctor (ModuleCat.of R R) 0 :=
  NatIso.ofComponents (fun T =>
    have := isIso_zeroClass (const_d_eq_zero R T)
    let e := asIso (zeroClass ((const.obj T).chainComplex (ModuleCat.of R R)))
    zeroChains R (const.obj T) ≪≫ e) fun {T T'} f => by
      have h := zeroChains_hom_naturality R (const.map f)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (zeroClass_naturality _)

/-- The homology of a discrete simplicial set vanishes in positive degrees. -/
theorem isZero_constHomology (T : Type u) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((const ⋙ SSet.homologyFunctor (ModuleCat.of R R) n).obj T) := by
  let M := ModuleCat.of R R
  have e : (const.obj T).chainComplex M ≅ ChainComplex.alternatingConst.obj (∐ fun _ : T => M) :=
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (Functor.constComp _ _ _) ≪≫
      AlgebraicTopology.alternatingFaceMapComplexConst.app _
  exact (HomologicalComplex.ExactAt.of_iso
    (ChainComplex.alternatingConst_exactAt (∐ fun _ : T => M) n hn) e.symm).isZero_homology

end ComplementaryLemmas.PeriodicHomology
