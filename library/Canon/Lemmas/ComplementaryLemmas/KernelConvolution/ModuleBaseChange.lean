import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change of modules

Let `R' ← R → S` be maps of commutative rings with pushout `S'`.  For an `S`-module `M` the modules
`R' ⊗ M` over `R` and `S' ⊗ M` over `S` are isomorphic.
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct ChangeOfRings

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {α : R →+* S} {β : R →+* R'} {α' : R' →+* S'} {β' : S →+* S'}

open ModuleCat

/-- The map `M ⟶ S' ⊗ M` for an `S`-module `M`, over `R`. -/
def moduleUnit (h : β'.comp α = α'.comp β) (M : ModuleCat.{u} S) :
    (restrictScalars α).obj M →ₗ[R]
      (restrictScalars β).obj ((restrictScalars α').obj ((extendScalars β').obj M)) where
  toFun m := ((1 : S') ⊗ₜ[S,β'] (show M from m) : (extendScalars β').obj M)
  map_add' m m' := TensorProduct.tmul_add _ _ _
  map_smul' r m := by
    have e := ((extendRestrictScalarsAdj β').unit.app M).hom.map_smul (α r) (show M from m)
    let x : (extendScalars β').obj M := (1 : S') ⊗ₜ[S,β'] (show M from m)
    exact e.trans (congrArg (fun s : S' => s • x) (RingHom.congr_fun h r))

/-- The map `R' ⊗ M ⟶ S' ⊗ M` for an `S`-module `M`. -/
def moduleBaseChange (h : β'.comp α = α'.comp β) (M : ModuleCat.{u} S) :
    (extendScalars β).obj ((restrictScalars α).obj M) ⟶
      (restrictScalars α').obj ((extendScalars β').obj M) :=
  ((extendRestrictScalarsAdj β).homEquiv _ _).symm
    (@ofHom R _ ((restrictScalars α).obj M) ((restrictScalars β).obj ((restrictScalars α').obj
      ((extendScalars β').obj M))) _ _ _ _ (moduleUnit h M))

/-- The base change map on `1 ⊗ m`. -/
lemma moduleBaseChange_one_tmul (h : β'.comp α = α'.comp β) (M : ModuleCat.{u} S) (m : M) :
    moduleBaseChange h M ((1 : R') ⊗ₜ[R,β] (show (restrictScalars α).obj M from m)) =
      ((1 : S') ⊗ₜ[S,β'] m : (extendScalars β').obj M) := by
  have e := ((extendRestrictScalarsAdj β).homEquiv _ _).apply_symm_apply
    (@ofHom R _ ((restrictScalars α).obj M) ((restrictScalars β).obj ((restrictScalars α').obj
      ((extendScalars β').obj M))) _ _ _ _ (moduleUnit h M))
  exact congrArg (fun f => f.hom (show (restrictScalars α).obj M from m)) e

/-- Base change of modules along a cocartesian square of rings. -/
lemma isIso_moduleBaseChange (h : β'.comp α = α'.comp β)
    (hp : IsPushout (CommRingCat.ofHom β) (CommRingCat.ofHom α) (CommRingCat.ofHom α')
      (CommRingCat.ofHom β')) (M : ModuleCat.{u} S) : IsIso (moduleBaseChange h M) := by
  let := α.toAlgebra
  let := β.toAlgebra
  let := α'.toAlgebra
  let := β'.toAlgebra
  let := (β'.comp α).toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' S' := .of_algebraMap_eq' h
  have : Algebra.IsPushout R R' S S' := CommRingCat.isPushout_iff_isPushout.1 hp
  let : Module R M := Module.compHom M α
  have : IsScalarTower R S M := ⟨fun r s m => by
    change (α r * s) • m = α r • (s • m)
    rw [mul_smul]⟩
  let e := (Algebra.IsPushout.cancelBaseChange R R' S S' M).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : ∀ x : R' ⊗[R] M, moduleBaseChange h M x = e x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero (moduleBaseChange h M).hom).trans (map_zero e).symm
    | add x y hx hy =>
      exact (map_add (moduleBaseChange h M).hom x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm)
    | tmul r m =>
      refine Eq.trans ?_ (Algebra.IsPushout.cancelBaseChange_symm_tmul R R' S S' M r m).symm
      let y : (extendScalars β).obj ((restrictScalars α).obj M) :=
        (1 : R') ⊗ₜ[R,β] (show (restrictScalars α).obj M from m)
      let z : (extendScalars β').obj M := (1 : S') ⊗ₜ[S,β'] m
      have e₁ : r ⊗ₜ[R] m = r • y :=
        congrArg (fun t : R' => (t ⊗ₜ[R] m : R' ⊗[R] M)) (mul_one r).symm
      have e₂ : algebraMap R' S' r ⊗ₜ[S] m = α' r • z :=
        congrArg (fun t : S' => (t ⊗ₜ[S] m : S' ⊗[S] M)) (mul_one (α' r)).symm
      rw [e₂]
      exact (congrArg (moduleBaseChange h M).hom e₁).trans
        (((moduleBaseChange h M).hom.map_smul r y).trans
          (congrArg (fun t : (extendScalars β').obj M => α' r • t)
            (moduleBaseChange_one_tmul h M m)))
  exact (congrArg Function.Bijective (funext he)).mpr e.bijective

/-- Base change of modules is natural. -/
lemma moduleBaseChange_naturality (h : β'.comp α = α'.comp β) {M N : ModuleCat.{u} S} (f : M ⟶ N) :
    (extendScalars β).map ((restrictScalars α).map f) ≫ moduleBaseChange h N =
      moduleBaseChange h M ≫ (restrictScalars α').map ((extendScalars β').map f) :=
  ExtendScalars.hom_ext fun m => (moduleBaseChange_one_tmul h N (f m)).trans
    (congrArg ((restrictScalars α').map ((extendScalars β').map f)).hom
      (moduleBaseChange_one_tmul h M m)).symm

end ComplementaryLemmas.KernelConvolution
