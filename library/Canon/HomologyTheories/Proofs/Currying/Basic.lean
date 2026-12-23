/-
Evaluation of homology theories and of disk algebras, and currying into homology theories.
-/
import Canon.FactorizationHomology.Basic
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Currying into the infinity-category of homology theories

A homology theory is a vertex of a simplicial set of maps, so that a functor from `C` to homology
theories is a map of two variables, from the product of finitary manifolds and `C`, whose
restriction at every vertex of `C` is excisive.

## Main definitions and results

* `HomologyTheories.evalHomologyTheory`, `HomologyTheories.evalAlgDisk`: the evaluations.
* `HomologyTheories.evalHomologyTheory_comp_proj`, `HomologyTheories.evalAlgDisk_comp_proj`: they
  lie over pointed finite sets.
* `HomologyTheories.exists_toHomologyTheory`: a map of two variables over pointed finite sets
  whose restrictions are excisive is that of a functor to homology theories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FactorizationHomology

namespace HomologyTheories

noncomputable section

/-- The adjoint of a map of two variables that is constant in the second one is the constant map
at the vertex of that map. -/
theorem curry_fst_comp {X S C : SSet.{u}} (p : X ⟶ S) :
    MonoidalClosed.curry (fst X C ≫ p) = SSet.const (homVertexEquiv X S p) := by
  have h0 : homVertexEquiv X S p = yonedaEquiv (MonoidalClosed.curry (fst X Δ[0] ≫ p)) := by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  let t : C ⟶ Δ[0] := SSet.const (stdSimplex.objEquiv.symm (𝟙 _))
  have h1 : fst X C ≫ p = (X ◁ t) ≫ fst X Δ[0] ≫ p := (whiskerLeft_fst_assoc _ _ _).symm
  rw [h1, MonoidalClosed.curry_natural_left, h0]
  ext d x
  have hx := NatTrans.naturality_apply (MonoidalClosed.curry (fst X Δ[0] ≫ p))
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 _))
  exact hx

/-- The adjoint of a map of two variables that lies over a map of the first one lies in the fibre
over that map. -/
theorem range_curry_le_fibre {X V S C : SSet.{u}} (q : V ⟶ S) (p : X ⟶ S) (G : X ⊗ C ⟶ V)
    (h : G ≫ q = fst X C ≫ p) :
    Subcomplex.range (MonoidalClosed.curry G) ≤
      fibre ((ihom X).map q) (homVertexEquiv X S p) :=
  range_le_fibre _ _ _ (by rw [← MonoidalClosed.curry_natural_right, h, curry_fst_comp])

/-- The evaluation of functors over pointed finite sets lies over them. -/
theorem uncurry_funTensor_ι_comp {X V : SSet.{u}} (p : X ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) :
    MonoidalClosed.uncurry (FunTensor p q).ι ≫ q = fst _ _ ≫ p := by
  have h : (FunTensor p q).ι ≫ (ihom X).map q = MonoidalClosed.curry (fst _ _ ≫ p) := by
    rw [curry_fst_comp]
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, comp_const]
    rfl
  exact (MonoidalClosed.uncurry_natural_right _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _))

variable (n : ℕ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]

/-- The evaluation of homology theories: the map of two variables that sends a family of
manifolds and a homology theory to the value of the theory at the family. -/
def evalHomologyTheory : MfldOp.{u} n ⊗ (HomologyTheory n q).obj ⟶ V :=
  MonoidalClosed.uncurry ((fullSubcomplex _ _).ι ≫ (FunTensor (MfldOp.proj.{u} n) q).ι)

/-- The evaluation of disk algebras: the map of two variables that sends a family of disks and a
disk algebra to the value of the algebra at the family. -/
def evalAlgDisk : (DiskOp.{u} n : SSet.{u + 1}) ⊗ (AlgDisk n q).obj ⟶ V :=
  MonoidalClosed.uncurry (FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q).ι

/-- The restriction of the evaluation at a homology theory is its underlying functor. -/
theorem lift_const_evalHomologyTheory (F : (HomologyTheory n q).obj _⦋0⦌) :
    lift (𝟙 _) (SSet.const F) ≫ evalHomologyTheory n q = HomologyTheory.toHom n q F :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((fullSubcomplex _ _).ι ≫ (FunTensor (MfldOp.proj.{u} n) q).ι) F).symm

/-- The restriction of the evaluation at a disk algebra is its underlying map. -/
theorem lift_const_evalAlgDisk (A : (AlgDisk n q).obj _⦋0⦌) :
    lift (𝟙 _) (SSet.const A) ≫ evalAlgDisk n q = AlgDisk.toHom n q A :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q).ι A).symm

/-- The evaluation of homology theories lies over pointed finite sets. -/
theorem evalHomologyTheory_comp_proj :
    evalHomologyTheory n q ≫ q = fst _ _ ≫ MfldOp.proj.{u} n := by
  refine (congrArg (· ≫ q) (MonoidalClosed.uncurry_natural_left _ _)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (uncurry_funTensor_ι_comp _ q))).trans ?_
  exact whiskerLeft_fst_assoc _ _ _

/-- The evaluation of disk algebras lies over pointed finite sets. -/
theorem evalAlgDisk_comp_proj :
    evalAlgDisk n q ≫ q = fst _ _ ≫ (DiskOp.{u} n).ι ≫ MfldOp.proj n :=
  uncurry_funTensor_ι_comp _ q

/-- A map over pointed finite sets from the product of manifolds and `C` all of whose
restrictions at vertices of `C` are excisive is the map of two variables of a functor from `C`
to homology theories. -/
theorem exists_toHomologyTheory {C : SSet.{u + 1}} (G : MfldOp.{u} n ⊗ C ⟶ V)
    (hG : G ≫ q = fst _ _ ≫ MfldOp.proj n)
    (hex : ∀ c : C _⦋0⦌, IsExcisive n q (lift (𝟙 _) (SSet.const c) ≫ G)) :
    ∃ φ : C ⟶ (HomologyTheory n q).obj,
      (MfldOp.{u} n ◁ φ) ≫ evalHomologyTheory n q = G := by
  have hv : ∀ c : C _⦋0⦌, (homVertexEquiv _ V).symm ((MonoidalClosed.curry G).app _ c) =
      lift (𝟙 _) (SSet.const c) ≫ G := fun c => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have h₁ : Subcomplex.range (MonoidalClosed.curry G) ≤ FunTensor (MfldOp.proj.{u} n) q :=
    le_inf (range_curry_le_fibre q _ G hG) (range_le_fullSubcomplex _ fun c =>
      (congrArg (IsSymMonFunctor (MfldOp.proj.{u} n) q) (hv c)).mpr (hex c).1)
  have h₂ : Subcomplex.range (Subcomplex.lift (MonoidalClosed.curry G) h₁) ≤
      fullSubcomplex (FunTensor (MfldOp.proj.{u} n) q : SSet.{u + 1})
        {F | IsExcisive n q ((homVertexEquiv (MfldOp.{u} n) V).symm F.1)} :=
    range_le_fullSubcomplex _ fun c => (congrArg (IsExcisive n q) (hv c)).mpr (hex c)
  refine ⟨Subcomplex.lift _ h₂, (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_⟩
  refine (congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry G)
  exact (Category.assoc _ _ _).symm

end

end HomologyTheories
