/-
Graded vector spaces with an automorphism as a braided module category.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Graded
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.PointwiseActions
import Mathlib.CategoryTheory.SingleObj

/-!
# Graded vector spaces with an automorphism

The graded vector spaces `W` with an automorphism `t` form a braided module category over the graded
vector spaces: the monodromy of `W ⊗ a` is `w ⊗ b ↦ t ^ d w ⊗ b` for `b` of degree `d`, and
`w ↦ t ^ d w` for `w` of degree `d` is a balancing.

* `GradedShift.Loops`: the functors out of it are the objects with an automorphism.
* `GradedShift.monodromy`: the braided module category.
* `GradedShift.turn`: its balancing; `GradedShift.isBalancedBy_turn`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction QuantumGroup TensorProduct
  FurtherNotions.ModuliAlgebra

noncomputable section

namespace FactorizationHomology.GradedShift

attribute [local instance] gradedBraided

/-- The category with one object and the integers as its endomorphisms: a functor out of it is an
object with an automorphism. -/
abbrev Loops : Type :=
  (SingleObj (Multiplicative ℤ))ᵒᵖ

/-- The integer `n` as an endomorphism. -/
def loop (n : ℤ) (j : Loops) : j ⟶ j :=
  Quiver.Hom.op (Multiplicative.ofAdd n : Multiplicative ℤ)

section Pow

variable (F : Loops ⥤ Graded)

/-- The power of the automorphism. -/
def pow (n : ℤ) (j : Loops) : F.obj j ⟶ F.obj j :=
  F.map (loop n j)

theorem pow_add (m n : ℤ) (j : Loops) : pow F m j ≫ pow F n j = pow F (m + n) j := by
  unfold pow
  rw [← F.map_comp]
  rfl

theorem pow_zero (j : Loops) : pow F 0 j = 𝟙 _ :=
  F.map_id j

theorem pow_comp_map (n : ℤ) {i j : Loops} (m : i ⟶ j) :
    pow F n i ≫ F.map m = F.map m ≫ pow F n j := by
  unfold pow
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  exact Quiver.Hom.unop_inj (mul_comm (G := Multiplicative ℤ) _ _)

/-- On degree `n` the power `e * n` of the automorphism. -/
def turnHom (e : ℤ) (j : Loops) : F.obj j ⟶ F.obj j :=
  ofDegree ((isInternal_weight (F.obj j)).lsum fun n =>
      lin (pow F (e * n) j) ∘ₗ ((F.obj j).obj.weight n).subtype) fun n v hv => by
    rw [DirectSum.IsInternal.lsum_apply_of_mem _ _ hv]
    exact (pow F (e * n) j).hom.2.2 n v hv

theorem lin_turnHom (e : ℤ) (j : Loops) {n : ℤ} {v : (F.obj j).obj.V}
    (hv : v ∈ (F.obj j).obj.weight n) : lin (turnHom F e j) v = lin (pow F (e * n) j) v :=
  DirectSum.IsInternal.lsum_apply_of_mem _ _ hv

theorem turnHom_comp (e e' : ℤ) (j : Loops) :
    turnHom F e j ≫ turnHom F e' j = turnHom F (e + e') j := by
  refine hom_ext_weight fun n v hv => ?_
  rw [lin_turnHom F _ j hv, add_mul, ← pow_add]
  refine (congrArg (lin (turnHom F e' j)) (lin_turnHom F e j hv)).trans ?_
  exact lin_turnHom F e' j ((pow F (e * n) j).hom.2.2 n v hv)

theorem turnHom_zero (j : Loops) : turnHom F 0 j = 𝟙 _ := by
  refine hom_ext_weight fun n v hv => ?_
  rw [lin_turnHom F _ j hv, zero_mul, pow_zero]

theorem map_comp_turnHom (e : ℤ) {i j : Loops} (m : i ⟶ j) :
    F.map m ≫ turnHom F e j = turnHom F e i ≫ F.map m := by
  refine hom_ext_weight fun n v hv => ?_
  refine (lin_turnHom F e j ((F.map m).hom.2.2 n v hv)).trans ?_
  refine (LinearMap.congr_fun (congrArg lin (pow_comp_map F (e * n) m)) v).symm.trans ?_
  exact congrArg (lin (F.map m)) (lin_turnHom F e i hv).symm

theorem app_comp_turnHom {F G : Loops ⥤ Graded} (f : F ⟶ G) (e : ℤ) (j : Loops) :
    f.app j ≫ turnHom G e j = turnHom F e j ≫ f.app j := by
  refine hom_ext_weight fun n v hv => ?_
  refine (lin_turnHom G e j ((f.app j).hom.2.2 n v hv)).trans ?_
  refine (LinearMap.congr_fun (congrArg lin (f.naturality (loop (e * n) j))) v).symm.trans ?_
  exact congrArg (lin (f.app j)) (lin_turnHom F e j hv).symm

end Pow

/-- The balancing: on degree `n` it is the `n`-th power of the automorphism. -/
def turn : 𝟭 (Loops ⥤ Graded) ≅ 𝟭 (Loops ⥤ Graded) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun j => ⟨turnHom F 1 j, turnHom F (-1) j,
        (turnHom_comp F 1 (-1) j).trans (turnHom_zero F j),
        (turnHom_comp F (-1) 1 j).trans (turnHom_zero F j)⟩)
      fun m => map_comp_turnHom F 1 m)
    fun f => NatTrans.ext (funext fun j => app_comp_turnHom f 1 j)

/-- The tensor product of a graded vector space with an automorphism with a graded vector space. -/
@[instance_reducible]
def loopsAction : MonoidalRightAction Graded (Loops ⥤ Graded) :=
  BraidedDualizability.RigidField.pointwiseRight Loops Graded Graded

attribute [local instance] loopsAction

section Monodromy

variable (F : Loops ⥤ Graded) (a b : Graded)

/-- The monodromy: the power of the automorphism by the degree of the acting vector. -/
def loopIso : F ⊙ᵣ a ≅ F ⊙ᵣ a :=
  ((actionRight (Loops ⥤ Graded) a).mapIso (turn.app F)).symm ≪≫ turn.app (F ⊙ᵣ a)

theorem lin_loopIso (j : Loops) (v : (F.obj j).obj.V) {n : ℤ} {w : a.obj.V}
    (hw : w ∈ a.obj.weight n) :
    lin ((loopIso F a).hom.app j) (v ⊗ₜ[ℂ] w) = lin (pow F n j) v ⊗ₜ[ℂ] w := by
  refine LinearMap.congr_fun (f := lin ((loopIso F a).hom.app j) ∘ₗ
      (TensorProduct.mk ℂ (F.obj j).obj.V a.obj.V).flip w)
    (g := (TensorProduct.mk ℂ (F.obj j).obj.V a.obj.V).flip w ∘ₗ lin (pow F n j))
    ((F.obj j).obj.linearMap_ext fun m v hv => ?_) v
  have h1 : lin (turnHom F (-1) j) v ∈ (F.obj j).obj.weight m :=
    (turnHom F (-1) j).hom.2.2 m v hv
  have h2 : (lin (turnHom F (-1) j) v ⊗ₜ[ℂ] w : (F.obj j).obj.V ⊗[ℂ] a.obj.V) ∈
      ((F ⊙ᵣ a).obj j).obj.weight (m + n) := Submodule.tmul_mem_tensorGrading h1 hw
  refine (lin_turnHom (F ⊙ᵣ a) 1 j h2).trans ?_
  change lin (pow F (1 * (m + n)) j) (lin (turnHom F (-1) j) v) ⊗ₜ[ℂ] w =
    lin (pow F n j) v ⊗ₜ[ℂ] w
  congr 1
  rw [lin_turnHom F (-1) j hv]
  refine (LinearMap.congr_fun (congrArg lin (pow_add F (-1 * m) (1 * (m + n)) j)) v).trans ?_
  congr 3
  ring

theorem loopIso_naturality {F G : Loops ⥤ Graded} {a b : Graded} (f : F ⟶ G) (g : a ⟶ b) :
    (f ⊙ᵣₘ g) ≫ (loopIso G b).hom = (loopIso F a).hom ≫ (f ⊙ᵣₘ g) := by
  refine NatTrans.ext (funext fun j => tensor_ext_right fun v n w hw => ?_)
  change lin ((loopIso G b).hom.app j) (lin (f.app j) v ⊗ₜ[ℂ] lin g w) =
    lin (f.app j ⊗ₘ g) (lin ((loopIso F a).hom.app j) (v ⊗ₜ[ℂ] w))
  rw [lin_loopIso G b j _ (g.hom.2.2 n w hw), lin_loopIso F a j v hw]
  exact congrArg (· ⊗ₜ[ℂ] lin g w)
    (LinearMap.congr_fun (congrArg lin (f.naturality (loop n j))) v).symm

end Monodromy

/-- The braided module category of graded spaces with an automorphism. -/
def monodromy : TensorCat.BraidedModuleCategory Graded (Loops ⥤ Graded) where
  aut := loopIso
  aut_naturality := loopIso_naturality
  aut_action F a b := by
    refine NatTrans.ext (funext fun j => lin_ext (TensorProduct.ext (TensorProduct.ext
      (LinearMap.ext fun v => LinearMap.ext fun x => b.obj.linearMap_ext fun n y hy => ?_))))
    refine (lin_loopIso (F ⊙ᵣ a) b j (v ⊗ₜ[ℂ] x : (F.obj j).obj.V ⊗[ℂ] a.obj.V) hy).trans ?_
    change (lin (pow F n j) v ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y =
      lin (α_ (F.obj j) a b).inv (lin (F.obj j ◁ (β_ a b).inv) (lin (α_ (F.obj j) b a).hom
        (lin ((loopIso F b).hom.app j ▷ a) (lin (α_ (F.obj j) b a).inv
          (v ⊗ₜ[ℂ] lin (β_ b a).inv (x ⊗ₜ[ℂ] y))))))
    rw [lin_braiding_inv_tmul b a y x]
    change _ = lin (α_ (F.obj j) a b).inv (lin (F.obj j ◁ (β_ a b).inv) (lin (α_ (F.obj j) b a).hom
        (lin ((loopIso F b).hom.app j) (v ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] x)))
    rw [lin_loopIso F b j v hy]
    change _ = lin (α_ (F.obj j) a b).inv
      (lin (pow F n j) v ⊗ₜ[ℂ] lin (β_ a b).inv (y ⊗ₜ[ℂ] x))
    rw [lin_braiding_inv_tmul a b x y]
    rfl
  aut_tensor F a b := by
    refine NatTrans.ext (funext fun j => lin_ext (TensorProduct.ext (LinearMap.ext fun v =>
      LusztigRep.tensor_linearMap_ext fun m n x hx y hy => ?_)))
    refine (lin_loopIso F (a ⊗ b) j v (Submodule.tmul_mem_tensorGrading hx hy)).trans ?_
    change _ = lin (α_ (F.obj j) a b).hom (lin ((loopIso F a).hom.app j ▷ b)
        (lin ((loopIso (F ⊙ᵣ a) b).hom.app j) (lin (α_ (F.obj j) a b).inv
          (v ⊗ₜ[ℂ] lin (β_ b a).hom (lin (β_ a b).hom (x ⊗ₜ[ℂ] y))))))
    rw [lin_braiding_tmul a b x y, lin_braiding_tmul b a y x]
    refine .trans ?_ (congrArg (fun z => lin (α_ (F.obj j) a b).hom
      (lin ((loopIso F a).hom.app j ▷ b) z)) (lin_loopIso (F ⊙ᵣ a) b j
        (v ⊗ₜ[ℂ] x : (F.obj j).obj.V ⊗[ℂ] a.obj.V) hy)).symm
    change _ = lin (α_ (F.obj j) a b).hom
      (lin ((loopIso F a).hom.app j) (lin (pow F n j) v ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y)
    rw [lin_loopIso F a j _ hx, add_comm m n, ← pow_add]
    rfl

theorem isTwist_refl : TensorCat.IsTwist (Iso.refl (𝟭 Graded)) := fun X Y => by
  have h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := lin_ext (TensorProduct.ext' fun x y =>
    (congrArg (lin (β_ Y X).hom) (lin_braiding_tmul X Y x y)).trans (lin_braiding_tmul Y X y x))
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_tensorHom_id, reassoc_of% h]

/-- The powers of the automorphism by the degrees are a balancing. -/
theorem isBalancedBy_turn : monodromy.IsBalancedBy (Iso.refl _) turn := by
  refine ⟨isTwist_refl, fun F a => ?_⟩
  change turn.hom.app (F ⊙ᵣ a) = (turn.hom.app F ⊙ᵣₘ 𝟙 a) ≫ turn.inv.app F ⊵ᵣ a ≫
    turn.hom.app (F ⊙ᵣ a)
  rw [actionHom_id, ← comp_actionHomLeft_assoc, Iso.hom_inv_id_app, id_actionHomLeft,
    Category.id_comp]

end FactorizationHomology.GradedShift
