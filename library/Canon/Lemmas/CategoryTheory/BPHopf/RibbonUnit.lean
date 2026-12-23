/-
BP Hopf algebras given by elements of a commutative, cocommutative Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleHopf
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# BP Hopf algebras from a ribbon unit

Let `H` be a commutative, cocommutative Hopf algebra over `R`.  A unit `v` with `ε v = 1`, fixed
by the antipode, and an element `W` of `H ⊗ H` with `W = (v ⊗ v) Δ(v⁻¹)` which is a bicharacter
inverted by the antipode in either factor make `H`, with integrals `lam` and `Lam`, a BP Hopf
algebra among modules, the ribbon morphism being the multiplication by `v`.

* `CategoryTheory.RibbonUnit`: the data and their equations in `H`.
* `CategoryTheory.RibbonUnit.bpHopf`: the BP Hopf algebra.
-/

universe u

noncomputable section

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct MonObj ComonObj

variable (R : Type u) [CommRing R] (H : Type u) [CommRing H] [HopfAlgebra R H]

/-- Elements of a commutative, cocommutative Hopf algebra which make it a BP Hopf algebra. -/
structure RibbonUnit where
  /-- The unit. -/
  v : Hˣ
  /-- The bicharacter. -/
  W : H ⊗[R] H
  /-- The integral form. -/
  lam : H →ₗ[R] R
  /-- The integral element. -/
  Lam : H
  cocomm : ∀ a : H, TensorProduct.comm R H H (Coalgebra.comul a) = Coalgebra.comul (R := R) a
  W_eq : W = ((v : H) ⊗ₜ[R] (v : H)) * Coalgebra.comul ((v⁻¹ : Hˣ) : H)
  W_comul : Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H) W =
    Algebra.TensorProduct.map (AlgHom.id R H) Algebra.TensorProduct.includeLeft W *
      Algebra.TensorProduct.map (AlgHom.id R H) Algebra.TensorProduct.includeRight W
  W_antipode_left :
    Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R H) (AlgHom.id R H) W * W = 1
  W_antipode_right :
    Algebra.TensorProduct.map (AlgHom.id R H) (HopfAlgebra.antipodeAlgHom R H) W * W = 1
  counit_v : Coalgebra.counit (R := R) (v : H) = 1
  antipode_v : HopfAlgebra.antipode R (v : H) = (v : H)
  comul_lam : ∀ a : H, TensorProduct.rid R H (LinearMap.lTensor H lam (Coalgebra.comul a)) =
    algebraMap R H (lam a)
  Lam_mul : ∀ a : H, Lam * a = Coalgebra.counit (R := R) a • Lam
  lam_Lam : lam Lam = 1
  antipode_Lam : HopfAlgebra.antipode R Lam = Lam
  antipode_antipode : ∀ a : H, HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a
  lam_antipode : ∀ a : H, lam (HopfAlgebra.antipode R a) = lam a

namespace RibbonUnit

variable {R H}

attribute [local instance] moduleHopf

/-- An element of the tensor square as a copairing. -/
def copair (W : H ⊗[R] H) : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R H ⊗ ModuleCat.of R H :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R (H ⊗[R] H) W)

/-- The monodromy of a copairing is the multiplication by its element. -/
theorem monodromy_eq (W t : H ⊗[R] H) :
    (BPHopfObj.monodromy (copair W)).hom t = W * t := by
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (mul_zero W).symm
  | add s t hs ht => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hs ht).trans (mul_add W s t).symm)
  | tmul a b =>
    change TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H)
      ((TensorProduct.assoc R (H ⊗[R] H) H H)
        (((TensorProduct.assoc R H H H).symm (a ⊗ₜ[R] ((1 : R) • W))) ⊗ₜ[R] b)) = _
    rw [one_smul]
    induction W using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, hp, hq,
        add_mul]
    | tmul c d => simp [mul_comm a c]

/-- The bicharacter is symmetric. -/
theorem comm_W (d : RibbonUnit R H) : TensorProduct.comm R H H d.W = d.W := by
  rw [d.W_eq]
  have : ∀ p q : H ⊗[R] H, TensorProduct.comm R H H (p * q) =
      TensorProduct.comm R H H p * TensorProduct.comm R H H q :=
    map_mul (Algebra.TensorProduct.comm R H H)
  rw [this, d.cocomm, TensorProduct.comm_tmul]

/-- The left coaction of a copairing is the multiplication by its element. -/
theorem leftCoaction_eq (W : H ⊗[R] H) (x : H) :
    (BPHopfObj.leftCoaction (copair W)).hom x = W * (1 ⊗ₜ[R] x) := by
  change LinearMap.lTensor H (LinearMap.mul' R H)
    ((TensorProduct.assoc R H H H) (((1 : R) • W) ⊗ₜ[R] x)) = _
  rw [one_smul]
  induction W using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, add_mul, hp, hp']
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl

/-- The right coaction of a copairing is the multiplication by its element. -/
theorem rightCoaction_eq (W : H ⊗[R] H) (y : H) :
    (BPHopfObj.rightCoaction (copair W)).hom y = W * (y ⊗ₜ[R] 1) := by
  change LinearMap.rTensor H (LinearMap.mul' R H)
    ((TensorProduct.assoc R H H H).symm (y ⊗ₜ[R] ((1 : R) • W))) = _
  rw [one_smul]
  induction W using TensorProduct.induction_on with
  | zero => simp
  | add p p' hp hp' => simp only [TensorProduct.tmul_add, map_add, add_mul, hp, hp']
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm a y]; rfl

/-- The value of the composite of the last axiom. -/
theorem braidingComposite_tmul (W : H ⊗[R] H) (x y : H) :
    (BPHopfObj.braidingComposite (HopfObj.antipode (X := ModuleCat.of R H)) (copair W)).hom
        (x ⊗ₜ[R] y) =
      Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R H) (AlgHom.id R H) W *
        Algebra.TensorProduct.map (AlgHom.id R H) (HopfAlgebra.antipodeAlgHom R H) W *
          (W * TensorProduct.comm R H H W) * (y ⊗ₜ[R] x) := by
  have key : ∀ p q : H ⊗[R] H, ((α_ _ _ _).hom ≫ (ModuleCat.of R H) ◁ (α_ _ _ _).inv ≫
      (HopfObj.antipode (X := ModuleCat.of R H) ⊗ₘ ((BPHopfObj.monodromy (copair W) ≫
        (β_ _ _).inv ≫ BPHopfObj.monodromy (copair W)) ⊗ₘ HopfObj.antipode (X := ModuleCat.of R H))) ≫
      (ModuleCat.of R H) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (μ[ModuleCat.of R H] ⊗ₘ
        μ[ModuleCat.of R H])).hom ((p * (1 ⊗ₜ[R] x)) ⊗ₜ[R] (q * (y ⊗ₜ[R] 1))) =
      Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R H) (AlgHom.id R H) p *
        Algebra.TensorProduct.map (AlgHom.id R H) (HopfAlgebra.antipodeAlgHom R H) q *
          (W * TensorProduct.comm R H H W) * (y ⊗ₜ[R] x) := by
    intro p q
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' => simp only [add_mul, TensorProduct.add_tmul, map_add, hp, hp']
    | tmul a b =>
    induction q using TensorProduct.induction_on with
    | zero => simp
    | add q q' hq hq' => simp only [add_mul, mul_add, TensorProduct.tmul_add, map_add, hq, hq']
    | tmul c e =>
      have hmid : (BPHopfObj.monodromy (copair W) ≫ (β_ _ _).inv ≫
          BPHopfObj.monodromy (copair W)).hom ((b * x) ⊗ₜ[R] (c * y)) =
          W * TensorProduct.comm R H H W * ((c * y) ⊗ₜ[R] (b * x)) := by
        change (BPHopfObj.monodromy (copair W)).hom ((TensorProduct.comm R H H).symm
          ((BPHopfObj.monodromy (copair W)).hom ((b * x) ⊗ₜ[R] (c * y)))) = _
        rw [monodromy_eq, monodromy_eq, TensorProduct.comm_symm,
          show TensorProduct.comm R H H (W * ((b * x) ⊗ₜ[R] (c * y))) =
            TensorProduct.comm R H H W * TensorProduct.comm R H H ((b * x) ⊗ₜ[R] (c * y)) from
            map_mul (Algebra.TensorProduct.comm R H H) _ _, TensorProduct.comm_tmul, mul_assoc]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      change TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H)
        ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
          (LinearMap.lTensor H (TensorProduct.assoc R H H H).toLinearMap
            (HopfAlgebra.antipode R (a * 1) ⊗ₜ[R]
              ((BPHopfObj.monodromy (copair W) ≫ (β_ _ _).inv ≫
                BPHopfObj.monodromy (copair W)).hom ((b * x) ⊗ₜ[R] (c * y)) ⊗ₜ[R]
              HopfAlgebra.antipode R (e * 1))))) = _
      rw [hmid, mul_one, mul_one]
      generalize W * TensorProduct.comm R H H W = M
      induction M using TensorProduct.induction_on with
      | zero => simp
      | add m m' hm hm' => simp only [add_mul, mul_add, TensorProduct.add_tmul,
          TensorProduct.tmul_add, map_add, hm, hm']
      | tmul m n =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          AlgHom.id_apply, HopfAlgebra.antipodeAlgHom_apply, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply]
        congr 1 <;> ring
  rw [← key W W, ← leftCoaction_eq W x, ← rightCoaction_eq W y]
  rfl

/-- The BP Hopf algebra of a ribbon unit. -/
def bpHopf (d : RibbonUnit R H) : BPHopfObj (ModuleCat.of R H) where
  antipodeInv := HopfObj.antipode
  antipode_antipodeInv := ModuleCat.hom_ext (LinearMap.ext d.antipode_antipode)
  antipodeInv_antipode := ModuleCat.hom_ext (LinearMap.ext d.antipode_antipode)
  integral := ModuleCat.ofHom d.lam
  cointegral := ModuleCat.ofHom (LinearMap.toSpanSingleton R H d.Lam)
  ribbon :=
    { hom := ModuleCat.ofHom (LinearMap.mulLeft R (d.v : H))
      inv := ModuleCat.ofHom (LinearMap.mulLeft R ((d.v⁻¹ : Hˣ) : H))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun a => by simp)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun a => by simp) }
  copairing := copair d.W
  comul_integral := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact d.comul_lam a
  cointegral_mul := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change ((1 : R) • d.Lam) * a = Coalgebra.counit (R := R) a • d.Lam
    rw [one_smul, d.Lam_mul]
  cointegral_integral := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change d.lam ((1 : R) • d.Lam) = 1
    rw [one_smul, d.lam_Lam]
  cointegral_antipode := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change HopfAlgebra.antipode R ((1 : R) • d.Lam) = (1 : R) • d.Lam
    rw [one_smul, d.antipode_Lam]
  antipode_integral := ModuleCat.hom_ext (LinearMap.ext d.lam_antipode)
  ribbon_antipode := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change HopfAlgebra.antipode R ((d.v : H) * a) = (d.v : H) * HopfAlgebra.antipode R a
    rw [HopfAlgebra.antipode_mul_distrib, d.antipode_v]
  ribbon_counit := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change Coalgebra.counit (R := R) ((d.v : H) * a) = Coalgebra.counit a
    rw [Bialgebra.counit_mul, d.counit_v, one_mul]
  ribbon_mul := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    exact mul_assoc (d.v : H) a b
  copairing_eq := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : R) • d.W = TensorProduct.map (LinearMap.mulLeft R (d.v : H))
      (LinearMap.mulLeft R (d.v : H))
      (Coalgebra.comul (((d.v⁻¹ : Hˣ) : H) * algebraMap R H 1))
    rw [one_smul, map_one, mul_one, d.W_eq]
    induction Coalgebra.comul (R := R) ((d.v⁻¹ : Hˣ) : H) using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul c e => simp
  copairing_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have key : ∀ p q : H ⊗[R] H, LinearMap.rTensor (H ⊗[R] H) (LinearMap.mul' R H)
        ((BPHopfObj.insertCopairing (copair q)).hom p) =
        Algebra.TensorProduct.map (AlgHom.id R H) Algebra.TensorProduct.includeLeft q *
          Algebra.TensorProduct.map (AlgHom.id R H) Algebra.TensorProduct.includeRight p := by
      intro p q
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [map_add, mul_add, hp, hp']
      | tmul a b =>
        change LinearMap.rTensor (H ⊗[R] H) (LinearMap.mul' R H)
          ((TensorProduct.assoc R (H ⊗[R] H) H H)
            (((TensorProduct.assoc R H H H).symm (a ⊗ₜ[R] ((1 : R) • q))) ⊗ₜ[R] b)) = _
        rw [one_smul]
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add q q' hq hq' => simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul,
            add_mul, hq, hq']
        | tmul c e => simp [mul_comm a c]
    change LinearMap.lTensor H Coalgebra.comul ((1 : R) • d.W) =
      LinearMap.rTensor (H ⊗[R] H) (LinearMap.mul' R H)
        ((BPHopfObj.insertCopairing (copair d.W)).hom ((1 : R) • d.W))
    rw [one_smul, key, ← d.W_comul]
    rfl
  ribbonInv_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change Coalgebra.comul (((d.v⁻¹ : Hˣ) : H) * a) =
      TensorProduct.map (LinearMap.mulLeft R ((d.v⁻¹ : Hˣ) : H))
        (LinearMap.mulLeft R ((d.v⁻¹ : Hˣ) : H))
        ((BPHopfObj.monodromy (copair d.W)).hom ((TensorProduct.comm R H H).symm (Coalgebra.comul a)))
    have hm : ∀ (c : H) (t : H ⊗[R] H), TensorProduct.map (LinearMap.mulLeft R c)
        (LinearMap.mulLeft R c) t = (c ⊗ₜ[R] c) * t := fun c t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | tmul p q => simp
    rw [hm, monodromy_eq, (LinearEquiv.symm_apply_eq _).2 (d.cocomm a).symm, d.W_eq,
      Bialgebra.comul_mul, ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      Units.inv_mul, ← Algebra.TensorProduct.one_def, one_mul]
  braiding_eq := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    refine (braidingComposite_tmul d.W x y).trans ?_
    change _ = y ⊗ₜ[R] x
    rw [d.comm_W, mul_mul_mul_comm, d.W_antipode_left, d.W_antipode_right, one_mul, one_mul]

end RibbonUnit

end CategoryTheory

end
