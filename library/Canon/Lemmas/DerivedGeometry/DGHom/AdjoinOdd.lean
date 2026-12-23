import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.DerivedGeometry.DG.TensorProduct

/-!
# Adjoining an odd variable to kill a function

For a commutative dg algebra `R` and a cycle `f` of degree zero, the algebra `R[e]` with `e` of
degree one, `e² = 0` and `d e = f`. An element is written `a + e b`. Iterating from a polynomial
algebra gives the Koszul algebras of derived zero loci.

* `DerivedGeometry.OddExtension`: the underlying ring.
* `DerivedGeometry.adjoinOdd`: the commutative dg algebra.
* `DerivedGeometry.adjoinOddIncl`: the inclusion of `R`.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open Twist

/-- The pairs `(a, b)` standing for `a + e b`, with `e` odd and `e² = 0`. -/
@[ext] structure OddExtension (R : DGAlgCat.{u} k) : Type u where
  /-- The part without `e`. -/
  fst : R.carrier
  /-- The coefficient of `e`. -/
  snd : R.carrier

namespace OddExtension

variable {R : DGAlgCat.{u} k}

/-- The element `a + e b`. -/
def mk' (a b : R.carrier) : OddExtension R := ⟨a, b⟩

/-- The pair of coefficients. -/
def equivProd : OddExtension R ≃ R.carrier × R.carrier where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (OddExtension R) := equivProd.addCommGroup

noncomputable instance : Module k (OddExtension R) := equivProd.module k

@[simp] theorem add_fst (x y : OddExtension R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : OddExtension R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem zero_fst : (0 : OddExtension R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : OddExtension R).snd = 0 := rfl
@[simp] theorem mk_fst (a b : R.carrier) : (mk' a b).fst = a := rfl
@[simp] theorem mk_snd (a b : R.carrier) : (mk' a b).snd = b := rfl
@[simp] theorem smul_fst (c : k) (x : OddExtension R) : (c • x).fst = c • x.fst := rfl
@[simp] theorem smul_snd (c : k) (x : OddExtension R) : (c • x).snd = c • x.snd := rfl
@[simp] theorem zsmul_fst (c : ℤ) (x : OddExtension R) : (c • x).fst = c • x.fst := rfl
@[simp] theorem zsmul_snd (c : ℤ) (x : OddExtension R) : (c • x).snd = c • x.snd := rfl

/-- The pair of coefficients, linearly. -/
def prodEquiv : OddExtension R ≃ₗ[k] R.carrier × R.carrier where
  __ := equivProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twist_one : twist R (1 : R.carrier) = 1 := by
  rw [twist_apply (SetLike.one_mem_graded R.deg)]
  simp

noncomputable instance : Mul (OddExtension R) :=
  ⟨fun x y => mk' (x.fst * y.fst) (x.snd * y.fst + twist R x.fst * y.snd)⟩

noncomputable instance : One (OddExtension R) := ⟨mk' 1 0⟩

@[simp] theorem mul_fst (x y : OddExtension R) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem mul_snd (x y : OddExtension R) :
    (x * y).snd = x.snd * y.fst + twist R x.fst * y.snd := rfl
@[simp] theorem one_fst : (1 : OddExtension R).fst = 1 := rfl
@[simp] theorem one_snd : (1 : OddExtension R).snd = 0 := rfl

noncomputable instance : Ring (OddExtension R) where
  __ := (inferInstance : AddCommGroup (OddExtension R))
  mul_assoc x y z := OddExtension.ext (by simp [mul_assoc]) (by simp [twist_mul, mul_add, add_mul, mul_assoc,
    add_assoc])
  one_mul x := OddExtension.ext (by simp) (by simp [twist_one])
  mul_one x := OddExtension.ext (by simp) (by simp)
  left_distrib x y z := OddExtension.ext (by simp [mul_add]) (by simp [mul_add]; abel)
  right_distrib x y z := OddExtension.ext (by simp [add_mul]) (by simp [add_mul, map_add]; abel)
  zero_mul x := OddExtension.ext (by simp) (by simp)
  mul_zero x := OddExtension.ext (by simp) (by simp)

theorem twist_smul (c : k) (a : R.carrier) : twist R (c • a) = c • twist R a := by
  induction a using DirectSum.Decomposition.inductionOn R.deg with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | @homogeneous m a =>
    rw [twist_apply (Submodule.smul_mem _ c a.2), twist_apply a.2, smul_comm]

noncomputable instance : Algebra k (OddExtension R) :=
  Algebra.ofModule (fun c x y => OddExtension.ext (by simp) (by simp [smul_add, twist_smul]))
    (fun c x y => OddExtension.ext (by simp) (by simp [smul_add]))

/-- The elements of degree `n`: `a + e b` with `a` of degree `n` and `b` of degree `n - 1`. -/
def deg (R : DGAlgCat.{u} k) (n : ℤ) : Submodule k (OddExtension R) where
  carrier := {x | x.fst ∈ R.deg n ∧ x.snd ∈ R.deg (n - 1)}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2⟩

theorem mem_deg {n : ℤ} {x : OddExtension R} :
    x ∈ deg R n ↔ x.fst ∈ R.deg n ∧ x.snd ∈ R.deg (n - 1) := Iff.rfl

/-- The first component, as a homogeneous element. -/
def inFst (R : DGAlgCat.{u} k) (n : ℤ) : R.deg n →ₗ[k] deg R n where
  toFun a := ⟨mk' a.1 0, a.2, zero_mem _⟩
  map_add' a b := Subtype.ext (OddExtension.ext (by simp) (by simp))
  map_smul' c a := Subtype.ext (OddExtension.ext (by simp) (by simp))

/-- The second component, as a homogeneous element. -/
def inSnd (R : DGAlgCat.{u} k) (n : ℤ) : R.deg n →ₗ[k] deg R (n + 1) where
  toFun b := ⟨mk' 0 b.1, zero_mem _, by simp⟩
  map_add' a b := Subtype.ext (OddExtension.ext (by simp) (by simp))
  map_smul' c a := Subtype.ext (OddExtension.ext (by simp) (by simp))

/-- An element as the sum of its homogeneous parts. -/
noncomputable def split (R : DGAlgCat.{u} k) : OddExtension R →ₗ[k] ⨁ n, deg R n :=
  (LinearMap.coprod
    (DirectSum.toModule k ℤ _ (fun n => lof k ℤ (fun n => deg R n) n ∘ₗ inFst R n) ∘ₗ
      (decomposeLinearEquiv R.deg).toLinearMap)
    (DirectSum.toModule k ℤ _ (fun n => lof k ℤ (fun n => deg R n) (n + 1) ∘ₗ inSnd R n) ∘ₗ
      (decomposeLinearEquiv R.deg).toLinearMap)) ∘ₗ prodEquiv.toLinearMap

theorem split_mk_fst {n : ℤ} {a : R.carrier} (ha : a ∈ R.deg n) :
    split R (mk' a 0) = lof k ℤ (fun n => deg R n) n ⟨mk' a 0, ha, zero_mem _⟩ := by
  show (LinearMap.coprod _ _) ((a, 0) : R.carrier × R.carrier) = _
  rw [LinearMap.coprod_apply, map_zero, add_zero, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply_coe R.deg n ⟨a, ha⟩,
    DirectSum.toModule_lof]
  rfl

theorem split_mk_snd {n : ℤ} {b : R.carrier} (hb : b ∈ R.deg n) :
    split R (mk' 0 b) =
      lof k ℤ (fun n => deg R n) (n + 1) ⟨mk' 0 b, zero_mem _, by simpa using hb⟩ := by
  show (LinearMap.coprod _ _) ((0, b) : R.carrier × R.carrier) = _
  rw [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply_coe R.deg n ⟨b, hb⟩,
    DirectSum.toModule_lof]
  rfl

theorem mk_add_mk (x : OddExtension R) : mk' x.fst 0 + mk' 0 x.snd = x := OddExtension.ext (by simp) (by simp)

noncomputable instance : GradedAlgebra (deg R) where
  one_mem := ⟨SetLike.one_mem_graded R.deg, zero_mem _⟩
  mul_mem m n x y hx hy := by
    refine ⟨SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
    refine add_mem ?_ ?_
    · convert SetLike.GradedMul.mul_mem hx.2 hy.1 using 2
      ring
    · convert SetLike.GradedMul.mul_mem (twist_mem hx.1) hy.2 using 2
      ring
  decompose' := split R
  left_inv x := by
    suffices h : ∀ a b, DirectSum.coeAddMonoidHom (deg R) (split R (mk' a b)) = mk' a b by
      exact h x.fst x.snd
    intro a b
    rw [← mk_add_mk (mk' a b), map_add, map_add]
    simp only [mk_fst, mk_snd]
    refine congrArg₂ (· + ·) ?_ ?_
    · induction a using DirectSum.Decomposition.inductionOn R.deg with
      | zero => rw [show mk' (0 : R.carrier) 0 = 0 from rfl, map_zero, map_zero]
      | add x y hx hy =>
        rw [show mk' (x + y) 0 = mk' x 0 + mk' y 0 from OddExtension.ext (by simp) (by simp), map_add, map_add,
          hx, hy]
      | @homogeneous n a => rw [split_mk_fst a.2, lof_eq_of, DirectSum.coeAddMonoidHom_of]
    · induction b using DirectSum.Decomposition.inductionOn R.deg with
      | zero => rw [show mk' (0 : R.carrier) 0 = 0 from rfl, map_zero, map_zero]
      | add x y hx hy =>
        rw [show mk' 0 (x + y) = mk' 0 x + mk' 0 y from OddExtension.ext (by simp) (by simp), map_add, map_add,
          hx, hy]
      | @homogeneous n b => rw [split_mk_snd b.2, lof_eq_of, DirectSum.coeAddMonoidHom_of]
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of n x =>
      obtain ⟨x, hx₁, hx₂⟩ := x
      rw [DirectSum.coeAddMonoidHom_of]
      show split R x = _
      rw [show split R x = split R (mk' x.fst 0 + mk' 0 x.snd) by rw [mk_add_mk]]
      rw [map_add, split_mk_fst hx₁, split_mk_snd hx₂]
      have key : ∀ (m : ℤ) (hm : m = n) (p : mk' 0 x.snd ∈ deg R m),
          lof k ℤ (fun n => deg R n) m ⟨mk' 0 x.snd, p⟩ =
            lof k ℤ (fun n => deg R n) n ⟨mk' 0 x.snd, hm ▸ p⟩ := by rintro m rfl p; rfl
      refine (congrArg (_ + ·) (key _ (sub_add_cancel n 1) _)).trans ?_
      rw [← map_add, lof_eq_of]
      exact congrArg _ (Subtype.ext (mk_add_mk x))

/-- The differential `d(a + e b) = (da + f b) - e db`. -/
noncomputable def d (R : DGAlgCat.{u} k) (f : R.carrier) :
    OddExtension R →ₗ[k] OddExtension R :=
  prodEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.prod (R.d ∘ₗ LinearMap.fst k _ _ + LinearMap.mulLeft k f ∘ₗ LinearMap.snd k _ _)
      (-(R.d ∘ₗ LinearMap.snd k _ _))) ∘ₗ prodEquiv.toLinearMap

@[simp] theorem d_fst (f : R.carrier) (x : OddExtension R) :
    (d R f x).fst = R.d x.fst + f * x.snd := rfl

@[simp] theorem d_snd (f : R.carrier) (x : OddExtension R) : (d R f x).snd = -R.d x.snd := rfl

end OddExtension

open OddExtension

/-- An element of degree zero commutes with everything. -/
theorem deg_zero_comm (R : CommDGAlgCat.{u} k) {f : R.obj.carrier} (hf : f ∈ R.obj.deg 0)
    (a : R.obj.carrier) : f * a = a * f := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
  | @homogeneous n a => rw [R.property hf a.2]; simp

/-- `R[e]`: the commutative dg algebra with one odd generator `e` adjoined, `d e = f`. -/
noncomputable def adjoinOdd (R : CommDGAlgCat.{u} k) (f : R.obj.carrier) (hf : f ∈ R.obj.deg 0)
    (hdf : R.obj.d f = 0) : CommDGAlgCat.{u} k where
  obj :=
    { carrier := OddExtension R.obj
      deg := OddExtension.deg R.obj
      d := OddExtension.d R.obj f
      d_mem := fun {n x} hx => by
        refine ⟨add_mem (R.obj.d_mem hx.1) ?_, neg_mem (R.obj.d_mem hx.2)⟩
        have := SetLike.GradedMul.mul_mem hf hx.2
        rwa [zero_add] at this
      d_d := fun x => OddExtension.ext
        (by simp [R.obj.d_d, R.obj.d_mul x.snd hf, hdf]) (by simp [R.obj.d_d])
      d_mul := fun {m x} y hx => by
        refine OddExtension.ext ?_ ?_
        · simp only [d_fst, mul_fst, mul_snd, OddExtension.add_fst, zsmul_fst, mul_add, add_mul,
            smul_add, R.obj.d_mul y.fst hx.1, twist_apply hx.1, smul_mul_assoc, mul_smul_comm]
          rw [← mul_assoc f x.snd y.fst, ← mul_assoc f x.fst y.snd, deg_zero_comm R hf x.fst,
            mul_assoc x.fst f y.snd]
          abel
        · simp only [d_fst, d_snd, mul_snd, OddExtension.add_snd, zsmul_snd, map_add,
            R.obj.d_mul y.fst hx.2, twist_apply hx.1, smul_mul_assoc, map_zsmul,
            R.obj.d_mul y.snd hx.1, twist_apply (R.obj.d_mem hx.1), mul_neg, neg_mul,
            map_zsmul, smul_add, smul_neg, Int.negOnePow_sub, Int.negOnePow_one]
          rw [twist_apply (show f * x.snd ∈ R.obj.deg (m - 1) by
            simpa using SetLike.GradedMul.mul_mem hf hx.2)]
          simp only [smul_mul_assoc, Int.negOnePow_sub, Int.negOnePow_one,
            Units.val_neg, mul_neg, mul_one, neg_smul, smul_smul, mul_add, add_mul,
            neg_mul, smul_add, neg_add]
          rw [deg_zero_comm R hf x.snd, mul_assoc x.snd f y.snd]
          abel }
  property := fun {m n x y} hx hy => by
    refine OddExtension.ext (R.property hx.1 hy.1) ?_
    simp only [mul_snd, zsmul_snd, twist_apply hx.1, twist_apply hy.1, smul_mul_assoc, smul_add]
    rw [R.property hx.2 hy.1, R.property hx.1 hy.2, smul_smul, smul_smul, add_comm]
    refine congrArg₂ (fun (s t : R.obj.carrier) => s + t) ?_ ?_
    · refine congrArg (fun s : ℤ => s • _) ?_
      rw [← Units.val_mul, Units.val_inj, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨0, by ring⟩
    · refine congrArg (fun s : ℤ => s • _) ?_
      rw [← Units.val_mul, Units.val_inj, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨-n, by ring⟩

/-- The inclusion of `R` into `R[e]`, `a ↦ a + e 0`. -/
noncomputable def adjoinOddIncl (R : CommDGAlgCat.{u} k) (f : R.obj.carrier)
    (hf : f ∈ R.obj.deg 0) (hdf : R.obj.d f = 0) : R ⟶ adjoinOdd R f hf hdf :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap
        { toFun := fun a => OddExtension.mk' a 0
          map_add' := fun a b => OddExtension.ext rfl (add_zero (0 : R.obj.carrier)).symm
          map_smul' := fun c a => OddExtension.ext rfl (smul_zero c).symm }
        (OddExtension.ext rfl rfl) (fun a b => OddExtension.ext rfl
          (show (0 : R.obj.carrier) = 0 * b + twist R.obj a * 0 by simp))
      map_mem := fun ha => ⟨ha, zero_mem _⟩
      map_d := fun a => OddExtension.ext
        (show R.obj.d a = R.obj.d a + f * 0 by simp) (show (0 : R.obj.carrier) = -R.obj.d 0 by simp) }

end DerivedGeometry
