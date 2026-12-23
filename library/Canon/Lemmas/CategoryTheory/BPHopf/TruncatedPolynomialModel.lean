/-
The truncated polynomials in a primitive element over the field with three elements.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.RibbonUnit
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# A BP Hopf algebra with ribbon unit `1 + x²`

`H = 𝔽₃[x]/(x³)` with `x` primitive, the coefficient of `x²` as integral form, `x²` as integral
element, the ribbon unit `1 + x²` and the copairing `exp (x ⊗ x)`.  The integral form takes the
value one on the ribbon unit and minus one on its inverse, and contracts the copairing to `-x²`.
-/

noncomputable section

namespace CategoryTheory.BPHopfTruncated

open Polynomial TensorProduct MonoidalCategory
open scoped MonObj

/-- The field with three elements. -/
abbrev k : Type := ZMod 3

/-- The truncated polynomials `𝔽₃[x]/(x³)`. -/
abbrev H : Type := AdjoinRoot (X ^ 3 : k[X])

/-- The generator. -/
def x : H := AdjoinRoot.root _

/-- The cube of the generator vanishes. -/
theorem x_cube : x ^ 3 = 0 := by
  rw [x, ← AdjoinRoot.mk_X, ← map_pow]
  exact AdjoinRoot.mk_self

/-- Three is zero. -/
theorem three_eq_zero {A : Type*} [Ring A] [Algebra k A] : (3 : A) = 0 := by
  rw [← map_ofNat (algebraMap k A) 3, show (3 : k) = 0 by decide, map_zero]

/-- Two elements of cube zero have a sum of cube zero in characteristic three. -/
theorem add_cube {A : Type*} [CommRing A] [Algebra k A] {a b : A} (ha : a ^ 3 = 0)
    (hb : b ^ 3 = 0) : (a + b) ^ 3 = 0 := by
  linear_combination ha + hb + (a ^ 2 * b + a * b ^ 2) * three_eq_zero (A := A)

/-- Algebra maps out of `H` agree when they agree on the generator. -/
theorem algHom_ext' {A : Type*} [CommRing A] [Algebra k A] {f g : H →ₐ[k] A} (h : f x = g x) :
    f = g :=
  AdjoinRoot.algHom_ext h

/-- The comultiplication. -/
def comulHom : H →ₐ[k] H ⊗[k] H :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k (H ⊗[k] H)) (x ⊗ₜ 1 + 1 ⊗ₜ x) (by
    simp [add_cube, Algebra.TensorProduct.tmul_pow, x_cube])

/-- The counit. -/
def counitHom : H →ₐ[k] k :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k k) 0 (by simp)

/-- The antipode. -/
def antipodeHom : H →ₐ[k] H :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k H) (-x) (by
    rw [eval₂_X_pow]; linear_combination -x_cube)

/-- The value of the comultiplication at the generator. -/
theorem comulHom_x : comulHom x = x ⊗ₜ 1 + 1 ⊗ₜ x := AdjoinRoot.liftAlgHom_root ..

/-- The value of the counit at the generator. -/
theorem counitHom_x : counitHom x = 0 := AdjoinRoot.liftAlgHom_root ..

/-- The value of the antipode at the generator. -/
theorem antipodeHom_x : antipodeHom x = -x := AdjoinRoot.liftAlgHom_root ..

/-- The bialgebra. -/
@[instance_reducible]
def bialgebra : Bialgebra k H :=
  Bialgebra.ofAlgHom comulHom counitHom
    (algHom_ext' (by simp [comulHom_x, Algebra.TensorProduct.one_def, add_tmul, tmul_add, add_assoc]))
    (algHom_ext' (by simp [comulHom_x, counitHom_x]))
    (algHom_ext' (by simp [comulHom_x, counitHom_x]))

attribute [local instance] bialgebra

/-- The value of the coproduct at the generator. -/
theorem comul_x : Coalgebra.comul (R := k) x = x ⊗ₜ 1 + 1 ⊗ₜ x := comulHom_x

/-- The value of the counit of the bialgebra at the generator. -/
theorem counit_x : Coalgebra.counit (R := k) x = 0 := counitHom_x

/-- The Hopf algebra. -/
@[instance_reducible]
def hopfAlgebra : HopfAlgebra k H :=
  HopfAlgebra.ofAlgHom antipodeHom
    (algHom_ext' (by
      simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_x, counit_x]
      change antipodeHom x * 1 + antipodeHom 1 * x = 0
      simp [antipodeHom_x]))
    (algHom_ext' (by
      simp [Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, comul_x, counit_x]
      simp [antipodeHom_x]))

attribute [local instance] hopfAlgebra

/-- The antipode negates the generator. -/
theorem antipode_x : HopfAlgebra.antipode k x = -x := antipodeHom_x

/-- The cubic is monic. -/
theorem monic_cube : (X ^ 3 : k[X]).Monic := monic_X_pow 3

/-- The coefficient of `x ^ 2`. -/
def top : H →ₗ[k] k := (lcoeff k 2).comp (AdjoinRoot.modByMonicHom monic_cube)

/-- The values of the coefficient of `x ^ 2`. -/
theorem top_pow {n : ℕ} (hn : n < 3) : top (x ^ n) = if n = 2 then 1 else 0 := by
  rw [x, ← AdjoinRoot.mk_X, ← map_pow]
  change ((X ^ n : k[X]) %ₘ X ^ 3).coeff 2 = _
  rw [(modByMonic_eq_self_iff monic_cube).2 (by
    rw [degree_X_pow, degree_X_pow]; exact_mod_cast hn), coeff_X_pow]
  simp [eq_comm]

/-- Linear maps out of `H` agree when they agree at `1`, `x` and `x ^ 2`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : H →ₗ[k] M}
    (h : ∀ n < 3, f (x ^ n) = g (x ^ n)) : f = g :=
  (AdjoinRoot.powerBasis' monic_cube).basis.ext fun i => by
    rw [PowerBasis.basis_eq_pow]
    exact h i (i.isLt.trans_eq (natDegree_X_pow 3))

/-- The truncated exponential `exp (x ⊗ x)`. -/
def expTensor : H ⊗[k] H := 1 + x ⊗ₜ x - (x ⊗ₜ x) ^ 2

/-- The ribbon unit `1 + x ^ 2`. -/
def theta : Hˣ where
  val := 1 + x ^ 2
  inv := 1 - x ^ 2
  val_inv := by linear_combination (-x) * x_cube
  inv_val := by linear_combination (-x) * x_cube

/-- The data of the model. -/
def data : RibbonUnit k H where
  v := theta
  W := expTensor
  lam := top
  Lam := x ^ 2
  cocomm a := by
    refine LinearMap.congr_fun (linearMap_ext (f := (TensorProduct.comm k H H).toLinearMap ∘ₗ
      Coalgebra.comul) (g := Coalgebra.comul) fun n hn => ?_) a
    interval_cases n <;>
      simp [comul_x, sq, add_mul, mul_add, Algebra.TensorProduct.one_def] <;>
      abel
  W_eq := by
    change expTensor = ((1 + x ^ 2) ⊗ₜ[k] (1 + x ^ 2)) * Coalgebra.comul (1 - x ^ 2)
    rw [map_sub, Bialgebra.comul_one, Bialgebra.comul_pow, comul_x, expTensor]
    have h1 : ((1 + x ^ 2) ⊗ₜ[k] (1 + x ^ 2)) = (1 + (x ⊗ₜ[k] (1 : H)) ^ 2) *
        (1 + ((1 : H) ⊗ₜ[k] x) ^ 2) := by
      simp [Algebra.TensorProduct.tmul_pow, add_tmul, tmul_add, Algebra.TensorProduct.one_def,
        mul_add, add_mul]
    rw [h1, show x ⊗ₜ[k] x = (x ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] x) by simp]
    have ha : (x ⊗ₜ[k] (1 : H)) ^ 3 = 0 := by simp [Algebra.TensorProduct.tmul_pow, x_cube]
    have hb : ((1 : H) ⊗ₜ[k] x) ^ 3 = 0 := by simp [Algebra.TensorProduct.tmul_pow, x_cube]
    generalize x ⊗ₜ[k] (1 : H) = a at ha ⊢
    generalize (1 : H) ⊗ₜ[k] x = b at hb ⊢
    linear_combination (a + 2 * b + 2 * b ^ 3 + a * b ^ 2) * ha +
      (b + 2 * a + a ^ 2 * b) * hb + (a * b) * three_eq_zero (A := H ⊗[k] H)
  W_comul := by
    simp only [expTensor, map_add, map_sub, map_one, map_pow, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_x, tmul_add,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    have ha : (x ⊗ₜ[k] (x ⊗ₜ[k] (1 : H))) ^ 3 = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, x_cube]
    have hab : (x ⊗ₜ[k] (x ⊗ₜ[k] (1 : H))) ^ 2 * (x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x)) = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, ← pow_succ, x_cube]
    have hba : (x ⊗ₜ[k] (x ⊗ₜ[k] (1 : H))) * (x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x)) ^ 2 = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, ← pow_succ', x_cube]
    generalize x ⊗ₜ[k] (x ⊗ₜ[k] (1 : H)) = a at ha hab hba ⊢
    generalize x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x) = b at hab hba ⊢
    linear_combination hba + hab - b * hab -
      (a * b) * three_eq_zero (A := H ⊗[k] (H ⊗[k] H))
  W_antipode_left := by
    have hu : (x ⊗ₜ[k] x) ^ 3 = 0 := by simp [Algebra.TensorProduct.tmul_pow, x_cube]
    simp only [expTensor, map_add, map_sub, map_one, map_pow, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, HopfAlgebra.antipodeAlgHom_apply, antipode_x, neg_tmul]
    generalize x ⊗ₜ[k] x = u at hu ⊢
    linear_combination u * hu - u ^ 2 * three_eq_zero (A := H ⊗[k] H)
  W_antipode_right := by
    have hu : (x ⊗ₜ[k] x) ^ 3 = 0 := by simp [Algebra.TensorProduct.tmul_pow, x_cube]
    simp only [expTensor, map_add, map_sub, map_one, map_pow, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, HopfAlgebra.antipodeAlgHom_apply, antipode_x, tmul_neg]
    generalize x ⊗ₜ[k] x = u at hu ⊢
    linear_combination u * hu - u ^ 2 * three_eq_zero (A := H ⊗[k] H)
  counit_v := by simp [theta, counit_x]
  antipode_v := by
    change antipodeHom (1 + x ^ 2) = 1 + x ^ 2
    simp [antipodeHom_x]
  comul_lam a := by
    refine LinearMap.congr_fun (linearMap_ext
      (f := (TensorProduct.rid k H).toLinearMap ∘ₗ LinearMap.lTensor H top ∘ₗ Coalgebra.comul)
      (g := Algebra.linearMap k H ∘ₗ top) fun n hn => ?_) a
    have h0 : top 1 = 0 := by simpa using top_pow (n := 0) (by norm_num)
    have h1 : top x = 0 := by simpa using top_pow (n := 1) (by norm_num)
    have h2 : top (x * x) = 1 := by simpa [sq] using top_pow (n := 2) (by norm_num)
    interval_cases n <;>
      simp [comul_x, sq, add_mul, mul_add, Algebra.TensorProduct.one_def,
        h0, h1, h2]
  Lam_mul a := by
    refine LinearMap.congr_fun (linearMap_ext (f := LinearMap.mulLeft k (x ^ 2))
      (g := (Coalgebra.counit (R := k) (A := H)).smulRight (x ^ 2)) fun n hn => ?_) a
    interval_cases n <;>
      simp [counit_x, ← pow_succ, ← pow_add, x_cube, pow_succ x 3]
  lam_Lam := by simpa using top_pow (n := 2) (by norm_num)
  antipode_Lam := by
    change antipodeHom (x ^ 2) = x ^ 2
    simp [antipodeHom_x]
  antipode_antipode a := by
    change (antipodeHom.comp antipodeHom) a = AlgHom.id k H a
    congr 1
    exact algHom_ext' (by simp [antipodeHom_x])
  lam_antipode a := by
    refine LinearMap.congr_fun (linearMap_ext (f := top ∘ₗ antipodeHom.toLinearMap) (g := top)
      fun n hn => ?_) a
    have h1 : top x = 0 := by simpa using top_pow (n := 1) (by norm_num)
    interval_cases n <;> simp [antipodeHom_x, h1]

attribute [local instance] moduleHopf

/-- The BP Hopf algebra. -/
def model : BPHopfObj (ModuleCat.of k H) := data.bpHopf

/-- The integral form takes the value one on the ribbon unit and not on its inverse. -/
theorem model_values :
    η[ModuleCat.of k H] ≫ model.ribbon.hom ≫ model.integral = 𝟙 (𝟙_ (ModuleCat.{0} k)) ∧
      η[ModuleCat.of k H] ≫ model.ribbon.inv ≫ model.integral ≠ 𝟙 (𝟙_ (ModuleCat.{0} k)) := by
  have h0 : top 1 = 0 := by simpa using top_pow (n := 0) (by norm_num)
  have h2 : top (x ^ 2) = 1 := by simpa using top_pow (n := 2) (by norm_num)
  refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_), fun h => ?_⟩
  · change top ((1 + x ^ 2) * algebraMap k H 1) = 1
    rw [map_one, mul_one, map_add, h0, h2, zero_add]
  · have h' : top ((1 - x ^ 2) * algebraMap k H 1) = 1 :=
      congrArg (fun f : 𝟙_ (ModuleCat.{0} k) ⟶ 𝟙_ (ModuleCat.{0} k) => f.hom (1 : k)) h
    rw [map_one, mul_one, map_sub, h0, h2, zero_sub] at h'
    exact absurd h' (by decide)

/-- Contracting the copairing with the integral form does not give the integral element. -/
theorem model_contraction_ne :
    model.copairing ≫ model.integral ▷ ModuleCat.of k H ≫ (λ_ (ModuleCat.of k H)).hom ≠
      model.cointegral := fun h => by
  have h' : top ((TensorProduct.lid k H) (LinearMap.rTensor H top ((1 : k) • expTensor))) =
      top ((1 : k) • x ^ 2) :=
    congrArg (fun f : 𝟙_ (ModuleCat.{0} k) ⟶ ModuleCat.of k H => top (f.hom (1 : k))) h
  have h0 : top 1 = 0 := by simpa using top_pow (n := 0) (by norm_num)
  have h1 : top x = 0 := by simpa using top_pow (n := 1) (by norm_num)
  have h2 : top (x ^ 2) = 1 := by simpa using top_pow (n := 2) (by norm_num)
  simp [expTensor, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def, h0, h1, h2] at h'
  exact absurd h' (by decide)

end CategoryTheory.BPHopfTruncated

end
