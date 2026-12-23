/-
The twist of the tensor square of the truncated quantum group by a Cartan factor.
-/
import Canon.Bridge.Proofs.HenningsSmall.GradedAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The twist of a tensor square by a Cartan factor

In the small quantum group the Cartan factor `q^(-c H⊗H/2)` moves past a tensor `a ⊗ b` of
homogeneous elements of degrees `d` and `e` as `q^(-2cde) a K^(-ce) ⊗ b K^(-cd)`.  The rule makes
sense in `U' ⊗ U'`, where `K^ℓ` is free, and is there an algebra endomorphism `φ_c`.

## Main results

* `UqSl2.pairTwist`: the endomorphism `φ_c` of `U' ⊗ U'`.
* `UqSl2.pairTwist_tmul`: its value on homogeneous tensors.
-/

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

open TruncU

variable (q ℓ) in
/-- The powers `n ↦ K^(cn)` of `K`. -/
def kPow (c : ℤ) : Multiplicative ℤ →* TruncU q ℓ :=
  (Units.coeHom (TruncU q ℓ)).comp (zpowersHom (TruncU q ℓ)ˣ (kUnit q ℓ ^ c))

/-- The value of `kPow`. -/
theorem kPow_ofAdd (c n : ℤ) :
    kPow q ℓ c (Multiplicative.ofAdd n) =
      ((kUnit q ℓ ^ (c * n) : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
  simp [kPow, zpowersHom_apply, zpow_mul]

variable (q ℓ) in
/-- The map `a ↦ a ⊗ K^(cd)` for `a` of degree `d`. -/
def gradeLeft (c : ℤ) : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
  (AddMonoidAlgebra.liftNCAlgHom Algebra.TensorProduct.includeLeft
    ((Algebra.TensorProduct.includeRight : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ)
      |>.toMonoidHom.comp (kPow q ℓ c))
    fun a n => by simp [Commute, SemiconjBy]).comp (grade q ℓ)

variable (q ℓ) in
/-- The map `b ↦ K^(ce) ⊗ b` for `b` of degree `e`. -/
def gradeRight (c : ℤ) : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
  (AddMonoidAlgebra.liftNCAlgHom Algebra.TensorProduct.includeRight
    ((Algebra.TensorProduct.includeLeft : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ)
      |>.toMonoidHom.comp (kPow q ℓ c))
    fun a n => by simp [Commute, SemiconjBy]).comp (grade q ℓ)

/-- `gradeLeft` on a homogeneous element. -/
theorem gradeLeft_of_isHom (c : ℤ) {d : ℤ} {a : TruncU q ℓ} (ha : IsHom d a) :
    gradeLeft q ℓ c a = a ⊗ₜ[k] ((kUnit q ℓ ^ (c * d) : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
  rw [gradeLeft, AlgHom.comp_apply, show grade q ℓ a = _ from ha]
  simp [AddMonoidAlgebra.liftNCAlgHom, kPow_ofAdd]

/-- `gradeRight` on a homogeneous element. -/
theorem gradeRight_of_isHom (c : ℤ) {e : ℤ} {b : TruncU q ℓ} (hb : IsHom e b) :
    gradeRight q ℓ c b = ((kUnit q ℓ ^ (c * e) : (TruncU q ℓ)ˣ) : TruncU q ℓ) ⊗ₜ[k] b := by
  rw [gradeRight, AlgHom.comp_apply, show grade q ℓ b = _ from hb]
  simp [AddMonoidAlgebra.liftNCAlgHom, kPow_ofAdd]

variable [IsSmallRoot q ℓ]

/-- The two graded maps have commuting images. -/
theorem commute_gradeLeft_gradeRight (hℓ : 2 ≤ ℓ) (c : ℤ) (a b : TruncU q ℓ) :
    Commute (gradeLeft q ℓ c a) (gradeRight q ℓ c b) := by
  refine induction_on_hom (p := fun a => Commute (gradeLeft q ℓ c a) (gradeRight q ℓ c b)) a
    (by simp) (fun d a ha => ?_) fun y z hy hz => by rw [map_add]; exact hy.add_left hz
  refine induction_on_hom (p := fun b => Commute (gradeLeft q ℓ c a) (gradeRight q ℓ c b)) b
    (by simp) (fun e b hb => ?_) fun y z hy hz => by rw [map_add]; exact hy.add_right hz
  show _ = _
  rw [gradeLeft_of_isHom c ha, gradeRight_of_isHom c hb, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ha.K_zpow_mul hℓ (c * e), hb.K_zpow_mul hℓ (c * d),
    ← smul_tmul', tmul_smul]
  congr 2
  ring

variable (q ℓ) in
/-- The twist `φ_c` of `U' ⊗ U'` by the Cartan factor `q^(-c H⊗H/2)`. -/
def pairTwist (hℓ : 2 ≤ ℓ) (c : ℤ) :
    TruncU q ℓ ⊗[k] TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
  Algebra.TensorProduct.lift (gradeLeft q ℓ (-c)) (gradeRight q ℓ (-c))
    fun a b => commute_gradeLeft_gradeRight hℓ (-c) a b

/-- `φ_c (a ⊗ b) = q^(-2cde) a K^(-ce) ⊗ b K^(-cd)` for `a`, `b` of degrees `d`, `e`. -/
theorem pairTwist_tmul (hℓ : 2 ≤ ℓ) (c : ℤ) {d e : ℤ} {a b : TruncU q ℓ} (ha : IsHom d a)
    (hb : IsHom e b) :
    pairTwist q ℓ hℓ c (a ⊗ₜ[k] b) = (q : k) ^ (-(2 * c * d * e)) •
      ((a * ((kUnit q ℓ ^ (-(c * e)) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) ⊗ₜ[k]
        (b * ((kUnit q ℓ ^ (-(c * d)) : (TruncU q ℓ)ˣ) : TruncU q ℓ))) := by
  rw [pairTwist, Algebra.TensorProduct.lift_tmul, gradeLeft_of_isHom _ ha,
    gradeRight_of_isHom _ hb, Algebra.TensorProduct.tmul_mul_tmul, hb.K_zpow_mul hℓ (-c * d),
    tmul_smul, neg_mul, neg_mul]
  congr 2
  ring

end UqSl2

end
