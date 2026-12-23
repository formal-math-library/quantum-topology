import Canon.ClassicalLanglands.LieRinehartDeRham
import Canon.Lemmas.FurtherNotions.LanglandsTests.CartanFormula
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Ring

/-!
# Tests for flat connections over Lie–Rinehart rings and their de Rham differential

The functions under the derivations are the basic flat connection. The differential is given by the
alternating formula, and is compared with the exterior derivative of polynomial forms on the line
and the plane. The Lie derivatives satisfy the rules for brackets, multiples and contractions, and
send `a dg` to `x(a) dg + a d(x(g))`. Both operators are determined by their values on functions and
Cartan's rules. For a Lie algebra that acts on the scalars by zero, the differential is the
coboundary of Mathlib. The exponential on the line is a flat connection without flat sections.
-/

namespace ClassicalLanglands.LieRinehartDeRhamSanity

open Matrix (vecCons)

open DeRhamForm

universe u v w

section Functions

/-- The functions form a flat connection over their derivations. -/
theorem functions_isFlatConnection (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    IsFlatConnection A (Derivation R A A) A where
  smul_lie a x n := rfl
  lie_smul x a n := by
    simp only [smul_eq_mul, LieRinehartRing.leibniz_mul_right]
    ring

/-- The polynomials under their derivations are a flat connection, although two derivations need
not commute. -/
theorem polynomials_isFlatConnection :
    IsFlatConnection (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (Polynomial ℚ) :=
  functions_isFlatConnection ℚ (Polynomial ℚ)

/-- The derivations of the line do not form a flat connection under their bracket: it satisfies the
Leibniz rule, but is not linear in the derivation that acts. -/
theorem bracket_not_isFlatConnection :
    ¬ IsFlatConnection (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
      (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) := fun h => by
  have e := DFunLike.congr_fun
    (h.smul_lie Polynomial.X Polynomial.derivative' Polynomial.derivative') Polynomial.X
  rw [lie_self, smul_zero, Derivation.commutator_apply] at e
  simp at e

/-- The polynomials with derivations acting by zero: linear over the ring in the derivation, but
without the Leibniz rule. -/
def ZeroAction : Type := Polynomial ℚ

noncomputable section

local instance : AddCommGroup ZeroAction := inferInstanceAs (AddCommGroup (Polynomial ℚ))

local instance : Module (Polynomial ℚ) ZeroAction :=
  inferInstanceAs (Module (Polynomial ℚ) (Polynomial ℚ))

local instance : LieRingModule (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) ZeroAction where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- The zero action is not a connection. -/
theorem zeroAction_not_isFlatConnection :
    ¬ IsFlatConnection (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
      ZeroAction := fun h => by
  have e := h.lie_smul Polynomial.derivative' Polynomial.X (show Polynomial ℚ from 1)
  change (0 : Polynomial ℚ) = Polynomial.derivative Polynomial.X * 1 + Polynomial.X * 0 at e
  simp at e

end

end Functions

section Formulas

variable (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] (N : Type w) [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- Flatness: the action of a bracket is the commutator of the actions. -/
theorem curvature_zero (x y : L) (n : N) : ⁅⁅x, y⁆, n⁆ = ⁅x, ⁅y, n⁆⁆ - ⁅y, ⁅x, n⁆⁆ :=
  lie_lie x y n

/-- In degree zero the differential is the covariant derivative. -/
theorem diff_zero_apply (x : L) (θ : L [⋀^Fin 0]→ₗ[A] N) :
    diff 0 θ ![x] = ⁅x, θ ![]⁆ := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff_zero, lieDeriv_zero_apply]

/-- The Lie derivative of a one-form. -/
theorem lieDeriv_one_apply (x y : L) (θ : L [⋀^Fin 1]→ₗ[A] N) :
    lieDeriv 1 x θ ![y] = ⁅x, θ ![y]⁆ - θ ![⁅x, y⁆] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_lieDeriv, AlternatingMap.sub_apply,
    lieDeriv_zero_apply]
  rfl

/-- The Lie derivative of a two-form is the derivation extending the action and the bracket. -/
theorem lieDeriv_two_apply (x y z : L) (θ : L [⋀^Fin 2]→ₗ[A] N) :
    lieDeriv 2 x θ ![y, z] =
      ⁅x, θ ![y, z]⁆ - θ ![⁅x, y⁆, z] - θ ![y, ⁅x, z⁆] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_lieDeriv, AlternatingMap.sub_apply,
    lieDeriv_one_apply]
  simp only [AlternatingMap.curryLeft_apply_apply]
  abel

/-- The differential of a one-form by the alternating formula. -/
theorem diff_one_apply (x y : L) (θ : L [⋀^Fin 1]→ₗ[A] N) :
    diff 1 θ ![x, y] = ⁅x, θ ![y]⁆ - ⁅y, θ ![x]⁆ - θ ![⁅x, y⁆] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff, AlternatingMap.sub_apply,
    lieDeriv_one_apply, diff_zero_apply]
  simp only [AlternatingMap.curryLeft_apply_apply]
  abel

/-- The differential of a two-form by the alternating formula. -/
theorem diff_two_apply (x y z : L) (θ : L [⋀^Fin 2]→ₗ[A] N) :
    diff 2 θ ![x, y, z] =
      ⁅x, θ ![y, z]⁆ - ⁅y, θ ![x, z]⁆ + ⁅z, θ ![x, y]⁆ -
        θ ![⁅x, y⁆, z] - θ ![y, ⁅x, z⁆] + θ ![x, ⁅y, z⁆] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff, AlternatingMap.sub_apply,
    lieDeriv_two_apply, diff_one_apply]
  simp only [AlternatingMap.curryLeft_apply_apply]
  abel

/-- The Lie derivative of a form of any degree on a tuple: the derivative of the value less the
values at the tuples with one entry replaced by its bracket. -/
theorem lieDeriv_tuple {p : ℕ} (x : L) (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin p → L) :
    lieDeriv p x θ v = ⁅x, θ v⁆ - ∑ i, θ (Function.update v i ⁅x, v i⁆) :=
  FurtherNotions.LanglandsTests.lieDeriv_apply x θ v

/-- The alternating formula for the differential in every positive degree. The pair `(i, j)` of the
second sum stands for the entries `i` and `j + 1`. -/
theorem diff_tuple {p : ℕ} (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 2) → L) :
    diff (p + 1) θ v = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, θ (i.removeNth v)⁆ -
      ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        θ (vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) :=
  FurtherNotions.LanglandsTests.diff_apply θ v

/-- The differential squares to zero. -/
theorem diff_sq (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin (p + 2) → L) :
    diff (p + 1) (diff p θ) v = 0 := by
  rw [diff_diff]
  rfl

/-- The differential commutes with the Lie derivatives. -/
theorem diff_lieDeriv (p : ℕ) (x : L) (θ : L [⋀^Fin p]→ₗ[A] N) :
    diff p (lieDeriv p x θ) = lieDeriv (p + 1) x (diff p θ) :=
  (lieDeriv_diff p x θ).symm

/-- The Lie derivative along a bracket is the commutator of the Lie derivatives. -/
theorem lieDeriv_bracket (p : ℕ) (x y : L) (θ : L [⋀^Fin p]→ₗ[A] N) :
    lieDeriv p ⁅x, y⁆ θ = lieDeriv p x (lieDeriv p y θ) - lieDeriv p y (lieDeriv p x θ) :=
  lieDeriv_lie p x y θ

/-- The Leibniz rule for a function times a form. -/
theorem lieDeriv_smul_form (p : ℕ) (x : L) (a : A) (θ : L [⋀^Fin p]→ₗ[A] N) :
    lieDeriv p x (a • θ) = ⁅x, a⁆ • θ + a • lieDeriv p x θ :=
  lieDeriv_smul p x a θ

/-- The Lie derivative along `a x` differs from `a L_x` by `da ∧ ι_x`, here on a one-form. -/
theorem lieDeriv_smul_vector_one (a : A) (x y : L) (θ : L [⋀^Fin 1]→ₗ[A] N) :
    lieDeriv 1 (a • x) θ ![y] = a • lieDeriv 1 x θ ![y] + ⁅y, a⁆ • θ ![x] := by
  rw [lieDeriv_one_apply, lieDeriv_one_apply, IsFlatConnection.smul_lie, lie_smul_left]
  have h : ∀ (b : A) (z : L), θ ![b • z] = b • θ ![z] := fun b z => by
    simpa using θ.map_vecCons_smul ![] b z
  have h' : ∀ (z z' : L), θ ![z - z'] = θ ![z] - θ ![z'] := fun z z' => by
    have := θ.map_vecCons_add ![] (z - z') z'
    rw [sub_add_cancel] at this
    exact eq_sub_of_add_eq this.symm
  rw [h', h, h, smul_sub]
  abel

/-- Cartan's formula `L_x = ι_x d + d ι_x`. -/
theorem lieDeriv_eq_cartan (p : ℕ) (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) :
    lieDeriv (p + 1) x θ = (diff (p + 1) θ).curryLeft x + diff p (θ.curryLeft x) :=
  (sub_eq_iff_eq_add.1 (curryLeft_diff p x θ).symm)

/-- The Lie derivatives are the only operators that extend the action on functions and satisfy
`ι_y L_x = L_x ι_y - ι_[x,y]`. -/
theorem lieDeriv_unique (D : ∀ p : ℕ, L → (L [⋀^Fin p]→ₗ[A] N) → (L [⋀^Fin p]→ₗ[A] N))
    (h0 : ∀ x θ, D 0 x θ ![] = ⁅x, θ ![]⁆)
    (h : ∀ p x y (θ : L [⋀^Fin (p + 1)]→ₗ[A] N),
      (D (p + 1) x θ).curryLeft y = D p x (θ.curryLeft y) - θ.curryLeft ⁅x, y⁆) :
    ∀ p x θ, D p x θ = lieDeriv p x θ
  | 0, x, θ => ext_zero ((h0 x θ).trans (lieDeriv_zero_apply x θ).symm)
  | p + 1, x, θ => AlternatingMap.ext_curryLeft fun y => by
    rw [h, curryLeft_lieDeriv, lieDeriv_unique D h0 h p]

/-- The differentials are the only operators that send a function to its covariant derivative and
satisfy Cartan's formula `L_x = ι_x d + d ι_x`. -/
theorem diff_unique (D : ∀ p : ℕ, (L [⋀^Fin p]→ₗ[A] N) → (L [⋀^Fin (p + 1)]→ₗ[A] N))
    (h0 : ∀ x θ, D 0 θ ![x] = ⁅x, θ ![]⁆)
    (h : ∀ p x (θ : L [⋀^Fin (p + 1)]→ₗ[A] N),
      lieDeriv (p + 1) x θ = (D (p + 1) θ).curryLeft x + D p (θ.curryLeft x)) :
    ∀ p θ, D p θ = diff p θ
  | 0, θ => AlternatingMap.ext_curryLeft fun x => ext_zero
    ((h0 x θ).trans (diff_zero_apply A L N x θ).symm)
  | p + 1, θ => AlternatingMap.ext_curryLeft fun x => by
    rw [curryLeft_diff, h, diff_unique D h0 h p, add_sub_cancel_right]

/-- The Leibniz rule `d(aθ) = da ∧ θ + a dθ`, here on a one-form. -/
theorem diff_smul_one (a : A) (x y : L) (θ : L [⋀^Fin 1]→ₗ[A] N) :
    diff 1 (a • θ) ![x, y] = ⁅x, a⁆ • θ ![y] - ⁅y, a⁆ • θ ![x] + a • diff 1 θ ![x, y] := by
  rw [diff_one_apply, diff_one_apply]
  simp only [AlternatingMap.smul_apply, IsFlatConnection.lie_smul, smul_sub]
  abel

end Formulas

section LieAlgebra

variable (R : Type u) [CommRing R] (𝔤 : Type v) [LieRing 𝔤] [LieAlgebra R 𝔤] (M : Type w)
  [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M]

/-- A Lie algebra acts on its scalars by zero. -/
abbrev zeroAnchor : LieRingModule 𝔤 R where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] zeroAnchor

/-- A Lie algebra over a ring is a Lie–Rinehart ring with zero anchor. -/
theorem lieAlgebra_isLieRinehart : LieRinehartRing R 𝔤 where
  lie_smul_eq_mul' a _ _ := (mul_zero a).symm
  leibniz_mul_right' _ a b := by
    change (0 : R) = a • 0 + 0 * b
    simp
  leibniz_smul_right' x y a := by
    change ⁅x, a • y⁆ = a • ⁅x, y⁆ + (0 : R) • y
    simp

attribute [local instance] lieAlgebra_isLieRinehart

/-- The modules over a Lie algebra are its flat connections. -/
theorem lieModule_isFlatConnection : IsFlatConnection R 𝔤 M where
  smul_lie := smul_lie
  lie_smul x a n := by
    change ⁅x, a • n⁆ = (0 : R) • n + a • ⁅x, n⁆
    simp

attribute [local instance] lieModule_isFlatConnection

/-- On the one-cochains of a Lie algebra the differential is the coboundary of Mathlib. -/
theorem lieAlgebra_diff_one (f : 𝔤 →ₗ[R] M) (x y : 𝔤) :
    diff 1 (AlternatingMap.ofSubsingleton R 𝔤 M (0 : Fin 1) f) ![x, y] =
      LieModule.Cohomology.d₁₂ R 𝔤 M f x y := by
  rw [diff_one_apply]
  rfl

/-- On the two-cochains of a Lie algebra the differential is the coboundary of Mathlib. -/
theorem lieAlgebra_diff_two (θ : 𝔤 [⋀^Fin 2]→ₗ[R] M) (c : LieModule.Cohomology.twoCochain R 𝔤 M)
    (h : ∀ x y, θ ![x, y] = c x y) (x y z : 𝔤) :
    diff 2 θ ![x, y, z] = LieModule.Cohomology.d₂₃ R 𝔤 M c x y z := by
  rw [diff_two_apply, LieModule.Cohomology.d₂₃_apply, h, h, h, h, h, h,
    ← LieModule.Cohomology.twoCochain_skew c y ⁅x, z⁆,
    ← LieModule.Cohomology.twoCochain_skew c x ⁅y, z⁆]
  abel

end LieAlgebra

section Exponential

noncomputable section

/-- The derivative of `f e^{cX}` along a derivation of the line, divided by `e^{cX}`. -/
def twisted (c : ℚ) (x : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (f : Polynomial ℚ) :
    Polynomial ℚ :=
  x f + Polynomial.C c * x Polynomial.X * f

/-- The multiples `f e^{cX}` of an exponential on the line, read as the polynomials `f`. -/
def Exponential (_ : ℚ) : Type := Polynomial ℚ

variable (c : ℚ)

local instance : AddCommGroup (Exponential c) := inferInstanceAs (AddCommGroup (Polynomial ℚ))

local instance : Module (Polynomial ℚ) (Exponential c) :=
  inferInstanceAs (Module (Polynomial ℚ) (Polynomial ℚ))

local instance : LieRingModule (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (Exponential c) where
  bracket := twisted c
  add_lie x y (f : Polynomial ℚ) := by
    change twisted c (x + y) f = twisted c x f + twisted c y f
    simp only [twisted, Derivation.add_apply]
    ring
  lie_add x (f g : Polynomial ℚ) := by
    change twisted c x (f + g) = twisted c x f + twisted c x g
    simp only [twisted, map_add]
    ring
  leibniz_lie x y (f : Polynomial ℚ) := by
    change twisted c x (twisted c y f) = twisted c ⁅x, y⁆ f + twisted c y (twisted c x f)
    have h : ∀ z : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ), z (Polynomial.C c) = 0 :=
      fun z => z.map_algebraMap c
    simp only [twisted, Derivation.commutator_apply, map_add, Derivation.leibniz, h, smul_eq_mul]
    ring

/-- The exponential is a flat connection. -/
theorem exponential_isFlatConnection :
    IsFlatConnection (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
      (Exponential c) where
  smul_lie a x (f : Polynomial ℚ) := by
    change twisted c (a • x) f = a * twisted c x f
    simp only [twisted, Derivation.smul_apply, smul_eq_mul]
    ring
  lie_smul x a (f : Polynomial ℚ) := by
    change twisted c x (a * f) = x a * f + a * twisted c x f
    simp only [twisted, Derivation.leibniz, smul_eq_mul]
    ring

attribute [local instance] exponential_isFlatConnection

lemma eq_zero_of_twisted {c : ℚ} (hc : c ≠ 0) (f : Polynomial ℚ)
    (h : twisted c Polynomial.derivative' f = 0) : f = 0 := by
  by_contra hf
  have e := congrArg (fun g : Polynomial ℚ => g.coeff f.natDegree) h
  simp [twisted, Polynomial.coeff_derivative, hc, hf] at e

/-- On the line, `d(f e^{cX})` vanishes only for `f = 0` if `c` is not zero. -/
theorem exponential_diff_injective (hc : c ≠ 0) (f : Exponential c)
    (h : diff 0 (ofElem (A := Polynomial ℚ) (L := Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) f) =
      0) : f = 0 := by
  have e := diff_zero_apply (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
    (Exponential c) Polynomial.derivative' (ofElem f)
  rw [h, AlternatingMap.zero_apply, AlternatingMap.constOfIsEmpty_apply] at e
  exact eq_zero_of_twisted hc f e.symm

end

end Exponential

noncomputable section

attribute [local instance] functions_isFlatConnection

/-- The one-form `a dg` on the derivations of an algebra. -/
def oneForm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (a g : A) :
    Derivation R A A [⋀^Fin 1]→ₗ[A] A :=
  AlternatingMap.ofSubsingleton A (Derivation R A A) A (0 : Fin 1)
    { toFun := fun D => a * D g
      map_add' := fun D E => mul_add a (D g) (E g)
      map_smul' := fun c D => mul_left_comm a c (D g) }

lemma bracket_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (a : A) : ⁅D, a⁆ = D a :=
  rfl

/-- On the line, the differential of `x²` is `2x` on the coordinate derivation. -/
theorem line_diff_sq :
    diff 0 (ofElem (A := Polynomial ℚ) (L := Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) (Polynomial.X ^ 2))
      ![Polynomial.derivative'] = (2 * Polynomial.X : Polynomial ℚ) := by
  refine (diff_zero_apply (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
    (Polynomial ℚ) _ _).trans ?_
  simp only [bracket_apply, AlternatingMap.constOfIsEmpty_apply, Polynomial.derivative'_apply]
  simp [Polynomial.derivative_pow, map_ofNat]

/-- On the line, the differential of `x` is not zero. -/
theorem line_diff_ne_zero :
    diff 0 (ofElem (A := Polynomial ℚ) (L := Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
      (Polynomial.X : Polynomial ℚ)) ≠ 0 := by
  intro h
  have e := DFunLike.congr_fun h ![Polynomial.derivative']
  replace e := (diff_zero_apply (Polynomial ℚ) (Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
    (Polynomial ℚ) _ _).symm.trans e
  simp at e

lemma oneForm_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (a g : A)
    (D : Derivation R A A) : oneForm (R := R) a g ![D] = a * D g :=
  rfl

/-- On the plane, `d(x dy)` takes the value `1` on the two coordinate derivations. -/
theorem plane_diff_x_dy :
    diff 1 (oneForm (R := ℚ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1))
      ![MvPolynomial.pderiv 0, MvPolynomial.pderiv 1] = 1 := by
  rw [diff_one_apply, oneForm_apply, oneForm_apply, oneForm_apply, bracket_apply, bracket_apply,
    Derivation.commutator_apply]
  simp [MvPolynomial.pderiv_X]

/-- The Lie derivative of the one-form `a dg` along `x` is `x(a) dg + a d(x(g))`. -/
theorem lieDeriv_oneForm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : Derivation R A A) (a g : A) :
    lieDeriv 1 x (oneForm (R := R) a g) = oneForm (x a) g + oneForm a (x g) := by
  ext v
  obtain ⟨D, rfl⟩ : ∃ D, v = ![D] := ⟨v 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  rw [lieDeriv_one_apply, AlternatingMap.add_apply, oneForm_apply, oneForm_apply, oneForm_apply,
    oneForm_apply, bracket_apply, Derivation.commutator_apply, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- On the line, the Lie derivative of `x² dx` along `d/dx` is `2x dx`. -/
theorem line_lieDeriv :
    lieDeriv 1 Polynomial.derivative' (oneForm (R := ℚ) (Polynomial.X ^ 2) Polynomial.X) =
      oneForm (R := ℚ) (2 * Polynomial.X : Polynomial ℚ) Polynomial.X := by
  rw [lieDeriv_oneForm]
  ext v
  simp [oneForm]

/-- On the plane, the Lie derivative of `dy` along `x ∂/∂y` is `dx`. -/
theorem plane_lieDeriv :
    lieDeriv 1 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) •
      (MvPolynomial.pderiv 1 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))
        (oneForm (R := ℚ) 1 (MvPolynomial.X 1)) = oneForm (R := ℚ) 1 (MvPolynomial.X 0) := by
  rw [lieDeriv_oneForm]
  ext v
  simp [oneForm]

/-- The differential of `a dg` is `da ∧ dg`. -/
theorem diff_oneForm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y : Derivation R A A) (a g : A) :
    diff 1 (oneForm (R := R) a g) ![x, y] = x a * y g - y a * x g := by
  rw [diff_one_apply, oneForm_apply, oneForm_apply, oneForm_apply, bracket_apply, bracket_apply,
    Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- In space, `d(x dy ∧ dz)` takes the value `1` on the three coordinate derivations. -/
theorem space_diff_x_dy_dz :
    diff 2 ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) •
        diff 1 (oneForm (R := ℚ) (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) (MvPolynomial.X 2)))
      ![MvPolynomial.pderiv 0, MvPolynomial.pderiv 1, MvPolynomial.pderiv 2] = 1 := by
  rw [diff_two_apply]
  simp only [AlternatingMap.smul_apply, diff_oneForm, bracket_apply, Derivation.commutator_apply]
  simp [MvPolynomial.pderiv_X]

/-- On the plane, the area form `dx ∧ dy` grows at unit rate along `x ∂/∂x`. -/
theorem plane_lieDeriv_area :
    lieDeriv 2 ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) •
      (MvPolynomial.pderiv 0 : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))
        (diff 1 (oneForm (R := ℚ) (MvPolynomial.X 0) (MvPolynomial.X 1))) =
      diff 1 (oneForm (R := ℚ) (MvPolynomial.X 0) (MvPolynomial.X 1)) := by
  rw [lieDeriv_diff, lieDeriv_oneForm]
  congr 1
  ext v
  simp [oneForm]

end

end ClassicalLanglands.LieRinehartDeRhamSanity
