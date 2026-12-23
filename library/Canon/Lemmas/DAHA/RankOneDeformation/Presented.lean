/-
The presented rank-one double affine Hecke algebra: its units, generators and its value at one.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.DAHA.RankOne.Presented
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOneDeformation.CrossedProduct
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Analysis.Complex.Basic

/-!
# The presented algebra and the crossed product

The generator `T` of `H_{q,t}` is a unit and the units `T`, `X`, `Y` generate.  At `t = 1`,
`q = A²` and over `ℂ` there is a map to the crossed product of the quantum torus with its
inversion which takes `ofTorus` to the inclusion of the torus turned to meridian-first coordinates,
and every element is `u + v T` with `u`, `v` in the torus.

## Main results

* `DAHA.RankOne.Cherednik.toCrossedProduct`, `toCrossedProduct_ofTorus`.
* `DAHA.RankOne.Cherednik.eq_symmetrizer_mul_ofTorus_mul`.
* `DAHA.RankOne.Cherednik.injective_symmetrizer_mul_ofTorus_mul`.
-/

open Skein

noncomputable section

namespace DAHA.RankOne.Cherednik

section General

variable {R : Type*} [CommRing R] {q t : Rˣ}

/-- Induction over products with the generators. -/
theorem mul_induction {motive : Cherednik R q t → Prop} (h1 : motive 1)
    (hsmul : ∀ (r : R) x, motive x → motive (r • x))
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (hgen : ∀ a x, motive x → motive (gen q t a * x)) (a : Cherednik R q t) : motive a := by
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel q t) a
  suffices ∀ x, motive x → motive (mk q t f * x) by simpa using! this 1 h1
  induction f using FreeAlgebra.induction with
  | grade0 r => intro x hx; rw [AlgHom.commutes, ← Algebra.smul_def]; exact hsmul r x hx
  | grade1 a => exact hgen a
  | mul f g hf hg => intro x hx; rw [map_mul, mul_assoc]; exact hf _ (hg x hx)
  | add f g hf hg => intro x hx; rw [map_add, add_mul]; exact hadd _ _ (hf x hx) (hg x hx)

/-- The quadratic relation. -/
theorem gen_T_quadratic : (gen q t .T - (t : R) • 1) * (gen q t .T + ((t⁻¹ : Rˣ) : R) • 1) = 0 := by
  simpa [gen, Algebra.algebraMap_eq_smul_one] using mk_rel q t Rel.quadratic

/-- The square of `T`. -/
theorem gen_T_mul_gen_T :
    gen q t .T * gen q t .T = ((t : R) - ((t⁻¹ : Rˣ) : R)) • gen q t .T + 1 := by
  rw [← sub_eq_zero, ← gen_T_quadratic]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  match_scalars <;> first | ring1 | linear_combination t.mul_inv

/-- The generator `T` as a unit. -/
def unitT : (Cherednik R q t)ˣ where
  val := gen q t .T
  inv := gen q t .T - ((t : R) - ((t⁻¹ : Rˣ) : R)) • 1
  val_inv := by rw [mul_sub, gen_T_mul_gen_T, mul_smul_comm, mul_one, add_sub_cancel_left]
  inv_val := by rw [sub_mul, gen_T_mul_gen_T, smul_mul_assoc, one_mul, add_sub_cancel_left]

/-- The relation `T X T = X⁻¹`. -/
theorem unitT_mul_unitX_mul_unitT :
    unitT * unitX q t * unitT = (unitX q t)⁻¹ :=
  Units.ext (by simpa [gen, unitT, unitX] using mk_rel q t Rel.T_X_T)

/-- Operators with the relations give a representation. -/
theorem exists_algHom {B : Type*} [Ring B] [Algebra R B] (T' X' Y' : Bˣ)
    (hquad : ((T' : B) - (t : R) • 1) * ((T' : B) + ((t⁻¹ : Rˣ) : R) • 1) = 0)
    (hX : T' * X' * T' = X'⁻¹) (hY : T' * Y'⁻¹ * T' = Y')
    (hc : ((Y'⁻¹ * X'⁻¹ * Y' * X' * T' ^ 2 : Bˣ) : B) = (q : R) • 1) :
    ∃ φ : Cherednik R q t →ₐ[R] B,
      φ (unitT : (Cherednik R q t)ˣ) = T' ∧ φ (unitX q t) = X' ∧ φ (unitY q t) = Y' := by
  let f : Letter → B
    | .T => T'
    | .X false => X'
    | .X true => ↑X'⁻¹
    | .Y false => Y'
    | .Y true => ↑Y'⁻¹
  have hf : ∀ ⦃a b⦄, Rel q t a b → FreeAlgebra.lift R f a = FreeAlgebra.lift R f b := by
    intro a b h
    induction h <;> simp only [map_mul, map_one, map_zero, map_sub, map_add, AlgHom.commutes,
      FreeAlgebra.lift_ι_apply, f]
    case X_mul_Xinv => exact X'.mul_inv
    case Xinv_mul_X => exact X'.inv_mul
    case Y_mul_Yinv => exact Y'.mul_inv
    case Yinv_mul_Y => exact Y'.inv_mul
    case quadratic => simpa [Algebra.algebraMap_eq_smul_one] using hquad
    case T_X_T => simpa using congrArg Units.val hX
    case T_Yinv_T => simpa using congrArg Units.val hY
    case commutator => simpa [pow_two, Algebra.algebraMap_eq_smul_one] using hc
  have key : ∀ a, RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩ (gen q t a) = f a := fun a =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f a)
  exact ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩, key _, key _, key _⟩

variable (h : IsUnit ((t : R) + ((t⁻¹ : Rˣ) : R)))

/-- The symmetrizer is idempotent. -/
theorem symmetrizer_mul_symmetrizer :
    symmetrizer q t h * symmetrizer q t h = symmetrizer q t h := by
  have hv : (gen q t .T + algebraMap R (Cherednik R q t) ↑t⁻¹) *
      (gen q t .T + algebraMap R (Cherednik R q t) ↑t⁻¹) =
      ((t : R) + ↑t⁻¹) • (gen q t .T + algebraMap R (Cherednik R q t) ↑t⁻¹) := by
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, gen_T_mul_gen_T]
    match_scalars <;> first | ring1 | linear_combination -t.mul_inv
  rw [symmetrizer, smul_mul_assoc, mul_smul_comm, hv, smul_smul, smul_smul, mul_assoc,
    h.val_inv_mul, mul_one]

end General

section AtOne

variable (A : ℂˣ)

/-- At `t = 1` the generator `T` is an involution. -/
theorem gen_T_mul_self : gen (A ^ 2) (1 : ℂˣ) .T * gen (A ^ 2) 1 .T = 1 := by
  simp [gen_T_mul_gen_T]

/-- The map to the crossed product. -/
def toCrossedProduct : Cherednik ℂ (A ^ 2) 1 →ₐ[ℂ] CrossedProduct ℂ A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun
    | .T => DAHA.RankOne.s A
    | .X b => DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (cond b (-1) 1, 0))
    | .Y b => DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (0, cond b 1 (-1))), by
      intro x y h
      induction h <;> simp only [map_mul, map_one, map_zero, map_sub, map_add, AlgHom.commutes,
        FreeAlgebra.lift_ι_apply, cond_true, cond_false, inv_one, Units.val_one, map_one]
      case quadratic => simp [sub_mul, mul_add, s_mul_s]
      case T_X_T =>
        rw [s_mul_ofTorus, mul_assoc, s_mul_s, mul_one, QuantumTorus.sigma_e]
        rfl
      case T_Yinv_T =>
        rw [s_mul_ofTorus, mul_assoc, s_mul_s, mul_one, QuantumTorus.sigma_e]
        rfl
      all_goals
        simp only [s_mul_s, mul_one, ← map_mul, QuantumTorus.e_mul_e, Prod.mk_add_mk,
          smul_mul_assoc, smul_smul, add_neg_cancel, neg_add_cancel, add_zero, zero_add,
          show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, QuantumTorus.e_zero, map_smul, map_one]
        simp [detForm, pow_two, Algebra.algebraMap_eq_smul_one]⟩

/-- The map to the crossed product on a generator. -/
theorem toCrossedProduct_gen_T : toCrossedProduct A (gen _ _ .T) = DAHA.RankOne.s A :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The generators `X±` go to the corresponding monomials of the quantum torus. -/
theorem toCrossedProduct_gen_X (b : Bool) : toCrossedProduct A (gen _ _ (.X b)) =
    DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (cond b (-1) 1, 0)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The generators `Y±` go to the corresponding monomials of the quantum torus. -/
theorem toCrossedProduct_gen_Y (b : Bool) : toCrossedProduct A (gen _ _ (.Y b)) =
    DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (0, cond b 1 (-1))) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The monomial `e (p, r)` to `e (r, -p)`, on the whole torus. -/
def turn : QuantumTorus ℂ A detForm →ₐ[ℂ] QuantumTorus ℂ A detForm :=
  QuantumTorus.map ((AddMonoidHom.snd ℤ ℤ).prod (-AddMonoidHom.fst ℤ ℤ)) fun a b => by
    simp [detForm]
    ring

theorem turn_e (v : ℤ × ℤ) :
    turn A (QuantumTorus.e A detForm v) = QuantumTorus.e A detForm (v.2, -v.1) :=
  QuantumTorus.map_e _ _ _

/-- Turning twice is the inversion. -/
theorem turn_turn (u : QuantumTorus ℂ A detForm) :
    turn A (turn A u) = QuantumTorus.sigma A detForm u :=
  DFunLike.congr_fun (QuantumTorus.algHom_ext (f := (turn A).comp (turn A))
    (g := (QuantumTorus.sigma A detForm).toAlgHom) fun v => by
      simp [turn_e, QuantumTorus.sigma_e]; rfl) u

theorem sigma_sigma (u : QuantumTorus ℂ A detForm) :
    QuantumTorus.sigma A detForm (QuantumTorus.sigma A detForm u) = u :=
  (QuantumTorus.sigma A detForm).apply_symm_apply u

theorem turn_sigma (u : QuantumTorus ℂ A detForm) :
    turn A (QuantumTorus.sigma A detForm u) = QuantumTorus.sigma A detForm (turn A u) := by
  rw [← turn_turn, ← turn_turn]

/-- The turn on the symmetric part: from longitude-first to meridian-first coordinates and back. -/
def swapCoordinates : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ]
    QuantumTorus.symmetricSubalgebra A detForm :=
  ((turn A).comp (QuantumTorus.symmetricSubalgebra A detForm).val).codRestrict _ fun x =>
    QuantumTorus.mem_symmetricSubalgebra.2
      ((turn_sigma A x).symm.trans
        (congrArg (turn A) (QuantumTorus.mem_symmetricSubalgebra.1 x.2)))

/-- The turn takes the threaded curve `(p, r)_T` to `(r, -p)_T`. -/
theorem swapCoordinates_threaded (v : ℤ × ℤ) :
    swapCoordinates A (QuantumTorus.threaded A detForm v) =
      QuantumTorus.threaded A detForm (v.2, -v.1) := by
  refine Subtype.ext ?_
  show turn A (QuantumTorus.threaded A detForm v : QuantumTorus ℂ A detForm) = _
  rw [QuantumTorus.coe_threaded, map_add, turn_e, turn_e, QuantumTorus.coe_threaded]
  rfl

/-- The change of coordinates of the symmetric part is the turn. -/
theorem coe_swapCoordinates (w : QuantumTorus.symmetricSubalgebra A detForm) :
    (swapCoordinates A w : QuantumTorus ℂ A detForm) = turn A w := rfl

/-- The change of coordinates is an involution. -/
theorem swapCoordinates_swapCoordinates (w : QuantumTorus.symmetricSubalgebra A detForm) :
    swapCoordinates A (swapCoordinates A w) = w :=
  Subtype.ext ((turn_turn A _).trans w.2)

/-- The value of `ofTorus` on a monomial. -/
theorem ofTorus_e (v : ℤ × ℤ) :
    ofTorus A (QuantumTorus.e A detForm v) = ((A ^ (-(v.1 * v.2)) : ℂˣ) : ℂ) •
      ((unitY (A ^ 2) 1 ^ v.1 * unitX (A ^ 2) 1 ^ v.2 : (Cherednik ℂ (A ^ 2) 1)ˣ) :
        Cherednik ℂ (A ^ 2) 1) :=
  QuantumTorus.lift_e _ _ _ v

/-- The map to the crossed product takes `ofTorus` to the turned inclusion of the torus. -/
theorem toCrossedProduct_ofTorus (u : QuantumTorus ℂ A detForm) :
    toCrossedProduct A (ofTorus A u) = DAHA.RankOne.ofTorus A (turn A u) := by
  refine DFunLike.congr_fun (QuantumTorus.algHom_ext
    (f := (toCrossedProduct A).comp (ofTorus A)) (g := (DAHA.RankOne.ofTorus A).comp (turn A)) fun v => ?_) u
  have hpow : ∀ (u : (Cherednik ℂ (A ^ 2) 1)ˣ) (a : ℤ × ℤ), detForm a a = 0 →
      toCrossedProduct A u = DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm a) →
      ∀ n : ℤ, toCrossedProduct A (u ^ n : (Cherednik ℂ (A ^ 2) 1)ˣ) =
        DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm (n • a)) := by
    intro u a ha hu n
    have hadd : ∀ i j : ℤ, QuantumTorus.e A detForm (i • a) * QuantumTorus.e A detForm (j • a) =
        QuantumTorus.e A detForm ((i + j) • a) := fun i j => by
      rw [QuantumTorus.e_mul_e, ← add_smul]
      simp only [map_zsmul, AddMonoidHom.smul_apply, ha, smul_zero, zpow_zero, Units.val_one,
        one_smul]
    have hinv : toCrossedProduct A ((u⁻¹ : (Cherednik ℂ (A ^ 2) 1)ˣ) : Cherednik ℂ (A ^ 2) 1) =
        DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm ((-1 : ℤ) • a)) := by
      have h1 : DAHA.RankOne.ofTorus A (QuantumTorus.e A detForm ((-1 : ℤ) • a)) *
          toCrossedProduct A u = 1 := by
        rw [hu, ← map_mul]
        have := hadd (-1) 1
        rw [one_smul] at this
        rw [this, neg_add_cancel, zero_smul, QuantumTorus.e_zero, map_one]
      refine (left_inv_eq_right_inv h1 ?_).symm
      rw [← map_mul, u.mul_inv, map_one]
    induction n using Int.induction_on with
    | zero => simp [QuantumTorus.e_zero]
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul, map_mul, hi, hu, ← map_mul, ← hadd i 1, one_smul]
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul, map_mul, hi, hinv, ← map_mul, sub_eq_add_neg,
        ← hadd _ (-1)]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ofTorus_e, turn_e, map_smul, Units.val_mul, map_mul,
    hpow _ (0, -1) (by simp [detForm]) (toCrossedProduct_gen_Y A false),
    hpow _ (1, 0) (by simp [detForm]) (toCrossedProduct_gen_X A false), ← map_mul,
    QuantumTorus.e_mul_e, map_smul, smul_smul]
  have hv : v.1 • ((0, -1) : ℤ × ℤ) + v.2 • ((1, 0) : ℤ × ℤ) = (v.2, -v.1) := by ext <;> simp
  have hd : detForm (v.1 • ((0, -1) : ℤ × ℤ)) (v.2 • ((1, 0) : ℤ × ℤ)) = v.1 * v.2 := by
    simp [detForm]
  rw [hv, hd, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- `T` conjugates the torus by its inversion. -/
theorem gen_T_mul_ofTorus (u : QuantumTorus ℂ A detForm) :
    gen (A ^ 2) (1 : ℂˣ) .T * ofTorus A u =
      ofTorus A (QuantumTorus.sigma A detForm u) * gen (A ^ 2) 1 .T := by
  let T : (Cherednik ℂ (A ^ 2) 1)ˣ := unitT
  have hTT : T * T = 1 := Units.ext (gen_T_mul_self A)
  have hTi : T⁻¹ = T := inv_eq_of_mul_eq_one_right hTT
  have hX : MulAut.conj T (unitX (A ^ 2) 1) = (unitX (A ^ 2) 1)⁻¹ := by
    rw [MulAut.conj_apply, hTi, unitT_mul_unitX_mul_unitT]
  have hY : MulAut.conj T (unitY (A ^ 2) 1) = (unitY (A ^ 2) 1)⁻¹ := by
    have h : T * (unitY (A ^ 2) 1)⁻¹ * T = unitY (A ^ 2) 1 :=
      Units.ext (by simpa [gen, T, unitT, unitY] using mk_rel (A ^ 2) (1 : ℂˣ) Rel.T_Yinv_T)
    rw [MulAut.conj_apply]
    nth_rw 2 [← h]
    rw [mul_inv_rev, mul_inv_rev, hTi, inv_inv, mul_assoc]
  have hconj : ∀ x : QuantumTorus ℂ A detForm, (T : Cherednik ℂ (A ^ 2) 1) * ofTorus A x * T =
      ofTorus A (QuantumTorus.sigma A detForm x) := by
    intro x
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (QuantumTorus.Rel A detForm) x
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      change _ * ofTorus A (algebraMap ℂ (QuantumTorus ℂ A detForm) r) * _ =
        ofTorus A (QuantumTorus.sigma A detForm (algebraMap ℂ (QuantumTorus ℂ A detForm) r))
      rw [AlgEquiv.commutes, AlgHom.commutes]
      rw [← Algebra.commutes, mul_assoc, ← Units.val_mul, hTT, Units.val_one, mul_one]
    | grade1 v =>
      show (T : Cherednik ℂ (A ^ 2) 1) * ofTorus A (QuantumTorus.e A detForm v) * T =
        ofTorus A (QuantumTorus.sigma A detForm (QuantumTorus.e A detForm v))
      rw [QuantumTorus.sigma_e, ofTorus_e, ofTorus_e, mul_smul_comm, smul_mul_assoc,
        ← Units.val_mul, ← Units.val_mul]
      simp only [Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
      congr 2
      conv_lhs => rw [← congrArg (HMul.hMul _) hTi, ← MulAut.conj_apply, map_mul, map_zpow,
        map_zpow, hX, hY]
      simp
    | mul f g hf hg =>
      simp only [map_mul]
      rw [← hf, ← hg, mul_assoc _ _ ((T : Cherednik ℂ (A ^ 2) 1) * _ * _)]
      simp only [← mul_assoc]
      rw [mul_assoc _ (T : Cherednik ℂ (A ^ 2) 1) T, ← Units.val_mul, hTT, Units.val_one, mul_one]
    | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
  rw [← hconj u, mul_assoc _ (T : Cherednik ℂ (A ^ 2) 1) (gen _ _ .T)]
  show _ = _ * ((T * T : (Cherednik ℂ (A ^ 2) 1)ˣ) : Cherednik ℂ (A ^ 2) 1)
  rw [hTT, Units.val_one, mul_one]
  rfl

/-- Every element is `u + v T` with `u` and `v` in the torus. -/
theorem exists_eq_ofTorus_add (a : Cherednik ℂ (A ^ 2) 1) :
    ∃ u v, a = ofTorus A u + ofTorus A v * gen (A ^ 2) 1 .T := by
  have hXY : ∀ b, (∃ x, gen (A ^ 2) (1 : ℂˣ) (.X b) = ofTorus A x) ∧
      ∃ x, gen (A ^ 2) (1 : ℂˣ) (.Y b) = ofTorus A x := fun b =>
    ⟨⟨QuantumTorus.e A detForm (0, cond b (-1) 1), by cases b <;> simp [ofTorus_e, unitX]⟩,
      ⟨QuantumTorus.e A detForm (cond b (-1) 1, 0), by cases b <;> simp [ofTorus_e, unitY]⟩⟩
  induction a using mul_induction with
  | h1 => exact ⟨1, 0, by simp⟩
  | hsmul r x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    exact ⟨r • u, r • v, by simp [smul_add]⟩
  | hadd x y hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u + u', v + v', by simp [add_mul]; abel⟩
  | hgen a x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    cases a with
    | T =>
      refine ⟨QuantumTorus.sigma A detForm v, QuantumTorus.sigma A detForm u, ?_⟩
      rw [mul_add, gen_T_mul_ofTorus, ← mul_assoc, gen_T_mul_ofTorus, mul_assoc, gen_T_mul_self,
        mul_one, add_comm]
    | X b =>
      obtain ⟨y, hy⟩ := (hXY b).1
      exact ⟨y * u, y * v, by rw [hy, mul_add, map_mul, map_mul, mul_assoc]⟩
    | Y b =>
      obtain ⟨y, hy⟩ := (hXY b).2
      exact ⟨y * u, y * v, by rw [hy, mul_add, map_mul, map_mul, mul_assoc]⟩

variable (h : IsUnit (((1 : ℂˣ) : ℂ) + ↑(1 : ℂˣ)⁻¹))

/-- The symmetrizer at `t = 1` is `(1 + T) / 2`. -/
theorem symmetrizer_one :
    symmetrizer (A ^ 2) (1 : ℂˣ) h = (1 / 2 : ℂ) • (1 + gen (A ^ 2) 1 .T) := by
  have hu : ((h.unit⁻¹ : ℂˣ) : ℂ) = 1 / 2 := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    norm_num
  rw [symmetrizer, hu, inv_one, Units.val_one, map_one, add_comm]

/-- The symmetrizer goes to `(1 + s) / 2`. -/
theorem toCrossedProduct_symmetrizer :
    toCrossedProduct A (symmetrizer (A ^ 2) 1 h) = DAHA.RankOne.symmetrizer A := by
  rw [symmetrizer_one, map_smul, map_add, map_one, toCrossedProduct_gen_T, symmetrizer_eq]

/-- A spherical element is `e w e` for its symmetric part `w`. -/
theorem eq_symmetrizer_mul_ofTorus_mul {a : Cherednik ℂ (A ^ 2) 1}
    (ha : symmetrizer (A ^ 2) 1 h * a * symmetrizer (A ^ 2) 1 h = a) :
    a = symmetrizer (A ^ 2) 1 h *
      ofTorus A (swapCoordinates A (spherePart A (toCrossedProduct A a))) *
      symmetrizer (A ^ 2) 1 h := by
  obtain ⟨u, v, huv⟩ := exists_eq_ofTorus_add A a
  set e := symmetrizer (A ^ 2) (1 : ℂˣ) h with he
  have hTe : gen (A ^ 2) 1 .T * e = e := by
    rw [he, symmetrizer_one, mul_smul_comm, mul_add, mul_one, gen_T_mul_self, add_comm]
  have heT : e * gen (A ^ 2) 1 .T = e := by
    rw [he, symmetrizer_one, smul_mul_assoc, add_mul, one_mul, gen_T_mul_self, add_comm]
  have hsig : ∀ x, e * ofTorus A (QuantumTorus.sigma A detForm x) * e = e * ofTorus A x * e :=
    fun x => by
      calc e * ofTorus A (QuantumTorus.sigma A detForm x) * e
          = e * (ofTorus A (QuantumTorus.sigma A detForm x) * gen (A ^ 2) 1 .T) * e := by
            rw [mul_assoc e _ e, mul_assoc e _ e, mul_assoc _ (gen _ _ _) e, hTe]
        _ = e * ofTorus A x * e := by rw [← gen_T_mul_ofTorus, ← mul_assoc, heT]
  have hhalf : e * ofTorus A (u + v) * e = a := by
    rw [map_add]
    conv_rhs => rw [← ha, huv, mul_add, add_mul, ← mul_assoc, mul_assoc _ (gen _ _ _) e, hTe]
    rw [mul_add, add_mul]
  have hsym : e * ofTorus A ((1 / 2 : ℂ) • QuantumTorus.symmetrization A detForm (u + v) :
      QuantumTorus.symmetricSubalgebra A detForm) * e = a := by
    rw [Subalgebra.coe_smul, QuantumTorus.coe_symmetrization, map_smul, map_add, mul_smul_comm,
      mul_add, smul_mul_assoc, add_mul, hsig, hhalf, ← two_smul ℂ a, smul_smul]
    norm_num
  have hpi : toCrossedProduct A a = DAHA.RankOne.ofTorus A (turn A u) +
      DAHA.RankOne.ofTorus A (turn A v) * DAHA.RankOne.s A := by
    rw [huv, map_add, map_mul, toCrossedProduct_ofTorus, toCrossedProduct_ofTorus,
      toCrossedProduct_gen_T]
  have hc : (toCrossedProduct A a).coeff 1 +
      (toCrossedProduct A a).coeff (Multiplicative.ofAdd (1 : ZMod 2)) = turn A (u + v) := by
    rw [hpi, ofTorus_apply, ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single]
    simp [SkewMonoidAlgebra.coeff_single]
  refine hsym.symm.trans (congrArg (fun x => e * ofTorus A x * e) ?_)
  rw [coe_swapCoordinates]
  change _ = turn A ((1 / 2 : ℂ) • (QuantumTorus.symmetrization A detForm
    ((toCrossedProduct A a).coeff 1 +
      (toCrossedProduct A a).coeff (Multiplicative.ofAdd (1 : ZMod 2))) :
        QuantumTorus.symmetricSubalgebra A detForm) : QuantumTorus ℂ A detForm)
  rw [hc]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_add, QuantumTorus.coe_symmetrization, map_smul,
    map_add, smul_add, turn_sigma,
    turn_turn, sigma_sigma]
  abel

/-- On the symmetric part of the quantum torus `w ↦ e w e` is injective. -/
theorem injective_symmetrizer_mul_ofTorus_mul :
    Function.Injective fun w : QuantumTorus.symmetricSubalgebra A detForm =>
      symmetrizer (A ^ 2) 1 h * ofTorus A w * symmetrizer (A ^ 2) 1 h := by
  have key : ∀ w : QuantumTorus.symmetricSubalgebra A detForm,
      spherePart A (toCrossedProduct A
        (symmetrizer (A ^ 2) 1 h * ofTorus A w * symmetrizer (A ^ 2) 1 h)) =
      swapCoordinates A w := fun w => by
    rw [map_mul (toCrossedProduct A), map_mul (toCrossedProduct A),
      toCrossedProduct_symmetrizer, toCrossedProduct_ofTorus,
      ← coe_swapCoordinates, half_comm, mul_assoc, half_mul_half, spherePart_ofTorus_mul_half]
  intro v w hvw
  have h' := congrArg (fun x => spherePart A (toCrossedProduct A x)) hvw
  simp only [key] at h'
  rw [← swapCoordinates_swapCoordinates A v, h', swapCoordinates_swapCoordinates]

end AtOne

end DAHA.RankOne.Cherednik

end
