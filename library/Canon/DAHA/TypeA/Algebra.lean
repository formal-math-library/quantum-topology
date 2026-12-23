/-
The elements of Cherednik's double affine Hecke algebra of type A and its automorphisms τ₊, τ₋.
-/
import Canon.DAHA.TypeA.Presentation
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Elements and automorphisms of the double affine Hecke algebra of type A

`N = n + 1` is the number of variables and `v` is `t^(1/2)`.  The algebra of
`Canon.DAHA.TypeA.Presentation` contains `X_(i+1) = T_i X_i T_i` and `Y_1 = π T_n ⋯ T_1`,
`Y_(i+1) = T_i⁻¹ Y_i T_i⁻¹`.  The parameter `e` of `π X_1 = e X_2 π` is `1` for the form of `GL_N`; for
Cherednik's form on the weight lattice of `A_n` it is `q^(1/N)` and the products `X_1 ⋯ X_N` and
`π^N` are set to `1`.

## Main definitions

* `DAHA.TypeA.xUnit`, `DAHA.TypeA.piUnit`, `DAHA.TypeA.tUnit`: the generators as invertible elements.
* `DAHA.TypeA.x`, `DAHA.TypeA.y`: the elements `X_(i+1)` and `Y_(i+1)`.
* `DAHA.TypeA.tauPlus`, `DAHA.TypeA.tauMinus`: Cherednik's automorphisms in the form of `GL_N`,
  with `q = r²`.
* `DAHA.TypeA.WeightAlgebra n u v`: the algebra on the weight lattice, `q = u^(2N)`, with
  `DAHA.TypeA.weightTauPlus` and `DAHA.TypeA.weightTauMinus`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The invertible element `X_1`. -/
def xUnit : (ScaledAlgebra n q e v)ˣ where
  val := mk n q e v (freeX n)
  inv := mk n q e v (FreeAlgebra.ι K .xInv)
  val_inv := by rw [← map_mul, mk_rel .x_mul_inv, map_one]
  inv_val := by rw [← map_mul, mk_rel .inv_mul_x, map_one]

/-- The invertible element `π`. -/
def piUnit : (ScaledAlgebra n q e v)ˣ where
  val := mk n q e v (freePi n)
  inv := mk n q e v (FreeAlgebra.ι K .piInv)
  val_inv := by rw [← map_mul, mk_rel .pi_mul_inv, map_one]
  inv_val := by rw [← map_mul, mk_rel .inv_mul_pi, map_one]

/-- An element killed by `(T - v) (T + v⁻¹)` is invertible, with inverse `T - (v - v⁻¹)`. -/
theorem hecke_inv {A : Type*} [Ring A] [_root_.Algebra K A] {T : A}
    (h : (T - algebraMap K A (v : K)) * (T + algebraMap K A (↑v⁻¹ : K)) = 0) :
    T * (T - algebraMap K A ((v : K) - ↑v⁻¹)) = 1 ∧
      (T - algebraMap K A ((v : K) - ↑v⁻¹)) * T = 1 := by
  have hv : algebraMap K A (v : K) * algebraMap K A (↑v⁻¹ : K) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  simp only [sub_mul, mul_add, hv, Algebra.commutes (v : K) T] at h
  simp only [map_sub, mul_sub, sub_mul, Algebra.commutes (v : K) T,
    Algebra.commutes (↑v⁻¹ : K) T]
  constructor <;> (rw [← sub_eq_zero]; refine Eq.trans ?_ h; abel)

/-- The invertible element `T_(i+1)`; `1` outside the range `i < n`. -/
def tUnit (i : ℕ) : (ScaledAlgebra n q e v)ˣ :=
  if h : i < n then
    have hq : (mk n q e v (freeT n i) - algebraMap K _ (v : K)) *
        (mk n q e v (freeT n i) + algebraMap K _ (↑v⁻¹ : K)) = 0 := by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero] using this
    ⟨mk n q e v (freeT n i), _, (hecke_inv hq).1, (hecke_inv hq).2⟩
  else 1

/-- The value of `tUnit`. -/
theorem val_tUnit (i : ℕ) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) = mk n q e v (freeT n i) := by
  unfold tUnit
  split_ifs with h
  · rfl
  · simp [freeT, h]

/-- A scalar as an invertible element of an algebra. -/
def scalar (A : Type*) [Ring A] [_root_.Algebra K A] (c : Kˣ) : Aˣ :=
  Units.map (algebraMap K A).toMonoidHom c

/-- Scalars are central. -/
theorem scalar_central {A : Type*} [Ring A] [_root_.Algebra K A] (c : Kˣ) (g : Aˣ) :
    Commute (scalar A c) g :=
  Units.ext (Algebra.commutes (c : K) (g : A))

/-- The generators satisfy the relations, as invertible elements. -/
theorem rels : Words.Rels n (tUnit (n := n) (q := q) (e := e) (v := v)) xUnit piUnit
    (scalar _ e) (scalar _ (e * q⁻¹)) := by
  have hlift : ∀ k, ((Words.lift (tUnit (n := n) (q := q) (e := e) (v := v)) xUnit k :
      (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) = mk n q e v (Words.lift (freeT n) (freeX n) k) := by
    intro k
    rw [Words.map_lift (mk n q e v), ← Units.coeHom_apply, Words.map_lift]
    congr 1
    exact funext val_tUnit
  refine
    (Words.Rels.mk
     (e_central := scalar_central e)
     (z_central := scalar_central _)
     (braid := fun i h => Units.ext ?_)
     (far := fun i j h hj => Units.ext ?_)
     (x_far := fun j h hj => Units.ext ?_)
     (x_braid := fun h => Units.ext ?_)
     (p_shift := fun i h => Units.ext ?_)
     (p_sq := fun m h => Units.ext ?_)
     (p_x := fun h => Units.ext ?_)
     (p_last := Units.ext ?_))
  · simpa only [Units.val_mul, val_tUnit, map_mul] using mk_rel (.braid i h)
  · simpa only [Units.val_mul, val_tUnit, map_mul] using mk_rel (.far i j h hj)
  · simpa only [Units.val_mul, val_tUnit, xUnit, map_mul] using mk_rel (.x_far j h hj)
  · simpa only [Units.val_mul, val_tUnit, xUnit, map_mul] using mk_rel (.x_braid h)
  · simpa only [Units.val_mul, val_tUnit, piUnit, map_mul] using mk_rel (.pi_shift i h)
  · simpa only [Units.val_mul, val_tUnit, piUnit, map_mul] using mk_rel (.pi_sq m h)
  · have := mk_rel (n := n) (q := q) (e := e) (v := v) (.pi_x h)
    rw [map_smul, Algebra.smul_def] at this
    simpa only [Units.val_mul, val_tUnit, xUnit, piUnit, scalar, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul, mul_assoc] using this
  · have := mk_rel (n := n) (q := q) (e := e) (v := v) .pi_last
    rw [map_smul, map_mul, ← hlift, Algebra.smul_def] at this
    simpa only [Units.val_mul, xUnit, piUnit, scalar, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_mul, mul_assoc] using this

/-- The algebra map given by invertible elements that satisfy the relations. -/
def liftHom {B : Type*} [Ring B] [_root_.Algebra K B] (T : ℕ → Bˣ) (X P : Bˣ)
    (hT : ∀ i, n ≤ i → T i = 1)
    (hq : ∀ i < n, ((T i : B) - algebraMap K B (v : K)) *
      ((T i : B) + algebraMap K B (↑v⁻¹ : K)) = 0)
    (R : Words.Rels n T X P (scalar B e) (scalar B (e * q⁻¹))) :
    ScaledAlgebra n q e v →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun g => match g with
      | .hecke i => (T i : B)
      | .x => (X : B)
      | .xInv => (↑X⁻¹ : B)
      | .pi => (P : B)
      | _ => (↑P⁻¹ : B), by
    intro a b hab
    set φ := FreeAlgebra.lift K fun g : Gen n => match g with
      | .hecke i => (T i : B)
      | .x => (X : B)
      | .xInv => (↑X⁻¹ : B)
      | .pi => (P : B)
      | _ => (↑P⁻¹ : B) with hφ
    have ht : ∀ i, φ (freeT n i) = (T i : B) := fun i => by
      unfold freeT
      split_ifs with h
      · exact FreeAlgebra.lift_ι_apply _ _
      · rw [map_one, hT i (Nat.le_of_not_lt h), Units.val_one]
    have hX : φ (freeX n) = (X : B) := FreeAlgebra.lift_ι_apply _ _
    have hP : φ (freePi n) = (P : B) := FreeAlgebra.lift_ι_apply _ _
    have hl : φ (Words.lift (freeT n) (freeX n) n) = (Words.lift T X n : Bˣ) := by
      rw [Words.map_lift φ, ← Units.coeHom_apply, Words.map_lift, hX]
      exact congrArg (fun f => Words.lift f (X : B) n) (funext ht)
    induction hab using ScaledRelation.elim with
    | quadratic i h => simpa [ht] using hq i h
    | braid i h => simpa [ht] using congrArg Units.val (R.braid i h)
    | far i j h hj => simpa [ht] using congrArg Units.val (R.far i j h hj).eq
    | x_far j h hj => simpa [ht, hX] using congrArg Units.val (R.x_far j h hj).eq
    | x_braid h => simpa [ht, hX] using congrArg Units.val (R.x_braid h).eq
    | pi_shift i h => simpa [ht, hP] using congrArg Units.val (R.p_shift i h)
    | pi_sq m h => simpa [ht, hP] using congrArg Units.val (R.p_sq m h)
    | pi_x h =>
      simpa [ht, hX, hP, Algebra.smul_def, scalar, mul_assoc] using congrArg Units.val (R.p_x h)
    | pi_last =>
      simpa [hl, hX, hP, Algebra.smul_def, scalar, mul_assoc] using
        congrArg Units.val R.p_last
    | _ => simp [hφ, freeX, freePi]⟩

/-- Two algebra maps that agree on `X_1`, `π` and the `T_i` are equal. -/
theorem hom_ext {B : Type*} [Ring B] [_root_.Algebra K B] {f g : ScaledAlgebra n q e v →ₐ[K] B}
    (hx : f (xUnit : (ScaledAlgebra n q e v)ˣ) = g (xUnit : (ScaledAlgebra n q e v)ˣ))
    (hp : f (piUnit : (ScaledAlgebra n q e v)ˣ) = g (piUnit : (ScaledAlgebra n q e v)ˣ))
    (ht : ∀ i < n, f (tUnit i : (ScaledAlgebra n q e v)ˣ) = g (tUnit i : (ScaledAlgebra n q e v)ˣ)) :
    f = g := by
  refine RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
  have key : ∀ u : (ScaledAlgebra n q e v)ˣ, f u = g u → f (↑u⁻¹ : ScaledAlgebra n q e v) = g ↑u⁻¹ :=
    fun u h => by
      have := congrArg Units.inv (show Units.map (f : _ →* B) u = Units.map (g : _ →* B) u from
        Units.ext h)
      exact this
  cases a with
  | hecke i =>
    have := ht i i.2
    simp only [val_tUnit, freeT, i.2, dif_pos] at this
    exact this
  | x => exact hx
  | xInv => exact key _ hx
  | pi => exact hp
  | piInv => exact key _ hp

/-- The element `X_(i+1)`, equal to `T_i X_i T_i` for `i ≥ 1`. -/
def x (i : ℕ) : (ScaledAlgebra n q e v)ˣ := Words.lift tUnit xUnit i

/-- The element `Y_(i+1)`: `Y_1 = π T_n ⋯ T_1` and `Y_(i+1) = T_i⁻¹ Y_i T_i⁻¹`. -/
def y : ℕ → (ScaledAlgebra n q e v)ˣ
  | 0 => piUnit * Words.down tUnit n
  | i + 1 => (tUnit i)⁻¹ * y i * (tUnit i)⁻¹

/-- The endomorphism that fixes the `T_i` and `X_1` and multiplies `π` on the left by `g`. -/
def piHom (c : Kˣ) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom tUnit xUnit (scalar _ c * xUnit * piUnit) (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa [val_tUnit] using this)
    (rels.plus (scalar_central c))

/-- The endomorphism `π ↦ c X_1⁻¹ π`, fixing the `T_i` and `X_1`. -/
def piInvHom (c : Kˣ) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom tUnit xUnit (scalar _ c * xUnit⁻¹ * piUnit)
    (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa [val_tUnit] using this)
    (rels.plus_inv (scalar_central c))

/-- The value of an algebra map built by `liftHom` on a generator. -/
theorem liftHom_unit {B : Type*} [Ring B] [_root_.Algebra K B] (T : ℕ → Bˣ) (X P : Bˣ)
    (hT : ∀ i, n ≤ i → T i = 1)
    (hq : ∀ i < n, ((T i : B) - algebraMap K B (v : K)) *
      ((T i : B) + algebraMap K B (↑v⁻¹ : K)) = 0)
    (R : Words.Rels n T X P (scalar B e) (scalar B (e * q⁻¹))) :
    Units.map ((liftHom T X P hT hq R : ScaledAlgebra n q e v →ₐ[K] B) : ScaledAlgebra n q e v →* B) xUnit = X ∧
    Units.map ((liftHom T X P hT hq R : ScaledAlgebra n q e v →ₐ[K] B) : ScaledAlgebra n q e v →* B) piUnit = P ∧
    (∀ i, Units.map ((liftHom T X P hT hq R : ScaledAlgebra n q e v →ₐ[K] B) : ScaledAlgebra n q e v →* B) (tUnit i) = T i) := by
  refine ⟨Units.ext ?_, Units.ext ?_, fun i => Units.ext ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  · show liftHom T X P hT hq R (tUnit i : (ScaledAlgebra n q e v)ˣ) = _
    rw [val_tUnit]
    refine (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans ?_
    unfold freeT
    split_ifs with h
    · exact FreeAlgebra.lift_ι_apply _ _
    · rw [map_one, hT i (Nat.le_of_not_lt h), Units.val_one]

/-- The endomorphism `X_1 ↦ c Y_1 X_1`, fixing the `T_i` and `π`. -/
def xHom (c : Kˣ) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom tUnit (scalar _ c * y 0 * xUnit) piUnit (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa [val_tUnit] using this)
    (rels.minus_y (scalar_central c))

/-- The endomorphism `X_1 ↦ c Y_1⁻¹ X_1`, fixing the `T_i` and `π`. -/
def xInvHom (c : Kˣ) : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v :=
  liftHom tUnit (scalar _ c * (y 0)⁻¹ * xUnit) piUnit
    (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := q) (e := e) (v := v) (.quadratic i h)
      simpa [val_tUnit] using this)
    (rels.minus_y_inv (scalar_central c))

/-- An algebra map fixes the scalars. -/
theorem map_scalar {A B : Type*} [Ring A] [Ring B] [_root_.Algebra K A] [_root_.Algebra K B]
    (f : A →ₐ[K] B) (c : Kˣ) : Units.map (f : A →* B) (scalar A c) = scalar B c :=
  Units.ext (f.commutes c)

/-- Algebra maps agree as soon as they agree on the invertible generators. -/
theorem hom_ext_units {B : Type*} [Ring B] [_root_.Algebra K B] {f g : ScaledAlgebra n q e v →ₐ[K] B}
    (hx : Units.map (f : ScaledAlgebra n q e v →* B) xUnit = Units.map (g : ScaledAlgebra n q e v →* B) xUnit)
    (hp : Units.map (f : ScaledAlgebra n q e v →* B) piUnit =
      Units.map (g : ScaledAlgebra n q e v →* B) piUnit)
    (ht : ∀ i, Units.map (f : ScaledAlgebra n q e v →* B) (tUnit i) =
      Units.map (g : ScaledAlgebra n q e v →* B) (tUnit i)) : f = g :=
  hom_ext (congrArg Units.val hx) (congrArg Units.val hp) fun i _ => congrArg Units.val (ht i)

/-- The composite of two algebra maps on invertible elements. -/
theorem map_comp {A B C : Type*} [Ring A] [Ring B] [Ring C] [_root_.Algebra K A]
    [_root_.Algebra K B] [_root_.Algebra K C] (f : B →ₐ[K] C) (g : A →ₐ[K] B) (u : Aˣ) :
    Units.map (f.comp g : A →* C) u = Units.map (f : B →* C) (Units.map (g : A →* B) u) :=
  Units.ext rfl

/-- The values of `piHom` on the generators. -/
theorem piHom_apply (c : Kˣ) :
    Units.map ((piHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit =
        xUnit ∧
      Units.map ((piHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit =
        scalar _ c * xUnit * piUnit ∧
      ∀ i, Units.map ((piHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) =
        tUnit i :=
  liftHom_unit _ _ _ _ _ _

/-- The values of `piInvHom` on the generators. -/
theorem piInvHom_apply (c : Kˣ) :
    Units.map ((piInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit =
        xUnit ∧
      Units.map ((piInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit =
        scalar _ c * xUnit⁻¹ * piUnit ∧
      ∀ i, Units.map ((piInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) =
        tUnit i :=
  liftHom_unit _ _ _ _ _ _

/-- The values of `xHom` on the generators. -/
theorem xHom_apply (c : Kˣ) :
    Units.map ((xHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit =
        scalar _ c * y 0 * xUnit ∧
      Units.map ((xHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit =
        piUnit ∧
      ∀ i, Units.map ((xHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) =
        tUnit i :=
  liftHom_unit _ _ _ _ _ _

/-- The values of `xInvHom` on the generators. -/
theorem xInvHom_apply (c : Kˣ) :
    Units.map ((xInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) xUnit =
        scalar _ c * (y 0)⁻¹ * xUnit ∧
      Units.map ((xInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit =
        piUnit ∧
      ∀ i, Units.map ((xInvHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) =
        tUnit i :=
  liftHom_unit _ _ _ _ _ _

/-- The automorphism `π ↦ c X₁ π` is inverted by `π ↦ c⁻¹ X₁⁻¹ π`. -/
theorem piHom_inverse (c : Kˣ) :
    (piHom c).comp (piInvHom c⁻¹) = AlgHom.id K (ScaledAlgebra n q e v) ∧
      (piInvHom c⁻¹).comp (piHom c) = AlgHom.id K (ScaledAlgebra n q e v) := by
  constructor <;> refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp]
  · rw [(piInvHom_apply _).1, (piHom_apply c).1]; rfl
  · rw [(piInvHom_apply _).2.1, map_mul, map_mul, map_inv, map_scalar, (piHom_apply c).1,
      (piHom_apply c).2.1, (scalar_central c xUnit).eq]
    exact Eq.trans (b := piUnit) (by simp [scalar, mul_assoc]) (Units.ext rfl)
  · rw [(piInvHom_apply _).2.2, (piHom_apply c).2.2]; rfl
  · rw [(piHom_apply c).1, (piInvHom_apply _).1]; rfl
  · rw [(piHom_apply c).2.1, map_mul, map_mul, map_scalar, (piInvHom_apply _).1,
      (piInvHom_apply _).2.1, (scalar_central c⁻¹ xUnit⁻¹).eq]
    exact Eq.trans (b := piUnit) (by simp [scalar, mul_assoc]) (Units.ext rfl)
  · rw [(piHom_apply c).2.2, (piInvHom_apply _).2.2]; rfl

/-- The element `Y_1` is fixed by a map that fixes `π` and the `T_i`. -/
theorem map_y_zero {f : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v}
    (hp : Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) piUnit = piUnit)
    (ht : ∀ i, Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (tUnit i) = tUnit i) :
    Units.map (f : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (y 0) = y 0 := by
  simp only [y, map_mul, Words.map_down, hp]
  exact congrArg (fun g => piUnit * Words.down g n) (funext ht)

/-- The automorphism `X₁ ↦ c Y₁ X₁` is inverted by `X₁ ↦ c⁻¹ Y₁⁻¹ X₁`. -/
theorem xHom_inverse (c : Kˣ) :
    (xHom c).comp (xInvHom c⁻¹) = AlgHom.id K (ScaledAlgebra n q e v) ∧
      (xInvHom c⁻¹).comp (xHom c) = AlgHom.id K (ScaledAlgebra n q e v) := by
  constructor <;> refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp]
  · rw [(xInvHom_apply _).1, map_mul, map_mul, map_inv, map_scalar, (xHom_apply c).1,
      map_y_zero (xHom_apply c).2.1 (xHom_apply c).2.2, (scalar_central c (y 0)).eq]
    exact Eq.trans (b := xUnit) (by simp [scalar, mul_assoc]) (Units.ext rfl)
  · rw [(xInvHom_apply _).2.1, (xHom_apply c).2.1]; rfl
  · rw [(xInvHom_apply _).2.2, (xHom_apply c).2.2]; rfl
  · rw [(xHom_apply c).1, map_mul, map_mul, map_scalar, (xInvHom_apply _).1,
      map_y_zero (xInvHom_apply _).2.1 (xInvHom_apply _).2.2,
      (scalar_central c⁻¹ (y 0)⁻¹).eq]
    exact Eq.trans (b := xUnit) (by simp [scalar, mul_assoc]) (Units.ext rfl)
  · rw [(xHom_apply c).2.1, (xInvHom_apply _).2.1]; rfl
  · rw [(xHom_apply c).2.2, (xInvHom_apply _).2.2]; rfl

/-- The automorphism `π ↦ c X_1 π` that fixes `X_1` and the `T_i`, for any scalar `c`. -/
def plusEquiv (c : Kˣ) : ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v :=
  AlgEquiv.ofAlgHom (piHom c) (piInvHom c⁻¹) (piHom_inverse c).1 (piHom_inverse c).2

/-- The automorphism `X_1 ↦ c Y_1 X_1` that fixes `π` and the `T_i`, for any scalar `c`. -/
def minusEquiv (c : Kˣ) : ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v :=
  AlgEquiv.ofAlgHom (xHom c) (xInvHom c⁻¹) (xHom_inverse c).1 (xHom_inverse c).2

/-- Cherednik's automorphism `τ₊` in the form of `GL_N`, for `q = r²`: it fixes the `X_b` and
the `T_i` and sends `π` to `q^(-1/2) X_1 π`, so that it sends `Y_1` to `q^(-1/2) X_1 Y_1`.

See more: cherednik-jones-polynomials-torus p.8
See more: standard textbooks
Convention: r = q^(1/2): as (ε_1, ε_1) = 1, his scalar q^(-(ω_1,ω_1)/2) is r⁻¹. -/
def tauPlus (r : Kˣ) : Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v :=
  plusEquiv r⁻¹

/-- Cherednik's automorphism `τ₋` in the form of `GL_N`, for `q = r²`: it fixes `π` and the
`T_i`, hence all `Y_b`, and sends `X_1` to `q^(1/2) Y_1 X_1`, where `Y_1 = π T_n ⋯ T_1`.

See more: cherednik-jones-polynomials-torus p.8
See more: standard textbooks
Convention: r = q^(1/2): as (ε_1, ε_1) = 1, his scalar q^((ω_1,ω_1)/2) is r. Y_1 = π T_n⋯T_1 is his Y_1 = T_(ω_1) of p.7, as ω_1 = π s_n⋯s_1, not the t^(n/2) T_1⋯T_n π⁻¹ of Gorsky and Neguț. X_1 and its image determine those of the other X_r (`tau_fundamental`). -/
def tauMinus (r : Kˣ) : Algebra n (r ^ 2) v ≃ₐ[K] Algebra n (r ^ 2) v :=
  minusEquiv r

/-- The relations that cut the algebra with `e^N = q` down to the weight lattice of `A_n`:
`X_1 ⋯ X_N = 1` and `π^N = 1`.

See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks -/
inductive WeightRelation (n : ℕ) (u v : Kˣ) :
    ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v → ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v → Prop
  | prod_x : WeightRelation n u v
      ((Words.liftProd tUnit xUnit (n + 1) : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) 1
  | pi_pow : WeightRelation n u v
      (((piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) ^ (n + 1) :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) 1

/-- Cherednik's double affine Hecke algebra of type `A_n` on the weight lattice, over a field with
`u = q^(1/(2N))`, `N = n + 1`, and `v = t^(1/2)`: the algebra with `q = u^(2N)` and `e = u²` in
which `X_1 ⋯ X_N = 1` and `π^N = 1`.  The element `X_(i+1)` is `X_b` for the weight of the
`(i+1)`-st coordinate vector.

See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks
Convention: P is the quotient of ℤ^N by (1, …, 1); π X_i π⁻¹ = q^(1/N) X_(i+1). -/
def WeightAlgebra (n : ℕ) (u v : Kˣ) : Type _ :=
  RingQuot (WeightRelation n u v)
deriving Ring, _root_.Algebra K

/-- The quotient map onto the algebra on the weight lattice. -/
def toWeight (n : ℕ) (u v : Kˣ) :
    ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K] WeightAlgebra n u v :=
  RingQuot.mkAlgHom K _

/-- The products `X_1 ⋯ X_N` and `π^N` are `1` on the weight lattice. -/
theorem toWeight_one (n : ℕ) (u v : Kˣ) :
    Units.map (toWeight n u v :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v)
        (Words.liftProd tUnit xUnit (n + 1)) = 1 ∧
      Units.map (toWeight n u v :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v) (piUnit ^ (n + 1)) = 1 :=
  ⟨Units.ext ((RingQuot.mkAlgHom_rel K .prod_x).trans (map_one _)),
    Units.ext ((RingQuot.mkAlgHom_rel K .pi_pow).trans (map_one _))⟩

variable {u : Kˣ}

/-- An endomorphism that keeps the two products equal to `1` respects the relations of the weight
lattice. -/
theorem toWeight_respects (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K]
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
    (h : Units.map ((toWeight n u v).comp f :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v)
        (Words.liftProd tUnit xUnit (n + 1)) = 1)
    (h' : Units.map ((toWeight n u v).comp f :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* WeightAlgebra n u v)
        (piUnit ^ (n + 1)) = 1) :
    ∀ a b, WeightRelation n u v a b → toWeight n u v (f a) = toWeight n u v (f b) := by
  intro a b hab
  cases hab with
  | prod_x => exact (congrArg Units.val h).trans (map_one ((toWeight n u v).comp f)).symm
  | pi_pow => exact (congrArg Units.val h').trans (map_one ((toWeight n u v).comp f)).symm

/-- An endomorphism that respects the relations of the weight lattice descends. -/
def descend (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K]
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
    (hf : ∀ a b, WeightRelation n u v a b → toWeight n u v (f a) = toWeight n u v (f b)) :
    WeightAlgebra n u v →ₐ[K] WeightAlgebra n u v :=
  RingQuot.liftAlgHom K ⟨(toWeight n u v).comp f, fun {a b} hab => hf a b hab⟩

/-- The descent of an endomorphism on the image of an element. -/
theorem descend_toWeight (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K]
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) (hf) (a) :
    descend f hf (toWeight n u v a) = toWeight n u v (f a) :=
  RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _

/-- Mutually inverse endomorphisms that respect the relations of the weight lattice descend to an
automorphism. -/
def descendEquiv (f g : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K]
      ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
    (hfg : f.comp g = AlgHom.id K _) (hgf : g.comp f = AlgHom.id K _)
    (hf : ∀ a b, WeightRelation n u v a b → toWeight n u v (f a) = toWeight n u v (f b))
    (hg : ∀ a b, WeightRelation n u v a b → toWeight n u v (g a) = toWeight n u v (g b)) :
    WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v :=
  AlgEquiv.ofAlgHom (descend f hf) (descend g hg)
    (RingQuot.ringQuot_ext' K _ _ (AlgHom.ext fun a => by
      show descend f hf (descend g hg (toWeight n u v a)) = toWeight n u v a
      rw [descend_toWeight, descend_toWeight]
      exact congrArg (toWeight n u v) (DFunLike.congr_fun hfg a)))
    (RingQuot.ringQuot_ext' K _ _ (AlgHom.ext fun a => by
      show descend g hg (descend f hf (toWeight n u v a)) = toWeight n u v a
      rw [descend_toWeight, descend_toWeight]
      exact congrArg (toWeight n u v) (DFunLike.congr_fun hgf a)))

/-- The scalar factor `u^(-nN) (u²)^(N choose 2)` is `1`. -/
theorem weight_scalar_plus (n : ℕ) (u : Kˣ) :
    (u ^ n)⁻¹ ^ (n + 1) * (u ^ 2) ^ (n + 1).choose 2 = 1 := by
  have h : 2 * (n + 1).choose 2 = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [Nat.mul_add, ih]
      ring
  rw [inv_pow, ← pow_mul, ← pow_mul, h, inv_mul_cancel]

/-- The scalar factor `(u^n u² u^(-2N))^N (u²)^(N choose 2)` is `1`. -/
theorem weight_scalar_minus (n : ℕ) (u : Kˣ) :
    (u ^ n * (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹)) ^ (n + 1) * (u ^ 2) ^ (n + 1).choose 2 = 1 := by
  have : u ^ n * (u ^ 2 * (u ^ (2 * (n + 1)))⁻¹) = (u ^ n)⁻¹ := by
    rw [show 2 * (n + 1) = n + (n + 2) by ring, pow_add u n, pow_add u n]
    group
  rw [this, weight_scalar_plus]

/-- Cherednik's `τ₊` respects the relations of the weight lattice in both directions. -/
theorem plusEquiv_weight (n : ℕ) (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let f : A ≃ₐ[K] A := plusEquiv (u ^ n)⁻¹
    ∀ g ∈ ({(f : A →ₐ[K] A), (f.symm : A →ₐ[K] A)} : Set (A →ₐ[K] A)),
      ∀ a b, WeightRelation n u v a b → toWeight n u v (g a) = toWeight n u v (g b) := by
  intro A f g hg
  obtain ⟨h1, h2⟩ := toWeight_one n u v
  have hx : Units.map ((f : A →ₐ[K] A) : A →* A) (Words.liftProd tUnit xUnit (n + 1)) =
      Words.liftProd tUnit xUnit (n + 1) := by
    rw [Words.map_liftProd]
    exact congrArg₂ (fun a b => Words.liftProd a b (n + 1))
      (funext (piHom_apply _).2.2) (piHom_apply _).1
  have hp : Units.map ((f : A →ₐ[K] A) : A →* A) (piUnit ^ (n + 1)) =
      Words.liftProd tUnit xUnit (n + 1) * piUnit ^ (n + 1) := by
    rw [map_pow]
    refine (congrArg (· ^ (n + 1)) (piHom_apply _).2.1).trans ?_
    rw [rels.pow_plus (scalar_central _), scalar, scalar, ← map_pow, ← map_pow, ← map_mul,
      weight_scalar_plus, map_one, one_mul]
  rcases hg with rfl | rfl
  · refine toWeight_respects _ ?_ ?_ <;> rw [map_comp]
    · rw [hx, h1]
    · rw [hp, map_mul, h1, h2, one_mul]
  · have key : ∀ w : Aˣ, Units.map ((f.symm : A →ₐ[K] A) : A →* A)
        (Units.map ((f : A →ₐ[K] A) : A →* A) w) = w :=
      fun w => Units.ext (f.symm_apply_apply _)
    have hx' := key (Words.liftProd tUnit xUnit (n + 1))
    have hp' := key (piUnit ^ (n + 1))
    rw [hx] at hx'
    rw [hp, map_mul, hx'] at hp'
    refine toWeight_respects _ ?_ ?_ <;> rw [map_comp]
    · rw [hx', h1]
    · rw [eq_inv_mul_of_mul_eq hp', map_mul, map_inv, h1, h2, inv_one, one_mul]

/-- Cherednik's `τ₋` respects the relations of the weight lattice in both directions. -/
theorem minusEquiv_weight (n : ℕ) (u v : Kˣ) :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let f : A ≃ₐ[K] A := minusEquiv (u ^ n)
    ∀ g ∈ ({(f : A →ₐ[K] A), (f.symm : A →ₐ[K] A)} : Set (A →ₐ[K] A)),
      ∀ a b, WeightRelation n u v a b → toWeight n u v (g a) = toWeight n u v (g b) := by
  intro A f g hg
  obtain ⟨h1, h2⟩ := toWeight_one n u v
  have hp : Units.map ((f : A →ₐ[K] A) : A →* A) (piUnit ^ (n + 1)) = piUnit ^ (n + 1) := by
    rw [map_pow]
    exact congrArg (· ^ (n + 1)) (xHom_apply _).2.1
  have hx : Units.map ((f : A →ₐ[K] A) : A →* A) (Words.liftProd tUnit xUnit (n + 1)) =
      Words.liftProd tUnit xUnit (n + 1) * piUnit ^ (n + 1) := by
    rw [Words.map_liftProd]
    refine (congrArg₂ (fun a b => Words.liftProd a b (n + 1))
      (funext (xHom_apply _).2.2) (xHom_apply _).1).trans ?_
    rw [y, rels.liftProd_minus (scalar_central _), scalar, scalar, scalar, ← map_mul, ← map_pow,
      ← map_pow, ← map_mul, weight_scalar_minus, map_one, one_mul]
  rcases hg with rfl | rfl
  · refine toWeight_respects _ ?_ ?_ <;> rw [map_comp]
    · rw [hx, map_mul, h1, h2, one_mul]
    · rw [hp, h2]
  · have key : ∀ w : Aˣ, Units.map ((f.symm : A →ₐ[K] A) : A →* A)
        (Units.map ((f : A →ₐ[K] A) : A →* A) w) = w :=
      fun w => Units.ext (f.symm_apply_apply _)
    have hx' := key (Words.liftProd tUnit xUnit (n + 1))
    have hp' := key (piUnit ^ (n + 1))
    rw [hp] at hp'
    rw [hx, map_mul, hp'] at hx'
    refine toWeight_respects _ ?_ ?_ <;> rw [map_comp]
    · rw [eq_mul_inv_of_mul_eq hx', map_mul, map_inv, h1, h2, inv_one, one_mul]
    · rw [hp', h2]

/-- Cherednik's `τ₊` on the weight lattice: it fixes all `X_b` and the `T_i` and sends `Y_(ω_1)` to
`q^(-(ω_1,ω_1)/2) X_(ω_1) Y_(ω_1)`, where `q^((ω_1,ω_1)/2) = u^n`.

See more: cherednik-jones-polynomials-torus p.8
See more: standard textbooks -/
def weightTauPlus (n : ℕ) (u v : Kˣ) : WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v :=
  descendEquiv (piHom (u ^ n)⁻¹) (piInvHom (u ^ n)⁻¹⁻¹) (piHom_inverse _).1 (piHom_inverse _).2
    (plusEquiv_weight n u v _ (Or.inl rfl))
    (plusEquiv_weight n u v _ (Or.inr rfl))

/-- Cherednik's `τ₋` on the weight lattice: it fixes all `Y_b` and the `T_i` and sends `X_(ω_1)` to
`q^((ω_1,ω_1)/2) Y_(ω_1) X_(ω_1)`.

See more: cherednik-jones-polynomials-torus p.8
See more: standard textbooks -/
def weightTauMinus (n : ℕ) (u v : Kˣ) : WeightAlgebra n u v ≃ₐ[K] WeightAlgebra n u v :=
  descendEquiv (xHom (u ^ n)) (xInvHom (u ^ n)⁻¹) (xHom_inverse _).1 (xHom_inverse _).2
    (minusEquiv_weight n u v _ (Or.inl rfl))
    (minusEquiv_weight n u v _ (Or.inr rfl))

end DAHA.TypeA
