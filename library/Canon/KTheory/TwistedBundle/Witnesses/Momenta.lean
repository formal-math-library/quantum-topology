import Canon.KTheory.TwistedBundle.Witnesses.Basic
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Examples of twisted bundles: translations, pairings and momenta

The integers acting on the line, twistings of a point whose extension does not split, with a
quaternionic and a projective bundle, a chain with time reversal, whose translations act by phases
that depend on the momentum, and a plane with a particle-hole exchange.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory.TwistedSanity

/-! ### The integers acting on the line -/

/-- The integers acting on the line by translations. -/
abbrev shiftTwist : EquivariantTwist :=
  splitTwist ℝ (1 : Multiplicative ℤ →* ℤˣ) 1
    (fun n => ⟨fun x => x + (n.toAdd : ℝ), by fun_prop⟩) (fun x => by simp)
    fun m n x => by simp [add_assoc, add_comm (n.toAdd : ℝ)]

/-- No translation but the trivial one has a fixed point. -/
theorem shift_free (n : Multiplicative ℤ) (x : ℝ) (h : shiftTwist.act n x = x) : n = 1 := by
  have h' : x + (n.toAdd : ℝ) = x := h
  simpa using h'

/-- The operator by which an element of the split extension acts, the translation by `1` by `u`. -/
def shiftOp {n : ℕ} (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (e : Circle ⋊[signAut (1 : Multiplicative ℤ →* ℤˣ)] Multiplicative ℤ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  ((e.left : Circle) : ℂ) • (u ^ e.right.toAdd).toLinearMap

theorem shiftOp_mul {n : ℕ} (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (e e' : Circle ⋊[signAut (1 : Multiplicative ℤ →* ℤˣ)] Multiplicative ℤ) (v : Fin n → ℂ) :
    shiftOp u (e * e') v = shiftOp u e (shiftOp u e' v) := by
  simp [shiftOp, signAut_one_apply, zpow_add, smul_smul, mul_comm]

theorem shiftOp_inl {n : ℕ} (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (z : Circle) (v : Fin n → ℂ) :
    shiftOp u (SemidirectProduct.inl z) v = (z : ℂ) • v := by
  show (z : ℂ) • (u ^ (0 : ℤ)) v = (z : ℂ) • v
  rw [zpow_zero]
  rfl

/-- The trivial bundle over the line on which the translation by `1` acts by `u`. -/
def shiftBundle {n : ℕ} (u : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) : TwistedBundle shiftTwist :=
  operatorBundle (fun e _ => shiftOp u e) (fun e _ => map_add (shiftOp u e))
    (fun e _ => map_smul (shiftOp u e)) (fun e e' _ => shiftOp_mul u e e')
    (fun z _ => shiftOp_inl u z) (fun _ _ => shiftOp_inl u 1)
    fun e => (LinearMap.continuous_of_finiteDimensional (shiftOp u e)).comp continuous_snd

/-! ### Twistings that do not split -/

/-- An antilinear map of a line has no square `-1`. -/
theorem no_line_of_square_neg {V : Type} [AddCommGroup V] [Module ℂ V] {f : V → V}
    (hf : ∀ (a : ℂ) v, f (a • v) = starRingEnd ℂ a • f v) (hsq : ∀ v, f (f v) = -v) :
    Module.finrank ℂ V ≠ 1 := fun h => by
  obtain ⟨v, hv, hsp⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨a, ha⟩ := hsp (f v)
  have h₁ := hsq v
  rw [← ha, hf, ← ha, smul_smul, ← neg_one_smul ℂ v] at h₁
  have h₂ := congrArg Complex.re (smul_left_injective ℂ hv h₁)
  simp [Complex.mul_re] at h₂
  nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]

/-- A sign-valued pairing as a cocycle, or any bilinear one that the signs fix. -/
structure Pairing {A : Type} [CommGroup A] (φ : A →* ℤˣ) where
  /-- The pairing. -/
  toHom : A →* A →* Circle
  /-- Its values are fixed by the signs. -/
  fixed : ∀ g h k, signAct (φ g) (toHom h k) = toHom h k

namespace Pairing

variable {A : Type} [CommGroup A] {φ : A →* ℤˣ} (ω : Pairing φ)

/-- The extended group of a pairing. -/
structure Carrier (ω : Pairing φ) where
  /-- The phase. -/
  phase : Circle
  /-- The image in the base. -/
  base : A

instance : Mul (Carrier ω) :=
  ⟨fun x y => ⟨x.phase * signAct (φ x.base) y.phase * ω.toHom x.base y.base, x.base * y.base⟩⟩

instance : One (Carrier ω) := ⟨⟨1, 1⟩⟩

instance : Inv (Carrier ω) :=
  ⟨fun x => ⟨signAct (φ x.base) x.phase⁻¹ * ω.toHom x.base x.base, x.base⁻¹⟩⟩

theorem carrier_mul_assoc (x y z : Carrier ω) : x * y * z = x * (y * z) := by
  show Carrier.mk _ _ = Carrier.mk _ _
  congr 1
  · show x.phase * signAct (φ x.base) y.phase * ω.toHom x.base y.base *
        signAct (φ (x.base * y.base)) z.phase * ω.toHom (x.base * y.base) z.base =
      x.phase * signAct (φ x.base)
        (y.phase * signAct (φ y.base) z.phase * ω.toHom y.base z.base) *
        ω.toHom x.base (y.base * z.base)
    rw [map_mul φ, signAct_mul, signAct_mul, ω.fixed, map_mul ω.toHom, MonoidHom.mul_apply,
      map_mul, signAct_mul_sign]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · exact mul_assoc _ _ _

theorem carrier_one_mul (x : Carrier ω) : 1 * x = x := by
  show Carrier.mk ((1 : Circle) * signAct (φ 1) x.phase * ω.toHom 1 x.base) (1 * x.base) = x
  simp [signAct]

theorem carrier_inv_mul (x : Carrier ω) : x⁻¹ * x = 1 := by
  show Carrier.mk _ _ = Carrier.mk _ _
  congr 1
  · show signAct (φ x.base) x.phase⁻¹ * ω.toHom x.base x.base *
        signAct (φ x.base⁻¹) x.phase * ω.toHom x.base⁻¹ x.base = 1
    rw [map_inv φ, Int.units_inv_eq_self, map_inv ω.toHom, MonoidHom.inv_apply]
    rw [show signAct (φ x.base) x.phase⁻¹ = (signAct (φ x.base) x.phase)⁻¹ from inv_zpow _ _]
    rw [mul_right_comm _ (ω.toHom x.base x.base), inv_mul_cancel, one_mul, mul_inv_cancel]
  · exact inv_mul_cancel _

instance : Group (Carrier ω) :=
  .ofLeftAxioms (carrier_mul_assoc ω) (carrier_one_mul ω) (carrier_inv_mul ω)

theorem mul_phase (x y : Carrier ω) :
    (x * y).phase = x.phase * signAct (φ x.base) y.phase * ω.toHom x.base y.base := rfl

theorem mul_base (x y : Carrier ω) : (x * y).base = x.base * y.base := rfl

/-- The twisted extension of a pairing. -/
def extension : TwistedExtension φ where
  carrier := Carrier ω
  ext :=
    { inl :=
        { toFun := fun z => ⟨z, 1⟩
          map_one' := rfl
          map_mul' := fun z w => by
            show _ = Carrier.mk _ _
            simp [signAct] }
      rightHom := { toFun := Carrier.base, map_one' := rfl, map_mul' := fun _ _ => rfl }
      inl_injective := fun z w h => congrArg Carrier.phase h
      range_inl_eq_ker_rightHom := by
        ext x
        refine ⟨?_, fun hx => ⟨x.phase, ?_⟩⟩
        · rintro ⟨z, rfl⟩
          rfl
        · obtain ⟨p, g⟩ := x
          cases (MonoidHom.mem_ker.1 hx : g = 1)
          rfl
      rightHom_surjective := fun g => ⟨⟨1, g⟩, rfl⟩ }
  conj_inl e z := by
    refine mul_inv_eq_iff_eq_mul.2 ?_
    show Carrier.mk _ _ = Carrier.mk _ _
    simp [signAct, mul_comm]

/-- The twisting of a point by the extension of a pairing. -/
abbrev twist [Finite A] (c : A →* ℤˣ) : EquivariantTwist where
  space := PUnit.{1}
  sym := A
  antilinearSign := φ
  paritySign := c
  extension := ω.extension
  act _ := ContinuousMap.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  kernel := ⊥
  act_kernel _ _ _ := rfl
  lift := 1
  rightHom_lift n := by simp [Subgroup.mem_bot.1 n.2]
  scalar _ := ContinuousMap.const _ 1
  scalar_mul _ _ _ := (mul_one 1).symm
  normal := inferInstance
  antilinearSign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  paritySign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  conj_lift e n := by simp
  scalar_conj g n x := by simp [signAct]

end Pairing

/-- The pairing of the signs whose value at `(-1, -1)` is `-1`. -/
def kramersPairing : Pairing (MonoidHom.id ℤˣ) where
  toHom :=
    { toFun := fun g => if g = 1 then 1 else signCircle
      map_one' := if_pos rfl
      map_mul' := fun a b => by
        ext h
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl <;> simp [← map_mul] }
  fixed g h k := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;> simp [signAct, signCircle]

/-- Time reversal of square `-1` at a point: the extension does not split. -/
abbrev kramersTwist : EquivariantTwist := kramersPairing.twist 1

/-- The quaternion `j` on `ℂ²`. -/
def quaternionJ (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]

theorem quaternionJ_smul (a : ℂ) (v : Fin 2 → ℂ) :
    quaternionJ (a • v) = starRingEnd ℂ a • quaternionJ v := by
  ext i; fin_cases i <;> simp [quaternionJ]

theorem quaternionJ_add (v w : Fin 2 → ℂ) :
    quaternionJ (v + w) = quaternionJ v + quaternionJ w := by
  ext i; fin_cases i <;> simp [quaternionJ]; ring

theorem quaternionJ_sq (v : Fin 2 → ℂ) : quaternionJ (quaternionJ v) = -v := by
  ext i; fin_cases i <;> simp [quaternionJ]

/-- An element acts by its phase, after `j` if it is antilinear. -/
def kramersOp (e : kramersPairing.Carrier) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (e.phase : ℂ) • if e.base = 1 then v else quaternionJ v

theorem kramersOp_mul (e e' : kramersPairing.Carrier) (v : Fin 2 → ℂ) :
    kramersOp (e * e') v = kramersOp e (kramersOp e' v) := by
  unfold kramersOp
  rw [Pairing.mul_phase, Pairing.mul_base]
  rcases Int.units_eq_one_or e.base with hg | hg <;>
    rcases Int.units_eq_one_or e'.base with hg' | hg' <;>
    simp [kramersPairing, hg, hg', signAct,
      signCircle, quaternionJ_smul, quaternionJ_sq, smul_smul, ← Circle.coe_inv_eq_conj]

theorem continuous_kramersOp (e : kramersPairing.Carrier) : Continuous (kramersOp e) := by
  show Continuous fun v : Fin 2 → ℂ => (e.phase : ℂ) • if e.base = 1 then v else quaternionJ v
  rcases Int.units_eq_one_or e.base with hg | hg
  · simp [hg]; fun_prop
  · simp only [hg, show (-1 : ℤˣ) ≠ 1 by decide, if_false]
    have h : Continuous quaternionJ := continuous_pi fun i => by
      fin_cases i <;> simp [quaternionJ] <;> fun_prop
    exact h.const_smul (e.phase : ℂ)

theorem kramersOp_add (e : kramersPairing.Carrier) (v w : Fin 2 → ℂ) :
    kramersOp e (v + w) = kramersOp e v + kramersOp e w := by
  rcases Int.units_eq_one_or e.base with hg | hg <;> simp [kramersOp, hg, quaternionJ_add]

theorem kramersOp_smul (e : kramersPairing.Carrier) (a : ℂ) (v : Fin 2 → ℂ) :
    kramersOp e (a • v) = signConj e.base a • kramersOp e v := by
  rcases Int.units_eq_one_or e.base with hg | hg <;>
    simp [kramersOp, hg, signConj, quaternionJ_smul, smul_smul, mul_comm]

theorem kramersOp_inl (z : Circle) (v : Fin 2 → ℂ) : kramersOp ⟨z, 1⟩ v = (z : ℂ) • v := by
  simp only [kramersOp, if_true]

/-- **A quaternionic bundle**: `ℂ²` at a point with time reversal acting by `j`. -/
def kramersPlane : TwistedBundle kramersTwist :=
  operatorBundle (n := 2) (fun e _ => kramersOp e) (fun e _ => kramersOp_add e)
    (fun e _ => kramersOp_smul e) (fun e e' _ => kramersOp_mul e e') (fun z _ => kramersOp_inl z)
    (fun _ _ => kramersOp_inl 1) fun e => (continuous_kramersOp e).comp continuous_snd

/-- The clock-and-shift pairing of two copies of `ℤ/3`. -/
def heisenbergPairing : Pairing (1 : Multiplicative (ZMod 3 × ZMod 3) →* ℤˣ) where
  toHom :=
    { toFun := fun g =>
        { toFun := fun h => ZMod.toCircle (g.toAdd.2 * h.toAdd.1)
          map_one' := by simp
          map_mul' := fun h k => by simp [mul_add, AddChar.map_add_eq_mul] }
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [add_mul, AddChar.map_add_eq_mul] }
  fixed g h k := by simp [signAct]

/-- An element `(z, a, b)` acts on `ℂ³` by `z`, a shift by `a` and the clock raised to `b`. -/
def heisenbergOp (e : heisenbergPairing.Carrier) : (ZMod 3 → ℂ) →ₗ[ℂ] (ZMod 3 → ℂ) where
  toFun v i := (e.phase : ℂ) * (ZMod.toCircle (e.base.toAdd.2 * (i - e.base.toAdd.1)) : ℂ)
    * v (i - e.base.toAdd.1)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp [mul_left_comm]

theorem heisenbergOp_mul (e e' : heisenbergPairing.Carrier) (v : ZMod 3 → ℂ) :
    heisenbergOp (e * e') v = heisenbergOp e (heisenbergOp e' v) := by
  ext i
  have key : ∀ a b a' b' i : ZMod 3, (b + b') * (i - (a + a')) + b * a' =
      b * (i - a) + b' * (i - a - a') := by intros; ring
  show ((e * e').phase : ℂ) *
      (ZMod.toCircle ((e.base * e'.base).toAdd.2 * (i - (e.base * e'.base).toAdd.1)) : ℂ)
      * v (i - (e.base * e'.base).toAdd.1) = _
  rw [Pairing.mul_phase]
  simp only [heisenbergOp, LinearMap.coe_mk, AddHom.coe_mk, toAdd_mul, Prod.fst_add, Prod.snd_add]
  rw [show i - (e.base.toAdd.1 + e'.base.toAdd.1) =
    i - e.base.toAdd.1 - e'.base.toAdd.1 from sub_add_eq_sub_sub _ _ _]
  have h₁ := congrArg (fun t => (ZMod.toCircle t : ℂ))
    (key e.base.toAdd.1 e.base.toAdd.2 e'.base.toAdd.1 e'.base.toAdd.2 i)
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul, ← sub_add_eq_sub_sub] at h₁
  simp only [← sub_add_eq_sub_sub]
  simp [heisenbergPairing, signAct]
  linear_combination ((e.phase : ℂ) * (e'.phase : ℂ) *
    v (i - (e.base.toAdd.1 + e'.base.toAdd.1))) * h₁

theorem heisenbergOp_inl (z : Circle) (v : ZMod 3 → ℂ) : heisenbergOp ⟨z, 1⟩ v = (z : ℂ) • v := by
  ext i; simp [heisenbergOp]

/-- **A projective representation as a twisted bundle**: clock and shift on `ℂ³`. -/
def heisenbergSpace : TwistedBundle (heisenbergPairing.twist 1) :=
  operatorBundle (n := 3) (fun e _ => heisenbergOp e) (fun e _ => map_add (heisenbergOp e))
    (fun e _ => map_smul (heisenbergOp e)) (fun e e' _ => heisenbergOp_mul e e')
    (fun z _ => heisenbergOp_inl z) (fun _ _ => heisenbergOp_inl 1)
    fun e => (LinearMap.continuous_of_finiteDimensional
      (heisenbergOp e : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))).comp continuous_snd

/-! ### Phases that depend on the momentum -/

/-- Time reversal takes the momentum `z` to its conjugate. -/
def reverseMomentum (s : ℤˣ) : C(Circle, Circle) := ⟨fun z => z ^ (s : ℤ), by fun_prop⟩

theorem reverseMomentum_mul (s t : ℤˣ) (z : Circle) :
    reverseMomentum (s * t) z = reverseMomentum s (reverseMomentum t z) := by
  show z ^ ((s * t : ℤˣ) : ℤ) = (z ^ (t : ℤ)) ^ (s : ℤ)
  rw [← zpow_mul, mul_comm s t, Units.val_mul]

/-- The antiunitary elements are those that reverse time. -/
abbrev chainSign : Multiplicative ℤ × ℤˣ →* ℤˣ := MonoidHom.snd _ _

/-- The extended symmetry group of a chain with time reversal. -/
abbrev ChainExt : Type := Circle ⋊[signAut chainSign] (Multiplicative ℤ × ℤˣ)

/-- Translations commute with the extended group. -/
theorem chain_translation_comm (e : ChainExt) (n : Multiplicative ℤ × ℤˣ) (hn : n.2 = 1) :
    e * SemidirectProduct.inr n = SemidirectProduct.inr n * e := by
  refine SemidirectProduct.ext ?_ (mul_comm e.right n)
  show e.left * signAut chainSign e.right 1 = 1 * signAut chainSign n e.left
  rw [map_one, mul_one, one_mul]
  show e.left = e.left ^ ((n.2 : ℤˣ) : ℤ)
  rw [hn, Units.val_one, zpow_one]

/-- A chain with time reversal: over the circle of momenta the translation by `n` has the phase
`z ^ n` at `z`, and time reversal takes `z` to its conjugate. -/
abbrev chainTwist : EquivariantTwist where
  space := Circle
  sym := Multiplicative ℤ × ℤˣ
  antilinearSign := chainSign
  paritySign := 1
  extension := splitExtension chainSign
  act g := reverseMomentum g.2
  act_one z := zpow_one z
  act_mul g h z := reverseMomentum_mul g.2 h.2 z
  kernel := chainSign.ker
  act_kernel n hn z := by
    rw [show n.2 = 1 from hn]
    exact zpow_one z
  lift := SemidirectProduct.inr.comp chainSign.ker.subtype
  rightHom_lift _ := rfl
  scalar n := ⟨fun z => z ^ (n : Multiplicative ℤ × ℤˣ).1.toAdd, by fun_prop⟩
  scalar_mul m n z := zpow_add z _ _
  normal := inferInstance
  antilinearSign_kernel _ hn := hn
  paritySign_kernel _ _ := rfl
  conj_lift (e : ChainExt) n := by
    refine mul_inv_eq_iff_eq_mul.2 ((chain_translation_comm e n n.2).trans
      (congrArg (fun m => (SemidirectProduct.inr m : ChainExt) * e) ?_))
    show (n : Multiplicative ℤ × ℤˣ) = e.right * n * (e.right)⁻¹
    rw [mul_comm _ (n : Multiplicative ℤ × ℤˣ), mul_inv_cancel_right]
  scalar_conj g n z := by
    show (z ^ (g.2 : ℤ)) ^ (g * n * g⁻¹).1.toAdd =
      (z ^ (n : Multiplicative ℤ × ℤˣ).1.toAdd) ^ (g.2 : ℤ)
    rw [mul_comm g, mul_inv_cancel_right, ← zpow_mul, ← zpow_mul, mul_comm]

/-- The operator by which an element of the extended group carries the line over a momentum to the
line over `y`. -/
def chainOp (e : ChainExt) (y : Circle) (v : Fin 1 → ℂ) : Fin 1 → ℂ := fun i =>
  (e.left * y ^ e.right.1.toAdd : Circle) * signConj e.right.2 (v i)

theorem signConj_circle (s : ℤˣ) (z : Circle) : signConj s z = (z ^ (s : ℤ) : Circle) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [signConj, ← Circle.coe_inv_eq_conj]

theorem chainOp_mul (e e' : ChainExt) (y : Circle) (v : Fin 1 → ℂ) :
    chainOp (e * e') (reverseMomentum e.right.2 y) v =
      chainOp e (reverseMomentum e.right.2 y) (chainOp e' y v) := by
  have h : (e * e').left * reverseMomentum e.right.2 y ^ (e * e').right.1.toAdd =
      e.left * reverseMomentum e.right.2 y ^ e.right.1.toAdd *
        (e'.left * y ^ e'.right.1.toAdd) ^ (e.right.2 : ℤ) := by
    show e.left * e'.left ^ (e.right.2 : ℤ) *
        (y ^ (e.right.2 : ℤ)) ^ (e.right.1.toAdd + e'.right.1.toAdd) =
      e.left * (y ^ (e.right.2 : ℤ)) ^ e.right.1.toAdd * _
    rw [zpow_add, mul_zpow, ← zpow_mul y _ e'.right.1.toAdd, mul_comm (e.right.2 : ℤ), zpow_mul,
      mul_mul_mul_comm]
  ext i
  simp only [chainOp, map_mul, signConj_circle, signConj_signConj, ← mul_assoc, ← Circle.coe_mul]
  rw [h]
  rfl

theorem chainOp_add (e : ChainExt) (y : Circle) (v w : Fin 1 → ℂ) :
    chainOp e y (v + w) = chainOp e y v + chainOp e y w := by
  ext i; simp [chainOp, mul_add]

theorem chainOp_smul (e : ChainExt) (y : Circle) (a : ℂ) (v : Fin 1 → ℂ) :
    chainOp e y (a • v) = signConj e.right.2 a • chainOp e y v := by
  ext i; simp [chainOp, mul_left_comm]

theorem chainOp_inl (z x : Circle) (v : Fin 1 → ℂ) :
    chainOp (SemidirectProduct.inl z) x v = (z : ℂ) • v := by
  ext i; simp [chainOp, signConj]

theorem chainOp_lift (n : Multiplicative ℤ × ℤˣ) (hn : n.2 = 1) (x : Circle) (v : Fin 1 → ℂ) :
    chainOp (SemidirectProduct.inr n) (reverseMomentum n.2 x) v =
      ((x ^ n.1.toAdd : Circle) : ℂ) • v := by
  ext i; simp [chainOp, signConj, hn, reverseMomentum]

theorem chainOp_mul_reverse (e e' : ChainExt) (x : Circle) (v : Fin 1 → ℂ) :
    chainOp (e * e') (reverseMomentum (e * e').right.2 x) v =
      chainOp e (reverseMomentum e.right.2 (reverseMomentum e'.right.2 x))
        (chainOp e' (reverseMomentum e'.right.2 x) v) := by
  rw [← chainOp_mul, ← reverseMomentum_mul]
  rfl

theorem continuous_signConj (s : ℤˣ) : Continuous (signConj s) := by
  rcases Int.units_eq_one_or s with h | h
  · rw [h]; simpa [signConj] using continuous_id
  · rw [h]; simpa [signConj] using Complex.continuous_conj

theorem continuous_chainOp (e : ChainExt) :
    Continuous fun p : Circle × (Fin 1 → ℂ) => chainOp e (reverseMomentum e.right.2 p.1) p.2 :=
  continuous_pi fun i => ((continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp
    (continuous_const.mul (((reverseMomentum e.right.2).continuous.comp continuous_fst).zpow
      _))).mul ((continuous_signConj _).comp ((continuous_apply i).comp continuous_snd))

/-- The line over the momentum `z` on which translations act by the powers of `z` and time reversal
by conjugation. -/
def chainLine : TwistedBundle chainTwist :=
  operatorBundle (n := 1) (fun e x => chainOp e (reverseMomentum e.right.2 x))
    (fun _ _ => chainOp_add _ _) (fun _ _ => chainOp_smul _ _) chainOp_mul_reverse
    (fun z _ => chainOp_inl z _) (fun n x => chainOp_lift n n.2 x) continuous_chainOp

/-! ### A particle-hole exchange -/

/-- The group of order two acting trivially on a point, antilinearly and oddly. -/
abbrev particleHoleTwist : EquivariantTwist :=
  splitTwist PUnit.{1} (MonoidHom.id ℤˣ) (MonoidHom.id ℤˣ) (fun _ => ContinuousMap.id _)
    (fun _ => rfl) fun _ _ _ => rfl

/-- The action of the split extension on `ℂ²`, the odd element exchanging the two lines and
conjugating. -/
def particleHoleOp (e : RealExt) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((e.left : Circle) : ℂ) • if e.right = 1 then v else ![starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]

theorem particleHoleOp_mul (e e' : RealExt) (v : Fin 2 → ℂ) :
    particleHoleOp (e * e') v = particleHoleOp e (particleHoleOp e' v) := by
  rw [particleHoleOp, particleHoleOp, particleHoleOp, SemidirectProduct.mul_right,
    SemidirectProduct.mul_left]
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    rcases Int.units_eq_one_or e'.right with hg' | hg' <;>
    ext i <;> fin_cases i <;>
    simp [hg, hg', signAut, signAct, ← Circle.coe_inv_eq_conj, mul_assoc]

theorem particleHoleOp_add (e : RealExt) (v w : Fin 2 → ℂ) :
    particleHoleOp e (v + w) = particleHoleOp e v + particleHoleOp e w := by
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    ext i <;> fin_cases i <;> simp [particleHoleOp, hg, mul_add]

theorem particleHoleOp_smul (e : RealExt) (a : ℂ) (v : Fin 2 → ℂ) :
    particleHoleOp e (a • v) = signConj e.right a • particleHoleOp e v := by
  rcases Int.units_eq_one_or e.right with hg | hg <;>
    ext i <;> fin_cases i <;> simp [particleHoleOp, hg, signConj, mul_left_comm]

theorem continuous_particleHoleOp (e : RealExt) : Continuous (particleHoleOp e) := by
  rcases Int.units_eq_one_or e.right with hg | hg
  · exact ((continuous_id (X := Fin 2 → ℂ)).const_smul ((e.left : Circle) : ℂ)).congr
      fun v => by simp [particleHoleOp, hg]
  · have hu : Continuous fun v : Fin 2 → ℂ =>
        (![starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)] : Fin 2 → ℂ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Complex.continuous_conj.comp (continuous_apply (A := fun _ : Fin 2 => ℂ) 1)
      · exact Complex.continuous_conj.comp (continuous_apply (A := fun _ : Fin 2 => ℂ) 0)
    exact (hu.const_smul ((e.left : Circle) : ℂ)).congr fun v => by simp [particleHoleOp, hg]

theorem particleHoleOp_inl (z : Circle) (v : Fin 2 → ℂ) :
    particleHoleOp (SemidirectProduct.inl z) v = (z : ℂ) • v := by
  simp [particleHoleOp]

/-- `ℂ²` with the particle-hole exchange of the two lines. -/
def particleHolePlane : TwistedBundle particleHoleTwist :=
  operatorBundle (n := 2) (fun e _ => particleHoleOp e) (fun e _ => particleHoleOp_add e)
    (fun e _ => particleHoleOp_smul e) (fun e e' _ => particleHoleOp_mul e e')
    (fun z _ => particleHoleOp_inl z) (fun _ _ => particleHoleOp_inl 1)
    fun e => (continuous_particleHoleOp e).comp continuous_snd

/-- The quarter turn of `ℂ²`. -/
def quarterTurn : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, -v 0]
  invFun v := ![-v 1, v 0]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

end KTheory.TwistedSanity

end
