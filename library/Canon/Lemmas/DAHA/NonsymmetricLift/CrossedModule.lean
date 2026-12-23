/-
Representations of the crossed product as pairs of operators with an involution.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.Lemmas.DAHA.NonsymmetricLift.Sequence
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX

/-!
# Operators and modules over the crossed product

A triple `X`, `Y`, `s` of operators as in `DAHA.RankOne.TorusRep` is the same as an action of the
crossed product `A_q ⋊ ℤ/2`; in it `e (i, k)` acts as `q ^ (-i k) X ^ i Y ^ k`, and a map of
symmetrised operators which agrees on `(1, 0)` and `(0, 1)` agrees on the whole symmetric part.

## Main results

* `DAHA.RankOne.TorusRep.crossedHom`: the action of the crossed product.
* `DAHA.RankOne.TorusRep.ofModule`: the operators of a module over the crossed product.
* `DAHA.RankOne.TorusRep.intertwines_symmetric`: the symmetric part is controlled by two
  elements when `q² - q⁻²` is cancellable.
-/

open Skein
open scoped LaurentPolynomial

noncomputable section

namespace DAHA.RankOne.TorusRep

variable {R : Type*} [CommRing R] {q : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]
  (σ : TorusRep R q V)

/-- The determinant form of two exponents is their determinant. -/
theorem detForm_val (a b : ℤ × ℤ) : detForm a b = a.1 * b.2 - b.1 * a.2 := by
  show a.1 * b.2 - a.2 * b.1 = _
  ring

/-- The quantum torus acting through the monomials. -/
def torusHom : QuantumTorus R q detForm →ₐ[R] Module.End R V :=
  QuantumTorus.lift (fun v => ((q ^ (-(v.1 * v.2)) : Rˣ) : R) • σ.mono v.1 v.2)
    (fun a b => by
      rw [smul_mul_smul_comm, σ.mono_mul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add, detForm_val, Prod.fst_add,
        Prod.snd_add]
      congr 3
      ring_nf)
    (by simp [σ.mono_zero_zero])

/-- The generator at `(i, k)` acts as `q ^ (-i k) X ^ i Y ^ k`. -/
theorem torusHom_e (v : ℤ × ℤ) :
    σ.torusHom (QuantumTorus.e q detForm v) =
      ((q ^ (-(v.1 * v.2)) : Rˣ) : R) • σ.mono v.1 v.2 := by
  rw [torusHom, QuantumTorus.lift_e]

/-- The action of the group of order two. -/
def involutionHom : Multiplicative (ZMod 2) →* Module.End R V where
  toFun g := if g = 1 then 1 else σ.s
  map_one' := if_pos rfl
  map_mul' g h := by
    have key : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := fun g =>
      (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;> simp [h1, h2, σ.s_mul_s]

/-- The action of the crossed product. -/
def crossedHom : CrossedProduct R q →ₐ[R] Module.End R V :=
  SkewMonoidAlgebra.liftNCAlgHom σ.torusHom σ.involutionHom fun {x y} => by
    rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd) with h | h
    · obtain rfl : y = 1 := h
      rw [one_smul, map_one, mul_one, one_mul]
    · obtain rfl : y = Multiplicative.ofAdd 1 := h
      have hs : σ.involutionHom (Multiplicative.ofAdd 1) = σ.s := rfl
      have key : ∀ v, σ.torusHom (Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm v) *
          σ.s = σ.s * σ.torusHom (QuantumTorus.e q detForm v) := fun v => by
        rw [show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm v =
          QuantumTorus.sigma q detForm (QuantumTorus.e q detForm v) from rfl,
          QuantumTorus.sigma_e, torusHom_e, torusHom_e, Prod.fst_neg, Prod.snd_neg, neg_mul_neg,
          smul_mul_assoc, mul_smul_comm, σ.s_mul_mono]
      rw [hs]
      induction (Submodule.eq_top_iff'.1 (QuantumTorus.span_e (q := q) (ω := detForm)) x)
        using Submodule.span_induction with
      | mem x hx => obtain ⟨v, rfl⟩ := hx; exact key v
      | zero => simp
      | add a b _ _ ha hb => simp only [smul_add, map_add, add_mul, mul_add, ha, hb]
      | smul r a _ ha =>
        rw [smul_comm (Multiplicative.ofAdd (1 : ZMod 2)) r a, map_smul σ.torusHom r,
          map_smul σ.torusHom r, smul_mul_assoc,
          ha, mul_smul_comm]

/-- On the quantum torus the action of the crossed product is the torus action. -/
theorem crossedHom_ofTorus (x : QuantumTorus R q detForm) :
    σ.crossedHom (ofTorus q x) = σ.torusHom x := by
  show SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single 1 x) = _
  rw [SkewMonoidAlgebra.liftNC_single, map_one, mul_one]
  rfl

/-- The generator `s` of the crossed product acts as the involution. -/
theorem crossedHom_s : σ.crossedHom (DAHA.RankOne.s q) = σ.s := by
  show SkewMonoidAlgebra.liftNC _ _
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : QuantumTorus R q detForm)) = _
  rw [SkewMonoidAlgebra.liftNC_single]
  show σ.torusHom 1 * σ.involutionHom _ = _
  rw [map_one, one_mul]
  rfl

/-- The threaded element at `(i, k)` acts as a multiple of the symmetrised monomial. -/
theorem crossedHom_threaded (v : ℤ × ℤ) :
    σ.crossedHom (ofTorus q (QuantumTorus.threaded q detForm v : QuantumTorus R q detForm)) =
      ((q ^ (-(v.1 * v.2)) : Rˣ) : R) • σ.symm v.1 v.2 := by
  rw [crossedHom_ofTorus, QuantumTorus.coe_threaded, map_add, torusHom_e, torusHom_e,
    Prod.fst_neg, Prod.snd_neg, neg_mul_neg, symm, smul_add]

/-- The symmetric part of a submodule stable under the monomials and the involution is stable
under the crossed product. -/
theorem crossedHom_mem {W : Submodule R V} (hm : ∀ i k, ∀ w ∈ W, σ.mono i k w ∈ W)
    (hs : ∀ w ∈ W, σ.s w ∈ W) (a : CrossedProduct R q) {w : V} (hw : w ∈ W) :
    σ.crossedHom a w ∈ W := by
  have ht : ∀ (x : QuantumTorus R q detForm), ∀ w ∈ W, σ.torusHom x w ∈ W := fun x => by
    induction (Submodule.eq_top_iff'.1 (QuantumTorus.span_e (q := q) (ω := detForm)) x)
      using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact fun w hw => by rw [torusHom_e]; exact W.smul_mem _ (hm _ _ w hw)
    | zero => simp
    | add a b _ _ ha hb => exact fun w hw => by rw [map_add]; exact W.add_mem (ha w hw) (hb w hw)
    | smul r a _ ha => exact fun w hw => by rw [map_smul]; exact W.smul_mem _ (ha w hw)
  induction a using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g x =>
    show (SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single g x) : Module.End R V) w ∈ W
    rw [SkewMonoidAlgebra.liftNC_single]
    refine ht x _ ?_
    rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd) with h | h
    · obtain rfl : g = 1 := h
      rw [map_one]
      exact hw
    · obtain rfl : g = Multiplicative.ofAdd 1 := h
      exact hs w hw
  | add a b ha hb => rw [map_add]; exact W.add_mem ha hb

section OfModule

variable (q) (M : Type*) [AddCommGroup M] [Module (CrossedProduct R q) M] [Module R M]
  [IsScalarTower R (CrossedProduct R q) M]

/-- The action of a module as a homomorphism of algebras. -/
def actionHom : CrossedProduct R q →ₐ[R] Module.End R M :=
  Algebra.lsmul R R M

/-- The unit of a generator acting on a module. -/
def actionUnit (v : ℤ × ℤ) : (Module.End R M)ˣ :=
  Units.map (((actionHom q M).comp (ofTorus q) : QuantumTorus R q detForm →ₐ[R] Module.End R M) :
      QuantumTorus R q detForm →* Module.End R M)
    (QuantumTorus.eUnit q detForm v)

/-- The unit of a generator acts as that generator. -/
theorem coe_actionUnit (v : ℤ × ℤ) : (actionUnit q M v : Module.End R M) =
    actionHom q M (ofTorus q (QuantumTorus.e q detForm v)) := rfl

/-- The inverse of that unit is the action of the opposite generator. -/
theorem coe_inv_actionUnit (v : ℤ × ℤ) (h : detForm v v = 0) :
    ((actionUnit q M v)⁻¹ : (Module.End R M)ˣ) =
      actionHom q M (ofTorus q (QuantumTorus.e q detForm (-v))) := by
  rw [actionUnit, ← map_inv, ← zpow_neg_one, QuantumTorus.eUnit_zpow v h, neg_one_smul]
  rfl

/-- The operators of a module over the crossed product. -/
def ofModule : TorusRep R q M where
  X := actionUnit q M (1, 0)
  Y := actionUnit q M (0, 1)
  s := actionHom q M (DAHA.RankOne.s q)
  s_mul_s := by
    rw [← map_mul, ← map_one (actionHom q M)]
    congr 1
    rw [DAHA.RankOne.s, SkewMonoidAlgebra.single_mul_single, smul_one, one_mul,
      SkewMonoidAlgebra.one_def]
    congr 1
  X_mul_Y := by
    rw [coe_actionUnit, coe_actionUnit, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      QuantumTorus.e_mul_e_comm, map_smul, map_smul, detForm_val, detForm_val,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    norm_num
  s_mul_X := by
    rw [coe_inv_actionUnit q M _ (by simp [detForm_val]), coe_actionUnit, ← map_mul, ← map_mul]
    congr 1
    rw [DAHA.RankOne.s, ofTorus_apply, ofTorus_apply, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, one_smul, mul_one, one_mul,
      show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm (1, 0) =
        QuantumTorus.sigma q detForm (QuantumTorus.e q detForm (1, 0)) from rfl,
      QuantumTorus.sigma_e]
  s_mul_Y := by
    rw [coe_inv_actionUnit q M _ (by simp [detForm_val]), coe_actionUnit, ← map_mul, ← map_mul]
    congr 1
    rw [DAHA.RankOne.s, ofTorus_apply, ofTorus_apply, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, one_smul, mul_one, one_mul,
      show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm (0, 1) =
        QuantumTorus.sigma q detForm (QuantumTorus.e q detForm (0, 1)) from rfl,
      QuantumTorus.sigma_e]

/-- The involution of a module over the crossed product is the action of `s`. -/
theorem ofModule_s_apply (m : M) : (ofModule q M).s m = DAHA.RankOne.s q • m := rfl

/-- The monomial at `(i, k)` is `q ^ (i k)` times the generator at `(i, k)`. -/
theorem ofModule_mono_apply (i k : ℤ) (m : M) : (ofModule q M).mono i k m =
    ((q ^ (i * k) : Rˣ) : R) • ofTorus q (QuantumTorus.e q detForm (i, k)) • m := by
  have hi : ((1, 0) : ℤ × ℤ) = (1, 0) ∧ i • ((1, 0) : ℤ × ℤ) = (i, 0) := ⟨rfl, by simp⟩
  have hk : k • ((0, 1) : ℤ × ℤ) = (0, k) := by simp
  have e : QuantumTorus.e q detForm (i, 0) * QuantumTorus.e q detForm (0, k) =
      ((q ^ (i * k) : Rˣ) : R) • QuantumTorus.e q detForm (i, k) := by
    rw [QuantumTorus.e_mul_e, detForm_val]
    simp
  show (((actionUnit q M (1, 0)) ^ i * (actionUnit q M (0, 1)) ^ k : (Module.End R M)ˣ) :
    Module.End R M) m = _
  rw [actionUnit, actionUnit, ← map_zpow, ← map_zpow, ← map_mul,
    QuantumTorus.eUnit_zpow _ (by simp [detForm_val]),
    QuantumTorus.eUnit_zpow _ (by simp [detForm_val]), hi.2, hk]
  show actionHom q M (ofTorus q (QuantumTorus.e q detForm (i, 0) *
    QuantumTorus.e q detForm (0, k))) m = _
  rw [e, map_smul, map_smul]
  rfl

/-- The symmetrised monomial at `(i, k)` is a multiple of the threaded element. -/
theorem ofModule_symm_apply (i k : ℤ) (m : M) : (ofModule q M).symm i k m =
    ((q ^ (i * k) : Rˣ) : R) •
      ofTorus q (QuantumTorus.threaded q detForm (i, k) : QuantumTorus R q detForm) • m := by
  rw [symm, LinearMap.add_apply, ofModule_mono_apply, ofModule_mono_apply,
    QuantumTorus.coe_threaded, map_add, add_smul, smul_add, neg_mul_neg]
  rfl

end OfModule

/-- **Two elements control the symmetric part.** A linear map that intertwines `(1, 0)_T` and
`(0, 1)_T` intertwines the whole symmetric part, when `q² - q⁻²` is cancellable in the target. -/
theorem intertwines_symmetric [Invertible (2 : R)] {N : Type*} [AddCommGroup N] [Module R N]
    (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R N) (Ψ : N →ₗ[R] V)
    (hV : ∀ v : V, ((q : R) ^ 4 - 1) • v = 0 → v = 0)
    (hX : ∀ m, Ψ (ρ (QuantumTorus.threaded q detForm (1, 0)) m) = σ.symm 1 0 (Ψ m))
    (hY : ∀ m, Ψ (ρ (QuantumTorus.threaded q detForm (0, 1)) m) = σ.symm 0 1 (Ψ m))
    (w : QuantumTorus.symmetricSubalgebra q detForm) (m : N) :
    Ψ (ρ w m) = σ.crossedHom (ofTorus q (w : QuantumTorus R q detForm)) (Ψ m) := by
  set π : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R V :=
    σ.crossedHom.comp ((ofTorus q).comp (QuantumTorus.symmetricSubalgebra q detForm).val)
  let W : Subalgebra R (QuantumTorus.symmetricSubalgebra q detForm) :=
    { carrier := {w | ∀ m, Ψ (ρ w m) = π w (Ψ m)}
      one_mem' := fun m => by simp
      mul_mem' := fun {a b} ha hb m => by
        simp only [map_mul, Module.End.mul_apply]
        rw [ha, hb]
      add_mem' := fun {a b} ha hb m => by simp only [map_add, LinearMap.add_apply, ha m, hb m]
      zero_mem' := fun m => by simp
      algebraMap_mem' := fun r m => by simp [Algebra.algebraMap_eq_smul_one] }
  suffices h : w ∈ W from h m
  set th : ℤ → ℤ → QuantumTorus.symmetricSubalgebra q detForm :=
    fun i k => QuantumTorus.threaded q detForm (i, k) with hth
  have hu : ∀ (u : Rˣ) (a : QuantumTorus.symmetricSubalgebra q detForm),
      (u : R) • a ∈ W → a ∈ W := fun u a h => by
    have h1 := W.smul_mem h ((u⁻¹ : Rˣ) : R)
    rwa [smul_smul, Units.inv_mul, one_smul] at h1
  have h10 : th 1 0 ∈ W := fun m => (hX m).trans (by
    show σ.symm 1 0 (Ψ m) = σ.crossedHom
      (ofTorus q (QuantumTorus.threaded q detForm (1, 0) : QuantumTorus R q detForm)) (Ψ m)
    rw [crossedHom_threaded]
    simp)
  have h01 : th 0 1 ∈ W := fun m => (hY m).trans (by
    show σ.symm 0 1 (Ψ m) = σ.crossedHom
      (ofTorus q (QuantumTorus.threaded q detForm (0, 1) : QuantumTorus R q detForm)) (Ψ m)
    rw [crossedHom_threaded]
    simp)
  have h00 : th 0 0 ∈ W := by
    show QuantumTorus.threaded q detForm (0 : ℤ × ℤ) ∈ W
    rw [QuantumTorus.threaded_zero]
    exact W.natCast_mem 2
  have hmul : ∀ a b : ℤ × ℤ, QuantumTorus.threaded q detForm a * QuantumTorus.threaded q detForm b =
      ((q ^ (a.1 * b.2 - b.1 * a.2) : Rˣ) : R) • th (a.1 + b.1) (a.2 + b.2) +
        ((q ^ (-(a.1 * b.2 - b.1 * a.2)) : Rˣ) : R) • th (a.1 - b.1) (a.2 - b.2) := fun a b => by
    rw [QuantumTorus.threaded_mul_threaded, detForm_val]
    rfl
  -- the diagonal element
  have h11 : th 1 1 ∈ W := fun m => by
    have hp : th 1 0 * th 0 1 ∈ W := W.mul_mem h10 h01
    have hp' : th 0 1 * th 1 0 ∈ W := W.mul_mem h01 h10
    have e : ((q : R) ^ 4 - 1) • th 1 1 =
        ((q ^ (3 : ℤ) : Rˣ) : R) • (th 1 0 * th 0 1) - (q : R) • (th 0 1 * th 1 0) := by
      simp only [hth]
      rw [hmul, hmul]
      simp only [hth]
      norm_num [smul_add, smul_smul, ← QuantumTorus.threaded_neg ((-1, 1) : ℤ × ℤ), zpow_ofNat,
        ← mul_assoc]
      have hi : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
      match_scalars <;> grind
    have hc : ((q : R) ^ 4 - 1) • th 1 1 ∈ W := by
      rw [e]
      exact W.sub_mem (W.smul_mem hp _) (W.smul_mem hp' _)
    have h := hc m
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul] at h
    exact sub_eq_zero.1 (hV _ (by rw [smul_sub, h, sub_self]))
  -- the two recurrences
  have stepi : ∀ i k, th i k ∈ W → th (i - 1) k ∈ W → th (i + 1) k ∈ W := fun i k h1 h0 => by
    refine hu (q ^ k) _ ?_
    have e := hmul (1, 0) (i, k)
    have := W.sub_mem (W.mul_mem h10 h1) (W.smul_mem h0 ((q ^ (-k) : Rˣ) : R))
    rw [hth] at this ⊢
    simp only at this ⊢
    rw [e] at this
    simp only [hth, one_mul, mul_zero, sub_zero, zero_add, zero_sub] at this
    rw [show ((1 - i, -k) : ℤ × ℤ) = -(i - 1, k) by simp, QuantumTorus.threaded_neg,
      add_comm 1 i] at this
    simpa using this
  have stepk : ∀ i k, th i k ∈ W → th i (k - 1) ∈ W → th i (k + 1) ∈ W := fun i k h1 h0 => by
    refine hu (q ^ (-i)) _ ?_
    have e := hmul (0, 1) (i, k)
    have := W.sub_mem (W.mul_mem h01 h1) (W.smul_mem h0 ((q ^ i : Rˣ) : R))
    rw [hth] at this ⊢
    simp only at this ⊢
    rw [e] at this
    simp only [hth, mul_one, zero_mul, zero_sub, zero_add, neg_neg] at this
    rw [show ((-i, 1 - k) : ℤ × ℤ) = -(i, k - 1) by simp, QuantumTorus.threaded_neg,
      add_comm 1 k] at this
    simpa using this
  have both : ∀ (P : ℤ → Prop), (∀ n, P n → P (n - 1) → P (n + 1)) →
      (∀ n, P (n + 1) → P n → P (n - 1)) → P 0 → P 1 → ∀ n, P n := fun P hu hd p0 p1 n =>
    (Int.induction_on n (motive := fun n => P n ∧ P (n + 1)) ⟨p0, by simpa using p1⟩
      (fun i hi => ⟨hi.2, hu _ hi.2 (by simpa using hi.1)⟩)
      (fun i hi => ⟨hd _ hi.2 hi.1, by simpa using hi.1⟩)).1
  have hneg : ∀ i k, th (-i) (-k) ∈ W ↔ th i k ∈ W := fun i k => by
    simp only [hth]
    rw [show ((-i, -k) : ℤ × ℤ) = -(i, k) from rfl, QuantumTorus.threaded_neg]
  have stepi' : ∀ i k, th (i + 1) k ∈ W → th i k ∈ W → th (i - 1) k ∈ W := fun i k h2 h1 => by
    have h := stepi (-i) (-k) ((hneg _ _).2 h1)
      (by rw [show -i - 1 = -(i + 1) by ring]; exact (hneg _ _).2 h2)
    rw [show -i + 1 = -(i - 1) by ring] at h
    exact (hneg _ _).1 h
  have stepk' : ∀ i k, th i (k + 1) ∈ W → th i k ∈ W → th i (k - 1) ∈ W := fun i k h2 h1 => by
    have h := stepk (-i) (-k) ((hneg _ _).2 h1)
      (by rw [show -k - 1 = -(k + 1) by ring]; exact (hneg _ _).2 h2)
    rw [show -k + 1 = -(k - 1) by ring] at h
    exact (hneg _ _).1 h
  have hall : ∀ i k, th i k ∈ W := fun i k => by
    have c0 := both (fun k => th 0 k ∈ W) (stepk 0) (stepk' 0) h00 h01
    have c1 := both (fun k => th 1 k ∈ W) (stepk 1) (stepk' 1) h10 h11
    exact both (fun i => th i k ∈ W) (fun n => stepi n k) (fun n => stepi' n k) (c0 k) (c1 k) i
  have hw : (w : QuantumTorus R q detForm) ∈
      Submodule.span R (Set.range fun a => (QuantumTorus.threaded q detForm a :
        QuantumTorus R q detForm)) := by
    rw [← QuantumTorus.symmetricSubalgebra_toSubmodule_of_invertible fun a ha => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
      exact Prod.ext (by simpa using add_self_eq_zero.1 h1) (by simpa using add_self_eq_zero.1 h2)]
    exact w.2
  obtain ⟨w, hw'⟩ := w
  change w ∈ Submodule.span R _ at hw
  suffices h : w ∈ Submodule.map (QuantumTorus.symmetricSubalgebra q detForm).val.toLinearMap
      W.toSubmodule by
    obtain ⟨v, hv, rfl⟩ := h
    exact hv
  refine Submodule.span_le.2 ?_ hw
  rintro _ ⟨⟨i, k⟩, rfl⟩
  exact ⟨_, hall i k, rfl⟩

end DAHA.RankOne.TorusRep

end
