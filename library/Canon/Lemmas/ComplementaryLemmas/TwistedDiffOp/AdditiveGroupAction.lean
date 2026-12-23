import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Mathlib.Tactic.NoncommRing

/-!
# Actions of the additive group

Over a field of characteristic zero a locally nilpotent endomorphism `D` of a vector space
integrates to an action `exp (t D)` of the additive group, where `t` is its coordinate.

* `expComodule`: this action.
* `isAlgebraCoaction_expComodule`: if `D` is a derivation of an algebra, the action is by algebra
  automorphisms.
* `lieAction_expComodule`: the derivative of the action is `D`.
* `coact_adjointComodule`: a commutative group acts trivially on its Lie algebra.
-/

noncomputable section

open Finset Module.End Polynomial TensorProduct

universe u

namespace ComplementaryLemmas.AdditiveGroupAction

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

variable {k : Type} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The powers of `t D`, where `t` is the coordinate of the additive group. -/
theorem map_mulLeft_pow_tmul (D : Module.End k V) (n : ℕ) (v : V) (f : k[X]) :
    (TensorProduct.map D (LinearMap.mulLeft k (X : k[X])) ^ n) (v ⊗ₜ f) =
      (D ^ n) v ⊗ₜ (X ^ n * f) := by
  induction n generalizing v f with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, map_tmul, ih, pow_succ, pow_succ,
      Module.End.mul_apply, LinearMap.mulLeft_apply, mul_assoc]

theorem exists_map_mulLeft_pow {D : Module.End k V} (hD : ∀ v, ∃ n, (D ^ n) v = 0)
    (z : V ⊗[k] k[X]) :
    ∃ n, (TensorProduct.map D (LinearMap.mulLeft k (X : k[X])) ^ n) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul v f =>
    obtain ⟨n, hn⟩ := hD v
    exact ⟨n, by rw [map_mulLeft_pow_tmul, hn, zero_tmul]⟩
  | add z w hz hw =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hw
    exact ⟨max n m, by rw [map_add, pow_map_zero_of_le (le_max_left n m) hn,
      pow_map_zero_of_le (le_max_right n m) hm, add_zero]⟩

variable (D : Module.End k V) (hD : ∀ v, ∃ n, (D ^ n) v = 0)

/-- The map `v ↦ exp (t D) v`. -/
def expCoact : V →ₗ[k] V ⊗[k] k[X] :=
  locExp (TensorProduct.map D (LinearMap.mulLeft k (X : k[X]))) (exists_map_mulLeft_pow hD) ∘ₗ
    (TensorProduct.mk k V k[X]).flip 1

theorem expCoact_apply {v : V} {n : ℕ} (hn : (D ^ n) v = 0) :
    expCoact D hD v = ∑ i ∈ range n, (i.factorial : k)⁻¹ • ((D ^ i) v ⊗ₜ[k] ((X : k[X]) ^ i)) := by
  have h : (TensorProduct.map D (LinearMap.mulLeft k (X : k[X])) ^ n) (v ⊗ₜ 1) = 0 := by
    rw [map_mulLeft_pow_tmul, hn, zero_tmul]
  refine (locExp_apply_eq_truncExp (exists_map_mulLeft_pow hD) h le_rfl).trans ((truncExp_apply _ _ _).trans ?_)
  exact sum_congr rfl fun i _ => by rw [map_mulLeft_pow_tmul, mul_one]

variable [CharZero k]

/-- A locally nilpotent endomorphism `D` integrates to the action `exp (t D)` of the additive
group. -/
def expComodule : RightComodule k k[X] V where
  coact := expCoact D hD
  coassoc := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨n, hn⟩ := hD v
    have hn' (i : ℕ) : (D ^ n) ((D ^ i) v) = 0 := by
      rw [← Module.End.mul_apply, ← pow_add, pow_map_zero_of_le (Nat.le_add_right n i) hn]
    have hX (m : ℕ) : (m.factorial : k)⁻¹ • Coalgebra.comul (R := k) ((X : k[X]) ^ m) =
        ∑ p ∈ antidiagonal m, ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) •
          (((X : k[X]) ^ p.2) ⊗ₜ[k] ((X : k[X]) ^ p.1)) := by
      rw [Bialgebra.comul_pow, HopfPoint.AdditiveGroup.comul_X, add_comm,
        (Commute.all _ _).add_pow', smul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
        inv_factorial_mul_choose (HasAntidiagonal.mem_antidiagonal.1 hp)]
      simp
    let F (i j : ℕ) : V ⊗[k] (k[X] ⊗[k] k[X]) := ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) •
      ((D ^ (i + j)) v ⊗ₜ (((X : k[X]) ^ j) ⊗ₜ[k] ((X : k[X]) ^ i)))
    have h1 : TensorProduct.assoc k V k[X] k[X] ((expCoact D hD).rTensor k[X] (expCoact D hD v)) =
        ∑ i ∈ range n, ∑ j ∈ range n, F i j := by
      rw [expCoact_apply D hD hn, map_sum, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.rTensor_tmul, expCoact_apply D hD (hn' i), sum_tmul, map_smul,
        map_sum, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_tmul', map_smul, smul_smul, assoc_tmul, ← Module.End.mul_apply, ← pow_add,
        add_comm j]
    have h2 : (Coalgebra.comul (R := k) (A := k[X])).lTensor V (expCoact D hD v) =
        ∑ m ∈ range n, ∑ p ∈ antidiagonal m, F p.1 p.2 := by
      rw [expCoact_apply D hD hn, map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_smul, LinearMap.lTensor_tmul, ← tmul_smul, hX, tmul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [tmul_smul, ← HasAntidiagonal.mem_antidiagonal.1 hp]
    change TensorProduct.assoc k V k[X] k[X] ((expCoact D hD).rTensor k[X] (expCoact D hD v)) =
      (Coalgebra.comul (R := k) (A := k[X])).lTensor V (expCoact D hD v)
    rw [h1, h2]
    refine eq_of_sub_eq_zero ((Submodule.mem_bot k).1 (sum_range_sum_range_sub_mem ⊥ F n ?_))
    intro i j _ _ hij
    simp only [F]
    rw [pow_map_zero_of_le hij hn, zero_tmul, smul_zero]
    exact zero_mem _
  coact_counit := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨n, hn⟩ := hD v
    have hn' : (D ^ (n + 1)) v = 0 := pow_map_zero_of_le n.le_succ hn
    rw [LinearMap.comp_apply, LinearMap.comp_apply, expCoact_apply D hD hn', sum_range_succ',
      map_add, map_add, map_sum, map_sum, sum_eq_zero fun i _ => ?_]
    · simp
    · rw [map_smul, LinearMap.lTensor_tmul, Bialgebra.counit_pow, HopfPoint.AdditiveGroup.counit_X]
      simp

/-- The exponential of a locally nilpotent derivation acts by algebra automorphisms. -/
theorem isAlgebraCoaction_expComodule {Λ : Type*} [Ring Λ] [Algebra k Λ] (D : Module.End k Λ)
    (hD : ∀ v, ∃ n, (D ^ n) v = 0) (h : ∀ x y, D (x * y) = D x * y + x * D y) :
    (expComodule D hD).IsAlgebraCoaction where
  coact_one := by
    have h1 : (D ^ 1) 1 = 0 := by
      have := h 1 1
      rw [mul_one, mul_one, one_mul, left_eq_add] at this
      exact this
    refine (expCoact_apply D hD h1).trans ?_
    simp [Algebra.TensorProduct.one_def]
  coact_mul x y := by
    set E := TensorProduct.map D (LinearMap.mulLeft k (X : k[X])) with hE'
    have hE (a b : Λ ⊗[k] k[X]) : E (a * b) = E a * b + a * E b := by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul, add_mul]; abel
      | tmul a f =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add, mul_add]; abel
        | tmul b g =>
          simp only [E, Algebra.TensorProduct.tmul_mul_tmul, map_tmul, h, add_tmul,
            LinearMap.mulLeft_apply]
          congr 2 <;> ring
    obtain ⟨n, hn⟩ := exists_map_mulLeft_pow hD (x ⊗ₜ[k] (1 : k[X]))
    obtain ⟨m, hm⟩ := exists_map_mulLeft_pow hD (y ⊗ₜ[k] (1 : k[X]))
    obtain ⟨l, hl⟩ := exists_map_mulLeft_pow hD ((x * y) ⊗ₜ[k] (1 : k[X]))
    have h1 := truncExp_bilin_sub_mem (LinearMap.mul k (Λ ⊗[k] k[X])) hE (x ⊗ₜ 1) (y ⊗ₜ 1) ⊥
      (n + m + l) fun i j hij => by
        obtain hi | hj : n ≤ i ∨ m ≤ j := by omega
        · rw [pow_map_zero_of_le hi hn, map_zero, LinearMap.zero_apply]
          exact zero_mem _
        · rw [pow_map_zero_of_le hj hm, map_zero]
          exact zero_mem _
    rw [Submodule.mem_bot, sub_eq_zero] at h1
    have h2 : (x * y) ⊗ₜ[k] (1 : k[X]) = (x ⊗ₜ 1) * (y ⊗ₜ 1) := by simp
    have hEn := exists_map_mulLeft_pow hD
    change locExp E hEn _ = locExp E hEn _ * locExp E hEn _
    rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, mk_apply, mk_apply,
      mk_apply, locExp_apply_eq_truncExp _ hn (by omega : n ≤ n + m + l),
      locExp_apply_eq_truncExp _ hm (by omega : m ≤ n + m + l),
      locExp_apply_eq_truncExp _ hl (by omega : l ≤ n + m + l), h2]
    exact h1.symm

/-- A linear map which commutes with two locally nilpotent endomorphisms is equivariant. -/
theorem isEquivariant_expComodule {W : Type*} [AddCommGroup W] [Module k W] {D' : Module.End k W}
    (hD' : ∀ w, ∃ n, (D' ^ n) w = 0) (f : V →ₗ[k] W) (hf : ∀ v, f (D v) = D' (f v)) :
    (expComodule D hD).IsEquivariant (expComodule D' hD') f := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨n, hn⟩ := hD v
  have h (i : ℕ) (v : V) : f ((D ^ i) v) = (D' ^ i) (f v) := by
    induction i generalizing v with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hf]
  change f.rTensor k[X] (expCoact D hD v) = expCoact D' hD' (f v)
  rw [expCoact_apply D hD hn, expCoact_apply D' hD' (by rw [← h, hn, map_zero] : (D' ^ n) (f v) = 0),
    map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, LinearMap.rTensor_tmul, h]

open HopfAlgebra

/-- The derivative of `exp (t D)` along a tangent vector `ξ` is `ξ(t) D`. -/
theorem lieAction_expComodule (ξ : PointDerivation k k[X]) (v : V) :
    (expComodule D hD).lieAction ξ v = PointDerivation.toForm k k[X] ξ X • D v := by
  change TensorProduct.rid k V ((PointDerivation.toForm k k[X] ξ).lTensor V (expCoact D hD v)) = _
  obtain ⟨n, hn⟩ := hD v
  have h0 (i : ℕ) : PointDerivation.toForm k k[X] ξ (X ^ (i + 2)) = 0 := by
    rw [pow_succ', PointDerivation.toForm_mul, Bialgebra.counit_pow,
      HopfPoint.AdditiveGroup.counit_X]
    simp
  rw [expCoact_apply D hD (pow_map_zero_of_le (Nat.le_add_right n 2) hn), sum_range_succ',
    sum_range_succ', map_add, map_add, map_add, map_add, map_sum, map_sum,
    sum_eq_zero fun i _ => ?_]
  · simp [PointDerivation.toForm_one]
  · rw [map_smul, LinearMap.lTensor_tmul, h0]
    simp

omit [CharZero k] in
variable (k) in
/-- The tangent vector `d/dt` at the unit of the additive group. -/
theorem exists_toForm_X_eq_one : ∃ ξ : PointDerivation k k[X], PointDerivation.toForm k k[X] ξ X = 1 := by
  have h (f : k[X]) : Coalgebra.counit (R := k) f = f.eval 0 := by
    change HopfPoint.AdditiveGroup.counitAlgHom k f = _
    rw [HopfPoint.AdditiveGroup.counitAlgHom, coe_aeval_eq_eval]
  refine ⟨PointDerivation.mk (leval 0 ∘ₗ derivative) fun a b => ?_, ?_⟩
  · rw [h, h, LinearMap.comp_apply, derivative_mul]
    simp only [leval_apply, eval_add, eval_mul, LinearMap.comp_apply]
    ring
  · simp

/-- A commutative group acts trivially on its Lie algebra. -/
theorem coact_adjointComodule {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H] (ξ : PointDerivation k H) :
    (adjointComodule k H).coact ξ = ξ ⊗ₜ 1 := by
  have h (f : H) : conjugationAlgHom k H f = f ⊗ₜ 1 := by
    have h1 : conjugationAlgHom k H = Algebra.TensorProduct.includeLeft := by
      have h2 (g g' : WithConv (H →ₐ[k] H ⊗[k] H)) : g * g' = g' * g := mul_comm g g'
      have h3 (g g' : Points k H (H ⊗[k] H)) : g * g' = g' * g := Units.ext (h2 _ _)
      rw [conjugationAlgHom, h3 (Points.ofAlgHom k H _), mul_inv_cancel_right, Points.val_ofAlgHom]
    rw [h1]
    rfl
  change adjointCoact k H ξ = ξ ⊗ₜ 1
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  rw [evalTensor_adjointCoact, conjugatedForm_apply, h]
  simp

section Inner

variable (k) {Λ : Type*} [Ring Λ] [Algebra k Λ]

/-- The inner derivation `[a, -]`. -/
def inner (a : Λ) : Module.End k Λ := LinearMap.mulLeft k a - LinearMap.mulRight k a

omit [CharZero k] in
theorem inner_apply (a x : Λ) : inner k a x = a * x - x * a := rfl

omit [CharZero k] in
theorem inner_mul (a x y : Λ) : inner k a (x * y) = inner k a x * y + x * inner k a y := by
  simp only [inner_apply]
  noncomm_ring

omit [CharZero k] in
/-- Inner derivations of elements whose commutator is central commute. -/
theorem inner_inner_comm {a b : Λ} (h : ∀ x, Commute (a * b - b * a) x) (x : Λ) :
    inner k a (inner k b x) = inner k b (inner k a x) := by
  have h1 := (h x).eq
  simp only [inner_apply]
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at h1
  rw [← h1]
  noncomm_ring

/-- The conjugation with `exp (t a)`. -/
def conjugation (a : Λ) (ha : ∀ x, ∃ n, (inner k a ^ n) x = 0) : RightComodule k k[X] Λ :=
  expComodule (inner k a) ha

omit [CharZero k] in
/-- The additive group is commutative. -/
theorem toForm_lie_X (ξ η : PointDerivation k k[X]) :
    PointDerivation.toForm k k[X] ⁅ξ, η⁆ X = 0 := by
  rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply,
    HopfPoint.AdditiveGroup.comul_X]
  simp [PointDerivation.toForm_one]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [CharZero k] in
/-- The map `ξ ↦ ξ(t) a` from the Lie algebra of the additive group with coordinate `t`. -/
def moment (a : Λ) : PointDerivation k k[X] →ₗ⁅k⁆ Λ where
  toFun ξ := PointDerivation.toForm k k[X] ξ X • a
  map_add' ξ η := by rw [map_add, LinearMap.add_apply, add_smul]
  map_smul' c ξ := by rw [map_smul, LinearMap.smul_apply, smul_assoc, RingHom.id_apply]
  map_lie' {ξ η} := by
    rw [toForm_lie_X, zero_smul, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (PointDerivation.toForm k k[X] ξ X), sub_self]

omit [CharZero k] in
theorem moment_apply (a : Λ) (ξ : PointDerivation k k[X]) :
    moment k a ξ = PointDerivation.toForm k k[X] ξ X • a := rfl

end Inner

end ComplementaryLemmas.AdditiveGroupAction
