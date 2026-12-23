import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Units

namespace Aliases.AlgebraD

open Bundle TensorProduct Coalgebra

section RiemannianConstruction

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousConstSMul ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- On a finite-dimensional model fibre, a positive-definite form `q` on `F` has a bounded
sublevel set `{u | q u u < 1}`. -/
lemma isBounded_sublevel_of_pos [FiniteDimensional ℝ F] (q : F →L[ℝ] F →L[ℝ] ℝ)
    (pos : ∀ u : F, u ≠ 0 → 0 < q u u) : Bornology.IsBounded {u : F | q u u < 1} := by
  have hc : ContinuousOn (fun u : F => (q u u)⁻¹) (Metric.sphere (0 : F) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u hu => (pos u ?_).ne'
    rintro rfl
    simp at hu
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : F) 1).exists_bound_of_continuousOn hc
  refine (Metric.isBounded_closedBall (x := (0 : F)) (r := max C 1)).subset fun u hu => ?_
  simp only [Set.mem_ofPred_eq] at hu
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set w : F := ‖u‖⁻¹ • u with hw
  have hws : w ∈ Metric.sphere (0 : F) 1 := by
    simp [hw, norm_smul, hn.ne']
  have hqw : 0 < q w w := pos w fun h => by simp [h] at hws
  have hb := hC w hws
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hqw)] at hb
  have hqu : q u u = ‖u‖ ^ 2 * q w w := by
    have : u = ‖u‖ • w := by simp [hw, smul_smul, hn.ne']
    conv_lhs => rw [this]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hC0 : 0 < C := lt_of_lt_of_le (inv_pos.2 hqw) hb
  have h1 : 1 ≤ C * q w w := by
    rwa [inv_le_iff_one_le_mul₀ hqw] at hb
  have hsq : ‖u‖ ^ 2 < C := by
    nlinarith
  by_cases h : ‖u‖ ≤ 1
  · exact h.trans (le_max_right _ _)
  · push Not at h
    exact le_max_of_le_left (by nlinarith)

omit [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)] in
/-- With a finite-dimensional model fibre, a positive-definite form `b_x` on the fibre `E x` has a
von Neumann bounded unit sublevel set; this is the field of `ContinuousRiemannianMetric` that the
source does not state. -/
lemma isVonNBounded_of_pos [FiniteDimensional ℝ F] (b : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ)
    (pos : ∀ x (v : E x), v ≠ 0 → 0 < b x v v) (x : B) :
    Bornology.IsVonNBounded ℝ {v : E x | b x v v < 1} := by
  let e : E x ≃L[ℝ] F := Trivialization.continuousLinearEquivAt ℝ (trivializationAt F E x) _
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let q : F →L[ℝ] F →L[ℝ] ℝ := e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (b x)
  have hq : ∀ u, q u u = b x (e.symm u) (e.symm u) := fun u => by simp [q]
  have hpos : ∀ u : F, u ≠ 0 → 0 < q u u := fun u hu => by
    rw [hq]; exact pos x _ (by simpa using hu)
  have hF : Bornology.IsVonNBounded ℝ {u : F | q u u < 1} :=
    (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_sublevel_of_pos q hpos)
  have himg := hF.image (e.symm : F →L[ℝ] E x)
  refine himg.subset fun v hv => ?_
  refine ⟨e v, ?_, by simp⟩
  simpa [hq] using hv

/-- The source's data on a bundle with finite-dimensional fibres, forms `b_x` on the fibres that
are symmetric (`symm`), positive definite (`pos`) and continuous in `x` (`continuous`), and nothing
else, make it a Mathlib continuous Riemannian bundle whose fibre inner product is `b_x`.
Catalogue: qt-def-inner-product-on-a-real-vector-bundle. -/
theorem isContinuousRiemannianBundle_of_continuousRiemannianMetric [FiniteDimensional ℝ F]
    (b : ∀ x, E x →L[ℝ] E x →L[ℝ] ℝ) (symm : ∀ x (v w : E x), b x v w = b x w v)
    (pos : ∀ x (v : E x), v ≠ 0 → 0 < b x v v)
    (continuous : Continuous (fun x : B => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (b x))) :
    letI : RiemannianBundle E := ⟨(⟨b, symm, pos, isVonNBounded_of_pos (F := F) b pos, continuous⟩ :
      ContinuousRiemannianMetric F E).toRiemannianMetric⟩
    IsContinuousRiemannianBundle F E ∧ ∀ x (v w : E x), inner ℝ v w = b x v w := by
  let : RiemannianBundle E := ⟨(⟨b, symm, pos, isVonNBounded_of_pos (F := F) b pos, continuous⟩ :
    ContinuousRiemannianMetric F E).toRiemannianMetric⟩
  exact ⟨inferInstance, fun _ _ _ => rfl⟩

end RiemannianConstruction

section Riemannian

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : B → Type*} [TopologicalSpace (TotalSpace F Z)] [∀ x, NormedAddCommGroup (Z x)]
  [∀ x, InnerProductSpace ℝ (Z x)] [FiberBundle F Z] [VectorBundle ℝ F Z]

/-- A Mathlib continuous Riemannian bundle is exactly a bundle whose fibre inner products are
given by forms `b x` that are symmetric, positive definite and continuous in `x`.
Catalogue: qt-def-inner-product-on-a-real-vector-bundle. -/
theorem isContinuousRiemannianBundle_iff_exists_inner_forms :
    IsContinuousRiemannianBundle F Z ↔
      ∃ b : ∀ x, Z x →L[ℝ] Z x →L[ℝ] ℝ, (∀ x (v w : Z x), b x v w = b x w v) ∧
        (∀ x (v : Z x), v ≠ 0 → 0 < b x v v) ∧
        Continuous (fun x : B => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (b x)) ∧
        ∀ x (v w : Z x), inner ℝ v w = b x v w := by
  constructor
  · rintro ⟨b, hc, hb⟩
    refine ⟨b, fun x v w => ?_, fun x v hv => ?_, hc, hb⟩
    · rw [← hb x v w, ← hb x w v, real_inner_comm]
    · rw [← hb x v v]
      exact real_inner_self_pos.2 hv
  · rintro ⟨b, -, -, hc, hb⟩
    exact ⟨b, hc, hb⟩

end Riemannian

/-- Mathlib's `IsDomain` is the source's integral domain: a non-trivial ring with no zero
divisors (no `a ≠ 0`, `b ≠ 0` with `a b = 0`); every field is one.
Catalogue: nt-def-integral-domain. -/
theorem isDomain_agreement (R : Type*) [CommRing R] :
    (IsDomain R ↔ Nontrivial R ∧ ¬ ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
      ∀ (K : Type*) [Field K], IsDomain K := by
  refine ⟨?_, fun K _ => inferInstance⟩
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, and_comm]
  refine and_congr_right fun _ => ⟨fun _ ⟨a, b, ha, hb, h⟩ => ?_, fun h => ⟨fun {a b} hab => ?_⟩⟩
  · exact hb ((mul_eq_zero.mp h).resolve_left ha)
  · by_contra hne
    rw [not_or] at hne
    exact h ⟨a, b, hne.1, hne.2, hab⟩

/-- Value: `ℤ` is an integral domain, `ℤ/nℤ` for composite `n` is not. -/
theorem isDomain_value :
    IsDomain ℤ ∧ ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → ¬ IsDomain (ZMod n) := by
  refine ⟨inferInstance, fun n hn hnp hdom => ?_⟩
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hnp
  have hpos : 0 < n.minFac := Nat.minFac_pos n
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hk; omega)
  have hk_lt : k < n := by nlinarith
  have h0 : ((n.minFac : ℕ) : ZMod n) * ((k : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_self]
  rcases mul_eq_zero.mp h0 with h | h
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hpos h) (by omega)
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk_pos h) (by omega)

/-- Over a field, Mathlib's `IsGroupLikeElem` (and membership in `GroupLike`) is the source's
grouplike element: a nonzero `x` with `Δ(x) = x ⊗ x` (the condition `ε(x) = 1` follows).
Catalogue: qt-def-grouplike-element. -/
theorem isGroupLikeElem_agreement (k : Type*) {C : Type*} [Field k] [AddCommGroup C]
    [Module k C] [Coalgebra k C] (x : C) :
    (IsGroupLikeElem k x ↔ x ≠ 0 ∧ comul (R := k) x = x ⊗ₜ[k] x) ∧
      (x ∈ Set.range (GroupLike.val : GroupLike k C → C) ↔
        x ≠ 0 ∧ comul (R := k) x = x ⊗ₜ[k] x) := by
  have key : IsGroupLikeElem k x ↔ x ≠ 0 ∧ comul (R := k) x = x ⊗ₜ[k] x := by
    constructor
    · intro hx
      exact ⟨hx.ne_zero, hx.comul_eq_tmul_self⟩
    · rintro ⟨hx0, hx⟩
      refine ⟨?_, hx⟩
      have h := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := C)) x
      rw [LinearMap.comp_apply, hx, LinearMap.rTensor_tmul, TensorProduct.mk_apply] at h
      have h' := congrArg (TensorProduct.lid k C) h
      rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h'
      have h'' : (counit (R := k) x - 1) • x = 0 := by rw [sub_smul, h', one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h'').resolve_right hx0)
  refine ⟨key, ?_⟩
  rw [← key]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.isGroupLikeElem_val, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Mathlib's `IsLieAbelian` is the source's abelian Lie algebra: the bracket vanishes
identically.
Catalogue: qt-def-abelian-lie-algebra. -/
theorem isLieAbelian_agreement (L : Type*) [LieRing L] :
    IsLieAbelian L ↔ ∀ x y : L, ⁅x, y⁆ = 0 :=
  ⟨fun h => h.trivial, fun h => ⟨h⟩⟩

/-- Mathlib's `IsMulCommutative A` is the source's commutativity of an algebra: `μ ∘ τ = μ`
for the flip `τ : A ⊗ A → A ⊗ A`.
Catalogue: qt-def-commutative-algebra. -/
theorem isMulCommutative_agreement {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] :
    IsMulCommutative A ↔
      LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap = LinearMap.mul' k A := by
  constructor
  · intro h
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.mul'_apply]
    exact isMulCommutative_iff.1 h y x
  · intro h
    refine isMulCommutative_iff.2 fun a b => ?_
    have h1 := LinearMap.congr_fun h (b ⊗ₜ[k] a)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.mul'_apply] using h1

/-- Value: the algebra `ℚ` is commutative, the matrix algebra `M₂(ℚ)` is not. -/
theorem isMulCommutative_value :
    IsMulCommutative ℚ ∧ ¬ IsMulCommutative (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨isMulCommutative_iff.2 mul_comm, fun h => ?_⟩
  have h1 := congrFun (congrFun (isMulCommutative_iff.1 h
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) !![0, 0; 1, 0]) 0) 0
  simp at h1

/-- Value: `ℂ` with its commutator bracket (identically zero) is an abelian Lie algebra; `2 × 2`
rational matrices with the commutator bracket are not. -/
theorem isLieAbelian_value :
    (letI := LieRing.ofAssociativeRing (A := ℂ); IsLieAbelian ℂ) ∧
      (letI := LieRing.ofAssociativeRing (A := Matrix (Fin 2) (Fin 2) ℚ)
       ¬ IsLieAbelian (Matrix (Fin 2) (Fin 2) ℚ)) := by
  let := LieRing.ofAssociativeRing (A := ℂ)
  let := LieRing.ofAssociativeRing (A := Matrix (Fin 2) (Fin 2) ℚ)
  exact ⟨isMulCommutative_iff_isLieAbelian.1 (isMulCommutative_iff.2 mul_comm),
    fun h => isMulCommutative_value.2 (isMulCommutative_iff_isLieAbelian.2 h)⟩

/-- Mathlib's `IsOfFinOrder ζ` is the source's notion of a root of unity, and `orderOf ζ` is the
source's order: the least positive `n` with `ζ ^ n = 1`.
The source's definition is restated below: `ζ` has finite
order iff `ζ ^ n = 1` for some `n > 0`. In that case `orderOf ζ` is positive,
`ζ ^ orderOf ζ = 1`, and `orderOf ζ ≤ n` for every such `n`.
Catalogue: qt-def-root-of-unity. -/
theorem isOfFinOrder_orderOf_agreement (ζ : ℂ) :
    (IsOfFinOrder ζ ↔ ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      (IsOfFinOrder ζ → 0 < orderOf ζ ∧ ζ ^ orderOf ζ = 1 ∧
        ∀ n : ℕ, 0 < n → ζ ^ n = 1 → orderOf ζ ≤ n) :=
  ⟨isOfFinOrder_iff_pow_eq_one, fun h =>
    ⟨h.orderOf_pos, pow_orderOf_eq_one ζ, fun _ hn h1 => orderOf_le_of_pow_eq_one hn h1⟩⟩

/-- Value: `i` is a root of unity of order `4` (not `2`, as `i² = -1`). -/
theorem orderOf_value : IsOfFinOrder Complex.I ∧ orderOf Complex.I = 4 := by
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have ho : orderOf Complex.I = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨h4, fun m hm hm0 => ?_⟩
    interval_cases m
    · rw [pow_one]; intro h; simpa using congrArg Complex.im h
    · rw [Complex.I_sq]; norm_num
    · rw [pow_succ, Complex.I_sq]; intro h; simpa using congrArg Complex.im h
  exact ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, h4⟩, ho⟩

/-- Mathlib's `IsPrecomplete (h) V` for a `k⟦h⟧`-module `V` is the source's completeness: the
natural map `V → V̂` to the `h`-adic completion is surjective.
The source's definition is restated below: for the ideal
generated by `X` in `PowerSeries k`, `IsPrecomplete` is equivalent to surjectivity of
`AdicCompletion.of`.
Catalogue: qt-def-complete-module-for-the-adic-topology. -/
theorem isPrecomplete_agreement (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V]
    [Module (PowerSeries k) V] :
    IsPrecomplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) V ↔
      Function.Surjective (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) V) :=
  AdicCompletion.of_surjective_iff.symm

/-- Mathlib's `IsSimpleModule U V` is the source's irreducible representation: `V ≠ 0` and every
`U`-invariant subspace is `0` or `V`.
The theorem below shows that `IsSimpleModule U V` holds iff `V` is nontrivial and every
`k`-subspace of `V` stable under the action of `U` is `⊥` or `⊤`.
Catalogue: qt-def-irreducible-representation. -/
theorem isSimpleModule_agreement {k U V : Type*} [Field k] [Ring U] [Algebra k U]
    [AddCommGroup V] [Module k V] [Module U V] [IsScalarTower k U V] :
    IsSimpleModule U V ↔ Nontrivial V ∧
      ∀ W : Submodule k V, (∀ (a : U), ∀ v ∈ W, a • v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨IsSimpleModule.nontrivial U V, fun W hW => ?_⟩
    let N : Submodule U V :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun a v hv => hW a v hv }
    have hN : N.restrictScalars k = W := Submodule.ext fun _ => Iff.rfl
    rw [← hN]
    exact (IsSimpleOrder.eq_bot_or_eq_top N).imp
      (Submodule.restrictScalars_eq_bot_iff k U V).mpr
      (Submodule.restrictScalars_eq_top_iff k U V).mpr
  · rintro ⟨hV, h⟩
    have := hV
    exact
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun N =>
          (h (N.restrictScalars k) fun a v hv => N.smul_mem a hv).imp
            (Submodule.restrictScalars_eq_bot_iff k U V).mp
            (Submodule.restrictScalars_eq_top_iff k U V).mp }

/-- Mathlib's `IsUnit a` is the source's unit (`a r = 1` for some `r`); the inverse
`IsUnit.unit⁻¹` is the unique such `r`, `divp` is `b / a = b · a⁻¹`, and a unit divides all `b`.
The source's definition is restated below: `IsUnit a` iff
`a * r = 1` for some `r`. For a unit `a`, any such `r` equals `h.unit⁻¹`, `b /ₚ h.unit` equals
`b * h.unit⁻¹`, and `a ∣ b` for every `b`.
Catalogue: nt-def-unit-of-a-ring. -/
theorem isUnit_agreement {R : Type*} [CommRing R] (a : R) :
    (IsUnit a ↔ ∃ r, a * r = 1) ∧
      ∀ h : IsUnit a, (∀ r, a * r = 1 → r = ↑h.unit⁻¹) ∧
        (∀ b : R, b /ₚ h.unit = b * ↑h.unit⁻¹) ∧ ∀ b : R, a ∣ b := by
  refine ⟨isUnit_iff_dvd_one.trans ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩,
    fun h => ⟨fun r hr => ?_, fun b => rfl, fun b => h.dvd⟩⟩
  have hu : (↑h.unit⁻¹ : R) * a = 1 := by simp
  calc r = (↑h.unit⁻¹ * a) * r := by rw [hu, one_mul]
    _ = ↑h.unit⁻¹ := by rw [mul_assoc, hr, mul_one]

/-- Value: the units of `ℤ` are exactly `1` and `-1`. -/
theorem isUnit_value (n : ℤ) : IsUnit n ↔ n = 1 ∨ n = -1 :=
  Int.isUnit_iff

/-- Mathlib's `killingForm` is the source's trace form of the adjoint representation,
`κ(x, y) = tr(ad x ∘ ad y)`; it is invariant, and non-degenerate on a simple Lie algebra in
characteristic zero.
The source's definition is restated below: `killingForm K L`
equals `LieModule.traceForm K L L`, is given by `tr(ad x ∘ ad y)` and is symmetric, together
with further properties.
Catalogue: rt-def-killing-form. -/
theorem killingForm_agreement (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    killingForm K L = LieModule.traceForm K L L ∧
      (∀ x y : L, killingForm K L x y =
        LinearMap.trace K L (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y)) ∧
      (∀ x y : L, killingForm K L x y = killingForm K L y x) ∧
      (∀ x y z : L, killingForm K L ⁅x, y⁆ z = killingForm K L x ⁅y, z⁆) ∧
      ([CharZero K] → [LieAlgebra.IsSimple K L] → (killingForm K L).Nondegenerate) :=
  ⟨rfl, killingForm_apply_apply K L, LieModule.traceForm_comm K L L,
    LieModule.traceForm_apply_lie_apply K L L,
    LieAlgebra.IsKilling.killingForm_nondegenerate K L⟩

end Aliases.AlgebraD
