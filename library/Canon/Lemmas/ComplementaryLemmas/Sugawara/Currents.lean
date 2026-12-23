/-
The modes of a smooth module over an affine Kac-Moody algebra as currents.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center

/-!
# Smooth modules over affine Kac–Moody algebras as currents

A smooth module over the affine algebra of an invariant form `κ` carries currents of level one for
`κ`: the mode of index `m` of `x` is the action of `x ⊗ t ^ m`.  So the Segal–Sugawara operators of
`Canon.Lemmas.ConformalBlock.Sugawara` are defined on every smooth module, of any level.

## Main definitions

* `ComplementaryLemmas.Sugawara.currents`: the currents of a smooth module.

## Main results

* `ComplementaryLemmas.Sugawara.loop_mul_loop_sub`: the commutator of two loops in the enveloping algebra.
* `ComplementaryLemmas.Sugawara.exists_truncation`: a loop is a finite sum of modes up to any order.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology

noncomputable section

namespace ComplementaryLemmas.Sugawara

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- A loop as a linear map into the enveloping algebra. -/
def loopMap : formalLoopAlgebra k g →ₗ[k] Enveloping k g κ hκ hκs where
  toFun := loop k g κ hκ hκs
  map_add' u u' := by
    have h : ofProd (kacMoodyCocycle k g κ hκ hκs) (u + u', 0) =
        ofProd _ (u, 0) + ofProd _ (u', 0) := by
      rw [← of_add, Prod.mk_add_mk, add_zero]
    exact (congrArg (ofLie k g κ hκ hκs) h).trans (map_add _ _ _)
  map_smul' c u := by
    have h : ofProd (kacMoodyCocycle k g κ hκ hκs) (c • u, 0) = c • ofProd _ (u, 0) := by
      rw [← of_smul, Prod.smul_mk, smul_zero]
    exact (congrArg (ofLie k g κ hκ hκs) h).trans (map_smul _ _ _)

@[simp]
theorem loopMap_apply (u : formalLoopAlgebra k g) :
    loopMap κ hκ hκs u = loop k g κ hκ hκs u :=
  rfl

/-- The commutator of two loops is the loop of their bracket plus the value of the cocycle. -/
theorem loop_mul_loop_sub (u u' : formalLoopAlgebra k g) :
    loop k g κ hκ hκs u * loop k g κ hκ hκs u' - loop k g κ hκ hκs u' * loop k g κ hκ hκs u =
      loop k g κ hκ hκs ⁅u, u'⁆ + algebraMap k _
        (TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hκs u u')) := by
  have h : ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (u, 0), ofProd _ (u', 0)⁆ =
      ofProd _ (⁅u, u'⁆, 0) +
        TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hκs u u') •
          (one k g κ hκ hκs : FormalAffineKacMoody k g κ hκ hκs) := by
    rw [bracket_ofTwoCocycle]
    change _ = _ + _ • ofProd _ _
    rw [← of_smul, ← of_add, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    · simp only [trivial_lie_zero, add_zero, sub_zero, Prod.smul_mk, Prod.mk_add_mk, zero_add,
        ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h2 := (ofLie_lie k g κ hκ hκs (ofProd _ (u, 0)) (ofProd _ (u', 0))).symm.trans
    (congrArg (ofLie k g κ hκ hκs) h)
  rw [map_add, map_smul, ofLie_one, ← Algebra.algebraMap_eq_smul_one] at h2
  exact h2

/-- The loops generate the enveloping algebra. -/
theorem eq_top_of_loop_mem (S : Subalgebra k (Enveloping k g κ hκ hκs))
    (h : ∀ u, loop k g κ hκ hκs u ∈ S) : S = ⊤ := by
  have hlie : ∀ y, ofLie k g κ hκ hκs y ∈ S := fun y => by
    obtain ⟨⟨u, c⟩, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective y
    have e : ofProd (kacMoodyCocycle k g κ hκ hκs) (u, c) = ofProd _ (u, 0) +
        TrivialLieModule.equiv k _ k c •
          (one k g κ hκ hκs : FormalAffineKacMoody k g κ hκ hκs) := by
      change _ = _ + _ • ofProd _ _
      rw [← of_smul, ← of_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add,
        ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rw [e, map_add, map_smul, ofLie_one]
    exact add_mem (h u) (S.smul_mem (one_mem S) _)
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  obtain ⟨c, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := k) _ c
  set F : TensorAlgebra k (FormalAffineKacMoody k g κ hκ hκs) →ₐ[k] Enveloping k g κ hκ hκs :=
    (NormalizedEnvelopingAlgebra.mk k _).comp (UniversalEnvelopingAlgebra.mkAlgHom k _)
  change F t ∈ S
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | ι y => exact hlie y
  | mul s t hs ht => rw [map_mul]; exact mul_mem hs ht
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- The value of the cocycle on two modes. -/
theorem cocycleMap_mode (m n : ℤ) (x y : g) :
    TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hκs (FormalLoopAlgebra.mode k x m)
      (FormalLoopAlgebra.mode k y n)) = if m + n = 0 then (m : k) * κ x y else 0 := by
  have hE : LaurentSeries.eulerDerivation k (HahnSeries.single m (1 : k)) =
      HahnSeries.single m (m : k) := by
    ext i
    change (i : k) * (HahnSeries.single m (1 : k)).coeff i = _
    rcases eq_or_ne i m with rfl | hi
    · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, mul_one]
    · rw [HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_single_of_ne hi, mul_zero]
  simp only [cocycleMap, kacMoodyCocycle, FormalLoopAlgebra.mode, LinearMap.compr₂_apply,
    LinearMap.BilinForm.tensorDistrib_tmul, LaurentSeries.residuePairing,
    LaurentSeries.constantPairing, LinearMap.comp_apply, Derivation.coeFn_coe,
    LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply, hE, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, HahnSeries.single_mul_single, mul_one]
  split_ifs with h
  · rw [h]
    simp [mul_comm]
  · simp [HahnSeries.coeff_single_of_ne (Ne.symm h)]

omit [CharZero k] in
/-- The bracket of two modes. -/
theorem lie_mode (m n : ℤ) (x y : g) :
    ⁅FormalLoopAlgebra.mode k x m, FormalLoopAlgebra.mode k y n⁆ =
      FormalLoopAlgebra.mode k ⁅x, y⁆ (m + n) := by
  rw [FormalLoopAlgebra.mode, FormalLoopAlgebra.mode, ExtendScalars.bracket_tmul,
    HahnSeries.single_mul_single, mul_one, FormalLoopAlgebra.mode]

omit [CharZero k] in
/-- A series without terms of index below `N` times an element lies in a congruence subspace. -/
theorem tmul_mem_congruence (f : LaurentSeries k) (x : g) {N : ℕ}
    (h : ∀ m < (N : ℤ), f.coeff m = 0) :
    f ⊗ₜ[k] x ∈ FormalLoopAlgebra.congruence k g N := by
  refine ⟨(PowerSeries.mk fun i => f.coeff (i + N)) ⊗ₜ[k] x, ?_⟩
  simp only [LinearMap.rTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
    LaurentSeries.coe_algebraMap]
  congr 1
  ext m
  obtain ⟨j, rfl⟩ : ∃ j, m = j + N := ⟨m - N, by ring⟩
  rw [HahnSeries.coeff_single_mul_add, one_mul]
  rcases lt_or_ge j 0 with hj | hj
  · rw [h _ (by omega), HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨i, rfl⟩
    exact absurd hj (not_lt.2 (Int.natCast_nonneg i))
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

omit [CharZero k] in
/-- A loop is a finite sum of modes up to a loop of any given order. -/
theorem exists_truncation (u : formalLoopAlgebra k g) (N : ℕ) :
    ∃ s ∈ Submodule.span k (Set.range fun p : g × ℤ => FormalLoopAlgebra.mode k p.1 p.2),
      u - s ∈ FormalLoopAlgebra.congruence k g N := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
  | add u u' hu hu' =>
    obtain ⟨s, hs, h⟩ := hu
    obtain ⟨s', hs', h'⟩ := hu'
    exact ⟨s + s', add_mem hs hs', by rw [add_sub_add_comm]; exact add_mem h h'⟩
  | tmul f x =>
    refine ⟨∑ m ∈ Finset.Ico f.order N, f.coeff m • FormalLoopAlgebra.mode k x m,
      sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(x, m), rfl⟩), ?_⟩
    have h : f ⊗ₜ[k] x - ∑ m ∈ Finset.Ico f.order N, f.coeff m • FormalLoopAlgebra.mode k x m =
        (f - ∑ m ∈ Finset.Ico f.order N, HahnSeries.single m (f.coeff m)) ⊗ₜ[k] x := by
      rw [TensorProduct.sub_tmul, TensorProduct.sum_tmul]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
      have hm : f.coeff m • HahnSeries.single m (1 : k) = HahnSeries.single m (f.coeff m) := by
        ext i
        rcases eq_or_ne i m with rfl | hi
        · simp
        · simp [HahnSeries.coeff_single_of_ne hi]
      rw [FormalLoopAlgebra.mode, TensorProduct.smul_tmul', hm]
    rw [h]
    refine tmul_mem_congruence _ _ fun m hm => ?_
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero]
    rcases lt_or_ge m f.order with hm' | hm'
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hm']
      refine (Finset.sum_eq_zero fun i hi => HahnSeries.coeff_single_of_ne ?_).symm
      have := (Finset.mem_Ico.1 hi).1
      omega
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_Ico.2 ⟨hm', hm⟩) fun i _ hi =>
        HahnSeries.coeff_single_of_ne hi.symm, HahnSeries.coeff_single_same]

omit [CharZero k] in
/-- A mode of large index lies in a congruence subspace. -/
theorem mode_mem_congruence (x : g) {N : ℕ} {m : ℤ} (h : (N : ℤ) ≤ m) :
    FormalLoopAlgebra.mode k x m ∈ FormalLoopAlgebra.congruence k g N :=
  tmul_mem_congruence _ _ fun _ hi => HahnSeries.coeff_single_of_ne (by omega)

variable {κ hκ hκs} (M : Type w) [AddCommGroup M] [Module k M]
  [Module (Enveloping k g κ hκ hκs) M] [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- The mode of index `m` of `x` on a module: the action of `x ⊗ t ^ m`. -/
def modeAction (m : ℤ) : g →ₗ[k] Module.End k M where
  toFun x := DistribSMul.toLinearMap k M (loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m))
  map_add' x y := LinearMap.ext fun v => by
    have h : FormalLoopAlgebra.mode k (x + y) m =
        FormalLoopAlgebra.mode k x m + FormalLoopAlgebra.mode k y m :=
      TensorProduct.tmul_add _ _ _
    change loopMap κ hκ hκs _ • v = loopMap κ hκ hκs _ • v + loopMap κ hκ hκs _ • v
    rw [h, map_add, add_smul]
  map_smul' c x := LinearMap.ext fun v => by
    have h : FormalLoopAlgebra.mode k (c • x) m = c • FormalLoopAlgebra.mode k x m :=
      TensorProduct.tmul_smul _ _ _
    change loopMap κ hκ hκs _ • v = c • loopMap κ hκ hκs _ • v
    rw [h, map_smul, smul_assoc]

@[simp]
theorem modeAction_apply (m : ℤ) (x : g) (v : M) :
    modeAction (κ := κ) (hκ := hκ) (hκs := hκs) M m x v =
      loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) • v :=
  rfl

variable {M}

/-- The currents of a smooth module. -/
def currents (hM : IsSmooth k g κ hκ hκs M) : Currents κ (1 : k) M where
  mode := modeAction (κ := κ) (hκ := hκ) (hκs := hκs) M
  commutator m n x y := LinearMap.ext fun v => by
    have h := congrArg (· • v) (loop_mul_loop_sub κ hκ hκs (FormalLoopAlgebra.mode k x m)
      (FormalLoopAlgebra.mode k y n))
    simp only [sub_smul, mul_smul, add_smul, algebraMap_smul, lie_mode, cocycleMap_mode] at h
    simpa only [LinearMap.sub_apply, Module.End.mul_apply, modeAction_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, one_mul] using h
  smooth v := by
    obtain ⟨N, hN⟩ := hM v
    exact ⟨N, fun m hm x => hN _ (mode_mem_congruence x hm)⟩

@[simp]
theorem currents_mode_apply (hM : IsSmooth k g κ hκ hκs M) (m : ℤ) (x : g) (v : M) :
    (currents hM).mode m x v = loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) • v :=
  rfl

/-- Over a smooth module, an operator that commutes with the modes commutes with the whole
enveloping algebra. -/
theorem map_smul_of_mode_comm {N : Type w} [AddCommGroup N] [Module k N]
    [Module (Enveloping k g κ hκ hκs) N] [IsScalarTower k (Enveloping k g κ hκ hκs) N]
    (hM : IsSmooth k g κ hκ hκs M) (hN : IsSmooth k g κ hκ hκs N) (T : M →ₗ[k] N)
    (h : ∀ m x v, T (loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) • v) =
      loop k g κ hκ hκs (FormalLoopAlgebra.mode k x m) • T v)
    (a : Enveloping k g κ hκ hκs) (v : M) : T (a • v) = a • T v := by
  let S : Subalgebra k (Enveloping k g κ hκ hκs) :=
    { carrier := {a | ∀ v, T (a • v) = a • T v}
      mul_mem' := fun {a b} ha hb v => by rw [mul_smul, ha, hb, mul_smul]
      add_mem' := fun {a b} ha hb v => by rw [add_smul, map_add, ha, hb, add_smul]
      algebraMap_mem' := fun c v => by rw [algebraMap_smul, map_smul, algebraMap_smul] }
  suffices hS : S = ⊤ by
    have ha : a ∈ S := hS ▸ Algebra.mem_top
    exact ha v
  refine eq_top_of_loop_mem κ hκ hκs S fun u v => ?_
  obtain ⟨A, hA⟩ := hM v
  obtain ⟨B, hB⟩ := hN (T v)
  obtain ⟨s, hs, hu⟩ := exists_truncation u (max A B)
  have hanti : ∀ C ≤ max A B, FormalLoopAlgebra.congruence k g (max A B) ≤
      FormalLoopAlgebra.congruence k g C := fun C hC => by
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
    | tmul p x =>
      refine tmul_mem_congruence _ _ fun m hm => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap]
      rw [show m = (m - (max A B : ℕ)) + (max A B : ℕ) by ring, HahnSeries.coeff_single_mul_add,
        one_mul, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨i, hi⟩
      have : (0 : ℤ) ≤ m - (max A B : ℕ) := hi ▸ Int.natCast_nonneg i
      omega
  have h1 : loop k g κ hκ hκs u • v = loopMap κ hκ hκs s • v := by
    rw [← sub_eq_zero, ← loopMap_apply, ← sub_smul, ← map_sub]
    exact hA _ (hanti A (le_max_left _ _) hu)
  have h2 : loop k g κ hκ hκs u • T v = loopMap κ hκ hκs s • T v := by
    rw [← sub_eq_zero, ← loopMap_apply, ← sub_smul, ← map_sub]
    exact hB _ (hanti B (le_max_right _ _) hu)
  rw [h1, h2]
  clear h1 h2 hu
  induction hs using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact h _ _ _
  | zero => rw [map_zero, zero_smul, zero_smul, map_zero]
  | add s t _ _ hs ht => rw [map_add, add_smul, add_smul, map_add, hs, ht]
  | smul c s _ hs =>
    rw [(loopMap κ hκ hκs).map_smul, smul_assoc, smul_assoc, T.map_smul, hs]

end ComplementaryLemmas.Sugawara
