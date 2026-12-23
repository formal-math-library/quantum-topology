/-
Loops with coefficients in an algebra act on smooth modules over affine Kac-Moody algebras.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSmooth

/-!
# The action of loops with coefficients

Let `M` be a smooth module over the affine algebra `ĝ_κ` and `R` a commutative algebra over the
ground field.  The loops `R((t)) ⊗ g` act on `R ⊗ M`: since every vector of `M` is killed by
`x ⊗ t ^ n` for all large `n`, the sum `∑ fₙ (x ⊗ t ^ n) w` is finite for every series `f`.

## Main definitions

* `ComplementaryLemmas.LoopAction.loopAction`: the action.
* `ComplementaryLemmas.LoopAction.baseCocycle`: the cocycle `Res κ(du, v)` with coefficients in `R`.
* `ComplementaryLemmas.LoopAction.smallLoops`: the loops `t ^ N R[[t]] ⊗ g`.

## Main results

* `ComplementaryLemmas.LoopAction.linearMap_eq_zero`: a linear map on loops that vanishes on all
  `t ^ n ⊗ x` and on the loops of large order is zero.
* `ComplementaryLemmas.LoopAction.loopAction_map`: on loops over the ground field it is the given action.
* `ComplementaryLemmas.LoopAction.loopAction_commutator`: the commutator of two loops.
* `ComplementaryLemmas.LoopAction.rTensor_loopAction`: the action is natural in `R`.
-/

universe u v w w'

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara
  ComplementaryLemmas.KacMoodyModules

noncomputable section

namespace ComplementaryLemmas.LoopAction

section Series

variable {k : Type u} [Field k] {R R' : Type*} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- The map of Laurent series given by a map of their coefficients. -/
def seriesMap (φ : R →ₐ[k] R') : LaurentSeries R →ₐ[k] LaurentSeries R' where
  toFun f := f.map (φ : R →+* R')
  map_one' := HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (φ : R →+* R').toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (φ : R →+* R').toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (φ : R →+* R').toAddMonoidHom
  commutes' c := (HahnSeries.map_C (Γ := ℤ) (algebraMap k R c) (φ : R →+* R')).trans
    (congrArg HahnSeries.C (φ.commutes c))

/-- The coefficients of the image of a series. -/
@[simp]
theorem coeff_seriesMap (φ : R →ₐ[k] R') (f : LaurentSeries R) (n : ℤ) :
    (seriesMap φ f).coeff n = φ (f.coeff n) :=
  rfl

/-- The image of a monomial. -/
@[simp]
theorem seriesMap_single (φ : R →ₐ[k] R') (n : ℤ) (r : R) :
    seriesMap φ (HahnSeries.single n r) = HahnSeries.single n (φ r) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · rw [coeff_seriesMap, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · rw [coeff_seriesMap, HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]

variable (R) in
/-- The operator `t d/dt` on the Laurent series with coefficients in `R`. -/
def eulerMap : LaurentSeries R →ₗ[R] LaurentSeries R where
  toFun f := ⟨fun n => (n : R) * f.coeff n,
    f.isPWO_support.mono (Function.support_mul_subset_right _ _)⟩
  map_add' f h := by ext n; exact mul_add _ _ _
  map_smul' r f := by ext n; exact mul_left_comm _ _ _

/-- The coefficients of the derivative. -/
@[simp]
theorem coeff_eulerMap (f : LaurentSeries R) (n : ℤ) : (eulerMap R f).coeff n = n * f.coeff n :=
  rfl

variable (R) in
/-- The derivation `t d/dt` of the Laurent series with coefficients in `R`. -/
def euler : Derivation R (LaurentSeries R) (LaurentSeries R) :=
  Derivation.mk' (eulerMap R) fun f h => by
    have hs (f : LaurentSeries R) : (eulerMap R f).support ⊆ f.support :=
      Function.support_mul_subset_right _ _
    ext n
    rw [coeff_eulerMap, smul_eq_mul, smul_eq_mul, HahnSeries.coeff_add,
      HahnSeries.coeff_mul_right' h.isPWO_support (hs h), mul_comm h,
      HahnSeries.coeff_mul_left' f.isPWO_support (hs f), HahnSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [← (Finset.mem_antidiagonal.1 hij).2.2, coeff_eulerMap, coeff_eulerMap]
    push_cast
    ring

end Series

section Loops

variable {k : Type u} [Field k] {g : Type v} [AddCommGroup g] [Module k g]
  {R : Type w'} [CommRing R] [Algebra k R]

variable (k g R) in
/-- The loops `t ^ N R[[t]] ⊗ g` with coefficients in `R`. -/
def smallLoops (N : ℕ) : Submodule R (LaurentSeries R ⊗[k] g) :=
  Submodule.span R {u | ∃ (f : LaurentSeries R) (x : g), (∀ m < (N : ℤ), f.coeff m = 0) ∧
    u = f ⊗ₜ[k] x}

/-- The subspaces of small loops decrease. -/
theorem smallLoops_anti {N N' : ℕ} (h : N ≤ N') : smallLoops k g R N' ≤ smallLoops k g R N :=
  Submodule.span_mono fun _ ⟨f, x, hf, hu⟩ => ⟨f, x, fun m hm => hf m (by omega), hu⟩

/-- A linear map on loops is zero if it vanishes on all `t ^ n ⊗ x` and on the loops of large
order. -/
theorem linearMap_eq_zero {P : Type*} [AddCommGroup P] [Module R P]
    (F : LaurentSeries R ⊗[k] g →ₗ[R] P)
    (hmode : ∀ (n : ℤ) (x : g), F (HahnSeries.single n 1 ⊗ₜ[k] x) = 0) (N : ℕ)
    (hsmall : ∀ u ∈ smallLoops k g R N, F u = 0) : F = 0 := by
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.zero_apply]
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | tmul f x =>
    have hs (n : ℤ) :
        HahnSeries.single n (f.coeff n) = f.coeff n • HahnSeries.single n (1 : R) := by
      rw [← HahnSeries.C_mul_eq_smul, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
        mul_one]
    have h : F ((f - ∑ n ∈ Finset.Ico f.order N, HahnSeries.single n (f.coeff n)) ⊗ₜ[k] x) = 0 := by
      refine hsmall _ (Submodule.subset_span ⟨_, x, fun m hm => ?_, rfl⟩)
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero]
      rcases lt_or_ge m f.order with hm' | hm'
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hm']
        refine (Finset.sum_eq_zero fun i hi => HahnSeries.coeff_single_of_ne ?_).symm
        have := (Finset.mem_Ico.1 hi).1
        omega
      · rw [Finset.sum_eq_single_of_mem m (Finset.mem_Ico.2 ⟨hm', hm⟩) fun i _ hi =>
          HahnSeries.coeff_single_of_ne hi.symm, HahnSeries.coeff_single_same]
    rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero, TensorProduct.sum_tmul, map_sum] at h
    rw [h]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hs, ← TensorProduct.smul_tmul', map_smul, hmode, smul_zero]

end Loops

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
  {M : Type w} [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M] (R : Type w') [CommRing R] [Algebra k R]

variable (κ hκ hκs M) in
/-- The mode of index `n` on `R ⊗ M`: the action of `x ⊗ t ^ n` on `M`. -/
def baseMode (n : ℤ) : g →ₗ[k] Module.End R (R ⊗[k] M) :=
  LinearMap.baseChangeHom k R M M ∘ₗ modeAction (κ := κ) (hκ := hκ) (hκs := hκs) M n

/-- The value of a mode on a pure tensor. -/
@[simp]
theorem baseMode_tmul (n : ℤ) (x : g) (r : R) (m : M) : baseMode κ hκ hκs M R n x (r ⊗ₜ[k] m) =
    r ⊗ₜ[k] (loop k g κ hκ hκs (FormalLoopAlgebra.mode k x n) • m) :=
  rfl

/-- Every vector of `R ⊗ M` is killed by all modes of large index. -/
theorem exists_baseMode_eq_zero (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M) :
    ∃ N : ℕ, ∀ n, (N : ℤ) ≤ n → ∀ x, baseMode κ hκ hκs M R n x w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, fun n _ x => map_zero _⟩
  | add w w' hw hw' =>
    obtain ⟨N, hN⟩ := hw
    obtain ⟨N', hN'⟩ := hw'
    refine ⟨max N N', fun n hn x => ?_⟩
    rw [map_add, hN n (by omega), hN' n (by omega), add_zero]
  | tmul r m =>
    obtain ⟨N, hN⟩ := hM m
    exact ⟨N, fun n hn x => by
      rw [baseMode_tmul, hN _ (mode_mem_congruence x hn), TensorProduct.tmul_zero]⟩

/-- The terms of the action of a loop on a vector: all but finitely many are zero. -/
theorem hasFiniteSupport (hM : IsSmooth k g κ hκ hκs M) (f : LaurentSeries R) (x : g)
    (w : R ⊗[k] M) :
    (fun n => f.coeff n • baseMode κ hκ hκs M R n x w).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := exists_baseMode_eq_zero R hM w
  refine (Set.finite_Ico f.order (N : ℤ)).subset fun n hn => ⟨?_, ?_⟩
  · by_contra h
    exact hn (by beta_reduce; rw [HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h), zero_smul])
  · by_contra h
    exact hn (by beta_reduce; rw [hN n (not_lt.1 h), smul_zero])

/-- **Loops with coefficients in `R` act on `R ⊗ M`** for a smooth module `M`:
`(f ⊗ x) w = ∑ fₙ (x ⊗ t ^ n) w`, a finite sum. -/
def loopAction (hM : IsSmooth k g κ hκ hκs M) :
    LaurentSeries R ⊗[k] g →ₗ[R] Module.End R (R ⊗[k] M) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun f =>
        { toFun := fun x =>
            { toFun := fun w => ∑ᶠ n, f.coeff n • baseMode κ hκ hκs M R n x w
              map_add' := fun w w' => by
                simp only [map_add, smul_add]
                exact finsum_add_distrib (hasFiniteSupport R hM f x w)
                  (hasFiniteSupport R hM f x w')
              map_smul' := fun r w => by
                simp only [map_smul, smul_comm _ r, RingHom.id_apply]
                exact (smul_finsum' r (hasFiniteSupport R hM f x w)).symm }
          map_add' := fun x x' => LinearMap.ext fun w => by
            simp only [map_add, LinearMap.add_apply, smul_add, LinearMap.coe_mk, AddHom.coe_mk]
            exact finsum_add_distrib (hasFiniteSupport R hM f x w) (hasFiniteSupport R hM f x' w)
          map_smul' := fun c x => LinearMap.ext fun w => by
            simp only [map_smul, LinearMap.smul_apply, smul_comm _ c, RingHom.id_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            exact (smul_finsum' c (hasFiniteSupport R hM f x w)).symm }
      map_add' := fun f f' => LinearMap.ext fun x => LinearMap.ext fun w => by
        simp only [HahnSeries.coeff_add, add_smul, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact finsum_add_distrib (hasFiniteSupport R hM f x w) (hasFiniteSupport R hM f' x w)
      map_smul' := fun r f => LinearMap.ext fun x => LinearMap.ext fun w => by
        simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, LinearMap.smul_apply,
          RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact (smul_finsum' r (hasFiniteSupport R hM f x w)).symm }

/-- The action of a pure loop. -/
theorem loopAction_tmul (hM : IsSmooth k g κ hκ hκs M) (f : LaurentSeries R) (x : g)
    (w : R ⊗[k] M) :
    loopAction R hM (f ⊗ₜ[k] x) w = ∑ᶠ n, f.coeff n • baseMode κ hκ hκs M R n x w :=
  rfl

/-- The action of `r t ^ n ⊗ x`. -/
theorem loopAction_single (hM : IsSmooth k g κ hκ hκs M) (n : ℤ) (r : R) (x : g)
    (w : R ⊗[k] M) :
    loopAction R hM (HahnSeries.single n r ⊗ₜ[k] x) w = r • baseMode κ hκ hκs M R n x w := by
  rw [loopAction_tmul, finsum_eq_single _ n fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm, zero_smul], HahnSeries.coeff_single_same]

/-- Every vector of `R ⊗ M` is killed by the loops of large order. -/
theorem exists_loopAction_eq_zero (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M) :
    ∃ N : ℕ, ∀ u ∈ smallLoops k g R N, loopAction R hM u w = 0 := by
  obtain ⟨N, hN⟩ := exists_baseMode_eq_zero R hM w
  refine ⟨N, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, x, hf, rfl⟩ := hu
    rw [loopAction_tmul]
    refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
    rcases lt_or_ge n (N : ℤ) with hn | hn
    · rw [hf n hn, zero_smul]
    · rw [hN n hn, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, LinearMap.smul_apply, hu, smul_zero]

/-- A loop with coefficients in `k` acts on `R ⊗ M` through its action on `M`. -/
theorem loopAction_map (hM : IsSmooth k g κ hκ hκs M) (u : formalLoopAlgebra k g) (r : R) (m : M) :
    loopAction R hM ((seriesMap (Algebra.ofId k R)).toLinearMap.rTensor g u)
      (r ⊗ₜ[k] m) = r ⊗ₜ[k] (loop k g κ hκ hκs u • m) := by
  let F : LaurentSeries k ⊗[k] g →ₗ[k] R ⊗[k] M :=
    { toFun := fun u =>
        loopAction R hM ((seriesMap (Algebra.ofId k R)).toLinearMap.rTensor g u) (r ⊗ₜ[k] m) -
          r ⊗ₜ[k] (loopMap κ hκ hκs u • m)
      map_add' := fun u v => by
        simp only [map_add, LinearMap.add_apply, add_smul, TensorProduct.tmul_add]
        abel
      map_smul' := fun c u => by
        simp only [map_smul, smul_assoc, TensorProduct.tmul_smul, smul_sub, RingHom.id_apply]
        rw [← algebraMap_smul R c, map_smul, LinearMap.smul_apply, algebraMap_smul] }
  obtain ⟨N, hN⟩ := hM m
  obtain ⟨N', hN'⟩ := exists_loopAction_eq_zero R hM (r ⊗ₜ[k] m)
  have hF : F = 0 := by
    refine linearMap_eq_zero F (fun n x => ?_) (max N N') fun u hu => ?_
    · change loopAction R hM (seriesMap (Algebra.ofId k R) (HahnSeries.single n 1) ⊗ₜ[k] x) _ -
        r ⊗ₜ[k] (loop k g κ hκ hκs (FormalLoopAlgebra.mode k x n) • m) = 0
      rw [seriesMap_single, map_one, loopAction_single, one_smul, baseMode_tmul, sub_self]
    · induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, x, hf, rfl⟩ := hu
        have h1 := hN' (seriesMap (Algebra.ofId k R) f ⊗ₜ[k] x) (Submodule.subset_span
          ⟨_, x, fun n hn => by rw [coeff_seriesMap, hf n (by omega), map_zero], rfl⟩)
        have h2 := hN (f ⊗ₜ[k] x) (tmul_mem_congruence f x fun n hn => hf n (by omega))
        change loopAction R hM (seriesMap (Algebra.ofId k R) f ⊗ₜ[k] x) _ -
          r ⊗ₜ[k] (loop k g κ hκ hκs (f ⊗ₜ[k] x) • m) = 0
        rw [h1, h2, TensorProduct.tmul_zero, sub_self]
      | zero => exact map_zero F
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
  exact sub_eq_zero.1 (LinearMap.congr_fun hF u)

section Cocycle

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (R : Type w') [CommRing R] [Algebra k R]

/-- The cocycle of the affine algebra with coefficients in `R`: the value at two loops `u`, `v` is
the constant term of `κ(t du/dt, v)`. -/
def baseCocycle : LaurentSeries R ⊗[k] g →ₗ[R] LaurentSeries R ⊗[k] g →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v => (κ.baseChange (LaurentSeries R)
      (TensorProduct.AlgebraTensorModule.map (eulerMap R) LinearMap.id u) v).coeff 0)
    (fun u u' v => by rw [map_add, map_add, LinearMap.add_apply, HahnSeries.coeff_add])
    (fun r u v => by
      rw [map_smul, LinearMap.map_smul_of_tower, LinearMap.smul_apply, HahnSeries.coeff_smul])
    (fun u v v' => by rw [map_add, HahnSeries.coeff_add])
    (fun r u v => by rw [LinearMap.map_smul_of_tower, HahnSeries.coeff_smul])

/-- The value of the cocycle on pure loops. -/
theorem baseCocycle_tmul (f h : LaurentSeries R) (x y : g) :
    baseCocycle κ R (f ⊗ₜ[k] x) (h ⊗ₜ[k] y) = κ x y • (euler R f * h).coeff 0 := by
  rw [baseCocycle, LinearMap.mk₂_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    LinearMap.BilinForm.baseChange_tmul, HahnSeries.coeff_smul]
  rfl

/-- For every loop `v` there is a `p` such that the bracket of `t ^ (N + p) R[[t]] ⊗ g` with `v`
lies in `t ^ N R[[t]] ⊗ g` for all `N`, and the cocycle vanishes there. -/
theorem exists_lie_mem_smallLoops (v : LaurentSeries R ⊗[k] g) :
    ∃ p : ℕ, ∀ N : ℕ, ∀ u ∈ smallLoops k g R (N + p), ⁅u, v⁆ ∈ smallLoops k g R N ∧
      baseCocycle κ R u v = 0 ∧ baseCocycle κ R v u = 0 := by
  induction v using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun N u _ => ⟨by rw [lie_zero u]; exact zero_mem _, map_zero _,
      by rw [map_zero, LinearMap.zero_apply]⟩⟩
  | add v v' hv hv' =>
    obtain ⟨p, hp⟩ := hv
    obtain ⟨p', hp'⟩ := hv'
    refine ⟨max p p', fun N u hu => ?_⟩
    have h := hp N u (smallLoops_anti (by gcongr; exact le_max_left _ _) hu)
    have h' := hp' N u (smallLoops_anti (by gcongr; exact le_max_right _ _) hu)
    exact ⟨by rw [lie_add u]; exact add_mem h.1 h'.1, by rw [map_add, h.2.1, h'.2.1, add_zero],
      by rw [map_add, LinearMap.add_apply, h.2.2, h'.2.2, add_zero]⟩
  | tmul h y =>
    have hh : ∀ i < h.order, h.coeff i = 0 := fun i => HahnSeries.coeff_eq_zero_of_lt_order
    have hE {f : LaurentSeries R} {a : ℤ} (hf : ∀ i < a, f.coeff i = 0) :
        ∀ i < a, (euler R f).coeff i = 0 := fun i hi => by
      change (i : R) * f.coeff i = 0
      rw [hf i hi, mul_zero]
    refine ⟨(1 - h.order).toNat, fun N u hu => ?_⟩
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, x, hf, rfl⟩ := hu
      refine ⟨?_, ?_, ?_⟩
      · rw [ExtendScalars.bracket_tmul]
        exact Submodule.subset_span ⟨_, _, fun m hm => coeff_mul_eq_zero hf hh (by omega), rfl⟩
      · rw [baseCocycle_tmul, coeff_mul_eq_zero (hE hf) hh (by omega), smul_zero]
      · rw [baseCocycle_tmul, coeff_mul_eq_zero (hE hh) hf (by omega), smul_zero]
    | zero => exact ⟨by rw [zero_lie (h ⊗ₜ[k] y)]; exact zero_mem _,
        by rw [map_zero, LinearMap.zero_apply], map_zero _⟩
    | add u v _ _ hu hv => exact ⟨(add_lie u v (h ⊗ₜ[k] y)).symm ▸ add_mem hu.1 hv.1,
        by rw [map_add, LinearMap.add_apply, hu.2.1, hv.2.1, add_zero],
        by rw [map_add, hu.2.2, hv.2.2, add_zero]⟩
    | smul r u _ hu =>
      have h1 := smul_lie (algebraMap R (LaurentSeries R) r) u (h ⊗ₜ[k] y)
      rw [algebraMap_smul, algebraMap_smul] at h1
      exact ⟨h1 ▸ Submodule.smul_mem _ r hu.1,
        by rw [map_smul, LinearMap.smul_apply, hu.2.1, smul_zero],
        by rw [map_smul, hu.2.2, smul_zero]⟩

end Cocycle

section Commutator

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (R : Type w') [CommRing R] [Algebra k R]

variable (k g) in
/-- The bracket of loops with coefficients in `R` as a bilinear map. -/
def baseLie : LaurentSeries R ⊗[k] g →ₗ[R] LaurentSeries R ⊗[k] g →ₗ[R] LaurentSeries R ⊗[k] g :=
  LinearMap.mk₂ R (fun u v => ⁅u, v⁆) (fun u u' v => add_lie u u' v)
    (fun r u v => by
      have h := smul_lie (algebraMap R (LaurentSeries R) r) u v
      rwa [algebraMap_smul, algebraMap_smul] at h)
    (fun u v v' => lie_add u v v')
    (fun r u v => by
      have h := lie_smul (algebraMap R (LaurentSeries R) r) u v
      rwa [algebraMap_smul, algebraMap_smul] at h)

variable [CharZero k]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
  {M : Type w} [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- The defect of the action of loops at a vector of `R ⊗ M`: the commutator of the actions, minus
the action of the bracket and the cocycle. -/
def defect (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M) :
    LaurentSeries R ⊗[k] g →ₗ[R] LaurentSeries R ⊗[k] g →ₗ[R] R ⊗[k] M :=
  LinearMap.mk₂ R
    (fun u v => loopAction R hM u (loopAction R hM v w) - loopAction R hM v (loopAction R hM u w) -
      loopAction R hM (baseLie k g R u v) w - baseCocycle κ R u v • w)
    (fun u u' v => by simp only [map_add, LinearMap.add_apply, add_smul]; abel)
    (fun r u v => by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_assoc])
    (fun u v v' => by simp only [map_add, LinearMap.add_apply, add_smul]; abel)
    (fun r u v => by simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_assoc])

/-- The value of the defect. -/
theorem defect_apply (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M) (u v : LaurentSeries R ⊗[k] g) :
    defect R hM w u v = loopAction R hM u (loopAction R hM v w) -
      loopAction R hM v (loopAction R hM u w) - loopAction R hM ⁅u, v⁆ w -
        baseCocycle κ R u v • w :=
  rfl

/-- The defect vanishes on small loops. -/
theorem exists_defect_eq_zero (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M)
    (v : LaurentSeries R ⊗[k] g) : ∃ N : ℕ, ∀ u ∈ smallLoops k g R N,
      defect R hM w u v = 0 ∧ defect R hM w v u = 0 := by
  obtain ⟨N, hN⟩ := exists_loopAction_eq_zero R hM w
  obtain ⟨N', hN'⟩ := exists_loopAction_eq_zero R hM (loopAction R hM v w)
  obtain ⟨p, hp⟩ := exists_lie_mem_smallLoops κ R v
  refine ⟨max (N + p) N', fun u hu => ?_⟩
  have h1 := hN u (smallLoops_anti (by omega) hu)
  have h2 := hN' u (smallLoops_anti (by omega) hu)
  obtain ⟨h3, h4, h5⟩ := hp N u (smallLoops_anti (by omega) hu)
  have h6 : ⁅v, u⁆ = -⁅u, v⁆ := (lie_skew v u).symm
  constructor
  · rw [defect_apply, h1, h2, hN _ h3, h4, map_zero, zero_smul, sub_zero, sub_zero, sub_zero]
  · rw [defect_apply, h1, h2, h6, map_neg, LinearMap.neg_apply, hN _ h3, h5, map_zero, zero_smul,
      neg_zero, sub_zero, sub_zero, sub_zero]

omit [CharZero k] in
/-- The cocycle on two monomials. -/
theorem baseCocycle_single (m n : ℤ) (x y : g) :
    baseCocycle κ R (HahnSeries.single m 1 ⊗ₜ[k] x) (HahnSeries.single n 1 ⊗ₜ[k] y) =
      algebraMap k R (if m + n = 0 then (m : k) * κ x y else 0) := by
  have hE : euler R (HahnSeries.single m (1 : R)) = HahnSeries.single m (m : R) := by
    ext i
    change (i : R) * (HahnSeries.single m (1 : R)).coeff i = _
    rcases eq_or_ne i m with rfl | hi
    · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, mul_one]
    · rw [HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_single_of_ne hi, mul_zero]
  rw [baseCocycle_tmul, hE, HahnSeries.single_mul_single, mul_one]
  split_ifs with h
  · rw [h, HahnSeries.coeff_single_same, Algebra.smul_def, map_mul, map_intCast, mul_comm]
  · rw [HahnSeries.coeff_single_of_ne (Ne.symm h), smul_zero, map_zero]

/-- The defect vanishes on monomials. -/
theorem defect_single (hM : IsSmooth k g κ hκ hκs M) (w : R ⊗[k] M) (m n : ℤ) (x y : g) :
    defect R hM w (HahnSeries.single m 1 ⊗ₜ[k] x) (HahnSeries.single n 1 ⊗ₜ[k] y) = 0 := by
  have h (v : M) := congrArg (· • v) (loop_mul_loop_sub κ hκ hκs (FormalLoopAlgebra.mode k x m)
    (FormalLoopAlgebra.mode k y n))
  simp only [sub_smul, mul_smul, add_smul, algebraMap_smul, lie_mode, cocycleMap_mode] at h
  rw [defect_apply, ExtendScalars.bracket_tmul, HahnSeries.single_mul_single, mul_one,
    baseCocycle_single]
  simp only [loopAction_single, one_smul]
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, sub_zero]
  | add w w' hw hw' =>
    simp only [map_add, smul_add]
    linear_combination (norm := module) hw + hw'
  | tmul r v =>
    rw [baseMode_tmul, baseMode_tmul, baseMode_tmul, baseMode_tmul, baseMode_tmul,
      algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, h,
      TensorProduct.tmul_add, add_sub_cancel_left, sub_self]

/-- **The commutator of two loops with coefficients in `R`** acts on `R ⊗ M` as their bracket plus
the cocycle. -/
theorem loopAction_commutator (hM : IsSmooth k g κ hκ hκs M) (u v : LaurentSeries R ⊗[k] g)
    (w : R ⊗[k] M) :
    loopAction R hM u (loopAction R hM v w) - loopAction R hM v (loopAction R hM u w) =
      loopAction R hM ⁅u, v⁆ w + baseCocycle κ R u v • w := by
  have h1 (m : ℤ) (x : g) : defect R hM w (HahnSeries.single m 1 ⊗ₜ[k] x) = 0 := by
    obtain ⟨N, hN⟩ := exists_defect_eq_zero R hM w (HahnSeries.single m 1 ⊗ₜ[k] x)
    exact linearMap_eq_zero _ (fun n y => defect_single R hM w m n x y) N fun u hu => (hN u hu).2
  have h2 : (defect R hM w).flip v = 0 := by
    obtain ⟨N, hN⟩ := exists_defect_eq_zero R hM w v
    exact linearMap_eq_zero _ (fun m x => by rw [LinearMap.flip_apply, h1, LinearMap.zero_apply]) N
      fun u hu => (hN u hu).1
  have h := LinearMap.congr_fun h2 u
  rw [LinearMap.flip_apply, LinearMap.zero_apply, defect_apply, sub_sub, sub_eq_zero] at h
  exact h

section Natural

variable {R} {R' : Type*} [CommRing R'] [Algebra k R']

/-- The action of loops is natural in the coefficients. -/
theorem rTensor_loopAction (hM : IsSmooth k g κ hκ hκs M) (φ : R →ₐ[k] R')
    (u : LaurentSeries R ⊗[k] g) (w : R ⊗[k] M) :
    φ.toLinearMap.rTensor M (loopAction R hM u w) =
      loopAction R' hM ((seriesMap φ).toLinearMap.rTensor g u) (φ.toLinearMap.rTensor M w) := by
  have hmode (r : R) (n : ℤ) (x : g) :
      φ.toLinearMap.rTensor M (r • baseMode κ hκ hκs M R n x w) =
        φ r • baseMode κ hκ hκs M R' n x (φ.toLinearMap.rTensor M w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add w w' hw hw' => simp only [map_add, smul_add, hw, hw']
    | tmul s m =>
      rw [baseMode_tmul, TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        baseMode_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
      exact congrArg (· ⊗ₜ[k] _) (map_mul φ r s)
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | tmul f x =>
    rw [loopAction_tmul, map_finsum _ (hasFiniteSupport R hM f x w), LinearMap.rTensor_tmul]
    exact finsum_congr fun n => hmode _ n x

end Natural

end Commutator

end ComplementaryLemmas.LoopAction
