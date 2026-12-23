/-
Smooth modules of the affine algebra on Laurent series from currents.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields

/-!
# Currents make smooth modules of the affine algebra

Smooth currents of level `ℓ` extend by continuity to an action of the affine Lie algebra on
Laurent series, a smooth module of level `ℓ` whose modes are the currents.  So a contragredient,
given by its modes, is a module of the affine algebra.

## Main definitions

* `LieAlgebra.Currents.loopOperator`: the operator of `c ⊗ x`.

## Main results

* `LieAlgebra.Currents.exists_levelModule`.
-/

open scoped TensorProduct
open HahnSeries LaurentSeries

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Currents

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (J : Currents κ ℓ M)

/-- Each vector is killed by the modes of large index of an element. -/
theorem mode_eventually_zero (x : g) (v : M) : ∃ N : ℤ, ∀ n, N < n → J.mode n x v = 0 := by
  obtain ⟨N, hN⟩ := J.smooth v
  exact ⟨N, fun n hn => hN n hn.le x⟩

/-- The operator of the loop `c ⊗ x`: the sum `∑ c n • J n x`. -/
def loopOperator : LaurentSeries ℂ →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ M :=
  LinearMap.mk₂ ℂ
    (fun c x => seriesOperator (L := fun n => J.mode n x) (J.mode_eventually_zero x) c)
    (fun c d x => map_add _ c d)
    (fun r c x => map_smul _ r c)
    (fun c x y => LinearMap.ext fun v => by
      obtain ⟨N, hN⟩ := J.smooth v
      have hlo : ∀ k < c.order, c.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
      rw [LinearMap.add_apply,
        seriesOperator_apply_eq_sum _ hlo (hi := N) fun n hn => hN n hn.le _,
        seriesOperator_apply_eq_sum _ hlo (hi := N) fun n hn => hN n hn.le _,
        seriesOperator_apply_eq_sum _ hlo (hi := N) fun n hn => hN n hn.le _,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by simp)
    (fun r c x => LinearMap.ext fun v => by
      obtain ⟨N, hN⟩ := J.smooth v
      have hlo : ∀ k < c.order, c.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
      rw [LinearMap.smul_apply,
        seriesOperator_apply_eq_sum _ hlo (hi := N) fun n hn => hN n hn.le _,
        seriesOperator_apply_eq_sum _ hlo (hi := N) fun n hn => hN n hn.le _, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => by simp [smul_comm r])

/-- The operator of a monomial is the mode. -/
theorem loopOperator_single (m : ℤ) (x : g) :
    J.loopOperator (single m (1 : ℂ)) x = J.mode m x :=
  seriesOperator_single (L := fun n => J.mode n x) (J.mode_eventually_zero x) m

/-- A series of high order kills a vector. -/
theorem exists_loopOperator_apply_eq_zero (v : M) :
    ∃ N : ℤ, ∀ (c : LaurentSeries ℂ) (x : g), (∀ k < N, c.coeff k = 0) →
      J.loopOperator c x v = 0 := by
  obtain ⟨N, hN⟩ := J.smooth v
  exact ⟨N, fun c x hc => seriesOperator_apply_eq_zero (L := fun n => J.mode n x)
    (J.mode_eventually_zero x) (N := N - 1)
    (fun n hn => hN n (by omega) x) fun k hk => hc k (by omega)⟩

/-- The bracket of two loops, as a function of the first series. -/
def bracketTerm (h : LaurentSeries ℂ) (x y : g) : LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ M :=
  (J.loopOperator.flip ⁅x, y⁆).comp
      { toFun := fun c => c * h
        map_add' := fun c d => add_mul c d h
        map_smul' := fun r c => by rw [RingHom.id_apply, ← C_mul_eq_smul, ← C_mul_eq_smul, mul_assoc] }
    + (ℓ * κ x y) • ((residuePairing ℂ).flip h).smulRight (1 : Module.End ℂ M)

/-- The value of the bracket term. -/
theorem bracketTerm_apply (h : LaurentSeries ℂ) (x y : g) (c : LaurentSeries ℂ) :
    J.bracketTerm h x y c =
      J.loopOperator (c * h) ⁅x, y⁆ + (ℓ * κ x y) • residuePairing ℂ c h • 1 := rfl

/-- The bracket term is continuous. -/
theorem exists_bracketTerm_apply_eq_zero (h : LaurentSeries ℂ) (x y : g) (v : M) :
    ∃ N : ℤ, ∀ c : LaurentSeries ℂ, (∀ k < N, c.coeff k = 0) → J.bracketTerm h x y c v = 0 := by
  obtain ⟨N, hN⟩ := J.exists_loopOperator_apply_eq_zero v
  refine ⟨max N 1 - h.order, fun c hc => ?_⟩
  have := le_max_left N 1
  have := le_max_right N 1
  have hh : ∀ k < h.order, h.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
  have hres : residuePairing ℂ c h = 0 :=
    coeff_mul_eq_zero_of_lt (a := max N 1 - h.order)
      (fun k hk => show (k : ℂ) * c.coeff k = 0 by rw [hc k hk, mul_zero]) hh (by omega)
  rw [bracketTerm_apply, hres, zero_smul, smul_zero, add_zero,
    hN _ _ fun k hk => coeff_mul_eq_zero_of_lt hc hh (by omega)]

/-- **The commutator of two loops.** -/
theorem loopOperator_commutator (hs : κ.IsSymm) (f h : LaurentSeries ℂ) (x y : g) :
    J.loopOperator f x * J.loopOperator h y - J.loopOperator h y * J.loopOperator f x =
      J.loopOperator (f * h) ⁅x, y⁆ + (ℓ * κ x y) • residuePairing ℂ f h • 1 := by
  have hres : ∀ a c : LaurentSeries ℂ, residuePairing ℂ a c = -residuePairing ℂ c a := fun a c => by
    rw [eq_neg_iff_add_eq_zero]
    have h0 : (eulerDerivation ℂ (a * c)).coeff 0 = 0 := by
      rw [coeff_eulerDerivation, Int.cast_zero, zero_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, coeff_add, mul_comm a] at h0
    rw [add_comm] at h0
    change (eulerDerivation ℂ a * c).coeff 0 + (eulerDerivation ℂ c * a).coeff 0 = 0
    rw [mul_comm (eulerDerivation ℂ a) c]
    exact h0
  have step : ∀ m, J.mode m x * J.loopOperator h y - J.loopOperator h y * J.mode m x =
      J.bracketTerm h x y (single m 1) := by
    intro m
    have h1 := seriesOperator_commutator_of (L := fun n => J.mode n y) (J.mode_eventually_zero y)
      (A := J.mode m x) (B := -J.bracketTerm (single m 1) y x)
      (fun v => (J.exists_bracketTerm_apply_eq_zero (single m 1) y x v).imp fun N hN c hc => by
        rw [LinearMap.neg_apply, LinearMap.neg_apply, hN c hc, neg_zero])
      (fun n => by
        rw [LinearMap.neg_apply, neg_neg, bracketTerm_apply, single_mul_single, one_mul,
          J.loopOperator_single, J.commutator]
        congr 1
        rw [AffineLaurent.residuePairing_single_single, smul_smul]
        congr 1
        split_ifs <;> ring) h
    rw [LinearMap.neg_apply, neg_neg] at h1
    rw [← neg_sub, show J.loopOperator h y =
      seriesOperator (L := fun n => J.mode n y) (J.mode_eventually_zero y) h from rfl, h1,
      bracketTerm_apply, bracketTerm_apply, mul_comm h, hres h, hs.eq y x,
      show ⁅y, x⁆ = -⁅x, y⁆ from (lie_skew y x).symm, map_neg]
    simp only [neg_smul, smul_neg, neg_add_rev, neg_neg]
    abel
  have h2 := seriesOperator_commutator_of (L := fun n => J.mode n x) (J.mode_eventually_zero x)
    (A := J.loopOperator h y) (B := -J.bracketTerm h x y)
    (fun v => (J.exists_bracketTerm_apply_eq_zero h x y v).imp fun N hN c hc => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, hN c hc, neg_zero])
    (fun n => by rw [LinearMap.neg_apply, neg_neg]; exact step n) f
  rw [LinearMap.neg_apply, neg_neg] at h2
  exact h2

/-- **Currents make a smooth module of the affine algebra**, with the currents as its modes. -/
theorem exists_levelModule (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    ∃ ρ : AffineLaurent.LevelModule hκ hκs ℓ M, AffineLaurent.IsSmoothModule ρ ∧
      (∀ (c : LaurentSeries ℂ) (x : g),
        ρ.toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) = J.loopOperator c x) ∧
      ∀ m, AffineLaurent.modeMap ρ m = J.mode m := by
  let φ : AffineLaurent κ hκ hκs →ₗ[ℂ] Module.End ℂ M :=
    { toFun := fun z => TensorProduct.lift J.loopOperator ((ofProd _).symm z).1 +
        (ℓ * TrivialLieModule.equiv ℂ _ ℂ ((ofProd _).symm z).2) • 1
      map_add' := fun z w => by
        simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, mul_add, add_smul]
        abel
      map_smul' := fun r z => by
        simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
          RingHom.id_apply, smul_add, smul_smul, mul_left_comm r] }
  have hloop : ∀ l, φ (AffineLaurent.loop hκ hκs l) = TensorProduct.lift J.loopOperator l :=
    fun l => by simp [φ, AffineLaurent.loop]
  have hcen : φ (AffineLaurent.center hκ hκs) = ℓ • 1 := by simp [φ, AffineLaurent.center]
  have hlie : ∀ z w, φ ⁅z, w⁆ = ⁅φ z, φ w⁆ := by
    intro z w
    obtain ⟨l, a, rfl⟩ := AffineLaurent.exists_eq_loop_add z
    obtain ⟨l', a', rfl⟩ := AffineLaurent.exists_eq_loop_add w
    simp only [add_lie, lie_add, smul_lie, lie_smul, AffineLaurent.center_lie,
      AffineLaurent.lie_center_eq_zero, smul_zero, add_zero, map_add, map_smul, hcen]
    have hc : ∀ T : Module.End ℂ M, ⁅(1 : Module.End ℂ M), T⁆ = 0 := fun T => by
      rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
    have hc' : ∀ T : Module.End ℂ M, ⁅T, (1 : Module.End ℂ M)⁆ = 0 := fun T => by
      rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
    simp only [hc, hc', smul_zero, add_zero]
    induction l with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_lie, hp, hq]
    | tmul f x =>
      induction l' with
      | zero => simp
      | add p q hp hq => simp only [map_add, lie_add, hp, hq]
      | tmul h y =>
        rw [AffineLaurent.loop_lie_loop, map_add, map_smul, hcen, hloop, hloop, hloop,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
          LieRing.of_associative_ring_bracket, J.loopOperator_commutator hκs, smul_smul, smul_smul]
        ring_nf
  refine ⟨⟨{ φ with map_lie' := fun {z w} => hlie z w }, hcen⟩, fun v => ?_,
    fun c x => (hloop _).trans (TensorProduct.lift.tmul c x),
    fun m => LinearMap.ext fun x => ((hloop _).trans (TensorProduct.lift.tmul _ x)).trans
      (J.loopOperator_single m x)⟩
  obtain ⟨N, hN⟩ := J.exists_loopOperator_apply_eq_zero v
  refine ⟨N, fun c x hc => ?_⟩
  change φ (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v = 0
  rw [hloop, TensorProduct.lift.tmul, hN c x hc]

end LieAlgebra.Currents
