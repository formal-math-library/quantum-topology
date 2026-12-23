/-
A simple module over the Yangian of sl(2) with poles in a strip whose image is not simple.
-/
import Canon.Lemmas.Checks.Yangian.TwoPoles
import Canon.Lemmas.QuantumAffine.WeightBound
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.RootSystem.TypeAFinite
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Simple modules with poles in a strip whose images are not simple

The functor of Gautam and Toledano Laredo takes the Yangian modules with poles in a strip of width
one to modules over the quantum loop algebra.  Simple modules go to simple ones when all zeros and
poles are non-congruent.  For `sl(2)` the poles of the currents alone are not enough: let `n` be a
nonzero integer.  The module of dimension four with the poles `a` and `a + ħ + n` is simple, since
these do not differ by `±ħ`.  The image has the polynomial with the roots `α` and `α q ^ 2`, for
`α = exp (2πia)`, so that it would be a Kirillov–Reshetikhin module, in which the weight `0` occurs
once, and it occurs twice in the image.

## Main results

* `Checks.YangianStripImage.not_isSimpleModule`: the image is not simple.
* `Checks.YangianStripImage.exists_pair_not_isSimpleModule`: for `ħ = 1 + 0.3 i` and the strip
  `0 ≤ Re z < 1` the poles `0` and `0.3 i` give such a module.
* `Checks.YangianStripImage.exists_isSimpleModule_not_isSimpleModule`: such a module exists in every
  strip, when the real part of `ħ` is not zero.
* `Checks.YangianStripImage.not_forall_exists_functor`: so no functor on all modules with poles in a
  strip has all the properties of the printed claim as we read and formalise it.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace Checks.YangianStripImage

open QuantumGroup QuantumGroup.Yangian YangianTwoPoles Polynomial

variable {ħ a b c : ℂ}

/-- The weight zero occurs twice in the module of dimension four. -/
theorem two_le_finrank_weightSpace (h : c * (b - a) = ħ) :
    2 ≤ Module.finrank ℂ (weightSpace CartanDatum.slTwo ħ (Pair h) fun _ => 0) := by
  have : FiniteDimensional ℂ (Pair h) :=
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 × Fin 2 → ℂ))
  have hker : ∀ k : Fin 2 × Fin 2, k.1 ≠ k.2 →
      Matrix.mulVec (cartan c 1 1) (Pi.single k 1) = 0 := by
    rintro ⟨k, l⟩ hkl
    ext ⟨i, j⟩
    fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp [cartan, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply] at hkl ⊢
  have hmem : ∀ k : Fin 2 × Fin 2, k.1 ≠ k.2 → RepModule.of (rep h) (Pi.single k 1) ∈
      weightSpace CartanDatum.slTwo ħ (Pair h) fun _ => 0 := by
    intro k hk
    refine (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 ?_
    rw [mul_zero, zero_smul, sub_zero, Subsingleton.elim i 0]
    refine (LinearMap.congr_fun (rep_xi h 0) _).trans ?_
    rw [pow_zero, pow_zero]
    exact (Matrix.toLin'_apply _ _).trans (hker k hk)
  have hli : LinearIndependent ℂ (![⟨_, hmem (0, 1) (by decide)⟩, ⟨_, hmem (1, 0) (by decide)⟩] :
      Fin 2 → weightSpace CartanDatum.slTwo ħ (Pair h) fun _ => 0) := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h0 : s • (Pi.single (0, 1) 1 : Fin 2 × Fin 2 → ℂ) + t • Pi.single (1, 0) 1 = 0 :=
      congrArg Subtype.val hst
    exact ⟨by simpa using congrFun h0 (0, 1), by simpa using congrFun h0 (1, 0)⟩
  simpa using hli.fintype_card_le_finrank

/-- **The image is not simple.**  Let `a` and `b = a + ħ + n` be the poles of the module of
dimension four.  A module over the quantum loop algebra on the same space, with the same weights and
with the highest vector that the roots `exp (2πia)` and `exp (2πib)` ask for, is not simple. -/
theorem not_isSimpleModule (hħ : ∀ r : ℚ, ħ ≠ r) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) {n : ℤ} (hb : b = a + ħ + n)
    (h : c * (b - a) = ħ) {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module (QuantumAffine CartanDatum.slTwo q) G]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) G] (e : Pair h ≃ₗ[ℂ] G)
    (h0 : ∀ w : G, QuantumAffine.cHalf CartanDatum.slTwo q 1 • w = w)
    (hw : ∀ (μ : Fin 1 → ℤ) (v : Pair h),
      v ∈ weightSpace CartanDatum.slTwo ħ (Pair h) (fun i => (μ i : ℂ)) →
        e v ∈ QuantumAffine.weightSpace CartanDatum.slTwo q G μ) {w : G}
    (hv : QuantumAffine.IsHighestLWeightVector CartanDatum.slTwo q G
      (fun i => (((X - C a) * (X - C b) : ℂ[X]).roots.map fun z => 1 - C
        (Complex.exp (2 * Real.pi * Complex.I * z) / (q : ℂ) ^ CartanDatum.slTwo.d i) * X).prod)
      w) : ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo q) G := by
  intro hs
  have : FiniteDimensional ℂ (Pair h) :=
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 × Fin 2 → ℂ))
  have hfin : FiniteDimensional ℂ G := Module.Finite.equiv e
  have h1 : QuantumAffine.IsTypeOne CartanDatum.slTwo q G := by
    refine ⟨h0, eq_top_iff.2 fun w _ => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    have hle : (⨆ μ : Fin 1 → ℤ, weightSpace CartanDatum.slTwo ħ (Pair h) fun i => (μ i : ℂ)) ≤
        (⨆ μ, QuantumAffine.weightSpace CartanDatum.slTwo q G μ).comap e.toLinearMap :=
      iSup_le fun μ v hv => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem μ (hw μ v hv))
    exact hle (GTL.iSup_weightSpace_eq_top CartanDatum.slTwo ħ (Pair h) ▸ Submodule.mem_top)
  have hq2 : (q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I * ħ) := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hord : ¬ IsOfFinOrder q := by
    intro hf
    obtain ⟨m, hm, hqm⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    have h2 : Complex.exp (m * (Real.pi * Complex.I * ħ)) = 1 := by
      rw [Complex.exp_nat_mul, ← hq, ← Units.val_pow_eq_pow_val, hqm, Units.val_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    refine hħ (2 * k / m) ?_
    have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    push_cast
    rw [eq_div_iff hm0]
    refine mul_right_cancel₀ hpi ?_
    linear_combination hk
  -- the module would be a Kirillov-Reshetikhin module of dimension three
  set α : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * a)) (Complex.exp_ne_zero _) / q
    with hα
  have hKR : QuantumAffine.IsKirillovReshetikhin CartanDatum.slTwo q G 0 2 α := by
    refine ⟨hfin, h1, hs, w, ?_⟩
    convert hv using 2 with i
    have hq' : (QuantumAffine.qPow CartanDatum.slTwo q 0 : ℂˣ) = q := pow_one q
    have hα' : (α : ℂ) = Complex.exp (2 * Real.pi * Complex.I * a) / q := by
      rw [hα, Units.val_div_eq_div_val, Units.val_mk0]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * b) =
        Complex.exp (2 * Real.pi * Complex.I * a) * (q : ℂ) ^ 2 := by
      rw [hq2, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by rw [hb]; ring⟩
    have hd : CartanDatum.slTwo.d 0 = 1 := rfl
    rw [Subsingleton.elim i 0, if_pos rfl, QuantumAffine.krPolynomial, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C,
      roots_X_sub_C, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.prod_singleton, hq',
      hd, pow_one, hexp, Units.val_mul, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hα', mul_zero, pow_zero, mul_one,
      mul_one, div_mul_eq_mul_div]
  have hC : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hle := (QuantumAffine.finrank_weightSpace_le hord hC hKR).2.2 1 zero_le_one
  have hμ : (Pi.single 0 ((2 : ℕ) : ℤ) - CartanDatum.slTwo.toWeight 1 : Fin 1 → ℤ) = 0 := by
    decide
  rw [hμ] at hle
  have hge := two_le_finrank_weightSpace h
  have hmap : (weightSpace CartanDatum.slTwo ħ (Pair h) fun _ => 0).map e.toLinearMap ≤
      QuantumAffine.weightSpace CartanDatum.slTwo q G 0 := by
    rintro _ ⟨v, hv', rfl⟩
    exact hw 0 v (by simpa using hv')
  have hlt := Submodule.finrank_mono hmap
  rw [LinearEquiv.finrank_map_eq] at hlt
  have hone : ∏ m ∈ Finset.range (∑ j, (1 : Fin 1 → ℤ) j).toNat,
      Fintype.card (Fin 1) * (2 * m + 1) = 1 := by
    decide
  omega

/-- **The example `ħ = 1 + 0.3 i`.**  The module over the Yangian of `sl(2)` with the Drinfeld
polynomial `z (z - 0.3 i)` is simple and has the poles of all its currents in the strip
`0 ≤ Re z < 1`.  No module over the quantum loop algebra on the same space, with the same weights
and with the highest vector that the exponentiated roots ask for, is simple. -/
theorem exists_pair_not_isSimpleModule (hħ : ħ = 1 + 0.3 * Complex.I) (hb : b = 0.3 * Complex.I)
    {q : ℂˣ} (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) :
    ∃ (c : ℂ) (h : c * (b - 0) = ħ), IsSimpleModule (Yangian CartanDatum.slTwo ħ) (Pair h) ∧
      HasDrinfeldPolynomials CartanDatum.slTwo ħ (Pair h) (fun _ => (X - C 0) * (X - C b)) ∧
      (∀ i, xiPoles CartanDatum.slTwo ħ (Pair h) i ⊆ {z | 0 ≤ z.re ∧ z.re < 1} ∧
        ∀ s, xPoles CartanDatum.slTwo ħ (Pair h) s i ⊆ {z | 0 ≤ z.re ∧ z.re < 1}) ∧
      ∀ (G : Type) [AddCommGroup G] [Module ℂ G] [Module (QuantumAffine CartanDatum.slTwo q) G]
        [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) G] (e : Pair h ≃ₗ[ℂ] G) (w : G),
        (∀ w : G, QuantumAffine.cHalf CartanDatum.slTwo q 1 • w = w) →
        (∀ (μ : Fin 1 → ℤ) (v : Pair h),
          v ∈ weightSpace CartanDatum.slTwo ħ (Pair h) (fun i => (μ i : ℂ)) →
            e v ∈ QuantumAffine.weightSpace CartanDatum.slTwo q G μ) →
        QuantumAffine.IsHighestLWeightVector CartanDatum.slTwo q G
          (fun i => (((X - C 0) * (X - C b) : ℂ[X]).roots.map fun z => 1 - C
            (Complex.exp (2 * Real.pi * Complex.I * z) / (q : ℂ) ^ CartanDatum.slTwo.d i) *
              X).prod) w →
        ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo q) G := by
  have him : ħ.im = 0.3 := by simp [hħ]
  have hb0 : b ≠ 0 := hb ▸ mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hne : ∀ r : ℚ, ħ ≠ r := fun r h => by norm_num [h] at him
  have h : ħ / b * (b - 0) = ħ := by rw [sub_zero, div_mul_cancel₀ _ hb0]
  have hsub : ({0, b} : Set ℂ) ⊆ {z | 0 ≤ z.re ∧ z.re < 1} := by
    rintro z (rfl | rfl) <;> simp [hb]
  have h1 : 1 + ħ / b ≠ 0 := by
    rw [← div_self hb0, ← add_div]
    refine div_ne_zero (fun h => ?_) hb0
    simpa [hb, hħ] using congrArg Complex.re h
  have h2 : 1 - ħ / b ≠ 0 := by
    rw [← div_self hb0, ← sub_div, hb, hħ, sub_add_cancel_right]
    exact div_ne_zero (neg_ne_zero.2 one_ne_zero) (hb ▸ hb0)
  have hħ0 : ħ ≠ 0 := by exact_mod_cast hne 0
  exact ⟨ħ / b, h, isSimpleModule_pair h hb0.symm h1 h2,
    hasDrinfeldPolynomials_pair h hb0.symm hħ0 h1 h2, fun i =>
      ⟨(poles_pair_subset h i).1.trans hsub, fun s => ((poles_pair_subset h i).2 s).trans hsub⟩,
    fun G _ _ _ _ e w h0 hw hv => not_isSimpleModule hne hq (n := -1)
      (by rw [hb, hħ]; push_cast; ring) h e h0 hw hv⟩

/-- **The stronger claim, as we formalise it, fails in Lean for every `ħ` with real part not zero.**  Let `ħ` be not rational
with `Re ħ ≠ 0`, and take any strip of width one.  Some simple module of dimension four over the
Yangian of `sl(2)` has the poles of all its currents in the strip, and its image under every functor
with the properties of the functor of Gautam and Toledano Laredo is not simple. -/
theorem exists_isSimpleModule_not_isSimpleModule (hħ : ∀ r : ℚ, ħ ≠ r) (hre : ħ.re ≠ 0) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (β : ℝ) :
    let P : ObjectProperty (ModuleCat.{0} (Yangian CartanDatum.slTwo ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ∀ i,
        xiPoles CartanDatum.slTwo ħ M i ⊆ {z | β ≤ z.re ∧ z.re < β + 1} ∧
        ∀ s, xPoles CartanDatum.slTwo ħ M s i ⊆ {z | β ≤ z.re ∧ z.re < β + 1}
    ∃ M : P.FullSubcategory, Module.finrank ℂ M.obj = 4 ∧
      IsSimpleModule (Yangian CartanDatum.slTwo ħ) M.obj ∧
      ∀ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine CartanDatum.slTwo q))
        (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
        (∀ M (w : F.obj M), QuantumAffine.cHalf CartanDatum.slTwo q 1 • w = w) →
        (∀ (M : P.FullSubcategory) (μ : Fin 1 → ℤ) (v : M.obj),
          v ∈ weightSpace CartanDatum.slTwo ħ M.obj (fun i => (μ i : ℂ)) →
            e M v ∈ QuantumAffine.weightSpace CartanDatum.slTwo q (F.obj M) μ) →
        (∀ M : P.FullSubcategory, IsSimpleModule (Yangian CartanDatum.slTwo ħ) M.obj →
          ∀ D, HasDrinfeldPolynomials CartanDatum.slTwo ħ M.obj D →
            ∃ w : F.obj M, QuantumAffine.IsHighestLWeightVector CartanDatum.slTwo q (F.obj M)
              (fun i => ((D i).roots.map fun a => 1 - C
                (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ CartanDatum.slTwo.d i) *
                  X).prod) w) →
        ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo q) (F.obj M) := by
  intro P
  -- two poles in the strip that differ by `ħ + n` with `n ≠ 0`
  obtain ⟨a, n, hn, ha, hb⟩ : ∃ (a : ℝ) (n : ℤ), n ≠ 0 ∧ (β ≤ a ∧ a < β + 1) ∧
      (β ≤ a + ħ.re + n ∧ a + ħ.re + n < β + 1) := by
    by_cases h : ⌊ħ.re⌋ = 0
    · rw [Int.floor_eq_zero_iff, Set.mem_Ico] at h
      have h0 : 0 < ħ.re := lt_of_le_of_ne h.1 hre.symm
      refine ⟨β + 1 - ħ.re, -1, by decide, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast <;> linarith
    · refine ⟨β, -⌊ħ.re⌋, neg_ne_zero.2 h, ⟨le_rfl, by linarith⟩, ?_, ?_⟩ <;> push_cast
      · linarith [Int.floor_le ħ.re]
      · linarith [Int.lt_floor_add_one ħ.re]
  have hn0 : ∀ m : ℤ, ħ + m ≠ 0 := fun m h => hħ (-m) (by push_cast; linear_combination h)
  have hħ0 : ħ ≠ 0 := by simpa using hn0 0
  have hc : ħ / (ħ + n) * ((a + ħ + n : ℂ) - a) = ħ := by
    rw [add_assoc, add_sub_cancel_left, div_mul_cancel₀ _ (hn0 n)]
  have hab : (a : ℂ) ≠ a + ħ + n := fun h => hn0 n (by linear_combination -h)
  have h1 : 1 + ħ / (ħ + n) ≠ 0 := by
    rw [← div_self (hn0 n), ← add_div]
    refine div_ne_zero (fun h => hħ (-n / 2) ?_) (hn0 n)
    push_cast
    linear_combination h / 2
  have h2 : 1 - ħ / (ħ + n) ≠ 0 := by
    rw [← div_self (hn0 n), ← sub_div, add_sub_cancel_left]
    exact div_ne_zero (Int.cast_ne_zero.2 hn) (hn0 n)
  have hs := isSimpleModule_pair hc hab h1 h2
  have hsub : ({(a : ℂ), a + ħ + n} : Set ℂ) ⊆ {z | β ≤ z.re ∧ z.re < β + 1} := by
    rintro z (rfl | rfl)
    · simpa using ha
    · simpa using hb
  -- the category of modules has its own multiplication by complex numbers, the same one
  have key : ∀ (m : Module ℂ (Pair hc)) [IsScalarTower ℂ (Yangian CartanDatum.slTwo ħ) (Pair hc)],
      m = RepModule.instModule (rep hc) := fun m _ => Module.ext' _ _ fun r v =>
    (@algebraMap_smul ℂ _ (Yangian CartanDatum.slTwo ħ) _ _ (Pair hc) _ _ m _ r v).symm.trans
      (@algebraMap_smul ℂ _ (Yangian CartanDatum.slTwo ħ) _ _ (Pair hc) _ _
        (RepModule.instModule (rep hc)) _ r v)
  have hall : ∀ (m : Module ℂ (Pair hc)) [IsScalarTower ℂ (Yangian CartanDatum.slTwo ħ) (Pair hc)],
      (FiniteDimensional ℂ (Pair hc) ∧ ∀ i,
        xiPoles CartanDatum.slTwo ħ (Pair hc) i ⊆ {z | β ≤ z.re ∧ z.re < β + 1} ∧
        ∀ s, xPoles CartanDatum.slTwo ħ (Pair hc) s i ⊆ {z | β ≤ z.re ∧ z.re < β + 1}) ∧
      Module.finrank ℂ (Pair hc) = 4 ∧
      HasDrinfeldPolynomials CartanDatum.slTwo ħ (Pair hc)
        (fun _ => (X - C (a : ℂ)) * (X - C (a + ħ + n))) ∧
      ∀ (G : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo q)) (e : Pair hc ≃ₗ[ℂ] G),
        (∀ w : G, QuantumAffine.cHalf CartanDatum.slTwo q 1 • w = w) →
        (∀ (μ : Fin 1 → ℤ) (v : Pair hc),
          v ∈ weightSpace CartanDatum.slTwo ħ (Pair hc) (fun i => (μ i : ℂ)) →
            e v ∈ QuantumAffine.weightSpace CartanDatum.slTwo q G μ) →
        (∃ w : G, QuantumAffine.IsHighestLWeightVector CartanDatum.slTwo q G
          (fun i => (((X - C (a : ℂ)) * (X - C (a + ħ + n)) : ℂ[X]).roots.map fun z => 1 - C
            (Complex.exp (2 * Real.pi * Complex.I * z) / (q : ℂ) ^ CartanDatum.slTwo.d i) *
              X).prod) w) →
        ¬ IsSimpleModule (QuantumAffine CartanDatum.slTwo q) G := by
    intro m hm
    obtain rfl := key m
    exact ⟨⟨inferInstanceAs (FiniteDimensional ℂ (Fin 2 × Fin 2 → ℂ)), fun i =>
      ⟨(poles_pair_subset hc i).1.trans hsub, fun s => ((poles_pair_subset hc i).2 s).trans hsub⟩⟩,
      (Module.finrank_fintype_fun_eq_card ℂ).trans (by decide),
      hasDrinfeldPolynomials_pair hc hab hħ0 h1 h2,
      fun G e h0 hw ⟨w, hv⟩ => not_isSimpleModule hħ hq rfl hc e h0 hw hv⟩
  obtain ⟨hP, hfour, hD, hnot⟩ :=
    @hall (ModuleCat.moduleOfAlgebraModule (ModuleCat.of (Yangian CartanDatum.slTwo ħ) (Pair hc)))
      (ModuleCat.isScalarTower_of_algebra_moduleCat
        (ModuleCat.of (Yangian CartanDatum.slTwo ħ) (Pair hc)))
  let M : P.FullSubcategory := ⟨ModuleCat.of _ (Pair hc), hP⟩
  exact ⟨M, hfour, hs, fun F e h0 hw hF => hnot (F.obj M) (e M) (h0 M) (hw M) (hF M hs _ hD)⟩

/-- **The claim, as we formalise it here, fails in Lean.**  The functor of Gautam and Toledano Laredo on the Yangian modules
with poles in a strip, as we read it, cannot send all simple modules to simple ones: it is not true that, for every
semisimple Lie algebra, every `ħ` that is not rational and every strip of width one, there is a
linear, exact and faithful functor to the modules over the quantum loop algebra which is the
identity on vector spaces, has the weights asked for, sends simple modules to simple ones and
exponentiates the roots of Drinfeld polynomials. -/
theorem not_forall_exists_functor : ¬ ∀ (I : Type) [Fintype I] (C : CartanDatum I),
    C.IsFiniteType → ∀ ħ : ℂ, (∀ r : ℚ, ħ ≠ r) → ∀ q : ℂˣ,
    (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ) → ∀ b : ℝ,
    let P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ∀ i, xiPoles C ħ M i ⊆ {z | b ≤ z.re ∧ z.re < b + 1} ∧
        ∀ s, xPoles C ħ M s i ⊆ {z | b ≤ z.re ∧ z.re < b + 1}
    ∃ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine C q))
      (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
      (∀ (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj),
        F.map f (e M v) = e N (f.hom v)) ∧
      (∀ (M N : P.FullSubcategory) (f g : M ⟶ N) (r : ℂ),
        F.map (f + g) = F.map f + F.map g ∧ F.map (r • f) = r • F.map f) ∧
      (∀ (M : P.FullSubcategory) (w : F.obj M), QuantumAffine.cHalf C q 1 • w = w) ∧
      (∀ (M : P.FullSubcategory) (μ : I → ℤ) (v : M.obj),
        v ∈ weightSpace C ħ M.obj (fun i => (μ i : ℂ)) →
          e M v ∈ QuantumAffine.weightSpace C q (F.obj M) μ) ∧
      (∀ M : P.FullSubcategory, IsSimpleModule (Yangian C ħ) M.obj →
        IsSimpleModule (QuantumAffine C q) (F.obj M) ∧
        ∀ D, HasDrinfeldPolynomials C ħ M.obj D →
          ∃ w : F.obj M, QuantumAffine.IsHighestLWeightVector C q (F.obj M)
            (fun i => ((D i).roots.map fun a => 1 - Polynomial.C
              (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ C.d i) *
                Polynomial.X).prod) w) ∧
      F.Faithful ∧
      (∀ (L M N : P.FullSubcategory) (f : L ⟶ M) (g : M ⟶ N),
        (Function.Injective f.hom → Function.Injective (F.map f)) ∧
        (Function.Exact f.hom g.hom → Function.Exact (F.map f) (F.map g)) ∧
        (Function.Surjective g.hom → Function.Surjective (F.map g))) := by
  intro h
  have hre : (1 + Complex.I).re = 1 := by simp
  have hħ : ∀ r : ℚ, 1 + Complex.I ≠ r := fun r hr => by
    have := congrArg Complex.im hr
    simp at this
  let q : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (Real.pi * Complex.I * (1 + Complex.I)))
  obtain ⟨F, e, -, -, h0, hw, hs, -, -⟩ :=
    h (Fin 1) CartanDatum.slTwo (CartanDatum.isFiniteType_typeA 1) _ hħ q rfl 0
  obtain ⟨M, -, hM, hnot⟩ := exists_isSimpleModule_not_isSimpleModule hħ (by simp) q rfl 0
  exact hnot F e h0 hw (fun N hN => (hs N hN).2) (hs M hM).1

end Checks.YangianStripImage
