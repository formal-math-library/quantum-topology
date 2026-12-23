/-
Tests for the dual category O* and its prefundamental representations.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.Ascending
import Canon.Lemmas.FurtherNotions.DualCategoryO.Evaluation
import Canon.Lemmas.FurtherNotions.DualCategoryO.Lowest
import Canon.Lemmas.FurtherNotions.DualCategoryO.SlTwo
import Canon.FurtherNotions.DualCategoryO

/-!
# Tests for the dual category `O*`

* Every module that is the sum of its weight spaces has one graded dual up to isomorphism; it is
  the sum of its weight spaces, the one of weight `ω⁻¹` being the dual of `V_ω`.
* `V` lies in `O*` exactly if it is the sum of finite-dimensional weight spaces whose weights lie
  in finitely many cones `λ + ∑_i ℕ α_i`.
* `R^±_{i,a}` exists, is unique up to isomorphism, simple, and of lowest ℓ-weight `(1 - za)^{±1}`.
* For `sl(2)` the graded dual of the evaluation module `V(a)` is `V(q² a)` and no other `V(b)`, and
  `R^+_{1,a}` has the basis of the source.
* `R^+_{1,a}` is not in category `O`, and the module `L^+_{1,a}` of category `O` is not in `O*`.
-/

namespace FurtherNotions.DualCategoryOSanity

open QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

section general

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- Property. The graded dual exists. -/
theorem gradedDual_exists (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ ω : I → ℂˣ, Borel.weightSpace C q V ω) = ⊤) :
    ∃ D : ModuleCat.{0} (borel C q), IsGradedDual C q V D :=
  GradedDual.exists_isGradedDual hC hind hq V hV

/-- Property. It is unique up to isomorphism. -/
theorem gradedDual_unique {V D D' : ModuleCat.{0} (borel C q)} (hD : IsGradedDual C q V D)
    (hD' : IsGradedDual C q V D') : Nonempty (D ≃ₗ[borel C q] D') :=
  GradedDual.nonempty_equiv_of_isGradedDual hC hind hq hD hD'

omit hC hind hq in
/-- Property. It is the sum of its weight spaces, which are the duals of those of `V` with the
inverse weights. -/
theorem gradedDual_weightSpace {V D : ModuleCat.{0} (borel C q)} (hD : IsGradedDual C q V D) :
    (⨆ ω : I → ℂˣ, Borel.weightSpace C q D ω) = ⊤ ∧ ∀ ω : I → ℂˣ,
      Nonempty (Borel.weightSpace C q D ω⁻¹ ≃ₗ[ℂ] Module.Dual ℂ (Borel.weightSpace C q V ω)) :=
  ⟨GradedDual.iSup_weightSpace_eq_top hD, GradedDual.nonempty_weightSpace_equiv hD⟩

/-- Property. `O*` in terms of the weight spaces of `V`. -/
theorem isCategoryODual_iff (V : ModuleCat.{0} (borel C q)) :
    IsCategoryODual C q V ↔ (⨆ ω : I → ℂˣ, Borel.weightSpace C q V ω) = ⊤ ∧
      (∀ ω : I → ℂˣ, Module.Finite ℂ (Borel.weightSpace C q V ω)) ∧
        ∃ S : Finset (I → ℂˣ), ∀ ω : I → ℂˣ, Borel.weightSpace C q V ω ≠ ⊥ →
          ∃ bot ∈ S, ∃ n : I → ℕ,
            ω = bot * ∏ i, Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i := by
  refine ⟨fun ⟨D, hD, hO⟩ => ⟨hD.1, (GradedDual.isCategoryO_iff hD).1 hO⟩, fun ⟨htop, h⟩ => ?_⟩
  obtain ⟨D, hD⟩ := GradedDual.exists_isGradedDual hC hind hq V htop
  exact ⟨D, hD, (GradedDual.isCategoryO_iff hD).2 h⟩

/-- Property. `R^±_{i,a}` exists and is unique up to isomorphism. -/
theorem prefundamental_unique (i : I) (a : ℂˣ) (s : ℤˣ) :
    (∃ V, IsDualPrefundamental C q i a s V) ∧
      ∀ V V', IsDualPrefundamental C q i a s V → IsDualPrefundamental C q i a s V' →
        Nonempty (V ≃ₗ[borel C q] V') :=
  ⟨GradedDual.exists_isDualPrefundamental hC hind hq i a s,
    fun _ _ => GradedDual.nonempty_equiv_of_isDualPrefundamental hC hind hq⟩

/-- Value. `R^±_{i,a}` is simple of lowest ℓ-weight `(1 - za)^{±1}`. -/
theorem prefundamental_lowest {i : I} {a : ℂˣ} {s : ℤˣ} {V : ModuleCat.{0} (borel C q)}
    (hV : IsDualPrefundamental C q i a s V) :
    IsSimpleModule (borel C q) V ∧ ∃ v : V, v ≠ 0 ∧ Borel.weightSpace C q V 1 = ℂ ∙ v ∧
      ∀ (j : I) (m : ℕ), ∃ h : toLoop C q (phi C q 1 j m) ∈ borel C q, (⟨_, h⟩ : borel C q) • v =
        PowerSeries.coeff m (Borel.prefundamentalLWeight i a s j) • v := by
  refine ⟨?_, GradedDual.exists_lowestVector hC hind hq hV⟩
  obtain ⟨-, D, hD, hs, -⟩ := hV
  exact GradedDual.isSimpleModule_of_isGradedDual hC hind hq hD

end general

open Evaluation in
/-- Value. For `sl(2)` the graded dual of the evaluation module `V(a)` is `V(q² a)`. -/
theorem evaluation_gradedDual (q : ℂˣ) (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    IsGradedDual slTwo q (evalBorelModule hq a) (evalBorelModule hq (q ^ 2 * a)) := by
  obtain ⟨φ, hinj, hsurj, hφ⟩ := exists_pairing hq a (q ^ 2 * a)
  refine ⟨(GarsideBaxter.Baxter.isCategoryO_restrict _).1, φ, hinj,
    fun l => iff_of_true (hsurj l) (finite_weights hq a l), fun u v => ?_⟩
  obtain ⟨w, rfl⟩ := (coord hq (q ^ 2 * a)).surjective u
  obtain ⟨x, rfl⟩ := (coord hq a).surjective v
  refine ⟨fun s i => ?_, fun i => ?_, fun l j hp => ?_⟩
  · rw [Fin.eq_zero i, k_smul_coord, k_smul_coord, hφ, hφ]
    obtain rfl | rfl := Int.units_eq_one_or s
    · simp
      field_simp
    · simp
      field_simp
  · rw [Fin.eq_zero i, k_smul_coord, e_smul_coord, e_smul_coord, hφ, hφ]
    simp
    field_simp
  · have h : toLoop slTwo q (eZero slTwo q l j) ∈ borel slTwo q :=
      Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hp, rfl⟩))
    change φ ((⟨_, h⟩ : borel slTwo q) • _) _ =
      -φ _ ((⟨_, h⟩ : borel slTwo q) • Borel.kZero slTwo q (-1) • _)
    rw [kZero_neg_one, k_smul_coord, eZero_smul_coord _ _ hp, eZero_smul_coord _ _ hp, hφ, hφ]
    simp
    field_simp

open Evaluation in
/-- Non-example. No other evaluation module is a graded dual of `V(a)`. -/
theorem evaluation_not_gradedDual (q : ℂˣ) (hq : ¬ IsOfFinOrder q) {a b : ℂˣ}
    (hb : b ≠ q ^ 2 * a) :
    ¬ IsGradedDual slTwo q (evalBorelModule hq a) (evalBorelModule hq b) := by
  rintro ⟨-, φ, hφ, -, hact⟩
  have h0 : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q :=
    Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))
  have key := eq_of_pairing hq hφ (c := -(q : ℂ)) (d := -(a : ℂ)) (fun u v => (hact u v).1 1 0)
    (fun u => ((hact u _).2.1 0).trans (by rw [k_smul_lower, smul_comm, e_smul_lower]; simp)) h0
    (fun u => ((hact u _).2.2 [] 0 isHighestRootPath_nil).trans (by
      change -φ u ((⟨_, h0⟩ : borel slTwo q) • Borel.kZero slTwo q (-1) • _) = _
      rw [kZero_neg_one, k_smul_upper, smul_comm, eZero_smul_upper]
      simp only [smul_smul, map_smul, Units.val_one, zpow_one, smul_eq_mul]
      field_simp))
  refine hb (Units.ext ?_)
  rw [mul_inv_eq_iff_eq_mul₀ q.ne_zero] at key
  rw [key]
  push_cast
  ring

/-- Example. For `sl(2)` the module `R^+_{1,a}` has a basis `v_j`, `j ≥ 0`, with
`k v_j = q^{2j} v_j`, `x^+_{1,0} v_j = q^{2j} v_{j+1}` and `φ^+_1(z) v_j = q^{2j} (1 - za) v_j`. -/
theorem slTwo_prefundamental (q : ℂˣ) (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    ∃ (V : ModuleCat.{0} (borel slTwo q)) (v : Module.Basis ℕ ℂ V),
      IsDualPrefundamental slTwo q 0 a 1 V ∧ ∀ j,
        Borel.k slTwo q 1 0 • v j = (q : ℂ) ^ (2 * j) • v j ∧
        Borel.e slTwo q 0 • v j = (q : ℂ) ^ (2 * j) • v (j + 1) ∧
        ∀ m : ℕ, ∃ h : toLoop slTwo q (phi slTwo q 1 0 m) ∈ borel slTwo q,
          (⟨_, h⟩ : borel slTwo q) • v j = ((q : ℂ) ^ (2 * j) *
            PowerSeries.coeff m (1 - PowerSeries.C (a : ℂ) * PowerSeries.X)) • v j := by
  obtain ⟨V, hV⟩ := GradedDual.exists_isDualPrefundamental (CartanDatum.isFiniteType_typeA 1)
    GarsideBaxter.SlTwo.slTwo_isIndecomposable hq 0 a 1
  obtain ⟨v, hv⟩ := GradedDual.exists_ascending_basis hq hV
  refine ⟨V, v, hV, fun j => ⟨?_, (hv j).2.1, (hv j).2.2⟩⟩
  rw [(hv j).1]
  norm_cast

/-- Non-example. The module `R^+_{1,a}` of `O*` is not in category `O`. -/
theorem prefundamental_not_isCategoryO {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {a : ℂˣ}
    {V : ModuleCat.{0} (borel slTwo q)} (hV : IsDualPrefundamental slTwo q 0 a 1 V) :
    ¬ Borel.IsCategoryO slTwo q V := by
  obtain ⟨v, hv⟩ := GradedDual.exists_ascending_basis hq hV
  exact Ascending.not_isCategoryO hq (v := v) fun j => by
    rw [(hv j).1]
    norm_cast

/-- Non-example. The module `L^+_{1,a}` of category `O` is not in `O*`. -/
theorem prefundamental_not_isCategoryODual {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    ¬ IsCategoryODual slTwo q (RepModule.cat (GarsideBaxter.SlTwo.prefundamentalRep hq a)) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  intro h
  obtain ⟨-, -, S, hS⟩ :=
    (isCategoryODual_iff slTwo q hC GarsideBaxter.SlTwo.slTwo_isIndecomposable hq _).1 h
  obtain ⟨N, hN⟩ := Ascending.exists_forall_ne (q := q⁻¹) (by rwa [isOfFinOrder_inv_iff]) S
  set t := RepModule.toCat (GarsideBaxter.SlTwo.prefundamentalRep hq a)
  have hmem : t (Finsupp.single N 1) ∈ Borel.weightSpace slTwo q
      (RepModule.cat (GarsideBaxter.SlTwo.prefundamentalRep hq a)) fun _ => q⁻¹ ^ (2 * N) :=
    GarsideBaxter.Borel.mem_weightSpace_iff.2 fun i => by
      rw [RepModule.smul_toCat, GarsideBaxter.SlTwo.prefundamentalRep_k, ← map_smul]
      refine congrArg t (Finsupp.ext fun j => ?_)
      rw [GarsideBaxter.SlTwo.familyOp_k_apply, FurtherTheory.SlTwoNode.qPow_eq, Finsupp.smul_apply]
      obtain rfl | hj := eq_or_ne j N
      · simp [zpow_neg, zpow_mul, pow_mul]
      · simp [Finsupp.single_eq_of_ne hj]
  obtain ⟨bot, hbot, n, hn⟩ := hS _ ((Submodule.ne_bot_iff _).2 ⟨_, hmem, by simp⟩)
  refine hN (N + n 0) (Nat.le_add_right _ _) bot hbot ?_
  have h := congrFun hn 0
  simp only [Pi.mul_apply, Fin.prod_univ_one, Pi.pow_apply, Ascending.simpleRoot_value] at h
  rw [← mul_inv_eq_iff_eq_mul] at h
  rw [← h, mul_add, pow_add, pow_mul q⁻¹ 2 (n 0), inv_pow q 2, inv_pow (q ^ 2)]

end FurtherNotions.DualCategoryOSanity
