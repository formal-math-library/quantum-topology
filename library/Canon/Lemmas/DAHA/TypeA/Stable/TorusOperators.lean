/-
The words of a torus knot on stable symmetric families.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.StableOperators
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.TorusWord

/-!
# Torus words on stable families

A word in `τ₊`, `τ₋` with first column `(m, k)` carries `f(X)`, for a stable symmetric family `f`
of degree `D`, to an operator on symmetric families that, up to `v^(n k D)` and a scalar free of
`n`, is stable: on symmetric arguments the `h_l` are symmetrisations of powers of `X_1`, and these
go to words in multiplication by `X_1` and the shift operator.

## Main definitions

* `DAHA.TypeA.degreeProj`: the projection to the part of a degree.

## Main results

* `DAHA.TypeA.exists_stable_wordAction`: words in `X_1` and the shift on stable families.
* `DAHA.TypeA.exists_stable_torusOperator`: the torus operators.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-! ### Degrees -/

/-- The projection to the part of total degree `d`. -/
def degreeProj (d : ℤ) : Laurent K n →ₗ[K] Laurent K n :=
  (AddMonoidAlgebra.basis (Exponent n) K).constr K fun a => if ∑ j, a j = d then mon a else 0

/-- The projection on a part of total degree. -/
theorem degreeProj_of_mem {d e : ℤ} {f : Laurent K n} (hf : f ∈ degreePart K n e) :
    degreeProj d f = if e = d then f else 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    rw [degreeProj, show (mon a : Laurent K n) = AddMonoidAlgebra.basis (Exponent n) K a by
      simp [mon], Module.Basis.constr_basis, ha, AddMonoidAlgebra.basis_apply]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx, smul_ite, smul_zero]

/-- Degrees add under products. -/
theorem mul_mem_degreePart {d e : ℤ} {f g : Laurent K n} (hf : f ∈ degreePart K n d)
    (hg : g ∈ degreePart K n e) : f * g ∈ degreePart K n (d + e) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Set.mem_ofPred_eq] at ha
    exact ha ▸ mon_mul_mem_degreePart a hg
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The constants have degree zero. -/
theorem algebraMap_mem_degreePart (c : K) :
    algebraMap K (Laurent K n) c ∈ degreePart K n 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← mon_zero]
  exact Submodule.smul_mem _ c (mon_mem_degreePart (by simp))

/-- A variable has degree one. -/
theorem laurentVar_mem_degreePart (a : ℕ) : laurentVar K n a ∈ degreePart K n 1 :=
  mon_mem_degreePart (by simp [eps])

/-- The coefficient `h_l` has degree `l`. -/
theorem familySeries_mem_degreePart (v : Kˣ) (l n : ℕ) :
    familySeries (K := K) v l n ∈ degreePart K n l := by
  let good : (Laurent K n)⟦X⟧ → Prop := fun F => ∀ r : ℕ, coeff r F ∈ degreePart K n r
  have hone : good 1 := fun r => by
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa [Algebra.algebraMap_eq_smul_one] using algebraMap_mem_degreePart (1 : K)
    · exact zero_mem _
  have hmul : ∀ F G, good F → good G → good (F * G) := fun F G hF hG r => by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp, Nat.cast_add]
    exact mul_mem_degreePart (hF _) (hG _)
  have hratio : ∀ j : Fin (n + 1),
      good (ratioSeries (algebraMap K _ ((v : K) ^ 2)) (mon (eps j))) := fun j => by
    refine hmul _ _ (fun r => ?_) fun r => ?_
    · rcases r with _ | r
      · simpa [Algebra.algebraMap_eq_smul_one] using algebraMap_mem_degreePart (1 : K)
      · rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero r), zero_sub, coeff_C_mul, coeff_X]
        refine neg_mem ?_
        split_ifs with h
        · rw [mul_one, h, ← zero_add ((1 : ℕ) : ℤ)]
          exact mul_mem_degreePart (algebraMap_mem_degreePart _)
            (by simpa using mon_mem_degreePart (K := K) (show ∑ i, eps j i = 1 by simp [eps]))
        · simp
    · rw [coeff_geomSeries]
      induction r with
      | zero => simpa [Algebra.algebraMap_eq_smul_one] using algebraMap_mem_degreePart (1 : K)
      | succ r ih =>
        rw [pow_succ, Nat.cast_succ]
        exact mul_mem_degreePart ih (mon_mem_degreePart (by simp [eps]))
  exact Finset.prod_induction _ good hmul hone (fun j _ => hratio j) l

variable {A : Subring K} {q v c : Kˣ}

/-! ### Symmetric arguments -/

/-- A symmetric Laurent polynomial is fixed up to `v` by the generators. -/
theorem demazureLusztig_of_symmetric (v : Kˣ) {g : Laurent K n}
    (hg : ∀ i : Fin n, simpleSwap i g = g) (i : Fin n) :
    demazureLusztig v i g = (v : K) • g := by
  conv_lhs => rw [← mul_one g, demazureLusztig_mul v i (hg i), demazureLusztig_apply_one]
  rw [mul_smul_comm, mul_one]

/-- The action of a word on `f(X)` at an argument, as a linear map of `f`. -/
def wordAction (q v c : Kˣ) (g : FreeGroup (Fin 2)) (w : Laurent K n) :
    Laurent K n →ₗ[K] Laurent K n :=
  LinearMap.applyₗ w ∘ₗ (scaledRep n q 1 v).toLinearMap ∘ₗ
    (scalarTauWord n q 1 v c g).toLinearMap ∘ₗ
      (scaledOfLaurent (K := K) (n := n) (q := q) (e := 1) (v := v)).toLinearMap

/-- At a symmetric argument the action commutes with the generators. -/
theorem wordAction_demazureLusztig (g : FreeGroup (Fin 2)) {w : Laurent K n}
    (hw : ∀ i : Fin n, simpleSwap i w = w) (i : Fin n) (f : Laurent K n) :
    demazureLusztig v i (wordAction q v c g w f) =
      wordAction q v c g w (demazureLusztig v i f) := by
  have hT : ∀ h, scaledRep n q 1 v (tUnit i : (ScaledAlgebra n q 1 v)ˣ) h = demazureLusztig v i h :=
    fun h => (LinearMap.congr_fun
      (congrArg Units.val ((polynomialRep_units n q 1 v).2.2 i)) h).trans (heckeUnit_apply v i.2 h)
  have h := congrArg (fun a => scaledRep n q 1 v (scalarTauWord n q 1 v c g a) w)
    (tUnit_mul_ofLaurent (n := n) (q := q) (e := 1) (v := v) i f)
  simp only [map_mul, map_add, map_smul, scalarTauWord_tUnit, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, hT, demazureLusztig_of_symmetric v hw] at h
  refine h.trans ?_
  conv_rhs => rw [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_add, map_smul, map_smul, AlgEquiv.toLinearMap_apply]
  rfl

/-- At a symmetric argument the action commutes with the symmetrisation. -/
theorem wordAction_symmetrizeFrom (g : FreeGroup (Fin 2)) {w : Laurent K n}
    (hw : ∀ i : Fin n, simpleSwap i w = w) (f : Laurent K n) :
    symmetrizeFrom v 0 n (wordAction q v c g w f) =
      wordAction q v c g w (symmetrizeFrom v 0 n f) := by
  have hdown : ∀ k, k ≤ n → ∀ f,
      (Words.down (fun j => heckeUnit (n := n) v (0 + j)) k).val (wordAction q v c g w f) =
        wordAction q v c g w ((Words.down (fun j => heckeUnit (n := n) v (0 + j)) k).val f) :=
      fun k => by
    induction k with
    | zero => intro _ f; simp [Words.down]
    | succ k ih =>
      intro hk f
      simp only [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega),
        heckeUnit_apply v (by omega : 0 + k < n), wordAction_demazureLusztig g hw]
  simp only [symmetrizeFrom, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hdown k (by rw [Finset.mem_range] at hk; omega)]

/-! ### Words in `X_1` and the shift -/

variable (ht : (v : K) ^ 2 ∈ A) (hq : ((q⁻¹ : Kˣ) : K) ∈ A)

include ht hq in
/-- **Words in `X_1` and `π (T_1 ⋯ T_n)⁻¹` on stable families.** -/
theorem exists_stable_wordAction (w : List Bool) {ψ : Family K}
    (hψ : ψ ∈ stableFamilies A v 1) :
    ∃ ψ' ∈ stableFamilies A v 1, ∀ n,
      ((v ^ (n * w.count false) : Kˣ) : K) • scaledRep n q 1 v
          (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
            ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) w) (ψ n) =
          ψ' n ∧
        ∀ e, ψ n ∈ degreePart K n e → ψ' n ∈ degreePart K n (w.count true + e) := by
  induction w with
  | nil => exact ⟨ψ, hψ, fun n => ⟨by simp [letterProd], fun e he => by simpa using he⟩⟩
  | cons l w ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    have hcons : ∀ n, ∀ f : Laurent K n, scaledRep n q 1 v
        (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) (l :: w)) f =
      scaledRep n q 1 v (if l then ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) else
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v))
        (scaledRep n q 1 v (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) w) f) :=
      fun n f => by
        rw [letterProd, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
        rfl
    cases l with
    | true =>
      refine ⟨familyVar K 0 * φ, mul_mem (familyVar_mem A v one_pos) hφ, fun n => ⟨?_, ?_⟩⟩
      · rw [hcons, if_pos rfl, ← LinearMap.map_smul, List.count_cons_of_ne (by decide), (h n).1]
        refine (LinearMap.congr_fun (congrArg Units.val (polynomialRep_units n q 1 v).1) _).trans ?_
        rw [monUnit_apply, ← laurentVar_val]
        rfl
      · intro e he
        rw [List.count_cons_self, Nat.cast_succ, add_right_comm, add_comm (_ + e)]
        exact mul_mem_degreePart (laurentVar_mem_degreePart 0) ((h n).2 e he)
    | false =>
      obtain ⟨φ', hφ', h'⟩ := exists_stableShiftOp (p := 0) ht hq hφ
      have hB : ∀ n, ∀ f : Laurent K n, scaledRep n q 1 v
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) f =
          scaledShift q 1 (((Words.up (heckeUnit (n := n) v) n)⁻¹).val f) := fun n f => by
        obtain ⟨-, hup, hut⟩ := polynomialRep_units n q 1 v
        have h : Units.map ((scaledRep n q 1 v) : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
            (piUnit * (Words.up tUnit n)⁻¹) =
              shiftUnit q 1 * (Words.up (heckeUnit (n := n) v) n)⁻¹ := by
          rw [map_mul, map_inv, Words.map_up, hup]
          exact congrArg (fun g => shiftUnit q 1 * (Words.up g n)⁻¹) (funext hut)
        exact LinearMap.congr_fun (congrArg Units.val h) f
      have hop : ∀ n, φ' n = ((v ^ n : Kˣ) : K) • scaledShift q 1
          (((Words.up (heckeUnit (n := n) v) n)⁻¹).val (φ n)) := fun n => by
        rw [h' n n.zero_le, stableShiftOp_apply, Nat.sub_zero]
        simp only [Nat.zero_add]
      refine ⟨φ', hφ', fun n => ⟨?_, ?_⟩⟩
      · rw [hcons, if_neg (by decide), hB, List.count_cons_self, Nat.mul_succ, pow_add,
          Units.val_mul, mul_comm, mul_smul, ← map_smul (scaledShift q 1),
          ← map_smul ((Words.up (heckeUnit (n := n) v) n)⁻¹).val, (h n).1, hop]
      · intro e he
        rw [hop, List.count_cons_of_ne (by decide)]
        exact Submodule.smul_mem _ _ (shift_mem_degreePart q 1
          (upInv_mem_degreePart v le_rfl ((h n).2 e he)))

include ht hq in
/-- **The torus operators**: a word with first column `(m, k)` on a stable symmetric family of
degree `D` at stable symmetric arguments. -/
theorem exists_stable_torusOperator {m k : ℕ} (hm : 0 < m) (hco : m.Coprime k)
    (hcq : c * c = q) :
    ∃ (g : FreeGroup (Fin 2)) (σ : ℤ), (modularImage g).1 0 0 = m ∧ (modularImage g).1 1 0 = k ∧
      ∀ (D : ℕ) (F : Family K), F ∈ stableFamilies A v 0 → (∀ n, F n ∈ degreePart K n D) →
        ∀ G ∈ stableFamilies A v 0, ∃ G' ∈ stableFamilies A v 0, ∀ n,
          ((v ^ (n * k * D) : Kˣ) : K) • scaledRep n q 1 v
              (scalarTauWord n q 1 v c g (scaledOfLaurent (F n))) (G n) =
            ((c ^ (σ * D) : Kˣ) : K) • G' n ∧
          ∀ e, G n ∈ degreePart K n e → G' n ∈ degreePart K n ((m * D : ℕ) + e) := by
  obtain ⟨g, w, hgm, hgk, hwt, hwf, hgx⟩ := exists_word_letterProd m k hm hco
  set σ : ℤ := 2 * (pairCount (w ++ [true]) : ℤ) - m * k - 2 * k
  refine ⟨g, σ, hgm, hgk, fun D F hF hFD => ?_⟩
  -- the element carried by the word
  have hX : ∀ n, scalarTauWord n q 1 v c g ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
      ((c ^ σ : Kˣ) : K) • (((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) *
        letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
          ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) w) := fun n => by
    rw [hgx n q 1 v c, letterProd_append_true, smul_smul, hwf, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, one_mul, ← hcq]
    congr 2
    rw [inv_pow, ← pow_two, ← pow_mul, ← zpow_natCast c (2 * k), ← zpow_neg, ← zpow_add]
    congr 1
  -- one further power of the first variable
  have hstep : ∀ (n l : ℕ) (G φ χ : Laurent K n),
      ((v ^ (n * k * l) : Kˣ) : K) • scaledRep n q 1 v
          (scalarTauWord n q 1 v c g (scaledOfLaurent (laurentVar K n 0 ^ l))) G =
        ((c ^ (σ * l) : Kˣ) : K) • φ →
      ((v ^ (n * w.count false) : Kˣ) : K) • scaledRep n q 1 v
          (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
            ((piUnit * (Words.up tUnit n)⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) w) φ = χ →
      ((v ^ (n * k * (l + 1)) : Kˣ) : K) • scaledRep n q 1 v
          (scalarTauWord n q 1 v c g (scaledOfLaurent (laurentVar K n 0 ^ (l + 1)))) G =
        ((c ^ (σ * (l + 1 : ℕ)) : Kˣ) : K) • (laurentVar K n 0 * χ) := by
    intro n l G φ χ h h'
    have hx : scaledOfLaurent (laurentVar K n 0) =
        ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
      rw [← Fin.val_zero (n + 1), laurentVar_val, ofLaurent_mon_eps, x, Fin.val_zero,
        Words.lift_zero]
    have hmul : scaledRep n q 1 v ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) χ =
        laurentVar K n 0 * χ := by
      refine (LinearMap.congr_fun (congrArg Units.val (polynomialRep_units n q 1 v).1) _).trans ?_
      rw [monUnit_apply, ← laurentVar_val]
      rfl
    rw [hwf] at h'
    rw [pow_succ', map_mul, map_mul, map_mul, Module.End.mul_apply, hx, hX, map_smul,
      LinearMap.smul_apply, map_mul, Module.End.mul_apply, Nat.mul_succ, pow_add, Units.val_mul,
      mul_comm ((v ^ (n * k * l) : Kˣ) : K), mul_smul, smul_comm _ ((c ^ σ : Kˣ) : K),
      smul_comm _ ((c ^ σ : Kˣ) : K),
      ← map_smul (scaledRep n q 1 v ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)),
      ← map_smul (scaledRep n q 1 v ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)),
      ← map_smul (scaledRep n q 1 v (letterProd _ _ w)), h,
      map_smul (scaledRep n q 1 v (letterProd _ _ w)), smul_comm ((v ^ (n * k) : Kˣ) : K),
      h', map_smul,
      hmul, smul_smul, ← Units.val_mul, ← zpow_add,
      show σ + σ * l = σ * (l + 1 : ℕ) by push_cast; ring]
  -- the powers of the first variable
  have hpow : ∀ (l : ℕ) (G : Family K), G ∈ stableFamilies A v 1 →
      ∃ φ ∈ stableFamilies A v 1, ∀ n,
        ((v ^ (n * k * l) : Kˣ) : K) • scaledRep n q 1 v
            (scalarTauWord n q 1 v c g (scaledOfLaurent (laurentVar K n 0 ^ l))) (G n) =
          ((c ^ (σ * l) : Kˣ) : K) • φ n ∧
        (∀ e, G n ∈ degreePart K n e → φ n ∈ degreePart K n ((m * l : ℕ) + e)) := by
    intro l
    induction l with
    | zero =>
      exact fun G hG => ⟨G, hG, fun n => ⟨by simp, fun e he => by simpa using he⟩⟩
    | succ l ih =>
      intro G hG
      obtain ⟨φ, hφ, h⟩ := ih G hG
      obtain ⟨χ, hχ, h'⟩ := exists_stable_wordAction ht hq w hφ
      refine ⟨familyVar K 0 * χ, mul_mem (familyVar_mem A v one_pos) hχ, fun n =>
        ⟨hstep n l _ _ _ (h n).1 (h' n).1, fun e he => ?_⟩⟩
      convert mul_mem_degreePart (laurentVar_mem_degreePart (K := K) (n := n) 0)
        ((h' n).2 _ ((h n).2 e he)) using 2
      · push_cast [← hwt]; ring
      · rfl
  -- the predicate of a homogeneous part
  let good : ℕ → Family K → Prop := fun d P => ∀ G ∈ stableFamilies A v 0,
    ∃ G' ∈ stableFamilies A v 0, ∀ n,
      ((v ^ (n * k * d) : Kˣ) : K) • scaledRep n q 1 v
          (scalarTauWord n q 1 v c g (scaledOfLaurent (P n))) (G n) =
        ((c ^ (σ * d) : Kˣ) : K) • G' n ∧
      ∀ e, G n ∈ degreePart K n e → G' n ∈ degreePart K n ((m * d : ℕ) + e)
  let part : ℕ → AddSubgroup (Family K) := fun d =>
    { carrier := {P | (∀ n, P n ∈ degreePart K n d) ∧ good d P}
      zero_mem' := ⟨fun _ => zero_mem _, fun G _ => ⟨0, zero_mem _, fun n =>
        ⟨by simp, fun e _ => zero_mem _⟩⟩⟩
      add_mem' := fun {P Q} hP hQ => ⟨fun n => add_mem (hP.1 n) (hQ.1 n), fun G hG => by
        obtain ⟨φ, hφ, h⟩ := hP.2 G hG
        obtain ⟨φ', hφ', h'⟩ := hQ.2 G hG
        exact ⟨φ + φ', add_mem hφ hφ', fun n => ⟨by
          rw [Pi.add_apply, map_add, map_add, map_add, LinearMap.add_apply, smul_add, (h n).1,
            (h' n).1, ← smul_add]
          rfl, fun e he => add_mem ((h n).2 e he) ((h' n).2 e he)⟩⟩⟩
      neg_mem' := fun {P} hP => ⟨fun n => neg_mem (hP.1 n), fun G hG => by
        obtain ⟨φ, hφ, h⟩ := hP.2 G hG
        exact ⟨-φ, neg_mem hφ, fun n => ⟨by
          rw [Pi.neg_apply, map_neg, map_neg, map_neg, LinearMap.neg_apply, smul_neg, (h n).1,
            ← smul_neg]
          rfl, fun e he => neg_mem ((h n).2 e he)⟩⟩⟩ }
  have hpartmul : ∀ d d' P Q, P ∈ part d → Q ∈ part d' → P * Q ∈ part (d + d') := by
    intro d d' P Q hP hQ
    refine ⟨fun n => ?_, fun G hG => ?_⟩
    · rw [Nat.cast_add]
      exact mul_mem_degreePart (hP.1 n) (hQ.1 n)
    obtain ⟨φ, hφ, h⟩ := hQ.2 G hG
    obtain ⟨φ', hφ', h'⟩ := hP.2 φ hφ
    refine ⟨φ', hφ', fun n => ⟨?_, fun e he => ?_⟩⟩
    · rw [Pi.mul_apply, map_mul, map_mul, map_mul, Module.End.mul_apply, mul_add, pow_add,
        Units.val_mul, mul_smul, ← map_smul, (h n).1, map_smul, smul_comm, (h' n).1, smul_smul,
        ← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring_nf
    · convert (h' n).2 _ ((h n).2 e he) using 2
      push_cast
      ring
  have hconst : ∀ a ∈ A, familyConst a ∈ part 0 := fun a ha => by
    refine ⟨fun n => by simpa [familyConst_apply] using algebraMap_mem_degreePart (n := n) a,
      fun G hG => ⟨familyConst a * G, mul_mem (familyConst_mem v 0 ha) hG, fun n =>
        ⟨?_, fun e he => ?_⟩⟩⟩
    · rw [familyConst_apply, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
        Module.algebraMap_end_apply]
      simp [familyConst_apply, Algebra.smul_def]
    · simpa [familyConst_apply] using mul_mem_degreePart (algebraMap_mem_degreePart a) he
  have hseries : ∀ l, familySeries v l ∈ part l := by
    intro l
    refine ⟨fun n => familySeries_mem_degreePart v l n, ?_⟩
    rcases l with _ | l
    · have h1 : familySeries v 0 = familyConst (1 : K) := by
        funext n
        show coeff 0 (symmetricSeries n v) = algebraMap K _ 1
        simp [coeff_zero_eq_constantCoeff, symmetricSeries, map_prod, ratioSeries, geomSeries,
          AddMonoidAlgebra.one_def]
      rw [h1]
      exact (hconst 1 (one_mem A)).2
    intro G hG
    obtain ⟨φ, hφ, h⟩ := hpow l G (stableFamilies_mono le_rfl v zero_le_one hG)
    obtain ⟨χ, hχ, h'⟩ := exists_stable_wordAction ht hq w hφ
    obtain ⟨G', hG', h''⟩ := exists_symmetrizeFrom ht (p := 0) hχ
    refine ⟨G', hG', fun n => ?_⟩
    have hsym : ∀ i : Fin n, simpleSwap i (G n) = G n := fun i =>
      simpleSwap_of_mem_stableFamilies hG i i.1.zero_le
    have hkey := hstep n l _ _ _ (h n).1 (h' n).1
    refine ⟨?_, fun e he => ?_⟩
    · have h1 : familySeries v (l + 1) n = symmetrizeFrom v 0 n (laurentVar K n 0 ^ (l + 1)) := by
        rw [symmetrizeFrom_laurentVar_pow v n.zero_le, Finset.prod_range_zero, mul_one]
        rfl
      show ((v ^ (n * k * (l + 1)) : Kˣ) : K) • wordAction q v c g (G n) _ = _
      rw [h1, ← wordAction_symmetrizeFrom g hsym, ← map_smul, h'' n n.zero_le]
      exact (congrArg (symmetrizeFrom v 0 n) hkey).trans (map_smul _ _ _)
    · rw [h'' n n.zero_le]
      refine symmetrizeFrom_mem_degreePart v ?_
      convert mul_mem_degreePart (laurentVar_mem_degreePart (K := K) (n := n) 0)
        ((h' n).2 _ ((h n).2 e he)) using 2
      · push_cast [← hwt]; ring
  -- the projection of a stable family
  have hproj : ∀ F ∈ stableFamilies A v 0, F ∈ ⨆ d, part d := by
    intro F hF
    induction hF using Subring.closure_induction with
    | mem x hx =>
      rcases hx with (⟨a, ha, rfl⟩ | ⟨l, rfl⟩) | ⟨a, ha, rfl⟩
      · exact AddSubgroup.mem_iSup_of_mem 0 (hconst a ha)
      · exact AddSubgroup.mem_iSup_of_mem l (hseries l)
      · exact absurd ha (Nat.not_lt_zero a)
    | zero => exact zero_mem _
    | one => exact AddSubgroup.mem_iSup_of_mem 0 (by simpa using hconst 1 (one_mem A))
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
    | mul x y _ _ hx hy =>
      refine AddSubgroup.iSup_induction part (C := fun x => x * y ∈ ⨆ d, part d) hx
        (fun d P hP => ?_) (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
      refine AddSubgroup.iSup_induction part (C := fun y => P * y ∈ ⨆ d, part d) hy
        (fun d' Q hQ => ?_) (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
      exact AddSubgroup.mem_iSup_of_mem (d + d') (hpartmul d d' P Q hP hQ)
  have hD : (fun n => degreeProj (D : ℤ) (F n)) ∈ part D := by
    refine AddSubgroup.iSup_induction part
      (C := fun x => (fun n => degreeProj (D : ℤ) (x n)) ∈ part D) (hproj F hF)
      (fun d P hP => ?_) ?_ fun a b ha hb => ?_
    · rw [show (fun n => degreeProj (D : ℤ) (P n)) = if d = D then P else 0 by
        funext n
        rw [degreeProj_of_mem (hP.1 n)]
        split_ifs <;> simp_all]
      split_ifs with h
      · exact h ▸ hP
      · exact zero_mem _
    · convert (part D).zero_mem using 1
      funext n
      exact map_zero _
    · convert add_mem ha hb using 1
      funext n
      exact map_add _ _ _
  rw [show F = fun n => degreeProj (D : ℤ) (F n) by
    funext n; rw [degreeProj_of_mem (hFD n), if_pos rfl]]
  exact hD.2

end DAHA.TypeA

end
