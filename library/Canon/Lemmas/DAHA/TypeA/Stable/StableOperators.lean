/-
The Hecke generators, the shift and the symmetrisation on stable families.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic

/-!
# Operators on stable families

For a subring `A` that contains `t = v²` and `q⁻¹` the operators `v T_i^±1`, the operator
`v^(n - p) π (T_p ⋯ T_(n-1))⁻¹` and the partial symmetrisations carry stable families to stable
families: on the series of the powers of a variable they act by formulas without `n`.

## Main definitions

* `DAHA.TypeA.stableShiftOp`: the operator `v^(n - p) π (T_p ⋯ T_(n-1))⁻¹`.
* `DAHA.TypeA.symmetrizeFrom`: the operator `(1 - t) ∑ v^k T_(p+k-1) ⋯ T_p`.

## Main results

* `DAHA.TypeA.simpleSwap_of_mem_stableFamilies`: stable families are symmetric beyond their length.
* `DAHA.TypeA.exists_smul_demazureLusztig`, `DAHA.TypeA.exists_smul_up`: the Hecke generators.
* `DAHA.TypeA.exists_stableShiftOp`: the shift.
* `DAHA.TypeA.exists_symmetrizeFrom`: the symmetrisation.
-/

noncomputable section

open PowerSeries

namespace DAHA.TypeA

section SeriesRing

variable {R : Type*} [CommRing R] (S : Subring R)

/-- The series with coefficients in a subring. -/
def seriesSubring : Subring R⟦X⟧ := (PowerSeries.map S.subtype).range

variable {S}

/-- The coefficients of such a series lie in the subring. -/
theorem coeff_mem_of_mem_seriesSubring {F : R⟦X⟧} (hF : F ∈ seriesSubring S) (l : ℕ) :
    coeff l F ∈ S := by
  obtain ⟨G, rfl⟩ := hF
  rw [coeff_map]
  exact (coeff l G).2

/-- A series with all coefficients in the subring. -/
theorem mk_mem_seriesSubring {f : ℕ → R} (hf : ∀ l, f l ∈ S) :
    PowerSeries.mk f ∈ seriesSubring S :=
  ⟨PowerSeries.mk fun l => ⟨f l, hf l⟩, by ext l; simp⟩

/-- The geometric series of an element of the subring. -/
theorem geomSeries_mem {y : R} (hy : y ∈ S) : geomSeries y ∈ seriesSubring S :=
  ⟨geomSeries ⟨y, hy⟩, map_geomSeries _ _⟩

/-- The ratio series of elements of the subring. -/
theorem ratioSeries_mem {s y : R} (hs : s ∈ S) (hy : y ∈ S) : ratioSeries s y ∈ seriesSubring S :=
  ⟨ratioSeries ⟨s, hs⟩ ⟨y, hy⟩, map_ratioSeries _ _ _⟩

/-- The inverse ratio series of elements of the subring. -/
theorem ratioInvSeries_mem {s y : R} (hs : s ∈ S) (hy : y ∈ S) :
    ratioInvSeries s y ∈ seriesSubring S :=
  ⟨ratioInvSeries ⟨s, hs⟩ ⟨y, hy⟩, map_ratioInvSeries _ _ _⟩

end SeriesRing

variable {K : Type*} [Field K] {A : Subring K} {q v : Kˣ} {n m p : ℕ} {ψ : Family K}

/-! ### Values of the generators -/

/-- The value of a constant family. -/
theorem familyConst_apply (c : K) (n : ℕ) : familyConst c n = algebraMap K (Laurent K n) c := rfl

/-- The series of the `h_l` in `N` variables. -/
theorem map_eval_familySeries (v : Kˣ) (n : ℕ) :
    PowerSeries.map (Pi.evalRingHom (fun n => Laurent K n) n) (PowerSeries.mk (familySeries v)) =
      symmetricSeries n v := by
  ext l : 1
  simp [familySeries]

/-- The family of the series of the `h_l` has stable coefficients. -/
theorem familySeries_series_mem (A : Subring K) (v : Kˣ) (m : ℕ) :
    PowerSeries.mk (familySeries v) ∈ seriesSubring (stableFamilies A v m) :=
  mk_mem_seriesSubring fun l => familySeries_mem A v m l

/-- The exchanges fix the series of the `h_l`. -/
theorem map_simpleSwap_symmetricSeries (v : Kˣ) (i : Fin n) :
    PowerSeries.map (simpleSwap (K := K) i).toRingEquiv.toRingHom (symmetricSeries n v) =
      symmetricSeries n v := by
  rw [symmetricSeries, map_prod,
    ← Equiv.prod_comp (Equiv.swap i.castSucc i.succ) fun j => ratioSeries _ (mon (eps j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_ratioSeries]
  congr 1
  · exact (simpleSwap i).commutes _
  · exact (simpleSwap_mon i _).trans (congrArg mon (swapExponent_eps i j))

/-- The exchanges fix the `h_l`. -/
theorem simpleSwap_familySeries (v : Kˣ) (l : ℕ) (i : Fin n) :
    simpleSwap i (familySeries (K := K) v l n) = familySeries v l n :=
  ((PowerSeries.coeff_map (simpleSwap (K := K) i).toRingEquiv.toRingHom l _).symm).trans
    (congrArg (coeff l) (map_simpleSwap_symmetricSeries v i))

/-- **A stable family is symmetric in the variables beyond its length.** -/
theorem simpleSwap_of_mem_stableFamilies (hψ : ψ ∈ stableFamilies A v m) (j : Fin n)
    (hj : m ≤ j) : simpleSwap j (ψ n) = ψ n := by
  induction hψ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨c, -, rfl⟩ | ⟨l, rfl⟩) | ⟨a, ha, rfl⟩
    · exact (simpleSwap j).commutes c
    · exact simpleSwap_familySeries v l j
    · simp only [Set.mem_ofPred_eq] at ha
      show simpleSwap j (laurentVar K n a) = laurentVar K n a
      rw [simpleSwap_laurentVar j (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  | zero => exact map_zero _
  | one => exact map_one _
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- A factor fixed by an exchange passes through the divided difference. -/
theorem dividedDifference_eq_zero {i : Fin n} {g : Laurent K n} (hg : simpleSwap i g = g) :
    dividedDifference i g = 0 := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero i)) ?_
  rw [dividedDifference_spec, hg, sub_self, mul_zero]

/-- The exchange and the divided difference of a stable family are stable. -/
theorem exists_simpleSwap_dividedDifference {i : ℕ} (hi : i + 1 < m)
    (hψ : ψ ∈ stableFamilies A v m) :
    ∃ σ ∈ stableFamilies A v m, ∃ δ ∈ stableFamilies A v m, ∀ n (h : i < n), m ≤ n + 1 →
      simpleSwap ⟨i, h⟩ (ψ n) = σ n ∧ dividedDifference ⟨i, h⟩ (ψ n) = δ n := by
  induction hψ using Subring.closure_induction with
  | mem x hx =>
    have hsymm : x ∈ stableFamilies A v m := Subring.subset_closure hx
    rcases hx with (⟨c, -, rfl⟩ | ⟨l, rfl⟩) | ⟨a, ha, rfl⟩
    · exact ⟨_, hsymm, 0, zero_mem _, fun n h hm =>
        ⟨(simpleSwap _).commutes c, dividedDifference_eq_zero ((simpleSwap _).commutes c)⟩⟩
    · exact ⟨_, hsymm, 0, zero_mem _, fun n h hm =>
        ⟨simpleSwap_familySeries v l _, dividedDifference_eq_zero (simpleSwap_familySeries v l _)⟩⟩
    · simp only [Set.mem_ofPred_eq] at ha
      refine ⟨familyVar K (Equiv.swap i (i + 1) a), familyVar_mem A v
        (by rw [Equiv.swap_apply_def]; split_ifs <;> omega),
        if a = i then -familyVar K (i + 1) else if a = i + 1 then familyVar K (i + 1) else 0,
        ?_, fun n h hm => ?_⟩
      · split_ifs
        · exact neg_mem (familyVar_mem A v hi)
        · exact familyVar_mem A v hi
        · exact zero_mem _
      obtain ⟨d1, d2, d3⟩ := dividedDifference_eps (K := K) (⟨i, h⟩ : Fin n)
      have ha' : a ≤ n := by omega
      refine ⟨simpleSwap_laurentVar _ ha', ?_⟩
      rw [show familyVar K a n = laurentVar K n ((⟨a, by omega⟩ : Fin (n + 1)) : ℕ) from rfl,
        laurentVar_val]
      split_ifs with h1 h2
      · rw [show (⟨a, by omega⟩ : Fin (n + 1)) = (⟨i, h⟩ : Fin n).castSucc from Fin.ext h1, d1,
          ← laurentVar_val]
        rfl
      · rw [show (⟨a, by omega⟩ : Fin (n + 1)) = (⟨i, h⟩ : Fin n).succ from Fin.ext h2, d2,
          ← laurentVar_val]
        rfl
      · exact d3 _ (fun e => h1 (congrArg Fin.val e)) fun e => h2 (congrArg Fin.val e)
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun n h hm => by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, fun n h hm =>
      ⟨map_one _, dividedDifference_eq_zero (map_one _)⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, δ, hδ, h⟩ := hx
    obtain ⟨σ', hσ', δ', hδ', h'⟩ := hy
    exact ⟨σ + σ', add_mem hσ hσ', δ + δ', add_mem hδ hδ', fun n hn hm => by
      simp [(h n hn hm).1, (h n hn hm).2, (h' n hn hm).1, (h' n hn hm).2]⟩
  | neg x _ hx =>
    obtain ⟨σ, hσ, δ, hδ, h⟩ := hx
    exact ⟨-σ, neg_mem hσ, -δ, neg_mem hδ, fun n hn hm => by simp [(h n hn hm).1, (h n hn hm).2]⟩
  | mul x y hxm hym hx hy =>
    obtain ⟨σ, hσ, δ, hδ, h⟩ := hx
    obtain ⟨σ', hσ', δ', hδ', h'⟩ := hy
    exact ⟨σ * σ', mul_mem hσ hσ', σ * δ' + δ * y, add_mem (mul_mem hσ hδ') (mul_mem hδ hym),
      fun n hn hm => by
        simp [dividedDifference_mul, (h n hn hm).1, (h n hn hm).2, (h' n hn hm).1, (h' n hn hm).2]⟩

variable (ht : (v : K) ^ 2 ∈ A)

include ht in
/-- **The operator `v T_i` on stable families.** -/
theorem exists_smul_demazureLusztig {i : ℕ} (hi : i + 1 < m) (hψ : ψ ∈ stableFamilies A v m) :
    ∃ ψ' ∈ stableFamilies A v m, ∀ n (h : i < n), m ≤ n + 1 →
      ψ' n = (v : K) • demazureLusztig v ⟨i, h⟩ (ψ n) := by
  obtain ⟨σ, hσ, δ, hδ, h⟩ := exists_simpleSwap_dividedDifference hi hψ
  refine ⟨familyConst ((v : K) ^ 2) * σ + familyConst ((v : K) ^ 2 - 1) * δ,
    add_mem (mul_mem (familyConst_mem v m ht) hσ)
      (mul_mem (familyConst_mem v m (sub_mem ht (one_mem A))) hδ), fun n hn hm => ?_⟩
  rw [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_add, smul_smul, smul_smul, AlgEquiv.toLinearMap_apply, (h n hn hm).1, (h n hn hm).2,
    show (v : K) * ((v : K) - ↑v⁻¹) = (v : K) ^ 2 - 1 by rw [mul_sub, v.mul_inv, sq],
    show (v : K) * v = (v : K) ^ 2 from (sq _).symm, Algebra.smul_def, Algebra.smul_def]
  rfl

include ht in
/-- **The operator `v^p T_0 ⋯ T_(p-1)` on stable families.** -/
theorem exists_smul_up (hp : p < m) (hψ : ψ ∈ stableFamilies A v m) :
    ∃ ψ' ∈ stableFamilies A v m, ∀ n, m ≤ n + 1 →
      ψ' n = ((v ^ p : Kˣ) : K) • (Words.up (heckeUnit (n := n) v) p).val (ψ n) := by
  induction p generalizing ψ with
  | zero => exact ⟨ψ, hψ, fun n _ => by simp [Words.up]⟩
  | succ k ih =>
    obtain ⟨φ, hφ, h⟩ := exists_smul_demazureLusztig ht (i := k) (by omega) hψ
    obtain ⟨φ', hφ', h'⟩ := ih (by omega) hφ
    refine ⟨φ', hφ', fun n hm => ?_⟩
    rw [h' n hm, h n (by omega) hm, map_smul, smul_smul, pow_succ, Units.val_mul, Words.up,
      Units.val_mul, Module.End.mul_apply, heckeUnit_apply v (by omega : k < n)]

/-! ### Images of stable families -/

/-- A stable family in `p + 1` variables is carried to stable families by an operator that passes
the families in `p` variables and carries the powers of `X_(p+1)` to stable families. -/
theorem exists_operator_image {S : Subring (Family K)} (F : ∀ n, Module.End K (Laurent K n))
    (hgen : ∀ g ∈ stableFamilies A v p, ∃ g' ∈ S, ∀ n, p ≤ n → ∀ f,
      F n (g n * f) = g' n * F n f)
    (hpow : ∀ l : ℕ, ∃ ψ' ∈ S, ∀ n, p ≤ n → ψ' n = F n (laurentVar K n p ^ l))
    (hψ : ψ ∈ stableFamilies A v (p + 1)) :
    ∃ ψ' ∈ S, ∀ n, p ≤ n → ψ' n = F n (ψ n) := by
  let good : Family K → Prop := fun χ => ∀ l : ℕ, ∃ ψ' ∈ S, ∀ n, p ≤ n →
    ψ' n = F n (laurentVar K n p ^ l * χ n)
  have hg : ∀ g ∈ stableFamilies A v p, ∀ χ, good χ → good (χ * g) := fun g hg χ hχ l => by
    obtain ⟨g', hg', h⟩ := hgen g hg
    obtain ⟨φ, hφ, h'⟩ := hχ l
    refine ⟨g' * φ, mul_mem hg' hφ, fun n hn => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, h' n hn, ← h n hn]
    congr 1
    ring
  have hall : ∀ χ, good χ → good (χ * ψ) := by
    induction hψ using Subring.closure_induction with
    | mem x hx =>
      rcases hx with (⟨c, hc, rfl⟩ | ⟨l, rfl⟩) | ⟨a, ha, rfl⟩
      · exact hg _ (familyConst_mem v p hc)
      · exact hg _ (familySeries_mem A v p l)
      · rcases (Nat.lt_succ_iff.1 ha).lt_or_eq with h | rfl
        · exact hg _ (familyVar_mem A v h)
        · intro χ hχ l
          obtain ⟨φ, hφ, h⟩ := hχ (l + 1)
          refine ⟨φ, hφ, fun n hn => (h n hn).trans (congrArg (F n) ?_)⟩
          show _ = laurentVar K n a ^ l * (χ n * laurentVar K n a)
          ring
    | zero => exact fun χ _ l => ⟨0, zero_mem _, fun n _ => by simp⟩
    | one => exact fun χ hχ => by simpa using hχ
    | add x y _ _ hx hy =>
      intro χ hχ l
      obtain ⟨φ, hφ, h⟩ := hx χ hχ l
      obtain ⟨φ', hφ', h'⟩ := hy χ hχ l
      exact ⟨φ + φ', add_mem hφ hφ', fun n hn => by simp [h n hn, h' n hn, mul_add]⟩
    | neg x _ hx =>
      intro χ hχ l
      obtain ⟨φ, hφ, h⟩ := hx χ hχ l
      exact ⟨-φ, neg_mem hφ, fun n hn => by simp [h n hn]⟩
    | mul x y _ _ hx hy =>
      intro χ hχ
      rw [← mul_assoc]
      exact hy _ (hx χ hχ)
  obtain ⟨φ, hφ, h⟩ := hall 1 (fun l => by simpa using hpow l) 0
  exact ⟨φ, hφ, fun n hn => (h n hn).trans (by simp)⟩

/-! ### The shift -/

/-- The operator `v^(n - p) π (T_p ⋯ T_(n-1))⁻¹`. -/
def stableShiftOp (q v : Kˣ) (p n : ℕ) : Module.End K (Laurent K n) :=
  ((v ^ (n - p) : Kˣ) : K) • ((scaledShift q 1).toLinearMap ∘ₗ
    ((Words.up (fun j => heckeUnit (n := n) v (p + j)) (n - p))⁻¹).val)

/-- The value of the shift operator. -/
theorem stableShiftOp_apply (q v : Kˣ) (p : ℕ) (f : Laurent K n) :
    stableShiftOp q v p n f = ((v ^ (n - p) : Kˣ) : K) • scaledShift q 1
      (((Words.up (fun j => heckeUnit (n := n) v (p + j)) (n - p))⁻¹).val f) :=
  rfl

/-- `(T_p ⋯ T_(p+k-1))⁻¹` passes a factor that is symmetric beyond `p`. -/
theorem upFromInv_mul (v : Kˣ) {k : ℕ} (hk : p + k ≤ n) {g : Laurent K n}
    (hg : ∀ i : Fin n, p ≤ i → simpleSwap i g = g) (f : Laurent K n) :
    ((Words.up (fun j => heckeUnit (n := n) v (p + j)) k)⁻¹).val (g * f) =
      g * ((Words.up (fun j => heckeUnit (n := n) v (p + j)) k)⁻¹).val f := by
  induction k with
  | zero => simp [Words.up]
  | succ k ih =>
    simp only [Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply, ih (by omega),
      heckeUnit_inv_apply v (by omega : p + k < n),
      demazureLusztig_mul v _ (hg ⟨p + k, by omega⟩ (Nat.le_add_right p k)), mul_sub, mul_smul_comm]

/-- `v^k (T_p ⋯ T_(p+k-1))⁻¹` on the powers of `X_(p+1)`. -/
theorem smul_upFromInv_apply_pow (v : Kˣ) {k : ℕ} (hk : p + k ≤ n) (l : ℕ) :
    ((v ^ k : Kˣ) : K) • ((Words.up (fun j => heckeUnit (n := n) v (p + j)) k)⁻¹).val
        (laurentVar K n p ^ l) =
      coeff l ((∏ j ∈ Finset.range k,
          ratioSeries (algebraMap K _ ((v : K) ^ 2)) (laurentVar K n (p + j))) *
        geomSeries (laurentVar K n (p + k))) := by
  induction k generalizing l with
  | zero => simp [Words.up, coeff_geomSeries]
  | succ k ih =>
    set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
    set P : (Laurent K n)⟦X⟧ := ∏ j ∈ Finset.range k, ratioSeries t (laurentVar K n (p + j))
    have hP : ∀ m, simpleSwap (⟨p + k, by omega⟩ : Fin n) (coeff m P) = coeff m P := fun m => by
      refine (PowerSeries.coeff_map (simpleSwap (⟨p + k, by omega⟩ : Fin n)).toRingEquiv.toRingHom
        m P).symm.trans ?_
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_ratioSeries]
      congr 1
      · exact (simpleSwap _).commutes _
      · exact (simpleSwap_laurentVar _ (by omega)).trans (congrArg _
          (Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)))
    rw [Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply, pow_succ', Units.val_mul,
      mul_smul, ← map_smul ((heckeUnit (n := n) v (p + k))⁻¹).val, ih (by omega), coeff_mul,
      map_sum, Finset.smul_sum, Finset.prod_range_succ, mul_assoc, coeff_mul, ← add_assoc]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_geomSeries, heckeUnit_inv_apply v (by omega : p + k < n),
      demazureLusztig_mul v _ (hP _), ← mul_smul_comm, ← mul_sub,
      ← heckeUnit_inv_apply v (by omega : p + k < n), ← mul_smul_comm,
      smul_heckeInv_apply_pow v (by omega : p + k < n)]

/-- The shift carries a variable to the next one and the last one to a multiple of the first. -/
theorem shift_laurentVar (q : Kˣ) {a : ℕ} (ha : a ≤ n) :
    scaledShift q 1 (laurentVar K n a) =
      if a = n then algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0
      else laurentVar K n (a + 1) := by
  have h : a = ((⟨a, by omega⟩ : Fin (n + 1)) : ℕ) := rfl
  conv_lhs => rw [h, laurentVar_val, shift_mon, rotate_eps, shiftScalar_eps]
  split_ifs with h1 h2 h3
  · rw [show (⟨a, by omega⟩ : Fin (n + 1)) = Fin.last n from h1, finRotate_last, one_mul,
      Algebra.smul_def]
    exact congrArg _ (laurentVar_val (0 : Fin (n + 1))).symm
  · exact absurd (congrArg Fin.val h1) h2
  · exact absurd (Fin.ext h3) h1
  · rw [Units.val_one, one_smul, ← laurentVar_val, coe_finRotate, if_neg h1]

/-- The inverse ratios of the first variables take the series of all variables to that of the
variables from `p` on. -/
theorem prod_ratioSeries_from (v : Kˣ) (hp : p ≤ n) :
    (∏ j ∈ Finset.range (n + 1 - p),
        ratioSeries (algebraMap K (Laurent K n) ((v : K) ^ 2)) (laurentVar K n (p + j))) =
      symmetricSeries n v * ∏ j ∈ Finset.range p,
        ratioInvSeries (algebraMap K (Laurent K n) ((v : K) ^ 2)) (laurentVar K n j) := by
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  have h : symmetricSeries n v =
      ∏ j ∈ Finset.range (p + (n + 1 - p)), ratioSeries t (laurentVar K n j) := by
    rw [Nat.add_sub_cancel' (by omega), symmetricSeries, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => congrArg _ (laurentVar_val j).symm
  rw [h, Finset.prod_range_add, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun j _ => ratioSeries_mul_inv t _, one_mul]

/-- The shift of the series of the `h_l`. -/
theorem map_shift_one_symmetricSeries (q v : Kˣ) (n : ℕ) :
    PowerSeries.map (scaledShift (n := n) q 1).toRingEquiv.toRingHom (symmetricSeries n v) =
      symmetricSeries n v *
        ratioInvSeries (algebraMap K _ ((v : K) ^ 2)) (laurentVar K n 0) *
        ratioSeries (algebraMap K _ ((v : K) ^ 2))
          (algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0) := by
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  have hs : ∀ j : Fin (n + 1), PowerSeries.map (scaledShift (n := n) q 1).toRingEquiv.toRingHom
      (ratioSeries t (mon (eps j))) = ratioSeries t (if (j : ℕ) = n then
        algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0 else laurentVar K n (j + 1)) :=
    fun j => by
      rw [map_ratioSeries]
      congr 1
      · exact (scaledShift q 1).commutes _
      · show scaledShift q 1 (mon (eps j)) = _
        rw [← laurentVar_val, shift_laurentVar q (Nat.le_of_lt_succ j.2)]
  rw [symmetricSeries, map_prod, Finset.prod_congr rfl fun j _ => hs j, Fin.prod_univ_castSucc,
    Fin.prod_univ_succ (fun j => ratioSeries t (mon (eps j)))]
  simp only [Fin.val_last, if_true]
  rw [Finset.prod_congr rfl fun (j : Fin n) _ =>
    show ratioSeries t (if (j.castSucc : ℕ) = n then
        algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0 else laurentVar K n (j.castSucc + 1)) =
      ratioSeries t (mon (eps j.succ)) by
      rw [if_neg (by simp; omega), ← laurentVar_val]; rfl,
    show (mon (eps 0) : Laurent K n) = laurentVar K n 0 from
      (laurentVar_val (0 : Fin (n + 1))).symm]
  linear_combination -(∏ j : Fin n, ratioSeries t (mon (eps j.succ))) *
    ratioSeries t (algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0) *
      ratioSeries_mul_inv t (laurentVar K n 0)

variable (hq : ((q⁻¹ : Kˣ) : K) ∈ A)

/-- The family of the shifted series of the `h_l`. -/
def shiftedFamilySeries (q v : Kˣ) : (Family K)⟦X⟧ :=
  PowerSeries.mk (familySeries v) *
    ratioInvSeries (familyConst ((v : K) ^ 2)) (familyVar K 0) *
      ratioSeries (familyConst ((v : K) ^ 2)) (familyConst ((q⁻¹ : Kˣ) : K) * familyVar K 0)

/-- The shifted series in `N` variables. -/
theorem map_eval_shiftedFamilySeries (q v : Kˣ) (n : ℕ) :
    PowerSeries.map (Pi.evalRingHom (fun n => Laurent K n) n) (shiftedFamilySeries q v) =
      PowerSeries.map (scaledShift (n := n) q 1).toRingEquiv.toRingHom (symmetricSeries n v) := by
  rw [shiftedFamilySeries, map_mul, map_mul, map_eval_familySeries, map_ratioInvSeries,
    map_ratioSeries, map_shift_one_symmetricSeries, map_mul]
  rfl

include ht hq in
/-- The shifted series is stable. -/
theorem shiftedFamilySeries_mem (hm : 0 < m) :
    shiftedFamilySeries q v ∈ seriesSubring (stableFamilies A v m) :=
  mul_mem (mul_mem (familySeries_series_mem A v m)
    (ratioInvSeries_mem (familyConst_mem v m ht) (familyVar_mem A v hm)))
      (ratioSeries_mem (familyConst_mem v m ht)
        (mul_mem (familyConst_mem v m hq) (familyVar_mem A v hm)))

include ht hq in
/-- The shift carries stable families in `p` variables to stable families in `p + 1`. -/
theorem exists_shift (hψ : ψ ∈ stableFamilies A v p) :
    ∃ ψ' ∈ stableFamilies A v (p + 1), ∀ n, p ≤ n → ψ' n = scaledShift q 1 (ψ n) := by
  induction hψ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨c, hc, rfl⟩ | ⟨l, rfl⟩) | ⟨a, ha, rfl⟩
    · exact ⟨_, familyConst_mem v _ hc, fun n _ => ((scaledShift q 1).commutes c).symm⟩
    · refine ⟨coeff l (shiftedFamilySeries q v), coeff_mem_of_mem_seriesSubring
        (shiftedFamilySeries_mem ht hq p.succ_pos) l, fun n _ => ?_⟩
      refine ((PowerSeries.coeff_map (Pi.evalRingHom (fun n => Laurent K n) n) l
        (shiftedFamilySeries q v)).symm).trans ?_
      rw [map_eval_shiftedFamilySeries, PowerSeries.coeff_map]
      rfl
    · simp only [Set.mem_ofPred_eq] at ha
      refine ⟨familyVar K (a + 1), familyVar_mem A v (by omega), fun n hn => ?_⟩
      show laurentVar K n (a + 1) = scaledShift q 1 (laurentVar K n a)
      rw [shift_laurentVar q (by omega), if_neg (by omega)]
  | zero => exact ⟨0, zero_mem _, fun n _ => (map_zero _).symm⟩
  | one => exact ⟨1, one_mem _, fun n _ => (map_one _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, h⟩ := hx
    obtain ⟨φ', hφ', h'⟩ := hy
    exact ⟨φ + φ', add_mem hφ hφ', fun n hn => by simp [h n hn, h' n hn]⟩
  | neg x _ hx =>
    obtain ⟨φ, hφ, h⟩ := hx
    exact ⟨-φ, neg_mem hφ, fun n hn => by simp [h n hn]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨φ, hφ, h⟩ := hx
    obtain ⟨φ', hφ', h'⟩ := hy
    exact ⟨φ * φ', mul_mem hφ hφ', fun n hn => by simp [h n hn, h' n hn]⟩

include ht hq in
/-- **The shift operator on stable families.** -/
theorem exists_stableShiftOp (hψ : ψ ∈ stableFamilies A v (p + 1)) :
    ∃ ψ' ∈ stableFamilies A v (p + 1), ∀ n, p ≤ n → ψ' n = stableShiftOp q v p n (ψ n) := by
  refine exists_operator_image (stableShiftOp q v p) (fun g hg => ?_) (fun l => ?_) hψ
  · obtain ⟨g', hg', h⟩ := exists_shift ht hq hg
    refine ⟨g', hg', fun n hn f => ?_⟩
    rw [stableShiftOp_apply, stableShiftOp_apply, upFromInv_mul v (by omega)
      (fun i hi => simpleSwap_of_mem_stableFamilies hg i hi), map_mul, h n hn, mul_smul_comm]
  let S : (Family K)⟦X⟧ := shiftedFamilySeries q v *
    (∏ j ∈ Finset.range p, ratioInvSeries (familyConst ((v : K) ^ 2)) (familyVar K (j + 1))) *
      geomSeries (familyConst ((v : K) ^ 2) * (familyConst ((q⁻¹ : Kˣ) : K) * familyVar K 0))
  have hS : S ∈ seriesSubring (stableFamilies A v (p + 1)) :=
    mul_mem (mul_mem (shiftedFamilySeries_mem ht hq p.succ_pos)
      (prod_mem fun j hj => ratioInvSeries_mem (familyConst_mem v _ ht)
        (familyVar_mem A v (by rw [Finset.mem_range] at hj; omega))))
      (geomSeries_mem (mul_mem (familyConst_mem v _ ht)
        (mul_mem (familyConst_mem v _ hq) (familyVar_mem A v p.succ_pos))))
  refine ⟨coeff l S, coeff_mem_of_mem_seriesSubring hS l, fun n hn => ?_⟩
  refine ((PowerSeries.coeff_map (Pi.evalRingHom (fun n => Laurent K n) n) l S).symm).trans ?_
  rw [stableShiftOp_apply, ← map_smul (scaledShift q 1), smul_upFromInv_apply_pow v (by omega)]
  refine Eq.trans ?_ (PowerSeries.coeff_map (scaledShift (n := n) q 1).toRingEquiv.toRingHom l _)
  congr 1
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  rw [Nat.add_sub_cancel' hn, ← ratioSeries_mul_geomSeries t (laurentVar K n n),
    ← mul_assoc (∏ j ∈ Finset.range (n - p), ratioSeries t (laurentVar K n (p + j))),
    show (∏ j ∈ Finset.range (n - p), ratioSeries t (laurentVar K n (p + j))) *
        ratioSeries t (laurentVar K n n) =
      ∏ j ∈ Finset.range (n + 1 - p), ratioSeries t (laurentVar K n (p + j)) by
      rw [show n + 1 - p = n - p + 1 by omega, Finset.prod_range_succ, Nat.add_sub_cancel' hn],
    prod_ratioSeries_from v hn]
  simp only [S, map_mul, map_prod, map_eval_shiftedFamilySeries, map_ratioInvSeries,
    map_geomSeries]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j hj => ?_))
    (congrArg geomSeries ?_)
  · rw [Finset.mem_range] at hj
    congr 1
    · exact ((scaledShift q 1).commutes _).symm
    · show laurentVar K n (j + 1) = scaledShift q 1 (laurentVar K n j)
      rw [shift_laurentVar q (by omega), if_neg (by omega)]
  · show t * (algebraMap K _ ((q⁻¹ : Kˣ) : K) * laurentVar K n 0) =
      scaledShift q 1 t * scaledShift q 1 (laurentVar K n n)
    rw [shift_laurentVar q le_rfl, if_pos rfl]
    exact congrArg (· * _) ((scaledShift q 1).commutes _).symm

/-! ### Symmetrisation -/

/-- The symmetrisation `(1 - t) ∑_(k ≤ n - p) v^k T_(p+k-1) ⋯ T_p`. -/
def symmetrizeFrom (v : Kˣ) (p n : ℕ) : Module.End K (Laurent K n) :=
  (1 - (v : K) ^ 2) • ∑ k ∈ Finset.range (n - p + 1),
    ((v ^ k : Kˣ) : K) • (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val

/-- `T_(p+k-1) ⋯ T_p` passes a factor that is symmetric beyond `p`. -/
theorem downFrom_mul (v : Kˣ) {k : ℕ} (hk : p + k ≤ n) {g : Laurent K n}
    (hg : ∀ i : Fin n, p ≤ i → simpleSwap i g = g) (f : Laurent K n) :
    (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val (g * f) =
      g * (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val f := by
  induction k with
  | zero => simp [Words.down]
  | succ k ih =>
    simp only [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega),
      heckeUnit_apply v (by omega : p + k < n),
      demazureLusztig_mul v _ (hg ⟨p + k, by omega⟩ (Nat.le_add_right p k))]

/-- `v^k T_(p+k-1) ⋯ T_p` on the series of the powers of `X_(p+1)`. -/
theorem smul_downFrom_apply_pow (v : Kˣ) {k : ℕ} (hk : p + k ≤ n) (l : ℕ) :
    ((v ^ k : Kˣ) : K) • (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val
        (laurentVar K n p ^ (l + 1)) =
      coeff (l + 1) ((∏ j ∈ Finset.range k,
          ratioSeries (algebraMap K _ ((v : K) ^ 2)) (laurentVar K n (p + j))) *
        (geomSeries (laurentVar K n (p + k)) - 1)) := by
  induction k generalizing l with
  | zero => simp [Words.down, coeff_geomSeries, coeff_one]
  | succ k ih =>
    set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
    set i : Fin n := ⟨p + k, by omega⟩ with hi
    set y := laurentVar K n (p + k)
    set z := laurentVar K n (p + (k + 1))
    set P : (Laurent K n)⟦X⟧ := ∏ j ∈ Finset.range k, ratioSeries t (laurentVar K n (p + j))
    have hP : ∀ m, simpleSwap i (coeff m P) = coeff m P := fun m => by
      refine (PowerSeries.coeff_map (simpleSwap i).toRingEquiv.toRingHom m P).symm.trans ?_
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_ratioSeries]
      congr 1
      · exact (simpleSwap _).commutes _
      · exact (simpleSwap_laurentVar _ (by omega)).trans (congrArg _
          (Equiv.swap_apply_of_ne_of_ne (by simp [hi]; omega) (by simp [hi]; omega)))
    -- the generator on the powers of its variable
    have hone : ∀ r, (v : K) • demazureLusztig v i (coeff r (geomSeries y - 1)) =
        coeff r (ratioSeries t y * (geomSeries z - 1)) := fun r => by
      have h := smul_heckeInv_apply_pow (K := K) v (by omega : p + k < n) r
      rw [heckeUnit_inv_apply v (by omega : p + k < n), smul_sub, smul_smul,
        show (v : K) * ((v : K) - ↑v⁻¹) = (v : K) ^ 2 - 1 by rw [mul_sub, v.mul_inv, sq],
        sub_eq_iff_eq_add] at h
      have h1 : coeff r (ratioSeries t y) = coeff r (geomSeries y) - t * coeff r (geomSeries y - 1)
          := by
        rw [ratioSeries, ← coeff_C_mul, ← map_sub]
        congr 1
        linear_combination PowerSeries.C t * one_sub_mul_geomSeries y -
          (PowerSeries.X * geomSeries y) * map_mul PowerSeries.C t y
      have hc : (v : K) • demazureLusztig v i (coeff r (1 : (Laurent K n)⟦X⟧)) =
          t * coeff r (1 : (Laurent K n)⟦X⟧) := by
        rw [coeff_one]
        split_ifs
        · rw [demazureLusztig_apply_one, smul_smul, Algebra.smul_def, ← sq]
        · simp
      rw [map_sub, coeff_geomSeries, map_sub, smul_sub, h, hc, mul_sub (ratioSeries t y), mul_one,
        map_sub, h1, map_sub, coeff_geomSeries, Algebra.smul_def, map_sub, map_one, add_assoc p k]
      ring
    rw [Words.down, Units.val_mul, Module.End.mul_apply, pow_succ', Units.val_mul, mul_smul,
      ← map_smul, ih (by omega), heckeUnit_apply v (by omega : p + k < n),
      Finset.prod_range_succ, mul_assoc, coeff_mul, coeff_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [demazureLusztig_mul v _ (hP _), ← mul_smul_comm, hone]

/-- **The symmetrisation of a power of its variable** is a coefficient of the series of the `h_l`
times inverse ratios of the first variables. -/
theorem symmetrizeFrom_laurentVar_pow (v : Kˣ) (hn : p ≤ n) (l : ℕ) :
    symmetrizeFrom v p n (laurentVar K n p ^ (l + 1)) =
      coeff (l + 1) (symmetricSeries n v * ∏ j ∈ Finset.range p,
        ratioInvSeries (algebraMap K (Laurent K n) ((v : K) ^ 2)) (laurentVar K n j)) := by
  set t : Laurent K n := algebraMap K _ ((v : K) ^ 2)
  set P : ℕ → (Laurent K n)⟦X⟧ := fun k =>
    ∏ j ∈ Finset.range k, ratioSeries t (laurentVar K n (p + j))
  have hstep : ∀ k, PowerSeries.C (1 - t) * (P k * (geomSeries (laurentVar K n (p + k)) - 1)) =
      P (k + 1) - P k := fun k => by
    simp only [P, Finset.prod_range_succ, ratioSeries, map_sub, map_one, map_mul]
    linear_combination (∏ x ∈ Finset.range k,
      ((1 - PowerSeries.C t * PowerSeries.C (laurentVar K n (p + x)) * PowerSeries.X) *
        geomSeries (laurentVar K n (p + x)))) *
      (-PowerSeries.C t) * one_sub_mul_geomSeries (laurentVar K n (p + k))
  rw [symmetrizeFrom, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun k hk => smul_downFrom_apply_pow v
      (by rw [Finset.mem_range] at hk; omega) l,
    Algebra.smul_def, map_sub, map_one, Finset.mul_sum,
    Finset.sum_congr rfl fun k _ => (coeff_C_mul _ _ (1 - t)).symm, ← map_sum,
    Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_range_sub P, map_sub (coeff (l + 1))]
  simp only [P, Finset.prod_range_zero, coeff_one, if_neg (Nat.succ_ne_zero l), sub_zero]
  rw [show n - p + 1 = n + 1 - p by omega, prod_ratioSeries_from v hn]

include ht in
/-- **The symmetrisation on stable families.** -/
theorem exists_symmetrizeFrom (hψ : ψ ∈ stableFamilies A v (p + 1)) :
    ∃ ψ' ∈ stableFamilies A v p, ∀ n, p ≤ n →
      ψ' n = symmetrizeFrom v p n (laurentVar K n p * ψ n) := by
  refine exists_operator_image
    (fun n => symmetrizeFrom v p n ∘ₗ LinearMap.mulLeft K (laurentVar K n p))
    (fun g hg => ⟨g, hg, fun n hn f => ?_⟩) (fun l => ?_) hψ
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm _ (g n)]
    simp only [symmetrizeFrom, LinearMap.smul_apply, LinearMap.sum_apply, mul_smul_comm,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [downFrom_mul v (by rw [Finset.mem_range] at hk; omega)
      (fun i hi => simpleSwap_of_mem_stableFamilies hg i hi)]
  let S : (Family K)⟦X⟧ := PowerSeries.mk (familySeries v) *
    ∏ j ∈ Finset.range p, ratioInvSeries (familyConst ((v : K) ^ 2)) (familyVar K j)
  have hS : S ∈ seriesSubring (stableFamilies A v p) :=
    mul_mem (familySeries_series_mem A v p) (prod_mem fun j hj =>
      ratioInvSeries_mem (familyConst_mem v _ ht) (familyVar_mem A v (Finset.mem_range.1 hj)))
  refine ⟨coeff (l + 1) S, coeff_mem_of_mem_seriesSubring hS _, fun n hn => ?_⟩
  refine ((PowerSeries.coeff_map (Pi.evalRingHom (fun n => Laurent K n) n) (l + 1) S).symm).trans ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_succ',
    symmetrizeFrom_laurentVar_pow v hn]
  simp only [S, map_mul, map_prod, map_eval_familySeries, map_ratioInvSeries]
  rfl

/-- The symmetrisation keeps the degree. -/
theorem symmetrizeFrom_mem_degreePart (v : Kˣ) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) : symmetrizeFrom v p n f ∈ degreePart K n d := by
  have hdown : ∀ k, p + k ≤ n ∨ k = 0 →
      (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val f ∈ degreePart K n d := fun k => by
    induction k with
    | zero => intro _; simpa [Words.down] using hf
    | succ k ih =>
      intro hk
      rw [Words.down, Units.val_mul, Module.End.mul_apply,
        heckeUnit_apply v (by omega : p + k < n)]
      exact demazureLusztig_mem_degreePart v _ (ih (by omega))
  rw [symmetrizeFrom, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (hdown k (by rw [Finset.mem_range] at hk; omega))

end DAHA.TypeA

end
