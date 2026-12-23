/-
Finiteness of the highest weight representation of a dominant weight.
-/
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.DefectTQFT.FockRosly.ClassicalOperators
import Canon.Lemmas.DefectTQFT.FockRosly.CyclicRep
import Canon.Lemmas.DefectTQFT.FockRosly.ShapovalovSpace
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The representation of a dominant weight

For a Cartan matrix symmetrised by positive integers to a positive definite matrix and a weight
`μ` with natural values on the coroots, the span of the products of the `F i` on the highest
vector of the function space has finite rank. Each `F i` is locally nilpotent on it, so a nonzero
vector with a negative value `z` on the coroot of `α i` is not killed by `E i ^ (-z)`; hence the
quadratic form of the Cartan matrix bounds the numbers of letters of the nonzero products.

## Main results

* `DefectTQFT.FockRosly.Shapovalov.rep`: the representation.
* `DefectTQFT.FockRosly.exists_isGeneratedBy_of_natural`: every such weight is the weight of the
  generator of a generated representation.
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep Matrix

noncomputable section

namespace DefectTQFT.FockRosly

/-- A quadratic inequality with positive definite integral matrix has finitely many natural
solutions. -/
theorem exists_bound_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℤ}
    (hsymm : Q.IsSymm) (hdef : ∀ y, y ≠ 0 → 0 < y ⬝ᵥ Q *ᵥ y) (b : ι → ℤ) :
    ∃ N : ℕ, ∀ n : ι → ℕ,
      (fun i => (n i : ℤ)) ⬝ᵥ Q *ᵥ (fun i => (n i : ℤ)) ≤ 2 * b ⬝ᵥ (fun i => (n i : ℤ)) →
        ∀ i, n i ≤ N := by
  have hd : Q.det ≠ 0 := fun h => by
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := hdef v hv
    rw [h0, dotProduct_zero] at this
    exact lt_irrefl _ this
  set D := Q.det
  let y : ι → ι → ℤ := fun i => Q.adjugate *ᵥ Pi.single i 1
  have hy : ∀ i, Q *ᵥ y i = D • Pi.single i 1 := fun i => by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  let c : ι → ℤ := fun i => y i ⬝ᵥ Q *ᵥ y i
  have hc : ∀ i, 0 < c i := fun i => hdef _ fun h => by
    have := congrFun (hy i) i
    rw [h, mulVec_zero] at this
    simp at this
    exact hd this.symm
  have key : ∀ (x : ι → ℤ) i, x i ^ 2 ≤ c i * (x ⬝ᵥ Q *ᵥ x) := fun x i => by
    have h1 : x ⬝ᵥ Q *ᵥ y i = D * x i := by
      rw [hy, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
    have h2 : y i ⬝ᵥ Q *ᵥ x = D * x i := by
      rw [← h1, dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    have hexp : (c i • x - (D * x i) • y i) ⬝ᵥ Q *ᵥ (c i • x - (D * x i) • y i) =
        c i * (c i * (x ⬝ᵥ Q *ᵥ x) - (D * x i) ^ 2) := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2]
      ring
    have hnn : 0 ≤ (c i • x - (D * x i) • y i) ⬝ᵥ Q *ᵥ (c i • x - (D * x i) • y i) := by
      by_cases h : c i • x - (D * x i) • y i = 0
      · rw [h, zero_dotProduct]
      · exact (hdef _ h).le
    rw [hexp] at hnn
    calc x i ^ 2 ≤ D ^ 2 * x i ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) ((one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hd))
      _ ≤ _ := by nlinarith [nonneg_of_mul_nonneg_right hnn (hc i)]
  obtain ⟨C', hC'⟩ : ∃ C' : ℤ, ∀ i, c i ≤ C' :=
    ⟨∑ i, c i, fun i => Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)⟩
  refine ⟨(2 * C' * ∑ j, |b j|).toNat, fun n hn i => ?_⟩
  have : Nonempty ι := ⟨i⟩
  obtain ⟨a, ha⟩ := Finite.exists_max n
  refine (ha i).trans ?_
  rcases Nat.eq_zero_or_pos (n a) with h0 | h0
  · omega
  have hb : b ⬝ᵥ (fun j => (n j : ℤ)) ≤ (∑ j, |b j|) * n a := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul (le_abs_self _) (Int.ofNat_le.2 (ha j))
      (Int.natCast_nonneg _) (abs_nonneg _)
  have h := key (fun j => (n j : ℤ)) a
  have hpos : (0 : ℤ) < n a := mod_cast h0
  have hB : 0 ≤ ∑ j, |b j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h' : (n a : ℤ) * n a ≤ (2 * C' * ∑ j, |b j|) * n a := by
    nlinarith [hC' a, hc a, mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hb
      two_pos.le)) (hc a).le, mul_nonneg hB hpos.le]
  have := le_of_mul_le_mul_right h' hpos
  omega

namespace Shapovalov

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]
  (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) [Fact (∀ i, α i ∈ Λ)]
  (μ : Module.Dual ℂ 𝔥) (m : ι → ℕ)

theorem wtInt_cons (i j : ι) (u : List ι) :
    wtInt B α m i (j :: u) = wtInt B α m i u - cartanInt B α i j := by
  simp [wtInt]
  ring

/-- All values of the weights at the support of `x` on the coroot of `α i` are `z`. -/
def IsEigen (i : ι) (z : ℤ) (x : List ι → ℂ⟦X⟧) : Prop :=
  ∀ u, x u ≠ 0 → wtInt B α m i u = z

variable {B α m} {i : ι} {z : ℤ} {x : List ι → ℂ⟦X⟧}

theorem IsEigen.opE_self (h : IsEigen B α m i z x) : IsEigen B α m i (z + 2) (opE i x) := by
  intro u hu
  have := h (i :: u) hu
  rw [wtInt_cons, cartanInt, dif_pos rfl] at this
  omega

theorem IsEigen.pow_opE (h : IsEigen B α m i z x) (s : ℕ) :
    IsEigen B α m i (z + 2 * s) ((opE i ^ s) x) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact ih.opE_self

variable {μ} (hm : ∀ i, corootForm B α i μ = m i)

include Λ hm in
theorem IsEigen.opF_self (h : IsEigen B α m i z x) :
    IsEigen B α m i (z - 2) (opF B α m i x) := by
  classical
  intro u hu
  by_contra hne
  have e : opDiag α μ (fun l => if corootForm B α i l = (z : ℂ) then 1 else 0) x = x := by
    funext w
    rw [opDiag_apply, corootForm_wt B α Λ hm]
    by_cases hw : x w = 0
    · simp [hw]
    · rw [if_pos (by rw [h w hw]), one_mul]
  have := opF_opDiag B α μ m i (fun l => if corootForm B α i l = (z : ℂ) then 1 else 0) x u
  rw [e, if_neg, zero_mul] at this
  · exact hu this
  · rw [map_add, corootForm_wt B α Λ hm, corootForm_root (Λ := Λ)]
    intro h'
    have : ((wtInt B α m i u + 2 : ℤ) : ℂ) = z := by push_cast; exact h'
    exact hne (by have := Int.cast_injective this; omega)

include Λ hm in
theorem IsEigen.pow_opF (h : IsEigen B α m i z x) (s : ℕ) :
    IsEigen B α m i (z - 2 * s) ((opF B α m i ^ s) x) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, mul_add, mul_one, ← sub_sub]
    exact ih.opF_self Λ hm

theorem IsEigen.opE_opF_self (h : IsEigen B α m i z x) :
    opE i (opF B α m i x) = opF B α m i (opE i x) + qInt (qi B α i) z • x := by
  funext u
  rw [opE_opF, if_pos rfl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, comScalar]
  by_cases hu : x u = 0
  · simp [hu]
  · rw [h u hu]

include Λ hm in
theorem IsEigen.opE_pow_opF (h : IsEigen B α m i z x) (k : ℕ) :
    opE i ((opF B α m i ^ (k + 1)) x) = (opF B α m i ^ (k + 1)) (opE i x) +
      (∑ s ∈ Finset.range (k + 1), qInt (qi B α i) (z - 2 * s)) • (opF B α m i ^ k) x := by
  induction k with
  | zero => simpa using h.opE_opF_self
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, (h.pow_opF Λ hm (k + 1)).opE_opF_self, ih, map_add,
      map_smul, Finset.sum_range_succ _ (k + 1), add_smul, ← Module.End.mul_apply, ← pow_succ',
      ← Module.End.mul_apply (opF B α m i) (opF B α m i ^ k), ← pow_succ', add_assoc]

theorem IsEigen.pow_opE_opF (h : IsEigen B α m i z x) (p : ℕ) :
    (opE i ^ (p + 1)) (opF B α m i x) = opF B α m i ((opE i ^ (p + 1)) x) +
      (∑ s ∈ Finset.range (p + 1), qInt (qi B α i) (z + 2 * s)) • (opE i ^ p) x := by
  induction p with
  | zero => simpa using h.opE_opF_self
  | succ p ih =>
    rw [pow_succ' (opE i) (p + 1), Module.End.mul_apply, ih, map_add, map_smul,
      (h.pow_opE (p + 1)).opE_opF_self, Finset.sum_range_succ _ (p + 1), add_smul,
      pow_succ' (opE i) p]
    simp only [Module.End.mul_apply]
    abel

include Λ hm in
/-- A vector that is killed by too small a power of `E i` has an infinite string downwards. -/
theorem IsEigen.pow_opF_ne_zero {p : ℕ} (h : IsEigen B α m i z x) (hp : (p : ℤ) + z < 0)
    (hne : (opE i ^ p) x ≠ 0) (h0 : (opE i ^ (p + 1)) x = 0) (r : ℕ) :
    (opF B α m i ^ r) x ≠ 0 := by
  induction r generalizing x z p with
  | zero =>
    intro hx
    rw [pow_zero, Module.End.one_apply] at hx
    exact hne (by rw [hx, map_zero])
  | succ r ih =>
    have key := h.pow_opE_opF p
    rw [h0, map_zero, zero_add] at key
    rw [pow_succ, Module.End.mul_apply]
    refine ih (p := p + 1) (h.opF_self Λ hm) (by push_cast; omega) ?_ ?_
    · rw [key]
      refine smul_ne_zero (fun hs => ?_) hne
      have hcc := congrArg constantCoeff hs
      rw [map_sum, map_zero, Finset.sum_congr rfl fun s _ => constantCoeff_qInt _ _,
        ← Int.cast_sum, Int.cast_eq_zero] at hcc
      have : ∀ q : ℕ, ∑ s ∈ Finset.range (q + 1), (z + 2 * (s : ℤ)) = (q + 1) * (z + q) := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq => rw [Finset.sum_range_succ, ihq]; push_cast; ring
      rw [this] at hcc
      rcases mul_eq_zero.1 hcc with h1 | h1 <;> omega
    · rw [pow_succ', Module.End.mul_apply, key, map_smul, ← Module.End.mul_apply, ← pow_succ', h0,
        smul_zero]

variable (B α m)

omit [IsCartanForm B α] [DecidableEq ι] in
/-- A function killed by all the `E i` with value zero on the empty word is zero. -/
theorem eq_zero_of_opE_eq_zero {f : List ι → ℂ⟦X⟧} (hE : ∀ a, opE a f = 0) (h0 : f [] = 0) :
    f = 0 :=
  funext fun u => match u with
    | [] => h0
    | a :: u => congrFun (hE a) u

include Λ hm in
/-- `F i ^ (m i + 1)` kills the highest vector. -/
theorem pow_opF_vac (i : ι) : (opF B α m i ^ (m i + 1)) (vac (ι := ι)) = 0 := by
  have hz : IsEigen B α m i (m i) (vac (ι := ι)) := fun u hu => by
    by_cases h : u = []
    · simp [h, wtInt]
    · simp [vac, h] at hu
  refine eq_zero_of_opE_eq_zero (fun a => ?_) (by rw [pow_succ', Module.End.mul_apply, opF_nil])
  by_cases ha : a = i
  · subst ha
    rw [hz.opE_pow_opF Λ hm, opE_vac, map_zero, zero_add]
    have hs : ∑ s ∈ Finset.range (m a + 1), qInt (qi B α a) ((m a : ℤ) - 2 * s) = 0 := by
      have h := Finset.sum_range_reflect
        (fun s : ℕ => qInt (qi B α a) ((m a : ℤ) - 2 * s)) (m a + 1)
      rw [Finset.sum_congr rfl fun s hs => show qInt (qi B α a) ((m a : ℤ) -
          2 * ((m a + 1 - 1 - s : ℕ) : ℤ)) = -qInt (qi B α a) ((m a : ℤ) - 2 * s) by
        rw [← qInt_neg]
        have := Finset.mem_range.1 hs
        congr 1
        omega, Finset.sum_neg_distrib, neg_eq_iff_add_eq_zero, ← two_mul] at h
      exact (mul_eq_zero.1 h).resolve_left fun h2 =>
        two_ne_zero (α := ℂ) (C_injective (by rw [map_ofNat, map_zero]; exact h2))
    rw [hs, zero_smul]
  · have hc : ∀ f, opE a (opF B α m i f) = opF B α m i (opE a f) := fun f => funext fun u => by
      rw [opE_opF, if_neg ha, add_zero]
    suffices ∀ k, opE a ((opF B α m i ^ k) (vac (ι := ι))) = 0 from this _
    intro k
    induction k with
    | zero => simp [opE_vac]
    | succ k ih => rw [pow_succ', Module.End.mul_apply, hc, ih, map_zero]

include Λ hm in
/-- Every product of lowering operators on the highest vector is killed by a power of `F i`. -/
theorem exists_pow_opF_wordVec (i : ι) (w : List ι) :
    ∃ N, (opF B α m i ^ N) (wordVec B α m w) = 0 := by
  induction w with
  | nil => exact ⟨_, pow_opF_vac B α Λ m hm i⟩
  | cons j w ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hji : j = i
    · subst hji
      refine ⟨N, ?_⟩
      rw [wordVec, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hN,
        map_zero]
    set n := serreExp B α i j
    suffices ∀ N v, (opF B α m i ^ N) v = 0 → (opF B α m i ^ (n + N)) (opF B α m j v) = 0 from
      ⟨n + N, this N _ hN⟩
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
      intro v hv
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, pow_zero, Module.End.one_apply] at hv
        simp [hv]
      have hS := LinearMap.congr_fun (qSerre_opF B α Λ hm (Ne.symm hji)) v
      rw [qSerre, LinearMap.sum_apply, Finset.sum_range_succ', LinearMap.zero_apply] at hS
      simp only [pow_zero, qBinomial, mul_one, Nat.sub_zero, one_smul, Module.End.mul_apply,
        LinearMap.smul_apply] at hS
      rw [add_comm n N, pow_add, Module.End.mul_apply, eq_neg_of_add_eq_zero_right hS, map_neg,
        map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [map_smul, ← Module.End.mul_apply (opF B α m i ^ N), ← pow_add]
      rcases le_or_gt N (k + 1) with hkN | hkN
      · have : (opF B α m i ^ (k + 1)) v = 0 := by
          rw [← Nat.sub_add_cancel hkN, pow_add, Module.End.mul_apply, hv, map_zero]
        rw [this, map_zero, map_zero, smul_zero]
      · have hk2 : (opF B α m i ^ (N - (k + 1))) ((opF B α m i ^ (k + 1)) v) = 0 := by
          rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hkN.le, hv]
        have := IH (N - (k + 1)) (by omega) _ hk2
        rw [show N + (n - (k + 1)) = n + (N - (k + 1)) by omega, this, smul_zero]

variable (μ)

/-- A product of lowering operators is supported on the words of its weight. -/
theorem wt_eq_of_wordVec_ne_zero {w u : List ι} (h : wordVec B α m w u ≠ 0) :
    wt α μ u = wt α μ w := by
  classical
  by_contra hne
  have e := congrFun (opDiag_wordVec B α μ m (fun l => if l = wt α μ w then 0 else 1) w) u
  rw [opDiag_apply, if_neg hne, one_mul, if_pos rfl, zero_smul, Pi.zero_apply] at e
  exact h e

variable {μ}

omit [Fact (∀ i, α i ∈ Λ)] [DecidableEq ι] in
theorem opE_pow_apply (k : ℕ) (f : List ι → ℂ⟦X⟧) (i : ι) (u : List ι) :
    (opE i ^ k) f u = f (List.replicate k i ++ u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, opE_apply, ih, List.replicate_succ', List.append_assoc,
      List.singleton_append]

include Λ hm in
/-- **A negative weight on a coroot is reflected upwards.** -/
theorem pow_opE_wordVec_ne_zero (i : ι) (w : List ι) (hw : wordVec B α m w ≠ 0) {k : ℕ}
    (hk : (k : ℤ) + wtInt B α m i w ≤ 0) : (opE i ^ k) (wordVec B α m w) ≠ 0 := by
  classical
  intro h0
  have heig : IsEigen B α m i (wtInt B α m i w) (wordVec B α m w) := fun u hu => by
    have := congrArg (corootForm B α i) (wt_eq_of_wordVec_ne_zero B α μ m hu)
    rw [corootForm_wt B α Λ hm, corootForm_wt B α Λ hm] at this
    exact Int.cast_injective this
  have hex : ∃ q, (opE i ^ q) (wordVec B α m w) = 0 := ⟨k, h0⟩
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    hw (by simpa [h] using Nat.find_spec hex)
  obtain ⟨N, hN⟩ := exists_pow_opF_wordVec B α Λ m hm i w
  have hle : p + 1 ≤ k := hp ▸ Nat.find_min' hex h0
  exact heig.pow_opF_ne_zero Λ hm (p := p) (by omega)
    (Nat.find_min hex (hp ▸ Nat.lt_succ_self p)) (hp ▸ Nat.find_spec hex) N hN

section Finite

variable [Fintype ι] {s : ι → ℤ} (hs : ∀ i, 0 < s i)
  (hsymm : ∀ i j, s i * cartanInt B α i j = s j * cartanInt B α j i)
  (hdef : ∀ y : ι → ℤ, y ≠ 0 → 0 < ∑ i, ∑ j, s i * cartanInt B α i j * (y i * y j))

theorem wtInt_eq_sum (i : ι) (u : List ι) :
    wtInt B α m i u = (m i : ℤ) - ∑ j, cartanInt B α i j * (u.count j : ℤ) := by
  induction u with
  | nil => simp [wtInt]
  | cons a u ih =>
    rw [wtInt_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, mul_add, Finset.sum_add_distrib,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_sub]

include B in
omit [Fact (∀ i, α i ∈ Λ)] in
theorem count_eq_of_wt_eq {u w : List ι} (h : wt α μ u = wt α μ w) (j : ι) :
    u.count j = w.count j := by
  have hsum : ∀ u : List ι, (u.map α).sum = ∑ j, (u.count j : ℂ) • α j := fun u => by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, Nat.cast_add, add_smul,
        Finset.sum_add_distrib, ← ih, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_comm]
  simp only [wt, sub_right_inj, hsum] at h
  have := Fintype.linearIndependent_iff.1 (IsCartanForm.linearIndependent (B := B) (α := α))
    (fun j => (u.count j : ℂ) - w.count j)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) j
  exact_mod_cast sub_eq_zero.1 this

include Λ hm hs hsymm in
/-- The numbers of letters of a nonzero product satisfy the quadratic inequality. -/
theorem quadratic_le (w : List ι) (hw : wordVec B α m w ≠ 0) :
    ∑ i, ∑ j, s i * cartanInt B α i j * ((w.count i : ℤ) * w.count j) ≤
      2 * ∑ i, s i * m i * w.count i := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ L IH =>
    subst hlen
    by_cases hdom : ∀ i, 0 ≤ wtInt B α m i w
    · refine (Finset.sum_le_sum fun i _ => ?_).trans (le_mul_of_one_le_left
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hs i).le (Int.natCast_nonneg _))
          (Int.natCast_nonneg _)) (by norm_num))
      have h := hdom i
      rw [wtInt_eq_sum, sub_nonneg] at h
      calc ∑ j, s i * cartanInt B α i j * ((w.count i : ℤ) * w.count j)
          = s i * (w.count i : ℤ) * ∑ j, cartanInt B α i j * (w.count j : ℤ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ s i * (w.count i : ℤ) * m i :=
            mul_le_mul_of_nonneg_left h (mul_nonneg (hs i).le (Int.natCast_nonneg _))
        _ = _ := by ring
    · push Not at hdom
      obtain ⟨i, hi⟩ := hdom
      obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hi.le
      have hne := pow_opE_wordVec_ne_zero B α Λ m hm i w hw (k := k) (by omega)
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hne
      rw [opE_pow_apply, Pi.zero_apply] at hu
      have hwt := wt_eq_of_wordVec_ne_zero B α μ m hu
      have hcount : ∀ j, (w.count j : ℤ) = u.count j + if i = j then (k : ℤ) else 0 := fun j => by
        rw [← count_eq_of_wt_eq B α hwt j, List.count_append, List.count_replicate]
        by_cases hij : i = j <;> simp [hij, add_comm]
      -- some product is not zero at `u`, and it has the letters of `u`
      obtain ⟨w', hw', hcw'⟩ : ∃ w', wordVec B α m w' ≠ 0 ∧ ∀ j, w'.count j = u.count j := by
        have hmem : (opE i ^ k) (wordVec B α m w) ∈ cyclic B α m := by
          clear hne hu hwt hcount hk
          induction k with
          | zero => exact Submodule.subset_span ⟨w, rfl⟩
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply]
            exact opE_mem_cyclic B α Λ m hm i ih
        by_contra! hno
        have hz : ∀ f ∈ cyclic B α m, f u = 0 := fun f hf => by
          induction hf using Submodule.span_induction with
          | mem g hg =>
            obtain ⟨w', rfl⟩ := hg
            by_contra hg
            obtain ⟨j, hj⟩ := hno w' fun h => hg (by rw [h]; rfl)
            exact hj (count_eq_of_wt_eq B α (wt_eq_of_wordVec_ne_zero B α μ m hg) j).symm
          | zero => rfl
          | add a b _ _ ha hb => rw [Pi.add_apply, ha, hb, add_zero]
          | smul r a _ ha => rw [Pi.smul_apply, ha, smul_zero]
        exact hu (by simpa [opE_pow_apply] using hz _ hmem)
      have hlen : w'.length < w.length := by
        have h1 : ∀ v : List ι, (v.length : ℤ) = ∑ j, (v.count j : ℤ) := fun v => by
          induction v with
          | nil => simp
          | cons a v ih => simp [List.count_cons, Finset.sum_add_distrib, ← ih]
        have h2 := h1 w
        rw [Finset.sum_congr rfl fun j _ => hcount j, Finset.sum_add_distrib, Finset.sum_ite_eq,
          if_pos (Finset.mem_univ _), ← Finset.sum_congr rfl fun j _ => congrArg Nat.cast (hcw' j),
          ← h1] at h2
        omega
      have hIH := IH _ hlen w' hw' rfl
      simp only [hcw'] at hIH
      have hsplit : ∀ g : ι → ℤ,
          ∑ a, g a * (w.count a : ℤ) = (∑ a, g a * (u.count a : ℤ)) + g i * k := fun g => by
        simp only [hcount, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      have hquad : ∀ f : ι → ℤ, ∑ a, ∑ b, s a * cartanInt B α a b * (f a * f b) =
          ∑ a, (s a * ∑ b, cartanInt B α a b * f b) * f a := fun f =>
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      have hsym : ∑ a, s a * cartanInt B α a i * (u.count a : ℤ) =
          s i * ∑ j, cartanInt B α i j * (u.count j : ℤ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hsymm a i]; ring
      have h2 : cartanInt B α i i = 2 := by rw [cartanInt, dif_pos rfl]
      rw [wtInt_eq_sum, hsplit, h2] at hk
      rw [hquad] at hIH
      rw [hquad, hsplit, hsplit, h2, hsplit fun a => s a * (m a : ℤ)]
      have he : ∀ a, (s a * ∑ b, cartanInt B α a b * (w.count b : ℤ)) * (u.count a : ℤ) =
          (s a * ∑ b, cartanInt B α a b * (u.count b : ℤ)) * (u.count a : ℤ) +
            (s a * cartanInt B α a i * (u.count a : ℤ)) * k := fun a => by rw [hsplit]; ring
      rw [Finset.sum_congr rfl fun a _ => he a, Finset.sum_add_distrib, ← Finset.sum_mul, hsym,
        show ∑ j, cartanInt B α i j * (u.count j : ℤ) = (m i : ℤ) - k by linarith]
      linarith

include Λ hm hs hsymm hdef in
/-- **Only finitely many products are nonzero.** -/
theorem finite_wordVec_ne_zero : {w : List ι | wordVec B α m w ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_bound_of_posDef (Q := Matrix.of fun i j => s i * cartanInt B α i j)
    (Matrix.IsSymm.ext fun i j => hsymm j i)
    (fun y hy => by
      refine (hdef y hy).trans_eq ?_
      simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun i => s i * m i)
  refine (List.finite_length_le ι (Fintype.card ι * N)).subset fun w hw => ?_
  have h := hN (fun i => w.count i) (le_of_eq_of_le ?_ (quadratic_le B α Λ m hm hs hsymm w hw))
  · have hlen : w.length = ∑ j, w.count j := by
      clear h hw
      induction w with
      | nil => simp
      | cons a v ih => simp [List.count_cons, Finset.sum_add_distrib, ← ih]
    change w.length ≤ _
    rw [hlen]
    exact (Finset.sum_le_sum fun j _ => h j).trans (by simp)
  · simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include Λ hm hs hsymm hdef in
theorem finite_cyclic : Module.Finite ℂ⟦X⟧ (cyclic B α m) := by
  refine Module.Finite.iff_fg.2 ⟨(((finite_wordVec_ne_zero B α Λ m hm hs hsymm hdef).image
    (wordVec B α m)).toFinset), le_antisymm ?_ ?_⟩
  · rw [Set.Finite.coe_toFinset, Submodule.span_le]
    rintro _ ⟨w, -, rfl⟩
    exact Submodule.subset_span ⟨w, rfl⟩
  · rw [cyclic, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    by_cases h : wordVec B α m w = 0
    · rw [h]; exact zero_mem _
    · exact Submodule.subset_span (by simpa using ⟨w, h, rfl⟩)

end Finite

section Rep

variable (hμ : μ ∈ Λ) (hfin : Module.Finite ℂ⟦X⟧ (cyclic B α m))

theorem opDiag_mem_cyclic (g : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) {f : List ι → ℂ⟦X⟧}
    (hf : f ∈ cyclic B α m) : opDiag α μ g f ∈ cyclic B α m := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    rw [opDiag_wordVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The action of the Cartan subalgebra on the span. -/
def cyclicH (μ : Module.Dual ℂ 𝔥) :
    𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ (cyclic B α m) where
  toFun x := (opDiag α μ fun l => C (l x)).restrict fun _ hf => opDiag_mem_cyclic B α m _ hf
  map_add' x y := LinearMap.ext fun _ => Subtype.ext (LinearMap.congr_fun (map_add (opH α μ) x y) _)
  map_smul' a x := LinearMap.ext fun _ =>
    Subtype.ext (LinearMap.congr_fun (map_smulₛₗ (opH α μ) a x) _)

theorem coe_qSerre_restrict {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {p : Submodule ℂ⟦X⟧ M}
    {a b : Module.End ℂ⟦X⟧ M} (ha : ∀ x ∈ p, a x ∈ p) (hb : ∀ x ∈ p, b x ∈ p) (v : ℂ⟦X⟧ˣ) (k : ℕ)
    (x : p) : (qSerre ℂ⟦X⟧ v k (a.restrict ha) (b.restrict hb) x : M) =
      qSerre ℂ⟦X⟧ v k a b (x : M) := by
  simp only [qSerre, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, LinearMap.smul_apply,
    SetLike.val_smul, Module.End.mul_apply, Module.End.pow_restrict _ ha,
    LinearMap.coe_restrict_apply]

omit [Fact (∀ i, α i ∈ Λ)] in
theorem weightSpace_cyclicH_eq {l : Module.Dual ℂ 𝔥} {f : cyclic B α m}
    (hf : f ∈ weightSpace (cyclicH B α m μ) l) {u : List ι} (hu : f.1 u ≠ 0) : wt α μ u = l := by
  refine LinearMap.ext fun x => ?_
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hf
  exact C_injective (mul_right_cancel₀ hu (congrFun (congrArg Subtype.val (hf x)) u))

/-- **The representation of the weight `μ`.** -/
def rep : HadicWeightRep Λ B α :=
  haveI := hfin
  { M := cyclic B α m
    H := cyclicH B α m μ
    E := fun i => (opE i).restrict fun _ hf => opE_mem_cyclic B α Λ m hm i hf
    F := fun i => (opF B α m i).restrict fun _ hf => opF_mem_cyclic B α m i hf
    K := fun ν => (opK B α μ ν).restrict fun _ hf => opDiag_mem_cyclic B α m _ hf
    iSup_weightSpace := by
      rw [eq_top_iff]
      rintro ⟨f, hf⟩ -
      induction hf using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨w, rfl⟩ := hu
        refine Submodule.mem_iSup_of_mem (wt α μ w) ?_
        simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
        exact fun x => Subtype.ext (opDiag_wordVec B α μ m (fun l => C (l x)) w)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul r a _ ha => exact Submodule.smul_mem _ r ha
    mem_of_weightSpace_ne_bot := fun l hl => by
      obtain ⟨f, hf, hne⟩ := (Submodule.ne_bot_iff _).1 hl
      obtain ⟨u, hu⟩ := Function.ne_iff.1 fun h => hne (Subtype.ext h)
      rw [← weightSpace_cyclicH_eq B α m hf hu, wt]
      exact sub_mem hμ (list_sum_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact (Fact.out : ∀ i, α i ∈ Λ) i)
    K_apply := fun ν l f hf => Subtype.ext <| funext fun u => by
      change (hadicPow (pairing B (wt α μ u) ν) : ℂ⟦X⟧) * f.1 u = _ * f.1 u
      by_cases hu : f.1 u = 0
      · simp [hu]
      · rw [weightSpace_cyclicH_eq B α m hf hu]
    lie_H_E := fun x i => LinearMap.ext fun f =>
      Subtype.ext (LinearMap.congr_fun (opH_commutator_opE α μ x i) f.1)
    lie_H_F := fun x i => LinearMap.ext fun f =>
      Subtype.ext (LinearMap.congr_fun (opH_commutator_opF B α μ m x i) f.1)
    lie_E_F := fun i j => LinearMap.ext fun f => Subtype.ext <| by
      have h := LinearMap.congr_fun (lie_opE_opF B α Λ hm i j) f.1
      split_ifs with hij
      · rw [if_pos hij] at h; exact h
      · rw [if_neg hij] at h; exact h
    serre_E := fun i j hij n hn => LinearMap.ext fun f => Subtype.ext <| by
      rw [eq_serreExp B α Λ hij hn, coe_qSerre_restrict, qSerre_opE_apply B α Λ m hm hij f.2]
      rfl
    serre_F := fun i j hij n hn => LinearMap.ext fun f => Subtype.ext <| by
      rw [eq_serreExp B α Λ hij hn, coe_qSerre_restrict, qSerre_opF B α Λ hm hij]
      rfl }

/-- The highest vector of the representation. -/
def repVec : (rep B α Λ m hm hμ hfin).M :=
  (⟨vac, Submodule.subset_span ⟨[], rfl⟩⟩ : cyclic B α m)

theorem isGeneratedBy_repVec : IsGeneratedBy (rep B α Λ m hm hμ hfin) μ (repVec B α Λ m hm hμ hfin)
    where
  mem := by
    simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    exact fun x => Subtype.ext <|
      (opDiag_wordVec B α μ m (fun l => C (l x)) []).trans (by rw [wt_nil]; rfl)
  E_eq_zero i := Subtype.ext (opE_vac i)
  span_eq_top := by
    rw [eq_top_iff]
    rintro ⟨f, hf⟩ -
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, rfl⟩ := hu
      refine Submodule.subset_span ⟨w, Subtype.ext ?_⟩
      induction w with
      | nil => rfl
      | cons j w ih => exact congrArg (opF B α m j) ih
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha

theorem repVec_ne_zero : repVec B α Λ m hm hμ hfin ≠ 0 := fun h =>
  one_ne_zero (congrFun (congrArg Subtype.val h) [])

end Rep

end Shapovalov

open Shapovalov in
/-- **Lifts of dominant weights.** For a Cartan matrix symmetrised by positive integers to a
positive definite matrix every allowed weight with natural values on the coroots is the weight of
the generator of a generated representation. -/
theorem exists_isGeneratedBy_of_natural {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type}
    [DecidableEq ι] [Fintype ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
    [Fact (∀ i, α i ∈ Λ)] {a : ι → ι → ℤ} (ha : ∀ i j, corootForm B α i (α j) = (a i j : ℂ))
    {s : ι → ℤ} (hs : ∀ i, 0 < s i) (hsymm : ∀ i j, s i * a i j = s j * a j i)
    (hdef : ∀ y : ι → ℤ, y ≠ 0 → 0 < ∑ i, ∑ j, s i * a i j * (y i * y j))
    {μ : Module.Dual ℂ 𝔥} (hμ : μ ∈ Λ) (hnat : ∀ i, ∃ k : ℕ, corootForm B α i μ = k) :
    ∃ (W : HadicWeightRep Λ B α) (v : W.M), IsGeneratedBy W μ v ∧ v ≠ 0 := by
  choose m hm using hnat
  have e : ∀ i j, cartanInt B α i j = a i j := fun i j =>
    Int.cast_injective (α := ℂ) (by rw [← corootForm_cartanInt B α Λ, ha])
  have hfin := finite_cyclic B α Λ m hm hs (fun i j => by rw [e, e, hsymm])
    (fun y hy => by simp only [e]; exact hdef y hy)
  exact ⟨rep B α Λ m hm hμ hfin, repVec B α Λ m hm hμ hfin, isGeneratedBy_repVec B α Λ m hm hμ hfin,
    repVec_ne_zero B α Λ m hm hμ hfin⟩

end DefectTQFT.FockRosly
