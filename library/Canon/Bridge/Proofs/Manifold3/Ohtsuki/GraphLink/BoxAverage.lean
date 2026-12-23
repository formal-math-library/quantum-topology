/-
Boxes along a matching of slots, averaged over mirror images and alternated over forgotten strands.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.PureWeights
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.MatchingSymmetry
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotLinear
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure

/-!
# The mirror average of boxes along a matching

One strand is taken for each pair of a perfect matching of the slots of `n` boxes, none of the
pairs inside one box, and each box is taken with both signs. The signed sum over the signs of the
alternating sums over forgotten strands is, modulo the next step of the Y-graph filtration, a
non-zero multiple of the configuration of the matching: a forgotten strand makes some box trivial
modulo weight two, and the boxes left give the configuration whose meridians link as the matching.

## Main results

* `Canon.BraidGroup.forgetStrands_tripleBox`
* `Canon.BraidGroup.exists_smul_matchingBracket_sub_mem`
-/

noncomputable section

open MonoidAlgebra
open scoped commutatorElement

namespace Canon

/-! ### Products in the filtration by weight -/

variable {G : Type*} [Group G] {N : ℕ → Subgroup G}

/-- The weight submodules decrease with the weight. -/
theorem weightSubmodule_antitone : Antitone (weightSubmodule ℚ N) := fun _ _ hij =>
  Submodule.span_mono fun _ ⟨l, hl, hw, ha⟩ => ⟨l, hl, hij.trans hw, ha⟩

/-- The unit has weight zero. -/
theorem one_mem_weightSubmodule : (1 : MonoidAlgebra ℚ G) ∈ weightSubmodule ℚ N 0 :=
  augmentationProd_mem [] (by simp) le_rfl

/-- An element of the `r`th subgroup minus one has weight `r`. -/
theorem of_sub_one_mem_weightSubmodule {r : ℕ} {x : G} (hx : x ∈ N r) :
    of ℚ G x - 1 ∈ weightSubmodule ℚ N r := by
  have h := augmentationProd_mem (R := ℚ) (N := N) [(r, x)] (by simpa using hx) (w := r) (by simp)
  simpa [augmentationProd] using h

/-- Weights add under multiplication. -/
theorem mul_mem_weightSubmodule {i j : ℕ} {a b : MonoidAlgebra ℚ G}
    (ha : a ∈ weightSubmodule ℚ N i) (hb : b ∈ weightSubmodule ℚ N j) :
    a * b ∈ weightSubmodule ℚ N (i + j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, hw, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l', hl', hw', rfl⟩ := hb
      rw [← augmentationProd_append, ← List.map_append]
      refine augmentationProd_mem _ (fun p hp => ?_)
        (by rw [List.map_append, List.sum_append]; omega)
      rcases List.mem_append.1 hp with hp | hp
      exacts [hl p hp, hl' p hp]
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb
  | zero => simp
  | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- The difference of two elements whose quotient has weight `r` has weight `r`. -/
theorem of_sub_of_mem_weightSubmodule {r : ℕ} {a c : G} (h : a * c⁻¹ ∈ N r)
    (hc : of ℚ G c ∈ weightSubmodule ℚ N 0) :
    of ℚ G a - of ℚ G c ∈ weightSubmodule ℚ N r := by
  have e : of ℚ G a - of ℚ G c = (of ℚ G (a * c⁻¹) - 1) * of ℚ G c := by
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right]
  rw [e]
  simpa using mul_mem_weightSubmodule (of_sub_one_mem_weightSubmodule h) hc

/-- Products of factors of weight one see each factor modulo weight two. -/
theorem prod_sub_prod_mem_weightSubmodule : ∀ {n : ℕ} (f g : Fin n → MonoidAlgebra ℚ G),
    (∀ v, f v ∈ weightSubmodule ℚ N 1) → (∀ v, g v ∈ weightSubmodule ℚ N 1) →
    (∀ v, f v - g v ∈ weightSubmodule ℚ N 2) →
    (List.ofFn f).prod ∈ weightSubmodule ℚ N n ∧
      (List.ofFn f).prod - (List.ofFn g).prod ∈ weightSubmodule ℚ N (n + 1)
  | 0, _, _, _, _, _ => by simp [one_mem_weightSubmodule]
  | n + 1, f, g, hf, hg, hfg => by
    obtain ⟨h₁, h₂⟩ := prod_sub_prod_mem_weightSubmodule (fun v => f v.succ) (fun v => g v.succ)
      (fun v => hf _) (fun v => hg _) fun v => hfg _
    simp only [List.ofFn_succ, List.prod_cons]
    refine ⟨by simpa [Nat.add_comm 1 n] using mul_mem_weightSubmodule (hf 0) h₁, ?_⟩
    have e : f 0 * (List.ofFn fun v => f v.succ).prod - g 0 * (List.ofFn fun v => g v.succ).prod =
        (f 0 - g 0) * (List.ofFn fun v => f v.succ).prod +
          g 0 * ((List.ofFn fun v => f v.succ).prod - (List.ofFn fun v => g v.succ).prod) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [e]
    refine add_mem ?_ ?_
    · simpa [show 2 + n = n + 1 + 1 by omega] using mul_mem_weightSubmodule (hfg 0) h₁
    · simpa [show 1 + (n + 1) = n + 1 + 1 by omega] using mul_mem_weightSubmodule (hg 0) h₂

/-- The signed sum over the choices of the products of the chosen elements is the product of the
differences. -/
theorem sum_sign_smul_prod_of : ∀ {n : ℕ} (y : Fin n → Bool → G),
    ∑ ε : Fin n → Bool, (∏ v, cond (ε v) (1 : ℚ) (-1)) •
        of ℚ G (List.ofFn fun v => y v (ε v)).prod =
      (List.ofFn fun v => of ℚ G (y v true) - of ℚ G (y v false)).prod
  | 0, y => by simp [← map_one (of ℚ G)]
  | n + 1, y => by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      Fin.cons_zero, Fin.cons_succ, map_mul, Fintype.sum_bool, cond_true, cond_false,
      one_mul, neg_one_mul, neg_smul]
    rw [← sum_sign_smul_prod_of fun v => y v.succ, sub_mul, Finset.mul_sum, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [mul_smul_comm]

/-- A product of multiples is the multiple of the product. -/
theorem prod_ofFn_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (r : R) :
    ∀ {n : ℕ} (f : Fin n → A), (List.ofFn fun v => r • f v).prod = r ^ n • (List.ofFn f).prod
  | 0, _ => by simp
  | n + 1, f => by
    simp only [List.ofFn_succ, List.prod_cons, prod_ofFn_smul r, pow_succ', smul_mul_smul_comm]

namespace BraidGroup

variable {M n : ℕ}

/-- Forgetting strands keeps the lower central series. -/
theorem coe_forgetStrands_mem_pureSeries (U : Finset (Fin M)) {r : ℕ} {g : pureBraidGroup M}
    (h : (g : BraidGroup M) ∈ pureSeries M r) :
    (forgetStrands U g : BraidGroup M) ∈ pureSeries M r := by
  rw [pureSeries, ← Subgroup.top_subtype_lowerCentralSeries] at h
  obtain ⟨y, hy, e⟩ := h
  obtain rfl : y = g := Subtype.ext e
  exact coe_mem_pureSeries (OhtsukiBrunnian.map_mem_series _ hy)

/-- The box as a pure braid. -/
theorem coe_commutator_chosenBand (a b c : Fin M) :
    ((⁅chosenBand a b, chosenBand b c⁆ : pureBraidGroup M) : BraidGroup M) = tripleBox a b c :=
  rfl

/-- Forgetting a leg of a box removes it. -/
theorem forgetStrands_tripleBox {a b c : Fin M} (hab : a ≠ b) (hbc : b ≠ c) {U : Finset (Fin M)}
    (h : a ∈ U ∨ b ∈ U ∨ c ∈ U) :
    forgetStrands U ⁅chosenBand a b, chosenBand b c⁆ = 1 := by
  have hs : ∀ {p}, p ∈ U → forgetStrands U =
      (forgetStrands (U.erase p)).comp (forgetStrand p) := fun {p} hp => by
    conv_lhs => rw [← Finset.insert_erase hp, Finset.insert_eq, Finset.union_comm,
      forgetStrands_union]
    congr 1
  rcases h with h | h | h <;>
    rw [hs h, MonoidHom.comp_apply, map_commutatorElement (forgetStrand _)]
  · rw [(forgetStrand_band (isBand_chosenBand hab) _).1 (Or.inl rfl), commutatorElement_one_left,
      map_one]
  · rw [(forgetStrand_band (isBand_chosenBand hab) _).1 (Or.inr rfl), commutatorElement_one_left,
      map_one]
  · rw [(forgetStrand_band (isBand_chosenBand hbc) _).1 (Or.inr rfl), commutatorElement_one_right,
      map_one]

open Matrix in
/-- Turning meridians over changes the sign of a configuration once for each. -/
theorem slotValue_turn_over (hF : RespectsWeight)
    {C : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ} (hC : C.IsSymm)
    (S : Finset (Fin n × Fin 3)) :
    slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (Matrix.of fun a b => (if a ∈ S then -1 else 1) * (if b ∈ S then -1 else 1) * C a b)) =
      (-1 : ℚ) ^ S.card • slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 C) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, if_false, one_mul, Finset.card_empty, pow_zero, one_smul]
    rfl
  | @insert x S hx ih =>
    set D : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℤ :=
      Matrix.of fun a b => (if a ∈ S then -1 else 1) * (if b ∈ S then -1 else 1) * C a b with hD'
    have hD : D.IsSymm := IsSymm.ext fun a b => by
      simp only [D, Matrix.of_apply, hC.apply]
      ring
    have hzero : slotValue (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0
        (updateRowAndCol D x 0)) = 0 := by
      have := slotValue_row_add hF hD x 0 0
      rwa [add_zero, left_eq_add] at this
    have hsame : updateRowAndCol D x (D x) = D := by
      ext a b
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [updateRowAndCol, ha, hb, hD.apply]
    have hadd := slotValue_row_add hF hD x (D x) (-D x)
    rw [add_neg_cancel, hzero, hsame] at hadd
    rw [Finset.card_insert_of_notMem hx, pow_succ', mul_smul, ← ih, neg_one_smul,
      neg_eq_of_add_eq_zero_right hadd.symm]
    refine (slotValue_congr_offDiag hF (isSymm_updateRowAndCol hD x (-D x)) fun a b hab => ?_).symm
    by_cases ha : a = x
    · subst ha
      simp [updateRowAndCol, D, hx, hab.symm]
      split_ifs <;> simp
    · by_cases hb : b = x
      · subst hb
        simp [updateRowAndCol, D, hx, ha, hC.apply, mul_comm]
        split_ifs <;> simp
      · simp [updateRowAndCol, D, ha, hb]

open Matrix in
/-- Boxes on one strand for each pair of a matching, in the trivial braid with the numbers `1`,
are the configuration of the matching up to sign. -/
theorem exists_boxValue_eq_smul_matchingValue (hF : RespectsWeight)
    {τ : Equiv.Perm (Fin n × Fin 3)} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    (hloop : ∀ a, (τ a).1 ≠ a.1) (t : Fin n → Fin 3 → Fin M)
    (ht : ∀ a b : Fin n × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) :
    ∃ c : ℚ, c ≠ 0 ∧ boxValue (fun _ => 1) 1 t = c • matchingValue τ := by
  classical
  have hinj : ∀ i, Function.Injective fun k => t i k := fun i k l h => by
    rcases (ht (i, k) (i, l)).1 h with h | h
    · exact congrArg Prod.snd h
    · exact absurd (congrArg Prod.fst h) (hloop (i, k))
  set B : Matrix (Fin M) (Fin n × Fin 3) ℤ := legMatrix id fun s => t s.1 s.2 with hB
  have hval : boxValue (fun _ => 1) 1 t =
      slotValue (fromBlocks (1 : Matrix (Fin M) (Fin M) ℤ) B Bᵀ 0) := by
    have h := boxValue_eq_slotValue hF (1 : BraidGroup M) (f := id)
      ⟨fun p => by simp, fun S _ a b (h : a = b) => by rw [h]⟩ Function.surjective_id
      (fun s => t s.1 s.2) hinj (A := (1 : Matrix (Fin M) (Fin M) ℤ)) isSymm_one
      fun x y hxy => by
        rw [crossingCount_eq_zero_of_mem_commutator (one_mem _), Matrix.one_apply_ne hxy, mul_zero]
    rw [← h]
    congr 1
    simp
  rw [hval, slotValue_eq_schur hF isSymm_one (by simp) isSymm_zero]
  set e := Fintype.equivFin (Fin n × Fin 3)
  set S := Finset.univ.filter fun a => e a < e (τ a) with hS
  refine ⟨(-1) ^ S.card, pow_ne_zero _ (by norm_num), ?_⟩
  rw [matchingValue_eq_slotValue, ← slotValue_turn_over hF (isSymm_matchingMatrix hτ) S]
  refine slotValue_congr_offDiag hF ?_ fun a b hab => ?_
  · simp [IsSymm, transpose_mul]
  · have hBB : (Bᵀ * B) a b = if t a.1 a.2 = t b.1 b.2 then 1 else 0 := by
      simp [B, legMatrix, Matrix.mul_apply, eq_comm]
    simp only [inv_one, Matrix.mul_one, zero_sub, Matrix.neg_apply, hBB, ht, hab, false_or,
      matchingMatrix, Matrix.of_apply]
    by_cases hb : τ a = b
    · subst hb
      have hlt : e a ≠ e (τ a) := fun h => hne a (e.injective h).symm
      rcases lt_or_gt_of_ne hlt with h | h <;>
        simp [S, h, h.not_gt, hτ a]
    · simp [hb]

/-- Boxes along a perfect matching of the slots without loops, summed over both signs of each box
and alternated over forgotten strands, give a non-zero multiple of the configuration of the
matching modulo the next step. -/
theorem exists_smul_matchingBracket_sub_mem (hF : RespectsWeight)
    {τ : Equiv.Perm (Fin n × Fin 3)} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    (hloop : ∀ a, (τ a).1 ≠ a.1) (t : Fin n → Fin 3 → Fin M)
    (ht : ∀ a b : Fin n × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (hsurj : ∀ p, ∃ v k, t v k = p) (x : Fin n → Bool → pureBraidGroup M)
    (hx : ∀ v, (x v true : BraidGroup M) * (tripleBox (t v 0) (t v 1) (t v 2))⁻¹ ∈ pureSeries M 2 ∧
      (x v false : BraidGroup M) * tripleBox (t v 0) (t v 1) (t v 2) ∈ pureSeries M 2) :
    ∃ c : ℚ, c ≠ 0 ∧ classMap M (fun _ => 1) (∑ ε : Fin n → Bool,
        (∏ v, cond (ε v) (1 : ℚ) (-1)) •
          forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod) -
        c • matchingBracket τ ∈ yGraphFiltration ℚ (n + 1) := by
  obtain ⟨c, hc, hbox⟩ := exists_boxValue_eq_smul_matchingValue hF hτ hne hloop t ht
  have hdist : ∀ v, t v 0 ≠ t v 1 ∧ t v 1 ≠ t v 2 := fun v => by
    have hinj : Function.Injective fun k => t v k := fun k l h => by
      rcases (ht (v, k) (v, l)).1 h with h | h
      · exact congrArg Prod.snd h
      · exact absurd (congrArg Prod.fst h) (hloop (v, k))
    exact ⟨hinj.ne (by simp), hinj.ne (by simp)⟩
  set box : Fin n → pureBraidGroup M := fun v =>
    ⁅chosenBand (t v 0) (t v 1), chosenBand (t v 1) (t v 2)⁆ with hbox'
  set N := pureSeries M
  set y : Finset (Fin M) → Fin n → Bool → BraidGroup M := fun U v b =>
    (forgetStrands U (x v b) : BraidGroup M)
  set d : Finset (Fin M) → Fin n → MonoidAlgebra ℚ (BraidGroup M) := fun U v =>
    of ℚ _ (y U v true) - of ℚ _ (y U v false)
  set g : Finset (Fin M) → Fin n → MonoidAlgebra ℚ (BraidGroup M) := fun U v =>
    (2 : ℚ) • (of ℚ _ (forgetStrands U (box v) : BraidGroup M) - 1)
  -- the sum over the signs is a product
  have hsum : ∑ ε : Fin n → Bool, (∏ v, cond (ε v) (1 : ℚ) (-1)) •
      forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod =
        ∑ U ∈ Finset.univ.powerset, (-1 : ℚ) ^ U.card • (List.ofFn (d U)).prod := by
    simp only [forgetSum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [d]
    rw [← sum_sign_smul_prod_of, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [smul_comm, map_list_prod, List.map_ofFn, Subgroup.val_list_prod, List.map_ofFn]
    rfl
  have hzero : ∀ z : BraidGroup M, z ∈ N 1 → of ℚ _ z ∈ weightSubmodule ℚ N 0 := fun z hz => by
    simpa using add_mem (weightSubmodule_antitone zero_le_one (of_sub_one_mem_weightSubmodule hz))
      one_mem_weightSubmodule
  -- each factor modulo weight two
  have hfac : ∀ U v, d U v ∈ weightSubmodule ℚ N 1 ∧ g U v ∈ weightSubmodule ℚ N 1 ∧
      d U v - g U v ∈ weightSubmodule ℚ N 2 := fun U v => by
    have hb1 : (box v : BraidGroup M) ∈ N 1 := tripleBox_mem _ _ _
    set z : BraidGroup M := (forgetStrands U (box v) : BraidGroup M)
    have hz : z ∈ N 1 := coe_forgetStrands_mem_pureSeries U hb1
    have ha : y U v true * z⁻¹ ∈ N 2 := by
      have := coe_forgetStrands_mem_pureSeries U (g := x v true * (box v)⁻¹) (r := 2)
        (by rw [Subgroup.coe_mul, Subgroup.coe_inv]; exact (hx v).1)
      rwa [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at this
    have hb : y U v false * z⁻¹⁻¹ ∈ N 2 := by
      have := coe_forgetStrands_mem_pureSeries U (g := x v false * box v) (r := 2)
        (by rw [Subgroup.coe_mul]; exact (hx v).2)
      rw [map_mul, Subgroup.coe_mul] at this
      rwa [inv_inv]
    have hz0 := hzero z hz
    have hz0' := hzero z⁻¹ (inv_mem hz)
    have hA := of_sub_of_mem_weightSubmodule (N := N) ha hz0
    have hB := of_sub_of_mem_weightSubmodule (N := N) hb hz0'
    have hg : g U v ∈ weightSubmodule ℚ N 1 :=
      Submodule.smul_mem _ _ (of_sub_one_mem_weightSubmodule hz)
    have hsq : of ℚ _ z + of ℚ _ z⁻¹ - 2 ∈ weightSubmodule ℚ N 2 := by
      have h := mul_mem_weightSubmodule (of_sub_one_mem_weightSubmodule hz)
        (of_sub_one_mem_weightSubmodule (inv_mem hz))
      rw [sub_mul, mul_sub, mul_sub, ← map_mul, mul_inv_cancel, map_one] at h
      convert neg_mem h using 1
      simp only [mul_one, one_mul, ← one_add_one_eq_two]
      abel
    have e : d U v - g U v = (of ℚ _ (y U v true) - of ℚ _ z) -
        (of ℚ _ (y U v false) - of ℚ _ z⁻¹) - (of ℚ _ z + of ℚ _ z⁻¹ - 2) := by
      simp only [d, g, z, two_smul]
      rw [← one_add_one_eq_two (R := MonoidAlgebra ℚ (BraidGroup M))]
      abel
    have hdg : d U v - g U v ∈ weightSubmodule ℚ N 2 := by
      rw [e]
      exact sub_mem (sub_mem hA hB) hsq
    exact ⟨by simpa using add_mem (weightSubmodule_antitone one_le_two hdg) hg, hg, hdg⟩
  have hcongr : ∀ U, (List.ofFn (d U)).prod - (List.ofFn (g U)).prod ∈
      weightSubmodule ℚ N (n + 1) := fun U =>
    (prod_sub_prod_mem_weightSubmodule _ _ (fun v => (hfac U v).1) (fun v => (hfac U v).2.1)
      fun v => (hfac U v).2.2).2
  have hhigh : ∀ a ∈ weightSubmodule ℚ N (n + 1),
      classMap M (fun _ => 1) a ∈ yGraphFiltration ℚ (n + 1) := fun a ha => by
    have h := hF M (fun _ => 1) 1 (n + 1) a ha
    rwa [map_one, one_mul] at h
  -- a forgotten strand leaves nothing
  have hforget : ∀ U, U.Nonempty → (List.ofFn (g U)).prod = 0 := fun U hU => by
    obtain ⟨p, hp⟩ := hU
    obtain ⟨v, k, rfl⟩ := hsurj p
    refine List.prod_eq_zero (List.mem_ofFn.2 ⟨v, ?_⟩)
    have hk : t v 0 ∈ U ∨ t v 1 ∈ U ∨ t v 2 ∈ U := by fin_cases k <;> simp_all
    simp only [g, box]
    rw [forgetStrands_tripleBox (hdist v).1 (hdist v).2 hk, Subgroup.coe_one, map_one, sub_self,
      smul_zero]
  have hmain : (List.ofFn (g ∅)).prod = (2 : ℚ) ^ n •
      augmentationProd ℚ (List.ofFn fun v => tripleBox (t v 0) (t v 1) (t v 2)) := by
    simp only [g, forgetStrands_empty, MonoidHom.id_apply, prod_ofFn_smul, augmentationProd,
      List.map_ofFn]
    rfl
  refine ⟨2 ^ n * c, mul_ne_zero (pow_ne_zero _ two_ne_zero) hc, ?_⟩
  rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, mul_smul,
    show (Submodule.Quotient.mk (matchingBracket τ) : YGraphQuotient n) = matchingValue τ from rfl,
    ← hbox, boxValue, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, map_one, one_mul,
    ← map_smul, ← hmain, hsum, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _),
    Finset.card_empty, pow_zero, one_smul, ← map_sub, add_sub_assoc, map_add]
  refine add_mem ?_ (hhigh _ (hcongr ∅))
  rw [map_sum]
  refine sum_mem fun U hU => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (hhigh _ ?_)
  have h := hcongr U
  rwa [hforget U (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hU).1), sub_zero] at h

/-- A matching with a loop has a configuration in the next step. -/
theorem matchingBracket_mem_of_loop (hF : RespectsWeight) {τ : Equiv.Perm (Fin n × Fin 3)}
    (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) {a : Fin n × Fin 3}
    (h : (τ a).1 = a.1) : matchingBracket τ ∈ yGraphFiltration ℚ (n + 1) := by
  obtain ⟨v, k⟩ := a
  obtain ⟨l, hl⟩ : ∃ l, τ (v, k) = (v, l) := ⟨(τ (v, k)).2, Prod.ext h rfl⟩
  have hkl : k ≠ l := fun e => hne (v, k) (by rw [hl, e])
  have hlk : τ (v, l) = (v, k) := by rw [← hl, hτ]
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, k = 1 + j ∧ l = 2 + j ∨ k = 2 + j ∧ l = 1 + j := by
    exact (by decide : ∀ k l : Fin 3, k ≠ l →
      ∃ j : Fin 3, k = 1 + j ∧ l = 2 + j ∨ k = 2 + j ∧ l = 1 + j) k l hkl
  have h12 : τ (v, 1 + j) = (v, 2 + j) ∧ τ (v, 2 + j) = (v, 1 + j) := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hl, hlk⟩, ⟨hlk, hl⟩]
  let φ : Equiv.Perm (Fin n × Fin 3) :=
    Equiv.prodShear (Equiv.refl (Fin n)) fun _ => Equiv.addRight (-j)
  set τ' := φ.permCongr τ with hτ'
  have hinv : Function.Involutive τ' := fun b => by simp [τ', hτ (φ.symm b)]
  have h' : ∀ b : Fin n × Fin 3, τ' ((1 : Equiv.Perm (Fin n)) b.1, b.2 + -j) =
      ((1 : Equiv.Perm (Fin n)) (τ b).1, (τ b).2 + -j) := fun b => by
    have e : (((1 : Equiv.Perm (Fin n)) b.1, b.2 + -j) : Fin n × Fin 3) = φ b := rfl
    rw [e, hτ', Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hrel := matchingBracket_relabel hF hτ (σ := 1) (r := fun _ => -j) h'
  have e1 : τ' (v, 1) = (v, 2) := by
    have := h' (v, 1 + j)
    simpa [h12.1] using this
  have e2 : τ' (v, 2) = (v, 1) := by rw [← e1, hinv]
  have hswap : (Equiv.swap (v, (1 : Fin 3)) (v, 2)).permCongr τ' = τ' := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.permCongr_apply, Equiv.symm_swap]
    rcases eq_or_ne b (v, 1) with rfl | h₁
    · simp [e1, e2]
    rcases eq_or_ne b (v, 2) with rfl | h₂
    · simp [e1, e2]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne
      (fun e => h₂ (hinv.injective (by rw [e, e2]))) (fun e => h₁ (hinv.injective (by rw [e, e1])))]
  have hflip := matchingBracket_flip hF hinv v
  rw [hswap, ← two_smul ℚ] at hflip
  have h2 := Submodule.smul_mem _ (2⁻¹ : ℚ) hflip
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2
  simpa using sub_mem h2 hrel

end BraidGroup

end Canon

end
