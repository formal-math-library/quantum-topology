import Canon.Lemmas.QuantumAffine.LoopExistence.DegreeOneLift

/-!
# Brackets of vectors raised from two opposite vectors

In an algebra with the relations of the Chevalley generators let `Z` and `B` be killed by the
lowering adjoint operators and by those of the mirrored generators.  The commutator of a vector
raised from `Z` and one raised from `B` by the mirrored operators lies in a prescribed bimodule as
soon as the first word is not contained in the second one.

## Main statements

* `ComparisonTheorems.lie_foldr_mem_of_not_le`: the commutators along two words.
* `ComparisonTheorems.lie_foldr_mem_of_eq`: the same for two words with the same letters.
* `ComparisonTheorems.mem_span_of_mem_adWeight`: combinations of weight vectors of a given weight.
-/

open Module QuantumGroup QuantumAffine

namespace ComparisonTheorems

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {v : I → ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] {k : I → Aˣ} {e f : I → A}

omit [DecidableEq I] in
/-- A combination of weight vectors that has a weight is a combination of those of that weight. -/
theorem mem_span_of_mem_adWeight (hC : C.IsFiniteType) (hv : ∀ i, ¬ IsOfFinOrder (v i))
    (hk : ∀ i j, Commute (k i) (k j)) {ι : Type*} {y : ι → A} {μ : ι → I → ℤ}
    (hy : ∀ a, y a ∈ adWeight C v k (μ a)) {z : A} {ν : I → ℤ}
    (hz : z ∈ Submodule.span ℂ (Set.range y)) (hzν : z ∈ adWeight C v k ν) :
    z ∈ Submodule.span ℂ (y '' {a | μ a = ν}) := by
  have hsplit : Set.range y = y '' {a | μ a = ν} ∪ y '' {a | μ a ≠ ν} := by
    rw [← Set.image_union, ← Set.image_univ]
    congr 1
    ext a
    simp [em]
  rw [hsplit, Submodule.span_union] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  have haν : a ∈ adWeight C v k ν := by
    refine (Submodule.span_le.2 ?_ : _ ≤ adWeight C v k ν) ha
    rintro _ ⟨c, hc, rfl⟩
    exact (show μ c = ν from hc) ▸ hy c
  have hbν : b ∈ adWeight C v k ν := (Submodule.add_mem_iff_right _ haν).1 hzν
  have hb' : b ∈ ⨆ ρ ≠ ν, adWeight C v k ρ := by
    refine (Submodule.span_le.2 ?_ : _ ≤ ⨆ ρ ≠ ν, adWeight C v k ρ) hb
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.mem_iSup_of_mem (μ c) (Submodule.mem_iSup_of_mem hc (hy c))
  rwa [Submodule.disjoint_def.1 (iSupIndep_adWeight hC hv hk ν) b hbν hb', add_zero]

omit [Fintype I] [DecidableEq I] in
/-- The vectors raised from `Z` span a space stable under raising. -/
theorem adRaise_mem_span_foldr {Z y : A} (i : I)
    (hy : y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z)) :
    adRaise (e i) (k i) y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (e i) (k i)) Z) := by
  have h := Submodule.mem_map_of_mem (f := adRaise (e i) (k i)) hy
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨i :: w, rfl⟩

variable (H : ChevalleyTriples C v k e f)
include H

/-- The weight of a vector raised along a word. -/
theorem foldr_mem_adWeight {μ : I → ℤ} {Z : A} (hZ : Z ∈ adWeight C v k μ) : ∀ w : List I,
    w.foldr (fun i => adRaise (e i) (k i)) Z ∈ adWeight C v k (μ + fun i => (w.count i : ℤ))
  | [] => by simpa [← Pi.zero_def] using hZ
  | i :: w => by
    have h := H.adRaise_mem i (foldr_mem_adWeight hZ w)
    rw [add_assoc] at h
    rw [List.foldr_cons]
    convert h using 3
    funext a
    simp only [List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
    rcases eq_or_ne a i with rfl | ha
    · simp
    · simp [ha, Ne.symm ha]

variable (hv : ∀ i, ¬ IsOfFinOrder (v i)) {μ : I → ℤ} {Z : A} (hZ : Z ∈ adWeight C v k μ)
  (hlow : ∀ i, adLower (f i) (k i) Z = 0)
include hv hZ hlow

/-- Lowering a vector raised along a word removes one letter. -/
theorem adLower_foldr_mem (i : I) : ∀ w : List I,
    adLower (f i) (k i) (w.foldr (fun i => adRaise (e i) (k i)) Z) ∈
      Submodule.span ℂ ((fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z) ''
        {w' | i ::ₘ (w' : Multiset I) = w})
  | [] => by simp [hlow]
  | l :: w => by
    set a := w.foldr (fun i => adRaise (e i) (k i)) Z with ha
    have hmain : adRaise (e l) (k l) (adLower (f i) (k i) a) ∈
        Submodule.span ℂ ((fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z) ''
          {w' | i ::ₘ (w' : Multiset I) = (l :: w : List I)}) := by
      have h := Submodule.mem_map_of_mem (f := adRaise (e l) (k l)) (adLower_foldr_mem i w)
      rw [Submodule.map_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
      refine ⟨l :: w', ?_, rfl⟩
      rw [Set.mem_ofPred_eq] at hw' ⊢
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.cons_swap, hw']
    rw [List.foldr_cons, ← ha]
    rcases eq_or_ne i l with rfl | hil
    · rw [← sub_sub_cancel (adRaise (e i) (k i) (adLower (f i) (k i) a))
        (adLower (f i) (k i) (adRaise (e i) (k i) a)),
        H.comm_adjoint hv i (foldr_mem_adWeight H hZ w)]
      exact sub_mem hmain (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl, rfl⟩))
    · rwa [← H.comm_adjoint_ne (Ne.symm hil)]

variable {B : A} {ν : I → ℤ} (hB : B ∈ adWeight C v k ν)
  (hhigh : ∀ i, adLower (e i) (k i)⁻¹ B = 0)

omit [DecidableEq I] H hv hZ hlow in
include hB hhigh in
/-- The commutator with `B` after raising. -/
theorem lie_adRaise_left (i : I) (a : A) : ⁅adRaise (e i) (k i) a, B⁆ =
    ((((v i ^ C.toWeight ν i)⁻¹ : ℂˣ) : ℂ) • (e i * ⁅a, B⁆) - ⁅a, B⁆ * e i) * ((k i)⁻¹ : Aˣ) := by
  set u := v i ^ C.toWeight ν i with hu
  have hkB : (k i : A) * B = (u : ℂ) • (B * k i) := mem_adWeight.1 hB i
  have hk'B := inv_mul_smul hkB
  have heB : e i * B = (u : ℂ) • (B * e i) := by
    have h := hhigh i
    rwa [adLower_apply, inv_inv, hkB, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left,
      sub_eq_zero] at h
  have h1 : a * e i * B = (u : ℂ) • ((B * a + ⁅a, B⁆) * e i) := by
    rw [mul_assoc, heB, mul_smul_comm, ← mul_assoc, Ring.lie_def, add_sub_cancel]
  have h2 : e i * a * B = (u : ℂ) • (B * e i * a) + e i * ⁅a, B⁆ := by
    rw [← smul_mul_assoc, ← heB, Ring.lie_def]; noncomm_ring
  rw [Ring.lie_def (adRaise (e i) (k i) a), adRaise_apply, mul_assoc _ _ B, hk'B,
    mul_smul_comm, ← mul_assoc, sub_mul (e i * a) (a * e i), h1, h2]
  have h0 : ((u⁻¹ : ℂˣ) : ℂ) * (u : ℂ) = 1 := by rw [← Units.val_mul]; simp
  simp only [smul_sub, smul_add, smul_smul, h0, one_smul, sub_mul, add_mul, mul_sub,
    smul_mul_assoc, mul_assoc]
  abel

omit [DecidableEq I] H hv hZ hlow in
/-- The commutator of a weight vector with a vector after the mirrored raising. -/
theorem lie_adRaise_right (i : I) {ρ : I → ℤ} {a : A} (ha : a ∈ adWeight C v k ρ) (b : A) :
    ⁅a, adRaise (f i) (k i)⁻¹ b⁆ = (((v i ^ C.toWeight ρ i : ℂˣ) : ℂ) • (f i * ⁅a, b⁆) -
      ⁅a, b⁆ * f i - ((v i ^ C.toWeight ρ i : ℂˣ) : ℂ) • ⁅adLower (f i) (k i) a, b⁆) *
        (k i : A) := by
  set u := v i ^ C.toWeight ρ i with hu
  have hka : (k i : A) * a = (u : ℂ) • (a * k i) := mem_adWeight.1 ha i
  have hfa : f i * a = ((u⁻¹ : ℂˣ) : ℂ) • (a * f i) + adLower (f i) (k i) a := by
    rw [adLower_apply, inv_mul_smul hka, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left,
      add_sub_cancel]
  have h0 : (u : ℂ) * ((u⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul]; simp
  rw [Ring.lie_def, adRaise_apply, inv_inv, mul_assoc _ (k i : A) a, hka, mul_smul_comm,
    ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← sub_mul]
  congr 1
  have e1 := congrArg (· * b) hfa
  have e2 := congrArg (b * ·) hfa
  simp only [add_mul, smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc] at e1 e2
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, e1, e2, smul_sub, smul_add,
    smul_smul, h0, one_smul]
  abel

variable {R : Submodule ℂ A} (hRe : ∀ i, ∀ y ∈ R, e i * y ∈ R ∧ y * e i ∈ R)
  (hRf : ∀ i, ∀ y ∈ R, f i * y ∈ R ∧ y * f i ∈ R)
  (hRk : ∀ i, ∀ y ∈ R, y * (k i : A) ∈ R ∧ y * ((k i)⁻¹ : Aˣ) ∈ R)
  (hg : ∀ i, (((v i ^ C.toWeight ν i)⁻¹ : ℂˣ) : ℂ) • (e i * ⁅Z, B⁆) - ⁅Z, B⁆ * e i ∈ R)
include hB hhigh hRe hRf hRk hg

/-- **The commutator of two raised vectors**, the first word not being contained in the second. -/
theorem lie_foldr_mem_of_not_le (w w' : List I) (hw : ¬ (w : Multiset I) ≤ w') :
    ⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
      w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ ∈ R := by
  induction w' generalizing w with
  | nil =>
    induction w with
    | nil => exact absurd le_rfl hw
    | cons i w ih =>
      rw [List.foldr_nil, List.foldr_cons, lie_adRaise_left hB hhigh]
      refine (hRk i _ ?_).2
      rcases eq_or_ne w [] with rfl | hw'
      · exact hg i
      · have h := ih (by simpa using hw')
        exact sub_mem (R.smul_mem _ (hRe i _ h).1) (hRe i _ h).2
  | cons i w' ih =>
    rw [List.foldr_cons, lie_adRaise_right i (foldr_mem_adWeight H hZ w)]
    have h1 := ih w fun h => hw (h.trans (by
      rw [← Multiset.cons_coe]
      exact Multiset.le_cons_self _ _))
    refine (hRk i _ (sub_mem (sub_mem (R.smul_mem _ (hRf i _ h1).1) (hRf i _ h1).2)
      (R.smul_mem _ ?_))).1
    refine Submodule.span_induction (p := fun y _ => ⁅y, _⁆ ∈ R) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [add_lie]; exact add_mem h1 h2)
      (fun c _ _ h1 => by rw [smul_lie]; exact R.smul_mem c h1)
      (adLower_foldr_mem H hv hZ hlow i w)
    rintro _ ⟨w₁, hw₁, rfl⟩
    refine ih w₁ fun h => hw ?_
    rw [Set.mem_ofPred_eq] at hw₁
    rw [← hw₁, ← Multiset.cons_coe]
    exact Multiset.cons_le_cons i h

/-- **The commutator of two raised vectors** along words with the same letters. -/
theorem lie_foldr_mem_of_eq {T : List I → Submodule ℂ A} (hT : ∀ w, R ≤ T w)
    (hT0 : ⁅Z, B⁆ ∈ T []) (hTk : ∀ i w, ∀ y ∈ T w, y * (k i : A) ∈ T (i :: w)) (w w' : List I)
    (hw : (w : Multiset I) = w') : ⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
      w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ ∈ T w' := by
  induction w' generalizing w with
  | nil =>
    obtain rfl : w = [] := by simpa using hw
    exact hT0
  | cons i w' ih =>
    rw [List.foldr_cons, lie_adRaise_right i (foldr_mem_adWeight H hZ w)]
    have h1 := lie_foldr_mem_of_not_le H hv hZ hlow hB hhigh hRe hRf hRk hg w w' fun h => by
      have := Multiset.card_le_card h
      rw [hw] at this
      simp at this
    refine hTk i w' _ (sub_mem (hT _ (sub_mem (R.smul_mem _ (hRf i _ h1).1) (hRf i _ h1).2))
      ((T w').smul_mem _ ?_))
    refine Submodule.span_induction (p := fun y _ => ⁅y, _⁆ ∈ T w') ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [add_lie]; exact add_mem h1 h2)
      (fun c _ _ h1 => by rw [smul_lie]; exact (T w').smul_mem c h1)
      (adLower_foldr_mem H hv hZ hlow i w)
    rintro _ ⟨w₁, hw₁, rfl⟩
    refine ih w₁ ?_
    rw [Set.mem_ofPred_eq, hw, ← Multiset.cons_coe] at hw₁
    exact Multiset.cons_inj_right i |>.1 hw₁

end ComparisonTheorems
