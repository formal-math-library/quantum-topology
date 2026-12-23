/-
Tests for the filtration of a local move and the invariants of finite type for the move.
-/
import Canon.Knot.LocalMove.Filtration
import Canon.Knot.LocalMove.Sanity
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TwoBallMove

/-!
# Tests for the filtration of a local move

The terms decrease from the whole module. `F_1` is spanned by the differences of knots related by
the move, so the invariants of degree `0` are those that the move does not change; they are all
forms for the move of the empty tangles, and they are not all forms for a suitable move. A
trefoil tied in each of two balls gives a nonzero element of `F_2` and a form that is not an
invariant of degree `1`.
-/

namespace Knot.LocalMove.FiltrationSanity

open Set Finset
open scoped Manifold symmDiff

variable {R : Type*} [CommRing R] {m : LocalMove} {d : ℕ}

/-- `F_0` is the whole module: a knot with no balls gives its own class. -/
theorem filtration_zero : filtration R m 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | single K r =>
    induction K using Quot.ind with
    | mk K =>
      have h : Finsupp.single (Quot.mk _ K) (1 : R) ∈ filtration R m 0 := by
        refine Submodule.subset_span ⟨fun i => i.elim0, fun i => i.elim0, fun _ => K,
          ⟨fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0, fun _ => rfl⟩, ?_⟩
        rw [show (Finset.univ : Finset (Finset (Fin 0))) = {∅} by decide, Finset.sum_singleton,
          Finset.card_empty, pow_zero, one_zsmul]
      simpa using Submodule.smul_mem _ r h

/-- A set of the first `d` balls as a set of `d + 1` balls. -/
def lift (S : Finset (Fin d)) : Finset (Fin (d + 1)) := S.map Fin.castSuccEmb

theorem castSucc_mem_lift (S : Finset (Fin d)) (i : Fin d) : i.castSucc ∈ lift S ↔ i ∈ S := by
  simp [lift]

theorem last_notMem_lift (S : Finset (Fin d)) : Fin.last d ∉ lift S := by
  simp [lift, Fin.castSucc_ne_last]

/-- The family with the last ball frozen, unchanged or changed. -/
theorem isMoveFamily_freeze {f : Fin (d + 1) → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ
    (Fin 3))} {b : Fin (d + 1) → Bool}
    {K : Finset (Fin (d + 1)) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
        (h : m.IsMoveFamily f b K)
    (E : Finset (Fin d) → Finset (Fin (d + 1))) (hE : ∀ S i, i.castSucc ∈ E S ↔ i ∈ S)
    (hlast : ∀ S, Fin.last d ∈ E S ↔ Fin.last d ∈ E ∅) :
    m.IsMoveFamily (fun i => f i.castSucc) (fun i => b i.castSucc) fun S => K (E S) := by
  obtain ⟨hp, hd, hi, ho⟩ := h
  refine ⟨fun i => hp _, fun i j hij => hd (fun e => hij (Fin.castSucc_injective _ e)),
    fun S i => ?_, fun S => ?_⟩
  · simpa only [hE] using hi (E S) i.castSucc
  · ext q
    by_cases hq : q.1 ∈ f (Fin.last d) '' m.ball
    · have e := (hi (E S) (Fin.last d)).trans (by simp only [hlast]; exact
        (hi (E ∅) (Fin.last d)).symm)
      exact ⟨fun h => ⟨((Set.ext_iff.1 e q).1 ⟨h.1, hq⟩).1, h.2⟩,
        fun h => ⟨((Set.ext_iff.1 e q).2 ⟨h.1, hq⟩).1, h.2⟩⟩
    · have e := (ho (E S)).trans (ho (E ∅)).symm
      have hall : (∀ i : Fin d, q.1 ∉ f i.castSucc '' m.ball) →
          ∀ i, q.1 ∉ f i '' m.ball := fun h i =>
        Fin.lastCases (motive := fun i => q.1 ∉ f i '' m.ball) hq h i
      exact ⟨fun h => ⟨((Set.ext_iff.1 e q).1 ⟨h.1, hall h.2⟩).1, h.2⟩,
        fun h => ⟨((Set.ext_iff.1 e q).2 ⟨h.1, hall h.2⟩).1, h.2⟩⟩

/-- The terms decrease, `F_{d + 1} ≤ F_d`. -/
theorem filtration_succ_le : filtration R m (d + 1) ≤ filtration R m d := by
  rw [filtration, Submodule.span_le]
  rintro _ ⟨f, b, K, h, rfl⟩
  let x : Finset (Fin (d + 1)) → (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) :=
    fun S => (-1 : ℤ) ^ S.card • Finsupp.single (Quot.mk _ (K S)) (1 : R)
  have hA : ∑ S : Finset (Fin d), x (lift S) ∈ filtration R m d := by
    refine Submodule.subset_span ⟨_, _, _, isMoveFamily_freeze h lift castSucc_mem_lift
      (fun S => by simp [last_notMem_lift]), ?_⟩
    simp only [x, lift, Finset.card_map]
  have hB : ∑ S : Finset (Fin d), x (insert (Fin.last d) (lift S)) ∈ filtration R m d := by
    rw [← Submodule.neg_mem_iff]
    refine Submodule.subset_span ⟨_, _, _, isMoveFamily_freeze h
      (fun S => insert (Fin.last d) (lift S))
      (fun S i => by simp [Fin.castSucc_ne_last, castSucc_mem_lift])
      (fun S => by simp), ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hc : (insert (Fin.last d) (lift S)).card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (last_notMem_lift S), lift, Finset.card_map]
    simp only [x, hc, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]
  have huniv : (Finset.univ : Finset (Fin (d + 1))) =
      insert (Fin.last d) (lift (Finset.univ : Finset (Fin d))) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [castSucc_mem_lift]
  have hpow : ∀ y : Finset (Fin (d + 1)) → (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ
      (Fin 3))) (M := EuclideanSpace ℝ (Fin 3))
      (n := 1)) →₀ R),
      ∑ S ∈ (lift (Finset.univ : Finset (Fin d))).powerset, y S = ∑ S, y (lift S) := by
    intro y
    refine (Finset.sum_bij' (fun S _ => lift S)
      (fun S _ => Finset.univ.filter fun i : Fin d => i.castSucc ∈ S) ?_ ?_ ?_ ?_ ?_).symm
    · intro S _
      rw [Finset.mem_powerset]
      exact Finset.map_subset_map.2 (Finset.subset_univ S)
    · simp
    · intro S _
      ext i
      simp [castSucc_mem_lift]
    · intro S hS
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact iff_of_false (last_notMem_lift _)
          (fun h => last_notMem_lift _ (Finset.mem_powerset.1 hS h))
      · simp [castSucc_mem_lift]
    · simp
  show ∑ S, x S ∈ filtration R m d
  rw [← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (last_notMem_lift _),
    hpow x, hpow fun S => x (insert (Fin.last d) S)]
  exact add_mem hA hB

/-- The terms form a decreasing chain. -/
theorem filtration_antitone : Antitone (filtration R m) :=
  antitone_nat_of_succ_le fun _ => filtration_succ_le

/-- The coefficients of an element of `F_{d + 1}` add up to zero. -/
theorem filtration_succ_le_ker_sum :
    filtration R m (d + 1) ≤ LinearMap.ker (Finsupp.linearCombination R
      fun _ : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ
          (Fin 3)) (n := 1)) => (1 : R)) := by
  rw [filtration, Submodule.span_le]
  rintro _ ⟨f, b, K, -, rfl⟩
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty
    (Finset.univ_nonempty (α := Fin (d + 1)))
  rw [Finset.powerset_univ] at h
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, map_zsmul,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one, ← Finset.sum_smul, h, zero_smul]

/-- The class of a knot lies in no term `F_{d + 1}`. -/
theorem single_notMem_filtration_succ [Nontrivial R] (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1) :
    Finsupp.single (Quot.mk _ K) (1 : R) ∉ filtration R m (d + 1) := fun h => by
  simpa using filtration_succ_le_ker_sum h

theorem sum_fin_one {A : Type*} [AddCommGroup A] (g : Finset (Fin 1) → A) :
    ∑ S : Finset (Fin 1), (-1 : ℤ) ^ S.card • g S = g ∅ - g {0} := by
  rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
    Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- `F_1` is spanned by the differences of two knots one of which is obtained from the other by
the move. -/
theorem filtration_one_eq_span : filtration R m 1 = Submodule.span R
    {x | ∃ K K', m.IsObtainedFrom K' K ∧
      x = Finsupp.single (Quot.mk _ K) (1 : R) - Finsupp.single (Quot.mk _ K') 1} := by
  refine le_antisymm ?_ ?_
  · rw [filtration, Submodule.span_le]
    rintro _ ⟨f, b, K, ⟨hp, -, hi, ho⟩, rfl⟩
    rw [sum_fin_one fun S => Finsupp.single (Quot.mk _ (K S)) (1 : R)]
    have hout : {q ∈ (K {0}).tangents | q.1 ∉ f 0 '' m.ball} =
        {q ∈ (K ∅).tangents | q.1 ∉ f 0 '' m.ball} := by
      simpa only [Fin.forall_fin_one] using ho {0}
    have h0 := hi ∅ 0
    have h1 := hi {0} 0
    cases hb : b 0 <;> simp [side, hb] at h0 h1
    · exact Submodule.subset_span ⟨K ∅, K {0}, ⟨f 0, hp 0, h0, h1, hout.symm⟩, rfl⟩
    · rw [SetLike.mem_coe, ← Submodule.neg_mem_iff, neg_sub]
      exact Submodule.subset_span ⟨K {0}, K ∅, ⟨f 0, hp 0, h1, h0, hout⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨K, K', ⟨f, hf, h1, h2, h3⟩, rfl⟩
    refine Submodule.subset_span ⟨fun _ => f, fun _ => false,
      fun S => if 0 ∈ S then K' else K, ⟨fun _ => hf,
        fun i j hij => absurd (Subsingleton.elim i j) hij, fun S i => ?_, fun S => ?_⟩, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      by_cases h : (0 : Fin 1) ∈ S
      · simpa [h, side] using h2
      · simpa [h, side] using h1
    · by_cases h : (0 : Fin 1) ∈ S
      · simpa [h] using h3.symm
      · simp [h]
    · rw [sum_fin_one fun S => Finsupp.single (Quot.mk _ (if 0 ∈ S then K' else K)) (1 : R)]
      simp

/-- The invariants of degree `0` are the linear forms with the same value on any two knots
related by the move. -/
theorem isFiniteTypeOfDegree_zero_iff
    (v : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ
        (Fin 3)) (n := 1)) →₀ R) →ₗ[R] R) :
    IsFiniteTypeOfDegree R m 0 v ↔ ∀ K K', m.IsObtainedFrom K' K →
      v (Finsupp.single (Quot.mk _ K) 1) = v (Finsupp.single (Quot.mk _ K') 1) := by
  rw [IsFiniteTypeOfDegree, zero_add, filtration_one_eq_span, Submodule.span_le]
  constructor
  · intro h K K' hK
    exact sub_eq_zero.1 (by simpa using h ⟨K, K', hK, rfl⟩)
  · rintro h _ ⟨K, K', hK, rfl⟩
    simp [h K K' hK]

/-- An invariant of degree `d` is one of degree `e` for `d ≤ e`. -/
theorem isFiniteTypeOfDegree_mono {e : ℕ} (h : d ≤ e)
    {v : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ
        (Fin 3)) (n := 1)) →₀ R) →ₗ[R] R}
    (hv : IsFiniteTypeOfDegree R m d v) : IsFiniteTypeOfDegree R m e v :=
  (filtration_antitone (Nat.add_le_add_right h 1)).trans hv

/-- The zero form is an invariant of every degree. -/
theorem isFiniteTypeOfDegree_zero_form : IsFiniteTypeOfDegree R m d 0 :=
  fun _ _ => rfl

/-- A constant is an invariant of every degree. -/
theorem isFiniteTypeOfDegree_const : IsFiniteTypeOfDegree R m d
    (Finsupp.linearCombination R fun _ => (1 : R)) :=
  filtration_succ_le_ker_sum

/-- The move of the two empty tangles has `F_1 = 0`. -/
theorem filtration_one_emptyMove :
    filtration R LocalMove.Sanity.emptyMove 1 = ⊥ := by
  rw [filtration_one_eq_span, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨K, K', h, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero, Quot.sound
    (LocalMove.Sanity.isotopicB_of_tangents_eq (LocalMove.Sanity.tangents_eq_of_emptyMove h).symm)]

/-- The move between the left-handed trefoil and the trivial knot has a nonzero term `F_1`, and
not every linear form is an invariant of degree `0` for it. -/
theorem exists_filtration_one_ne_bot : ∃ m : LocalMove,
    filtration ℤ m 1 ≠ ⊥ ∧ ∃ v, ¬ IsFiniteTypeOfDegree ℤ m 0 v := by
  obtain ⟨m, hm⟩ := LocalMove.Sanity.exists_isObtainedFrom leftTrefoil unknot
  have hq : (Quot.mk _ leftTrefoil : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1))) ≠ Quot.mk _ unknot := fun h =>
    not_isotopic_leftTrefoil_unknot (Link.isotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h))
  have hne : Finsupp.single (Quot.mk _ leftTrefoil) (1 : ℤ) -
      Finsupp.single (Quot.mk _ unknot) 1 ≠ 0 := fun h => hq
    ((Finsupp.single_left_inj one_ne_zero).1 (sub_eq_zero.1 h))
  refine ⟨m, fun h => hne ?_, Finsupp.lapply (Quot.mk _ unknot), fun hv => ?_⟩
  · rw [← Submodule.mem_bot ℤ, ← h, filtration_one_eq_span]
    exact Submodule.subset_span ⟨_, _, hm, rfl⟩
  · have := (isFiniteTypeOfDegree_zero_iff _).1 hv _ _ hm
    simp [hq.symm] at this

/-- It does not matter which side of the move is seen in each ball: the same term is spanned by
the knots that appear as the source in all their balls. -/
theorem filtration_eq_span_source : filtration R m d = Submodule.span R
    {x | ∃ (f : Fin d → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (K : Finset
        (Fin d) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      m.IsMoveFamily f (fun _ => false) K ∧
        x = ∑ S : Finset (Fin d), (-1 : ℤ) ^ S.card • Finsupp.single (Quot.mk _ (K S))
            (1 : R)} := by
  refine le_antisymm ?_ (Submodule.span_mono fun x ⟨f, K, h, e⟩ => ⟨f, _, K, h, e⟩)
  rw [filtration, Submodule.span_le]
  rintro _ ⟨f, b, K, ⟨hp, hd, hi, ho⟩, rfl⟩
  let B : Finset (Fin d) := Finset.univ.filter fun i => b i = true
  let g : Finset (Fin d) → Finset (Fin d) := fun S => S ∆ B
  have hg : Function.Involutive g := fun S => symmDiff_symmDiff_cancel_right B S
  have hfam : m.IsMoveFamily f (fun _ => false) fun S => K (g S) := by
    refine ⟨hp, hd, fun S i => ?_, fun S => (ho (g S)).trans (ho (g ∅)).symm⟩
    rw [hi (g S) i]
    cases hb : b i <;> by_cases hS : i ∈ S <;>
      simp [g, B, Finset.mem_symmDiff, hb, hS]
  have hsign : ∀ S : Finset (Fin d),
      (-1 : ℤ) ^ (g S).card = (-1) ^ B.card * (-1) ^ S.card := by
    have hprod : ∀ T : Finset (Fin d), (-1 : ℤ) ^ T.card = ∏ i, if i ∈ T then -1 else 1 :=
      fun T => by rw [Fintype.prod_ite_mem, Finset.prod_const]
    intro S
    rw [hprod, hprod B, hprod S, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hb : b i <;> by_cases hS : i ∈ S <;>
      simp [g, B, Finset.mem_symmDiff, hb, hS]
  rw [SetLike.mem_coe, ← Equiv.sum_comp (Function.Involutive.toPerm g hg)]
  simp only [Function.Involutive.coe_toPerm, hsign, mul_smul, ← Finset.smul_sum]
  refine zsmul_mem ?_ _
  exact Submodule.subset_span ⟨f, _, hfam, rfl⟩

/-- For the move that ties a trefoil in an arc, the four knots made in two disjoint balls from the
trivial knot give a nonzero element of `F_2`, and the indicator of the trivial knot is not an
invariant of degree `1`: of the four knots only one is trivial. -/
theorem exists_filtration_two_ne_bot : ∃ m : LocalMove,
    filtration ℤ m 2 ≠ ⊥ ∧ ∃ v, ¬ IsFiniteTypeOfDegree ℤ m 1 v := by
  obtain ⟨m, f, K, hfam, hK0, hK⟩ := LocalMove.exists_isMoveFamily_trefoils
  let v := Finsupp.lapply (R := ℤ) (M := ℤ) (Quot.mk (Link.IsotopicB
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) unknot)
  let x := ∑ S : Finset (Fin 2), (-1 : ℤ) ^ S.card • Finsupp.single (Quot.mk
    (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3))
      (n := 1)) (K S)) (1 : ℤ)
  have hx : x ∈ filtration ℤ m 2 := Submodule.subset_span ⟨f, _, K, hfam, rfl⟩
  have hv : v x = 1 := by
    rw [map_sum, Finset.sum_eq_single ∅]
    · simp [v, hK0]
    · intro S _ hS
      have h : Quot.mk Link.IsotopicB (K S) ≠ Quot.mk Link.IsotopicB unknot := fun h =>
        hK S hS (Link.isotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h))
      simp [v, Finsupp.single_eq_of_ne (Ne.symm h)]
    · simp
  refine ⟨m, fun h => ?_, v, fun h => ?_⟩
  · rw [h, Submodule.mem_bot] at hx
    simp [hx] at hv
  · simp [LinearMap.mem_ker.1 (h hx)] at hv

end Knot.LocalMove.FiltrationSanity
