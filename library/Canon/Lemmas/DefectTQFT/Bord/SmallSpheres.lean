/-
Spheres of dimension zero and one, and reversed defect spheres.
-/
import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Small spheres

Criteria for isomorphisms between complexes with no simplices, with two points, and between two
subdivided circles in one stratum, and the reversal of a decorated sphere.

## Main results

* `DefectTQFT.StratifiedComplex.equivalent_of_twoPoints`
* `DefectTQFT.StratifiedComplex.equivalent_of_circles`
* `DefectTQFT.StratifiedComplex.IsDefectSphere.reverse`
-/

open Set Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A point carried by a vertex is that vertex. -/
theorem eq_single_of_support_subset_singleton (x : P.Space) {a : ℕ} (h : P.support x.1 ⊆ {a}) :
    x.1 = Pi.single a 1 := by
  funext v
  rcases eq_or_ne v a with rfl | hv
  · obtain ⟨w, hw⟩ := nonempty_of_mem_faces x.2.2.2.1
    have hwv := Finset.mem_singleton.1 (h hw)
    subst hwv
    have := sum_eq_one P x (Finset.singleton_subset_iff.2 (mem_filter.1 hw).1) h
    simpa using this
  · rw [Pi.single_eq_of_ne hv,
      eq_zero_of_support_subset x h (fun hv' => hv (Finset.mem_singleton.1 hv'))]

/-- A complex without simplices is isomorphic to every other one. -/
theorem equivalent_of_forall_label_eq_none (hP : ∀ s, P.label s = none)
    (hQ : ∀ s, Q.label s = none) : Equivalent P Q := by
  have : IsEmpty P.Space := ⟨fun x => by simpa [mem_faces, hP] using x.2.2.2.1⟩
  have : IsEmpty Q.Space := ⟨fun x => by simpa [mem_faces, hQ] using x.2.2.2.1⟩
  refine ⟨isoOfEmbeddings P Q (fun _ => (0 : ℝ)) (fun _ => 0) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) ?_ (fun x => isEmptyElim x) ?_⟩
  · rw [Set.range_eq_empty, Set.range_eq_empty]
  · intro s t k hs ht M hsT
    obtain ⟨x, hx, -⟩ := hsT
    simp [hP] at hx

/-- Complexes of two points with the same labels and signs are isomorphic. -/
theorem equivalent_of_twoPoints {a b a' b' : ℕ} (hab : a ≠ b) (hab' : a' ≠ b')
    (hP : ∀ s, (P.label s).isSome ↔ s = {a} ∨ s = {b})
    (hQ : ∀ s, (Q.label s).isSome ↔ s = {a'} ∨ s = {b'})
    (hla : Q.label {a'} = P.label {a}) (hlb : Q.label {b'} = P.label {b})
    (hoa : Q.orient {a'} = P.orient {a}) (hob : Q.orient {b'} = P.orient {b}) :
    Equivalent P Q := by
  have key : ∀ (R : StratifiedComplex L c) (p q : ℕ), p ≠ q →
      (∀ s, (R.label s).isSome ↔ s = {p} ∨ s = {q}) → ∀ x : R.Space,
      (R.support x.1 = {p} ∧ x.1 = Pi.single p 1 ∧
          evalAt R (fun v => if v = p then (0 : ℝ) else 1) x = 0) ∨
        (R.support x.1 = {q} ∧ x.1 = Pi.single q 1 ∧
          evalAt R (fun v => if v = p then (0 : ℝ) else 1) x = 1) := by
    intro R p q hpq hR x
    rcases (hR _).1 x.2.2.2.1 with h | h
    · refine Or.inl ⟨h, eq_single_of_support_subset_singleton x h.subset, ?_⟩
      rw [evalAt_eq_sum R _ x (h ▸ Finset.filter_subset _ _) h.subset]
      simp [eq_single_of_support_subset_singleton x h.subset]
    · refine Or.inr ⟨h, eq_single_of_support_subset_singleton x h.subset, ?_⟩
      rw [evalAt_eq_sum R _ x (h ▸ Finset.filter_subset _ _) h.subset]
      simp [eq_single_of_support_subset_singleton x h.subset, hpq.symm]
  have inj : ∀ (R : StratifiedComplex L c) (p q : ℕ), p ≠ q →
      (∀ s, (R.label s).isSome ↔ s = {p} ∨ s = {q}) →
      Function.Injective (evalAt R fun v => if v = p then (0 : ℝ) else 1) ∧
        range (evalAt R fun v => if v = p then (0 : ℝ) else 1) = {0, 1} := by
    intro R p q hpq hR
    refine ⟨fun x y hxy => Subtype.ext ?_, Subset.antisymm ?_ ?_⟩
    · rcases key R p q hpq hR x with ⟨-, h, e⟩ | ⟨-, h, e⟩ <;>
        rcases key R p q hpq hR y with ⟨-, h', e'⟩ | ⟨-, h', e'⟩ <;>
        first | exact h.trans h'.symm | (rw [e, e'] at hxy; norm_num at hxy)
    · rintro _ ⟨x, rfl⟩
      rcases key R p q hpq hR x with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> simp [e]
    · rintro r hr
      have hmem : ∀ v, v = p ∨ v = q → (Pi.single v 1 : ℕ → ℝ) ∈ R.points := fun v hv =>
        mem_points_of_mem_faces (s := {v}) ((hR _).2 (by rcases hv with rfl | rfl <;> simp))
          (fun w => by rcases eq_or_ne w v with rfl | h <;> simp [*])
          (fun w hw => Pi.single_eq_of_ne (by simpa using hw) _) (by simp)
      rcases hr with rfl | hr
      · refine ⟨⟨_, hmem p (Or.inl rfl)⟩, ?_⟩
        rcases key R p q hpq hR ⟨_, hmem p (Or.inl rfl)⟩ with ⟨-, -, e⟩ | ⟨-, h, -⟩
        · exact e
        · exact absurd (congrFun h q) (by simp [hpq.symm])
      · refine ⟨⟨_, hmem q (Or.inr rfl)⟩, ?_⟩
        rcases key R p q hpq hR ⟨_, hmem q (Or.inr rfl)⟩ with ⟨-, h, -⟩ | ⟨-, -, e⟩
        · exact absurd (congrFun h q) (by simp [hpq.symm])
        · exact e.trans (Set.mem_singleton_iff.1 hr).symm
  refine ⟨isoOfEmbeddings P Q _ _ (inj P a b hab hP).1 (inj Q a' b' hab' hQ).1
    ((inj P a b hab hP).2.trans (inj Q a' b' hab' hQ).2.symm) ?_ ?_⟩
  · intro x y hxy
    rcases key P a b hab hP x with ⟨hx, -, e⟩ | ⟨hx, -, e⟩ <;>
      rcases key Q a' b' hab' hQ y with ⟨hy, -, e'⟩ | ⟨hy, -, e'⟩
    · rw [labelAt, labelAt, hx, hy, hla]
    · rw [e, e'] at hxy; norm_num at hxy
    · rw [e, e'] at hxy; norm_num at hxy
    · rw [labelAt, labelAt, hx, hy, hlb]
  · intro s t k hs ht M hsT htT hdet hrow hgM
    have hsome : ∀ {R : StratifiedComplex L c} {r : Finset ℕ}, R.IsTop r → (R.label r).isSome :=
      fun ⟨y, hy, _⟩ => by simp [hy]
    obtain ⟨v, rfl, hv⟩ : ∃ v, s = {v} ∧ (v = a ∨ v = b) := by
      rcases (hP s).1 (hsome hsT) with h | h
      · exact ⟨a, h, Or.inl rfl⟩
      · exact ⟨b, h, Or.inr rfl⟩
    obtain ⟨w, rfl, hw⟩ : ∃ w, t = {w} ∧ (w = a' ∨ w = b') := by
      rcases (hQ t).1 (hsome htT) with h | h
      · exact ⟨a', h, Or.inl rfl⟩
      · exact ⟨b', h, Or.inr rfl⟩
    obtain rfl : k = 1 := hs.symm.trans (Finset.card_singleton v)
    have hM : M 0 0 = 1 := by simpa using hrow 0
    have hg := hgM 0
    simp only [Fin.sum_univ_one, hM, one_smul, orderEmbOfFin_singleton] at hg
    rw [Matrix.det_fin_one, hM, mul_one]
    have hor : P.orient {v} = Q.orient {w} := by
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact hoa.symm
      · simp [hab'.symm] at hg
      · simp [hab.symm] at hg
      · exact hob.symm
    rw [hor]
    rcases Int.units_eq_one_or (Q.orient {w}) with h | h <;> simp [h]

/-- The boundary of the standard triangle as a loop of period three. -/
def triangleLoop (s : ℝ) : Fin 3 → ℝ :=
  ![max 0 (1 - min s (3 - s)), max 0 (1 - |s - 1|), max 0 (1 - |s - 2|)]

/-- The three sides of the loop. -/
theorem triangleLoop_side (s : ℝ) :
    (0 ≤ s → s ≤ 1 → triangleLoop s = ![1 - s, s, 0]) ∧
      (1 ≤ s → s ≤ 2 → triangleLoop s = ![0, 2 - s, s - 1]) ∧
      (2 ≤ s → s ≤ 3 → triangleLoop s = ![s - 2, 0, 3 - s]) := by
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · funext j
    fin_cases j <;> simp only [triangleLoop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
  · funext j
    fin_cases j <;> simp only [triangleLoop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    · rw [max_eq_left]
      rw [sub_nonpos, le_min_iff]; exact ⟨h, by linarith⟩
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · funext j
    fin_cases j <;> simp only [triangleLoop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring

/-- The loop meets every point of the triangle once in a period. -/
theorem triangleLoop_injOn : InjOn triangleLoop (Ico 0 3) := by
  intro s hs s' hs' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have side : ∀ r : ℝ, r ∈ Ico (0 : ℝ) 3 →
      (r < 1 ∧ 0 ≤ r ∧ triangleLoop r = ![1 - r, r, 0]) ∨
        (r < 2 ∧ 1 ≤ r ∧ triangleLoop r = ![0, 2 - r, r - 1]) ∨
        (2 ≤ r ∧ triangleLoop r = ![r - 2, 0, 3 - r]) := fun r hr => by
    rcases lt_or_ge r 1 with h | h
    · exact Or.inl ⟨h, hr.1, (triangleLoop_side r).1 hr.1 h.le⟩
    rcases lt_or_ge r 2 with h' | h'
    · exact Or.inr (Or.inl ⟨h', h, (triangleLoop_side r).2.1 h h'.le⟩)
    · exact Or.inr (Or.inr ⟨h', (triangleLoop_side r).2.2 h' hr.2.le⟩)
  have hs3 := hs.2
  have hs3' := hs'.2
  rcases side s hs with ⟨a, a', e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ <;>
    rcases side s' hs' with ⟨b, b', e'⟩ | ⟨b, b', e'⟩ | ⟨b, e'⟩ <;>
    simp only [e, e', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2 <;>
    linarith

/-- The loop is affine on each side. -/
theorem triangleLoop_affine {s s' t : ℝ} {b : ℕ} (hb : b < 3) (hs : s ∈ Icc (b : ℝ) (b + 1))
    (hs' : s' ∈ Icc (b : ℝ) (b + 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleLoop ((1 - t) * s + t * s') =
      (1 - t) • triangleLoop s + t • triangleLoop s' := by
  have hm : (1 - t) * s + t * s' ∈ Icc (b : ℝ) (b + 1) :=
    convex_Icc _ _ hs hs' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  interval_cases b <;> norm_num at hs hs' hm
  · rw [(triangleLoop_side _).1 hs.1 hs.2, (triangleLoop_side _).1 hs'.1 hs'.2,
      (triangleLoop_side _).1 hm.1 hm.2]
    funext j; fin_cases j <;> simp <;> ring
  · rw [(triangleLoop_side _).2.1 hs.1 hs.2, (triangleLoop_side _).2.1 hs'.1 hs'.2,
      (triangleLoop_side _).2.1 hm.1 hm.2]
    funext j; fin_cases j <;> simp <;> ring
  · rw [(triangleLoop_side _).2.2 hs.1 hs.2, (triangleLoop_side _).2.2 hs'.1 hs'.2,
      (triangleLoop_side _).2.2 hm.1 hm.2]
    funext j; fin_cases j <;> simp <;> ring

/-- A complex on the circle of the vertices `f 0, …, f (3 m - 1)`, all in one stratum and
oriented in their order, sits on the loop. -/
theorem exists_loop_embedding {m : ℕ} (hm : 0 < m) {f : ℕ → ℕ} (hf : Function.Injective f)
    (hP : ∀ s, (P.label s).isSome ↔
      ∃ i < 3 * m, s = {f i} ∨ s = {f i, f ((i + 1) % (3 * m))}) :
    ∃ g : ℕ → Fin 3 → ℝ, Function.Injective (evalAt P g) ∧
      range (evalAt P g) = triangleLoop '' Ico 0 3 ∧
      ∀ i < 3 * m, g (f i) = triangleLoop ((i : ℝ) / m) ∧
        g (f ((i + 1) % (3 * m))) = triangleLoop (((i + 1 : ℕ) : ℝ) / m) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : ℕ → Fin 3 → ℝ := fun v => triangleLoop ((Function.invFun f v : ℕ) / (m : ℝ))
  have hg : ∀ i, g (f i) = triangleLoop ((i : ℝ) / m) := fun i => by
    simp only [g, Function.leftInverse_invFun hf i]
  have hg' : ∀ i < 3 * m, g (f ((i + 1) % (3 * m))) = triangleLoop (((i + 1 : ℕ) : ℝ) / m) := by
    intro i hi
    rw [hg]
    rcases lt_or_ge (i + 1) (3 * m) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain h' : i + 1 = 3 * m := by omega
      rw [h', Nat.mod_self, Nat.cast_zero, zero_div, Nat.cast_mul, mul_div_assoc, div_self hm'.ne',
        mul_one, (triangleLoop_side 0).1 le_rfl zero_le_one,
        show ((3 : ℕ) : ℝ) = 3 by norm_num,
        (triangleLoop_side 3).2.2 (by norm_num) le_rfl]
      norm_num
  have hne : ∀ i < 3 * m, f i ≠ f ((i + 1) % (3 * m)) := fun i hi h => by
    have h' := hf h
    rcases lt_or_ge (i + 1) (3 * m) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h'; omega
    · rw [show i + 1 = 3 * m by omega, Nat.mod_self] at h'; omega
  have hval : ∀ (x : P.Space) (i : ℕ) (t : ℝ), i < 3 * m → t ∈ Icc (0 : ℝ) 1 →
      x.1 (f i) = 1 - t → x.1 (f ((i + 1) % (3 * m))) = t →
      P.support x.1 ⊆ {f i, f ((i + 1) % (3 * m))} →
      evalAt P g x = triangleLoop ((i + t) / m) := by
    intro x i t hi ht h0 h1 hsupp
    rw [evalAt_eq_sum P g x (subset_vertexFinset ((hP _).2 ⟨i, hi, Or.inr rfl⟩)) hsupp,
      Finset.sum_pair (hne i hi), h0, h1, hg, hg' i hi]
    obtain ⟨hb1, hb2⟩ : i / m * m ≤ i ∧ i + 1 ≤ (i / m + 1) * m :=
      ⟨Nat.div_mul_le_self i m, Nat.lt_mul_div_succ i hm |>.trans_eq (Nat.mul_comm _ _)⟩
    have hb1' : ((i / m : ℕ) : ℝ) * m ≤ i := by exact_mod_cast hb1
    have hb2' : (i : ℝ) + 1 ≤ (((i / m : ℕ) : ℝ) + 1) * m := by exact_mod_cast hb2
    rw [← triangleLoop_affine (Nat.div_lt_iff_lt_mul hm |>.2 hi)
      (s := (i : ℝ) / m) (s' := ((i + 1 : ℕ) : ℝ) / m) _ _ ht]
    · congr 1
      push_cast
      field_simp
      ring
    · exact ⟨(le_div_iff₀ hm').2 hb1', (div_le_iff₀ hm').2 (by linarith)⟩
    · push_cast
      exact ⟨(le_div_iff₀ hm').2 (by linarith), (div_le_iff₀ hm').2 hb2'⟩
  have param : ∀ x : P.Space, ∃ (i : ℕ) (t : ℝ), i < 3 * m ∧ t ∈ Ico (0 : ℝ) 1 ∧
      x.1 (f i) = 1 - t ∧ x.1 (f ((i + 1) % (3 * m))) = t ∧
      P.support x.1 ⊆ {f i, f ((i + 1) % (3 * m))} := by
    intro x
    obtain ⟨i, hi, h | h⟩ := (hP _).1 x.2.2.2.1
    · have hx := eq_single_of_support_subset_singleton x h.subset
      exact ⟨i, 0, hi, ⟨le_rfl, one_pos⟩, by simp [hx], by simp [hx, (hne i hi).symm],
        h.subset.trans (by simp)⟩
    · have hsum := sum_eq_one P x (h ▸ Finset.filter_subset _ _) h.subset
      rw [Finset.sum_pair (hne i hi)] at hsum
      have hmem : f i ∈ P.support x.1 := by simp [h]
      have hpos : 0 < x.1 (f i) := lt_of_le_of_ne (x.2.1 _) ((mem_support.1 hmem).2).symm
      exact ⟨i, x.1 (f ((i + 1) % (3 * m))), hi, ⟨x.2.1 _, by linarith⟩, by linarith, rfl,
        h.subset⟩
  refine ⟨g, fun x y hxy => ?_, Subset.antisymm ?_ ?_, fun i hi => ⟨hg i, hg' i hi⟩⟩
  · obtain ⟨i, t, hi, ht, h0, h1, hs⟩ := param x
    obtain ⟨j, t', hj, ht', h0', h1', hs'⟩ := param y
    have hmem : ∀ (i : ℕ) (t : ℝ), i < 3 * m → t ∈ Ico (0 : ℝ) 1 →
        ((i : ℝ) + t) / m ∈ Ico (0 : ℝ) 3 := fun i t hi ht => by
      have : (i : ℝ) + 1 ≤ (3 * m : ℕ) := by exact_mod_cast hi
      push_cast at this
      exact ⟨by have := ht.1; positivity, (div_lt_iff₀ hm').2 (by linarith [ht.2])⟩
    rw [hval x i t hi (Ico_subset_Icc_self ht) h0 h1 hs,
      hval y j t' hj (Ico_subset_Icc_self ht') h0' h1' hs'] at hxy
    have h := (div_left_inj' hm'.ne').1 (triangleLoop_injOn (hmem i t hi ht) (hmem j t' hj ht') hxy)
    have hij : i = j := by
      have e1 : (i : ℤ) < j + 1 := by
        exact_mod_cast (show (i : ℝ) < j + 1 by linarith [ht.1, ht'.2])
      have e2 : (j : ℤ) < i + 1 := by
        exact_mod_cast (show (j : ℝ) < i + 1 by linarith [ht'.1, ht.2])
      omega
    subst hij
    have htt : t = t' := by linarith
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ ({f i, f ((i + 1) % (3 * m))} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [h0, h0', htt]
      · rw [h1, h1', htt]
    · rw [eq_zero_of_support_subset x hs hv, eq_zero_of_support_subset y hs' hv]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, t, hi, ht, h0, h1, hs⟩ := param x
    have : (i : ℝ) + 1 ≤ (3 * m : ℕ) := by exact_mod_cast hi
    push_cast at this
    exact ⟨_, ⟨by have := ht.1; positivity, (div_lt_iff₀ hm').2 (by linarith [ht.2])⟩,
      (hval x i t hi (Ico_subset_Icc_self ht) h0 h1 hs).symm⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h0 : 0 ≤ r * m := mul_nonneg hr.1 hm'.le
    have hi : ⌊r * m⌋₊ < 3 * m := by
      rw [Nat.floor_lt h0]
      push_cast
      exact mul_lt_mul_of_pos_right hr.2 hm'
    let t : ℝ := r * m - (⌊r * m⌋₊ : ℝ)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (r * m)]⟩
    set i := ⌊r * m⌋₊ with hidef
    let w : ℕ → ℝ := fun v =>
      if v = f i then 1 - t else if v = f ((i + 1) % (3 * m)) then t else 0
    have hw : w ∈ P.points := mem_points_of_mem_faces ((hP _).2 ⟨i, hi, Or.inr rfl⟩)
      (fun v => by simp only [w]; split_ifs <;> linarith [ht.1, ht.2])
      (fun v hv => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
                      simp [w, hv.1, hv.2])
      (by rw [Finset.sum_pair (hne i hi)]; simp [w, (hne i hi).symm])
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [hval ⟨w, hw⟩ i t hi ht (by simp [w]) (by simp [w, (hne i hi).symm])]
    · congr 1
      simp only [t]
      field_simp
      ring
    · intro v hv
      by_contra hv'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
      exact (mem_filter.1 hv).2 (by simp [w, hv'.1, hv'.2])

/-- On an edge of a loop the vector from its first vertex to its second points forwards along a
side. -/
theorem exists_side_of_step {m i : ℕ} (hm : 0 < m) (hi : i < 3 * m) :
    ∃ b : Fin 3, ∀ j, triangleLoop (((i + 1 : ℕ) : ℝ) / m) j - triangleLoop ((i : ℝ) / m) j =
      if j = b + 1 then 1 / (m : ℝ) else if j = b then -(1 / (m : ℝ)) else 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hb1, hb2⟩ : i / m * m ≤ i ∧ i + 1 ≤ (i / m + 1) * m :=
    ⟨Nat.div_mul_le_self i m, Nat.lt_mul_div_succ i hm |>.trans_eq (Nat.mul_comm _ _)⟩
  have hb1' : ((i / m : ℕ) : ℝ) * m ≤ i := by exact_mod_cast hb1
  have hb2' : (i : ℝ) + 1 ≤ (((i / m : ℕ) : ℝ) + 1) * m := by exact_mod_cast hb2
  have hb : i / m < 3 := Nat.div_lt_iff_lt_mul hm |>.2 hi
  have h1 : ((i / m : ℕ) : ℝ) ≤ (i : ℝ) / m := (le_div_iff₀ hm').2 hb1'
  have h2 : ((i + 1 : ℕ) : ℝ) / m ≤ ((i / m : ℕ) : ℝ) + 1 := by
    push_cast; exact (div_le_iff₀ hm').2 hb2'
  have hd : ((i + 1 : ℕ) : ℝ) / m = (i : ℝ) / m + 1 / m := by push_cast; ring
  refine ⟨⟨i / m, hb⟩, fun j => ?_⟩
  have hpos : 0 < 1 / (m : ℝ) := by positivity
  obtain hb0 | hb0 | hb0 : i / m = 0 ∨ i / m = 1 ∨ i / m = 2 := by
    revert hb; generalize i / m = q; omega
  all_goals simp only [hb0, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 ⊢
  · rw [(triangleLoop_side _).1 h1 (by linarith),
      (triangleLoop_side _).1 (by linarith) (by linarith)]
    fin_cases j <;> simp <;> ring
  · rw [(triangleLoop_side _).2.1 h1 (by linarith),
      (triangleLoop_side _).2.1 (by linarith) (by linarith)]
    fin_cases j <;> simp <;> ring
  · rw [(triangleLoop_side _).2.2 h1 (by linarith),
      (triangleLoop_side _).2.2 (by linarith) (by linarith)]
    fin_cases j <;> simp <;> ring

/-- Circles in one stratum, oriented in the order of their vertices, are isomorphic. -/
theorem equivalent_of_circles {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {f f' : ℕ → ℕ}
    (hf : Function.Injective f) (hf' : Function.Injective f') {ℓ : Σ i, L i}
    (hℓ : (ℓ.1 : ℕ) + 1 = c + 2)
    (hP : ∀ s, (P.label s).isSome ↔
      ∃ i < 3 * m, s = {f i} ∨ s = {f i, f ((i + 1) % (3 * m))})
    (hQ : ∀ s, (Q.label s).isSome ↔
      ∃ i < 3 * m', s = {f' i} ∨ s = {f' i, f' ((i + 1) % (3 * m'))})
    (hlP : ∀ s x, P.label s = some x → x = ℓ) (hlQ : ∀ s x, Q.label s = some x → x = ℓ)
    (hoP : ∀ i < 3 * m, P.orient {f i, f ((i + 1) % (3 * m))} =
      if f i < f ((i + 1) % (3 * m)) then 1 else -1)
    (hoQ : ∀ i < 3 * m', Q.orient {f' i, f' ((i + 1) % (3 * m'))} =
      if f' i < f' ((i + 1) % (3 * m')) then 1 else -1) :
    Equivalent P Q := by
  classical
  obtain ⟨g, hg, hr, hgf⟩ := exists_loop_embedding hm hf hP
  obtain ⟨g', hg', hr', hgf'⟩ := exists_loop_embedding hm' hf' hQ
  have hlab : ∀ (R : StratifiedComplex L c), (∀ s x, R.label s = some x → x = ℓ) →
      ∀ x : R.Space, R.labelAt x = some ℓ := fun R hR x => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    exact hy.trans (congrArg some (hR _ _ hy))
  refine ⟨isoOfEmbeddings P Q g g' hg hg' (hr.trans hr'.symm)
    (fun x y _ => by rw [hlab P hlP, hlab Q hlQ]) ?_⟩
  intro s t k hs ht M hsT htT hdet hrow hgM
  obtain ⟨x, hx, hxc⟩ := hsT
  obtain rfl := hlP s x hx
  obtain ⟨y, hy, hyc⟩ := htT
  obtain rfl := hlQ t y hy
  obtain rfl : k = 2 := by omega
  have edge : ∀ (R : StratifiedComplex L c) (N : ℕ) (F : ℕ → ℕ) (G : ℕ → Fin 3 → ℝ)
      (r : Finset ℕ) (hr : r.card = 2), 0 < N → (R.label r).isSome →
      (∀ s, (R.label s).isSome ↔ ∃ i < 3 * N, s = {F i} ∨ s = {F i, F ((i + 1) % (3 * N))}) →
      (∀ i < 3 * N, R.orient {F i, F ((i + 1) % (3 * N))} =
        if F i < F ((i + 1) % (3 * N)) then 1 else -1) →
      (∀ i < 3 * N, G (F i) = triangleLoop ((i : ℝ) / N) ∧
        G (F ((i + 1) % (3 * N))) = triangleLoop (((i + 1 : ℕ) : ℝ) / N)) →
      ∃ b : Fin 3, ∀ j, ((R.orient r : ℤ) : ℝ) *
          (G (r.orderEmbOfFin hr 1) j - G (r.orderEmbOfFin hr 0) j) =
        if j = b + 1 then 1 / (N : ℝ) else if j = b then -(1 / (N : ℝ)) else 0 := by
    intro R N F G r hr hN hsome hR hoR hGF
    obtain ⟨i, hi, h | h⟩ := (hR r).1 hsome
    · rw [h, Finset.card_singleton] at hr; exact absurd hr (by norm_num)
    subst h
    obtain ⟨b, hb⟩ := exists_side_of_step hN hi
    refine ⟨b, fun j => ?_⟩
    rw [← hb j, hoR i hi, ← (hGF i hi).1, ← (hGF i hi).2,
      show (1 : Fin 2) = ⟨2 - 1, by norm_num⟩ from rfl, orderEmbOfFin_last hr two_pos,
      show (0 : Fin 2) = ⟨0, two_pos⟩ from rfl, orderEmbOfFin_zero hr two_pos]
    split_ifs with hlt
    · simp [hlt.le]
    · simp [(not_lt.1 hlt)]
  obtain ⟨b, hb⟩ := edge P m f g s hs hm (by simp [hx]) hP hoP hgf
  obtain ⟨b', hb'⟩ := edge Q m' f' g' t ht hm' (by simp [hy]) hQ hoQ hgf'
  have hg0 := hgM 0
  have hg1 := hgM 1
  simp only [Fin.sum_univ_two] at hg0 hg1
  have hr0 : M 0 0 + M 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 0
  have hr1 : M 1 0 + M 1 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 1
  set σ : ℝ := ((P.orient s : ℤ) : ℝ) with hσ
  set τ : ℝ := ((Q.orient t : ℤ) : ℝ) with hτ
  have hσ2 : σ * σ = 1 := by
    rcases Int.units_eq_one_or (P.orient s) with h | h <;> simp [hσ, h]
  have hdet2 : M.det = M 0 0 - M 1 0 := by
    rw [Matrix.det_fin_two, show M 0 1 = 1 - M 0 0 by linarith, show M 1 1 = 1 - M 1 0 by linarith]
    ring
  have key : ∀ j, σ * τ * M.det * (if j = b + 1 then 1 / (m : ℝ) else
      if j = b then -(1 / (m : ℝ)) else 0) =
        if j = b' + 1 then 1 / (m' : ℝ) else if j = b' then -(1 / (m' : ℝ)) else 0 := by
    intro j
    rw [← hb j, ← hb' j, hdet2]
    have e0 := congrFun hg0 j
    have e1 := congrFun hg1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e0 e1
    rw [show g' (t.orderEmbOfFin ht 1) j - g' (t.orderEmbOfFin ht 0) j =
      (M 0 0 - M 1 0) * (g (s.orderEmbOfFin hs 1) j - g (s.orderEmbOfFin hs 0) j) by
        rw [e0, e1, show M 0 1 = 1 - M 0 0 by linarith, show M 1 1 = 1 - M 1 0 by linarith]
        ring]
    linear_combination (τ * (M 0 0 - M 1 0) *
      (g (s.orderEmbOfFin hs 1) j - g (s.orderEmbOfFin hs 0) j)) * hσ2
  have hp : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
  have hp' : (0 : ℝ) < (m' : ℝ)⁻¹ := by positivity
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
  have hτ0 : τ ≠ 0 := by
    rcases Int.units_eq_one_or (Q.orient t) with h | h <;> simp [hτ, h]
  fin_cases b <;> fin_cases b' <;>
    simp [hσ0, hτ0, hdet, hm.ne', hm'.ne', eq_comm (a := (0 : ℝ))] at h0 h1 h2 <;>
    by_contra hneg <;> nlinarith [hp, hp']

/-- Reversing the plain sphere reverses a join. -/
theorem reverse_joinSphere (c : ℕ) (x : Σ i, L i) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    (joinSphere c x o S).reverse = joinSphere c x (-o) S := by
  refine StratifiedComplex.ext rfl (funext fun u => ?_)
  simp only [reverse, joinSphere, topOrient]
  split_ifs <;> simp

/-- The underlying manifold of the reverse is the reverse. -/
theorem underlying_reverse (P : StratifiedComplex L c) :
    P.reverse.underlying = P.underlying.reverse := by
  refine StratifiedComplex.ext rfl (funext fun u => ?_)
  simp only [underlying, reverse, topOrient]
  split_ifs with h h'
  · rfl
  · exfalso
    obtain ⟨y, hy, hy'⟩ := h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    refine h' ⟨z, hz, ?_⟩
    have h1 := P.card_le hz
    have h2 := z.1.isLt
    have : ((Fin.last n : Fin (n + 1)) : ℕ) = n := rfl
    simp only at hy'
    omega
  · rfl

/-- The link in the reverse is the reverse of the link. -/
theorem link_reverse (P : StratifiedComplex L c) (v : ℕ) :
    P.reverse.link v = (P.link v).reverse := by
  refine StratifiedComplex.ext rfl (funext fun u => ?_)
  simp only [link, reverse, topOrient]
  by_cases hu : v ∈ u ∨ u = ∅
  · simp [hu]
  simp only [hu, if_false]
  split_ifs with h h'
  · simp
  · exfalso
    obtain ⟨y, hy, hy'⟩ := h
    refine h' ⟨y, hy, ?_⟩
    rw [Finset.card_insert_of_notMem (fun hv => hu (Or.inl hv))]
    omega
  · rfl

/-- In a sphere, being modelled on adjacency maps passes to the reverse. -/
theorem IsModelledAt.reverse {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} (hc : 0 < c)
    {v : ℕ} (h : IsModelledAt adj P v) : IsModelledAt adj P.reverse v := by
  obtain ⟨x, o, hx, hcx, h⟩ := h
  have hor : (x.1 : ℕ) = c → P.reverse.orient {v} = -P.orient {v} := fun he =>
    orient_reverse ⟨x, hx, by rw [Finset.card_singleton, he, Nat.add_comm]⟩
  have hE : ∀ {R : StratifiedComplex L (c + 1)}, Equivalent (P.link v) R →
      Equivalent (P.reverse.link v) R.reverse := fun ⟨e⟩ => by
    rw [link_reverse]; exact ⟨e.reverse⟩
  refine ⟨x, -o, hx, hcx, ?_⟩
  rcases h with ⟨hn, ho, he⟩ | ⟨i, y, ε, S, hxy, hS, ho, hε, h0, he⟩
  · exact Or.inl ⟨hn, fun hi => by rw [hor hi, ho hi],
      by rw [← reverse_joinSphere]; exact hE he⟩
  · have hi : 0 < (i : ℕ) := by
      subst hxy; exact lt_of_lt_of_le hc hcx
    refine Or.inr ⟨i, y, ε, S, hxy, hS, fun hi' => ?_, hε, fun h => absurd h hi.ne', ?_⟩
    · rw [hor (by subst hxy; exact hi'), neg_mul, ho hi']
    · rw [← reverse_joinSphere]; exact hE he

/-- The reverse of a decorated sphere is one. -/
theorem IsDefectSphere.reverse {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {i : Fin n} {S : StratifiedComplex L (i + 1)} (h : IsDefectSphere adj S) :
    IsDefectSphere adj S.reverse := by
  refine ⟨fun v hv => (h.1 v hv).reverse (Nat.succ_pos _), ?_⟩
  obtain ⟨o, ⟨e⟩⟩ := h.2
  refine ⟨-o, ?_⟩
  rw [underlying_reverse, ← reverse_joinSphere]
  exact ⟨e.reverse⟩

end DefectTQFT.StratifiedComplex

end
