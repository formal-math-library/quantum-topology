/-
Simple closed curves that run through chosen bands of a disc with bands.
-/
import Canon.Lemmas.Skein.Homotopy.TraceSimpleLoops
import Canon.Lemmas.Surface.StandardGenerators.SimpleCurves

/-!
# Simple closed curves on a disc with bands

On the disc with `2 g` crossed bands and `n` lone bands, for every set of bands there is a simple
closed curve that runs once through each band of the set and through no other band.

## Main result

* `Checks.ArfLink.exists_isSimpleClosed_loneCarrier`: the curve, with the value of an additive
  function of paths on it.
-/

open Set Function Surface Surface.BandModel

noncomputable section

namespace Checks.ArfLink

section Routes

variable {X ι V : Type*} [TopologicalSpace X] [AddCommGroup V] (E : ℝ → X) (N : ℝ) (B : ι → Set X)
  (Φ : ∀ a b : X, Path a b → V) (v : ι → V)

/-- A simple path from the point `E u` of a circle to the point `E w`, through points of the circle
with angles in `C` and through the bands of the list `S`. -/
private def Route (u w : ℝ) (C : Set ℝ) (S : Finset ι) : Prop :=
  ∃ P : Path (E u) (E w), Injective P ∧
    (∀ s, P s ∈ E '' (C ∩ Ico 0 N) ∨ ∃ x ∈ S, P s ∈ B x \ range E) ∧ Φ _ _ P = ∑ x ∈ S, v x

variable {E N B Φ v} {u w z : ℝ} {C D : Set ℝ} {S S' : Finset ι}

private theorem Route.mono (h : Route E N B Φ v u w C S) (hCD : C ∩ Ico 0 N ⊆ D) :
    Route E N B Φ v u w D S := by
  obtain ⟨P, hP, hPl, hPv⟩ := h
  exact ⟨P, hP, fun s => (hPl s).imp_left fun ⟨a, ha, hs⟩ => ⟨a, ⟨hCD ha, ha.2⟩, hs⟩, hPv⟩

/-- Routes that only meet where they are joined make a route. -/
private theorem Route.trans [DecidableEq ι] (hE : InjOn E (Ico 0 N))
    (hB : Pairwise (Disjoint on B)) (hmul : ∀ {a b c : X} (p : Path a b) (r : Path b c),
      Φ _ _ (p.trans r) = Φ _ _ p + Φ _ _ r) (h : Route E N B Φ v u w C S)
    (h' : Route E N B Φ v w z D S') (hCD : C ∩ D ∩ Ico 0 N ⊆ {w}) (hS : Disjoint S S') :
    Route E N B Φ v u z (C ∪ D) (S ∪ S') := by
  obtain ⟨P, hP, hPl, hPv⟩ := h
  obtain ⟨Q, hQ, hQl, hQv⟩ := h'
  refine ⟨P.trans Q, Path.injective_trans hP hQ fun s t hst => ?_, fun s => ?_, ?_⟩
  · have key : P s = E w := by
      rcases hPl s with ⟨a, ha, hs⟩ | ⟨x, hx, hs⟩ <;> rcases hQl t with ⟨b, hb, ht⟩ | ⟨y, hy, ht⟩
      · have hab := hE ha.2 hb.2 (hs.trans (hst.trans ht.symm))
        rw [← hs, hCD ⟨⟨ha.1, hab ▸ hb.1⟩, ha.2⟩]
      · exact (ht.2 ⟨a, hs.trans hst⟩).elim
      · exact (hs.2 ⟨b, ht.trans hst.symm⟩).elim
      · have hxy : x ≠ y := fun hxy => Finset.disjoint_left.1 hS hx (hxy ▸ hy)
        exact (disjoint_left.1 (hB hxy) hs.1 (hst ▸ ht.1)).elim
    exact ⟨hP (key.trans P.target.symm), hQ (hst.symm.trans (key.trans Q.source.symm))⟩
  · have hPQ : P.trans Q s ∈ range P ∪ range Q := Path.trans_range P Q ▸ mem_range_self s
    rcases hPQ with ⟨s', hs'⟩ | ⟨s', hs'⟩
    · rw [← hs']
      exact (hPl s').imp (image_mono (inter_subset_inter_left _ subset_union_left) ·)
        fun ⟨x, hx, hs⟩ => ⟨x, Finset.mem_union_left _ hx, hs⟩
    · rw [← hs']
      exact (hQl s').imp (image_mono (inter_subset_inter_left _ subset_union_right) ·)
        fun ⟨x, hx, hs⟩ => ⟨x, Finset.mem_union_right _ hx, hs⟩
  · rw [hmul, hPv, hQv, Finset.sum_union hS]

/-- The route through one handle, which may take one, both or none of two crossed bands. -/
private theorem Route.handle [DecidableEq ι] (hE : InjOn E (Ico 0 N))
    (hB : Pairwise (Disjoint on B)) (hmul : ∀ {a b c : X} (p : Path a b) (r : Path b c),
      Φ _ _ (p.trans r) = Φ _ _ p + Φ _ _ r) {m : ℝ} (hm : Icc m (m + 7) ⊆ Ico 0 N)
    (hA : ∀ a ∈ Icc m (m + 7), ∀ b ∈ Icc m (m + 7), a ≠ b → Route E N B Φ v a b (uIcc a b) ∅)
    (hS : S = ∅ ∨ Route E N B Φ v m (m + 5) {m, m + 5} S)
    (hS' : S' = ∅ ∨ Route E N B Φ v (m + 2) (m + 7) {m + 2, m + 7} S') (hd : Disjoint S S') :
    Route E N B Φ v m (m + 7) (Icc m (m + 7)) (S ∪ S') := by
  have hI : ∀ t : ℝ, 0 ≤ t → t ≤ 7 → m + t ∈ Icc m (m + 7) := fun t h h' =>
    ⟨by linarith, by linarith⟩
  have h0 : m ∈ Icc m (m + 7) := ⟨le_rfl, by linarith⟩
  have h02 : uIcc m (m + 2) = Icc m (m + 2) := uIcc_of_le (by linarith)
  have h57 : uIcc (m + 5) (m + 7) = Icc (m + 5) (m + 7) := uIcc_of_le (by linarith)
  have h52 : uIcc (m + 5) (m + 2) = Icc (m + 2) (m + 5) := uIcc_of_ge (by linarith)
  rcases hS with rfl | hS <;> rcases hS' with rfl | hS'
  · simpa [uIcc_of_le] using hA m h0 (m + 7) (hI 7 (by norm_num) le_rfl) (by simp)
  · have h1 := hA m h0 (m + 2) (hI 2 (by norm_num) (by norm_num)) (by simp)
    rw [h02] at h1
    refine (h1.trans hE hB hmul hS' ?_ hd).mono ?_
    · rintro a ⟨⟨h2, rfl | rfl⟩, -⟩
      exacts [rfl, absurd h2.2 (by linarith)]
    · rintro a ⟨h2 | rfl | rfl, -⟩
      exacts [⟨h2.1, by linarith [h2.2]⟩, hI 2 (by norm_num) (by norm_num),
        hI 7 (by norm_num) le_rfl]
  · have h1 := hA (m + 5) (hI 5 (by norm_num) (by norm_num)) (m + 7) (hI 7 (by norm_num) le_rfl)
      (by simp)
    rw [h57] at h1
    refine (hS.trans hE hB hmul h1 ?_ hd).mono ?_
    · rintro a ⟨⟨rfl | rfl, h2⟩, -⟩
      exacts [absurd h2.1 (by linarith), rfl]
    · rintro a ⟨(rfl | rfl) | h2, -⟩
      exacts [h0, hI 5 (by norm_num) (by norm_num), ⟨by linarith [h2.1], h2.2⟩]
  · have h1 := hA (m + 5) (hI 5 (by norm_num) (by norm_num)) (m + 2)
      (hI 2 (by norm_num) (by norm_num)) (by simp)
    rw [h52] at h1
    have h2 := hS.trans hE hB hmul h1 (by
      rintro a ⟨⟨rfl | rfl, h2⟩, -⟩
      exacts [absurd h2.1 (by linarith), rfl]) (Finset.disjoint_empty_right _)
    rw [Finset.union_empty] at h2
    refine (h2.trans hE hB hmul hS' ?_ hd).mono ?_
    · rintro a ⟨⟨h3, rfl | rfl⟩, -⟩
      · rfl
      · rcases h3 with (h3 | h3) | h3
        exacts [absurd h3 (by simp), absurd h3 (by simp), absurd h3.2 (by linarith)]
    · rintro a ⟨((rfl | rfl) | h3) | rfl | rfl, -⟩
      exacts [h0, hI 5 (by norm_num) (by norm_num), ⟨by linarith [h3.1], by linarith [h3.2]⟩,
        hI 2 (by norm_num) (by norm_num), hI 7 (by norm_num) le_rfl]

/-- The route through the first handles, one after the other. -/
private theorem Route.handles [DecidableEq ι] (hE : InjOn E (Ico 0 N))
    (hB : Pairwise (Disjoint on B)) (hmul : ∀ {a b c : X} (p : Path a b) (r : Path b c),
      Φ _ _ (p.trans r) = Φ _ _ p + Φ _ _ r) {G : ℕ} (hN : N = 8 * G)
    (hA : ∀ a ∈ Ico 0 N, ∀ b ∈ Ico 0 N, a ≠ b → Route E N B Φ v a b (uIcc a b) ∅) {T : ℕ → Finset ι}
    (hT : Pairwise (Disjoint on T))
    (h : ∀ i < G, Route E N B Φ v (8 * i) (8 * i + 7) (Icc (8 * i) (8 * i + 7)) (T i)) (k : ℕ)
    (hk : k < G) : Route E N B Φ v 0 (8 * k + 7) (Icc 0 (8 * k + 7))
      ((Finset.range (k + 1)).biUnion T) := by
  induction k with
  | zero => simpa using h 0 hk
  | succ k ih =>
    have hkG : (k : ℝ) + 1 + 1 ≤ G := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 := hA (8 * k + 7) ⟨by linarith, by linarith⟩ (8 * k + 8) ⟨by linarith, by linarith⟩
      (by simp)
    rw [uIcc_of_le (by linarith)] at h1
    have h2 := h (k + 1) hk
    rw [show (8 * ((k + 1 : ℕ) : ℝ)) = 8 * k + 8 by push_cast; ring] at h2 ⊢
    have h3 := (ih (by omega)).trans hE hB hmul h1 (by
      rintro a ⟨⟨h2, h3⟩, -⟩
      exact le_antisymm h2.2 h3.1) (Finset.disjoint_empty_right _)
    rw [Finset.union_empty] at h3
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    refine (h3.trans hE hB hmul h2 ?_ ?_).mono ?_
    · rintro a ⟨⟨h4 | h4, h5⟩, -⟩
      exacts [absurd h4.2 (by linarith [h5.1]), le_antisymm h4.2 h5.1]
    · refine (Finset.disjoint_biUnion_left _ _ _).2 fun i hi => hT ?_
      exact (Finset.mem_range.1 hi).ne
    · rintro a ⟨(h4 | h4) | h4, -⟩
      exacts [⟨h4.1, by linarith [h4.2]⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩,
        ⟨by linarith [h4.1], h4.2⟩]

/-- A route round almost the whole circle closes up to a simple closed curve. -/
private theorem Route.exists_isSimpleClosed (hE : InjOn E (Ico 0 N)) (hEc : Continuous E)
    (hN : 1 < N) (hE0 : E N = E 0) (hmul : ∀ {a b c : X} (p : Path a b) (r : Path b c),
      Φ _ _ (p.trans r) = Φ _ _ p + Φ _ _ r)
    (hΦ : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ range E) → Φ _ _ p = 0)
    (h : Route E N B Φ v 0 (N - 1) (Icc 0 (N - 1)) S) :
    ∃ p : Path (E 0) (E 0), p.IsSimpleClosed ∧ Φ _ _ p = ∑ x ∈ S, v x := by
  obtain ⟨P, hP, hPl, hPv⟩ := h
  let R : Path (E (N - 1)) (E 0) :=
    { toFun := fun s => E (N - 1 + s)
      continuous_toFun := hEc.comp (by fun_prop)
      source' := by simp
      target' := by simp [hE0] }
  have h0 : (0 : ℝ) ∈ Ico 0 N := ⟨le_rfl, by linarith⟩
  have hR : ∀ (s : unitInterval), ∀ a ∈ Ico 0 N, R s = E a →
      s = 1 ∧ a = 0 ∨ s ≠ 1 ∧ N - 1 + (s : ℝ) = a := fun s a ha hs => by
    rcases eq_or_ne s 1 with rfl | h1
    · exact Or.inl ⟨rfl, hE ha h0 (hs.symm.trans R.target)⟩
    · exact Or.inr ⟨h1, hE ⟨by linarith [s.2.1], by
        linarith [lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)]⟩ ha hs⟩
  refine ⟨P.trans R, Path.isSimpleClosed_trans hP (fun s t hst => ?_) fun s t hst => ?_, ?_⟩
  · rcases eq_or_ne t 1 with rfl | h1
    · exact ((hR s 0 h0 (hst.trans R.target)).resolve_right fun h => by linarith [h.2, s.2.1]).1
    · have ht : N - 1 + (t : ℝ) ∈ Ico 0 N := ⟨by linarith [t.2.1], by
        linarith [lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)]⟩
      rcases hR s _ ht hst with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [t.2.1]
      · exact Subtype.ext (by linarith)
  · obtain ⟨a, ha, hs⟩ := (hPl s).resolve_right fun ⟨_, _, h⟩ => h.2 ⟨_, hst.symm⟩
    rcases hR t a ha.2 (hst.symm.trans hs.symm) with ⟨rfl, rfl⟩ | ⟨-, h2⟩
    · exact Or.inr ⟨hP (hs.symm.trans P.source.symm), rfl⟩
    · have ht : (t : ℝ) = 0 := le_antisymm (by linarith [ha.1.2]) t.2.1
      refine Or.inl ⟨hP (Eq.trans ?_ P.target.symm), Subtype.ext ht⟩
      rw [← hs, ← h2, ht, add_zero]
  · rw [hmul, hPv, hΦ R fun t => ⟨_, rfl⟩, add_zero]

end Routes

/-- **Simple closed curves on the disc with crossed and lone bands.**  For every list of bands some
simple closed curve runs through these bands, once through each, and through no other band. -/
theorem exists_isSimpleClosed_loneCarrier {g n : ℕ} (hG : 0 < g + n) {V : Type*} [AddCommGroup V]
    (Φ : ∀ a b : ↥(loneCarrier g n), Path a b → V)
    (hmul : ∀ {a b c : ↥(loneCarrier g n)} (p : Path a b) (r : Path b c),
      Φ _ _ (p.trans r) = Φ _ _ p + Φ _ _ r)
    (hdisc : ∀ {a b : ↥(loneCarrier g n)} (p : Path a b),
      (∀ t, (p t : ℂ × ℝ) ∈ range disc) → Φ _ _ p = 0)
    (v : (Fin g ⊕ Fin g) ⊕ Fin n → V)
    (hband : ∀ x {a b : ↥(loneCarrier g n)} (p : Path a b),
      (∀ t, (p t : ℂ × ℝ) = loneBand g n x (1, t)) → Φ _ _ p = v x)
    (T : Finset ((Fin g ⊕ Fin g) ⊕ Fin n)) {o : ↥(loneCarrier g n)} (ho : (o : ℂ × ℝ) = (1, 0)) :
    ∃ p : Path o o, p.IsSimpleClosed ∧ Φ _ _ p = ∑ x ∈ T, v x := by
  classical
  -- the points of the circle, by their angles in steps
  let E : ℝ → ↥(loneCarrier g n) := fun a => ⟨((Circle.exp (step (g + n) * a) : ℂ), 0),
    Or.inl ⟨⟨Circle.exp (step (g + n) * a), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, rfl⟩⟩
  have hEc : Continuous E := by fun_prop
  have hEd : ∀ a, (E a : ℂ × ℝ) ∈ range disc := fun a =>
    ⟨⟨Circle.exp (step (g + n) * a), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, rfl⟩
  have hE : InjOn E (Ico 0 (8 * (g + n : ℕ))) := fun a ha b hb h =>
    eq_of_exp_step_mul_eq hG ha hb
      (Circle.ext (congrArg (fun x : ↥(loneCarrier g n) => (x : ℂ × ℝ).1) h))
  have hG' : (1 : ℝ) ≤ (g + n : ℕ) := by exact_mod_cast hG
  have hE0 : E (8 * (g + n : ℕ)) = E 0 := by
    refine Subtype.ext (Prod.ext (congrArg Subtype.val ?_) rfl)
    show Circle.exp (step (g + n) * (8 * (g + n : ℕ))) = Circle.exp (step (g + n) * 0)
    rw [mul_comm, ← two_pi_eq hG, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
  let B : (Fin g ⊕ Fin g) ⊕ Fin n → Set ↥(loneCarrier g n) := fun x =>
    Subtype.val ⁻¹' range (loneBand g n x)
  have hB : Pairwise (Disjoint on B) := fun x y hxy =>
    (disjoint_range_loneBand g n hxy).preimage _
  -- the outer sides of the bands
  let h : (Fin g ⊕ Fin g) ⊕ Fin n → ℕ := Sum.elim (Sum.elim (fun j => j) fun j => j) fun k => g + k
  let c : (Fin g ⊕ Fin g) ⊕ Fin n → ℕ := Sum.elim (Sum.elim (fun _ => 2) fun _ => 0) fun _ => 0
  have hB0 : ∀ x, loneBand g n x (1, 0) = E (8 * h x + c x) := by
    rintro ((j | j) | j)
    · exact (outerSide_ends _).2.2.1.trans (by simp [E, h, c])
    · exact (outerSide_ends _).1.trans (by simp [E, h, c])
    · exact (outerSide_ends _).1.trans (by simp [E, h, c])
  have hB1 : ∀ x, loneBand g n x (1, 1) = E (8 * h x + c x + 5) := by
    rintro ((j | j) | j)
    · refine (outerSide_ends _).2.2.2.trans ?_
      simp only [E, h, c, Sum.elim_inl, Fin.val_castAdd]
      congr 3
      push_cast
      ring
    · exact (outerSide_ends _).2.1.trans (by simp [E, h, c])
    · exact (outerSide_ends _).2.1.trans (by simp [E, h, c])
  have hh : ∀ x, h x < g + n := by
    rintro ((j | j) | j) <;> simp only [h, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hc : ∀ x, c x = 0 ∨ c x = 2 := by
    rintro ((j | j) | j) <;> simp [c]
  have hinj : ∀ x y, h x = h y → c x = c y → x = y := by
    rintro ((j | j) | j) ((j' | j') | j') h1 h2 <;>
      simp only [h, c, Sum.elim_inl, Sum.elim_inr] at h1 h2 <;>
      first | omega | rw [show j = j' from Fin.ext (by omega)]
  have hR : ∀ x, Route E (8 * (g + n : ℕ)) B Φ v (8 * h x + c x) (8 * h x + c x + 5)
      {(8 * h x + c x : ℝ), (8 * h x + c x + 5 : ℝ)} {x} := fun x => by
    have h1 : (h x : ℝ) + 1 ≤ (g + n : ℕ) := by exact_mod_cast hh x
    have h2 : (c x : ℝ) ≤ 2 := by
      rcases hc x with h3 | h3 <;> rw [h3] <;> norm_num
    let Q : Path (E (8 * h x + c x)) (E (8 * h x + c x + 5)) :=
      { toFun := fun t => ⟨loneBand g n x (1, t), Or.inr (mem_iUnion.2 ⟨x, _, rfl⟩)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (hB0 x)
        target' := Subtype.ext (hB1 x) }
    refine ⟨Q, fun s t hst => ?_, fun s => ?_, ?_⟩
    · exact congrArg Prod.snd (injective_loneBand g n x (congrArg Subtype.val hst))
    · by_cases hs : (Q s : ℂ × ℝ) ∈ range disc
      · have h3 : loneBand g n x (1, s) ∈ range (loneBand g n x) ∩ range disc := ⟨⟨_, rfl⟩, hs⟩
        rw [range_loneBand_inter_range_disc] at h3
        obtain ⟨q, hq, hqt⟩ := h3
        rw [injective_loneBand g n _ hqt] at hq
        rcases hq with rfl | rfl
        · exact Or.inl ⟨_, ⟨Or.inl rfl, by positivity, by linarith⟩, Q.source.symm⟩
        · exact Or.inl ⟨_, ⟨Or.inr rfl, by positivity, by linarith⟩, Q.target.symm⟩
      · exact Or.inr ⟨x, Finset.mem_singleton_self x, ⟨_, rfl⟩, fun ⟨a, ha⟩ => hs (ha ▸ hEd a)⟩
    · rw [hband x Q fun t => rfl, Finset.sum_singleton]
  have hA : ∀ a ∈ Ico (0 : ℝ) (8 * (g + n : ℕ)), ∀ b ∈ Ico (0 : ℝ) (8 * (g + n : ℕ)), a ≠ b →
      Route E (8 * (g + n : ℕ)) B Φ v a b (uIcc a b) ∅ := fun a ha b hb hab => by
    have hu : ∀ s : unitInterval, (1 - (s : ℝ)) * a + s * b ∈ uIcc a b := fun s =>
      (convex_uIcc a b) left_mem_uIcc right_mem_uIcc (by linarith [s.2.2]) s.2.1 (by ring)
    have hu' : uIcc a b ⊆ Ico (0 : ℝ) (8 * (g + n : ℕ)) := ordConnected_Ico.uIcc_subset ha hb
    let Q : Path (E a) (E b) :=
      { toFun := fun s => E ((1 - s) * a + s * b)
        continuous_toFun := hEc.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    refine ⟨Q, fun s t hst => ?_, fun s => Or.inl ⟨_, ⟨hu s, hu' (hu s)⟩, rfl⟩, ?_⟩
    · have h1 := hE (hu' (hu s)) (hu' (hu t)) hst
      have h2 : ((s : ℝ) - t) * (b - a) = 0 := by linear_combination h1
      exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hab.symm)))
    · rw [hdisc Q fun t => hEd _, Finset.sum_empty]
  -- the bands of one handle
  have hS : ∀ (i d : ℕ), (∀ x ∈ T, h x = i ∧ c x = d → {x ∈ T | h x = i ∧ c x = d} = {x}) :=
    fun i d x hx hxi => by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hy => hinj _ _ (hy.2.1.trans hxi.1.symm) (hy.2.2.trans hxi.2.symm),
        fun hy => hy ▸ ⟨hx, hxi⟩⟩
  have hH : ∀ i < g + n, Route E (8 * (g + n : ℕ)) B Φ v (8 * i) (8 * i + 7)
      (Icc (8 * i) (8 * i + 7)) {x ∈ T | h x = i} := fun i hi => by
    have hi' : (i : ℝ) + 1 ≤ (g + n : ℕ) := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hI : Icc (8 * i : ℝ) (8 * i + 7) ⊆ Ico 0 (8 * (g + n : ℕ)) :=
      (Icc_subset_Ico_iff (by linarith)).2 ⟨by linarith, by linarith⟩
    have h1 : ({x ∈ T | h x = i} : Finset _) =
        {x ∈ T | h x = i ∧ c x = 0} ∪ {x ∈ T | h x = i ∧ c x = 2} := by
      ext x
      have := hc x
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    rw [h1]
    refine Route.handle hE hB hmul hI (fun a ha b hb => hA a (hI ha) b (hI hb)) ?_ ?_ ?_
    · refine (Finset.eq_empty_or_nonempty _).imp_right fun ⟨x, hx⟩ => ?_
      obtain ⟨hxT, hx⟩ := Finset.mem_filter.1 hx
      rw [hS i 0 x hxT hx]
      simpa [hx.1, hx.2] using hR x
    · refine (Finset.eq_empty_or_nonempty _).imp_right fun ⟨x, hx⟩ => ?_
      obtain ⟨hxT, hx⟩ := Finset.mem_filter.1 hx
      rw [hS i 2 x hxT hx]
      have h2 := hR x
      rw [hx.1, hx.2, show (8 * i + (2 : ℕ) + 5 : ℝ) = 8 * i + 7 by push_cast; ring] at h2
      exact h2
    · exact Finset.disjoint_filter.2 fun x _ hx hx' => by omega
  have h1 := Route.handles hE hB hmul rfl hA
    (fun i j hij => Finset.disjoint_filter.2 fun x _ hx hx' => hij (hx.symm.trans hx')) hH
    (g + n - 1) (by omega)
  have h2 : (Finset.range (g + n - 1 + 1)).biUnion (fun i => {x ∈ T | h x = i}) = T := by
    ext x
    have := hh x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨h x, by omega, hx, rfl⟩⟩
  rw [h2, Nat.cast_sub hG, show (8 * ((g + n : ℕ) - (1 : ℕ)) + 7 : ℝ) = 8 * (g + n : ℕ) - 1 by
    push_cast; ring] at h1
  obtain ⟨p, hp, hpv⟩ := h1.exists_isSimpleClosed hE hEc (by linarith) hE0 hmul fun p hp =>
    hdisc p fun t => by
      obtain ⟨a, ha⟩ := hp t
      exact ha ▸ hEd a
  have hE1 : E 0 = o := Subtype.ext (Eq.trans (by simp [E]) ho.symm)
  exact hE1 ▸ ⟨p, hp, hpv⟩

end Checks.ArfLink
