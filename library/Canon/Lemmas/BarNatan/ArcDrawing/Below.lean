/-
Pictures below a line.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Pieces
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.ArcDrawing.LabelledSweep
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Pictures below a line

## Main definitions

* `RefinedNotions.IsBelow D C L x h c a A`: a picture of the holes `C` below the height `h`.
* `RefinedNotions.IsLabelling D g s o C L x h c a A F`: labels for its regions.

## Main results

* `RefinedNotions.exists_isBelow`: whatever can be built up has a picture with labelled regions.
-/

open Set Metric BarNatan ArcDiagram
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- The holes `C` of the wiring diagram `D` and its arcs are drawn in the plane.  The hole `i` has
the centre `c i` and the axis `a i`, and `A e` is the arc with the end `e`.  From the height `h` on
the picture consists of the vertical half lines over the numbers `x e` for the marked points `e` of
the list `L`. -/
structure IsBelow (D : ArcDiagram ι ks k) (C : Finset ι)
    (L : List (ArcEnd ι ks k)) (x : ArcEnd ι ks k → ℝ) (h : ℝ) (c a : ι → ℂ)
    (A : ArcEnd ι ks k → Set ℂ) : Prop where
  pair_eq : ∀ e, A (D.pair e) = A e
  eq_empty : ∀ e, ¬IsActive C L e → A e = ∅
  isClosed : ∀ e, IsClosed (A e)
  isPreconnected : ∀ e, IsPreconnected (A e)
  disjoint : ∀ e f, f ≠ e → f ≠ D.pair e → Disjoint (A e) (A f)
  above : ∀ e (z : ℂ), h ≤ z.im →
    (z ∈ A e ↔ e ∈ L ∧ z.re = x e ∨ D.pair e ∈ L ∧ z.re = x (D.pair e))
  bounded : ∃ R, ∀ e, ∀ z ∈ A e, |z.re| ≤ R ∧ -R ≤ z.im
  axis_ne : ∀ i ∈ C, a i ≠ 0
  hole_below : ∀ i ∈ C, ∀ z ∈ closedBall (c i) (3 * ‖a i‖), z.im < h
  hole_disjoint : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
    Disjoint (closedBall (c i) (3 * ‖a i‖)) (closedBall (c j) (3 * ‖a j‖))
  spokes : ∀ i ∈ C, ∀ w, ‖w‖ ≤ 3 → ((∃ e, c i + a i * w ∈ A e) ↔ w ∈ spokes (ks i))
  mark : ∀ i ∈ C, ∀ j, c i + a i * (2 * markedPoint (ks i) j) ∈ A (Sum.inr ⟨i, j⟩)
  curve : ∀ e, ∀ z ∈ A e, (∀ i ∈ C, 2 * ‖a i‖ < ‖z - c i‖) → PlaneCurve.IsCurveAt (A e) z

/-- The sum of the jumps of the labels `g` at the lines to the left of the number `y`. -/
def lineSum (D : ArcDiagram ι ks k) (g : ArcEnd ι ks k → ℚ) (x : ArcEnd ι ks k → ℝ)
    (L : List (ArcEnd ι ks k)) (y : ℝ) : ℚ :=
  (L.map fun e => if x e < y then g (D.pair e) - g e else 0).sum

/-- The function `F` labels the regions of a picture.  The labels are `g e` next to the marked point
`e` of a hole, `s i` around a hole `i` without marked points, and `o` to the left of all lines. -/
structure IsLabelling (D : ArcDiagram ι ks k) (g : ArcEnd ι ks k → ℚ) (s : ι → ℚ) (o : ℚ)
    (C : Finset ι) (L : List (ArcEnd ι ks k)) (x : ArcEnd ι ks k → ℝ) (h : ℝ) (c a : ι → ℂ)
    (A : ArcEnd ι ks k → Set ℂ) (F : ℂ → ℚ) : Prop where
  eventually_eq : ∀ z, (∀ e, z ∉ A e) → (∀ i ∈ C, ∀ j, ∀ r ∈ Icc (0 : ℝ) 2,
    z ≠ c i + a i * (r * markedPoint (ks i) j)) → ∀ᶠ y in 𝓝 z, F y = F z
  above : ∀ z : ℂ, h ≤ z.im → (∀ e ∈ L, z.re ≠ x e) → F z = o + lineSum D g x L z.re
  sector : ∀ i ∈ C, ∀ j, ∀ r ∈ Ioc (0 : ℝ) 3,
    ∀ t ∈ Ioo (lineHeight (ks i) j - 2 / ks i) (lineHeight (ks i) j),
      F (c i + a i * (r * Complex.exp ((t * Real.pi : ℝ) * Complex.I))) = g (Sum.inr ⟨i, j⟩)
  bare : ∀ i ∈ C, ks i = 0 → ∀ w, ‖w‖ ≤ 3 → F (c i + a i * w) = s i

variable {D : ArcDiagram ι ks k} {C : Finset ι} {L L₁ L₂ M : List (ArcEnd ι ks k)}
  {x : ArcEnd ι ks k → ℝ} {h : ℝ} {c a : ι → ℂ} {A T : ArcEnd ι ks k → Set ℂ}
  {g : ArcEnd ι ks k → ℚ} {s : ι → ℚ} {o : ℚ} {F : ℂ → ℚ}

/-! ### Sums of jumps -/

section LineSum

variable {D : ArcDiagram ι ks k} {g : ArcEnd ι ks k → ℚ} {x x' : ArcEnd ι ks k → ℝ}
  {L L' : List (ArcEnd ι ks k)} {y : ℝ} {p q : ℚ}

theorem lineSum_append :
    lineSum D g x (L ++ L') y = lineSum D g x L y + lineSum D g x L' y := by
  simp [lineSum]

theorem lineSum_congr (h : ∀ e ∈ L, x e = x' e) : lineSum D g x L y = lineSum D g x' L y := by
  rw [lineSum, lineSum, List.map_congr_left fun e he => by rw [h e he]]

/-- The jumps add up to the difference of the values at the ends of a chain. -/
theorem IsChained.sum_eq (h : IsChained D g p L q) :
    (L.map fun e => g (D.pair e) - g e).sum = q - p := by
  induction L generalizing p with
  | nil => simp [show p = q from h]
  | cons e L ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.sum_cons, ih h2, h1]
    ring

/-- The sum to the right of a chain of lines. -/
theorem IsChained.lineSum_eq (h : IsChained D g p L q) (hy : ∀ e ∈ L, x e < y) :
    lineSum D g x L y = q - p := by
  rw [← h.sum_eq, lineSum, List.map_congr_left fun e he => if_pos (hy e he)]

theorem lineSum_of_le (h : ∀ e ∈ L, y ≤ x e) : lineSum D g x L y = 0 := by
  rw [lineSum, List.map_congr_left fun e he => if_neg (h e he).not_gt]
  simp

/-- Between the lines the sum is locally constant. -/
theorem eventually_lineSum_eq (h : ∀ e ∈ L, y ≠ x e) :
    ∀ᶠ y' in 𝓝 y, lineSum D g x L y' = lineSum D g x L y := by
  have h1 : ∀ᶠ y' in 𝓝 y, ∀ e ∈ {e | e ∈ L}, (x e < y' ↔ x e < y) := by
    refine (Filter.eventually_all_finite L.finite_toSet).2 fun e he => ?_
    rcases (h e he).lt_or_gt with h2 | h2
    · filter_upwards [Iio_mem_nhds h2] with y' hy'
      exact iff_of_false (not_lt.2 (le_of_lt hy')) h2.not_gt
    · filter_upwards [Ioi_mem_nhds h2] with y' hy'
      exact iff_of_true hy' h2
  filter_upwards [h1] with y' hy'
  rw [lineSum, lineSum, List.map_congr_left fun e he => if_congr (hy' e he) rfl rfl]

/-- The values along a chain. -/
theorem IsChained.apply_ofFn {n : ℕ} {f : Fin n → ArcEnd ι ks k}
    (h : IsChained D g p (List.ofFn f) q) (j : Fin n) :
    g (f j) = p + ∑ l, if l < j then g (D.pair (f l)) - g (f l) else 0 := by
  have hj : (j : ℕ) < (List.ofFn f).length := by simp
  rw [← List.take_append_drop j (List.ofFn f), isChained_append] at h
  obtain ⟨w, h1, h2⟩ := h
  rw [List.drop_eq_getElem_cons hj, List.getElem_ofFn] at h2
  have h3 := h1.sum_eq
  rw [List.map_take, List.map_ofFn, List.sum_take_ofFn] at h3
  simp only [← Finset.sum_filter]
  rw [h2.1]
  exact (sub_eq_iff_eq_add'.1 h3.symm)

end LineSum

/-- The empty picture. -/
theorem isBelow_empty : IsBelow D ∅ [] x h c a fun _ => ∅ where
  pair_eq _ := rfl
  eq_empty _ _ := rfl
  isClosed _ := isClosed_empty
  isPreconnected _ := isPreconnected_empty
  disjoint _ _ _ _ := disjoint_empty _
  above e z _ := by simp
  bounded := ⟨0, fun _ _ hz => hz.elim⟩
  axis_ne _ hi := absurd hi (Finset.notMem_empty _)
  hole_below _ hi := absurd hi (Finset.notMem_empty _)
  hole_disjoint _ hi := absurd hi (Finset.notMem_empty _)
  spokes _ hi := absurd hi (Finset.notMem_empty _)
  mark _ hi := absurd hi (Finset.notMem_empty _)
  curve _ _ hz := hz.elim

/-- The holes lie below the height `h`. -/
theorem IsBelow.hole_im_lt (hA : IsBelow D C L x h c a A) {i : ι} (hi : i ∈ C) {w : ℂ}
    (hw : ‖w‖ ≤ 3) : (c i + a i * w).im < h := by
  refine hA.hole_below i hi _ ?_
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

/-- The empty picture has one region. -/
theorem isLabelling_empty : IsLabelling D g s o ∅ [] x h c a (fun _ => ∅) fun _ => o where
  eventually_eq _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  above z _ _ := by simp [lineSum]
  sector _ hi := absurd hi (Finset.notMem_empty _)
  bare _ hi := absurd hi (Finset.notMem_empty _)

/-! ### Passing the lowest point of an arc -/

/-- An arc with one lowest point is added to a picture. -/
theorem IsBelow.arc {e₀ : ArcEnd ι ks k} (hL : IsLine D C (L₁ ++ e₀ :: D.pair e₀ :: L₂))
    (hx : (L₁ ++ e₀ :: D.pair e₀ :: L₂).Pairwise fun e f => x e < x f)
    (hA : IsBelow D C (L₁ ++ L₂) x (h - 1) c a A)
    (hF : IsLabelling D g s o C (L₁ ++ L₂) x (h - 1) c a A F) :
    ∃ A' F', IsBelow D C (L₁ ++ e₀ :: D.pair e₀ :: L₂) x h c a A' ∧
      IsLabelling D g s o C (L₁ ++ e₀ :: D.pair e₀ :: L₂) x h c a A' F' := by
  classical
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hx
  obtain ⟨-, ⟨⟨hpq, hx₂⟩, hx₂', -⟩, hx₁⟩ := hx
  obtain ⟨K, V, hKc, hKp, hKb, hKa, hKs, hVK, hVb, hVa⟩ := exists_cup hpq (h - 1)
  have hne : D.pair e₀ ≠ e₀ := D.pair_ne e₀
  have hact {e : ArcEnd ι ks k} := hL.isActive_arc (y := e)
  have hL' {e : ArcEnd ι ks k} (h1 : e ≠ e₀) (h2 : e ≠ D.pair e₀) :
      e ∈ L₁ ++ e₀ :: D.pair e₀ :: L₂ ↔ e ∈ L₁ ++ L₂ := by
    simp only [List.mem_append, List.mem_cons]
    tauto
  -- the new arc does not meet the other ones
  have hK {e : ArcEnd ι ks k} : Disjoint K (A e) := by
    refine disjoint_left.2 fun z hz hze => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hKb z hz
    have key (f : ArcEnd ι ks k) (hf : f ∈ L₁ ++ L₂) : z.re ≠ x f := by
      rintro h4
      rcases List.mem_append.1 hf with hf | hf
      · linarith [(hx₁ f hf).1]
      · linarith [hx₂' f hf]
    rcases (hA.above e z h3).1 hze with ⟨h4, h5⟩ | ⟨h4, h5⟩
    exacts [key _ h4 h5, key _ h4 h5]
  set A' : ArcEnd ι ks k → Set ℂ :=
    fun e => if e = e₀ ∨ e = D.pair e₀ then K else A e with hA'
  have hA₁ {e : ArcEnd ι ks k} (he : e = e₀ ∨ e = D.pair e₀) : A' e = K := if_pos he
  have hA₂ {e : ArcEnd ι ks k} (he : ¬(e = e₀ ∨ e = D.pair e₀)) : A' e = A e := if_neg he
  have hpair {e : ArcEnd ι ks k} :
      D.pair e = e₀ ∨ D.pair e = D.pair e₀ ↔ e = e₀ ∨ e = D.pair e₀ := by
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (by rw [← h1, D.pair_pair])
      · exact Or.inl (by rw [← D.pair_pair e, h1, D.pair_pair])
    · rintro (rfl | rfl)
      exacts [Or.inr rfl, Or.inl (D.pair_pair _)]
  have hA₀ {e : ArcEnd ι ks k} (he : e = e₀ ∨ e = D.pair e₀) : A e = ∅ :=
    hA.eq_empty e fun h1 => by
      have := hact.1 h1
      tauto
  -- below the new arc nothing has changed
  have hbelow {e : ArcEnd ι ks k} {z : ℂ} (hz : z.im < h - 1) : z ∈ A' e ↔ z ∈ A e := by
    by_cases he : e = e₀ ∨ e = D.pair e₀
    · rw [hA₁ he, hA₀ he]
      exact ⟨fun h2 => absurd (hKb z h2).2 hz.not_ge, fun h2 => h2.elim⟩
    · rw [hA₂ he]
  have hV {z : ℂ} (hz : z.im < h - 1) : z ∉ V := fun h1 => (hVb z h1).not_gt hz
  refine ⟨A', fun z => F z + if z ∈ V then g (D.pair e₀) - g e₀ else 0,
    ⟨fun e => ?_, fun e he => ?_, fun e => ?_, fun e => ?_, fun e f h1 h2 => ?_,
    fun e z hz => ?_, ?_, hA.axis_ne,
    fun i hi z hz => (hA.hole_below i hi z hz).trans (by linarith), hA.hole_disjoint,
    fun i hi w hw => ?_, fun i hi j => ?_, fun e z hz hzC => ?_⟩, fun z hz hzC => ?_,
    fun z hz hzL => ?_, fun i hi j r hr t ht => ?_, fun i hi h0 w hw => ?_⟩
  · by_cases he : e = e₀ ∨ e = D.pair e₀
    · rw [hA₁ he, hA₁ (hpair.2 he)]
    · rw [hA₂ he, hA₂ (hpair.not.2 he), hA.pair_eq]
  · have h1 : ¬(e = e₀ ∨ e = D.pair e₀) := by
      rintro (rfl | rfl) <;> exact he (Or.inl (by simp))
    rw [hA₂ h1]
    exact hA.eq_empty e fun h2 => he (hact.1 h2).1
  · by_cases he : e = e₀ ∨ e = D.pair e₀
    · rwa [hA₁ he]
    · rw [hA₂ he]
      exact hA.isClosed e
  · by_cases he : e = e₀ ∨ e = D.pair e₀
    · rwa [hA₁ he]
    · rw [hA₂ he]
      exact hA.isPreconnected e
  · by_cases he : e = e₀ ∨ e = D.pair e₀ <;> by_cases hf : f = e₀ ∨ f = D.pair e₀
    · exfalso
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      exacts [h1 rfl, h2 rfl, h2 (D.pair_pair _).symm, h1 rfl]
    · rw [hA₁ he, hA₂ hf]
      exact hK
    · rw [hA₂ he, hA₁ hf]
      exact hK.symm
    · rw [hA₂ he, hA₂ hf]
      exact hA.disjoint e f h1 h2
  · by_cases he : e = e₀ ∨ e = D.pair e₀
    · rw [hA₁ he, hKa z (by linarith)]
      rcases he with rfl | rfl
      · simp
      · simp [D.pair_pair, or_comm]
    · have he' := hpair.not.2 he
      rw [hA₂ he, hA.above e z (by linarith), hL' (by tauto) (by tauto), hL' (by tauto) (by tauto)]
  · obtain ⟨R, hR⟩ := hA.bounded
    refine ⟨|R| + |x e₀| + |x (D.pair e₀)| + |h - 1|, fun e z hz => ?_⟩
    have e1 := abs_nonneg R
    have e2 := abs_nonneg (x e₀)
    have e3 := abs_nonneg (x (D.pair e₀))
    have e4 := abs_nonneg (h - 1)
    by_cases he : e = e₀ ∨ e = D.pair e₀
    · rw [hA₁ he] at hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := hKb z hz
      exact ⟨abs_le.2 ⟨by linarith [neg_abs_le (x e₀)], by linarith [le_abs_self (x (D.pair e₀))]⟩,
        by linarith [neg_abs_le (h - 1)]⟩
    · rw [hA₂ he] at hz
      obtain ⟨h1, h2⟩ := hR e z hz
      exact ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩
  · rw [← hA.spokes i hi w hw]
    refine exists_congr fun e => hbelow (hA.hole_below i hi _ ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · refine (hbelow (hA.hole_below i hi _ ?_)).2 (hA.mark i hi j)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm, norm_mul,
      norm_markedPoint]
    norm_num
    nlinarith [norm_nonneg (a i)]
  · by_cases he : e = e₀ ∨ e = D.pair e₀
    · rw [hA₁ he] at hz ⊢
      exact hKs z hz
    · rw [hA₂ he] at hz ⊢
      exact hA.curve e z hz hzC
  · have h1 : z ∉ K := hA₁ (Or.inl rfl) ▸ hz e₀
    have h2 (e : ArcEnd ι ks k) : z ∉ A e := fun he => by
      by_cases h3 : e = e₀ ∨ e = D.pair e₀
      · exact (hA₀ h3).subset he
      · exact hz e (by rwa [hA₂ h3])
    filter_upwards [hF.eventually_eq z h2 hzC, hVK z h1] with y hy hy'
    simp only [hy, hy']
  · simp only [List.mem_append, List.mem_cons] at hzL
    rw [hF.above z (by linarith) fun e he => hzL e (by
      rw [List.mem_append] at he
      tauto)]
    have h1 := hVa z (by linarith)
    have h2 := hzL e₀ (by tauto)
    have h3 := hzL (D.pair e₀) (by tauto)
    simp only [lineSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      D.pair_pair, h1, mem_Ioo]
    rcases h2.lt_or_gt with h4 | h4
    · rw [if_neg fun h6 => h4.not_gt h6.1, if_neg h4.not_gt, if_neg (h4.trans hpq).not_gt]
      ring
    · rcases h3.lt_or_gt with h5 | h5
      · rw [if_pos ⟨h4, h5⟩, if_pos h4, if_neg h5.not_gt]
        ring
      · rw [if_neg fun h6 => h5.not_gt h6.2, if_pos h4, if_pos h5]
        ring
  · have h1 := hA.hole_im_lt hi (w := r * Complex.exp ((t * Real.pi : ℝ) * Complex.I))
      (by rw [norm_mul_exp hr.1.le]; exact hr.2)
    simp only [if_neg (hV h1), add_zero]
    exact hF.sector i hi j r hr t ht
  · simp only [if_neg (hV (hA.hole_im_lt hi hw)), add_zero]
    exact hF.bare i hi h0 w hw

/-! ### Continuing the arcs -/

/-- The sets `T e` continue the arcs that are cut at the height `h`. -/
structure IsTail (L : List (ArcEnd ι ks k)) (x : ArcEnd ι ks k → ℝ) (h : ℝ)
    (A T : ArcEnd ι ks k → Set ℂ) : Prop where
  eq_empty : ∀ e ∉ L, T e = ∅
  isClosed : ∀ e, IsClosed (T e)
  isPreconnected : ∀ e, IsPreconnected (T e)
  foot_mem : ∀ e ∈ L, (⟨x e, h⟩ : ℂ) ∈ T e
  eq_foot : ∀ e f, ∀ z ∈ T e, z ∈ A f → z.im ≤ h → z = ⟨x e, h⟩
  disjoint : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → Disjoint (T e) (T f)

theorem IsTail.disjoint_of_ne (hT : IsTail L x h A T) {e f : ArcEnd ι ks k} (hef : e ≠ f) :
    Disjoint (T e) (T f) := by
  by_cases he : e ∈ L
  · by_cases hf : f ∈ L
    · exact hT.disjoint e he f hf hef
    · rw [hT.eq_empty f hf]
      exact disjoint_empty _
  · rw [hT.eq_empty e he]
    exact empty_disjoint _

/-- The arcs up to the height `h`, with their continuations. -/
def grow (D : ArcDiagram ι ks k) (h : ℝ) (A T : ArcEnd ι ks k → Set ℂ)
    (e : ArcEnd ι ks k) : Set ℂ :=
  A e ∩ {z | z.im ≤ h} ∪ (T e ∪ T (D.pair e))

namespace IsBelow

variable (hA : IsBelow D C L x h c a A) (hT : IsTail L x h A T)
include hA

/-- The arcs are cut in the points at the height `h`. -/
theorem foot_mem {e : ArcEnd ι ks k} (he : e ∈ L) : (⟨x e, h⟩ : ℂ) ∈ A e :=
  (hA.above e _ le_rfl).2 (Or.inl ⟨he, rfl⟩)

/-- The part of an arc below the height `h` is connected. -/
theorem isPreconnected_inter (e : ArcEnd ι ks k) :
    IsPreconnected (A e ∩ {z | z.im ≤ h}) := by
  have hc : Continuous fun z : ℂ => (⟨z.re, min z.im h⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.min continuous_const))
  have h1 : (fun z : ℂ => (⟨z.re, min z.im h⟩ : ℂ)) '' A e = A e ∩ {z | z.im ≤ h} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, min_le_right w.im h⟩
      rcases le_total w.im h with h2 | h2
      · simpa only [min_eq_left h2] using hw
      · simpa only [min_eq_right h2] using
          (hA.above e ⟨w.re, h⟩ (le_refl h)).2 ((hA.above e w h2).1 hw)
    · rintro ⟨hz, hz'⟩
      exact ⟨z, hz, Complex.ext rfl (min_eq_left hz')⟩
  rw [← h1]
  exact (hA.isPreconnected e).image _ hc.continuousOn

theorem grow_pair (e : ArcEnd ι ks k) : grow D h A T (D.pair e) = grow D h A T e := by
  rw [grow, grow, hA.pair_eq, D.pair_pair, union_comm (T (D.pair e))]

include hT

theorem isClosed_grow (e : ArcEnd ι ks k) : IsClosed (grow D h A T e) :=
  ((hA.isClosed e).inter (isClosed_le Complex.continuous_im continuous_const)).union
    ((hT.isClosed e).union (hT.isClosed _))

theorem isPreconnected_grow (e : ArcEnd ι ks k) : IsPreconnected (grow D h A T e) := by
  have key {S : Set ℂ} (hS : IsPreconnected S) {f : ArcEnd ι ks k}
      (hf : f ∈ L → (⟨x f, h⟩ : ℂ) ∈ S) : IsPreconnected (S ∪ T f) := by
    by_cases hfL : f ∈ L
    · exact hS.union _ (hf hfL) (hT.foot_mem f hfL) (hT.isPreconnected f)
    · rwa [hT.eq_empty f hfL, union_empty]
  rw [grow, ← union_assoc]
  refine key (key (hA.isPreconnected_inter e) fun he => ⟨hA.foot_mem he, le_refl h⟩) fun he =>
    Or.inl ⟨?_, le_refl h⟩
  rw [← hA.pair_eq]
  exact hA.foot_mem he

theorem disjoint_grow {e f : ArcEnd ι ks k} (h₁ : f ≠ e) (h₂ : f ≠ D.pair e) :
    Disjoint (grow D h A T e) (grow D h A T f) := by
  have hAT {e f : ArcEnd ι ks k} (h₁ : f ≠ e) (h₂ : f ≠ D.pair e) :
      Disjoint (A e ∩ {z | z.im ≤ h}) (T f) := by
    refine disjoint_left.2 fun z hz hzf => ?_
    have hf : f ∈ L := by
      by_contra hf
      rw [hT.eq_empty f hf] at hzf
      exact hzf
    have h3 := hT.eq_foot f e z hzf hz.1 hz.2
    exact disjoint_left.1 (hA.disjoint e f h₁ h₂) hz.1 (h3 ▸ hA.foot_mem hf)
  have h₃ : D.pair f ≠ e := fun h => h₂ (by rw [← h, D.pair_pair])
  have h₄ : D.pair f ≠ D.pair e := fun h => h₁ (by rw [← D.pair_pair f, h, D.pair_pair])
  have h₅ : e ≠ D.pair f := h₃.symm
  have h₆ : D.pair e ≠ D.pair f := h₄.symm
  have h₇ : D.pair e ≠ f := h₂.symm
  simp only [grow, disjoint_union_left, disjoint_union_right]
  refine ⟨⟨(hA.disjoint e f h₁ h₂).mono inter_subset_left inter_subset_left,
    (hAT h₁.symm h₅).symm, ?_⟩, ⟨hAT h₁ h₂, hT.disjoint_of_ne h₁.symm, hT.disjoint_of_ne h₇⟩,
    hAT h₃ h₄, hT.disjoint_of_ne h₅, hT.disjoint_of_ne h₆⟩
  exact (hAT h₇ h₆).symm

end IsBelow

/-! ### Passing a hole -/

/-- The marked points of the unit circle are turned into each other. -/
theorem markedPoint_finRotate {n : ℕ} (j : Fin n) :
    markedPoint n (finRotate n j) = Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) *
      markedPoint n j := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  rw [markedPoint, markedPoint, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  rcases Nat.lt_or_ge (j + 1) n with h | h
  · have h1 : ((finRotate n j : ℕ) : ℝ) = j + 1 := by
      rw [coe_finRotate_eq_mod, Nat.mod_eq_of_lt h]
      push_cast
      rfl
    rw [h1]
    congr 3
    field_simp
    ring
  · have h1 : ((finRotate n j : ℕ) : ℝ) = 0 := by
      rw [coe_finRotate_eq_mod, show (j : ℕ) + 1 = n by omega, Nat.mod_self, Nat.cast_zero]
    have h2 : (n : ℝ) = j + 1 := by
      exact_mod_cast (show n = j + 1 by omega)
    have h3 : (2 * Real.pi / n + ((2 * j + 1) / n - 1) * Real.pi : ℝ) =
        ((2 * 0 + 1) / n - 1) * Real.pi + 2 * Real.pi := by
      have h4 : (j : ℝ) = n - 1 := by linarith
      rw [h4]
      field_simp
      ring
    rw [h1, h3, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h4 : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact Complex.exp_two_pi_mul_I
    rw [h4, mul_one]

/-- A rotated list of the marked points of a hole. -/
theorem exists_eq_ofFn {i : ι} (hM : M ~r holeEnds i) : ∃ (σ : Equiv.Perm (Fin (ks i))) (η : ℂ),
    ‖η‖ = 1 ∧ M = List.ofFn (fun l => Sum.inr ⟨i, σ l⟩) ∧
      ∀ l, markedPoint (ks i) (σ l) = η * markedPoint (ks i) l := by
  obtain ⟨m, rfl⟩ := hM.symm
  refine ⟨finRotate (ks i) ^ m, Complex.exp ((2 * Real.pi / ks i : ℝ) * Complex.I) ^ m, ?_, ?_, ?_⟩
  · rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  · have h1 (l : Fin (ks i)) : ((finRotate (ks i) ^ m) l : ℕ) = (l + m) % ks i := by
      clear hM
      induction m with
      | zero => simp [Nat.mod_eq_of_lt l.2]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate_eq_mod, ih, Nat.mod_add_mod, add_assoc]
    refine List.ext_getElem (by simp [holeEnds]) fun t ht ht' => ?_
    have h2 : t < ks i := by simpa using ht'
    rw [List.getElem_rotate, List.getElem_ofFn]
    simp only [holeEnds, List.getElem_ofFn, List.length_ofFn]
    exact congrArg (fun j => (Sum.inr ⟨i, j⟩ : ArcEnd ι ks k)) (Fin.ext (h1 ⟨t, h2⟩).symm)
  · clear hM
    induction m with
    | zero => simp
    | succ m ih =>
      intro l
      rw [pow_succ', Equiv.Perm.mul_apply, markedPoint_finRotate, ih, pow_succ', mul_assoc]

/-- A smooth curve in an affine coordinate. -/
theorem isCurveAt_preimage {K : Set ℂ} {b v z : ℂ} (hb : b ≠ 0)
    (hK : PlaneCurve.IsCurveAt K ((z - v) / b)) :
    PlaneCurve.IsCurveAt ((fun z => (z - v) / b) ⁻¹' K) z := by
  obtain ⟨U, f, hU, hzU, hf, hdf, hfU⟩ := hK
  have hφ : ContDiff ℝ ∞ fun z : ℂ => (z - v) / b := by
    simp only [div_eq_mul_inv]
    fun_prop
  refine ⟨(fun z => (z - v) / b) ⁻¹' U, fun z => f ((z - v) / b), hU.preimage hφ.continuous, hzU,
    hf.comp hφ.contDiffOn fun _ h => h, fun h0 => hdf ?_, ?_⟩
  · have h1 : HasFDerivAt f (fderiv ℝ f ((z - v) / b)) ((z - v) / b) :=
      ((hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    ext1 w
    have h2 : HasDerivAt (fun t : ℝ => ((z + t * (b * w)) - v) / b) w 0 := by
      have h3 := (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (b * w)).const_add z).sub_const
        v).div_const b
      simpa [mul_div_cancel_left₀ _ hb] using h3
    have h4 : HasDerivAt (fun t : ℝ => f (((z + t * (b * w)) - v) / b))
        (fderiv ℝ f ((z - v) / b) w) 0 := by
      have h5 : ((z + ((0 : ℝ) : ℂ) * (b * w)) - v) / b = (z - v) / b := by simp
      exact HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) (h5.symm ▸ h1) h2
    have h5 : HasDerivAt (fun t : ℝ => f (((z + t * (b * w)) - v) / b)) 0 0 := by
      have h6 : HasFDerivAt (fun z => f ((z - v) / b)) (0 : ℂ →L[ℝ] ℝ) z := by
        rw [← h0]
        exact ((h1.differentiableAt.comp z (hφ.differentiable (by simp) z))).hasFDerivAt
      have h7 : HasDerivAt (fun t : ℝ => z + t * (b * w)) (1 * (b * w)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (b * w)).const_add z
      have h8 : z + ((0 : ℝ) : ℂ) * (b * w) = z := by simp
      exact HasFDerivAt.comp_hasDerivAt (l := fun z => f ((z - v) / b)) (0 : ℝ) (h8.symm ▸ h6) h7
    exact h4.unique h5
  · ext w
    exact Set.ext_iff.1 hfU ((w - v) / b)

/-- A vertical half line is a smooth curve above its end. -/
theorem isCurveAt_ray {u t : ℝ} {z : ℂ} (ht : t < z.im) :
    PlaneCurve.IsCurveAt {z | z.re = u ∧ t ≤ z.im} z := by
  refine ⟨{w | t < w.im}, fun w => w.re - u, isOpen_lt continuous_const Complex.continuous_im, ht,
    (Complex.reCLM.contDiff.sub contDiff_const).contDiffOn, fun h0 => ?_, ?_⟩
  · have h1 : HasFDerivAt (fun w : ℂ => w.re - u) Complex.reCLM z :=
      Complex.reCLM.hasFDerivAt.sub_const u
    have h2 := congrArg (fun l : ℂ →L[ℝ] ℝ => l 1) (h1.fderiv.symm.trans h0)
    simp at h2
  · ext w
    constructor
    · exact fun h => ⟨sub_eq_zero.2 h.1.1, h.2⟩
    · exact fun h => ⟨⟨sub_eq_zero.1 h.1, le_of_lt h.2⟩, h.2⟩

/-- A free interval between two finite sets of lines. -/
theorem exists_gap {E : Type*} {x : E → ℝ} {L₁ L₂ : List E} (h : ∀ e ∈ L₁, ∀ f ∈ L₂, x e < x f) :
    ∃ m r, 0 < r ∧ (∀ e ∈ L₁, x e < m - 5 * r) ∧ ∀ e ∈ L₂, m + 5 * r < x e := by
  classical
  obtain ⟨m₁, hm₁, hm₁'⟩ := Order.exists_between_finsets (L₁.toFinset.image x) (L₂.toFinset.image x)
    (by simpa using h)
  simp only [Finset.mem_image, List.mem_toFinset, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hm₁ hm₁'
  obtain ⟨m₂, hm₂, hm₂'⟩ := Order.exists_between_finsets (insert m₁ (L₁.toFinset.image x))
    (L₂.toFinset.image x) (by simpa using ⟨hm₁', h⟩)
  simp only [Finset.mem_image, List.mem_toFinset, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_insert, forall_eq_or_imp] at hm₂ hm₂'
  exact ⟨(m₁ + m₂) / 2, (m₂ - m₁) / 10, by linarith [hm₂.1], fun e he => by linarith [hm₁ e he],
    fun e he => by linarith [hm₂' e he]⟩

variable [DecidableEq ι] [Finite ι]

/-- A hole whose arcs come from below is added to a picture. -/
theorem exists_isBelow_hole {i : ι} {q : ℚ} (hi : i ∉ C) (hL : IsLine D (insert i C) (L₁ ++ L₂))
    (hM : M ~r holeEnds i) (hq₁ : IsChained D g o L₁ q) (hq₂ : IsChained D g q M q)
    (hq : ks i = 0 → s i = q) (hx : (L₁ ++ L₂).Pairwise fun e f => x e < x f)
    (IH : ∀ (x : ArcEnd ι ks k → ℝ) (h : ℝ),
      (L₁ ++ (M ++ L₂)).Pairwise (fun e f => x e < x f) →
        ∃ c a A F, IsBelow D C (L₁ ++ (M ++ L₂)) x h c a A ∧
          IsLabelling D g s o C (L₁ ++ (M ++ L₂)) x h c a A F) :
    ∃ c a A F, IsBelow D (insert i C) (L₁ ++ L₂) x h c a A ∧
      IsLabelling D g s o (insert i C) (L₁ ++ L₂) x h c a A F := by
  classical
  obtain ⟨σ, η, hη, hMσ, hmark⟩ := exists_eq_ofFn hM
  set u := lineHeight (ks i) with hu
  have hu1 (l : Fin (ks i)) : |u l| < 1 := abs_lineHeight_lt l
  set emb : Fin (ks i) → ArcEnd ι ks k := fun l => Sum.inr ⟨i, σ l⟩ with hemb
  have hinj : Function.Injective emb := fun l l' h =>
    σ.injective (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  have hcirc {e : ArcEnd ι ks k} (he : e ∈ L₁ ++ L₂) : ¬∃ l, emb l = e := by
    rintro ⟨l, rfl⟩
    exact hL.circle_ne _ he i (Finset.mem_insert_self i C) rfl
  have hmemM {e : ArcEnd ι ks k} : e ∈ M ↔ ∃ l, emb l = e := by
    rw [hMσ, List.mem_ofFn]
  -- a free interval between the lines
  obtain ⟨hx₁, hx₂, hx₁₂⟩ := List.pairwise_append.1 hx
  obtain ⟨m, r, hr0, hxL, hxR⟩ := exists_gap hx₁₂
  have hxout {e : ArcEnd ι ks k} (he : e ∈ L₁ ++ L₂) : 5 * r < |x e - m| := by
    rcases List.mem_append.1 he with he | he
    · rw [abs_of_neg (by linarith [hxL e he])]
      linarith [hxL e he]
    · rw [abs_of_pos (by linarith [hxR e he])]
      linarith [hxR e he]
  -- the coordinate in which the strings of the hole run to the right
  set v : ℂ := ⟨m, h - 5 * r⟩ with hv
  set b : ℂ := -(r * Complex.I) with hb
  have hb0 : b ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') Complex.I_ne_zero)
  have hbn : ‖b‖ = r := by
    rw [hb, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  set φ : ℂ → ℂ := fun z => (z - v) / b with hφ
  have hφz (z : ℂ) : z = v + b * φ z := by
    simp only [hφ]
    rw [mul_div_cancel₀ _ hb0]
    ring
  have hφb (w : ℂ) : φ (v + b * w) = w := by
    simp only [hφ, add_sub_cancel_left, mul_div_cancel_left₀ _ hb0]
  have hre (z : ℂ) : z.re = m + r * (φ z).im := by
    conv_lhs => rw [hφz z]
    simp [hv, hb]
  have him (z : ℂ) : z.im = h - 5 * r - r * (φ z).re := by
    conv_lhs => rw [hφz z]
    simp [hv, hb]
    ring
  have hφc : Continuous φ := (continuous_id.sub continuous_const).div_const b
  set t := h - 11 * r with ht
  set x' : ArcEnd ι ks k → ℝ := Function.extend emb (fun l => m + r * u l) x with hx'
  have hxM (l : Fin (ks i)) : x' (emb l) = m + r * u l := hinj.extend_apply _ _ _
  have hxN {e : ArcEnd ι ks k} (he : e ∈ L₁ ++ L₂) : x' e = x e :=
    Function.extend_apply' _ _ _ (hcirc he)
  have hxu (l : Fin (ks i)) : |r * u l| < r := by
    rw [abs_mul, abs_of_pos hr0]
    nlinarith [hu1 l]
  obtain ⟨c, a, A, F, hA, hF⟩ := IH x' t (by
    refine List.pairwise_append.2 ⟨hx₁.imp_of_mem fun he hf hef => ?_,
      List.pairwise_append.2 ⟨?_, hx₂.imp_of_mem fun he hf hef => ?_, fun e he f hf => ?_⟩,
      fun e he f hf => ?_⟩
    · rwa [hxN (List.mem_append_left _ he), hxN (List.mem_append_left _ hf)]
    · rw [hMσ]
      refine List.pairwise_ofFn.2 fun l l' hl => ?_
      rw [hxM, hxM]
      have := strictMono_lineHeight (ks i) hl
      gcongr
    · rwa [hxN (List.mem_append_right _ he), hxN (List.mem_append_right _ hf)]
    · obtain ⟨l, rfl⟩ := hmemM.1 he
      rw [hxM, hxN (List.mem_append_right _ hf)]
      linarith [hxR f hf, (abs_lt.1 (hxu l)).2]
    · rw [hxN (List.mem_append_left _ he)]
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨l, rfl⟩ := hmemM.1 hf
        rw [hxM]
        linarith [hxL e he, (abs_lt.1 (hxu l)).1]
      · rw [hxN (List.mem_append_right _ hf)]
        exact hx₁₂ e he f hf)
  obtain ⟨K, hKcp, hKd, hKb, hKl, hKr, hKs, hKΦ⟩ := exists_holeStrings (ks i)
  set T : ArcEnd ι ks k → Set ℂ := Function.extend emb (fun l => φ ⁻¹' K l)
    (fun e => if e ∈ L₁ ++ L₂ then {z | z.re = x e ∧ t ≤ z.im} else ∅) with hT
  have hTM (l : Fin (ks i)) : T (emb l) = φ ⁻¹' K l := hinj.extend_apply _ _ _
  have hTN {e : ArcEnd ι ks k} (he : e ∈ L₁ ++ L₂) : T e = {z | z.re = x e ∧ t ≤ z.im} :=
    (Function.extend_apply' _ _ _ (hcirc he)).trans (if_pos he)
  have hT0 {e : ArcEnd ι ks k} (he : e ∉ L₁ ++ (M ++ L₂)) : T e = ∅ := by
    simp only [List.mem_append, not_or] at he
    refine (Function.extend_apply' _ _ _ fun h => he.2.1 (hmemM.2 h)).trans (if_neg ?_)
    simp only [List.mem_append]
    tauto
  have hcases (e : ArcEnd ι ks k) :
      (∃ l, emb l = e) ∨ e ∈ L₁ ++ L₂ ∨ e ∉ L₁ ++ (M ++ L₂) := by
    by_cases h : ∃ l, emb l = e
    · exact Or.inl h
    · right
      have h' := hmemM.not.2 h
      simp only [List.mem_append]
      tauto
  have hre' (z : ℂ) : (φ z).re = (h - 5 * r - z.im) / r := by
    rw [eq_div_iff hr0.ne']
    linarith [him z]
  have hTt {e : ArcEnd ι ks k} {z : ℂ} (hz : z ∈ T e) : t ≤ z.im := by
    rcases hcases e with ⟨l, rfl⟩ | he | he
    · rw [hTM] at hz
      have h1 := (hKb l _ hz).1.2
      nlinarith [him z]
    · rw [hTN he] at hz
      exact hz.2
    · rw [hT0 he] at hz
      exact hz.elim
  have hTlow {e : ArcEnd ι ks k} {z : ℂ} (hz : t ≤ z.im) (hz' : z.im ≤ t + r) :
      z ∈ T e ↔ e ∈ L₁ ++ (M ++ L₂) ∧ z.re = x' e := by
    rcases hcases e with ⟨l, rfl⟩ | he | he
    · have h1 : (φ z).re ∈ Icc 5 6 := by
        rw [hre', mem_Icc, le_div_iff₀ hr0, div_le_iff₀ hr0]
        constructor <;> linarith
      have h2 : emb l ∈ L₁ ++ (M ++ L₂) :=
        List.mem_append_right _ (List.mem_append_left _ (hmemM.2 ⟨l, rfl⟩))
      rw [hTM, mem_preimage, hKl l _ h1, hxM, hre z, add_right_inj, mul_right_inj' hr0.ne']
      exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
    · have h1 : e ∈ L₁ ++ (M ++ L₂) := by
        simp only [List.mem_append] at he ⊢
        tauto
      rw [hTN he, hxN he]
      exact ⟨fun h => ⟨h1, h.1⟩, fun h => ⟨h.2, hz⟩⟩
    · rw [hT0 he]
      exact ⟨fun h => h.elim, fun h => he h.1⟩
  have hTre {l : Fin (ks i)} {z : ℂ} (hz : z ∈ T (emb l)) : |z.re - m| ≤ 4 * r := by
    rw [hTM] at hz
    rw [hre z, add_sub_cancel_left, abs_mul, abs_of_pos hr0]
    nlinarith [(hKb l _ hz).2]
  have hTre' {e : ArcEnd ι ks k} {z : ℂ} (he : e ∈ L₁ ++ L₂) (hz : z ∈ T e) : z.re = x e := by
    rw [hTN he] at hz
    exact hz.1
  have htail : IsTail (L₁ ++ (M ++ L₂)) x' t A T := by
    refine ⟨fun e he => hT0 he, fun e => ?_, fun e => ?_, fun e he =>
      (hTlow (le_refl t) (by linarith [show ((⟨x' e, t⟩ : ℂ)).im = t from rfl])).2 ⟨he, rfl⟩,
      fun e f z hz _ hzt => ?_, fun e he f hf hef => disjoint_left.2 fun z hze hzf => ?_⟩
    · rcases hcases e with ⟨l, rfl⟩ | he | he
      · rw [hTM]
        exact (hKcp l).1.preimage hφc
      · rw [hTN he]
        exact (isClosed_eq Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_const Complex.continuous_im)
      · rw [hT0 he]
        exact isClosed_empty
    · rcases hcases e with ⟨l, rfl⟩ | he | he
      · rw [hTM, ← image_eq_preimage_of_inverse (f := fun w => v + b * w) hφb fun z => (hφz z).symm]
        exact (hKcp l).2.image _ (by fun_prop)
      · have h1 : T e = (fun y : ℝ => (⟨x e, y⟩ : ℂ)) '' Ici t := by
          rw [hTN he]
          ext z
          constructor
          · exact fun h => ⟨z.im, h.2, Complex.ext h.1.symm rfl⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨rfl, hy⟩
        rw [h1]
        exact isPreconnected_Ici.image _ (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
      · rw [hT0 he]
        exact isPreconnected_empty
    · have h1 : z.im = t := le_antisymm hzt (hTt hz)
      exact Complex.ext ((hTlow h1.ge (by linarith)).1 hz).2 h1
    · have key {l : Fin (ks i)} {f : ArcEnd ι ks k} (hf : f ∈ L₁ ++ L₂)
          (hl : z ∈ T (emb l)) (hzf : z ∈ T f) : False := by
        have h1 := hTre hl
        rw [hTre' hf hzf] at h1
        linarith [hxout hf]
      rcases hcases e with ⟨l, rfl⟩ | he' | he' <;> rcases hcases f with ⟨l', rfl⟩ | hf' | hf'
      · rw [hTM] at hze hzf
        exact disjoint_left.1 (hKd fun h => hef (congrArg emb h)) hze hzf
      · exact key hf' hze hzf
      · exact hf' hf
      · exact key he' hzf hze
      · have : Std.Symm fun e f => x e ≠ x f := ⟨fun _ _ h => h.symm⟩
        refine (hx.imp fun h => h.ne : List.Pairwise (fun e f => x e ≠ x f) _).forall he' hf' hef ?_
        rw [← hTre' he' hze, hTre' hf' hzf]
      · exact hf' hf
      all_goals exact he' he
  have hact (e : ArcEnd ι ks k) : IsActive C (L₁ ++ (M ++ L₂)) e ↔
      IsActive (insert i C) (L₁ ++ L₂) e := isActive_hole hM
  -- near the old line nothing has changed
  have hlow {e : ArcEnd ι ks k} {z : ℂ} (hz : z.im ≤ t + r) :
      z ∈ grow D t A T e ↔ z ∈ A e := by
    change (z ∈ A e ∧ z.im ≤ t) ∨ z ∈ T e ∨ z ∈ T (D.pair e) ↔ _
    rcases lt_or_ge z.im t with h1 | h1
    · have h2 (f : ArcEnd ι ks k) : z ∉ T f := fun h => (hTt h).not_gt h1
      simp [h2, h1.le]
    · rw [hTlow h1 hz, hTlow h1 hz, ← hA.above e z h1]
      tauto
  set c' := Function.update c i v with hc'
  set a' := Function.update a i (b / η) with ha'
  have hci : c' i = v := Function.update_self ..
  have hai : a' i = b / η := Function.update_self ..
  have hji {j : ι} (hj : j ∈ C) : j ≠ i := fun h => hi (h ▸ hj)
  have hcj {j : ι} (hj : j ∈ C) : c' j = c j := Function.update_of_ne (hji hj) _ _
  have haj {j : ι} (hj : j ∈ C) : a' j = a j := Function.update_of_ne (hji hj) _ _
  have hη0 : η ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero)
  have hain : ‖a' i‖ = r := by rw [hai, norm_div, hη, div_one, hbn]
  have hball {z : ℂ} (hz : z ∈ closedBall v (3 * r)) : |z.im - (h - 5 * r)| ≤ 3 * r :=
    (Complex.abs_im_le_norm (z - v)).trans (mem_closedBall_iff_norm.1 hz)
  have hnew {e : ArcEnd ι ks k} {z : ℂ} (hz : t < z.im) :
      z ∈ grow D t A T e ↔ z ∈ T e ∨ z ∈ T (D.pair e) := by
    change (z ∈ A e ∧ z.im ≤ t) ∨ z ∈ T e ∨ z ∈ T (D.pair e) ↔ _
    simp [hz.not_ge]
  -- the strings near the hole
  have hφw (w : ℂ) : φ (v + b / η * w) = w / η := by
    rw [← hφb (w / η)]
    congr 2
    ring
  have hnw (w : ℂ) : ‖w / η‖ = ‖w‖ := by rw [norm_div, hη, div_one]
  have hwim {w : ℂ} (hw : ‖w‖ ≤ 3) : t < (v + b / η * w).im := by
    have h1 := him (v + b / η * w)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (w / η)).trans ((hnw w).trans_le hw))
    rw [hφw] at h1
    nlinarith
  have hwT {w : ℂ} (hw : ‖w‖ ≤ 3) (l : Fin (ks i)) : v + b / η * w ∈ T (emb l) ↔
      2 ≤ ‖w‖ ∧ w = ‖w‖ * markedPoint (ks i) (σ l) := by
    rw [hTM, mem_preimage, hφw, hKr l _ ((hnw w).trans_le hw), hnw, div_eq_iff hη0, hmark]
    refine and_congr_right fun _ => Eq.congr_right ?_
    ring
  -- the labels near the hole
  obtain ⟨Φ, hΦ, hΦl, hΦ0, hΦr⟩ := hKΦ (fun l => g (D.pair (emb l)) - g (emb l)) (by
    have h1 := hq₂.sum_eq
    rwa [hMσ, List.map_ofFn, List.sum_ofFn, sub_self] at h1)
  set Ψ : ℂ → ℚ := fun z => o + lineSum D g x (L₁ ++ L₂) z.re + Φ (φ z) with hΨ
  set F' : ℂ → ℚ := fun z => if z.im ≤ t then F z else Ψ z with hF'
  have hFΨ {z : ℂ} (hz : t < z.im) : F' z = Ψ z := if_neg hz.not_ge
  have hFF {z : ℂ} (hz : z.im ≤ t + r) (hzA : ∀ e, z ∉ A e) : F' z = F z := by
    rcases le_or_gt z.im t with h1 | h1
    · exact if_pos h1
    have h2 (e) (he : e ∈ L₁ ++ (M ++ L₂)) : z.re ≠ x' e := fun h2 =>
      hzA e ((hA.above e z h1.le).2 (Or.inl ⟨he, h2⟩))
    have h3 : (φ z).re ∈ Icc 5 6 := by
      rw [hre', mem_Icc, le_div_iff₀ hr0, div_le_iff₀ hr0]
      constructor <;> linarith
    have h4 : lineSum D g x' M z.re = Φ (φ z) := by
      rw [hΦl _ (by linarith [h3.1, (le_abs_self _).trans (Complex.abs_re_le_norm (φ z))]),
        if_pos (by linarith [h3.1]), hMσ, lineSum, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
      rw [hxM, hre z, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr0]
    rw [hFΨ h1, hF.above z h1.le h2, lineSum_append, lineSum_append, h4,
      lineSum_congr fun e he => hxN (List.mem_append_left _ he),
      lineSum_congr fun e he => hxN (List.mem_append_right _ he)]
    simp only [hΨ, lineSum_append]
    ring
  have hgap {w : ℂ} (hw : ‖w‖ ≤ 3) : F' (v + b / η * w) = q + Φ (w / η) := by
    have h1 := (Complex.abs_im_le_norm (w / η)).trans ((hnw w).trans_le hw)
    have h2 : |(v + b / η * w).re - m| < 5 * r := by
      rw [hre, hφw, add_sub_cancel_left, abs_mul, abs_of_pos hr0]
      nlinarith
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rw [hFΨ (hwim hw)]
    simp only [hΨ, hφw, lineSum_append]
    rw [hq₁.lineSum_eq fun e he => by linarith [hxL e he],
      lineSum_of_le fun e he => by linarith [hxR e he]]
    ring
  refine ⟨c', a', grow D t A T, F', ⟨hA.grow_pair, fun e he => ?_, hA.isClosed_grow htail,
    hA.isPreconnected_grow htail, fun e f => hA.disjoint_grow htail, fun e z hz => ?_, ?_,
    fun j hj => ?_, fun j hj z hz => ?_, ?_, fun j hj w hw => ?_, fun j hj l => ?_,
    fun e z hz hzC => ?_⟩, fun z hz hzC => ?_, fun z hz hzL => ?_, fun j hj l ρ hρ y hy => ?_,
    fun j hj h0 w hw => ?_⟩
  · have h1 : D.pair e ∉ L₁ ++ (M ++ L₂) := fun h1 => he (by
      rw [← D.pair_pair e]
      exact hL.active_pair _ ((hact _).1 (Or.inl h1)))
    have h2 : e ∉ L₁ ++ (M ++ L₂) := fun h2 => he ((hact _).1 (Or.inl h2))
    rw [grow, hA.eq_empty e ((hact e).not.2 he), hT0 h1, hT0 h2]
    simp
  · have h1 (f : ArcEnd ι ks k) : z ∈ T f ↔ f ∈ L₁ ++ L₂ ∧ z.re = x f := by
      rcases hcases f with ⟨l, rfl⟩ | hf | hf
      · rw [hTM]
        refine ⟨fun h1 => ?_, fun h1 => absurd ⟨l, rfl⟩ (hcirc h1.1)⟩
        have h2 := (hKb l _ h1).1.1
        nlinarith [him z]
      · rw [hTN hf]
        exact ⟨fun h => ⟨hf, h.1⟩, fun h => ⟨h.2, by linarith⟩⟩
      · rw [hT0 hf]
        refine ⟨fun h => h.elim, fun h => hf ?_⟩
        have h2 := h.1
        simp only [List.mem_append] at h2 ⊢
        tauto
    rw [hnew (by linarith), h1, h1]
  · obtain ⟨R, hR⟩ := hA.bounded
    have e1 := abs_nonneg m
    have e2 := abs_nonneg t
    have e3 := abs_nonneg R
    have e4 := le_abs_self R
    have hTR {e : ArcEnd ι ks k} {z : ℂ} (hz : z ∈ T e) :
        |z.re| ≤ |R| + |m| + 4 * r + |t| ∧ -(|R| + |m| + 4 * r + |t|) ≤ z.im := by
      refine ⟨?_, by linarith [hTt hz, neg_abs_le t]⟩
      rcases hcases e with ⟨l, rfl⟩ | he | he
      · have h1 := abs_sub_abs_le_abs_sub z.re m
        linarith [hTre hz]
      · have h1 : e ∈ L₁ ++ (M ++ L₂) := by
          simp only [List.mem_append] at he ⊢
          tauto
        have h2 := (hR e _ (hA.foot_mem h1)).1
        rw [hTre' he hz, ← hxN he]
        linarith
      · rw [hT0 he] at hz
        exact hz.elim
    refine ⟨|R| + |m| + 4 * r + |t|, fun e z hz => ?_⟩
    rcases hz with hz | hz | hz
    · obtain ⟨h1, h2⟩ := hR e z hz.1
      exact ⟨by linarith, by linarith⟩
    · exact hTR hz
    · exact hTR hz
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact norm_ne_zero_iff.1 (by rw [hain]; exact hr0.ne')
    · rw [haj hj]
      exact hA.axis_ne j hj
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hci, hain] at hz
      linarith [(abs_le.1 (hball hz)).2]
    · rw [hcj hj, haj hj] at hz
      linarith [hA.hole_below j hj z hz]
  · have key {j : ι} (hj : j ∈ C) : Disjoint (closedBall v (3 * r))
        (closedBall (c j) (3 * ‖a j‖)) := disjoint_left.2 fun z hz hzj => by
      linarith [(abs_le.1 (hball hz)).1, hA.hole_below j hj z hzj]
    intro j hj j' hj' hjj'
    rcases Finset.mem_insert.1 hj with h1 | h1 <;> rcases Finset.mem_insert.1 hj' with h2 | h2
    · exact absurd (h1.trans h2.symm) hjj'
    · rw [h1, hci, hain, hcj h2, haj h2]
      exact key h2
    · rw [h2, hci, hain, hcj h1, haj h1]
      exact (key h1).symm
    · rw [hcj h1, haj h1, hcj h2, haj h2]
      exact hA.hole_disjoint j h1 j' h2 hjj'
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hci, hai]
      constructor
      · rintro ⟨e, he⟩
        obtain ⟨f, hf⟩ : ∃ f, v + b / η * w ∈ T f :=
          ((hnew (hwim hw)).1 he).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
        rcases hcases f with ⟨l, rfl⟩ | hf' | hf'
        · obtain ⟨h1, h2⟩ := (hwT hw l).1 hf
          exact ⟨σ l, ‖w‖, h1, h2⟩
        · have h1 := hxout hf'
          rw [← hTre' hf' hf, hre, hφw, add_sub_cancel_left, abs_mul, abs_of_pos hr0] at h1
          nlinarith [(Complex.abs_im_le_norm (w / η)).trans ((hnw w).trans_le hw)]
        · rw [hT0 hf'] at hf
          exact hf.elim
      · rintro ⟨l, ρ, hρ, hwl⟩
        have h1 : ‖w‖ = ρ := by
          rw [hwl, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
        refine ⟨emb (σ.symm l), (hnew (hwim hw)).2 (Or.inl ((hwT hw _).2 ?_))⟩
        rw [σ.apply_symm_apply, h1]
        exact ⟨hρ, hwl⟩
    · rw [hcj hj, haj hj, ← hA.spokes j hj w hw]
      refine exists_congr fun e => hlow ?_
      linarith [hA.hole_im_lt hj hw]
  · have h1 : ‖2 * markedPoint (ks j) l‖ = 2 := by
      rw [norm_mul, norm_markedPoint, mul_one, RCLike.norm_ofNat]
    have h2 : ‖2 * markedPoint (ks j) l‖ ≤ 3 := by linarith
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hci, hai]
      have h3 : (Sum.inr ⟨j, l⟩ : ArcEnd ι ks k) = emb (σ.symm l) := by
        simp only [hemb, σ.apply_symm_apply]
      rw [h3]
      refine (hnew (hwim h2)).2 (Or.inl ((hwT h2 _).2 ?_))
      rw [σ.apply_symm_apply, h1]
      exact ⟨le_rfl, by push_cast; rfl⟩
    · rw [hcj hj, haj hj]
      exact (hlow (by linarith [hA.hole_im_lt hj h2])).2 (hA.mark j hj l)
  · rcases lt_or_ge z.im (t + r) with h1 | h1
    · have h2 := hA.curve e z ((hlow h1.le).1 hz) fun j hj => by
        have h3 := hzC j (Finset.mem_insert_of_mem hj)
        rwa [hcj hj, haj hj] at h3
      refine h2.of_inter_eq (isOpen_lt Complex.continuous_im continuous_const) h1 ?_
      ext w
      exact and_congr_left fun hw => (hlow (le_of_lt hw)).symm
    · have ht1 : t < z.im := by linarith
      have key (f : ArcEnd ι ks k) (hf : z ∈ T f) (hfe : grow D t A T f = grow D t A T e) :
          PlaneCurve.IsCurveAt (grow D t A T e) z := by
        have h2 : z ∉ T (D.pair f) :=
          disjoint_left.1 (htail.disjoint_of_ne (D.pair_ne f).symm) hf
        have h3 : PlaneCurve.IsCurveAt (T f) z := by
          rcases hcases f with ⟨l, rfl⟩ | hf' | hf'
          · rw [hTM] at hf ⊢
            refine isCurveAt_preimage hb0 (hKs l _ hf ?_ ?_)
            · have h4 := hzC i (Finset.mem_insert_self i C)
              rw [hain, hci] at h4
              change 2 < ‖(z - v) / b‖
              rwa [norm_div, hbn, lt_div_iff₀ hr0]
            · change (φ z).re < 6
              rw [hre', div_lt_iff₀ hr0]
              linarith
          · rw [hTN hf']
            exact isCurveAt_ray ht1
          · rw [hT0 hf'] at hf
            exact hf.elim
        rw [← hfe]
        refine h3.of_inter_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
          (htail.isClosed (D.pair f)).isOpen_compl) ⟨ht1, h2⟩ ?_
        ext w
        refine and_congr_left fun hw => ?_
        rw [hnew hw.1]
        exact ⟨Or.inl, fun h => h.resolve_right hw.2⟩
      rcases (hnew ht1).1 hz with h2 | h2
      exacts [key e h2 rfl, key _ h2 (hA.grow_pair e)]
  · rcases lt_or_ge z.im (t + r) with h1 | h1
    · have h2 (e) : z ∉ A e := fun h => hz e ((hlow h1.le).2 h)
      have h3 := hF.eventually_eq z h2 fun j hj l ρ hρ h => by
        rw [← hcj hj, ← haj hj] at h
        exact hzC j (Finset.mem_insert_of_mem hj) l ρ hρ h
      have h4 : ∀ᶠ y in 𝓝 z, ∀ e, y ∉ A e := Filter.eventually_all.2 fun e =>
        (hA.isClosed e).isOpen_compl.mem_nhds (h2 e)
      filter_upwards [h3, h4, Complex.continuous_im.continuousAt.eventually_lt_const h1] with
        y h5 h6 h7
      rw [hFF h7.le h6, hFF h1.le h2, h5]
    · have ht1 : t < z.im := by linarith
      have h2 (e) (he : e ∈ L₁ ++ L₂) : z.re ≠ x e := fun h =>
        hz e ((hnew ht1).2 (Or.inl ((hTN he).symm.subset ⟨h, ht1.le⟩)))
      have h3 := hΦ (φ z) (by rw [hre', div_lt_iff₀ hr0]; linarith)
        (fun l h => hz (emb l) ((hnew ht1).2 (Or.inl ((hTM l).symm.subset h)))) fun l ρ hρ h => by
          refine hzC i (Finset.mem_insert_self i C) (σ l) ρ hρ ?_
          rw [hci, hai, hmark, hφz z, h]
          field_simp
      filter_upwards [Complex.continuous_re.continuousAt.eventually
          (eventually_lineSum_eq (D := D) (g := g) h2),
        hφc.continuousAt.eventually h3,
        Complex.continuous_im.continuousAt.eventually_const_lt ht1] with y h6 h7 h8
      rw [hFΨ ht1, hFΨ h8]
      simp only [hΨ, h6, h7]
  · have h1 : (φ z).re ≤ -5 := by
      rw [hre', div_le_iff₀ hr0]
      linarith
    rw [hFΨ (by linarith)]
    simp only [hΨ]
    rw [hΦl _ (by linarith [neg_abs_le (φ z).re, Complex.abs_re_le_norm (φ z)]),
      if_neg (by linarith), add_zero]
  · have hw : ‖ρ * Complex.exp ((y * Real.pi : ℝ) * Complex.I)‖ ≤ 3 :=
      (norm_mul_exp hρ.1.le _).trans_le hρ.2
    rcases Finset.mem_insert.1 hj with rfl | hj
    · obtain ⟨l, rfl⟩ := σ.surjective l
      have h1 : (ρ * Complex.exp ((y * Real.pi : ℝ) * Complex.I) : ℂ) / η =
          ρ * Complex.exp (((y - u (σ l) + u l) * Real.pi : ℝ) * Complex.I) := by
        have h2 := hmark l
        rw [markedPoint_eq, markedPoint_eq] at h2
        rw [div_eq_iff hη0, mul_assoc]
        refine congrArg _ (mul_right_cancel₀
          (Complex.exp_ne_zero ((u l * Real.pi : ℝ) * Complex.I)) ?_)
        rw [mul_assoc, ← h2, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hci, hai, hgap hw, h1, hΦr l ρ hρ _ ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact ((hMσ ▸ hq₂).apply_ofFn l).symm
    · rw [hcj hj, haj hj]
      have h1 := hA.hole_im_lt hj hw
      rw [show F' _ = F _ from if_pos h1.le]
      exact hF.sector j hj l ρ hρ y hy
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hci, hai, hgap hw, hΦ0 h0, add_zero, hq h0]
    · rw [hcj hj, haj hj, show F' _ = F _ from if_pos (hA.hole_im_lt hj hw).le]
      exact hF.bare j hj h0 w hw

/-- **Whatever can be built up has a picture**, with the lines at given places, whose regions can be
labelled. -/
theorem exists_isBelow (hD : IsLabelledSwept D g s o C L) (hL : IsLine D C L)
    (x : ArcEnd ι ks k → ℝ) (h : ℝ) (hx : L.Pairwise fun e f => x e < x f) :
    ∃ c a A F, IsBelow D C L x h c a A ∧ IsLabelling D g s o C L x h c a A F := by
  induction hD generalizing x h with
  | nil => exact ⟨0, 0, _, _, isBelow_empty, isLabelling_empty⟩
  | arc e _ ih =>
    obtain ⟨c, a, A, F, hA, hF⟩ := ih hL.arc x (h - 1)
      (hx.sublist ((List.Sublist.refl _).append
        ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))))
    exact ⟨c, a, hA.arc hL hx hF⟩
  | hole hi hM hq₁ hq₂ hq _ ih =>
    exact exists_isBelow_hole hi hL hM hq₁ hq₂ hq hx (ih (hL.hole hi hM))

end RefinedNotions
