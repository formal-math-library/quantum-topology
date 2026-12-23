/-
What a picture of stairs shows at its four cut levels.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairPasses
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Moved

/-!
# The levels of the stairs

At the nearest level of each run every strand of the region is shown as a thread.  Besides these
there are at that level only the sides that reach it: those of the outer layer at the outer
levels, all four at the inner ones.  The passes there are steep, framed to the viewer and read the
letters of the strands and of the layers.

## Main results

* `FurtherProofs.Orbifold.StairPicture.level_point`: the points at a level.
* `FurtherProofs.Orbifold.StairPicture.thread_pass`, `side_pass`: their passes.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {F : Figure C} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- The first strand of a region is the lower triangle of its first gap. -/
theorem getElem_regionOrder_zero (h : 0 < (regionOrder g).length) :
    (regionOrder g)[0] = .inl (.inr (0, false)) := by
  simp [regionOrder]

theorem regionOrder_length_pos (g : ℕ) : 0 < (regionOrder g).length :=
  List.length_pos_of_mem (mem_regionOrder (.inl (.inr (0, false))))

theorem mem_runTime_iff {h : Bool} {a b z : ℝ} :
    z ∈ runTime h a b ↔ outward h * z ∈ Icc (outward h * a) (outward h * b) := by
  cases h <;> simp [runTime, outward, and_comm]

/-- A band read in the direction of its run. -/
theorem mem_band_iff {h : Bool} {a b z : ℝ} (hab : outward h * a < outward h * b) :
    (z ∈ Ioo (min a b) (max a b) ↔ outward h * z ∈ Ioo (outward h * a) (outward h * b)) ∧
      (z ∈ Icc (min a b) (max a b) ↔ outward h * z ∈ Icc (outward h * a) (outward h * b)) := by
  cases h <;> simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul] at hab ⊢
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [and_comm]
  · simp [min_eq_left hab.le, max_eq_right hab.le]

/-- A segment of times in the direction of a run is a segment. -/
theorem exists_Icc_eq_runTime {h : Bool} {a b : ℝ} (hab : outward h * a < outward h * b) :
    ∃ p q : ℝ, p < q ∧ runTime h a b = Icc p q := by
  cases h <;> simp [outward] at hab
  exacts [⟨b, a, hab, rfl⟩, ⟨a, b, hab, rfl⟩]

namespace StairPicture

variable (P : StairPicture F T sl coupon)

theorem step_lt_step (h : Bool) (i : Fin 2) {m n : ℕ} (hmn : m < n)
    (hn : n ≤ (regionOrder g).length) :
    outward h * P.step h i m < outward h * P.step h i n :=
  (P.step_lt h i m (hmn.trans_le hn)).trans_le (P.step_mono h i (Nat.succ_le_of_lt hmn) hn)

/-- The inner run ends short of the outer one. -/
theorem last_lt (h : Bool) :
    outward h * P.step h 0 (regionOrder g).length < outward h * P.step h 1 0 := by
  have := P.step_last h 0
  rw [P.step_zero h 1]
  cases h <;> simpa using this

theorem inner_le (h : Bool) (i : Fin 2) :
    outward h * P.step h 0 0 ≤ outward h * P.step h i 0 := by
  fin_cases i
  · exact le_rfl
  · exact (P.step_mono h 0 (Nat.zero_le _) le_rfl).trans (P.last_lt h).le

theorem level_mem_Ioo (h : Bool) (i : Fin 2) : P.step h i 0 ∈ Ioo (0 : ℝ) 1 := by
  rw [P.step_zero]
  exact P.cut_mem _

theorem level_outside (h : Bool) (i : Fin 2) :
    P.step h i 0 ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
  obtain ⟨h₀, h₁⟩ := P.level_mem_Ioo h i
  have c01 := P.cut_mono (show (0 : Fin 4) < 1 by decide)
  have c23 := P.cut_mono (show (2 : Fin 4) < 3 by decide)
  cases h
  · refine .inl ⟨h₀, ?_⟩
    rw [P.step_zero]
    fin_cases i <;> simp [c01.le]
  · refine .inr ⟨?_, h₁⟩
    rw [P.step_zero]
    fin_cases i <;> simp [c23.le]

/-- The two sides of the middle have different times. -/
theorem side_eq {h h' : Bool} {z : ℝ} (hz : outward h * P.step h 0 0 ≤ outward h * z)
    (hz' : outward h' * P.step h' 0 0 ≤ outward h' * z) : h' = h := by
  have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
  rw [P.step_zero] at hz hz'
  cases h <;> cases h' <;> simp [outward] at hz hz' ⊢ <;> linarith

/-- A time of the stretch of a layer that is the nearest level of a run is of that run. -/
theorem layer_eq {h h' : Bool} {i i' : Fin 2} {z : ℝ}
    (hz : z = P.step h i 0) (h₁ : outward h' * P.step h' i' 0 ≤ outward h' * z)
    (h₂ : i' = 0 → outward h' * z < outward h' * P.step h' 1 0) : h' = h ∧ i' = i := by
  have hh : h' = h := P.side_eq (hz ▸ P.inner_le h i) ((P.inner_le h' i').trans h₁)
  subst hh hz
  refine ⟨rfl, ?_⟩
  have h10 := (P.step_mono h' 0 (Nat.zero_le _) le_rfl).trans_lt (P.last_lt h')
  fin_cases i <;> fin_cases i'
  · rfl
  · exact absurd h₁ h10.not_ge
  · exact absurd (h₂ rfl) (lt_irrefl _)
  · rfl

theorem level_mem_sideSpan (h : Bool) (i : Fin 2) (right : Bool) :
    P.step h i 0 ∈ sideSpan P.step g i right ∧
      (i = 0 → P.step h i 0 ∈ sideSpan P.step g 1 right) := by
  set m := bif right then (regionOrder g).length else 0
  have hm : m ≤ (regionOrder g).length := by cases right <;> simp [m]
  have key : ∀ j, outward false * P.step false i 0 ≤ outward false * P.step false j m →
      outward true * P.step true i 0 ≤ outward true * P.step true j m →
      P.step h i 0 ∈ sideSpan P.step g j right := fun j e₀ e₁ => by
    have o₀ := P.inner_le false i
    have o₁ := P.inner_le true i
    have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
    simp only [P.step_zero _ 0] at o₀ o₁
    simp [outward] at e₀ e₁ o₀ o₁
    show P.step h i 0 ∈ Icc (P.step false j m) (P.step true j m)
    cases h <;> constructor <;> linarith
  refine ⟨key i (P.step_mono _ i (Nat.zero_le _) hm) (P.step_mono _ i (Nat.zero_le _) hm),
    fun hi => ?_⟩
  subst hi
  exact key 1 ((P.inner_le _ 1).trans (P.step_mono _ 1 (Nat.zero_le _) hm))
    ((P.inner_le _ 1).trans (P.step_mono _ 1 (Nat.zero_le _) hm))

/-- The inner layer does not reach the outer levels. -/
theorem level_notMem_sideSpan (h : Bool) (right : Bool) :
    P.step h 1 0 ∉ sideSpan P.step g 0 right := fun hm => by
  set m := bif right then (regionOrder g).length else 0
  have hm' : m ≤ (regionOrder g).length := by cases right <;> simp [m]
  have e := (P.step_mono h 0 hm' le_rfl).trans_lt (P.last_lt h)
  obtain ⟨h₁, h₂⟩ : P.step h 1 0 ∈ Icc (P.step false 0 m) (P.step true 0 m) := hm
  cases h <;> simp [outward] at e <;> linarith

/-- The times between the inner and the outer levels off the open bands of a strand show it. -/
theorem mem_threadSpan {s : RegionStrand g} {h : Bool} {z : ℝ}
    (h₁ : outward h * P.step h 0 0 ≤ outward h * z) (h₂ : outward h * z ≤ outward h * P.step h 1 0)
    (hb : ∀ x, s = .inl x → ∀ m : ℕ, ∀ hm : m < (regionOrder g).length,
      (regionOrder g)[m] = s → outward h * z ∉
        Ioo (outward h * P.step h (layerOf x) m) (outward h * P.step h (layerOf x) (m + 1))) :
    z ∈ threadSpan P.cut P.step s h := by
  refine ⟨⟨?_, ?_⟩, fun x hx m hm hms hz => hb x hx m hm hms
    ((mem_band_iff (P.step_lt _ _ m hm)).1.1 hz)⟩
  · have := P.cut_mem 0
    have := P.cut_mem 3
    rw [P.step_zero] at h₁ h₂
    cases h <;> simp [outward] at h₁ h₂ <;> simp [runTime] <;>
      constructor <;> linarith [this.1, this.2, (P.cut_mem 0).1]
  · obtain ⟨a₀, a₁⟩ := P.level_mem_Ioo h 0
    obtain ⟨b₀, b₁⟩ := P.level_mem_Ioo h 1
    cases h <;> simp [outward] at h₁ h₂ <;> constructor <;> linarith

/-- Every strand is shown at every level. -/
theorem level_mem_threadSpan (h : Bool) (i : Fin 2) (s : RegionStrand g) :
    P.step h i 0 ∈ threadSpan P.cut P.step s h := by
  have h10 := (P.step_mono h 0 (Nat.zero_le _) le_rfl).trans_lt (P.last_lt h)
  refine P.mem_threadSpan (P.inner_le h i) (by fin_cases i; exacts [h10.le, le_rfl])
    fun x _ m hm _ hz => ?_
  generalize layerOf x = j at hz
  obtain ⟨hz₁, hz₂⟩ := hz
  have e₀ := P.step_mono h j (Nat.zero_le m) hm.le
  fin_cases i <;> fin_cases j
  · exact hz₁.not_ge e₀
  · exact hz₁.not_ge (h10.le.trans e₀)
  · exact hz₂.not_ge ((P.step_mono h 0 (Nat.succ_le_of_lt hm) le_rfl).trans (P.last_lt h).le)
  · exact hz₁.not_ge e₀

/-- The moving line stands on the levels. -/
theorem point_height (h : Bool) (i : Fin 2) {m : ℕ} (hm : m ≤ (regionOrder g).length) :
    (P.point h i m).2.2 = P.step h i m := by
  rcases m with - | m
  · rw [← P.side_ends]
    exact (P.side_shows i false).2 _ (P.level_mem_sideSpan h i false).1
  set k : Fin (regionOrder g).length := ⟨m, hm⟩
  have hlt := P.step_lt h i m hm
  by_cases hc : ∀ x, (regionOrder g)[k] = .inl x → layerOf x ≠ i
  · rw [← show P.runner h i k (P.step h i (m + 1)) = P.point h i (m + 1) from
      (P.runner_ends h i k hc).2]
    exact (P.runner_shows h i k hc).2 _ (mem_runTime_iff.2 ⟨hlt.le, le_rfl⟩)
  · push Not at hc
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨c, hc₁, hc₂, -, e⟩ := P.corner_ends h x k hx true
    rw [← show P.corner h x c 1 = P.point h (layerOf x) (m + 1) from e,
      ((P.corner_shape h x k hx).1 c).2, hc₂]
    cases h <;> simp [outward] at hlt <;> simp [hc₁, k, hlt.le]

/-- A turn is beyond the last level of its run. -/
theorem apex_height (h : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    outward h * P.step h i (regionOrder g).length ≤ outward h * (P.apex h i t).2.2 := by
  obtain ⟨e₀, e₁, -, t₀, ht₀, -, hup, hdown⟩ := P.apex_shape h i
  set f : ℝ → ℝ := fun t => outward h * (P.apex h i t).2.2
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (outward h * (deriv (P.apex h i) u).2.2) u :=
    fun u hu => (((P.apex_shows h i u hu).1.differentiableAt
        (by simp)).hasDerivAt.hasFDerivAt.snd.snd
      |>.hasDerivAt.congr_deriv (by simp)).const_mul _
  have hc : ContinuousOn f (Icc 0 1) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hf₀ : f 0 = outward h * P.step h i (regionOrder g).length := by
    show outward h * (P.apex h i 0).2.2 = _
    rw [e₀, P.point_height h i le_rfl]
  have hf₁ : f 1 = outward h * P.step h i (regionOrder g).length := by
    show outward h * (P.apex h i 1).2.2 = _
    rw [e₁, (P.side_shows i true).2 _ ?_]
    show _ ∈ Icc (P.step false i (regionOrder g).length) (P.step true i (regionOrder g).length)
    have l₀ := P.step_mono false i (Nat.zero_le (regionOrder g).length) le_rfl
    have l₁ := P.step_mono true i (Nat.zero_le (regionOrder g).length) le_rfl
    have o₀ := P.inner_le false i
    have o₁ := P.inner_le true i
    have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
    simp only [P.step_zero _ 0] at o₀ o₁
    simp [outward] at l₀ l₁ o₀ o₁
    cases h <;> constructor <;> linarith
  rcases le_total t t₀ with hle | hle
  · refine hf₀ ▸ (strictMonoOn_of_deriv_pos (convex_Icc 0 t₀)
      (hc.mono (Icc_subset_Icc le_rfl ht₀.2.le)) fun u hu => ?_).monotoneOn
      (left_mem_Icc.2 ht₀.1.le) ⟨ht.1, hle⟩ ht.1
    rw [interior_Icc] at hu
    rw [(hd u ⟨hu.1.le, hu.2.le.trans ht₀.2.le⟩).deriv]
    exact hup u ⟨hu.1.le, hu.2⟩
  · refine hf₁ ▸ (strictAntiOn_of_deriv_neg (convex_Icc t₀ 1)
      (hc.mono (Icc_subset_Icc ht₀.1.le le_rfl)) fun u hu => ?_).antitoneOn
      ⟨hle, ht.2⟩ (right_mem_Icc.2 ht₀.2.le) ht.2
    rw [interior_Icc] at hu
    rw [(hd u ⟨ht₀.1.le.trans hu.1.le, hu.2.le⟩).deriv]
    exact hdown u ⟨hu.1, hu.2.le⟩

/-- **At a level there are only the threads and the sides that reach it.** -/
theorem level_point (h : Bool) (i : Fin 2) {y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hy : y ∈ F.1) (hz : y.1.2.2 = P.step h i 0) :
    (∃ s, y.1 = P.thread s h (P.step h i 0)) ∨
      ∃ j right, P.step h i 0 ∈ sideSpan P.step g j right ∧
        y.1 = P.side j right (P.step h i 0) := by
  have hcov := P.covered y hy (hz ▸ P.level_outside h i)
  rw [hz] at hcov
  rcases hcov with ⟨s, h', hm, e⟩ | hside | ⟨h', i', m, hm, hmt, e⟩ | ⟨h', x, k, t, ht, e⟩ |
    ⟨h', i', t, ht, e⟩
  · refine .inl ⟨s, ?_⟩
    have h' : h' = h := P.side_eq (P.inner_le h i) (by
      have := hm.1.1
      rw [mem_runTime_iff] at this
      rw [P.step_zero h' 0]
      cases h' <;> simpa using this.1)
    rwa [h'] at e
  · exact .inr hside
  · obtain ⟨h₁, h₂⟩ := mem_runTime_iff.1 hmt
    obtain ⟨rfl, rfl⟩ := P.layer_eq rfl ((P.step_mono h' i' (Nat.zero_le _) m.2.le).trans h₁)
      fun h0 => by
        subst h0
        exact h₂.trans_lt ((P.step_mono h' 0 (Nat.succ_le_of_lt m.2) le_rfl).trans_lt
          (P.last_lt h'))
    have hm0 : (m : ℕ) = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      (P.step_lt_step h' i' hpos m.2.le).not_ge h₁
    refine .inr ⟨i', false, (P.level_mem_sideSpan h' i' false).1, e.trans ?_⟩
    have he := (P.runner_ends h' i' m hm).1
    simp only [levelEnd, cond_false, hm0] at he
    rw [he, P.side_ends]
  · obtain ⟨n, hn⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
    obtain ⟨hk₁, hk₂, -⟩ := (P.corner_shape h' x n hn).2.2.2.2 k t ht
    have hlt := P.step_lt h' (layerOf x) n n.2
    rw [e, hz, (mem_band_iff hlt).2] at hk₁
    rw [e, hz, (mem_band_iff hlt).1] at hk₂
    obtain ⟨rfl, hi⟩ := P.layer_eq rfl
      ((P.step_mono h' (layerOf x) (Nat.zero_le _) n.2.le).trans hk₁.1) fun h0 => by
        rw [h0] at hk₁
        exact hk₁.2.trans_lt ((P.step_mono h' 0 (Nat.succ_le_of_lt n.2) le_rfl).trans_lt
          (P.last_lt h'))
    subst hi
    have ht1 : t = 1 := by
      by_contra hne
      exact ((P.step_mono h' (layerOf x) (Nat.zero_le _) n.2.le).trans_lt
        (hk₂ (lt_of_le_of_ne ht.2 hne)).1).false
    subst ht1
    rcases P.corner_line h' x k (by rw [e, hz]) with hl | hl
    · refine .inr ⟨layerOf x, false, (P.level_mem_sideSpan h' _ false).1, ?_⟩
      rw [← e, hl, P.side_ends]
    · exact .inl ⟨.inl x, e.symm.trans hl⟩
  · have hlow := P.apex_height h' i' ht
    rw [e, hz] at hlow
    obtain ⟨rfl, rfl⟩ := P.layer_eq rfl ((P.step_mono h' i' (Nat.zero_le _) le_rfl).trans hlow)
      fun h0 => by
        subst h0
        have hb := ((P.apex_shape h' 0).2.2.1 t ht).2.2.2
        rw [e, hz] at hb
        rw [P.step_zero h' 1]
        cases h' <;> simpa using hb
    exact absurd hlow (P.step_lt_step h' i' (regionOrder_length_pos g) le_rfl).not_ge

end StairPicture

/-! ### The passes at the levels -/

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B}
  (P : StairPicture D.figure T sl coupon)

/-- The choice of the leg of a first strand that ends at the level beside the line. -/
theorem exists_second_leg (up h : Bool) (k₀ : Bool × Bool) :
    let bent := fun k : Bool × Bool => !up && turnBent (!h) k
    k₀.1 = (false == h) → bent k₀ = false → (k₀.2 = false ∨ bent (k₀.1, false) = true) →
      ∃ k : Bool × Bool, (k.1 == bent k) = h ∧
        ((bent k = false ∧ up = true ∧ k.2 = !k₀.2) ∨
          (bent k = true ∧ up = false ∧ k.2 = k₀.2 ∧ k₀ ≠ k)) := by
  dsimp only
  revert k₀
  cases up <;> cases h <;> decide

/-- **The passes on a side at a level.** -/
theorem StairPicture.side_pass {j : Fin 2} {right : Bool} {z : ℝ}
    (hz : z ∈ sideSpan P.step g j right) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e : D.strand r s = P.side j right z) :
    (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
      D.colouring.ribbon r = T ∧ D.rowSign r s = !right := by
  set m := bif right then (regionOrder g).length else 0
  have hm : m ≤ (regionOrder g).length := by cases right <;> simp [m]
  have hlt : P.step false j m < P.step true j m := by
    have o₀ := (P.inner_le false j).trans (P.step_mono false j (Nat.zero_le _) hm)
    have o₁ := (P.inner_le true j).trans (P.step_mono true j (Nat.zero_le _) hm)
    have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
    simp only [P.step_zero _ 0] at o₀ o₁
    simp [outward] at o₀ o₁
    linarith
  exact pass_of_showsThread (P.side_shows j right) hlt Subset.rfl hz hs e

/-- **The passes on a thread at a level.** -/
theorem StairPicture.thread_pass (h : Bool) (i : Fin 2) (x : RegionStrand g)
    {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (e : D.strand r s = P.thread x h (P.step h i 0)) :
    (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
      D.colouring.ribbon r = (regionFactor T sl x).1 ∧
      D.rowSign r s = (regionFactor T sl x).2 := by
  have hlen := regionOrder_length_pos g
  have hmono : ∀ j {m n : ℕ}, m ≤ n → n ≤ (regionOrder g).length →
      outward h * P.step h j m ≤ outward h * P.step h j n := fun j _ _ => P.step_mono h j
  have h10 := (hmono 0 (Nat.zero_le _) le_rfl).trans_lt (P.last_lt h)
  have use : ∀ a b, outward h * a < outward h * b → P.step h i 0 ∈ runTime h a b →
      runTime h a b ⊆ threadSpan P.cut P.step x h →
      (deriv (D.strand r) s).2.2 ≠ 0 ∧ IsToViewer (deriv (D.strand r) s) (D.framing r s) ∧
        D.colouring.ribbon r = (regionFactor T sl x).1 ∧
        D.rowSign r s = (regionFactor T sl x).2 := fun a b hab hmem hsub => by
    obtain ⟨p, q, hpq, hpe⟩ := exists_Icc_eq_runTime hab
    rw [hpe] at hmem hsub
    exact pass_of_showsThread (P.thread_shows x h) hpq hsub hmem hs e
  rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
  · refine use _ _ (P.last_lt h) (mem_runTime_iff.2 ⟨(P.last_lt h).le, le_rfl⟩) fun w hw => ?_
    obtain ⟨hw₁, hw₂⟩ := mem_runTime_iff.1 hw
    refine P.mem_threadSpan ((hmono 0 (Nat.zero_le _) le_rfl).trans hw₁) hw₂
      fun y _ m hm _ hb => ?_
    generalize layerOf y = j at hb
    obtain ⟨hb₁, hb₂⟩ := hb
    fin_cases j
    · exact hb₂.not_ge ((hmono 0 (Nat.succ_le_of_lt hm) le_rfl).trans hw₁)
    · exact hb₁.not_ge (hw₂.trans (hmono 1 (Nat.zero_le _) hm.le))
  by_cases hx : x ≠ .inl (.inr (0, false))
  · have hlt := P.step_lt h 0 0 hlen
    refine use _ _ hlt (mem_runTime_iff.2 ⟨le_rfl, hlt.le⟩) fun w hw => ?_
    obtain ⟨hw₁, hw₂⟩ := mem_runTime_iff.1 hw
    have hw₃ := hw₂.trans ((hmono 0 (Nat.succ_le_of_lt hlen) le_rfl).trans (P.last_lt h).le)
    refine P.mem_threadSpan hw₁ hw₃ fun y _ m hm hmx hb => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact hx (hmx.symm.trans (getElem_regionOrder_zero hm))
    generalize layerOf y = j at hb
    obtain ⟨hb₁, hb₂⟩ := hb
    fin_cases j
    · exact hb₁.not_ge (hw₂.trans (hmono 0 (Nat.succ_le_of_lt hpos) hm.le))
    · exact hb₁.not_ge (hw₃.trans (hmono 1 (Nat.zero_le _) hm.le))
  push Not at hx
  subst hx
  set y : RegionIndex g := .inr (0, false)
  have hn : (regionOrder g)[(⟨0, hlen⟩ : Fin (regionOrder g).length)] = .inl y :=
    getElem_regionOrder_zero hlen
  have hlay : layerOf y = 0 := rfl
  obtain ⟨k₀, hk₀, hb₀, hb₀', e₀⟩ := P.corner_ends h y _ hn false
  obtain ⟨hends, hstraight, hturn, horder, -⟩ := P.corner_shape h y _ hn
  obtain ⟨k, hk, hkind⟩ := exists_second_leg (regionFactor T sl (.inl y)).2 h k₀ hk₀ hb₀ hb₀'
  have hlo : (if k.1 == cornerBent T sl h y k then
      min (P.step h (layerOf y) 0) (P.step h (layerOf y) 1)
      else max (P.step h (layerOf y) 0) (P.step h (layerOf y) 1)) = P.step h (layerOf y) 0 := by
    have hlt := P.step_lt h (layerOf y) 0 hlen
    rw [show (k.1 == cornerBent T sl h y k) = h from hk]
    cases h <;> simp [outward] at hlt <;> simp [hlt.le]
  have hz₀ : (P.corner h y k 1).2.2 = P.step h (layerOf y) 0 := (hends k).2.trans hlo
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : P.corner h y k 1 ≠ P.point h (layerOf y) 0 := fun hc => by
    have hcc : P.corner h y k 1 = P.corner h y k₀ 1 := hc.trans e₀.symm
    rcases hkind with ⟨-, -, h₂⟩ | ⟨hb, -, h₂, hne⟩
    · cases hk2 : k₀.2 <;> rw [hk2] at h₂
      · exact (horder k₀ k hk2 h₂ 1 hone 1 hone (by rw [hcc])).ne (by rw [hcc])
      · exact (horder k k₀ h₂ hk2 1 hone 1 hone (by rw [hcc])).ne (by rw [hcc])
    · obtain ⟨t₀, ht₀, -, -, -, hr⟩ := hturn k hb
      have := hr k₀ h₂.symm 1 ⟨ht₀.2, le_rfl⟩ 1 (by rw [if_neg hne]; exact hone) (by rw [hcc])
      rw [hcc] at this
      exact lt_irrefl _ this
  have hline := (P.corner_line h y k hz₀).resolve_left hne
  rw [hlay] at hline
  obtain ⟨hcol, hview, κ, hκ, hd⟩ :=
    pass_of_showsPath (P.corner_shows h y k) hone hs (e.trans hline.symm)
  have hdz : (deriv (D.strand r) s).2.2 = κ * (deriv (P.corner h y k) 1).2.2 := by
    rw [hd]
    rfl
  rcases hkind with ⟨hb, hup, -⟩ | ⟨hb, hup, -, -⟩
  · have hpos := mul_pos hκ (hstraight k hb 1 hone)
    have hsq : outward k.1 * outward k.1 = 1 := by cases k.1 <;> simp [outward]
    have hp : 0 < outward (D.graph.dir r) * (deriv (D.strand r) s).2.2 := by
      rw [hdz]
      linear_combination hpos + (outward (D.graph.dir r) * κ *
        (deriv (P.corner h y k) 1).2.2) * hsq
    refine ⟨right_ne_zero_of_mul hp.ne', hview, hcol, ?_⟩
    rw [hup]
    cases hdir : D.graph.dir r <;> simp [hdir, outward] at hp <;>
      simp [Diagram.rowSign, hdir, hp, hp.le]
  · obtain ⟨t₀, ht₀, -, hr₂, -, -⟩ := hturn k hb
    have hneg := mul_neg_of_pos_of_neg hκ (hr₂ 1 ⟨ht₀.2, le_rfl⟩)
    have hsq : outward k.1 * outward k.1 = 1 := by cases k.1 <;> simp [outward]
    have hp : outward (D.graph.dir r) * (deriv (D.strand r) s).2.2 < 0 := by
      rw [hdz]
      linear_combination hneg + (- (outward (D.graph.dir r) * κ *
        (deriv (P.corner h y k) 1).2.2)) * hsq
    refine ⟨right_ne_zero_of_mul hp.ne, hview, hcol, ?_⟩
    rw [hup]
    cases hdir : D.graph.dir r <;> simp [hdir, outward] at hp <;>
      simp [Diagram.rowSign, hdir, hp, hp.le]

end FurtherProofs.Orbifold

end
