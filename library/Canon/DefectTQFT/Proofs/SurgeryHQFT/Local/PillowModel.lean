/-
The model ball of a pillow.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowStraight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Stellar
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The pillow as a model ball

The two systems of the pillow ball, with their column, make a model ball.  The five vertices read
the cells of the second system: the base misses the last one and both cells of the pillow the
second.  Points of the three cells are equal exactly when they have the same coordinates, unless
they are in the upper cell and in a lower one inside.

## Main definitions

* `DefectTQFT.Pillow.pillowColouring`: the colouring of the graph of the pillow.
* `DefectTQFT.Pillow.model`: the model ball.

## Main results

* `DefectTQFT.Pillow.pillowCoordinates_model`: the five vertices give its coordinates.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology Manifold
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.ModelBall (point pillowMissing point_apply point_apply_self point_injective)

universe v u

noncomputable section

namespace DefectTQFT.Pillow

open Flatten TetraSystem
open DualModel hiding height

/-! ### The five coordinates -/

theorem point_four (y : stdSimplex ℝ (Fin 4)) :
    (point 4 y : Fin 5 → ℝ) = ![y 0, y 1, y 2, y 3, 0] := by
  funext i
  fin_cases i
  exacts [point_apply 4 y 0, point_apply 4 y 1, point_apply 4 y 2, point_apply 4 y 3,
    point_apply_self 4 y]

theorem point_one (y : stdSimplex ℝ (Fin 4)) :
    (point 1 y : Fin 5 → ℝ) = ![y 0, 0, y 1, y 2, y 3] := by
  funext i
  fin_cases i
  exacts [point_apply 1 y 0, point_apply_self 1 y, point_apply 1 y 1, point_apply 1 y 2,
    point_apply 1 y 3]

/-- A point of the base and one of the pillow with the same coordinates are on their common
face. -/
theorem point_four_eq_one_iff {y y' : stdSimplex ℝ (Fin 4)} :
    point 4 y = point 1 y' ↔ y 1 = 0 ∧ y' 3 = 0 ∧ faceBelow y = y' := by
  constructor
  · intro h
    have h := congrArg (fun z : stdSimplex ℝ (Fin 5) => (z : Fin 5 → ℝ)) h
    rw [point_four, point_one] at h
    have h₀ : y 0 = y' 0 := congrFun h 0
    have h₁ : y 1 = 0 := congrFun h 1
    have h₂ : y 2 = y' 1 := congrFun h 2
    have h₃ : y 3 = y' 2 := congrFun h 3
    have h₄ : (0 : ℝ) = y' 3 := congrFun h 4
    refine ⟨h₁, h₄.symm, funext fun i => ?_⟩
    fin_cases i <;> simp [faceBelow, h₁] <;> assumption
  · rintro ⟨h₁, h₃, h⟩
    have e₀ := congrFun h 0
    have e₁ := congrFun h 1
    have e₂ := congrFun h 2
    simp [faceBelow, h₁] at e₀ e₁ e₂
    refine Subtype.ext ((point_four y).trans (Eq.trans ?_ (point_one y').symm))
    funext i
    fin_cases i <;> simp [h₁, h₃, e₀, e₁, e₂]

/-- A zero among the coordinates of the face through the barycentre. -/
theorem exists_zero_one (y : stdSimplex ℝ (Fin 4)) :
    (∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point 1 y j = 0) ↔ y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0 := by
  show (∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), (point 1 y : Fin 5 → ℝ) j = 0) ↔ _
  rw [point_one]
  simp

theorem exists_zero_four (y : stdSimplex ℝ (Fin 4)) :
    (∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point 4 y j = 0) ↔ y 0 = 0 ∨ y 2 = 0 ∨ y 3 = 0 := by
  show (∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), (point 4 y : Fin 5 → ℝ) j = 0) ↔ _
  rw [point_four]
  simp

/-! ### Equal points -/

variable {b b' : Fin 4 → ℝ}

theorem height_eq_zero_of_side (hb : b ∈ stdSimplex ℝ (Fin 4))
    (h : b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0) : height b = 0 := by
  refine (height_eq_zero_iff hb).2 (le_antisymm ?_ (least_face_nonneg hb))
  rcases h with h | h | h
  exacts [(least_le (face b) 0).trans h.le, (least_le (face b) 1).trans h.le,
    (least_le (face b) 2).trans h.le]

theorem pillowCell_flip (hb : b ∈ stdSimplex ℝ (Fin 4))
    (h : b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0) : pillowCell false b = pillowCell true b := by
  rw [pillowCell_of_height_eq_zero _ (height_eq_zero_of_side hb h),
    pillowCell_of_height_eq_zero _ (height_eq_zero_of_side hb h)]

/-- On the other three faces the two bases agree. -/
theorem baseCell_flip (hb : b ∈ stdSimplex ℝ (Fin 4))
    (h : b 0 = 0 ∨ b 2 = 0 ∨ b 3 = 0) : baseCell true b = baseCell false b := by
  have ht := faceBelow_mem hb
  have e : -b 1 / 3 = -least (face (faceBelow b)) := by
    have l₀ : least (face (faceBelow b)) ≤ b 0 + b 1 / 3 := least_le (face (faceBelow b)) 0
    have l₂ : least (face (faceBelow b)) ≤ b 2 + b 1 / 3 := least_le (face (faceBelow b)) 1
    have l₃ : least (face (faceBelow b)) ≤ b 3 + b 1 / 3 := least_le (face (faceBelow b)) 2
    have := third_le_least hb
    rcases h with h | h | h <;> linarith
  simp only [baseCell, e, lift_neg_least _ ht]

theorem base_eq_upper (hb : b ∈ stdSimplex ℝ (Fin 4)) (hb' : b' ∈ stdSimplex ℝ (Fin 4))
    (e : baseCell false b = pillowCell true b') :
    b 1 = 0 ∧ b' 3 = 0 ∧ faceBelow b = b' ∧ (b' 0 = 0 ∨ b' 1 = 0 ∨ b' 2 = 0) := by
  have ht := faceBelow_mem hb
  have hp : ground (faceBelow b) = ground b' :=
    Prod.ext (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e) (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) e)
  obtain ⟨hle, htop⟩ := height_le_top hb'
  rw [← hp, topPoint_ground_faceBelow hb] at hle htop
  have hz : (baseCell false b).2.2 ≤ outward false * roof (ground (faceBelow b)) :=
    (baseCell_bounds false hb).2.2
  rw [e, roof, topPoint_ground_faceBelow hb] at hz
  have h₀ := height_nonneg ht
  have h₀' := height_nonneg hb'
  simp only [pillowCell, outward, thin, Bool.false_eq_true, if_true, if_false] at hz
  have hf : height (faceBelow b) = 0 := by linarith
  have hh : height b' = 0 := by linarith
  have h₃ : b' (Fin.last 3) = 0 := htop.1 (hh.trans hf.symm)
  refine ⟨le_antisymm ?_ (hb.1 1), h₃,
    eq_of_ground_eq_of_last_eq_zero ht hb' (faceBelow_last b) h₃ hp, ?_⟩
  · linarith [third_le_least hb, (height_eq_zero_iff ht).1 hf]
  · obtain ⟨i, hi⟩ := exists_eq_least (face b')
    rw [(height_eq_zero_iff hb').1 hh] at hi
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]

/-- **Equal points of the second system have the same coordinates.** -/
theorem splitCell_eq_iff (t t' : Fin 3) (y y' : stdSimplex ℝ (Fin 4)) :
    splitCell t y = splitCell t' y' ↔
      point (pillowMissing t) y = point (pillowMissing t') y' ∧
        (t = t' ∨ (t ≠ 2 ∧ t' ≠ 2) ∨
          ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (pillowMissing t) y j = 0) := by
  have h01 : ∀ y y' : stdSimplex ℝ (Fin 4),
      baseCell false y = pillowCell false y' ↔ point 4 y = point 1 y' := fun y y' => by
    refine ⟨fun e => point_four_eq_one_iff.2 (base_eq_lower y.2 y'.2 e), fun h => ?_⟩
    obtain ⟨h₁, -, h⟩ := point_four_eq_one_iff.1 h
    rw [baseCell_top false h₁, h]
  have h12 : ∀ y y' : stdSimplex ℝ (Fin 4), pillowCell false y = pillowCell true y' ↔
      y = y' ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) := fun y y' => by
    refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨e, j, hj, hj₀⟩ := lower_eq_upper y.2 y'.2 e
      refine ⟨Subtype.ext e, ?_⟩
      fin_cases j
      exacts [Or.inl hj₀, Or.inr (Or.inl hj₀), Or.inr (Or.inr hj₀), absurd rfl hj]
    · rintro ⟨rfl, h⟩
      exact pillowCell_flip y.2 h
  have h02 : ∀ y y' : stdSimplex ℝ (Fin 4), baseCell false y = pillowCell true y' ↔
      point 4 y = point 1 y' ∧ ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point 1 y' j = 0 := fun y y' => by
    rw [exists_zero_one]
    refine ⟨fun e => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₃, h, h₀⟩ := base_eq_upper y.2 y'.2 e
      exact ⟨point_four_eq_one_iff.2 ⟨h₁, h₃, h⟩, h₀⟩
    · exact ((h01 y y').2 h.1).trans (pillowCell_flip y'.2 h.2)
  fin_cases t <;> fin_cases t' <;>
    simp only [splitCell, pillowMissing, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      if_true, if_false, decide_false, decide_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ne_eq, not_false_eq_true,
      not_true, and_true, and_false, true_or, or_true, false_or]
  · exact ⟨fun e => congrArg _ (Subtype.ext (baseCell_injOn false y.2 y'.2 e)),
      fun e => by rw [point_injective 4 e]⟩
  · exact h01 y y'
  · rw [h02]
    exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1 ▸ h.2⟩⟩
  · rw [eq_comm, h01, eq_comm]
  · exact ⟨fun e => congrArg _ (Subtype.ext (pillowCell_injOn false y.2 y'.2 e)),
      fun e => by rw [point_injective 1 e]⟩
  · rw [h12, exists_zero_one]
    exact and_congr_left fun _ => ⟨fun e => congrArg _ e, fun e => point_injective 1 e⟩
  · rw [eq_comm, h02, eq_comm]
  · rw [eq_comm, h12, exists_zero_one]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨e, h⟩
      obtain rfl := point_injective 1 e
      exact ⟨rfl, h⟩
  · exact ⟨fun e => congrArg _ (Subtype.ext (pillowCell_injOn true y.2 y'.2 e)),
      fun e => by rw [point_injective 1 e]⟩

/-! ### The frontier -/

/-- A cell sends a whole face to the frontier when it sends its open face there. -/
theorem mem_frontier_of_face {f : (Fin 4 → ℝ) → ℝ × ℝ × ℝ}
    (hc : ContinuousOn f (stdSimplex ℝ (Fin 4))) {j : Fin 4}
    (h : ∀ b ∈ stdSimplex ℝ (Fin 4), IsFacePoint b → b j = 0 → f b ∈ frontier space)
    (hb : b ∈ stdSimplex ℝ (Fin 4)) (hj : b j = 0) : f b ∈ frontier space := by
  set c : Fin 4 → ℝ := fun i => if i = j then 0 else 1 / 3 with hc'
  have hcm : c ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => by simp only [hc']; split_ifs <;> norm_num, ?_⟩
    fin_cases j <;> simp [hc', Fin.sum_univ_four] <;> norm_num
  have hS : openSegment ℝ b c ⊆
      {z | z ∈ stdSimplex ℝ (Fin 4) ∧ IsFacePoint z ∧ z j = 0} := by
    rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
    refine ⟨convex_stdSimplex ℝ _ hb hcm hα.le hβ.le hαβ,
      Finset.card_le_one.2 fun i hi i' hi' => ?_, by simp [hc', hj]⟩
    have key : ∀ i, (α • b + β • c) i = 0 → i = j := fun i hi => by
      by_contra hne
      simp [hc', hne] at hi
      nlinarith [hb.1 i, mul_nonneg hα.le (hb.1 i)]
    exact (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm
  have hcl : b ∈ closure {z | z ∈ stdSimplex ℝ (Fin 4) ∧ IsFacePoint z ∧ z j = 0} :=
    closure_mono hS (closure_openSegment (𝕜 := ℝ) b c ▸ left_mem_segment ℝ b c)
  have := ((hc b hb).mono fun z hz => hz.1).mem_closure hcl
    (fun z hz => h z hz.1 hz.2.1 hz.2.2)
  rwa [isClosed_frontier.closure_eq] at this

theorem baseCell_true_frontier (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    baseCell true b ∈ frontier space ↔ ∃ j, b j = 0 := by
  constructor
  · intro hf
    by_contra h
    push Not at h
    have hp : IsFacePoint b := by simp [IsFacePoint, h]
    rcases (baseCell_mem_frontier_iff true hb hp).1 hf with (e | e | e) | ⟨-, e⟩ <;>
      exact h _ e
  · rintro ⟨j, hj⟩
    refine mem_frontier_of_face (continuousOn_baseCell true) (fun z hz hp e => ?_) hb hj
    rw [baseCell_mem_frontier_iff true hz hp]
    fin_cases j
    exacts [Or.inl (Or.inl e), Or.inr ⟨rfl, e⟩, Or.inl (Or.inr (Or.inl e)),
      Or.inl (Or.inr (Or.inr e))]

theorem baseCell_false_frontier (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    baseCell false b ∈ frontier space ↔ b 0 = 0 ∨ b 2 = 0 ∨ b 3 = 0 := by
  refine ⟨fun hf => ?_, fun h => ?_⟩
  · by_contra h
    have hp : IsFacePoint b := Finset.card_le_one.2 fun i hi i' hi' => by
      have key : ∀ i, b i = 0 → i = 1 := fun i hi => by
        fin_cases i
        exacts [absurd (Or.inl hi) h, rfl, absurd (Or.inr (Or.inl hi)) h,
          absurd (Or.inr (Or.inr hi)) h]
      exact (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm
    rcases (baseCell_mem_frontier_iff false hb hp).1 hf with h' | ⟨h', -⟩
    exacts [h h', Bool.noConfusion h']
  · rw [← baseCell_flip hb h]
    rcases h with h | h | h <;> exact (baseCell_true_frontier hb).2 ⟨_, h⟩

theorem pillowCell_frontier (up : Bool) (hb : b ∈ stdSimplex ℝ (Fin 4)) :
    pillowCell up b ∈ frontier space ↔
      b 3 = 0 ∧ (up = true ∨ b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0) := by
  have htrue : b 3 = 0 → pillowCell true b ∈ frontier space := fun h =>
    mem_frontier_of_face (f := pillowCell true) (continuous_pillowCell true).continuousOn
      (fun z hz hp e => (pillowCell_mem_frontier_iff true hz (hp.sum_planeExcess_lt hz)).2
        ⟨rfl, e⟩) hb h
  refine ⟨fun hf => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have h₃ : b 3 = 0 := by
      by_contra h
      have hn := least_planeExcess (ground b)
      have hm := (strictMonoOn_fibreMass hn).monotoneOn self_mem_Ici (least_face_nonneg hb)
        (least_face_nonneg hb)
      rw [fibreMass_zero hn, fibreMass_ground hb] at hm
      refine h ((pillowCell_mem_frontier_iff up hb ?_).1 hf).2
      have : 0 < b (Fin.last 3) := (hb.1 _).lt_of_ne' h
      linarith
    refine ⟨h₃, ?_⟩
    by_contra h
    have hp : IsFacePoint b := Finset.card_le_one.2 fun i hi i' hi' => by
      have key : ∀ i, b i = 0 → i = 3 := fun i hi => by
        fin_cases i
        exacts [absurd (Or.inr (Or.inl hi)) h, absurd (Or.inr (Or.inr (Or.inl hi))) h,
          absurd (Or.inr (Or.inr (Or.inr hi))) h, rfl]
      exact (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm
    exact h (Or.inl ((pillowCell_mem_frontier_iff up hb (hp.sum_planeExcess_lt hb)).1 hf).1)
  · cases up
    · rw [pillowCell_flip hb (h'.resolve_left Bool.false_ne_true)]
      exact htrue h
    · exact htrue h

theorem splitCell_frontier (t : Fin 3) (y : stdSimplex ℝ (Fin 4)) :
    splitCell t y ∈ frontier space ↔ point (pillowMissing t) y 4 = 0 ∧
      (t = 2 ∨ ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (pillowMissing t) y j = 0) := by
  have h₄ : point 4 y 4 = 0 := point_apply_self 4 y
  have h₁ : point 1 y 4 = y 3 := point_apply 1 y 3
  fin_cases t <;>
    simp only [splitCell, pillowMissing, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      if_true, if_false, decide_false, decide_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, exists_zero_four, exists_zero_one,
      h₄, h₁, true_and, false_or, true_or, and_true]
  exacts [baseCell_false_frontier y.2,
    (pillowCell_frontier false y.2).trans (by simp only [Bool.false_eq_true, false_or]; rfl),
    (pillowCell_frontier true y.2).trans (by simp only [true_or, and_true]; rfl)]

/-- A point of the frontier has the coordinates of the first system. -/
theorem point_eq_of_splitCell_eq (t : Fin 3) (y y' : stdSimplex ℝ (Fin 4))
    (e : splitCell t y = baseCell true y') (hf : splitCell t y ∈ frontier space) :
    point (pillowMissing t) y = point 4 y' := by
  obtain ⟨h₄, h⟩ := (splitCell_frontier t y).1 hf
  have upper : y 3 = 0 → pillowCell true y = baseCell true y' → point 1 y = point 4 y' := by
    intro h₃ e
    set b : Fin 4 → ℝ := ![y 0, 0, y 1, y 2]
    have hy := y.2.2
    simp only [Fin.sum_univ_four] at hy
    have hb : b ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [b]
      · simp [b, Fin.sum_univ_four]
        have hy' : y 0 + y 1 + y 2 + y 3 = 1 := hy
        linarith
    have hbelow : faceBelow b = y := funext fun i => by
      fin_cases i <;> simp [faceBelow, b]
      exact h₃.symm
    have := baseCell_injOn true hb y'.2 (by rw [baseCell_top true rfl, hbelow]; exact e)
    refine ((point_four_eq_one_iff (y := y') (y' := y)).2 ?_).symm
    have hb' : (y' : Fin 4 → ℝ) = b := this.symm
    simp only [hb']
    exact ⟨rfl, h₃, hbelow⟩
  fin_cases t <;>
    simp only [splitCell, pillowMissing, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      if_true, if_false, decide_false, decide_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, false_or] at e h h₄ ⊢
  · replace e := (baseCell_flip y.2 ((exists_zero_four y).1 h)).trans e
    exact congrArg _ (Subtype.ext (baseCell_injOn true y.2 y'.2 e))
  · replace e := (pillowCell_flip y.2 ((exists_zero_one y).1 h)).symm.trans e
    exact upper ((point_apply 1 y 3).symm.trans h₄) e
  · exact upper ((point_apply 1 y 3).symm.trans h₄) e

/-! ### The free faces -/

theorem cell_free (k : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    baseCell true (stdSimplex.map k.succAbove q : Fin 4 → ℝ) =
      splitCell (freeFace k).1 (stdSimplex.map (freeFace k).2.succAbove q : Fin 4 → ℝ) := by
  have h : stdSimplex.map k.succAbove q k = (0 : ℝ) := stdSimplex.map_succAbove_apply_self k q
  by_cases hk : k = 1
  · subst hk
    show _ = pillowCell true _
    rw [baseCell_top true h]
    refine congrArg (pillowCell true) (funext fun i => ?_)
    have e := fun (j : Fin 4) x => stdSimplex.map_succAbove_apply j q x
    fin_cases i <;> simp [faceBelow, h, -stdSimplex.map_coe]
    exacts [(e 1 0).trans (e 3 0).symm, (e 1 1).trans (e 3 1).symm, (e 1 2).trans (e 3 2).symm,
      (stdSimplex.map_succAbove_apply_self 3 q).symm]
  · rw [show freeFace k = ((0 : Fin 3), k) from if_neg hk]
    refine baseCell_flip (stdSimplex.map k.succAbove q).2 ?_
    fin_cases k
    exacts [Or.inl h, absurd rfl hk, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-! ### The ball -/

/-- The two systems, on either side. -/
def ballSystem (σ : Bool) :
    Bool → TetraSystem (spaceOn σ) (Subtype.val ⁻¹' frontier (spaceOn σ))
  | false => onBall σ plain
  | true => onBall σ split

/-- The free faces of the two systems, in the same order. -/
def ballOuter (σ : Bool) : ∀ i, Fin 4 → Fin (ballSystem σ i).card × Fin 4
  | false => fun k => ((0 : Fin 1), k)
  | true => freeFace

theorem ballOuter_injective (σ i : Bool) : Function.Injective (ballOuter σ i) := by
  cases i
  · exact fun k k' h => congrArg Prod.snd h
  · show Function.Injective freeFace
    decide

theorem mate_ballSystem_eq_none_iff (σ i : Bool) :
    ∀ a, (ballSystem σ i).mate a = none ↔ ∃ k, ballOuter σ i k = a := by
  cases i
  · rintro ⟨t, j⟩
    exact ⟨fun _ => ⟨j, Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl⟩, fun _ => rfl⟩
  · show ∀ a, splitMate a = none ↔ ∃ k, freeFace k = a
    decide

/-- Corresponding free faces are the same singular triangle. -/
theorem cell_ballOuter (σ i i' : Bool) (k : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    (ballSystem σ i).cell (ballOuter σ i k).1 (stdSimplex.map (ballOuter σ i k).2.succAbove q) =
      (ballSystem σ i').cell (ballOuter σ i' k).1
        (stdSimplex.map (ballOuter σ i' k).2.succAbove q) := by
  have h : ∀ i, (((ballSystem σ i).cell (ballOuter σ i k).1
      (stdSimplex.map (ballOuter σ i k).2.succAbove q) : spaceOn σ) : ℝ × ℝ × ℝ) =
      mirrorEquiv σ (baseCell true (stdSimplex.map k.succAbove q : Fin 4 → ℝ)) := fun i => by
    cases i
    · rfl
    · exact congrArg (mirrorEquiv σ) (cell_free k q).symm
  exact Subtype.ext ((h i).trans (h i').symm)

/-- Corresponding free faces have the same germs. -/
theorem germ_ballOuter (σ i i' : Bool) (k : Fin 4) : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
    (ballSystem σ i).spaceChart (ballOuter σ i k).1
        (inward (ballOuter σ i k).2 w.1 w.2.1 w.2.2) =
      (ballSystem σ i').spaceChart (ballOuter σ i' k).1
        (inward (ballOuter σ i' k).2 w.1 w.2.1 w.2.2) := by
  have h : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      (onBall σ plain).spaceChart (0 : Fin 1) (inward k w.1 w.2.1 w.2.2) =
        (onBall σ split).spaceChart (freeFace k).1
          (inward (freeFace k).2 w.1 w.2.1 w.2.2) := by
    filter_upwards [germ_free k] with w hw h
    exact (congrFun (spaceChart_onBall σ plain _) _).trans
      ((congrArg (onSide (!σ)) (hw h)).trans (congrFun (spaceChart_onBall σ split _) _).symm)
  cases i <;> cases i'
  exacts [Eventually.of_forall fun _ _ => rfl, h, h.mono fun w hw h => (hw h).symm,
    Eventually.of_forall fun _ _ => rfl]

/-- Corresponding free faces have the same directions. -/
theorem outgoing_ballOuter (σ i i' : Bool) (k : Fin 4) :
    (ballSystem σ i).outgoing (ballOuter σ i k) =
      (ballSystem σ i').outgoing (ballOuter σ i' k) := by
  have h : ∀ σ k, (onBall σ plain).outgoing ((0 : Fin 1), k) =
      (onBall σ split).outgoing (freeFace k) := fun σ k => by
    cases σ <;> fin_cases k <;> rfl
  cases i <;> cases i'
  exacts [rfl, h σ k, (h σ k).symm, rfl]

theorem isInnerRegular_ballSystem (σ i : Bool) : (ballSystem σ i).IsInnerRegular := by
  cases i
  exacts [isInnerRegular_onBall σ isInnerRegular_plain, isInnerRegular_onBall σ isInnerRegular_split]

variable {C : Type u} [Category.{v} C]

theorem arrow_mk_eqToHom {X X' Y Y' : C} (h : X' = X) (h' : Y = Y') (f : X ⟶ Y) :
    Arrow.mk f = Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') := by
  subst h h'
  simp

variable [MonoidalCategory C]

/-- The colours of the five ribbons. -/
def arcColour (σ : Bool) (d : (onBall σ split).DualData C) : Fin 5 → C :=
  ![d.obj (layer σ, 3), d.obj (layer σ, 1), d.obj (layer σ, 2), d.obj (layer σ, 0),
    d.obj (layer (!σ), 3)]

/-- Both cells of the pillow have the colours of the five ribbons. -/
theorem obj_layer (σ : Bool) (d : (onBall σ split).DualData C) (up : Bool) (j : Fin 4) :
    d.obj (layer (xor σ up), j) = arcColour σ d (arcOfLeg up j) := by
  cases up
  · rw [Bool.xor_false]
    fin_cases j <;> rfl
  · rw [Bool.xor_true]
    induction j using Fin.lastCases with
    | last => rfl
    | cast i =>
      refine Eq.trans ?_ (show d.obj (layer σ, i.castSucc) = _ by fin_cases i <;> rfl)
      exact d.obj_mate _ _ (by cases σ <;> fin_cases i <;> rfl)

theorem arcColour_four_eq_zero (σ : Bool) (d : (onBall σ split).DualData C)
    (h : d.obj ((0 : Fin 3), 1) = d.obj ((2 : Fin 3), 3)) :
    arcColour σ d 4 = arcColour σ d 0 := by
  have h' := d.obj_mate (seamFace true) (seamFace false) rfl
  cases σ
  · exact h.symm.trans h'
  · exact h'.symm.trans h

variable [RightRigidCategory C]

theorem baseColour_arcColour (σ : Bool) (d : (onBall σ split).DualData C) (up top : Bool) :
    pillowGraph.baseColour (arcColour σ d) (couponOf up) top =
      d.obj (layer (xor σ up), (onBall σ split).port (layer (xor σ up)) top 0) ⊗
        d.obj (layer (xor σ up), (onBall σ split).port (layer (xor σ up)) top 1) := by
  rw [obj_layer, obj_layer]
  cases σ <;> cases up <;> cases top <;> rfl

theorem couponOf_eq (c : Fin 2) : couponOf (c == 1) = c := by
  revert c
  decide

/-- The colouring of the graph of the pillow by the data of the second system. -/
def pillowColouring (σ : Bool) (d : (onBall σ split).DualData C) : pillowGraph.Colouring C where
  ribbon := arcColour σ d
  coupon c :=
    eqToHom ((congrArg (fun c => pillowGraph.baseColour (arcColour σ d) c false)
        (couponOf_eq c).symm).trans (baseColour_arcColour σ d _ false)) ≫
      d.coupon (layer (xor σ (c == (1 : Fin 2)))) ≫
        eqToHom ((baseColour_arcColour σ d _ true).symm.trans
          (congrArg (fun c => pillowGraph.baseColour (arcColour σ d) c true) (couponOf_eq c)))

theorem coupon_pillowColouring (σ : Bool) (d : (onBall σ split).DualData C) (up : Bool) :
    Arrow.mk (d.coupon (layer (xor σ up))) =
      Arrow.mk ((pillowColouring σ d).coupon (couponOf up)) := by
  cases up <;> exact arrow_mk_eqToHom _ _ _

theorem upright_of_shape {A B : Boundary C}
    {col : pillowGraph.Colouring C} (D : Diagram A B)
    (hD : D.shape = Shape.mk pillowGraph col strand framing fun c q => (1 / 2, curves.square c q)) :
    ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (D.plaque c) q (0, 1) = (0, 0, s) := by
  cases D
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hD
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  intro c q _
  refine ⟨rfl, couponHeight, by norm_num [couponHeight, cubeLevel], ?_⟩
  have hq : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ),
      curves.across c (q.1, q.2 + s), curves.low c + curves.high c * (q.2 + s)))
      (0, 0, couponHeight) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const (0 : ℝ) (curves.across c q)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_add q.2).const_mul (curves.high c)).const_add _
        |>.congr_deriv (by simp [curves])))
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((1 / 2 : ℝ), curves.square c q)) q := by
    simp only [PlanarCurves.square, curves]
    fun_prop
  have hline : HasDerivAt (fun s : ℝ => q + s • ((0, 1) : ℝ × ℝ)) (0, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : ℝ × ℝ)).const_add q
  refine ((hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique
    (hq.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)))
  obtain ⟨q₁, q₂⟩ := q
  simp [PlanarCurves.square, Prod.smul_def]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem figure_image_eq (σ : Bool) {F : Figure C} {R : Figure C} {G : Figure C}
    (h : F = R ⊔ Figure.map (chartOn σ) G) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id F = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id R ⊔
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (chartOn σ) G := by
  rw [h, Figure.image_sup,
    Figure.image_map mdifferentiable_id ((contDiff_chartOn σ).differentiable (by simp))]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part of the dual graphs outside the column, seen in the ball. -/
theorem notMem_chartOn_of_mem_image (σ : Bool) (o : Fin 4 → C) (E : Bool → C) (f : Arrow C) :
    (∀ z ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (restFigure σ o E f)).1,
        z.1 ∉ chartOn σ '' columnSlab) ∧
      ∀ w ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (restFigure σ o E f)).2, ∀ q,
        w.1 q ∉ chartOn σ '' column := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (notMem_chartOn_of_mem_restFigure σ _ _ _).1 z hz
  · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
    rw [hρ]
    exact (notMem_chartOn_of_mem_restFigure σ _ _ _).2 w₀ hw₀ (ρ q)

/-- **The model ball of the pillow.** -/
def model (σ : Bool) (d₀ : (onBall σ plain).DualData C) (d₁ : (onBall σ split).DualData C) (X : C)
    (hX₀ : d₀.obj ((0 : Fin 1), 1) = X) (h₀ : arcColour σ d₁ 0 = X) (h₄ : arcColour σ d₁ 4 = X)
    (hfree : ∀ k, d₀.obj ((0 : Fin 1), k) = d₁.obj (freeFace k))
    (hbase : ∀ j, d₀.obj ((0 : Fin 1), j) = d₁.obj ((0 : Fin 3), j))
    (hcoupon : Arrow.mk (d₀.coupon (0 : Fin 1)) = Arrow.mk (d₁.coupon (0 : Fin 3)))
    (D₀ D₁ : Diagram (axisBoundary X) (axisBoundary X))
    (hD₀ : D₀.figure = (straight X).figure) (hD₀' : IsEmpty (Fin D₀.graph.coupons))
    (hD₁ : D₁.shape = Shape.mk pillowGraph (pillowColouring σ d₁) strand framing
      fun c q => (1 / 2, curves.square c q)) :
    ModelBall C Bool 4 where
  space := spaceOn σ
  isCompact_space := isCompact_spaceOn σ
  system := ballSystem σ
  outer := ballOuter σ
  outer_injective := ballOuter_injective σ
  mate_eq_none_iff := mate_ballSystem_eq_none_iff σ
  cell_outer := cell_ballOuter σ
  germ_outer := germ_ballOuter σ
  outgoing_outer := outgoing_ballOuter σ
  isInnerRegular := isInnerRegular_ballSystem σ
  data := fun
    | false => d₀
    | true => d₁
  obj_outer i i' k := by
    cases i <;> cases i'
    exacts [rfl, hfree k, (hfree k).symm, rfl]
  bottom := axisBoundary X
  top := axisBoundary X
  isCentred_bottom := isCentred_axisBoundary X
  isCentred_top := isCentred_axisBoundary X
  drawing := fun i => bif i then D₁ else D₀
  drawing_upright i := by
    cases i
    · exact fun c => hD₀'.elim c
    · exact upright_of_shape D₁ hD₁
  chart := chartOn σ
  domain := columnDomain
  isSpaceChart := isSpaceChart_chartOn σ
  column_subset := column_subset_columnDomain
  mapsTo_chart := mapsTo_chartOn σ
  rest := Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
    (restFigure σ (fun j => d₁.obj ((0 : Fin 3), j)) (fun _ => X)
      (Arrow.mk (d₁.coupon (0 : Fin 3))))
  rest_strands := (notMem_chartOn_of_mem_image σ _ _ _).1
  rest_coupons := (notMem_chartOn_of_mem_image σ _ _ _).2
  figure_eq i := by
    cases i
    · refine figure_image_eq σ ((spaceFigure_plain σ d₀ hX₀ D₀ hD₀).trans ?_)
      rw [hcoupon]
      simp only [hbase]
      rfl
    · exact figure_image_eq σ (spaceFigure_split σ d₁ (pillowColouring σ d₁) (E := fun _ => X)
        (fun up => by cases σ <;> cases up <;> assumption) (obj_layer σ d₁)
        (coupon_pillowColouring σ d₁) D₁ hD₁)

/-- **The five vertices give coordinates of the model ball of the pillow.** -/
theorem pillowCoordinates_model (σ : Bool) (d₀ : (onBall σ plain).DualData C)
    (d₁ : (onBall σ split).DualData C) (X : C) (hX₀ h₀ h₄ hfree hbase hcoupon D₀ D₁ hD₀ hD₀' hD₁) :
    (model σ d₀ d₁ X hX₀ h₀ h₄ hfree hbase hcoupon D₀ D₁ hD₀ hD₀' hD₁).PillowCoordinates
      (0 : Fin 1) (Equiv.refl (Fin 3)) where
  eq_plain t := Subsingleton.elim (α := Fin 1) _ _
  plain_injective y y' e :=
    Subtype.ext (baseCell_injOn true y.2 y'.2
      ((mirrorEquiv σ).injective (congrArg Subtype.val e)))
  mem_frontier_plain y := by
    show mirrorEquiv σ (baseCell true y) ∈ frontier (spaceOn σ) ↔ _
    rw [frontier_spaceOn, (mirrorEquiv σ).injective.mem_set_image]
    exact baseCell_true_frontier y.2
  cell_eq_iff t t' y y' := by
    refine Iff.trans ?_ (splitCell_eq_iff t t' y y')
    exact ⟨fun e => (mirrorEquiv σ).injective (congrArg Subtype.val e),
      fun e => Subtype.ext (congrArg (mirrorEquiv σ) e)⟩
  mem_frontier_split t y := by
    show mirrorEquiv σ (splitCell t y) ∈ frontier (spaceOn σ) ↔ _
    rw [frontier_spaceOn, (mirrorEquiv σ).injective.mem_set_image]
    exact splitCell_frontier t y
  point_eq_of_frontier t y y' e hf := by
    refine point_eq_of_splitCell_eq t y y' ((mirrorEquiv σ).injective (congrArg Subtype.val e)) ?_
    have : mirrorEquiv σ (splitCell t y) ∈ frontier (spaceOn σ) := hf
    rwa [frontier_spaceOn, (mirrorEquiv σ).injective.mem_set_image] at this

end DefectTQFT.Pillow

end
