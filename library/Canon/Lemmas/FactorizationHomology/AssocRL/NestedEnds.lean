/-
Nested families of boxes in [-1, 1] of which some keep an end point of [-1, 1].
-/
import Canon.Lemmas.FurtherNotions.LineAlgebras.NestedIntervals

/-!
# Nested families of boxes with fixed ends

Some elements of a chain of finite sets with ordered fibres are marked as left ends and some as
right ends: a left end can only be the first element over a left end, a right end only the last
element over a right end.  The nested families of boxes in `[-1, 1]` in which the left ends begin
at `-1` and the right ends stop at `1` form a convex set, and their other ends can be moved a little
inwards.  So a preorder of such families has a weakly contractible nerve.

## Main results

* `ComparisonTheorems.IntervalAlgebra.EndMarks.isContractible_nerve`
-/

open CategoryTheory Set SSet Topology
open FactorizationHomology FurtherNotions.GluedExcision FurtherNotions.LineAlgebras

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

variable {n : ℕ}

/-- The box `[-1, 1]`. -/
def unitBox : RnBox 1 :=
  RnBox.ofEnds (fun _ => -1) (fun _ => 1) fun _ => by norm_num

/-- There are boxes inside given boxes in every order, that keep the ends of the given boxes. -/
theorem exists_boxes {m k : ℕ} (f : Ass.Hom m k) (B : Fin k → RnBox 1) :
    ∃ A : Fin m → RnBox 1, (∀ a, f.toFinPointed.hom.toFun (some a) = none → A a = unitBox) ∧
      (∀ ⦃a b⦄, f.toFinPointed.hom.toFun (some a) = some b → A a ≤ B b ∧
        ((f.fibre b).head? = some a → (A a).lo 0 = (B b).lo 0) ∧
          ((f.fibre b).getLast? = some a → (A a).hi 0 = (B b).hi 0)) ∧
      ∀ b, (f.fibre b).Pairwise fun a a' => (A a).hi 0 ≤ (A a').lo 0 := by
  let A (a : Fin m) : RnBox 1 := (f.toFinPointed.hom.toFun (some a)).elim unitBox
    fun b => NestedBoxes.part (B b) ((f.fibre b).length - 1) ((f.fibre b).idxOf a)
  have hA : ∀ {a b}, f.toFinPointed.hom.toFun (some a) = some b → A a =
      NestedBoxes.part (B b) ((f.fibre b).length - 1) ((f.fibre b).idxOf a) := fun {a b} h => by
    simp only [A, h, Option.elim_some]
  refine ⟨A, fun a h => ?_, fun a b h => ?_, fun b => List.pairwise_iff_getElem.2
    fun i j hi hj hij => ?_⟩
  · simp only [A, h, Option.elim_none]
  · have hlt := List.idxOf_lt_length_iff.2 ((f.mem_fibre a b).2 h)
    rw [hA h]
    refine ⟨NestedBoxes.part_le _ (Nat.le_sub_one_of_lt hlt), fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 ha
      simp [hl, NestedBoxes.part]
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 ha
      have hnd := f.nodup b
      rw [hl] at hnd
      have hidx : (l ++ [a]).idxOf a = l.length := by
        rw [List.idxOf_append_of_notMem fun h => ?_]
        · simp
        · exact (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
      have hpos : (0 : ℝ) < (l.length : ℝ) + 1 := Nat.cast_add_one_pos _
      simp only [hl, hidx, NestedBoxes.part, RnBox.hi_ofEnds, List.length_append,
        List.length_singleton, Nat.add_sub_cancel]
      field_simp
      ring
  · rw [hA ((f.mem_fibre _ _).1 (List.getElem_mem hi)), hA ((f.mem_fibre _ _).1
      (List.getElem_mem hj)), (f.nodup b).idxOf_getElem, (f.nodup b).idxOf_getElem]
    exact NestedBoxes.hi_part_le_lo_part _ hij

/-- The marked elements of a chain of finite sets with ordered fibres. -/
structure EndMarks (τ : ComposableArrows Assoc n) where
  /-- The left ends. -/
  left : ∀ i, Fin (count τ i) → Prop
  /-- The right ends. -/
  right : ∀ i, Fin (count τ i) → Prop
  left_place : ∀ ⦃i j⦄ (h : i ⟶ j) ⦃a b⦄, place τ h a = some b → left i a →
    left j b ∧ ((step τ h).fibre b).head? = some a
  right_place : ∀ ⦃i j⦄ (h : i ⟶ j) ⦃a b⦄, place τ h a = some b → right i a →
    right j b ∧ ((step τ h).fibre b).getLast? = some a

namespace EndMarks

variable {τ : ComposableArrows Assoc n} (E : EndMarks τ)

/-- The coordinates that are fixed. -/
def fixed : (Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → Prop :=
  Sum.elim (fun x => E.left x.1 x.2) fun x => E.right x.1 x.2

/-- The coordinates of the nested families of boxes in `[-1, 1]` that keep the marked ends. -/
def coordinateSet : Set ((Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ) :=
  {e | e ∈ range (NestedBoxes.coordinates (τ := τ)) ∧ e ≤ 1 ∧ ∀ k, E.fixed k → e k = 1}

/-- The coordinates of the nested families that keep the marked ends form a convex set. -/
theorem convex_coordinateSet : Convex ℝ E.coordinateSet := by
  refine NestedBoxes.convex_range_coordinates.inter ((convex_Iic 1).inter ?_)
  intro x hx y hy a b _ _ hab k hk
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx k hk, hy k hk, mul_one, hab]

/-- The free ends can be moved a little inwards. -/
theorem exists_smaller {e : (Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ}
    (he : e ∈ E.coordinateSet) : ∃ ε > 0, ∃ e' ∈ E.coordinateSet,
      ∀ k, ¬ E.fixed k → e' k = e k - ε := by
  classical
  obtain ⟨⟨z, rfl⟩, h₁, hE⟩ := he
  obtain ⟨ε, hε, w, hw⟩ := z.exists_smaller
  let e' : (Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ :=
    fun k => if E.fixed k then 1 else w.coordinates k
  have hwz : ∀ k, w.coordinates k = z.coordinates k - ε := fun k => congrFun hw k
  have hf : ∀ k, E.fixed k → e' k = 1 := fun k hk => if_pos hk
  have hf' : ∀ k, ¬ E.fixed k → e' k = w.coordinates k := fun k hk => if_neg hk
  have hle : w.coordinates ≤ e' := fun k => by
    by_cases hk : E.fixed k
    · rw [hf k hk, hwz, hE k hk]
      exact sub_le_self _ hε.le
    · exact (hf' k hk).ge
  have hle' : e' ≤ z.coordinates := fun k => by
    by_cases hk : E.fixed k
    · rw [hf k hk, hE k hk]
    · rw [hf' k hk, hwz]
      exact sub_le_self _ hε.le
  refine ⟨ε, hε, e', ⟨NestedBoxes.mem_range_coordinates (fun i c => ?_)
    (fun i j h c d hcd => ⟨?_, ?_⟩) fun i j h d => ?_, hle'.trans h₁, hf⟩,
      fun k hk => (hf' k hk).trans (hwz k)⟩
  · exact (neg_le_neg (hle _)).trans_lt ((w.neg_coordinates_lt i c).trans_le (hle _))
  · by_cases hk : E.fixed (.inl ⟨i, c⟩)
    · rw [hf _ hk, hf (.inl ⟨j, d⟩) (E.left_place h hcd hk).1]
    · rw [hf' _ hk]
      exact (neg_le_neg (w.box_le h hcd 0).1).trans (hle (.inl ⟨j, d⟩))
  · by_cases hk : E.fixed (.inr ⟨i, c⟩)
    · rw [hf _ hk, hf (.inr ⟨j, d⟩) (E.right_place h hcd hk).1]
    · rw [hf' _ hk]
      exact (w.box_le h hcd 0).2.trans (hle (.inr ⟨j, d⟩))
  · refine (z.ordered h d).imp fun {c c'} h => (hle' _).trans (h.trans ?_)
    exact le_neg.1 (hle' (.inl ⟨i, c'⟩))

/-- The marks of the later elements of a chain. -/
def tail {τ : ComposableArrows Assoc (n + 1)} (E : EndMarks τ) : EndMarks τ.δ₀ where
  left i := E.left i.succ
  right i := E.right i.succ
  left_place _ _ h := E.left_place (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom h)))
  right_place _ _ h := E.right_place (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom h)))

/-- There is a nested family of boxes in `[-1, 1]` that keeps the marked ends. -/
theorem coordinateSet_nonempty : E.coordinateSet.Nonempty := by
  suffices h : ∃ z : NestedBoxes τ, ∀ i a, (-1 ≤ (z.box i a).lo 0 ∧ (z.box i a).hi 0 ≤ 1) ∧
      (E.left i a → (z.box i a).lo 0 = -1) ∧ (E.right i a → (z.box i a).hi 0 = 1) by
    obtain ⟨z, hz⟩ := h
    refine ⟨z.coordinates, ⟨z, rfl⟩, ?_, ?_⟩
    · rintro (⟨i, a⟩ | ⟨i, a⟩)
      exacts [neg_le.1 (hz i a).1.1, (hz i a).1.2]
    · rintro (⟨i, a⟩ | ⟨i, a⟩) hk
      exacts [neg_eq_iff_eq_neg.2 ((hz i a).2.1 hk), (hz i a).2.2 hk]
  induction n with
  | zero =>
    refine ⟨⟨fun _ _ => unitBox, fun i j h a b hab => le_rfl, fun i j h b => ?_⟩, fun i a => ?_⟩
    · obtain rfl := Subsingleton.elim (α := Fin 1) i j
      rw [NestedBoxes.step_self]
      exact List.pairwise_singleton _ _
    · simp [unitBox]
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih E.tail
    let h₀ : (0 : Fin (n + 2)) ⟶ 1 := homOfLE (Fin.zero_le 1)
    obtain ⟨A, hA₀, hA, hA'⟩ := exists_boxes (step τ h₀) (z.box 0)
    let h₁ (j : Fin (n + 1)) : (1 : Fin (n + 2)) ⟶ j.succ :=
      homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le j))
    refine ⟨⟨Fin.cases A z.box, fun i j => ?_, fun i j => ?_⟩, fun i => i.cases (fun a => ?_) hz⟩
    · refine i.cases (j.cases (fun h a b hab => ?_) fun j h a b hab => ?_)
        fun i => j.cases (fun h => absurd (leOfHom h) (Fin.succ_pos i).not_ge) fun j h a b hab => ?_
      · rw [place, NestedBoxes.step_self] at hab
        obtain rfl : a = b := Option.some_injective _ hab
        exact le_rfl
      · obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.1 ((place_comp τ h₀ (h₁ j) a).symm.trans hab)
        exact (hA hc).1.trans (z.box_le (homOfLE (Fin.zero_le j)) hcb)
      · exact z.box_le (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom h))) hab
    · refine i.cases (j.cases (fun h b => ?_) fun j h b => ?_)
        fun i => j.cases (fun h => absurd (leOfHom h) (Fin.succ_pos i).not_ge) fun j h b => ?_
      · rw [NestedBoxes.step_self]
        exact List.pairwise_singleton _ _
      · refine (congrArg (fun f : Ass.Hom (count τ 0) (count τ j.succ) => (f.fibre b).Pairwise
          fun a a' => (A a).hi 0 ≤ (A a').lo 0) (step_comp τ h₀ (h₁ j))).mpr ?_
        refine List.pairwise_flatMap.2 ⟨fun c _ => hA' c, (z.ordered (homOfLE (Fin.zero_le j))
          b).imp fun {c c'} hc a ha a' ha' => ?_⟩
        exact ((hA (((step τ h₀).mem_fibre _ _).1 ha)).1 0).2.trans
          (hc.trans ((hA (((step τ h₀).mem_fibre _ _).1 ha')).1 0).1)
      · exact z.ordered (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom h))) b
    · change (-1 ≤ (A a).lo 0 ∧ (A a).hi 0 ≤ 1) ∧ (E.left 0 a → (A a).lo 0 = -1) ∧
        (E.right 0 a → (A a).hi 0 = 1)
      cases h : place τ h₀ a with
      | none => simp [hA₀ a h, unitBox]
      | some b =>
        have hb := hz 0 b
        refine ⟨⟨hb.1.1.trans ((hA h).1 0).1, ((hA h).1 0).2.trans hb.1.2⟩, fun ha => ?_,
          fun ha => ?_⟩
        · obtain ⟨hb', ha'⟩ := E.left_place h₀ h ha
          exact ((hA h).2.1 ha').trans (hb.2.1 hb')
        · obtain ⟨hb', ha'⟩ := E.right_place h₀ h ha
          exact ((hA h).2.2 ha').trans (hb.2.2 hb')

/-- **A preorder of nested families of boxes that keep the marked ends has a weakly contractible
nerve.** -/
theorem isContractible_nerve {K : Type*} [Preorder K] (z : K → NestedBoxes τ)
    (hle : ∀ x y, x ≤ y ↔ (z x).coordinates ≤ (z y).coordinates)
    (hz : range (fun x => (z x).coordinates) = E.coordinateSet) :
    Nonempty K ∧ IsContractible (nerve K) := by
  have hne : Nonempty K := range_nonempty_iff_nonempty.1 (hz ▸ E.coordinateSet_nonempty)
  have hmem : ∀ x, (z x).coordinates ∈ E.coordinateSet := fun x => hz ▸ mem_range_self x
  refine ⟨hne, ?_⟩
  let p : ((Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ) →ₗ[ℝ] ({k // ¬ E.fixed k} → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val
  have hrange : range (fun x => p (z x).coordinates) = p '' E.coordinateSet := by
    rw [← hz, ← range_comp]
    rfl
  refine isContractible_nerve_of_convex (fun x => p (z x).coordinates) (fun x y => ?_)
    (hrange ▸ E.convex_coordinateSet.linear_image p) fun x => ?_
  · refine (hle x y).trans ⟨fun h k => h k.1, fun h k => ?_⟩
    by_cases hk : E.fixed k
    · rw [(hmem x).2.2 k hk, (hmem y).2.2 k hk]
    · exact h ⟨k, hk⟩
  · obtain ⟨ε, hε, e', he', h⟩ := E.exists_smaller (hmem x)
    exact ⟨ε, hε, hrange ▸ ⟨e', he', funext fun k => h k.1 k.2⟩⟩

end EndMarks

end ComparisonTheorems.IntervalAlgebra

end
