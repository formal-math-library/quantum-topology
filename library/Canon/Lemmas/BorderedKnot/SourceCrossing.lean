/-
The operations of a positive crossing are those of the source.
-/
import Canon.Lemmas.BorderedKnot.SourceCrossing.Local
import Canon.Lemmas.BorderedKnot.SourceCrossing.Terms

/-!
# The operations of a positive crossing are those of the source
-/

namespace BorderedKnot.SourceCrossing

open SliceState SliceAlgebra DAOperations

variable {m k i : ℕ} {S : Finset ℕ}

/-- The output for two strands that belongs to inputs of the same types. -/
theorem exists_output {n : ℕ} {X Y : CrossingState m k i} {X₀ Y₀ : CrossingState 2 n 1}
    {as : List (PureElement m k S)} {as₀ : List (PureElement 2 n (pairPoints i S))}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (h : Composable X.upper as Y.upper)
    (h₀ : Composable X₀.upper as₀ Y₀.upper) (hX : X₀.corner = X.corner)
    (hY : Y₀.corner = Y.corner) (has : as₀.map (typeAt 1) = as.map (typeAt i))
    (hl : b.left = X.lower) (hr : b.right = Y.lower)
    (hv : ¬ Vanishes 2 X₀.lower.1 Y₀.lower.1 (typeAt i b).1.weight) :
    ∃ b₀ : PureElement 2 n ((pairPoints i S).image (Equiv.swap 1 2)),
      b₀.left = X₀.lower ∧ b₀.right = Y₀.lower ∧ typeAt 1 b₀ = typeAt i b := by
  obtain ⟨b₁, b₂, -⟩ := typeAt_spec i b
  obtain ⟨s₁, s₂⟩ := sum_shifts (i := i) h
  obtain ⟨s₃, s₄⟩ := sum_shifts (i := 1) h₀
  obtain ⟨x₁, x₂⟩ := countFrom_lower X
  obtain ⟨y₁, y₂⟩ := countFrom_lower Y
  obtain ⟨x₃, x₄⟩ := countFrom_lower X₀
  obtain ⟨y₃, y₄⟩ := countFrom_lower Y₀
  rw [hX] at x₃ x₄
  rw [hY] at y₃ y₄
  rw [has] at s₃ s₄
  rw [hl, hr] at b₁ b₂
  refine exists_pure (e := (typeAt i b).1) (J := (typeAt i b).2) ?_ ?_ ?_ hv
  · refine Finset.subset_inter ?_ fun j hj => ?_
    · rw [← pairPoints_image]
      exact pairPoints_mono (b.gens_subset.trans Finset.inter_subset_left)
    · have := (mem_pairPoints.1 hj).1
      exact Finset.mem_Icc.2 (by omega)
  · omega
  · change _ = countFrom _ (1 + 1) - countFrom _ (1 + 1)
    omega

/-- A partial state of a crossing of two strands with a given corner. -/
theorem exists_state {x : Finset ℕ} (hx : x ∈ (Finset.range 3).powersetCard 2) {q : Corner}
    (h : 1 ∈ x ↔ q = .north) : ∃ X : CrossingState 2 2 1, X.corner = q ∧ X.upper = ⟨x, hx⟩ := by
  have key : ∀ x ∈ (Finset.range 3).powersetCard 2, 1 ∉ x → 0 ∈ x ∧ 2 ∈ x := by decide
  refine ⟨⟨(q, ⟨x, hx⟩), ⟨le_rfl, le_rfl⟩, ?_⟩, rfl, rfl⟩
  cases q with
  | north => exact h.2 rfl
  | south => exact mt h.1 nofun
  | west => exact ⟨mt h.1 nofun, (key x hx (mt h.1 nofun)).1⟩
  | east => exact ⟨mt h.1 nofun, (key x hx (mt h.1 nofun)).2⟩

/-- Each term comes from a term for two strands. -/
theorem exists_local {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))} (h : Composable X.upper as Y.upper)
    (h' : IsRuleTerm X as b Y) :
    ∃ (n : ℕ) (X₀ Y₀ : CrossingState 2 n 1) (as₀ : List (PureElement 2 n (pairPoints i S))),
      X₀.corner = X.corner ∧ Y₀.corner = Y.corner ∧ as₀.map (typeAt 1) = as.map (typeAt i) ∧
        Composable X₀.upper as₀ Y₀.upper ∧
          ¬ Vanishes 2 X₀.lower.1 Y₀.lower.1 (typeAt i b).1.weight := by
  obtain ⟨⟨hl, hr, hw⟩, ha, -⟩ := h'
  have hg : ∀ a : PureElement m k S, (typeAt i a).2 ⊆ pairPoints i S ∩ Finset.Icc 1 2 := fun a => by
    refine Finset.subset_inter ?_ fun j hj => ?_
    · exact pairPoints_mono (a.gens_subset.trans Finset.inter_subset_left)
    · have := (mem_pairPoints.1 hj).1
      exact Finset.mem_Icc.2 (by omega)
  rcases as with _ | ⟨a, _ | ⟨a', _ | ⟨a'', as⟩⟩⟩
  · have hm : ({0, 2} : Finset ℕ) ∈ (Finset.range 3).powersetCard 2 := by decide
    obtain ⟨hY, hX⟩ := action_nil.1 ha
    obtain ⟨X₀, h₁, h₂⟩ := exists_state hm (q := X.corner) (by
      obtain ⟨h, -⟩ | ⟨h, -⟩ := hX <;> rw [h] <;> decide)
    obtain ⟨Y₀, h₃, h₄⟩ := exists_state hm (q := Y.corner) (by rw [hY]; decide)
    exact ⟨2, X₀, Y₀, [], h₁, h₃, rfl, h₂.trans h₄.symm, not_vanishes_two _ _ _⟩
  · obtain ⟨a₁, a₂, -, -, a₅⟩ := typeAt_spec i a
    rw [h.1, show a.right = Y.upper from h.2, mem_upper_iff, mem_upper_iff] at a₅
    obtain ⟨x, hx, y, hy, h₁, h₂, h₃, h₄⟩ := exists_chain_one a₅
    obtain ⟨X₀, h₅, h₆⟩ := exists_state hx h₁
    obtain ⟨Y₀, h₇, h₈⟩ := exists_state hy h₂
    obtain ⟨a₀, h₉, h₁₀, h₁₁⟩ := exists_pure (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hg a) h₃ h₄
      (not_vanishes_two _ _ _)
    exact ⟨2, X₀, Y₀, [a₀], h₅, h₇, congrArg (fun e => [e]) h₁₁, ⟨h₉.trans h₆.symm,
      h₁₀.trans h₈.symm⟩, not_vanishes_two _ _ _⟩
  · obtain ⟨a₁, a₂, -, -, a₅⟩ := typeAt_spec i a
    obtain ⟨a₁', a₂', -, -, a₅'⟩ := typeAt_spec i a'
    obtain ⟨b₁, b₂, b₃, b₄, -⟩ := typeAt_spec i b
    obtain ⟨hX, -, ht, -⟩ := action_two.1 ha
    obtain ⟨c₁, c₂, c₃⟩ : a.left = X.upper ∧ a'.left = a.right ∧ a'.right = Y.upper := h
    rw [c₁, mem_upper_iff, hX] at a₅
    rw [c₂, c₃, mem_upper_iff] at a₅'
    obtain ⟨⟨t₁, t₂, -⟩, -⟩ := ht.spec
    obtain ⟨s₁, s₂⟩ := (typeAt i b).1.shifts.bounds
    by_cases h5 : (typeAt i a).1.shifts = .R₁ ∧ (typeAt i a').1.shifts = .R₂
    · have hE := eq_east ht.spec.2.1 (h5.2 ▸ a₅') (h5.1 ▸ h5.2 ▸ t₁ ▸ s₁.2)
      have h₀ : (typeAt i b).1.shifts.right = 0 := by rw [t₂, h5.1, h5.2, hE]; rfl
      have := (weight_lt_two hl hr hX).2 hE (by rw [← hl, ← hr]; omega)
      obtain ⟨t, e₁, e₂, e₃, -⟩ := ht.eq_east h5.1 h5.2 (b₄ ▸ this)
      obtain ⟨X₀, Y₀, a₀, a₀', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_chain_east (hg a) (hg a') t
      exact ⟨1, X₀, Y₀, [a₀, a₀'], h₁.trans hX.symm, h₂.trans hE.symm,
        congrArg₂ (fun e e' => [e, e']) (h₃.trans (Prod.ext e₁.symm rfl))
          (h₄.trans (Prod.ext e₂.symm rfl)), h₅, e₃ ▸ h₆⟩
    by_cases h6 : (typeAt i a).1.shifts = .L₂ ∧ (typeAt i a').1.shifts = .L₁
    · have hE := eq_west ht.spec.2.1 (h6.2 ▸ a₅') (h6.1 ▸ h6.2 ▸ t₂ ▸ s₂.1)
      have h₀ : (typeAt i b).1.shifts.left = 0 := by rw [t₁, h6.1, h6.2, hE]; rfl
      have := (weight_lt_two hl hr hX).1 hE (by rw [← hl, ← hr]; omega)
      obtain ⟨t, e₁, e₂, e₃, -⟩ := ht.eq_west h6.1 h6.2 (b₃ ▸ this)
      obtain ⟨X₀, Y₀, a₀, a₀', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_chain_west (hg a) (hg a') t
      exact ⟨1, X₀, Y₀, [a₀, a₀'], h₁.trans hX.symm, h₂.trans hE.symm,
        congrArg₂ (fun e e' => [e, e']) (h₃.trans (Prod.ext e₁.symm rfl))
          (h₄.trans (Prod.ext e₂.symm rfl)), h₅, e₃ ▸ h₆⟩
    obtain ⟨x, hx, y, hy, z, hz, h₁, h₂, h₃, h₄⟩ := exists_chain_two (by simpa using a₅) a₅'
      (t₁ ▸ s₁) (t₂ ▸ s₂) h5 h6
    obtain ⟨X₀, h₅, h₆⟩ := exists_state hx (q := X.corner) (by simpa [hX] using h₁)
    obtain ⟨Y₀, h₇, h₈⟩ := exists_state hz h₂
    obtain ⟨a₀, h₉, h₁₀, h₁₁⟩ := exists_pure (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hg a) h₃.1 h₃.2
      (not_vanishes_two _ _ _)
    obtain ⟨a₀', h₁₂, h₁₃, h₁₄⟩ := exists_pure (x := ⟨y, hy⟩) (y := ⟨z, hz⟩) (hg a') h₄.1 h₄.2
      (not_vanishes_two _ _ _)
    exact ⟨2, X₀, Y₀, [a₀, a₀'], h₅, h₇, congrArg₂ (fun e e' => [e, e']) h₁₁ h₁₄,
      ⟨h₉.trans h₆.symm, h₁₂.trans h₁₀.symm, h₁₃.trans h₈.symm⟩, not_vanishes_two _ _ _⟩
  · exact absurd ha action_long

/-- The balance of weights as an equation of doubled weights. -/
theorem weight_iff (q q' : Corner) (t n N : ℕ) :
    cornerWeight i q t + (n : ℚ) / 2 = (N : ℚ) / 2 + cornerWeight i q' t ↔
      (N : ℤ) = n + crossingShift i q q' t := by
  have h : ((crossingShift i q q' t : ℤ) : ℚ) = 2 * (cornerWeight i q t - cornerWeight i q' t) := by
    unfold crossingShift cornerWeight
    split_ifs <;> cases q <;> cases q' <;> norm_num [Corner.grading]
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  rw [h]
  constructor <;> intro h <;> linarith

/-- The terms of the operations of a positive crossing, by the closed rules. -/
theorem coeff_op_iff (X Y : CrossingState m k i) (as : List (PureElement m k S))
    (b : PureElement m k (S.image (Equiv.swap i (i + 1)))) :
    coeff ((positiveCrossing m k S i).op X as Y) b = 1 ↔
      Composable X.upper as Y.upper ∧ IsRuleTerm X as b Y := by
  refine (show ∀ x : SliceField, x = 1 ↔ x ≠ 0 by decide) _ |>.trans ?_
  dsimp only [positiveCrossing]
  by_cases h : Composable X.upper as Y.upper
  · rw [and_iff_right h, if_pos h]
    rcases as with _ | ⟨a, _ | ⟨a', _ | ⟨a'', as⟩⟩⟩
    · exact isRuleTerm_nil h
    · exact isRuleTerm_one h.1 h.2
    · exact isRuleTerm_two h.1 h.2.1 h.2.2
    · exact iff_of_false (fun h => h rfl) fun h => action_long h.2.1
  · rw [if_neg h]
    exact iff_of_false (fun h => h rfl) fun h' => h h'.1

/-- The weights at the two strands are read off from the type. -/
theorem total_typeAt (i : ℕ) (a : PureElement m k S) :
    total₁ (typeAt i a) = a.totalWeight i ∧ total₂ (typeAt i a) = a.totalWeight (i + 1) := by
  obtain ⟨-, -, h₁, h₂, -⟩ := typeAt_spec i a
  rw [total₁, total₂, h₁, h₂]
  simp [PureElement.totalWeight, typeAt, mem_pairPoints]

/-- For two strands nothing has a weight elsewhere. -/
theorem eq_zero_of_ne (a : PureElement 2 k S) {t : ℕ} (h₁ : t ≠ 1) (h₂ : t ≠ 2) :
    t ∉ a.gens ∧ a.totalWeight t = 0 := by
  have h : t ∉ a.gens := fun h => by
    have := Finset.mem_Icc.1 (Finset.mem_inter.1 (a.gens_subset h)).2
    omega
  exact ⟨h, by rw [PureElement.totalWeight, if_neg h, a.support t (by omega)]⟩

/-- For two strands the operations of the positive crossing are those of the source: the idempotents
match, and the types of the elements form a term of the diagram (p. 54), the tables (p. 55, p. 64)
and the rules that extend them. -/
theorem coeff_positiveCrossing_two (X Y : CrossingState 2 k 1) (as : List (PureElement 2 k S))
    (b : PureElement 2 k (S.image (Equiv.swap 1 2))) :
    coeff ((positiveCrossing 2 k S 1).op X as Y) b = 1 ↔
      (Composable X.upper as Y.upper ∧ b.left = X.lower ∧ b.right = Y.lower) ∧
        Action X.corner (as.map (typeAt 1)) (typeAt 1 b) Y.corner := by
  rw [coeff_op_iff]
  refine ⟨fun ⟨h, ⟨hl, hr, _⟩, ha, _⟩ => ⟨⟨h, hl, hr⟩, ha⟩, fun ⟨⟨h, hl, hr⟩, ha⟩ =>
    ⟨h, ⟨hl, hr, fun t => ?_⟩, ha, fun t h₁ h₂ => ?_⟩⟩
  · obtain ⟨w₁, w₂⟩ := ha.weight
    rw [List.map_map, (total_typeAt 1 b).1, show total₂ ∘ typeAt 1 = fun a => a.totalWeight 2 from
      funext fun a : PureElement 2 k S => (total_typeAt 1 a).2] at w₁
    rw [List.map_map, (total_typeAt 1 b).2, show total₁ ∘ typeAt 1 = fun a => a.totalWeight 1 from
      funext fun a : PureElement 2 k S => (total_typeAt 1 a).1] at w₂
    by_cases h₁ : t = 1
    · subst h₁
      simpa [crossingShift, inputWeight] using w₁
    by_cases h₂ : t = 2
    · subst h₂
      simpa [crossingShift, inputWeight] using w₂
    · have : ∀ a : PureElement 2 k S, a.totalWeight t = 0 := fun a => (eq_zero_of_ne a h₁ h₂).2
      simp [crossingShift, inputWeight, h₁, h₂, (eq_zero_of_ne b h₁ h₂).2,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂, this]
  · have : ∀ a : PureElement 2 k S, t ∉ a.gens := fun a => (eq_zero_of_ne a h₁ h₂).1
    simp [(eq_zero_of_ne b h₁ h₂).1, this]

/-- The operations of the positive crossing are those of the source (p. 61, p. 66): `b ⊗ Y` is a
term of `D(X, a₁, …, aₗ)` if the idempotents match, the weights balance, there are generators `X₀`
and `Y₀` for two strands, of the same corners as `X` and `Y`, such that `t(b) ⊗ Y₀` appears in
`δ¹(X₀, t(a₁), …, t(aₗ))`, and the other exterior generators are carried over. -/
theorem coeff_positiveCrossing_op (X Y : CrossingState m k i) (as : List (PureElement m k S))
    (b : PureElement m k (S.image (Equiv.swap i (i + 1)))) :
    coeff ((positiveCrossing m k S i).op X as Y) b = 1 ↔
      (Composable X.upper as Y.upper ∧ b.left = X.lower ∧ b.right = Y.lower) ∧
        (∀ t, cornerWeight i X.corner t + (inputWeight as (Equiv.swap i (i + 1) t) : ℚ) / 2 =
          (b.totalWeight t : ℚ) / 2 + cornerWeight i Y.corner t) ∧
        (∃ (n : ℕ) (X₀ Y₀ : CrossingState 2 n 1) (as₀ : List (PureElement 2 n (pairPoints i S)))
            (b₀ : PureElement 2 n ((pairPoints i S).image (Equiv.swap 1 2))),
          X₀.corner = X.corner ∧ Y₀.corner = Y.corner ∧ as₀.map (typeAt 1) = as.map (typeAt i) ∧
            typeAt 1 b₀ = typeAt i b ∧
              coeff ((positiveCrossing 2 n (pairPoints i S) 1).op X₀ as₀ Y₀) b₀ = 1) ∧
        ∀ t, t ≠ i → t ≠ i + 1 →
          (as.map fun a => if t ∈ a.gens then 1 else 0).sum = if t ∈ b.gens then 1 else 0 := by
  rw [coeff_op_iff]
  simp only [coeff_positiveCrossing_two, weight_iff]
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨n, X₀, Y₀, as₀, hX, hY, has, h₀, hv⟩ := exists_local hc h
    obtain ⟨⟨hl, hr, hw⟩, ha, hg⟩ := h
    obtain ⟨b₀, h₁, h₂, h₃⟩ := exists_output hc h₀ hX hY has hl hr hv
    exact ⟨⟨hc, hl, hr⟩, hw, ⟨n, X₀, Y₀, as₀, b₀, hX, hY, has, h₃, ⟨h₀, h₁, h₂⟩,
      by rwa [hX, hY, has, h₃]⟩, hg⟩
  · rintro ⟨⟨hc, hl, hr⟩, hw, ⟨n, X₀, Y₀, as₀, b₀, hX, hY, has, hb, -, ha⟩, h⟩
    rw [hX, hY, has, hb] at ha
    exact ⟨hc, ⟨hl, hr, hw⟩, ha, h⟩

end BorderedKnot.SourceCrossing
