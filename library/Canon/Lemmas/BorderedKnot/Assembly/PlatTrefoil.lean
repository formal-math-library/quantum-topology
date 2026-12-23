/-
The complex of the trefoil drawn as a plat.
-/
import Canon.Lemmas.BorderedKnot.Assembly.Defined
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis
import Canon.Lemmas.BorderedKnot.MinimumFirstBimodule
import Canon.Lemmas.BorderedKnot.PureOption
import Canon.Lemmas.BorderedKnot.TerminalUV
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The trefoil as a plat

Two maxima, three positive crossings of the two middle strands, both of which run downwards, and
two minima.  The complex has the three Kauffman states as basis, in bidegrees `(0, 1)`, `(-1, 0)`
and `(-2, -1)`, and its differential takes the middle one to `V` times the last one and kills the
other two; over `F[v]` the coefficient is `v ^ 2`.

The coefficient comes from one sequence of operations: no other one contributes, as the
grading on the arcs of the type D structure above the minimum leaves no weight for a path of the
operation graph of the minimum.

## Main results

* `BorderedKnot.PlatTrefoil.gradings`: the basis and its bidegrees.
* `BorderedKnot.PlatTrefoil.differential_values`: the differential.
* `BorderedKnot.PlatTrefoil.complex_values`: the same for the complex of the diagram.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations Diagram SliceState

set_option maxSynthPendingDepth 3

namespace DAOperations

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- When only operations with one input lead from one outer generator to another, an operation
without input of the product feeds them the operation of the inner bimodule. -/
theorem box_op_nil_of_single (p q : (X.box Y).Gen)
    (h : ∀ l, l.length ≠ 1 → X.op p.1.1 l q.1.1 = 0) :
    (X.box Y).op p [] q = extend (fun a => X.op p.1.1 [a] q.1.1) (Y.op p.1.2 [] q.1.2) := by
  classical
  let F : PureElement m₂ k₂ S₂ →₀ ZMod 2 := Y.op p.1.2 [] q.1.2
  let T : PureElement m₂ k₂ S₂ → List Y.Step := fun a => [([], a, q.1.2)]
  have hsupp : Function.support (boxTerm X Y p.1 [] q.1) ⊆ ↑(F.support.image T) := by
    intro steps hne
    simp only [Function.mem_support, boxTerm, ne_eq, ite_eq_right_iff, not_forall] at hne
    obtain ⟨hfl, hne⟩ := hne
    have hlen : (steps.map fun s => s.2.1).length = 1 := by_contra fun hl => hne (by
      rw [h _ hl, smul_zero])
    rw [List.length_map] at hlen
    obtain ⟨⟨u, a, z⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
    obtain rfl : u = [] := by simpa using hfl
    have hc : Y.pathCoeff p.1.2 [([], a, z)] q.1.2 ≠ 0 := fun e => hne (by erw [e, zero_smul])
    simp only [pathCoeff, mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, not_forall] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finsupp.mem_support_iff.2 hc, rfl⟩)
  rw [box_op_eq_finsum X p [] q ((Finset.finite_toSet _).subset hsupp),
    finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image fun a _ b _ e => by simpa [T] using e]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans
    (Finsupp.linearCombination_apply (R := SliceField) (v := fun a => X.op p.1.1 [a] q.1.1) F).symm
  simp [T, F, boxTerm, pathCoeff, coeff]

/-- When only the operation without input leads from one outer generator to another over the same
inner generator, it is that of the product. -/
theorem box_op_nil_of_nil (p q : (X.box Y).Gen) (hpq : p.1.2 = q.1.2)
    (h : ∀ l, l ≠ [] → X.op p.1.1 l q.1.1 = 0) :
    (X.box Y).op p [] q = X.op p.1.1 [] q.1.1 := by
  classical
  refine (box_op_eq_boxTerm X [] fun steps hne => ?_).trans ?_
  rotate_left
  · simp [boxTerm, pathCoeff, hpq]
  · rw [boxTerm]
    split_ifs
    · rw [h _ (by simpa using hne), smul_zero]
    · rfl

end DAOperations

namespace PlatTrefoil

/-- The diagram. -/
def diagram : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .id, .max], [.id, .crossPos, .id], [.id, .crossPos, .id], [.id, .crossPos, .id],
      [.min, .id, .id], [.min]],
    [[], [true, false], [true, false, false, true], [true, false, false, true],
      [true, false, false, true], [true, false, false, true], [false, true], []],
    by decide, by decide, by decide⟩

/-! ### The products down to the minimum -/

/-- The upward points below the second maximum. -/
abbrev points₀ : Finset ℕ := maximumPoints 3 false (maximumPoints 1 true ∅)

/-- The upward points below the first crossing. -/
abbrev points₁ : Finset ℕ := points₀.image (Equiv.swap 2 (2 + 1))

/-- The upward points below the second crossing. -/
abbrev points₂ : Finset ℕ := points₁.image (Equiv.swap 2 (2 + 1))

/-- The upward points below the third crossing. -/
abbrev points₃ : Finset ℕ := points₂.image (Equiv.swap 2 (2 + 1))

/-- The product of the two maxima. -/
noncomputable abbrev caps : DAOperations 4 2 points₀ 0 0 ∅ :=
  (maximum 2 1 (maximumPoints 1 true ∅) 3 false).box
    ((maximum 0 0 ∅ 1 true).box DAOperations.empty)

/-- The product down to the first crossing. -/
noncomputable abbrev level₁ : DAOperations 4 2 points₁ 0 0 ∅ :=
  (positiveCrossing 4 2 points₀ 2).box caps

/-- The product down to the second crossing. -/
noncomputable abbrev level₂ : DAOperations 4 2 points₂ 0 0 ∅ :=
  (positiveCrossing 4 2 points₁ 2).box level₁

/-- The product down to the third crossing. -/
noncomputable abbrev level₃ : DAOperations 4 2 points₃ 0 0 ∅ :=
  (positiveCrossing 4 2 points₂ 2).box level₂

/-- The product down to the first minimum. -/
noncomputable abbrev level₄ : DAOperations 2 1 (minimumPoints 1 points₃) 0 0 ∅ :=
  (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).box level₃

theorem addRow_crossing (A : PartialProduct) :
    A.addRow [.id, .crossPos, .id] [true, false, false, true] =
      A.addPositive 2 :=
  rfl

theorem addRow_outer (A : PartialProduct) :
    A.addRow [.max] [true, false] =
      A.addMaximum 1 true :=
  rfl

theorem addRow_inner (A : PartialProduct) :
    A.addRow [.id, .id, .max] [true, false, false, true] =
      A.addMaximum 3 false :=
  rfl

theorem addRow_cup (A : PartialProduct) :
    A.addRow [.min, .id, .id] [false, true] =
      A.addMinimum 1 :=
  rfl

/-- The corners chosen, from the top. -/
def corners (g : level₄.Gen) : List Corner :=
  [g.1.2.1.2.1.2.1.1.corner, g.1.2.1.2.1.1.corner, g.1.2.1.1.corner]

/-- The product of the rows above the last one. -/
theorem exists_partialProduct_eq :
    ∃ P hl ht,
      diagram.partialProduct = ⟨2, 1, minimumPoints 1 points₃, level₄, corners, P, hl, ht⟩ := by
  simp only [MarkedSlicedDiagram.partialProduct, diagram, List.dropLast, List.zip, List.zipWith,
    List.tail, List.foldl, addRow_crossing, addRow_outer, addRow_inner, addRow_cup,
    PartialProduct.start, PartialProduct.addPositive, PartialProduct.addMaximum,
    PartialProduct.addMinimum, PartialProduct.addTurn, PartialProduct.addCrossing]
  refine ⟨_, fun _ _ => rfl, ?_, rfl⟩
  exact .min 1 (.crossPos 2 (.crossPos 2 (.crossPos 2 (.max 3 false (.max 1 true .empty)))))

/-- The orientation above the marked minimum. -/
theorem upward_eq : minimumPoints 1 points₃ = {1} ∨ minimumPoints 1 points₃ = {2} := by
  decide

/-- The product closed up by the terminal module. -/
noncomputable abbrev closed : BigradedVComplex (1 / 2) := closeUp upward_eq level₄

/-- The complex closes up that product. -/
theorem complex_eq : diagram.complex = closed.restrictToSquare := by
  obtain ⟨P, hl, ht, h⟩ := exists_partialProduct_eq
  rw [MarkedSlicedDiagram.complex, MarkedSlicedDiagram.vComplex, h,
    PartialProduct.close_eq upward_eq]

/-- The basis elements are Kauffman states, each once, with their gradings. -/
theorem closeUp_spec :
    Function.Injective (fun g : closed.Gen => corners g.1.2) ∧
      ∀ g : closed.Gen, closed.maslov g = diagram.stateMaslov (corners g.1.2) ∧
          closed.alexander g = diagram.stateAlexander (corners g.1.2) := by
  obtain ⟨P, hl, ht, hP⟩ := exists_partialProduct_eq
  have h := diagram.stateOfGen_spec
  unfold MarkedSlicedDiagram.complex MarkedSlicedDiagram.vComplex
    MarkedSlicedDiagram.stateOfGen at h
  rw [hP, PartialProduct.close_eq upward_eq] at h
  exact ⟨Set.injOn_univ.1 h.1.injOn, h.2⟩

/-- The pairing of the points above the minimum by the strands. -/
def pairing : ℕ → ℕ :=
  crossingPairing 2 (crossingPairing 2 (crossingPairing 2
    (maximumPairing 3 (maximumPairing 1 id))))

theorem level₃_laws : level₃.IsDABimodule ∧ level₃.IsGradedBy (Sum.map pairing id) := by
  have h0 := start_laws (Sum.map id id)
  have h1 := maximum_box (m := 0) (c := 1) (A := DAOperations.empty) (f := id)
    (Finset.empty_subset _) le_rfl le_rfl true h0.1 h0.2
  have h2 := maximum_box (c := 3) (show maximumPoints 1 true ∅ ⊆ Finset.Icc 1 2 by decide)
    (by decide) (by decide) false h1.2.1 h1.2.2
  have h3 := positiveCrossing_box (i := 2) (by decide) (by decide) positiveCrossing_isDABimodule
    h2.2.1 h2.2.2
  have h4 := positiveCrossing_box (i := 2) (by decide) (by decide) positiveCrossing_isDABimodule
    h3.2.1 h3.2.2
  exact (positiveCrossing_box (i := 2) (by decide) (by decide) positiveCrossing_isDABimodule
    h4.2.1 h4.2.2).2

theorem minimum_laws₁ :
    (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).IsDABimodule ∧
      IsFlatMinimum 1 (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃) :=
  ⟨minimum_isDABimodule (fun _ _ _ _ => positiveCrossing_isDABimodule) le_rfl (by decide)
      (by decide) (by decide),
    minimum_flat (fun _ _ _ _ => positiveCrossing_isDABimodule) le_rfl (by decide)
      (by decide) (by decide)⟩

theorem level₄_isDABimodule : level₄.IsDABimodule :=
  (minimum_box (fun _ _ _ _ => positiveCrossing_isDABimodule) (by decide) le_rfl (by decide)
    (by decide) level₃_laws.1 level₃_laws.2 (by decide)).2.1

/-! ### The basis -/

/-- The state `{1, 3}`. -/
def state₁₃ : IdemState 4 2 := ⟨{1, 3}, by decide⟩

/-- The state `{2, 3}`. -/
def state₂₃ : IdemState 4 2 := ⟨{2, 3}, by decide⟩

/-- The corner north at the state `{2, 3}`. -/
def north : CrossingState 4 2 2 :=
  ⟨(.north, state₂₃), by decide, by simp +decide [Corner.Fits]⟩

/-- The corner south at the state `{1, 3}`. -/
def south : CrossingState 4 2 2 :=
  ⟨(.south, state₁₃), by decide, by simp +decide [Corner.Fits]⟩

/-- The corner west at the state `{1, 3}`. -/
def west : CrossingState 4 2 2 :=
  ⟨(.west, state₁₃), by decide, by simp +decide [Corner.Fits]⟩

/-- The generator of the maxima. -/
noncomputable def top : caps.Gen :=
  ⟨(⟨state₁₃, ⟨by decide, by decide⟩, by decide, by decide⟩,
      ⟨(⟨⟨{1}, by decide⟩, ⟨le_rfl, le_rfl⟩, by decide, by decide⟩, ⟨∅, by decide⟩),
        Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- Above the minimum: south, west, north. -/
noncomputable def upperMiddle : level₃.Gen :=
  ⟨(north, ⟨(west, ⟨(south, top), rfl⟩), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- Above the minimum: south, south, west. -/
noncomputable def upperBottom : level₃.Gen :=
  ⟨(west, ⟨(south, ⟨(south, top), rfl⟩), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- Above the minimum: west, north, north. -/
noncomputable def upperTop : level₃.Gen :=
  ⟨(north, ⟨(north, ⟨(west, top), rfl⟩), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- The generator of the minimum. -/
noncomputable def cup : (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).Gen :=
  ⟨state₂₃, by simp +decide [IsPreferred]⟩

/-- The generator of the terminal module. -/
noncomputable def marked : (terminalModule (minimumPoints 1 points₃) upward_eq).Gen :=
  ⟨⟨{1}, by decide⟩, .inl rfl⟩

/-- The basis element west, north, north. -/
noncomputable def genTop : closed.Gen :=
  ⟨(marked, ⟨(cup, upperTop), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- The basis element south, west, north. -/
noncomputable def genMiddle : closed.Gen :=
  ⟨(marked, ⟨(cup, upperMiddle), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

/-- The basis element south, south, west. -/
noncomputable def genBottom : closed.Gen :=
  ⟨(marked, ⟨(cup, upperBottom), Subtype.ext (by decide)⟩), Subtype.ext (by decide)⟩

theorem maxima_state :
    ∀ y : IdemState 4 2, 3 ∈ y.1 → ¬ (3 - 1 ∈ y.1 ∧ 3 + 1 ∈ y.1) →
      (y.1.erase 3).image (mergeInterval 3) = {1} → y.1 = {1, 3} := by
  decide +kernel

/-- The chains of three corners from the state below the maxima to a preferred one. -/
theorem corner_chains (q₁ q₂ q₃ : Corner) (h₁ : q₁.Fits 2 {1, 3})
    (h₂ : q₂.Fits 2 (q₁.lowerState 2 {1, 3}))
    (h₃ : q₃.Fits 2 (q₂.lowerState 2 (q₁.lowerState 2 {1, 3})))
    (h₄ : IsPreferred 4 1 (q₃.lowerState 2 (q₂.lowerState 2 (q₁.lowerState 2 {1, 3})))) :
    [q₁, q₂, q₃] ∈ [[Corner.west, .north, .north], [.south, .west, .north],
      [.south, .south, .west]] := by
  cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp +decide [Corner.Fits, IsPreferred] at h₁ h₂ h₃ h₄ ⊢

/-- The three basis elements are all. -/
theorem gen_cases (g : closed.Gen) :
    g = genTop ∨ g = genMiddle ∨ g = genBottom := by
  have hinj := closeUp_spec.1
  have key : [g.1.2.1.2.1.2.1.2.1.1.corner, g.1.2.1.2.1.2.1.1.corner, g.1.2.1.2.1.1.corner] ∈
      [[Corner.west, .north, .north], [.south, .west, .north], [.south, .south, .west]] := by
    obtain ⟨⟨t, ⟨⟨z, ⟨⟨c₃, ⟨⟨c₂, ⟨⟨c₁, ⟨⟨y, ⟨⟨y₁, u⟩, hu⟩⟩, hy⟩⟩, h₁⟩⟩, h₂⟩⟩, h₃⟩⟩, h₄⟩⟩,
      -⟩ := g
    have e₁ : y₁.1.1 = {1} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 y₁.1.card
      have := y₁.2.2.1
      rw [ha, Finset.mem_singleton] at this
      rw [ha, ← this]
    have ey : y.1.1 = {1, 3} := maxima_state y.1 y.2.2.1 y.2.2.2
      ((congrArg (fun s : IdemState 2 1 => s.1) hy).trans e₁)
    have g₁ : c₁.upper.1 = {1, 3} := (congrArg (fun s : IdemState 4 2 => s.1) h₁).trans ey
    have g₂ : c₂.upper.1 = c₁.corner.lowerState 2 {1, 3} :=
      (congrArg (fun s : IdemState 4 2 => s.1) h₂).trans (g₁ ▸ rfl)
    have g₃ : c₃.upper.1 = c₂.corner.lowerState 2 (c₁.corner.lowerState 2 {1, 3}) :=
      (congrArg (fun s : IdemState 4 2 => s.1) h₃).trans (g₂ ▸ rfl)
    have g₄ : z.1.1 = c₃.corner.lowerState 2
        (c₂.corner.lowerState 2 (c₁.corner.lowerState 2 {1, 3})) :=
      (congrArg (fun s : IdemState 4 2 => s.1) h₄).trans (g₃ ▸ rfl)
    exact corner_chains _ _ _ (g₁ ▸ c₁.2.2) (g₂ ▸ c₂.2.2) (g₃ ▸ c₃.2.2) (g₄ ▸ z.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at key
  rcases key with h | h | h
  · exact .inl (@hinj g genTop h)
  · exact .inr (.inl (@hinj g genMiddle h))
  · exact .inr (.inr (@hinj g genBottom h))

/-- The bidegrees. -/
theorem gradings :
    (closed.maslov genTop = 0 ∧ closed.maslov genMiddle = -1 ∧
        closed.maslov genBottom = -2) ∧
      closed.alexander genTop = 1 ∧ closed.alexander genMiddle = 0 ∧
        closed.alexander genBottom = -1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The local gradings at crossings of two downward strands add up to those bidegrees. -/
theorem state_gradings :
    (diagram.stateMaslov [.west, .north, .north] = 0 ∧
        diagram.stateAlexander [.west, .north, .north] = 1) ∧
      (diagram.stateMaslov [.south, .west, .north] = -1 ∧
        diagram.stateAlexander [.south, .west, .north] = 0) ∧
      diagram.stateMaslov [.south, .south, .west] = -2 ∧
        diagram.stateAlexander [.south, .south, .west] = -1 := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := gradings
  have h := closeUp_spec.2
  exact ⟨⟨(h genTop).1.symm.trans a, (h genTop).2.symm.trans d⟩,
    ⟨(h genMiddle).1.symm.trans b, (h genMiddle).2.symm.trans e⟩,
    (h genBottom).1.symm.trans c, (h genBottom).2.symm.trans f⟩

/-! ### The operation above the minimum -/

/-- An element over four points is allowed when it is so below the fifth point. -/
theorem isAllowed_of_four {T : Finset ℕ} {x y : IdemState 4 2} {W : ℕ → ℕ}
    (hW : ∀ t, t = 0 ∨ 4 < t → W t = 0)
    (h : ∀ t < 5, |countFrom x.1 t - countFrom y.1 t| ≤ W t ∧
      ((W t : ℤ) - (countFrom x.1 t - countFrom y.1 t)) % 2 = 0 ∧
      countFrom x.1 (t + 1) ≤ countFrom y.1 t ∧ countFrom y.1 (t + 1) ≤ countFrom x.1 t)
    (hv : ∀ j ∈ Finset.range 5, ∀ i ∈ Finset.range j, i ∉ x.1 ∩ y.1 → j ∉ x.1 ∩ y.1 →
      ∃ t ∈ Finset.range 5, i < t ∧ t ≤ j ∧ ¬ (countFrom x.1 t = countFrom y.1 t ∧ 2 ≤ W t)) :
    PureElement.IsAllowed 4 T x.1 y.1 W ∅ := by
  have z : ∀ (u : IdemState 4 2) (t : ℕ), 4 < t → countFrom u.1 t = 0 := fun u t h =>
    SliceState.countFrom_of_bound u.le h
  refine ⟨fun t => ?_, fun t => ?_, hW, Finset.empty_subset _, ?_⟩
  · rcases lt_or_ge t 5 with ht | ht
    · exact (h t ht).1
    · simp [z x t (by omega), z y t (by omega)]
  · rcases lt_or_ge t 5 with ht | ht
    · exact Int.even_iff.2 (h t ht).2.1
    · simp [z x t (by omega), z y t (by omega), hW t (Or.inr (by omega))]
  · rintro (hc | ⟨i, j, hij, hj, hi', hj', hall⟩)
    · refine hc fun a => ?_
      rcases lt_or_ge a 5 with ha | ha
      · exact (h a ha).2.2
      · simp [z x a (by omega), z y a (by omega), z x (a + 1) (by omega), z y (a + 1) (by omega)]
    · obtain ⟨t, -, h1, h2, h3⟩ :=
        hv j (Finset.mem_range.2 (by omega)) i (Finset.mem_range.2 hij) hi' hj'
      exact h3 (hall t h1 h2)

/-- `L_2`, from `{2, 3}` to `{1, 3}`. -/
def step : PureElement 4 2 points₂ where
  left := state₂₃
  right := state₁₃
  weight t := if t = 2 then 1 else 0
  gens := ∅
  min_le := (isAllowed_of_four (T := points₂) (fun t ht => if_neg (by omega)) (by decide)
    (by decide)).1
  parity := (isAllowed_of_four (T := points₂) (fun t ht => if_neg (by omega)) (by decide)
    (by decide)).2.1
  support t ht := if_neg (by omega)
  gens_subset := Finset.empty_subset _
  not_vanishes := (isAllowed_of_four (T := points₂) (W := fun t => if t = 2 then 1 else 0)
    (fun t ht => if_neg (by omega)) (by decide) (by decide)).2.2.2.2

/-- `U_3` at `{2, 3}`. -/
def loop : PureElement 4 2 points₃ where
  left := state₂₃
  right := state₂₃
  weight t := if t = 3 then 2 else 0
  gens := ∅
  min_le := (isAllowed_of_four (T := points₃) (fun t ht => if_neg (by omega)) (by decide)
    (by decide)).1
  parity := (isAllowed_of_four (T := points₃) (fun t ht => if_neg (by omega)) (by decide)
    (by decide)).2.1
  support t ht := if_neg (by omega)
  gens_subset := Finset.empty_subset _
  not_vanishes := (isAllowed_of_four (T := points₃) (W := fun t => if t = 3 then 2 else 0)
    (fun t ht => if_neg (by omega)) (by decide) (by decide)).2.2.2.2

/-- The second crossing takes west to south with coefficient `L_2`. -/
theorem crossing₂_op :
    (positiveCrossing 4 2 points₁ 2).op west [] south = basisElem step := by
  refine (if_pos (show Composable west.upper [] south.upper from rfl)).trans
    ((if_pos ⟨.inl rfl, rfl⟩).trans ?_)
  refine (pureOf_eq _ _ _ step.weight _ fun t => ?_).trans ?_
  · by_cases h2 : t = 2
    · subst h2; decide +kernel
    · by_cases h3 : t = 2 + 1
      · subst h3; decide +kernel
      · simp [step, h2, h3]
  · rw [show west.lower = step.left from Subtype.ext (by decide +kernel),
      show (∅ \ ∅ : Finset ℕ).image (Equiv.swap 2 (2 + 1)) = step.gens from rfl]
    exact congrArg ofOption (PureElement.ofData_self step)

theorem crossing₂_long (l : List (PureElement 4 2 points₁)) (hl : l ≠ []) :
    (positiveCrossing 4 2 points₁ 2).op west l south = 0 := by
  match l with
  | [] => exact absurd rfl hl
  | [a] =>
    simp [positiveCrossing, crossingOne, crossingMoves, west, south, CrossingState.corner]
  | [a, b] =>
    simp [positiveCrossing, crossingTwo, west, south, CrossingState.corner]
  | _ :: _ :: _ :: _ => simp [positiveCrossing]

/-- The third crossing turns `L_2` into `U_3` between north and west. -/
theorem crossing₃_op :
    (positiveCrossing 4 2 points₂ 2).op north [step] west = basisElem loop := by
  classical
  show (if Composable north.upper [step] west.upper then crossingOne 2 north step west else 0) = _
  rw [if_pos (show Composable north.upper [step] west.upper from
    ⟨(rfl : step.left = north.upper), (rfl : step.right = west.upper)⟩)]
  unfold crossingOne
  rw [if_neg (show north.corner ≠ .south by decide +kernel),
    if_pos (show crossingMoves _ _ north.corner west.corner from trivial)]
  refine (pureOf_eq _ _ _ loop.weight _ fun t => ?_).trans ?_
  · by_cases h2 : t = 2
    · subst h2; decide +kernel
    · by_cases h3 : t = 2 + 1
      · subst h3; decide +kernel
      · simp [step, loop, PureElement.totalWeight, Equiv.swap_apply_def, h2, h3]
  · rw [show west.lower = loop.right from Subtype.ext (by decide +kernel),
      show north.lower = loop.left from Subtype.ext (by decide +kernel),
      show (step.gens \ ∅).image (Equiv.swap 2 (2 + 1)) = loop.gens from rfl]
    exact congrArg ofOption (PureElement.ofData_self loop)

theorem crossing₃_long (l : List (PureElement 4 2 points₂)) (hl : l.length ≠ 1) :
    (positiveCrossing 4 2 points₂ 2).op north l west = 0 := by
  match l with
  | [] => simp [positiveCrossing, west, north, CrossingState.corner]
  | [a] => simp at hl
  | [a, b] => simp [positiveCrossing, crossingTwo, west, north, CrossingState.corner]
  | _ :: _ :: _ :: _ => simp [positiveCrossing]

/-- Above the minimum `U_3` leads from south, west, north to south, south, west. -/
theorem level₃_op : level₃.op upperMiddle [] upperBottom = basisElem loop := by
  rw [box_op_nil_of_single upperMiddle upperBottom crossing₃_long]
  show extend _ (level₂.op upperMiddle.1.2 [] upperBottom.1.2) = _
  rw [box_op_nil_of_nil upperMiddle.1.2 upperBottom.1.2 rfl crossing₂_long]
  exact (congrArg _ crossing₂_op).trans ((extend_basisElem _ _).trans crossing₃_op)

/-! ### Below the minimum -/

/-- `U_1` below the minimum. -/
noncomputable def out : SliceAlgebra 2 1 (minimumPoints 1 points₃) :=
  (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).op cup [loop] cup

theorem out_eq : ∃ u : PureElement 2 1 (minimumPoints 1 points₃),
    out = basisElem u ∧ u.left.1 = {1} ∧ u.right.1 = {1} ∧ u.gens = ∅ ∧ u.weight 1 = 2 ∧
      u.weight 2 = 0 := by
  let W : ℕ → ℕ := fun t => if t = 1 then 2 else 0
  let o : IdemState 2 1 := ⟨{1}, by decide⟩
  have hv : ¬ Vanishes 2 o.1 o.1 W := by
    rintro (hc | ⟨i, j, hij, hj, hi', hj', hall⟩)
    · refine hc fun a => ⟨?_, ?_⟩ <;>
        exact Int.ofNat_le.2 (Finset.card_le_card fun b hb => by
          simp only [Finset.mem_filter] at hb ⊢
          exact ⟨hb.1, by omega⟩)
    · have hi1 : i ≠ 1 := fun e => hi' (by subst e; decide)
      have hj1 : j ≠ 1 := fun e => hj' (by subst e; decide)
      exact absurd (hall 2 (by omega) (by omega)).2 (by decide)
  let u : PureElement 2 1 (minimumPoints 1 points₃) :=
    ⟨o, o, W, ∅, fun t => by simp, fun t => by
      rw [Int.even_iff]
      simp only [W]
      split_ifs <;> simp,
      fun t ht => if_neg (by omega), Finset.empty_subset _, hv⟩
  refine ⟨u, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have hb : belowMinimum cup.1 cup.2 = o := Subtype.ext (by decide)
  refine (if_pos ?_).trans ?_
  · refine ⟨⟨rfl, rfl⟩, List.pairwise_singleton _ _, .inl ⟨loop, rfl, rfl, rfl, rfl, ?_⟩⟩
    exact Finset.notMem_empty _
  rw [hb]
  refine (pureOf_eq _ _ _ u.weight _ fun t => ?_).trans
    ((congrArg₂ (fun J W => ofOption (PureElement.ofData o o W J)) ?_ rfl).trans
      (congrArg ofOption (PureElement.ofData_self u)))
  · rcases t with _ | _ | t <;> simp [u, W, loop, inputWeight, PureElement.totalWeight]
  · simp [loop]
    rfl

open Classical in
/-- Only the sequence with `U_3` reaches south, south, west below the minimum. -/
theorem level₄_op :
    level₄.op genMiddle.1.2 [] genBottom.1.2 = out := by
  obtain ⟨hD, hA⟩ := level₃_laws
  obtain ⟨hm, γ, -, -, hγ⟩ := exists_pairing_grading hA
  have href : level₃.pathCoeff upperMiddle [([], loop, upperBottom)] upperBottom = 1 := by
    simp [pathCoeff, level₃_op, coeff, basisElem]
  refine (box_op_eq_boxTerm _ [([], loop, upperBottom)]
    fun steps hne => by_contra fun h => hne ?_).trans ?_
  rotate_left
  · simp only [boxTerm, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, if_true, out]
    erw [href, one_smul]
    rfl
  simp only [boxTerm, ite_eq_right_iff, not_forall] at h
  obtain ⟨hfl, h⟩ := h
  have hc : level₃.pathCoeff upperMiddle steps upperBottom ≠ 0 := fun e => h (by
    erw [e, zero_smul])
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero
    (show (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).op cup
      (level₃.outputsOf steps) cup ≠ 0 from fun e => h (by erw [e, smul_zero]))
  have hmas : b.maslov = 0 := by
    have h1 := minimum_laws₁.1.maslov_op _ _ _ b hb
    have h2 := path_maslov hD steps _ _ hc
    rw [hfl] at h2
    have h3 : level₃.maslov upperMiddle = -1 := by decide +kernel
    have h4 : level₃.maslov upperBottom = -2 := by decide +kernel
    rw [h3, h4] at h2
    have h5 : (reducedMinimumOver 4 2 (minimumPoints 1 points₃) 1 points₃).maslov cup = 0 := rfl
    rw [h5] at h1
    simp only [List.map_nil, List.sum_nil, List.length_nil] at h2
    omega
  obtain ⟨hflat, hthrough⟩ := minimum_laws₁.2 _ _ _ b hb
  have hb2 : b.totalWeight 2 = 0 := by
    have hS : minimumPoints 1 points₃ ∩ Finset.Icc 1 2 = {2} := by decide
    have hg : b.gens ⊆ {2} := hS ▸ b.gens_subset
    rw [PureElement.maslov, hS, Finset.sum_singleton] at hmas
    rcases Finset.subset_singleton_iff.1 hg with e | e <;>
      simp [PureElement.totalWeight, e] at hmas ⊢ <;> omega
  have hw4 : inputWeight (level₃.outputsOf steps) 4 = 0 := by
    have := hthrough 2 (by decide)
    rw [show shiftUp 1 2 = 4 from rfl, hb2] at this
    exact this.symm
  have b1 : γ upperMiddle 1 = γ upperBottom 1 +
      (-(inputWeight (level₃.outputsOf steps) 1 : ℚ) +
        inputWeight (level₃.outputsOf steps) 3) / 2 := by
    rw [hγ steps _ _ hc 1 (by decide), show pairing 1 = 3 by decide,
      if_pos (show 1 ∈ points₃ by decide), if_neg (show 3 ∉ points₃ by decide)]
    ring
  have b2 : γ upperMiddle 2 = γ upperBottom 2 + ((inputWeight (level₃.outputsOf steps) 2 : ℚ) -
      inputWeight (level₃.outputsOf steps) 4) / 2 := by
    rw [hγ steps _ _ hc 2 (by decide), show pairing 2 = 4 by decide,
      if_neg (show 2 ∉ points₃ by decide), if_pos (show 4 ∈ points₃ by decide)]
    ring
  have r1 : γ upperMiddle 1 = γ upperBottom 1 + 1 := by
    rw [hγ [([], loop, upperBottom)] _ _ (by rw [href]; decide) 1 (by decide),
      show pairing 1 = 3 by decide, if_pos (show 1 ∈ points₃ by decide),
      if_neg (show 3 ∉ points₃ by decide)]
    simp [outputsOf, inputWeight, loop, PureElement.totalWeight]
  have r2 : γ upperMiddle 2 = γ upperBottom 2 := by
    rw [hγ [([], loop, upperBottom)] _ _ (by rw [href]; decide) 2 (by decide),
      show pairing 2 = 4 by decide]
    simp [outputsOf, inputWeight, loop, PureElement.totalWeight]
  rw [hw4, r2] at b2
  have hw2 : inputWeight (level₃.outputsOf steps) 2 = 0 := by
    have : (inputWeight (level₃.outputsOf steps) 2 : ℚ) = 0 := by push_cast at b2; linarith
    exact_mod_cast this
  have hw1 : inputWeight (level₃.outputsOf steps) 1 = 0 := hflat.trans hw2
  rw [hw1, r1] at b1
  have hw3 : inputWeight (level₃.outputsOf steps) 3 = 2 := by
    have : (inputWeight (level₃.outputsOf steps) 3 : ℚ) = 2 := by push_cast at b1; linarith
    exact_mod_cast this
  have hzero : ∀ a ∈ level₃.outputsOf steps, ∀ t, t = 1 ∨ t = 2 ∨ t = 4 →
      a.totalWeight t = 0 := by
    intro a ha t ht
    have h0 : inputWeight (level₃.outputsOf steps) t = 0 := by
      rcases ht with rfl | rfl | rfl <;> assumption
    exact List.sum_eq_zero_iff.1 h0 _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  obtain ⟨a₀, l₀, hl, hfit, hlast, hsp, -⟩ :=
      MinimumQuotient.firstMinimum_coeff (x := cup) (y := cup) hb
  obtain ⟨w, ⟨⟨a, ha, -, -, -, -⟩, -⟩ | hp⟩ := hsp
  swap
  · exfalso
    have hw : ∀ v : MinimumVertex, v.IsBoundary →
        MinimumVertex.edgeOf (decide (2 ∈ points₃)) a₀ v = none := by
      have h1 := hzero a₀ (hl ▸ List.mem_cons_self) 1 (.inl rfl)
      have h2 := hzero a₀ (hl ▸ List.mem_cons_self) 2 (.inr (.inl rfl))
      simp only [PureElement.totalWeight, Nat.add_eq_zero_iff, ite_eq_right_iff,
        OfNat.ofNat_ne_zero, imp_false] at h1 h2
      intro v hv
      cases v <;> simp [MinimumVertex.IsBoundary] at hv <;>
        simp [MinimumVertex.edgeOf, MinimumVertex.edge, h1.1, h1.2, h2.1, h2.2]
    have hu : (MinimumVertex.ofState (decide (2 ∈ points₃)) cup.1.1).IsBoundary := by
      unfold MinimumVertex.ofState
      split_ifs <;> trivial
    rw [hl] at hp
    cases l₀ with
    | nil => exact absurd ((hw _ hu).symm.trans hp.1) (by simp)
    | cons a' l' =>
      obtain ⟨v, hv, -⟩ := hp
      exact absurd ((hw _ hu).symm.trans hv) (by simp)
  rw [hl, List.cons.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  have hmem : a₀ ∈ level₃.outputsOf steps := hl ▸ List.mem_cons_self
  have hg : a₀.gens = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    have := hzero a₀ hmem t (by
      have h14 : points₃ ∩ Finset.Icc 1 4 = {1, 4} := by decide
      have := h14 ▸ a₀.gens_subset ht
      simp at this
      rcases this with e | e <;> simp [e])
    simp [PureElement.totalWeight, ht] at this
  have h3 : a₀.weight 3 = 2 := by
    rw [hl] at hw3
    simpa [inputWeight, PureElement.totalWeight, hg] using hw3
  have ha₀ : a₀ = loop := by
    ext1
    · exact hfit.1.1
    · exact (hfit.1.2 : a₀.right = MinimumQuotient.lastRight a₀ []).trans
        (show MinimumQuotient.lastRight a₀ [] = state₂₃ from
          hlast.symm)
    · funext t
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 4 < t by omega) with
        e | e | e | e | e | e
      · rw [a₀.support t (.inl e), loop.support t (.inl e)]
      rotate_right
      · rw [a₀.support t (.inr e), loop.support t (.inr e)]
      all_goals subst e
      · simpa [PureElement.totalWeight, hg, loop] using hzero a₀ hmem 1 (.inl rfl)
      · simpa [PureElement.totalWeight, hg, loop] using hzero a₀ hmem 2 (.inr (.inl rfl))
      · simpa [loop] using h3
      · simpa [PureElement.totalWeight, hg, loop] using hzero a₀ hmem 4 (.inr (.inr rfl))
    · exact hg
  match steps with
  | [] => simp [outputsOf] at hl
  | _ :: _ :: _ => simp [outputsOf] at hl
  | [(v, a', z)] =>
    simp only [outputsOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
    obtain rfl : v = [] := by simpa using hfl
    simp only [pathCoeff, mul_ite, mul_one, mul_zero, ne_eq, ite_eq_right_iff, not_forall] at hc
    obtain ⟨rfl, -⟩ := hc
    rw [hl, ha₀]

/-! ### The differential -/

/-- The closed up product is a complex. -/
theorem closed_isComplex : closed.IsComplex :=
  closeUp_isComplex upward_eq level₄ level₄_isDABimodule

/-- An entry that is not zero lowers the Maslov grading by one. -/
theorem coefficient_eq_zero {p q : closed.Gen} (h : closed.maslov q ≠ closed.maslov p - 1) :
    closed.coefficient p q = 0 :=
  Polynomial.ext fun n => by_contra fun hn =>
    h (closed_isComplex.2 p q n (by simpa using hn)).1

/-- The entry from the middle to the bottom is `v ^ 2`. -/
theorem coefficient_middle_bottom :
    closed.coefficient genMiddle genBottom = Polynomial.X ^ 2 := by
  classical
  obtain ⟨u, hu, hl, hr, hg, h1, h2⟩ := out_eq
  change (terminalModule _ upward_eq).actOn genMiddle.1.1
    (level₄.op genMiddle.1.2 [] genBottom.1.2) genBottom.1.1 = _
  rw [level₄_op, hu, DifferentialModule.actOn_basisElem]
  have h2S : 2 ∈ minimumPoints 1 points₃ := by decide
  change terminalAct _ genMiddle.1.1 u genBottom.1.1 = _
  rw [terminalAct, dif_pos ⟨Subtype.ext hl, Or.inl hr, hg,
      by rw [terminalUp, if_pos h2S]; exact h2⟩,
    show (⟨u.right, Or.inl hr⟩ : {x : IdemState 2 1 //
        IsTerminalState (minimumPoints 1 points₃) x}) = genBottom.1.1 from
      Subtype.ext (Subtype.ext hr),
    Finsupp.single_eq_same, terminalDown, if_pos h2S, h1]

open Classical in
/-- The only basis element with an arrow is the middle one, and its image is `v ^ 2` times the
bottom one. -/
theorem differential_values :
    (∀ q, closed.coefficient genTop q = 0) ∧
      (∀ q, closed.coefficient genMiddle q = if q = genBottom then Polynomial.X ^ 2 else 0) ∧
      ∀ q, closed.coefficient genBottom q = 0 := by
  classical
  obtain ⟨⟨ma, mb, mc⟩, -⟩ := gradings
  have hB : ∀ q, closed.coefficient genBottom q = 0 := fun q => coefficient_eq_zero (by
    rcases gen_cases q with rfl | rfl | rfl <;> omega)
  have hM : ∀ q, closed.coefficient genMiddle q =
      if q = genBottom then Polynomial.X ^ 2 else 0 := fun q => by
    split_ifs with h
    · rw [h, coefficient_middle_bottom]
    · refine coefficient_eq_zero ?_
      rcases gen_cases q with rfl | rfl | rfl <;> first | omega | exact absurd rfl h
  refine ⟨fun q => ?_, hM, hB⟩
  rcases gen_cases q with rfl | rfl | rfl
  · exact coefficient_eq_zero (by omega)
  · have hsq := closed_isComplex.1 genTop genBottom
    rw [Fintype.sum_eq_single genMiddle fun w hw => ?_, hM, if_pos rfl] at hsq
    · exact (mul_eq_zero.1 hsq).resolve_right (pow_ne_zero 2 Polynomial.X_ne_zero)
    · rcases gen_cases w with rfl | rfl | rfl
      · rw [coefficient_eq_zero (by omega), zero_mul]
      · exact absurd rfl hw
      · rw [coefficient_eq_zero (by omega), zero_mul]
  · exact coefficient_eq_zero (by omega)

open Classical in
/-- The complex of the diagram: its three basis elements with their Kauffman states and bidegrees,
and its differential, whose one arrow carries the variable `V = v ^ 2`. -/
theorem complex_values :
    ∃ a b c : diagram.complex.Gen,
      (∀ g, g = a ∨ g = b ∨ g = c) ∧
      (diagram.stateOfGen a = [.west, .north, .north] ∧ diagram.complex.maslov a = 0 ∧
        diagram.complex.alexander a = 1) ∧
      (diagram.stateOfGen b = [.south, .west, .north] ∧ diagram.complex.maslov b = -1 ∧
        diagram.complex.alexander b = 0) ∧
      (diagram.stateOfGen c = [.south, .south, .west] ∧ diagram.complex.maslov c = -2 ∧
        diagram.complex.alexander c = -1) ∧
      (∀ g, diagram.complex.coefficient a g = 0) ∧
      (∀ g, diagram.complex.coefficient b g = if g = c then Polynomial.X else 0) ∧
      ∀ g, diagram.complex.coefficient c g = 0 := by
  obtain ⟨P, hl, ht, hP⟩ := exists_partialProduct_eq
  obtain ⟨⟨ma, mb, mc⟩, aa, ab, ac⟩ := gradings
  obtain ⟨hT, hM, hB⟩ := differential_values
  unfold MarkedSlicedDiagram.complex MarkedSlicedDiagram.vComplex MarkedSlicedDiagram.stateOfGen
  rw [hP, PartialProduct.close_eq upward_eq]
  have hX : Polynomial.contract 2 (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = Polynomial.X := by
    rw [← Polynomial.expand_X (R := ZMod 2) 2, Polynomial.contract_expand (p := 2) two_ne_zero]
  refine ⟨genTop, genMiddle, genBottom, gen_cases, ⟨rfl, ma, aa⟩, ⟨rfl, mb, ab⟩, ⟨rfl, mc, ac⟩,
    fun g => ?_, fun g => ?_, fun g => ?_⟩
  · change Polynomial.contract 2 (closed.coefficient genTop g) = 0
    rw [hT, contract_two_zero]
  · change Polynomial.contract 2 (closed.coefficient genMiddle g) = _
    rw [hM]
    split_ifs
    exacts [hX, contract_two_zero]
  · change Polynomial.contract 2 (closed.coefficient genBottom g) = 0
    rw [hB, contract_two_zero]

end PlatTrefoil

end BorderedKnot
