/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrismKeys
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereStages

/-!
# The sum by names inside the cylinder over a sphere

With the labels and states in the two ends of the twelve tetrahedra given, the sum over those
inside is the weight of one tetrahedron at the bottom times a sum that sees only the top.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.coneSum`: the factor of the top.

## Main results

* `FieldTheoryResults.SurgeryHQFT.assignSum_nested`: nested blocks of labels and states.
* `FieldTheoryResults.SurgeryHQFT.assignSum_below_eq`: the blocks below the edge `04`.
* `FieldTheoryResults.SurgeryHQFT.prismNameSum_eq`: the splitting.
-/

open Function Set StateSum CategoryTheory MonoidalCategory TensorCat HQFT.StateSum
open FieldTheoryResults.HQFTComparison (nameWeight nameStates)

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Blocks

variable {V U J I K : Type*} [CommSemiring K] [dV : DecidableEq V]

/-- One point: the sum over its values. -/
theorem assignSum_singleton (col : V → Finset J) (e : V) (b : V → J) (G : (V → J) → K) :
    assignSum col {e} b G = ∑ j ∈ col e, G (update b e j) := by
  obtain rfl : dV = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  refine Finset.sum_bij' (fun f _ => f e (Finset.mem_singleton_self e))
    (fun j _ x _ => j) (fun f hf => Finset.mem_pi.1 hf e _) (fun j hj => Finset.mem_pi.2 fun x hx
        => ?_)
    (fun f _ => funext fun x => funext fun hx => ?_) (fun j _ => rfl) fun f _ => ?_
  · rwa [Finset.mem_singleton.1 hx]
  · obtain rfl := Finset.mem_singleton.1 hx
    rfl
  · refine congrArg G (funext fun x => ?_)
    by_cases hx : x = e
    · subst hx
      simp
    · rw [update_of_ne hx, dif_neg (mt Finset.mem_singleton.1 hx)]

/-- One more point: the sum over its values comes first. -/
theorem assignSum_insert (col : V → Finset J) {e : V} {E : Finset V} (he : e ∉ E) (b : V → J)
    (G : (V → J) → K) :
    assignSum col (insert e E) b G = ∑ j ∈ col e, assignSum col E (update b e j) G := by
  obtain rfl : dV = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  rw [Finset.insert_eq, assignSum_union (Finset.disjoint_singleton_left.2 he),
    assignSum_singleton]

/-- **Nested blocks.**  The labels and states of a second block come after the states of the
first, which do not see them. -/
theorem assignSum_nested [dU : DecidableEq U] {E E' : Finset V} {F F' : Finset U} (hE : Disjoint E
    E')
    (hF : Disjoint F F') (col : V → Finset J) (st : (V → J) → U → Finset I) (d : J → K)
    (hst : ∀ χ χ' : V → J, (∀ x ∉ E', χ' x = χ x) → ∀ y ∈ F, st χ' y = st χ y) (b : V → J)
    (bF : U → I) (P : (V → J) → (U → I) → K) :
    (assignSum col (E ∪ E') b fun χ =>
        (∏ x ∈ E ∪ E', d (χ x)) * assignSum (st χ) (F ∪ F') bF (P χ)) =
      assignSum col E b fun χ => (∏ x ∈ E, d (χ x)) * assignSum (st χ) F bF fun s =>
        assignSum col E' χ fun χ' => (∏ x ∈ E', d (χ' x)) * assignSum (st χ') F' s (P χ') := by
  obtain rfl : dV = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : dU = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  rw [assignSum_union hE]
  refine assignSum_congr fun χ _ _ => ?_
  rw [mul_assignSum]
  refine Eq.trans (Eq.trans (assignSum_congr (F' := fun χ' => assignSum (st χ) F bF fun s =>
      (∏ x ∈ E, d (χ x)) * ((∏ x ∈ E', d (χ' x)) * assignSum (st χ') F' s (P χ')))
    fun χ' _ hχ' => ?_) (assignSum_comm _ _ _ _ _))
    (assignSum_congr fun s _ _ => (mul_assignSum _ _).symm)
  rw [assignSum_union hF, assignSum_congr_col (hst χ χ' hχ'), Finset.prod_union hE,
    Finset.prod_congr rfl fun x hx => congrArg d (hχ' x (Finset.disjoint_left.1 hE hx)),
    mul_assoc, mul_assignSum, mul_assignSum]

end Blocks

/-- The states of a triangle see its three edges. -/
theorem nameStates_congr {J I : Type*} (st : J → J → J → Finset I) {E : Finset (ℕ × ℕ)}
    {F : Finset (ℕ × ℕ × ℕ)}
    (hFE : ∀ y ∈ F, (y.2.1, y.2.2) ∉ E ∧ (y.1, y.2.2) ∉ E ∧ (y.1, y.2.1) ∉ E)
    (χ χ' : ℕ × ℕ → J) (h : ∀ x ∉ E, χ' x = χ x) :
    ∀ y ∈ F, nameStates st χ' y = nameStates st χ y := fun y hy => by
  obtain ⟨h₁, h₂, h₃⟩ := hFE y hy
  simp only [nameStates, h _ h₁, h _ h₂, h _ h₃]

/-- Nested blocks of named edges and triangles. -/
theorem assignSum_nested_names {J I K : Type*} [CommSemiring K] {E E' : Finset (ℕ × ℕ)}
    {F F' : Finset (ℕ × ℕ × ℕ)} (col : ℕ × ℕ → Finset J) (st : J → J → J → Finset I) (d : J → K)
    (hE : Disjoint E E') (hF : Disjoint F F')
    (hFE : ∀ y ∈ F, (y.2.1, y.2.2) ∉ E' ∧ (y.1, y.2.2) ∉ E' ∧ (y.1, y.2.1) ∉ E')
    (b : ℕ × ℕ → J) (bF : ℕ × ℕ × ℕ → I) (P : (ℕ × ℕ → J) → (ℕ × ℕ × ℕ → I) → K) :
    (assignSum col (E ∪ E') b fun χ =>
        (∏ x ∈ E ∪ E', d (χ x)) * assignSum (nameStates st χ) (F ∪ F') bF (P χ)) =
      assignSum col E b fun χ => (∏ x ∈ E, d (χ x)) * assignSum (nameStates st χ) F bF fun s =>
        assignSum col E' χ fun χ' =>
          (∏ x ∈ E', d (χ' x)) * assignSum (nameStates st χ') F' s (P χ') :=
  assignSum_nested hE hF col _ d (nameStates_congr st hFE) b bF P

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) (σ : Bool) (P : ℕ → G)

/-- The sum over the cone from the bottom vertex `0` over the top sphere. -/
def coneSum (κ : ℕ × ℕ → R.Label) (τ : ℕ × ℕ × ℕ → ℕ) : k :=
  ∑ l₀₄ ∈ R.labelsOfDegree (P 4 * (P 0)⁻¹), ∑ l₀₅ ∈ R.labelsOfDegree (P 5 * (P 0)⁻¹),
    ∑ l₀₆ ∈ R.labelsOfDegree (P 6 * (P 0)⁻¹), ∑ l₀₇ ∈ R.labelsOfDegree (P 7 * (P 0)⁻¹),
      R.weight l₀₄ * R.weight l₀₅ * R.weight l₀₆ * R.weight l₀₇ *
      ∑ r₀₄₅ ∈ Finset.range (R.rank (κ (4, 5)) l₀₅ l₀₄),
        ∑ r₀₄₆ ∈ Finset.range (R.rank (κ (4, 6)) l₀₆ l₀₄),
          ∑ r₀₄₇ ∈ Finset.range (R.rank (κ (4, 7)) l₀₇ l₀₄),
            ∑ r₀₅₆ ∈ Finset.range (R.rank (κ (5, 6)) l₀₆ l₀₅),
              ∑ r₀₅₇ ∈ Finset.range (R.rank (κ (5, 7)) l₀₇ l₀₅),
                ∑ r₀₆₇ ∈ Finset.range (R.rank (κ (6, 7)) l₀₇ l₀₆),
    signWeight R σ l₀₄ l₀₅ (κ (4, 5)) (κ (5, 6)) (κ (4, 6)) l₀₆ (τ (4, 5, 6)) r₀₅₆ r₀₄₆ r₀₄₅ *
      signWeight R σ l₀₄ l₀₆ (κ (4, 6)) (κ (6, 7)) (κ (4, 7)) l₀₇ (τ (4, 6, 7)) r₀₆₇ r₀₄₇ r₀₄₆ *
      signWeight R (!σ) l₀₄ l₀₅ (κ (4, 5)) (κ (5, 7)) (κ (4, 7)) l₀₇ (τ (4, 5, 7)) r₀₅₇ r₀₄₇
        r₀₄₅ *
      signWeight R (!σ) l₀₅ l₀₆ (κ (5, 6)) (κ (6, 7)) (κ (5, 7)) l₀₇ (τ (5, 6, 7)) r₀₆₇ r₀₅₇
        r₀₅₆

variable (hγ : γ.IsGFusion k) (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (w : (Fin 4 → ℕ) → ℤ)

/-- The weight by names is that of its sign. -/
theorem nameWeight_eq_signWeight {g : Fin 4 → ℕ} {ρ : Bool} (hρ : decide (w g = -1) = ρ)
    (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) :
    nameWeight R.gp R.gn w χ s g =
      signWeight R ρ (χ (g 0, g 1)) (χ (g 0, g 2)) (χ (g 1, g 2)) (χ (g 2, g 3))
        (χ (g 1, g 3)) (χ (g 0, g 3)) (s (g 1, g 2, g 3)) (s (g 0, g 2, g 3))
        (s (g 0, g 1, g 3)) (s (g 0, g 1, g 2)) := by
  subst hρ
  by_cases hg : w g = -1 <;> simp [nameWeight, signWeight, hg]

/-- The weight of a tetrahedron of the given sign for labels and states by names. -/
def tetWeight (ρ : Bool) (a b c d : ℕ) (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  signWeight R ρ (χ (a, b)) (χ (a, c)) (χ (b, c)) (χ (c, d)) (χ (b, d)) (χ (a, d))
    (s (b, c, d)) (s (a, c, d)) (s (a, b, d)) (s (a, b, c))

/-- The three tetrahedra at `04`. -/
def weightTop (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  tetWeight R σ 0 4 5 6 χ s * tetWeight R σ 0 4 6 7 χ s * tetWeight R (!σ) 0 4 5 7 χ s

/-- The three tetrahedra at `15`. -/
def weightOneFive (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  tetWeight R σ 1 2 5 7 χ s * tetWeight R σ 0 1 5 7 χ s * tetWeight R σ 0 1 2 5 χ s

/-- The three tetrahedra at `37`. -/
def weightThreeSeven (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  tetWeight R (!σ) 1 2 3 7 χ s * tetWeight R σ 0 2 3 7 χ s * tetWeight R (!σ) 0 1 3 7 χ s

/-- The three tetrahedra at `26`. -/
def weightTwoSix (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  tetWeight R (!σ) 2 5 6 7 χ s * tetWeight R (!σ) 0 2 6 7 χ s * tetWeight R (!σ) 0 2 5 6 χ s

/-- The states of a triangle by names. -/
abbrev stateRange (χ : ℕ × ℕ → R.Label) : ℕ × ℕ × ℕ → Finset ℕ :=
  nameStates (fun a b e => Finset.range (R.rank a b e)) χ

/-- The labels of an edge by names. -/
abbrev potentialLabels (x : ℕ × ℕ) : Finset R.Label :=
  R.labelsOfDegree (P x.2 * (P x.1)⁻¹)

/-- The sum over one label and the states of three triangles at it. -/
def starSum (W : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k) (e : ℕ × ℕ) (f g h : ℕ × ℕ × ℕ)
    (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  ∑ l ∈ potentialLabels R P e, R.weight l * ∑ i ∈ stateRange R (update χ e l) f,
    ∑ j ∈ stateRange R (update χ e l) g, ∑ m ∈ stateRange R (update χ e l) h,
      W (update χ e l) (update (update (update s f i) g j) h m)

/-- The sum over the edge `15`. -/
abbrev sumOneFive : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k :=
  starSum R P (weightOneFive R σ) (1, 5) (1, 5, 7) (1, 2, 5) (0, 1, 5)

/-- The sum over the edge `37`. -/
abbrev sumThreeSeven : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k :=
  starSum R P (weightThreeSeven R σ) (3, 7) (2, 3, 7) (1, 3, 7) (0, 3, 7)

/-- The sum over the edge `26`. -/
abbrev sumTwoSix : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k :=
  starSum R P (weightTwoSix R σ) (2, 6) (2, 6, 7) (2, 5, 6) (0, 2, 6)

/-- The sum over the edge `17` and the blocks at `15` and `37`. -/
def sumOneSeven (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  ∑ l ∈ potentialLabels R P (1, 7), R.weight l *
    ∑ i ∈ stateRange R (update χ (1, 7) l) (1, 2, 7),
      ∑ j ∈ stateRange R (update χ (1, 7) l) (0, 1, 7),
        sumOneFive R σ P (update χ (1, 7) l) (update (update s (1, 2, 7) i) (0, 1, 7) j) *
          sumThreeSeven R σ P (update χ (1, 7) l) (update (update s (1, 2, 7) i) (0, 1, 7) j)

/-- The sum over the edge `27` and the blocks at `17` and `26`. -/
def sumTwoSeven (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  ∑ l ∈ potentialLabels R P (2, 7), R.weight l *
    ∑ i ∈ stateRange R (update χ (2, 7) l) (2, 5, 7),
      ∑ j ∈ stateRange R (update χ (2, 7) l) (0, 2, 7),
        sumOneSeven R σ P (update χ (2, 7) l) (update (update s (2, 5, 7) i) (0, 2, 7) j) *
          sumTwoSix R σ P (update χ (2, 7) l) (update (update s (2, 5, 7) i) (0, 2, 7) j)

/-- The sum over the edge `25` and the block at `27`. -/
def sumTwoFive (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) : k :=
  ∑ l ∈ potentialLabels R P (2, 5), R.weight l *
    ∑ i ∈ stateRange R (update χ (2, 5) l) (0, 2, 5),
      sumTwoSeven R σ P (update χ (2, 5) l) (update s (0, 2, 5) i)

/-- A factor that does not see the summed label and states comes out of a block of one label and
three states. -/
theorem starSum_mul (e : ℕ × ℕ) (f g h : ℕ × ℕ × ℕ) (hfg : f ∉ ({g, h} : Finset _)) (hgh : g ≠ h)
    (A B : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k)
    (W : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k) (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ)
    (hA : ∀ l i j m, A (update χ e l) (update (update (update s f i) g j) h m) = A χ s)
    (hB : ∀ l i j m, B (update χ e l) (update (update (update s f i) g j) h m) = B χ s) :
    (assignSum (potentialLabels R P) {e} χ fun χ' => (∏ x ∈ {e}, R.weight (χ' x)) *
      assignSum (stateRange R χ') {f, g, h} s fun s' => A χ' s' * (W χ' s' * B χ' s')) =
      A χ s * (starSum R P W e f g h χ s * B χ s) := by
  simp only [assignSum_insert _ hfg, assignSum_insert _ (Finset.notMem_singleton.2 hgh),
    assignSum_singleton, Finset.prod_singleton, update_self, hA, hB, starSum, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => Finset.sum_congr rfl fun m _ => by ring

/-- A factor that does not see the summed label and states comes out of a block of one label and
two states. -/
theorem pairSum_mul (e : ℕ × ℕ) (f g : ℕ × ℕ × ℕ) (hfg : f ≠ g)
    (A B : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k)
    (W : (ℕ × ℕ → R.Label) → (ℕ × ℕ × ℕ → ℕ) → k) (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ)
    (hA : ∀ l i j, A (update χ e l) (update (update s f i) g j) = A χ s)
    (hB : ∀ l i j, B (update χ e l) (update (update s f i) g j) = B χ s) :
    (assignSum (potentialLabels R P) {e} χ fun χ' => (∏ x ∈ {e}, R.weight (χ' x)) *
      assignSum (stateRange R χ') {f, g} s fun s' => A χ' s' * (W χ' s' * B χ' s')) =
      A χ s * ((∑ l ∈ potentialLabels R P e, R.weight l * ∑ i ∈ stateRange R (update χ e l) f,
        ∑ j ∈ stateRange R (update χ e l) g, W (update χ e l) (update (update s f i) g j)) *
          B χ s) := by
  simp only [assignSum_insert _ (Finset.notMem_singleton.2 hfg), assignSum_singleton,
    Finset.prod_singleton, update_self, hA, hB, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun j _ => by ring

/-- The blocks at `26`, `37`, `15`, `17`, `27` and `25` in turn, below the block at `04`. -/
theorem assignSum_below_eq (χ : ℕ × ℕ → R.Label) (s : ℕ × ℕ × ℕ → ℕ) :
    (assignSum (potentialLabels R P) {(2, 5)} χ fun χ => (∏ x ∈ {(2, 5)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(0, 2, 5)} s fun s =>
    assignSum (potentialLabels R P) {(2, 7)} χ fun χ => (∏ x ∈ {(2, 7)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(2, 5, 7), (0, 2, 7)} s fun s =>
    assignSum (potentialLabels R P) {(1, 7)} χ fun χ => (∏ x ∈ {(1, 7)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(1, 2, 7), (0, 1, 7)} s fun s =>
    assignSum (potentialLabels R P) {(1, 5)} χ fun χ => (∏ x ∈ {(1, 5)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(1, 5, 7), (1, 2, 5), (0, 1, 5)} s fun s =>
    assignSum (potentialLabels R P) {(3, 7)} χ fun χ => (∏ x ∈ {(3, 7)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(2, 3, 7), (1, 3, 7), (0, 3, 7)} s fun s =>
    assignSum (potentialLabels R P) {(2, 6)} χ fun χ => (∏ x ∈ {(2, 6)}, R.weight (χ x)) *
      assignSum (stateRange R χ) {(2, 6, 7), (2, 5, 6), (0, 2, 6)} s fun s =>
        weightTop R σ χ s * (weightOneFive R σ χ s *
          (weightThreeSeven R σ χ s * weightTwoSix R σ χ s))) =
      weightTop R σ χ s * sumTwoFive R σ P χ s := by
  have step₂₆ : ∀ χ s, (assignSum (potentialLabels R P) {(2, 6)} χ fun χ =>
      (∏ x ∈ {(2, 6)}, R.weight (χ x)) *
        assignSum (stateRange R χ) {(2, 6, 7), (2, 5, 6), (0, 2, 6)} s fun s =>
          weightTop R σ χ s * (weightOneFive R σ χ s *
            (weightThreeSeven R σ χ s * weightTwoSix R σ χ s))) =
      weightTop R σ χ s *
        (weightOneFive R σ χ s * (weightThreeSeven R σ χ s * sumTwoSix R σ P χ s)) := fun χ s => by
    refine Eq.trans ?_ ((starSum_mul R P (2, 6) (2, 6, 7) (2, 5, 6) (0, 2, 6)
      (by decide) (by decide)
      (fun χ s => weightTop R σ χ s * (weightOneFive R σ χ s * weightThreeSeven R σ χ s))
      (fun _ _ => 1) (weightTwoSix R σ) χ s (fun l i j m => ?_) fun _ _ _ _ => rfl).trans
        (by ring))
    · exact assignSum_congr fun _ _ _ => congrArg _ (assignSum_congr fun _ _ _ => by ring)
    · simp (disch := decide) only [weightTop, weightOneFive, weightThreeSeven, tetWeight,
        update_of_ne]
  have step₃₇ : ∀ χ s, (assignSum (potentialLabels R P) {(3, 7)} χ fun χ =>
      (∏ x ∈ {(3, 7)}, R.weight (χ x)) *
        assignSum (stateRange R χ) {(2, 3, 7), (1, 3, 7), (0, 3, 7)} s fun s =>
          weightTop R σ χ s *
            (weightOneFive R σ χ s * (weightThreeSeven R σ χ s * sumTwoSix R σ P χ s))) =
      weightTop R σ χ s *
        (weightOneFive R σ χ s * (sumThreeSeven R σ P χ s * sumTwoSix R σ P χ s)) := fun χ s => by
    refine Eq.trans ?_ ((starSum_mul R P (3, 7) (2, 3, 7) (1, 3, 7) (0, 3, 7)
      (by decide) (by decide)
      (fun χ s => weightTop R σ χ s * weightOneFive R σ χ s) (sumTwoSix R σ P)
      (weightThreeSeven R σ) χ s (fun l i j m => ?_) fun l i j m => ?_).trans (mul_assoc _ _ _))
    · exact assignSum_congr fun _ _ _ => congrArg _ (assignSum_congr fun _ _ _ =>
        (mul_assoc _ _ _).symm)
    all_goals simp (disch := decide) [weightTop, weightOneFive, sumTwoSix, starSum, stateRange,
      nameStates, weightTwoSix, tetWeight, update_of_ne]
  have step₁₅ : ∀ χ s, (assignSum (potentialLabels R P) {(1, 5)} χ fun χ =>
      (∏ x ∈ {(1, 5)}, R.weight (χ x)) *
        assignSum (stateRange R χ) {(1, 5, 7), (1, 2, 5), (0, 1, 5)} s fun s =>
          weightTop R σ χ s *
            (weightOneFive R σ χ s * (sumThreeSeven R σ P χ s * sumTwoSix R σ P χ s))) =
      weightTop R σ χ s *
        (sumOneFive R σ P χ s * (sumThreeSeven R σ P χ s * sumTwoSix R σ P χ s)) := fun χ s => by
    refine starSum_mul R P (1, 5) (1, 5, 7) (1, 2, 5) (0, 1, 5) (by decide) (by decide) (weightTop
        R σ)
      (fun χ s => sumThreeSeven R σ P χ s * sumTwoSix R σ P χ s) (weightOneFive R σ) χ s
      (fun l i j m => ?_) fun l i j m => ?_
    all_goals simp (disch := decide) [weightTop, sumThreeSeven, sumTwoSix, starSum, stateRange,
      nameStates, weightThreeSeven, weightTwoSix, tetWeight, update_of_ne]
  have step₁₇ : ∀ χ s, (assignSum (potentialLabels R P) {(1, 7)} χ fun χ =>
      (∏ x ∈ {(1, 7)}, R.weight (χ x)) *
        assignSum (stateRange R χ) {(1, 2, 7), (0, 1, 7)} s fun s =>
          weightTop R σ χ s *
            (sumOneFive R σ P χ s * (sumThreeSeven R σ P χ s * sumTwoSix R σ P χ s))) =
      weightTop R σ χ s * (sumOneSeven R σ P χ s * sumTwoSix R σ P χ s) := fun χ s => by
    refine Eq.trans ?_ (pairSum_mul R P (1, 7) (1, 2, 7) (0, 1, 7) (by decide) (weightTop R σ)
        (sumTwoSix R σ P)
      (fun χ s => sumOneFive R σ P χ s * sumThreeSeven R σ P χ s) χ s (fun l i j => ?_)
      fun l i j => ?_)
    · exact assignSum_congr fun _ _ _ => congrArg _ (assignSum_congr fun _ _ _ => by ring)
    all_goals simp (disch := decide) [weightTop, sumTwoSix, starSum, stateRange, nameStates,
      weightTwoSix, tetWeight, update_of_ne]
  have step₂₇ : ∀ χ s, (assignSum (potentialLabels R P) {(2, 7)} χ fun χ =>
      (∏ x ∈ {(2, 7)}, R.weight (χ x)) *
        assignSum (stateRange R χ) {(2, 5, 7), (0, 2, 7)} s fun s =>
          weightTop R σ χ s * (sumOneSeven R σ P χ s * sumTwoSix R σ P χ s)) =
      weightTop R σ χ s * sumTwoSeven R σ P χ s := fun χ s => by
    refine Eq.trans ?_ ((pairSum_mul R P (2, 7) (2, 5, 7) (0, 2, 7) (by decide) (weightTop R σ)
        (fun _ _ => 1)
      (fun χ s => sumOneSeven R σ P χ s * sumTwoSix R σ P χ s) χ s (fun l i j => ?_)
      fun _ _ _ => rfl).trans (congrArg _ (mul_one _)))
    · exact assignSum_congr fun _ _ _ => congrArg _ (assignSum_congr fun _ _ _ => by ring)
    · simp (disch := decide) only [weightTop, tetWeight, update_of_ne]
  simp only [step₂₆, step₃₇, step₁₅, step₁₇, step₂₇]
  simp only [assignSum_singleton, Finset.prod_singleton, update_self, sumTwoFive, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show weightTop R σ (update χ (2, 5) l) (update s (0, 2, 5) i) = weightTop R σ χ s by
    simp (disch := decide) only [weightTop, tetWeight, update_of_ne]]
  ring

include hγ hD in
/-- **The sum inside splits into a factor of the bottom and one of the top.** -/
theorem prismNameSum_eq (hw : ∀ g ∈ evenTets, decide (w g = -1) = σ)
    (hw' : ∀ g ∈ oddTets, decide (w g = -1) = !σ) (κ : ℕ × ℕ → R.Label) (τ : ℕ × ℕ × ℕ → ℕ)
    (hκ : ∀ x ∈ endEdges, (κ x).1 = P x.2 * (P x.1)⁻¹)
    (hτ : τ (0, 1, 2) < R.rank (κ (1, 2)) (κ (0, 2)) (κ (0, 1))) :
    (assignSum (potentialLabels R P) innerEdges κ fun χ =>
      (∏ x ∈ innerEdges, R.weight (χ x)) *
        assignSum (stateRange R χ) innerTriangles τ
          fun s => ∏ g ∈ evenTets ∪ oddTets, nameWeight R.gp R.gn w χ s g) =
      signWeight R σ (κ (0, 1)) (κ (0, 2)) (κ (1, 2)) (κ (2, 3)) (κ (1, 3)) (κ (0, 3))
        (τ (1, 2, 3)) (τ (0, 2, 3)) (τ (0, 1, 3)) (τ (0, 1, 2)) * coneSum R σ P κ τ := by
  have hp : ∀ χ s, ∏ g ∈ evenTets ∪ oddTets, nameWeight R.gp R.gn w χ s g =
      weightTop R σ χ s * (weightOneFive R σ χ s *
        (weightThreeSeven R σ χ s * weightTwoSix R σ χ s)) := fun χ s => by
    rw [Finset.prod_union (by decide +kernel),
      Finset.prod_congr rfl fun g hg => nameWeight_eq_signWeight R w (hw g hg) χ s,
      Finset.prod_congr rfl fun g hg => nameWeight_eq_signWeight R w (hw' g hg) χ s]
    simp (disch := decide +kernel) only [evenTets, oddTets, Finset.prod_insert,
      Finset.prod_singleton]
    simp only [weightTop, weightOneFive, weightThreeSeven, weightTwoSix, tetWeight,
      Matrix.cons_val]
    ring
  simp only [hp]
  rw [innerEdges, innerTriangles]
  simp (disch := decide) only [stateRange, assignSum_nested_names]
  refine Eq.trans (assignSum_congr fun χ _ _ => congrArg _ (assignSum_congr fun s _ _ =>
    assignSum_below_eq R σ P χ s)) ?_
  refine Eq.trans ?_ (prismSum_eq R hγ hD σ (fun v : Fin 8 => P v) (hκ (0, 1) (by decide))
    (hκ (0, 2) (by decide)) (hκ (0, 3) (by decide)) (hκ (1, 2) (by decide))
    (hκ (1, 3) (by decide)) (hκ (2, 3) (by decide)) (hκ (5, 7) (by decide)) hτ
    (hκ (5, 6) (by decide)) (hκ (6, 7) (by decide)))
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr rfl fun l₀₄ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr rfl fun l₀₅ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr rfl fun l₀₆ _ => ?_
  rw [assignSum_singleton]
  refine Finset.sum_congr rfl fun l₀₇ _ => congrArg₂ (· * ·) ?_ ?_
  · simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, update_self,
      update_of_ne, mul_assoc]
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₄₅ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₄₆ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₄₇ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₅₆ _ => ?_
  rw [assignSum_insert _ (by decide)]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₅₇ _ => ?_
  rw [assignSum_singleton]
  refine Finset.sum_congr (by simp (disch := decide) [nameStates, update_of_ne])
    fun r₀₆₇ _ => congrArg₂ (· * ·) ?_ ?_
  · simp (disch := decide) only [weightTop, tetWeight, update_self, update_of_ne]
  refine Finset.sum_congr rfl fun l₂₅ _ => congrArg (R.weight l₂₅ * ·) ?_
  refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
      r₀₂₅ _ => ?_
  refine Finset.sum_congr rfl fun l₂₇ _ => congrArg (R.weight l₂₇ * ·) ?_
  refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
      r₂₅₇ _ => ?_
  refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
      r₀₂₇ _ => congrArg₂ (· * ·) ?_ ?_
  · refine Finset.sum_congr rfl fun l₁₇ _ => congrArg (R.weight l₁₇ * ·) ?_
    refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
        r₁₂₇ _ => ?_
    refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
        r₀₁₇ _ => congrArg₂ (· * ·) ?_ ?_
    · refine Finset.sum_congr rfl fun l₁₅ _ => congrArg (R.weight l₁₅ * ·) ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun x _ => ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun y _ => ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun z _ => ?_
      simp (disch := decide) only [weightOneFive, tetWeight, update_self, update_of_ne]
    · refine Finset.sum_congr rfl fun l₃₇ _ => congrArg (R.weight l₃₇ * ·) ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun x _ => ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun y _ => ?_
      refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne])
          fun z _ => ?_
      simp (disch := decide) only [weightThreeSeven, tetWeight, update_self, update_of_ne]
  · refine Finset.sum_congr rfl fun l₂₆ _ => congrArg (R.weight l₂₆ * ·) ?_
    refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
        x _ => ?_
    refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
        y _ => ?_
    refine Finset.sum_congr (by simp (disch := decide) [stateRange, nameStates, update_of_ne]) fun
        z _ => ?_
    simp (disch := decide) only [weightTwoSix, tetWeight, update_self, update_of_ne]

end FieldTheoryResults.SurgeryHQFT

end
