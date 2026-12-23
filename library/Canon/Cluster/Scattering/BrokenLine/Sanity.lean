import Canon.Cluster.Scattering.BrokenLine
import Canon.Cluster.Scattering.Consistent.Sanity
import Mathlib.Data.Set.Finite.List

/-!
# Tests for broken lines and theta functions

There is no broken line for the exponent `0` and none that ends on a wall. The straight line
is a broken line when it avoids the singular locus; in a diagram without walls it is the only
one, and the theta function of `m₀` is the monomial `z ^ m₀`. A broken line ends at its end
point at the time `0`, and after its last bend it is a straight line with its final exponent.

The path of a broken line is continuous and proper, as in the source. The domains of
linearity: before its first bend a broken line moves with velocity minus its initial exponent,
and from each bend to the next one with velocity minus the exponent that it carries after the
bend. Every bend happens on a wall, the coefficients that the line carries are not zero, and
its exponents lie in `m₀ + p*(N)`, so that the theta function of `m₀` is `z ^ m₀` times a
series in the monomials `z ^ p*(n)` (Proposition 3.4 of the source). The coefficient of a theta
function at the final exponent of a single broken line is the final coefficient of that line.

The positive chamber: for an end point in the interior of the positive chamber and an exponent
`m₀` in the positive chamber, no broken line bends, and the theta function of `m₀` is the
monomial `z ^ m₀`, in every scattering diagram (Proposition 3.8 of the source: the cluster
monomials of the initial seed are theta functions).

Type `A₁` with one frozen index, whose diagram is one wall, the line `x₁ = 0`, with the wall
function `1 + X`: a broken line is straight or bends once, when it crosses the wall. For an end
point on the positive side of the wall, the theta function of an exponent in the positive
chamber is a monomial (Proposition 3.8 of the source); that of `(-1, 0)` is
`z ^ (-1, 0) + z ^ (-1, 1)`, the form `(1 + A₂) / A₁` of the mutated cluster variable, for
every quantum parameter; and for `v = 1` that of an exponent with first coordinate `-s` is
`z ^ m₀ (1 + z ^ (0, 1)) ^ s`, with the binomial coefficients. For every quantum parameter `v`
the theta function of `(-2, 0)` is `z ^ (-2, 0) + (v + v⁻¹) z ^ (-2, 1) + z ^ (-2, 2)`, with
the quantum binomial coefficients. On the negative side of the wall the roles are exchanged:
there the theta function of `(1, 0)` is `z ^ (1, 0) + z ^ (1, 1)` and that of `(-1, 0)` is a
monomial. The theta functions at two end points on different sides of the wall are exchanged
by the wall-crossing automorphism of `Cluster.Wall.crossing`, for every exponent and every
quantum parameter (Theorem 3.5 of the source in type `A₁`), so the bending rule of broken lines
agrees with the wall-crossing rule of `Cluster.ScatteringDiagram.IsQuantumConsistent`. Two walls on
the line `x₁ = 0`, with the functions `1 + X` and `1 + X ^ 2`, act by the product of their
factors (Remark 3.2 of the source): there is a broken line with final monomial `z ^ (-1, 3)`,
which neither wall gives alone.

Type `A₂`, whose diagram is the two coordinate axes and the ray of `(1, -1)`, each with the
wall function `1 + X`: for an end point `Q` in the open first quadrant there is a broken line
for the exponent `(0, -1)` that bends on both walls `x₂ = 0` and `x₁ = 0`, with final monomial
`z ^ (-1, 0)`. For `Q` above the diagonal there is a broken line for the exponent `(0, -2)`
with two bends whose final monomial is `(v + v⁻¹) z ^ (-1, -1)`: the coefficients of the terms
taken at the bends multiply. The broken lines for `(0, -1)` that end at `Q` are the straight
line, a line with one bend and the line with two bends, and for `Q` off the diagonal the theta
function of
`(0, -1)` is `z ^ (0, -1) + z ^ (-1, -1) + z ^ (-1, 0)`, for every quantum parameter: the form
`(1 + A₁ + A₂) / (A₁ A₂)` of a cluster variable of type `A₂`. At a point of a single wall with
the function `1 + X`, a monomial of height `0` does not bend and a monomial of height `-1` has
exactly one bend. The straight line for `(-1, -1)` that ends at a point of the diagonal passes
through the joint of the diagram and is not a broken line.
-/

namespace Cluster

namespace BrokenLineSanity

open Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {v : kˣ} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-! ### Broken lines that do not exist -/

/-- There is no broken line for the exponent `0`. -/
theorem isEmpty_brokenLine_zero (𝔇 : ScatteringDiagram B k) (v : kˣ) (Q : ι → ℝ) :
    IsEmpty (QuantumBrokenLine 𝔇 v 0 Q) :=
  ⟨fun γ => γ.initial_ne_zero rfl⟩

/-- No broken line ends on a wall. -/
theorem isEmpty_brokenLine_of_mem_support (v : kˣ) (m₀ : ι → ℤ) (hQ : Q ∈ 𝔇.support) :
    IsEmpty (QuantumBrokenLine 𝔇 v m₀ Q) :=
  ⟨fun γ => γ.endpoint_notMem hQ⟩

/-- The theta function of the exponent `0` is the constant `1`. -/
theorem quantumTheta_zero (𝔇 : ScatteringDiagram B k) (v : kˣ) (Q : ι → ℝ) (a : ι → ℤ) :
    𝔇.quantumTheta v Q 0 a = if a = 0 then 1 else 0 := by
  unfold ScatteringDiagram.quantumTheta
  rw [if_pos rfl]

/-- At a point of a wall the theta function of a non-zero exponent takes its default value:
all its coefficients are `0`. -/
theorem quantumTheta_of_mem_support (v : kˣ) (hm : m₀ ≠ 0) (hQ : Q ∈ 𝔇.support) (a : ι → ℤ) :
    𝔇.quantumTheta v Q m₀ a = 0 := by
  have := isEmpty_brokenLine_of_mem_support (𝔇 := 𝔇) v m₀ hQ
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm, finsum_of_isEmpty]

/-! ### The straight line -/

/-- The straight line with end point `Q` off the walls, for a non-zero exponent `m₀`, is a
broken line without bends as soon as it does not meet the singular locus. -/
def straight (𝔇 : ScatteringDiagram B k) (v : kˣ) (hm : m₀ ≠ 0) (hQ : Q ∉ 𝔇.support)
    (h : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ 𝔇.singularLocus) :
    QuantumBrokenLine 𝔇 v m₀ Q where
  bends := []
  initial_ne_zero := hm
  endpoint_notMem := hQ
  times_increasing := List.Pairwise.nil
  times_neg := fun _ hb => absurd hb List.not_mem_nil
  bend_rule := List.isChain_singleton _
  avoids_singularLocus := h

/-- The straight line moves with velocity `-m₀` and is at `Q` at the time `0`; it carries the
monomial `z ^ m₀` to its end. -/
theorem straight_path (𝔇 : ScatteringDiagram B k) (v : kˣ) (hm : m₀ ≠ 0)
    (hQ : Q ∉ 𝔇.support)
    (h : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ 𝔇.singularLocus) (t : ℝ) :
    (straight 𝔇 v hm hQ h).path t = Q - t • (fun i => (m₀ i : ℝ)) ∧
      (straight 𝔇 v hm hQ h).finalCoeff = 1 ∧ (straight 𝔇 v hm hQ h).finalExponent = m₀ :=
  ⟨rfl, rfl, rfl⟩

/-! ### The end of a broken line -/

omit [Fintype ι] in
/-- After all the times of the list, the path of a list of bends is the straight line through
`Q` with the last exponent of the list. -/
theorem brokenPath_of_forall_lt (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) (t : ℝ)
    (h : ∀ b ∈ l, b.1 < t) :
    brokenPath m₀ l Q t = Q - t • fun i => (((l.getLast?.map fun b => b.2).getD m₀) i : ℝ) := by
  induction l generalizing m₀ with
  | nil => rfl
  | cons b l ih =>
    have hb : ¬ t ≤ b.1 := not_le.2 (h b List.mem_cons_self)
    have h' : brokenPath m₀ (b :: l) Q t = brokenPath b.2 l Q t := by
      simp only [brokenPath, if_neg hb]
    rw [h', ih b.2 fun c hc => h c (List.mem_cons_of_mem _ hc)]
    cases l with
    | nil => rfl
    | cons c l =>
      obtain ⟨d, hd⟩ : ∃ d, (c :: l).getLast? = some d :=
        ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil c l)⟩
      simp [List.getLast?_cons_cons, hd]

/-- The path of a broken line takes the velocity of the exponent that it carries: after the
last bend it is straight with the last exponent, and the first exponent is never `0`. -/
theorem isEmpty_brokenLine_zero_and_path_after_bends :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type}
        [CommRing k] (𝔇 : ScatteringDiagram B k) (v : kˣ) (Q : ι → ℝ),
        IsEmpty (QuantumBrokenLine 𝔇 v 0 Q)) ∧
      ∀ {ι : Type} (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) (t : ℝ),
        (∀ b ∈ l, b.1 < t) →
          brokenPath m₀ l Q t =
            Q - t • fun i => (((l.getLast?.map fun b => b.2).getD m₀) i : ℝ) :=
  ⟨fun 𝔇 v Q => isEmpty_brokenLine_zero 𝔇 v Q, fun m₀ l Q t h => brokenPath_of_forall_lt m₀ l Q t h⟩

/-- A broken line is at its end point at the time `0`. -/
theorem path_zero (γ : QuantumBrokenLine 𝔇 v m₀ Q) : γ.path 0 = Q := by
  unfold QuantumBrokenLine.path
  rw [brokenPath_of_forall_lt]
  · simp
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact γ.times_neg c hc

/-- After its last bend a broken line is the straight line through its end point whose
velocity is minus its final exponent. -/
theorem path_of_forall_lt (γ : QuantumBrokenLine 𝔇 v m₀ Q) {t : ℝ} (h : ∀ b ∈ γ.bends, b.1 < t) :
    γ.path t = Q - t • fun i => (γ.finalExponent i : ℝ) := by
  unfold QuantumBrokenLine.path QuantumBrokenLine.finalExponent
  rw [brokenPath_of_forall_lt]
  · congr 2
    funext i
    cases hl : γ.bends.getLast? <;> simp [List.getLast?_map, hl]
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact h c hc

/-! ### Diagrams without walls -/

/-- In a diagram without walls a broken line has no bend: a bend needs a wall whose function
contributes a term. -/
theorem bends_eq_nil_of_walls_eq_empty (h𝔇 : 𝔇.walls = ∅) (γ : QuantumBrokenLine 𝔇 v m₀ Q) :
    γ.bends = [] := by
  cases hb : γ.bends with
  | nil => rfl
  | cons b l =>
    exfalso
    have h := γ.bend_rule
    rw [hb] at h
    obtain ⟨-, n, -, j, hj, -, hc, hc'⟩ := (List.isChain_cons_cons.1 h).1
    apply hc'
    rw [hc]
    unfold ScatteringDiagram.bendCoeff
    have h1 : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧
        brokenPath m₀ (List.map (fun b => (b.1, b.2.2)) (b :: l)) Q b.1 ∈ W.support ∧
          W.NontrivialAt (j * n.degree)),
        wallFactor v W.series (wallHeight n m₀)) = 1 := by
      apply finprod_eq_one_of_forall_eq_one
      intro W
      have : IsEmpty (W ∈ 𝔇.walls ∧
          brokenPath m₀ (List.map (fun b => (b.1, b.2.2)) (b :: l)) Q b.1 ∈ W.support ∧
            W.NontrivialAt (j * n.degree)) :=
        ⟨fun hW => Set.notMem_empty W (h𝔇 ▸ hW.1)⟩
      exact finprod_of_isEmpty _
    rw [h1, PowerSeries.coeff_one, if_neg (Nat.pos_iff_ne_zero.1 hj)]
    simp

/-- In a diagram without walls the theta function of a non-zero exponent `m₀` is the monomial
`z ^ m₀`, at every point. -/
theorem quantumTheta_of_walls_eq_empty (h𝔇 : 𝔇.walls = ∅) (v : kˣ) (Q : ι → ℝ) (hm : m₀ ≠ 0)
    (a : ι → ℤ) : 𝔇.quantumTheta v Q m₀ a = if a = m₀ then 1 else 0 := by
  have hsupp : 𝔇.support = ∅ := by
    unfold ScatteringDiagram.support
    rw [h𝔇]
    simp
  have hsing : 𝔇.singularLocus = ∅ := by
    unfold ScatteringDiagram.singularLocus
    rw [h𝔇]
    simp
  have hQ : Q ∉ 𝔇.support := by rw [hsupp]; exact Set.notMem_empty Q
  have hs : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ 𝔇.singularLocus := by
    intro t _
    rw [hsing]
    exact Set.notMem_empty _
  have huniq : ∀ γ : QuantumBrokenLine 𝔇 v m₀ Q, γ = straight 𝔇 v hm hQ hs := by
    intro γ
    have hγ := bends_eq_nil_of_walls_eq_empty h𝔇 γ
    cases γ
    simp only at hγ
    subst hγ
    rfl
  have : Unique (QuantumBrokenLine 𝔇 v m₀ Q) := ⟨⟨straight 𝔇 v hm hQ hs⟩, huniq⟩
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm, finsum_unique, huniq default]
  change (if m₀ = a then (1 : k) else 0) = _
  by_cases h : a = m₀
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ### The segments of a broken line -/

omit [Fintype ι] in
/-- Before the first time of the list the path is a straight line, with velocity minus the
initial exponent. -/
theorem brokenPath_of_forall_le (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) {t t' : ℝ}
    (h : ∀ b ∈ l, t ≤ b.1) (h' : ∀ b ∈ l, t' ≤ b.1) :
    brokenPath m₀ l Q t = brokenPath m₀ l Q t' + (t' - t) • fun i => (m₀ i : ℝ) := by
  cases l with
  | nil =>
    simp only [brokenPath]
    rw [sub_smul]
    abel
  | cons b l =>
    have hb : t ≤ b.1 := h b List.mem_cons_self
    have hb' : t' ≤ b.1 := h' b List.mem_cons_self
    simp only [brokenPath, if_pos hb, if_pos hb']
    rw [add_assoc, ← add_smul]
    congr 2
    ring

omit [Fintype ι] in
/-- Between the time of an entry `b` of the list and the later times, when the earlier times
are smaller, the path is a straight line with velocity minus the exponent listed with `b`. -/
theorem brokenPath_append_cons (m₀ : ι → ℤ) (l₁ : List (ℝ × (ι → ℤ))) (b : ℝ × (ι → ℤ))
    (l₂ : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) {t : ℝ} (h₁ : ∀ c ∈ l₁, c.1 < t) (hb : b.1 ≤ t)
    (h₂ : ∀ c ∈ l₂, t ≤ c.1) :
    brokenPath m₀ (l₁ ++ b :: l₂) Q t =
      brokenPath b.2 l₂ Q b.1 + (b.1 - t) • fun i => (b.2 i : ℝ) := by
  induction l₁ generalizing m₀ with
  | nil =>
    rw [List.nil_append]
    by_cases htb : t ≤ b.1
    · have hbt : b.1 = t := le_antisymm hb htb
      simp only [brokenPath, if_pos htb]
      rw [hbt, sub_self, zero_smul, zero_smul]
    · simp only [brokenPath, if_neg htb]
      exact brokenPath_of_forall_le b.2 l₂ Q h₂ fun c hc => hb.trans (h₂ c hc)
  | cons a l₁ ih =>
    have ha : ¬ t ≤ a.1 := not_le.2 (h₁ a List.mem_cons_self)
    rw [List.cons_append]
    simp only [brokenPath, if_neg ha]
    exact ih a.2 fun c hc => h₁ c (List.mem_cons_of_mem _ hc)

/-- Before its first bend a broken line moves with velocity minus its initial exponent. -/
theorem path_of_forall_le (γ : QuantumBrokenLine 𝔇 v m₀ Q) {t t' : ℝ} (h : ∀ b ∈ γ.bends, t ≤ b.1)
    (h' : ∀ b ∈ γ.bends, t' ≤ b.1) :
    γ.path t = γ.path t' + (t' - t) • fun i => (m₀ i : ℝ) := by
  unfold QuantumBrokenLine.path
  refine brokenPath_of_forall_le m₀ _ Q ?_ ?_
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact h c hc
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact h' c hc

/-- From a bend to the next one, or to the end if it is the last one, a broken line moves with
velocity minus the exponent that it carries after the bend. -/
theorem path_of_bends_eq_append (γ : QuantumBrokenLine 𝔇 v m₀ Q) {l₁ l₂ : List (ℝ × k × (ι → ℤ))}
    {b : ℝ × k × (ι → ℤ)} (h : γ.bends = l₁ ++ b :: l₂) {t : ℝ} (hb : b.1 ≤ t)
    (h₂ : ∀ c ∈ l₂, t ≤ c.1) :
    γ.path t = γ.path b.1 + (b.1 - t) • fun i => (b.2.2 i : ℝ) := by
  have hinc := γ.times_increasing
  rw [h, List.pairwise_append] at hinc
  have h₁ : ∀ c ∈ l₁.map (fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)), c.1 < b.1 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact hinc.2.2 d hd b List.mem_cons_self
  have h₂' : ∀ c ∈ l₂.map (fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)), t ≤ c.1 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact h₂ d hd
  have hmap : γ.bends.map (fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)) =
      l₁.map (fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)) ++ (b.1, b.2.2) ::
        l₂.map (fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)) := by
    rw [h, List.map_append, List.map_cons]
  unfold QuantumBrokenLine.path
  rw [hmap, brokenPath_append_cons m₀ _ (b.1, b.2.2) _ Q (fun c hc => (h₁ c hc).trans_le hb) hb
      h₂',
    brokenPath_append_cons m₀ _ (b.1, b.2.2) _ Q h₁ le_rfl fun c hc => hb.trans (h₂' c hc)]
  simp

/-- Right after each of its bends a broken line moves with velocity minus the exponent of the
monomial that it carries after the bend. -/
theorem exists_path_eq_of_mem_bends (γ : QuantumBrokenLine 𝔇 v m₀ Q) {b : ℝ × k × (ι → ℤ)}
    (hb : b ∈ γ.bends) :
    ∃ ε > 0, ∀ t ∈ Set.Icc b.1 (b.1 + ε),
      γ.path t = γ.path b.1 + (b.1 - t) • fun i => (b.2.2 i : ℝ) := by
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem hb
  cases l₂ with
  | nil =>
    exact ⟨1, one_pos, fun t ht => path_of_bends_eq_append γ h ht.1
      fun c hc => absurd hc List.not_mem_nil⟩
  | cons c l₂ =>
    have hinc := γ.times_increasing
    rw [h, List.pairwise_append, List.pairwise_cons] at hinc
    have hbc : b.1 < c.1 := hinc.2.1.1 c List.mem_cons_self
    refine ⟨c.1 - b.1, sub_pos.2 hbc, fun t ht => path_of_bends_eq_append γ h ht.1 ?_⟩
    intro d hd
    have htc : t ≤ c.1 := by
      have := ht.2
      linarith
    rcases List.mem_cons.1 hd with rfl | hd
    · exact htc
    · have hinc' := hinc.2.1.2
      rw [List.pairwise_cons] at hinc'
      exact htc.trans (hinc'.1 d hd).le

/-! ### The path of a broken line is continuous and proper -/

omit [Fintype ι] in
/-- The piecewise linear path of a list of bends is continuous: at each time of the list the
two linear pieces agree. -/
theorem continuous_brokenPath (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) :
    Continuous (brokenPath m₀ l Q) := by
  induction l generalizing m₀ with
  | nil =>
    change Continuous fun t : ℝ => Q - t • fun i => (m₀ i : ℝ)
    fun_prop
  | cons b l ih =>
    change Continuous fun t : ℝ => if t ≤ b.1 then
      brokenPath b.2 l Q b.1 + (b.1 - t) • (fun i => (m₀ i : ℝ)) else brokenPath b.2 l Q t
    refine Continuous.if_le ?_ (ih b.2) continuous_id continuous_const ?_
    · fun_prop
    · intro t ht
      rw [show t = b.1 from ht, sub_self, zero_smul, add_zero]

/-- The path of a broken line is continuous, as in the source. -/
theorem continuous_path (γ : QuantumBrokenLine 𝔇 v m₀ Q) : Continuous γ.path :=
  continuous_brokenPath m₀ _ Q

/-- The path of a broken line is proper, as in the source: it leaves every bounded set as the
time tends to `-∞`, because before its first bend it moves with the velocity `-m₀ ≠ 0`. -/
theorem tendsto_norm_path_atBot (γ : QuantumBrokenLine 𝔇 v m₀ Q) :
    Filter.Tendsto (fun t => ‖γ.path t‖) Filter.atBot Filter.atTop := by
  -- a time before all the bends
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ b ∈ γ.bends, T ≤ b.1 := by
    have : ∀ l : List (ℝ × k × (ι → ℤ)), ∃ T : ℝ, ∀ b ∈ l, T ≤ b.1 := by
      intro l
      induction l with
      | nil => exact ⟨0, fun b hb => absurd hb List.not_mem_nil⟩
      | cons a l ih =>
        obtain ⟨T, hT⟩ := ih
        refine ⟨min T a.1, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hT b hb)
    exact this γ.bends
  have hm : 0 < ‖fun i => (m₀ i : ℝ)‖ := by
    rw [norm_pos_iff]
    intro h
    apply γ.initial_ne_zero
    funext i
    have := congrFun h i
    simpa using this
  have hle : ∀ t ≤ T, (T - t) * ‖fun i => (m₀ i : ℝ)‖ - ‖γ.path T‖ ≤ ‖γ.path t‖ := by
    intro t ht
    have h1 := path_of_forall_le γ (t := t) (t' := T) (fun b hb => ht.trans (hT b hb)) hT
    have h2 : ‖(T - t) • fun i => (m₀ i : ℝ)‖ = (T - t) * ‖fun i => (m₀ i : ℝ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht)]
    have h3 : ‖(T - t) • fun i => (m₀ i : ℝ)‖ ≤ ‖γ.path t‖ + ‖γ.path T‖ := by
      have : ((T - t) • fun i => (m₀ i : ℝ)) = γ.path t - γ.path T := by
        rw [h1]
        abel
      rw [this]
      exact norm_sub_le _ _
    linarith
  refine Filter.tendsto_atTop_mono' Filter.atBot
    (Filter.eventually_atBot.2 ⟨T, fun t ht => hle t ht⟩) ?_
  have h4 : Filter.Tendsto (fun t : ℝ => (T - t) * ‖fun i => (m₀ i : ℝ)‖) Filter.atBot
      Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hm
      (Filter.tendsto_atTop_add_const_left _ T Filter.tendsto_neg_atBot_atTop)
  exact Filter.tendsto_atTop_add_const_right _ _ h4

/-! ### Bends -/

/-- A bend happens on a wall: off the walls the crossing does not change a monomial. -/
theorem mem_support_of_isBend {x : ι → ℝ} {c c' : k} {m m' : ι → ℤ}
    (h : 𝔇.IsBend v x c m c' m') : x ∈ 𝔇.support := by
  by_contra hx
  obtain ⟨n, -, j, hj, -, hc, hc'⟩ := h
  apply hc'
  rw [hc]
  unfold ScatteringDiagram.bendCoeff
  have h1 : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧
      W.NontrivialAt (j * n.degree)),
      wallFactor v W.series (wallHeight n m)) = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro W
    have : IsEmpty (W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)) :=
      ⟨fun hW => hx ((DiagramSanity.mem_support_iff 𝔇 x).2 ⟨W, hW.1, hW.2.1⟩)⟩
    exact finprod_of_isEmpty _
  rw [h1, PowerSeries.coeff_one, if_neg (Nat.pos_iff_ne_zero.1 hj)]
  simp

/-- The bending rule is linear in the coefficient of the monomial: if `c • z ^ m` bends to
`c' • z ^ m'`, then `(a * c) • z ^ m` bends to `(a * c') • z ^ m'`, when `a * c'` is not
zero. -/
theorem isBend_mul_left {x : ι → ℝ} {c c' : k} {m m' : ι → ℤ}
    (h : 𝔇.IsBend v x c m c' m') (a : k) (ha : a * c' ≠ 0) :
    𝔇.IsBend v x (a * c) m (a * c') m' := by
  obtain ⟨n, hn, j, hj, hm', hc, -⟩ := h
  exact ⟨n, hn, j, hj, hm', by rw [hc, mul_assoc], ha⟩

/-- At every point of a broken line the walls through the point have the same normal, as the
line avoids the singular locus: the bending rule, which asks for one normal, always applies. -/
theorem normal_eq_of_path_mem (γ : QuantumBrokenLine 𝔇 v m₀ Q) {t : ℝ} (ht : t ≤ 0)
    {W₁ W₂ : Wall B k} (h₁ : W₁ ∈ 𝔇.walls) (h₂ : W₂ ∈ 𝔇.walls) (hx₁ : γ.path t ∈ W₁.support)
    (hx₂ : γ.path t ∈ W₂.support) : W₁.normal = W₂.normal :=
  DiagramSanity.normal_eq_of_notMem_singularLocus 𝔇 h₁ h₂ hx₁ hx₂ (γ.avoids_singularLocus t ht)

/-- For the quantum parameter `1` a broken line is a broken line of Gross, Hacking, Keel and
Kontsevich: at each bend, at a point `x`, the monomial `c • z ^ m` that the line carries
becomes a term `c' • z ^ m'` with `m' ≠ m` of `c • z ^ m * ∏ f ^ |⟨n₀, m⟩|`, the product over
the walls through `x`, whose wall functions `f` are series in the monomial of exponent
`p*(n₀)`. -/
theorem bend_rule_one (γ : QuantumBrokenLine 𝔇 1 m₀ Q) :
    List.IsChain (fun a b : ℝ × k × (ι → ℤ) => b.2.2 ≠ a.2.2 ∧
      ∃ n : ex →₀ ℕ, (∀ W ∈ 𝔇.walls, γ.path b.1 ∈ W.support → W.normal = n) ∧
        ∃ j : ℕ, 0 < j ∧ b.2.2 = a.2.2 + j • wallExponent B n ∧
          b.2.1 = a.2.1 * PowerSeries.coeff j
            (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ γ.path b.1 ∈ W.support ∧
              W.NontrivialAt (j * n.degree)), W.series ^ (wallHeight n a.2.2).natAbs) ∧
          b.2.1 ≠ 0)
      ((0, 1, m₀) :: γ.bends) := by
  refine γ.bend_rule.imp ?_
  rintro a b ⟨hne, n, hn, j, hj, hm, hc, hc0⟩
  refine ⟨hne, n, hn, j, hj, hm, ?_, hc0⟩
  rw [hc]
  unfold ScatteringDiagram.bendCoeff
  simp only [ConsistentSanity.wallFactor_one_units, one_zpow, Units.val_one, one_mul]
  rfl

/-- Every entry of a chain after the first one has a predecessor in the chain. -/
theorem exists_rel_of_isChain_cons {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h : List.IsChain R (a :: l)) {b : α} (hb : b ∈ l) : ∃ a' ∈ a :: l, R a' b := by
  induction l generalizing a with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨a', ha', hr⟩ := ih h.2 hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-- Every bend of a broken line happens on a wall. -/
theorem path_mem_support_of_mem_bends (γ : QuantumBrokenLine 𝔇 v m₀ Q) {b : ℝ × k × (ι → ℤ)}
    (hb : b ∈ γ.bends) : γ.path b.1 ∈ 𝔇.support := by
  obtain ⟨a, -, -, h⟩ := exists_rel_of_isChain_cons γ.bend_rule hb
  exact mem_support_of_isBend h

/-- The coefficient of the monomial that a broken line carries after a bend is not zero. -/
theorem coeff_ne_zero_of_mem_bends (γ : QuantumBrokenLine 𝔇 v m₀ Q) {b : ℝ × k × (ι → ℤ)}
    (hb : b ∈ γ.bends) : b.2.1 ≠ 0 := by
  obtain ⟨a, -, -, n, -, j, -, -, -, h⟩ := exists_rel_of_isChain_cons γ.bend_rule hb
  exact h

/-- The exponents that a broken line carries lie in `m₀ + p*(N)`: every bend adds the exponent
of a multiple of the normal of a wall. -/
theorem exists_eq_add_wallExponent_of_mem_bends (γ : QuantumBrokenLine 𝔇 v m₀ Q)
    {b : ℝ × k × (ι → ℤ)} (hb : b ∈ γ.bends) :
    ∃ n : ex →₀ ℕ, b.2.2 = m₀ + wallExponent B n := by
  refine List.IsChain.cons_induction
    (fun a : ℝ × k × (ι → ℤ) => ∃ n : ex →₀ ℕ, a.2.2 = m₀ + wallExponent B n) _ γ.bend_rule
    ?_ ⟨0, by rw [wallExponent_zero, add_zero]⟩ b hb
  rintro x y ⟨-, n', -, j, -, hy, -⟩ ⟨n, hn⟩
  refine ⟨n + j • n', ?_⟩
  rw [hy, hn, wallExponent_add, wallExponent_nsmul, add_assoc]

/-- The final exponent of a broken line lies in `m₀ + p*(N)`, so that the theta function of
`m₀` is `z ^ m₀` times a series in the monomials `z ^ p*(n)`. -/
theorem exists_finalExponent_eq (γ : QuantumBrokenLine 𝔇 v m₀ Q) :
    ∃ n : ex →₀ ℕ, γ.finalExponent = m₀ + wallExponent B n := by
  unfold QuantumBrokenLine.finalExponent
  cases hl : γ.bends.getLast? with
  | none => exact ⟨0, by simp [wallExponent_zero]⟩
  | some b =>
    obtain ⟨n, hn⟩ := exists_eq_add_wallExponent_of_mem_bends γ (List.mem_of_getLast? hl)
    exact ⟨n, by simpa using hn⟩

omit [Fintype ι] in
/-- A coordinate in which all the exponents of the list agree with the initial exponent moves
with constant velocity along the path. -/
theorem brokenPath_apply_of_forall_eq (m₀ : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) (t : ℝ)
    (i : ι) (h : ∀ b ∈ l, b.2 i = m₀ i) : brokenPath m₀ l Q t i = Q i - t * m₀ i := by
  induction l generalizing m₀ t with
  | nil => simp [brokenPath]
  | cons b l ih =>
    have hb : b.2 i = m₀ i := h b List.mem_cons_self
    have ih' := fun t => ih b.2 t fun c hc => (h c (List.mem_cons_of_mem _ hc)).trans hb.symm
    by_cases ht : t ≤ b.1
    · simp only [brokenPath, if_pos ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih' b.1, hb]
      ring
    · simp only [brokenPath, if_neg ht]
      rw [ih' t, hb]

/-- A coordinate that no exponent `p*(n)` changes moves with constant velocity along a broken
line: the bends do not change the corresponding coordinate of the exponent. -/
theorem path_apply_of_wallExponent_apply_eq_zero (γ : QuantumBrokenLine 𝔇 v m₀ Q) (i : ι)
    (hi : ∀ n : ex →₀ ℕ, wallExponent B n i = 0) (t : ℝ) : γ.path t i = Q i - t * m₀ i := by
  unfold QuantumBrokenLine.path
  refine brokenPath_apply_of_forall_eq m₀ _ Q t i ?_
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨n, hn⟩ := exists_eq_add_wallExponent_of_mem_bends γ hc
  change c.2.2 i = m₀ i
  rw [hn, Pi.add_apply, hi, add_zero]

/-- A broken line is determined by its bends. -/
theorem eq_of_bends_eq {γ γ' : QuantumBrokenLine 𝔇 v m₀ Q} (h : γ.bends = γ'.bends) : γ = γ' := by
  cases γ
  cases γ'
  simp only at h
  subst h
  rfl

/-! ### Coefficients of theta functions -/

/-- If `γ₀` is the only broken line with its final exponent, then the coefficient of the theta
function at this exponent is the final coefficient of `γ₀`. -/
theorem quantumTheta_eq_finalCoeff_of_unique (γ₀ : QuantumBrokenLine 𝔇 v m₀ Q)
    (h : ∀ γ : QuantumBrokenLine 𝔇 v m₀ Q, γ.finalExponent = γ₀.finalExponent → γ = γ₀) :
    𝔇.quantumTheta v Q m₀ γ₀.finalExponent = γ₀.finalCoeff := by
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg γ₀.initial_ne_zero,
    finsum_eq_single _ γ₀ fun γ hγ => if_neg fun he => hγ (h γ he), if_pos rfl]

/-- The coefficient of a theta function vanishes at an exponent that is not the final
exponent of a broken line. -/
theorem quantumTheta_eq_zero_of_forall_ne (hm : m₀ ≠ 0) {a : ι → ℤ}
    (h : ∀ γ : QuantumBrokenLine 𝔇 v m₀ Q, γ.finalExponent ≠ a) : 𝔇.quantumTheta v Q m₀ a = 0 := by
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm]
  exact finsum_eq_zero_of_forall_eq_zero fun γ => if_neg (h γ)

/-- Proposition 3.4 of the source: the theta function of `m₀` is `z ^ m₀` times a series in
the monomials `z ^ p*(n)`: its coefficient vanishes at every exponent outside `m₀ + p*(N)`. -/
theorem quantumTheta_eq_zero_of_forall_ne_add_wallExponent (hm : m₀ ≠ 0) {a : ι → ℤ}
    (h : ∀ n : ex →₀ ℕ, a ≠ m₀ + wallExponent B n) : 𝔇.quantumTheta v Q m₀ a = 0 := by
  refine quantumTheta_eq_zero_of_forall_ne hm fun γ hγ => ?_
  obtain ⟨n, hn⟩ := exists_finalExponent_eq γ
  exact h n (hγ ▸ hn)

/-! ### The positive chamber -/

/-- The value of the normal covector of `n + n'` is the sum of the values of those of `n` and
`n'`. -/
theorem intPairing_wallNormal_add (n n' : ex →₀ ℕ) (x : ι → ℝ) :
    intPairing (wallNormal (n + n')) x =
      intPairing (wallNormal n) x + intPairing (wallNormal n') x := by
  simp only [WallSanity.intPairing_wallNormal, Finsupp.coe_add, Pi.add_apply, Nat.cast_add,
    add_mul, Finset.sum_add_distrib]

/-- The value of the normal covector of a multiple of `n`. -/
theorem intPairing_wallNormal_nsmul (j : ℕ) (n : ex →₀ ℕ) (x : ι → ℝ) :
    intPairing (wallNormal (j • n)) x = j * intPairing (wallNormal n) x := by
  simp only [WallSanity.intPairing_wallNormal, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.cast_mul, Finset.mul_sum, mul_assoc]

/-- On a point on which the covectors of the basis vectors are positive, the covector of
every `n` is non-negative, and positive if `n ≠ 0`: the interior of the positive chamber lies
on the positive side of every wall. -/
theorem intPairing_wallNormal_pos {x : ι → ℝ}
    (hx : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) x) (n : ex →₀ ℕ) :
    0 ≤ intPairing (wallNormal n) x ∧ (n ≠ 0 → 0 < intPairing (wallNormal n) x) := by
  induction n using Finsupp.induction_linear with
  | zero =>
    refine ⟨?_, fun h => absurd rfl h⟩
    simp [WallSanity.intPairing_wallNormal]
  | add n n' ih ih' =>
    rw [intPairing_wallNormal_add]
    refine ⟨add_nonneg ih.1 ih'.1, fun h => ?_⟩
    by_cases hn : n = 0
    · have hn' : n' ≠ 0 := fun h' => h (by rw [hn, h', add_zero])
      exact add_pos_of_nonneg_of_pos ih.1 (ih'.2 hn')
    · exact add_pos_of_pos_of_nonneg (ih.2 hn) ih'.1
  | single j c =>
    have hc : (Finsupp.single j c : ex →₀ ℕ) = c • Finsupp.single j 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, intPairing_wallNormal_nsmul]
    refine ⟨mul_nonneg (Nat.cast_nonneg c) (hx j).le, fun h => ?_⟩
    have hc0 : c ≠ 0 := fun h0 => h (by rw [h0, zero_smul])
    exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hc0)) (hx j)

/-- On a point of the positive chamber the covector of every `n` is non-negative. -/
theorem intPairing_wallNormal_nonneg {x : ι → ℝ} (hx : x ∈ positiveChamber ex)
    (n : ex →₀ ℕ) : 0 ≤ intPairing (wallNormal n) x := by
  induction n using Finsupp.induction_linear with
  | zero => simp [WallSanity.intPairing_wallNormal]
  | add n n' ih ih' =>
    rw [intPairing_wallNormal_add]
    exact add_nonneg ih ih'
  | single j c =>
    have hc : (Finsupp.single j c : ex →₀ ℕ) = c • Finsupp.single j 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, intPairing_wallNormal_nsmul]
    exact mul_nonneg (Nat.cast_nonneg c) ((WallSanity.mem_positiveChamber_iff x).1 hx j)

/-- The interior of the positive chamber does not meet the walls. -/
theorem notMem_support_of_pos (𝔇 : ScatteringDiagram B k) {x : ι → ℝ}
    (hx : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) x) :
    x ∉ 𝔇.support := by
  intro h
  obtain ⟨W, -, hW⟩ := (DiagramSanity.mem_support_iff 𝔇 x).1 h
  have h0 : intPairing (wallNormal W.normal) x = 0 :=
    WallSanity.support_subset_wallHyperplane W hW
  exact ((intPairing_wallNormal_pos hx W.normal).2 (WallSanity.normal_ne_zero W)).ne' h0

/-- When the exchange matrix is skew-symmetric, the covector of `n` is non-negative on every exponent
`m₀ + p*(n)` with `m₀` in the positive chamber: it vanishes on `p*(n)`. -/
theorem intPairing_wallNormal_add_wallExponent_nonneg (hB : ∀ i j : ex, B i j = -B j i)
    (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex) (N : ex →₀ ℕ) {m : ι → ℤ}
    (hm : m = m₀ + wallExponent B N) :
    0 ≤ intPairing (wallNormal N) (fun i => (m i : ℝ)) := by
  have h1 : (fun i => (m i : ℝ)) =
      (fun i => (m₀ i : ℝ)) + (Int.cast ∘ wallExponent B N : ι → ℝ) := by
    funext i
    rw [hm]
    simp
  have h2 : intPairing (wallNormal N) (Int.cast ∘ wallExponent B N : ι → ℝ) = 0 :=
    WallSanity.wallExponent_mem_wallHyperplane hB N
  rw [h1, WallSanity.intPairing_add, h2, add_zero]
  exact intPairing_wallNormal_nonneg hm₀ N

/-- The induction of Proposition 3.8 of the source: for a diagram with a wall and an exponent
`m₀` in the positive chamber, after each bend the line carries an exponent `m₀ + p*(N)` with
`N ≠ 0`, and at the bend it lies in the half-space on which the covector of `N` is not
positive. -/
theorem exists_wallNormal_nonpos_of_bends_eq_append
    (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex) (γ : QuantumBrokenLine 𝔇 v m₀ Q)
    (l₁ : List (ℝ × k × (ι → ℤ))) :
    ∀ (b : ℝ × k × (ι → ℤ)) (l₂ : List (ℝ × k × (ι → ℤ))), γ.bends = l₁ ++ b :: l₂ →
      ∃ N : ex →₀ ℕ, N ≠ 0 ∧ b.2.2 = m₀ + wallExponent B N ∧
        intPairing (wallNormal N) (γ.path b.1) ≤ 0 := by
  induction l₁ using List.reverseRecOn with
  | nil =>
    intro b l₂ h
    have hall := List.isChain_iff_forall_rel_of_append_cons_cons.1 γ.bend_rule
    have hR := @hall (0, 1, m₀) b [] l₂ (by rw [h]; rfl)
    have hbend : 𝔇.IsBend v (γ.path b.1) 1 m₀ b.2.1 b.2.2 := hR.2
    have hsupp := mem_support_of_isBend hbend
    obtain ⟨n, hn, j, hj, hm', -, -⟩ := hbend
    obtain ⟨W, hW, hxW⟩ := (DiagramSanity.mem_support_iff _ _).1 hsupp
    have hWn := hn W hW hxW
    have h0 : intPairing (wallNormal n) (γ.path b.1) = 0 := by
      have := WallSanity.support_subset_wallHyperplane W hxW
      rw [hWn] at this
      exact this
    refine ⟨j • n, ?_, ?_, ?_⟩
    · rw [← hWn]
      intro h'
      rcases smul_eq_zero.1 h' with h'' | h''
      · exact hj.ne' h''
      · exact WallSanity.normal_ne_zero W h''
    · rw [hm', wallExponent_nsmul]
    · rw [intPairing_wallNormal_nsmul, h0, mul_zero]
  | append_singleton l₁ b' ih =>
    intro b l₂ h
    have h' : γ.bends = l₁ ++ b' :: (b :: l₂) := by
      rw [h, List.append_assoc]
      rfl
    obtain ⟨N', hN', hb', hle⟩ := ih b' (b :: l₂) h'
    have hinc := γ.times_increasing
    rw [h', List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hinc
    have hlt : b'.1 < b.1 := hinc.2.1.1 b List.mem_cons_self
    have hpath : γ.path b.1 = γ.path b'.1 + (b'.1 - b.1) • fun i => (b'.2.2 i : ℝ) :=
      path_of_bends_eq_append γ h' hlt.le (by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact (hinc.2.1.2.1 c hc).le)
    have hall := List.isChain_iff_forall_rel_of_append_cons_cons.1 γ.bend_rule
    have hR := @hall b' b ((0, 1, m₀) :: l₁) l₂ (by rw [h']; rfl)
    have hbend : 𝔇.IsBend v (γ.path b.1) b'.2.1 b'.2.2 b.2.1 b.2.2 := hR.2
    have hsupp := mem_support_of_isBend hbend
    obtain ⟨n, hn, j, hj, hm', -, -⟩ := hbend
    obtain ⟨W, hW, hxW⟩ := (DiagramSanity.mem_support_iff _ _).1 hsupp
    have hWn := hn W hW hxW
    have h0 : intPairing (wallNormal n) (γ.path b.1) = 0 := by
      have := WallSanity.support_subset_wallHyperplane W hxW
      rw [hWn] at this
      exact this
    have hexp := intPairing_wallNormal_add_wallExponent_nonneg W.skew hm₀ N' hb'
    refine ⟨N' + j • n, ?_, ?_, ?_⟩
    · intro h0'
      apply hN'
      ext i
      have h1 := DFunLike.congr_fun h0' i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
      rw [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · rw [hm', hb', wallExponent_add, wallExponent_nsmul, add_assoc]
    · rw [intPairing_wallNormal_add, intPairing_wallNormal_nsmul, h0, mul_zero, add_zero, hpath,
        WallSanity.intPairing_add, WallSanity.intPairing_smul]
      have h2 : (b'.1 - b.1) * intPairing (wallNormal N') (fun i => (b'.2.2 i : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp
      linarith

/-- Proposition 3.8 of the source, on the broken lines: for an exponent
`m₀` in the positive chamber and an end point `Q` in the interior of the positive chamber, on
which the covectors of the basis vectors are positive, a broken line does not bend. -/
theorem bends_eq_nil_of_mem_positiveChamber (hB : ∀ i j : ex, B i j = -B j i)
    (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex)
    (hQ : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) Q)
    (γ : QuantumBrokenLine 𝔇 v m₀ Q) : γ.bends = [] := by
  by_contra hne
  have h : γ.bends = γ.bends.dropLast ++ [γ.bends.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  obtain ⟨N, hN, hb, hle⟩ :=
    exists_wallNormal_nonpos_of_bends_eq_append hm₀ γ _ _ [] h
  have hb0 : (γ.bends.getLast hne).1 < 0 := γ.times_neg _ (List.getLast_mem hne)
  have hpath := path_of_bends_eq_append γ h hb0.le fun c hc => absurd hc List.not_mem_nil
  rw [path_zero] at hpath
  have hexp := intPairing_wallNormal_add_wallExponent_nonneg hB hm₀ N hb
  have hpos := (intPairing_wallNormal_pos hQ N).2 hN
  rw [hpath, WallSanity.intPairing_add, WallSanity.intPairing_smul] at hpos
  have h2 : ((γ.bends.getLast hne).1 - 0) *
      intPairing (wallNormal N) (fun i => ((γ.bends.getLast hne).2.2 i : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp
  linarith

/-- **Proposition 3.8 of the source**: for a skew-symmetric exchange matrix, an end point `Q` in the
interior of the positive chamber and a non-zero exponent `m₀` in the positive chamber, the
theta function of `m₀` is the monomial `z ^ m₀`, in every scattering diagram: the cluster
monomials of the initial seed are theta functions. -/
theorem quantumTheta_of_mem_positiveChamber (hB : ∀ i j : ex, B i j = -B j i)
    (𝔇 : ScatteringDiagram B k) (v : kˣ) (hm : m₀ ≠ 0)
    (hm₀ : (fun i => (m₀ i : ℝ)) ∈ positiveChamber ex)
    (hQ : ∀ j : ex, 0 < intPairing (wallNormal (Finsupp.single j 1)) Q) (a : ι → ℤ) :
    𝔇.quantumTheta v Q m₀ a = if a = m₀ then 1 else 0 := by
  have hQs : Q ∉ 𝔇.support := notMem_support_of_pos 𝔇 hQ
  have hs : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ 𝔇.singularLocus := by
    intro t ht hmem
    refine notMem_support_of_pos 𝔇 (fun j => ?_) (DiagramSanity.singularLocus_subset_support 𝔇 hmem)
    have h1 : Q - t • (fun i => (m₀ i : ℝ)) = Q + (-t) • fun i => (m₀ i : ℝ) := by
      rw [neg_smul, sub_eq_add_neg]
    rw [h1, WallSanity.intPairing_add, WallSanity.intPairing_smul]
    have h2 : 0 ≤ -t * intPairing (wallNormal (Finsupp.single j 1)) (fun i => (m₀ i : ℝ)) :=
      mul_nonneg (by linarith) ((WallSanity.mem_positiveChamber_iff _).1 hm₀ j)
    linarith [hQ j]
  have huniq : ∀ γ : QuantumBrokenLine 𝔇 v m₀ Q, γ = straight 𝔇 v hm hQs hs :=
    fun γ => eq_of_bends_eq (bends_eq_nil_of_mem_positiveChamber hB hm₀ hQ γ)
  have : Unique (QuantumBrokenLine 𝔇 v m₀ Q) := ⟨⟨straight 𝔇 v hm hQs hs⟩, huniq⟩
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm, finsum_unique, huniq default]
  change (if m₀ = a then (1 : k) else 0) = _
  by_cases h : a = m₀
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-! ### The diagram of type `A₁` -/

section TypeA1

open WallSanity DiagramSanity ConsistentSanity

/-- The support of the wall of type `A₁` is the line `x₁ = 0`. -/
theorem a1Wall_support : a1Wall.support = {x | x 0 = 0} := by
  ext x
  simp [a1Wall, mkWall, wallHyperplane, a1_wallNormal, intPairing_eq_sum]

/-- The support of the diagram of type `A₁` is the line `x₁ = 0`. -/
theorem a1Diagram_support : a1Diagram.support = {x | x 0 = 0} := by
  ext x
  rw [mem_support_iff]
  constructor
  · rintro ⟨W, hW, hx⟩
    rw [show W = a1Wall from hW, a1Wall_support] at hx
    exact hx
  · intro hx
    exact ⟨a1Wall, rfl, by rw [a1Wall_support]; exact hx⟩

/-- The diagram of type `A₁` has no singular point: its wall is a full line. -/
theorem a1Diagram_singularLocus : a1Diagram.singularLocus = ∅ := by
  have h : a1Wall.support = {x : Fin 2 → ℝ | ![1, 0] ⬝ᵥ x = 0 ∧
      ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    rw [a1Wall_support]
    ext x
    simp only [Set.mem_ofPred_eq, vec2_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
  have h1 : a1Diagram.singularLocus = intrinsicFrontier ℝ a1Wall.support :=
    singularLocus_ofFinite_singleton a1Wall
  rw [h1, h, intrinsicFrontier_polyhedralCone (p := ![0, 1]) _ _ (by simp) (by simp)]
  simp

/-- In type `A₁` the exponent of the basis vector is `(0, 1)`. -/
theorem a1_wallExponent : wallExponent a1B a1e = ![0, 1] := by
  funext i
  fin_cases i <;>
    simp [wallExponent, a1B, a1e, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  exact Subsingleton.elim _ _

/-- In type `A₁` the height of `z ^ m` with respect to the wall is `m₁`. -/
theorem a1_wallHeight (m : Fin 2 → ℤ) : wallHeight a1e m = m 0 := by
  rw [wallHeight, a1_wallNormal]
  simp [dotProduct, Fin.sum_univ_two]

/-- The wall of type `A₁`, of degree `1`, is non-trivial from the order `1` on. -/
theorem a1Wall_nontrivialAt_iff (N : ℕ) : a1Wall.NontrivialAt N ↔ 1 ≤ N := by
  have hdeg : a1Wall.normal.degree = 1 := by
    change a1e.degree = 1
    simp [a1e]
  constructor
  · rintro ⟨j, hj, hjN, -⟩
    rw [hdeg] at hjN
    omega
  · intro h
    refine ⟨1, one_pos, by rw [hdeg]; omega, ?_⟩
    change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp

/-- In type `A₁`, at a point of the wall, the coefficient of the `j`-th term of the crossing of
`z ^ m` is `v ^ (j * m₁)` times the coefficient of `X ^ j` in the product of the wall, for
`j ≥ 1`. -/
theorem a1_bendCoeff (v : ℚˣ) {x : Fin 2 → ℝ} (hx : x 0 = 0) (m : Fin 2 → ℤ) {j : ℕ}
    (hj : 0 < j) :
    a1Diagram.bendCoeff v x a1e m j = ((v ^ ((j : ℤ) * m 0) : ℚˣ) : ℚ) *
      PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m 0)) := by
  unfold ScatteringDiagram.bendCoeff
  rw [a1_wallHeight]
  congr 2
  have hp : ∀ W : Wall a1B ℚ,
      (W ∈ a1Diagram.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * a1e.degree)) =
        (W ∈ ({a1Wall} : Set (Wall a1B ℚ))) := by
    intro W
    refine propext ⟨fun h => h.1, fun h => ?_⟩
    have hW : W = a1Wall := h
    refine ⟨h, by rw [hW, a1Wall_support]; exact hx, ?_⟩
    rw [hW, a1Wall_nontrivialAt_iff]
    have : a1e.degree = 1 := by simp [a1e]
    rw [this]
    omega
  rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl, finprod_mem_singleton]
  rfl

/-- In type `A₁` no exponent `p*(n)` has a first coordinate. -/
theorem a1_wallExponent_apply_zero (n : ↥({0} : Finset (Fin 2)) →₀ ℕ) :
    wallExponent a1B n 0 = 0 := by
  simp [wallExponent, a1B, Matrix.mulVec, dotProduct]

/-- A bent line of type `A₁`: for an exponent `m₀` and an end point `Q` such that the line
with velocity `-m₀` that ends at `Q` has crossed the wall before, at the time
`Q 0 / m₀ 0 < 0`, the line comes from the other side of the wall with velocity `-m₀`, bends on
the wall, where it takes the `j`-th term of the crossing, and goes on to `Q` with the exponent
`m₀ + j (0, 1)`. -/
noncomputable def a1Bent (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (h : Q 0 / (m₀ 0 : ℝ) < 0) {j : ℕ} (hj : 0 < j)
    (hc : PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) ≠ 0) :
    QuantumBrokenLine a1Diagram v m₀ Q where
  bends := [(Q 0 / m₀ 0, ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
    PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)), m₀ + j • ![0, 1])]
  initial_ne_zero := by
    intro h0
    rw [h0] at h
    simp at h
  endpoint_notMem := by
    rw [a1Diagram_support]
    intro h0
    rw [show Q 0 = 0 from h0, zero_div] at h
    exact lt_irrefl 0 h
  times_increasing := List.pairwise_singleton _ _
  times_neg := by
    intro b hb
    rw [List.mem_singleton.1 hb]
    exact h
  bend_rule := by
    rw [List.isChain_pair]
    have hm0 : ((m₀ 0 : ℤ) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h
      exact lt_irrefl 0 h
    have hx : brokenPath m₀ (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(Q 0 / m₀ 0, ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
          PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)), m₀ + j • ![0, 1])])
        Q (Q 0 / m₀ 0) 0 = 0 := by
      rw [brokenPath_apply_of_forall_eq m₀ _ Q _ 0, div_mul_cancel₀ _ hm0, sub_self]
      intro b hb
      rw [List.map_singleton, List.mem_singleton] at hb
      rw [hb]
      change m₀ 0 + j • (![0, 1] : Fin 2 → ℤ) 0 = m₀ 0
      simp
    refine ⟨fun h' => ?_, a1e, fun W hW _ => by rw [show W = a1Wall from hW]; rfl, j, hj, ?_, ?_,
      mul_ne_zero (Units.ne_zero _) hc⟩
    · have h1 := congrFun h' 1
      simp at h1
      omega
    · rw [a1_wallExponent]
    · rw [one_mul, a1_bendCoeff v hx m₀ hj]
  avoids_singularLocus := by
    intro t _
    rw [a1Diagram_singularLocus]
    exact Set.notMem_empty _

/-- The bent line of type `A₁` ends with the exponent `m₀ + j (0, 1)` and with the coefficient
of the `j`-th term of the crossing. -/
theorem a1Bent_final (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (h : Q 0 / (m₀ 0 : ℝ) < 0)
    {j : ℕ} (hj : 0 < j)
    (hc : PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) ≠ 0) :
    (a1Bent v h hj hc).finalExponent = m₀ + j • ![0, 1] ∧
      (a1Bent v h hj hc).finalCoeff = ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
        PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) :=
  ⟨rfl, rfl⟩

/-- The broken lines of type `A₁`: a broken line is straight, or it bends once, at the time
at which it crosses the wall, where it takes a term of the crossing. -/
theorem a1_bends (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (γ : QuantumBrokenLine a1Diagram v m₀ Q) :
    γ.bends = [] ∨ ∃ j : ℕ, 0 < j ∧ γ.bends = [(Q 0 / m₀ 0, ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
      PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)), m₀ + j • ![0, 1])] := by
  have hQ : Q 0 ≠ 0 := by
    have := γ.endpoint_notMem
    rwa [a1Diagram_support] at this
  have hwall : ∀ b ∈ γ.bends, γ.path b.1 0 = 0 := by
    intro b hb
    have h1 := path_mem_support_of_mem_bends γ hb
    rwa [a1Diagram_support] at h1
  have htime : ∀ b ∈ γ.bends, b.1 = Q 0 / m₀ 0 := by
    intro b hb
    have h2 : γ.path b.1 0 = Q 0 - b.1 * m₀ 0 :=
      path_apply_of_wallExponent_apply_eq_zero γ 0 a1_wallExponent_apply_zero b.1
    have h3 : Q 0 - b.1 * m₀ 0 = 0 := by rw [← h2]; exact hwall b hb
    have hm : ((m₀ 0 : ℤ) : ℝ) ≠ 0 := by
      intro h
      rw [h, mul_zero, sub_zero] at h3
      exact hQ h3
    rw [eq_div_iff hm]
    linarith
  cases hb : γ.bends with
  | nil => exact Or.inl rfl
  | cons b l =>
    right
    have hbmem : b ∈ γ.bends := by rw [hb]; exact List.mem_cons_self
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons c l' =>
        exfalso
        have hinc := γ.times_increasing
        rw [hb, List.pairwise_cons] at hinc
        have h1 := hinc.1 c List.mem_cons_self
        rw [htime b hbmem, htime c (by rw [hb]; simp)] at h1
        exact lt_irrefl _ h1
    subst hl
    have hx := hwall b hbmem
    unfold QuantumBrokenLine.path at hx
    have hrule := γ.bend_rule
    rw [hb] at hx hrule
    rw [List.isChain_pair] at hrule
    obtain ⟨-, n, hn, j, hj, hm', hc, -⟩ := hrule
    have hn' : a1e = n := hn a1Wall rfl (by rw [a1Wall_support]; exact hx)
    subst hn'
    rw [a1_wallExponent] at hm'
    rw [one_mul, a1_bendCoeff v hx m₀ hj] at hc
    exact ⟨j, hj, congrArg (fun x => [x]) (Prod.ext (htime b hbmem) (Prod.ext hc hm'))⟩

/-- In type `A₁` a line that has not crossed the wall does not bend: this is so when the
exponent has first coordinate `0`, or of the sign of the first coordinate of the end point. -/
theorem a1_bends_eq_nil_of_div_nonneg (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (h : 0 ≤ Q 0 / (m₀ 0 : ℝ)) (γ : QuantumBrokenLine a1Diagram v m₀ Q) : γ.bends = [] := by
  rcases a1_bends v γ with h' | ⟨j, -, h'⟩
  · exact h'
  · exfalso
    have h1 := γ.times_neg _ (by rw [h']; exact List.mem_cons_self)
    exact absurd h1 (not_lt.2 h)

/-- In type `A₁`, for an end point on the positive side of the wall, a line whose exponent has
a non-negative first coordinate never meets the wall, so it does not bend. -/
theorem a1_bends_eq_nil_of_nonneg (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : 0 ≤ m₀ 0)
    (hQ : 0 < Q 0) (γ : QuantumBrokenLine a1Diagram v m₀ Q) : γ.bends = [] :=
  a1_bends_eq_nil_of_div_nonneg v (div_nonneg hQ.le (Int.cast_nonneg hm)) γ

/-- The final monomial of a broken line of type `A₁`: `z ^ m₀` if the line is straight, and
the `j`-th term of the crossing of `z ^ m₀` if it bends. -/
theorem a1_final (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (γ : QuantumBrokenLine a1Diagram v m₀ Q) :
    (γ.bends = [] ∧ γ.finalExponent = m₀ ∧ γ.finalCoeff = 1) ∨
      ∃ j : ℕ, 0 < j ∧ γ.bends = [(Q 0 / m₀ 0, ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
        PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)), m₀ + j • ![0, 1])] ∧
        γ.finalExponent = m₀ + j • ![0, 1] ∧ γ.finalCoeff = ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
          PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) := by
  rcases a1_bends v γ with h | ⟨j, hj, h⟩
  · left
    refine ⟨h, ?_, ?_⟩ <;> simp [QuantumBrokenLine.finalExponent, QuantumBrokenLine.finalCoeff, h]
  · right
    refine ⟨j, hj, h, ?_, ?_⟩ <;> simp [QuantumBrokenLine.finalExponent, QuantumBrokenLine.finalCoeff, h]

/-- The exponents `m₀ + j (0, 1)` are different for different `j`. -/
theorem a1_add_nsmul_injective (m₀ : Fin 2 → ℤ) {i j : ℕ}
    (h : m₀ + i • (![0, 1] : Fin 2 → ℤ) = m₀ + j • ![0, 1]) : i = j := by
  have h1 := congrFun h 1
  simp at h1
  exact h1

/-- **The theta functions of type `A₁`** for an end point `Q` and an exponent `m₀` such that
the line with velocity `-m₀` that ends at `Q` has crossed the wall, which means that the first
coordinates of `Q` and `m₀` have opposite signs: the coefficient of `z ^ (m₀ + j (0, 1))` is
that of the `j`-th term of the crossing of `z ^ m₀`, the coefficient of `X ^ j` in the product
of the wall, times `v ^ (j * m₀ 0)`. -/
theorem a1_theta_add_nsmul_of_div_neg (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (h : Q 0 / (m₀ 0 : ℝ) < 0) (j : ℕ) :
    a1Diagram.quantumTheta v Q m₀ (m₀ + j • ![0, 1]) = ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
      PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) := by
  have hm₀ : m₀ ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hQ0 : Q 0 ≠ 0 := by
    intro h0
    rw [h0, zero_div] at h
    exact lt_irrefl 0 h
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm₀]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hs : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ a1Diagram.singularLocus :=
      fun t _ => by rw [a1Diagram_singularLocus]; exact Set.notMem_empty _
    have hQs : Q ∉ a1Diagram.support := by rw [a1Diagram_support]; exact hQ0
    rw [finsum_eq_single _ (straight a1Diagram v hm₀ hQs hs)]
    · have h0 : PowerSeries.coeff 0 (wallFactor v (1 + PowerSeries.X : PowerSeries ℚ) (m₀ 0)) =
          1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact constantCoeff_wallFactor v (by simp) (m₀ 0)
      rw [h0, zero_smul, add_zero, if_pos (straight_path a1Diagram v hm₀ hQs hs 0).2.2,
        (straight_path a1Diagram v hm₀ hQs hs 0).2.1]
      simp
    · intro γ hγ
      rcases a1_final v γ with ⟨h, -, -⟩ | ⟨i, hi, -, he, -⟩
      · exact absurd (eq_of_bends_eq h) hγ
      · rw [if_neg]
        rw [he]
        intro h
        have := a1_add_nsmul_injective m₀ h
        omega
  · by_cases hc : PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X : PowerSeries ℚ)
        (m₀ 0)) = 0
    · rw [hc, mul_zero]
      apply finsum_eq_zero_of_forall_eq_zero
      intro γ
      rcases a1_final v γ with ⟨-, he, -⟩ | ⟨i, hi, -, he, hcoef⟩
      · rw [if_neg]
        rw [he]
        intro h
        have := a1_add_nsmul_injective m₀ (i := 0) (j := j) (by simpa using h)
        omega
      · by_cases hij : i = j
        · subst hij
          rw [if_pos he, hcoef, hc, mul_zero]
        · rw [if_neg]
          rw [he]
          exact fun h => hij (a1_add_nsmul_injective m₀ h)
    · rw [finsum_eq_single _ (a1Bent v h hj hc)]
      · rw [if_pos (a1Bent_final v h hj hc).1, (a1Bent_final v h hj hc).2]
      · intro γ hγ
        rcases a1_final v γ with ⟨-, he, -⟩ | ⟨i, hi, hb, he, -⟩
        · rw [if_neg]
          rw [he]
          intro h
          have := a1_add_nsmul_injective m₀ (i := 0) (j := j) (by simpa using h)
          omega
        · by_cases hij : i = j
          · subst hij
            exact absurd (eq_of_bends_eq hb) hγ
          · rw [if_neg]
            rw [he]
            exact fun h => hij (a1_add_nsmul_injective m₀ h)

/-- The theta functions of type `A₁` for an end point `Q` on the positive side of the wall and
an exponent `m₀` with negative first coordinate: the line comes from the negative side. -/
theorem a1_theta_add_nsmul (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : m₀ 0 < 0)
    (hQ : 0 < Q 0) (j : ℕ) :
    a1Diagram.quantumTheta v Q m₀ (m₀ + j • ![0, 1]) = ((v ^ ((j : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
      PowerSeries.coeff j (wallFactor v (1 + PowerSeries.X) (m₀ 0)) :=
  a1_theta_add_nsmul_of_div_neg v (div_neg_of_pos_of_neg hQ (Int.cast_lt_zero.2 hm)) j

/-- The theta function of type `A₁` has no other terms: the coefficient of `z ^ a` is `0`
unless `a` is `m₀ + j (0, 1)` for some `j`. -/
theorem a1_theta_eq_zero (v : ℚˣ) {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) (Q : Fin 2 → ℝ)
    {a : Fin 2 → ℤ} (ha : ∀ j : ℕ, a ≠ m₀ + j • ![0, 1]) : a1Diagram.quantumTheta v Q m₀ a = 0 := by
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm]
  apply finsum_eq_zero_of_forall_eq_zero
  intro γ
  rw [if_neg]
  rcases a1_final v γ with ⟨-, he, -⟩ | ⟨i, -, -, he, -⟩
  · rw [he]
    intro h
    exact ha 0 (by simp [← h])
  · rw [he]
    exact fun h => ha i h.symm

/-- In type `A₁`, when the line with velocity `-m₀` that ends at `Q` has not crossed the wall,
the theta function of `m₀ ≠ 0` at `Q` is the monomial `z ^ m₀`. -/
theorem a1_theta_of_div_nonneg (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : m₀ ≠ 0)
    (hQ : Q 0 ≠ 0) (h : 0 ≤ Q 0 / (m₀ 0 : ℝ)) (a : Fin 2 → ℤ) :
    a1Diagram.quantumTheta v Q m₀ a = if a = m₀ then 1 else 0 := by
  have hs : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (m₀ i : ℝ)) ∉ a1Diagram.singularLocus :=
    fun t _ => by rw [a1Diagram_singularLocus]; exact Set.notMem_empty _
  have hQs : Q ∉ a1Diagram.support := by rw [a1Diagram_support]; exact hQ
  have huniq : ∀ γ : QuantumBrokenLine a1Diagram v m₀ Q, γ = straight a1Diagram v hm hQs hs :=
    fun γ => eq_of_bends_eq (a1_bends_eq_nil_of_div_nonneg v h γ)
  have : Unique (QuantumBrokenLine a1Diagram v m₀ Q) := ⟨⟨straight a1Diagram v hm hQs hs⟩, huniq⟩
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm, finsum_unique, huniq default]
  change (if m₀ = a then (1 : ℚ) else 0) = _
  by_cases h' : a = m₀
  · rw [if_pos h', if_pos h'.symm]
  · rw [if_neg h', if_neg (Ne.symm h')]

/-- Proposition 3.8 of the source in type `A₁`: for an end point `Q` in the interior of the
positive chamber and a non-zero exponent `m₀` in the positive chamber, the theta function is
the monomial `z ^ m₀`. -/
theorem a1_theta_of_nonneg (v : ℚˣ) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : m₀ ≠ 0)
    (hm0 : 0 ≤ m₀ 0) (hQ : 0 < Q 0) (a : Fin 2 → ℤ) :
    a1Diagram.quantumTheta v Q m₀ a = if a = m₀ then 1 else 0 :=
  a1_theta_of_div_nonneg v hm hQ.ne' (div_nonneg hQ.le (Int.cast_nonneg hm0)) a

/-- The coefficient of `X ^ j` in `(1 + X) ^ n` is the binomial coefficient. -/
theorem coeff_one_add_X_pow (n j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.X : PowerSeries ℚ) ^ n) = n.choose j := by
  have h : (1 + PowerSeries.X : PowerSeries ℚ) ^ n =
      (((1 + Polynomial.X : Polynomial ℚ) ^ n : Polynomial ℚ) : PowerSeries ℚ) := by
    simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- For `v = 1` the theta function of type `A₁` of an exponent `m₀` with first coordinate
`-s < 0`, at a point of the positive side of the wall, is `z ^ m₀ (1 + z ^ (0, 1)) ^ s`: its
coefficients are the binomial coefficients. -/
theorem a1_theta_one_units {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ} (hm : m₀ 0 < 0) (hQ : 0 < Q 0)
    (j : ℕ) : a1Diagram.quantumTheta 1 Q m₀ (m₀ + j • ![0, 1]) = (m₀ 0).natAbs.choose j := by
  rw [a1_theta_add_nsmul 1 hm hQ j, wallFactor_one_units, coeff_one_add_X_pow]
  simp

/-- The theta function of the exponent `(-2, 0)` in type `A₁`, for `v = 1`, is
`z ^ (-2, 0) + 2 z ^ (-2, 1) + z ^ (-2, 2)`, the square of the theta function of `(-1, 0)`. -/
theorem a1_theta_neg_two {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    a1Diagram.quantumTheta 1 Q ![-2, 0] ![-2, 0] = 1 ∧ a1Diagram.quantumTheta 1 Q ![-2, 0] ![-2, 1] = 2 ∧
      a1Diagram.quantumTheta 1 Q ![-2, 0] ![-2, 2] = 1 := by
  have h := a1_theta_one_units (m₀ := ![-2, 0]) (Q := Q) (by simp) hQ
  have e0 : (![-2, 0] : Fin 2 → ℤ) + 0 • ![0, 1] = ![-2, 0] := by simp
  have e1 : (![-2, 0] : Fin 2 → ℤ) + 1 • ![0, 1] = ![-2, 1] := by simp
  have e2 : (![-2, 0] : Fin 2 → ℤ) + 2 • ![0, 1] = ![-2, 2] := by simp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp
  · rw [h1]
    simp
  · rw [h2]
    simp

/-- For every quantum parameter, at a point `Q` of the positive side of the wall, the theta
function of the exponent `(-1, 0)` is `z ^ (-1, 0) + z ^ (-1, 1)`, the sum of the monomials of
the straight line and of the line that bends on the wall. In the variables `A₁ = z ^ (1, 0)`
and `A₂ = z ^ (0, 1)` it is `(1 + A₂) / A₁`, the form of the cluster variable obtained by
mutation in type `A₁`. -/
theorem a1_theta_neg_one (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) (a : Fin 2 → ℤ) :
    a1Diagram.quantumTheta v Q ![-1, 0] a = if a = ![-1, 0] ∨ a = ![-1, 1] then 1 else 0 := by
  have hm : (![-1, 0] : Fin 2 → ℤ) 0 < 0 := by simp
  have hm0 : (![-1, 0] : Fin 2 → ℤ) 0 = -1 := by simp
  have e0 : (![-1, 0] : Fin 2 → ℤ) + 0 • ![0, 1] = ![-1, 0] := by simp
  have e1 : (![-1, 0] : Fin 2 → ℤ) + 1 • ![0, 1] = ![-1, 1] := by simp
  have hne : (![-1, 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  by_cases ha : ∃ j : ℕ, a = ![-1, 0] + j • ![0, 1]
  · obtain ⟨j, rfl⟩ := ha
    rw [a1_theta_add_nsmul v hm hQ j, hm0, wallFactor_neg_one, PowerSeries.coeff_rescale,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases j with _ | _ | j
    · rw [if_pos (Or.inl e0)]
      simp
    · rw [if_pos (Or.inr e1)]
      simp
    · have h0 : ¬ (j + 1 + 1 = 0) := by omega
      have h1 : ¬ (j + 1 + 1 = 1) := by omega
      rw [if_neg h0, if_neg h1, add_zero, mul_zero, mul_zero, if_neg]
      rintro (h | h)
      · have := a1_add_nsmul_injective _ (h.trans e0.symm)
        omega
      · have := a1_add_nsmul_injective _ (h.trans e1.symm)
        omega
  · rw [a1_theta_eq_zero v hne Q fun j hj => ha ⟨j, hj⟩, if_neg]
    rintro (h | h)
    · exact ha ⟨0, h.trans e0.symm⟩
    · exact ha ⟨1, h.trans e1.symm⟩

/-- There are broken lines that bend: the line of type `A₁` for the exponent `(-1, 0)` that
ends at `(1, 0)`. -/
theorem exists_brokenLine_bends_ne_nil :
    ∃ (ι : Type) (_ : Fintype ι) (ex : Finset ι) (B : Matrix ι ex ℤ)
      (𝔇 : ScatteringDiagram B ℚ) (v : ℚˣ) (m₀ : ι → ℤ) (Q : ι → ℝ)
      (γ : QuantumBrokenLine 𝔇 v m₀ Q), γ.bends ≠ [] := by
  have hc : PowerSeries.coeff 1 (wallFactor (1 : ℚˣ) (1 + PowerSeries.X : PowerSeries ℚ)
      ((![-1, 0] : Fin 2 → ℤ) 0)) ≠ 0 := by
    rw [wallFactor_one_units, coeff_one_add_X_pow]
    simp
  exact ⟨Fin 2, inferInstance, {0}, a1B, a1Diagram, 1, ![-1, 0], ![1, 0],
    a1Bent 1 (by norm_num) one_pos hc, by simp [a1Bent]⟩

/-- A quantum value in type `A₁`: for every quantum parameter `v`, the theta function of the
exponent `(-2, 0)` at a point of the positive side of the wall is
`z ^ (-2, 0) + (v + v⁻¹) z ^ (-2, 1) + z ^ (-2, 2)`. Its coefficients are the quantum binomial
coefficients, which do not change when `v` is replaced by `v⁻¹`. -/
theorem a1_theta_neg_two_quantum (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    a1Diagram.quantumTheta v Q ![-2, 0] ![-2, 0] = 1 ∧
      a1Diagram.quantumTheta v Q ![-2, 0] ![-2, 1] = (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) ∧
      a1Diagram.quantumTheta v Q ![-2, 0] ![-2, 2] = 1 := by
  have hm : (![-2, 0] : Fin 2 → ℤ) 0 < 0 := by simp
  have hm0 : (![-2, 0] : Fin 2 → ℤ) 0 = -2 := by simp
  have e0 : (![-2, 0] : Fin 2 → ℤ) + 0 • ![0, 1] = ![-2, 0] := by simp
  have e1 : (![-2, 0] : Fin 2 → ℤ) + 1 • ![0, 1] = ![-2, 1] := by simp
  have e2 : (![-2, 0] : Fin 2 → ℤ) + 2 • ![0, 1] = ![-2, 2] := by simp
  have hw : wallFactor v (1 + PowerSeries.X : PowerSeries ℚ) (-2) =
      1 + PowerSeries.C ((v : ℚ) + (v : ℚ) ^ 3) * PowerSeries.X +
        PowerSeries.C ((v : ℚ) ^ 4) * PowerSeries.X ^ 2 := by
    have h : (-2 : ℤ).natAbs = 2 := rfl
    simp only [wallFactor, h, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_add,
      map_one, PowerSeries.rescale_X]
    norm_num
    ring
  have hz : ∀ n : ℕ, ((v ^ (-(n : ℤ)) : ℚˣ) : ℚ) = ((v : ℚ) ^ n)⁻¹ := by
    intro n
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hv : (v : ℚ) ≠ 0 := v.ne_zero
  have h := a1_theta_add_nsmul v hm hQ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [e0, hm0, hw] at h0
  rw [e1, hm0, hw, show ((1 : ℕ) : ℤ) * -2 = -((2 : ℕ) : ℤ) by norm_num, hz] at h1
  rw [e2, hm0, hw, show ((2 : ℕ) : ℤ) * -2 = -((4 : ℕ) : ℤ) by norm_num, hz] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    simp
  · rw [h1, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      Units.val_inv_eq_inv_val]
    simp only [one_ne_zero, if_false, if_true, zero_add, mul_one]
    norm_num
    field_simp
    ring
  · rw [h2, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    norm_num

/-- The wall-crossing automorphism of the wall of type `A₁`: the coefficient of
`z ^ (m + i (0, 1))` in the image of `z ^ m` is `v ^ (i * m 0)` times the coefficient of
`X ^ i` in the crossing series of the height `m 0`. -/
theorem a1Wall_coeff_crossing (v : ℚˣ) (σ : SignType) (m : Fin 2 → ℤ) (i : ℕ) :
    MvPowerSeries.coeff (i • a1e) (a1Wall.crossing v σ m) =
      ((v ^ ((i : ℤ) * m 0) : ℚˣ) : ℚ) *
        PowerSeries.coeff i (crossingSeries v (1 + PowerSeries.X) (m 0) σ) := by
  have h := coeff_crossing_nsmul a1Wall v σ m i
  rw [show a1Wall.normal = a1e from rfl, a1_wallHeight,
    show a1Wall.series = 1 + PowerSeries.X from rfl] at h
  exact h

/-- The first coordinate of the exponents `m₀ + i (0, 1)`. -/
theorem a1_add_nsmul_apply_zero (m₀ : Fin 2 → ℤ) (i : ℕ) :
    (m₀ + i • (![0, 1] : Fin 2 → ℤ)) 0 = m₀ 0 := by
  simp

/-- The image under a crossing of the wall of type `A₁` of a theta function that is the
monomial `z ^ m₀`. -/
theorem a1_sum_crossing_of_monomial (v : ℚˣ) (σ : SignType) {m₀ : Fin 2 → ℤ} {Q : Fin 2 → ℝ}
    (hθ : ∀ a : Fin 2 → ℤ, a1Diagram.quantumTheta v Q m₀ a = if a = m₀ then 1 else 0) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, a1Diagram.quantumTheta v Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e) (a1Wall.crossing v σ (m₀ + p.1 • ![0, 1])) =
      ((v ^ ((n : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
        PowerSeries.coeff n (crossingSeries v (1 + PowerSeries.X) (m₀ 0) σ) := by
  rw [Finset.sum_eq_single (0, n)]
  · rw [hθ, if_pos (by simp), one_mul, a1Wall_coeff_crossing, a1_add_nsmul_apply_zero]
  · intro p hp hne
    have hp1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.mem_antidiagonal.1 hp
      exact Prod.ext h0 (by rw [h0, zero_add] at this; exact this)
    rw [hθ, if_neg, zero_mul]
    intro h
    exact hp1 (a1_add_nsmul_injective m₀ (i := p.1) (j := 0) (by simpa using h))
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (zero_add n)) h

/-- The exponents `m₀ + i (0, 1)` with `i ≠ 0` are different from `m₀`. -/
theorem a1_ite_add_nsmul (m₀ : Fin 2 → ℤ) (i : ℕ) :
    (if m₀ + i • (![0, 1] : Fin 2 → ℤ) = m₀ then (1 : ℚ) else 0) = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos (by rw [hi]; simp)]
  · rw [if_neg hi, if_neg]
    intro h
    exact hi (a1_add_nsmul_injective m₀ (i := i) (j := 0) (by simpa using h))

/-- Theorem 3.5 of the source in type `A₁`, when the line to `Q'` has crossed the wall and the
line to `Q` has not: the theta function at `Q` is `z ^ m₀`, and its image under the crossing
of the wall in the direction of the line is the theta function at `Q'`. -/
theorem a1_theta_crossing_of_ne (v : ℚˣ) {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) {Q Q' : Fin 2 → ℝ}
    (hQ : Q 0 ≠ 0) (h : 0 ≤ Q 0 / (m₀ 0 : ℝ)) (h' : Q' 0 / (m₀ 0 : ℝ) < 0) {σ : SignType}
    (hσ : σ ≠ SignType.sign (m₀ 0)) (n : ℕ) :
    a1Diagram.quantumTheta v Q' m₀ (m₀ + n • ![0, 1]) =
      ∑ p ∈ Finset.antidiagonal n, a1Diagram.quantumTheta v Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e) (a1Wall.crossing v σ (m₀ + p.1 • ![0, 1])) := by
  rw [a1_sum_crossing_of_monomial v _ (a1_theta_of_div_nonneg v hm hQ h) n,
    crossingSeries_of_ne v _ _ hσ]
  exact a1_theta_add_nsmul_of_div_neg v h' n

/-- Theorem 3.5 of the source in type `A₁`, when the line to `Q` has crossed the wall and the
line to `Q'` has not: the crossing of the wall against the direction of the line maps the
theta function at `Q` back to the monomial `z ^ m₀`, the theta function at `Q'`. -/
theorem a1_theta_crossing_of_eq (v : ℚˣ) {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) {Q Q' : Fin 2 → ℝ}
    (hQ' : Q' 0 ≠ 0) (h : Q 0 / (m₀ 0 : ℝ) < 0) (h' : 0 ≤ Q' 0 / (m₀ 0 : ℝ)) (n : ℕ) :
    a1Diagram.quantumTheta v Q' m₀ (m₀ + n • ![0, 1]) =
      ∑ p ∈ Finset.antidiagonal n, a1Diagram.quantumTheta v Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e)
          (a1Wall.crossing v (SignType.sign (m₀ 0)) (m₀ + p.1 • ![0, 1])) := by
  have hf : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  rw [a1_theta_of_div_nonneg v hm hQ' h', a1_ite_add_nsmul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      a1Diagram.quantumTheta v Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e)
          (a1Wall.crossing v (SignType.sign (m₀ 0)) (m₀ + p.1 • ![0, 1])) =
      ((v ^ ((n : ℤ) * m₀ 0) : ℚˣ) : ℚ) *
        (PowerSeries.coeff p.1 (wallFactor v (1 + PowerSeries.X) (m₀ 0)) *
          PowerSeries.coeff p.2
            (crossingSeries v (1 + PowerSeries.X) (m₀ 0) (SignType.sign (m₀ 0)))) := by
    intro p hp
    have hn : (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by
      rw [← Finset.mem_antidiagonal.1 hp]
      push_cast
      rfl
    rw [a1_theta_add_nsmul_of_div_neg v h, a1Wall_coeff_crossing, a1_add_nsmul_apply_zero,
      hn, add_mul, zpow_add, Units.val_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← PowerSeries.coeff_mul,
    mul_comm (wallFactor v (1 + PowerSeries.X : PowerSeries ℚ) (m₀ 0)),
    crossingSeries_sign_mul_wallFactor v hf, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, hn0]
    simp
  · rw [if_neg hn0, mul_zero]

/-- **Theorem 3.5 of the source in type `A₁`**: the theta functions at two end points `Q` and
`Q'` on different sides of the wall are exchanged by the wall-crossing automorphism. The theta
function of `m₀` at `Q'` is the image of the theta function at `Q` under the crossing of the
wall towards the side of `Q'`: the coefficient of `z ^ (m₀ + n (0, 1))` at `Q'` is the sum over
`i + j = n` of the coefficient of `z ^ (m₀ + i (0, 1))` at `Q` times the coefficient of
`z ^ (m₀ + i (0, 1) + j (0, 1))` in the image of `z ^ (m₀ + i (0, 1))`. -/
theorem a1_theta_crossing (v : ℚˣ) {m₀ : Fin 2 → ℤ} (hm : m₀ ≠ 0) {Q Q' : Fin 2 → ℝ}
    (hQ : Q 0 * Q' 0 < 0) (n : ℕ) :
    a1Diagram.quantumTheta v Q' m₀ (m₀ + n • ![0, 1]) =
      ∑ p ∈ Finset.antidiagonal n, a1Diagram.quantumTheta v Q m₀ (m₀ + p.1 • ![0, 1]) *
        MvPowerSeries.coeff (p.2 • a1e)
          (a1Wall.crossing v (SignType.sign (Q' 0)) (m₀ + p.1 • ![0, 1])) := by
  have hQ0 : Q 0 ≠ 0 := fun h => by rw [h, zero_mul] at hQ; exact lt_irrefl 0 hQ
  have hQ'0 : Q' 0 ≠ 0 := fun h => by rw [h, mul_zero] at hQ; exact lt_irrefl 0 hQ
  rcases lt_trichotomy (m₀ 0) 0 with hs | hs | hs
  · have hsR : ((m₀ 0 : ℤ) : ℝ) < 0 := Int.cast_lt_zero.2 hs
    rcases lt_or_gt_of_ne hQ'0 with hq | hq
    · have hq0 : 0 < Q 0 := pos_of_mul_neg_left hQ hq.le
      rw [sign_neg hq, ← sign_neg hs]
      exact a1_theta_crossing_of_eq v hm hQ'0 (div_neg_of_pos_of_neg hq0 hsR)
        (div_nonneg_of_nonpos hq.le hsR.le) n
    · have hq0 : Q 0 < 0 := neg_of_mul_neg_left hQ hq.le
      exact a1_theta_crossing_of_ne v hm hQ0 (div_nonneg_of_nonpos hq0.le hsR.le)
        (div_neg_of_pos_of_neg hq hsR) (by rw [sign_pos hq, sign_neg hs]; decide) n
  · -- the exponent is parallel to the wall: both theta functions are `z ^ m₀`
    have h0 : Q 0 / ((m₀ 0 : ℤ) : ℝ) = 0 := by rw [hs, Int.cast_zero, div_zero]
    have h0' : Q' 0 / ((m₀ 0 : ℤ) : ℝ) = 0 := by rw [hs, Int.cast_zero, div_zero]
    rw [a1_sum_crossing_of_monomial v _ (a1_theta_of_div_nonneg v hm hQ0 h0.ge) n,
      a1_theta_of_div_nonneg v hm hQ'0 h0'.ge, a1_ite_add_nsmul, hs, crossingSeries_zero,
      PowerSeries.coeff_one]
    simp
  · have hsR : (0 : ℝ) < ((m₀ 0 : ℤ) : ℝ) := Int.cast_pos.2 hs
    rcases lt_or_gt_of_ne hQ'0 with hq | hq
    · have hq0 : 0 < Q 0 := pos_of_mul_neg_left hQ hq.le
      exact a1_theta_crossing_of_ne v hm hQ0 (div_nonneg hq0.le hsR.le)
        (div_neg_of_neg_of_pos hq hsR) (by rw [sign_neg hq, sign_pos hs]; decide) n
    · have hq0 : Q 0 < 0 := neg_of_mul_neg_left hQ hq.le
      rw [sign_pos hq, ← sign_pos hs]
      exact a1_theta_crossing_of_eq v hm hQ'0 (div_neg_of_neg_of_pos hq0 hsR)
        (div_nonneg hq.le hsR.le) n

/-- On the negative side of the wall the roles are exchanged: for every quantum parameter, at a
point `Q` of the negative side, the theta function of `(1, 0)` is `z ^ (1, 0) + z ^ (1, 1)`,
and the theta function of `(-1, 0)` is the monomial `z ^ (-1, 0)`. -/
theorem a1_theta_neg_side (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ : Q 0 < 0) (a : Fin 2 → ℤ) :
    a1Diagram.quantumTheta v Q ![1, 0] a = (if a = ![1, 0] ∨ a = ![1, 1] then 1 else 0) ∧
      a1Diagram.quantumTheta v Q ![-1, 0] a = if a = ![-1, 0] then 1 else 0 := by
  have hm0 : (![1, 0] : Fin 2 → ℤ) 0 = 1 := by simp
  have e0 : (![1, 0] : Fin 2 → ℤ) + 0 • ![0, 1] = ![1, 0] := by simp
  have e1 : (![1, 0] : Fin 2 → ℤ) + 1 • ![0, 1] = ![1, 1] := by simp
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have hne' : (![-1, 0] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  have hd : Q 0 / (((![1, 0] : Fin 2 → ℤ) 0 : ℤ) : ℝ) < 0 := by
    rw [hm0, Int.cast_one, div_one]
    exact hQ
  have hd' : 0 ≤ Q 0 / (((![-1, 0] : Fin 2 → ℤ) 0 : ℤ) : ℝ) := by
    have : (![-1, 0] : Fin 2 → ℤ) 0 = -1 := by simp
    rw [this, Int.cast_neg, Int.cast_one, div_neg, div_one]
    linarith
  refine ⟨?_, a1_theta_of_div_nonneg v hne' hQ.ne hd' a⟩
  by_cases ha : ∃ j : ℕ, a = ![1, 0] + j • ![0, 1]
  · obtain ⟨j, rfl⟩ := ha
    rw [a1_theta_add_nsmul_of_div_neg v hd j, hm0, wallFactor_one, PowerSeries.coeff_rescale,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    rcases j with _ | _ | j
    · rw [if_pos (Or.inl e0)]
      simp
    · rw [if_pos (Or.inr e1)]
      simp
    · have h0 : ¬ (j + 1 + 1 = 0) := by omega
      have h1 : ¬ (j + 1 + 1 = 1) := by omega
      rw [if_neg h0, if_neg h1, add_zero, mul_zero, mul_zero, if_neg]
      rintro (h | h)
      · have := a1_add_nsmul_injective _ (h.trans e0.symm)
        omega
      · have := a1_add_nsmul_injective _ (h.trans e1.symm)
        omega
  · rw [a1_theta_eq_zero v hne Q fun j hj => ha ⟨j, hj⟩, if_neg]
    rintro (h | h)
    · exact ha ⟨0, h.trans e0.symm⟩
    · exact ha ⟨1, h.trans e1.symm⟩

/-! ### Two walls on one hyperplane -/

/-- A second wall on the line `x₁ = 0` of type `A₁`, with the wall function `1 + X ^ 2`. -/
noncomputable def a1WallSq : Wall a1B ℚ :=
  { a1Wall with
    series := 1 + PowerSeries.X ^ 2
    series_constantCoeff := by simp }

/-- The diagram of the two walls on the line `x₁ = 0`, with the wall functions `1 + X` and
`1 + X ^ 2`. -/
noncomputable def a1Double : ScatteringDiagram a1B ℚ :=
  ofFinite {a1Wall, a1WallSq} (Set.toFinite _)

/-- The two walls on the line `x₁ = 0` are different. -/
theorem a1Wall_ne_a1WallSq : a1Wall ≠ a1WallSq := by
  intro h
  have h1 : PowerSeries.coeff 1 a1Wall.series = PowerSeries.coeff 1 a1WallSq.series := by
    rw [← h]
  change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) =
    PowerSeries.coeff 1 (1 + PowerSeries.X ^ 2 : PowerSeries ℚ) at h1
  rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    at h1
  norm_num at h1

/-- The diagram of the two walls on the line `x₁ = 0` has no singular point. -/
theorem a1Double_singularLocus : a1Double.singularLocus = ∅ := by
  have hsupp : ∀ W ∈ a1Double.walls, W.support = a1Wall.support := by
    intro W hW
    rcases hW with rfl | rfl <;> rfl
  have hfr : intrinsicFrontier ℝ a1Wall.support = ∅ :=
    (singularLocus_ofFinite_singleton a1Wall).symm.trans a1Diagram_singularLocus
  have hdim := a1Wall.support_dim
  rw [Fintype.card_fin] at hdim
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rcases hx with hx | hx
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨W, hW, hx⟩ := hx
    rw [hsupp W hW, hfr] at hx
    exact hx
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨W₁, hW₁, W₂, hW₂, -, h⟩ := hx
    rw [hsupp W₁ hW₁, hsupp W₂ hW₂, Set.inter_self, Fintype.card_fin] at h
    omega

/-- Remark 3.2 of the source for two walls through one point: the crossing multiplies by the
product of the factors of both walls. For a monomial of height `-1` this product is
`(1 + v X) (1 + v ^ 2 X ^ 2)`, and the coefficient of its term of order `3`, which neither
factor has, is `1` after the reordering of the monomials. -/
theorem a1Double_bendCoeff (v : ℚˣ) {x : Fin 2 → ℝ} (hx : x 0 = 0) :
    a1Double.bendCoeff v x a1e ![-1, 0] 3 = 1 := by
  have hdeg : a1e.degree = 1 := by simp [a1e]
  have hnt : a1WallSq.NontrivialAt 3 := by
    refine ⟨2, two_pos, ?_, ?_⟩
    · rw [show a1WallSq.normal = a1e from rfl, hdeg]
      norm_num
    · change PowerSeries.coeff 2 (1 + PowerSeries.X ^ 2 : PowerSeries ℚ) ≠ 0
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      norm_num
  have hp : ∀ W : Wall a1B ℚ,
      (W ∈ a1Double.walls ∧ x ∈ W.support ∧ W.NontrivialAt (3 * a1e.degree)) =
        (W ∈ ({a1Wall, a1WallSq} : Set (Wall a1B ℚ))) := by
    intro W
    refine propext ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
    · rcases h with rfl | rfl
      · rw [a1Wall_support]
        exact hx
      · change x ∈ a1Wall.support
        rw [a1Wall_support]
        exact hx
    · rw [hdeg]
      rcases h with rfl | rfl
      · rw [a1Wall_nontrivialAt_iff]
        norm_num
      · exact hnt
  unfold ScatteringDiagram.bendCoeff
  rw [finprod_congr fun W => finprod_congr_Prop (hp W) fun _ => rfl,
    finprod_mem_pair a1Wall_ne_a1WallSq, a1_wallHeight]
  have hprod : wallFactor v a1Wall.series ((![-1, 0] : Fin 2 → ℤ) 0) *
      wallFactor v a1WallSq.series ((![-1, 0] : Fin 2 → ℤ) 0) =
      1 + PowerSeries.C (v : ℚ) * PowerSeries.X + PowerSeries.C ((v : ℚ) ^ 2) * PowerSeries.X ^ 2 +
        PowerSeries.C ((v : ℚ) ^ 3) * PowerSeries.X ^ 3 := by
    have h0 : (![-1, 0] : Fin 2 → ℤ) 0 = -1 := by simp
    rw [h0, wallFactor_neg_one, wallFactor_neg_one, show a1Wall.series = 1 + PowerSeries.X from rfl,
      show a1WallSq.series = 1 + PowerSeries.X ^ 2 from rfl]
    simp only [map_add, map_one, map_pow, PowerSeries.rescale_X]
    ring
  rw [hprod]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow]
  norm_num

/-- A broken line that bends on two walls at once: in the diagram of the two walls on the line
`x₁ = 0`, for an end point on the positive side, there is a broken line for the exponent
`(-1, 0)` whose final monomial is `z ^ (-1, 3)`, the product of the term `X` of the first wall
and the term `X ^ 2` of the second wall. -/
theorem exists_brokenLine_two_walls (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ : 0 < Q 0) :
    ∃ γ : QuantumBrokenLine a1Double v ![-1, 0] Q, γ.finalExponent = ![-1, 3] ∧ γ.finalCoeff = 1 := by
  have hx : brokenPath ![-1, 0] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
      [(-Q 0, 1, ![-1, 3])]) Q (-Q 0) 0 = 0 := by
    simp [brokenPath]
  refine ⟨{ bends := [(-Q 0, 1, ![-1, 3])]
            initial_ne_zero := fun h => by
              have := congrFun h 0
              simp at this
            endpoint_notMem := ?_
            times_increasing := List.pairwise_singleton _ _
            times_neg := ?_
            bend_rule := ?_
            avoids_singularLocus := ?_ }, rfl, rfl⟩
  · rw [mem_support_iff]
    rintro ⟨W, hW, hxW⟩
    have : Q ∈ a1Wall.support := by
      rcases hW with rfl | rfl <;> exact hxW
    rw [a1Wall_support] at this
    exact hQ.ne' this
  · intro b hb
    rw [List.mem_singleton.1 hb]
    change -Q 0 < 0
    linarith
  · rw [List.isChain_pair]
    refine ⟨fun h => ?_, a1e, fun W hW _ => by rcases hW with rfl | rfl <;> rfl, 3, by norm_num,
      ?_, ?_, one_ne_zero⟩
    · have := congrFun h 1
      simp at this
    · rw [a1_wallExponent]
      funext i
      fin_cases i <;> simp
    · rw [a1Double_bendCoeff v hx, mul_one]
  · intro t _
    rw [a1Double_singularLocus]
    exact Set.notMem_empty _

/-- With the first wall alone there is no such line: no broken line of type `A₁` for the
exponent `(-1, 0)` has the final exponent `(-1, 3)`. -/
theorem a1_finalExponent_ne (v : ℚˣ) {Q : Fin 2 → ℝ} (γ : QuantumBrokenLine a1Diagram v ![-1, 0] Q) :
    γ.finalExponent ≠ ![-1, 3] := by
  have e3 : (![-1, 0] : Fin 2 → ℤ) + 3 • ![0, 1] = ![-1, 3] := by
    funext i
    fin_cases i <;> simp
  rcases a1_final v γ with ⟨-, he, -⟩ | ⟨j, -, hb, he, -⟩
  · rw [he]
    intro h
    have := congrFun h 1
    simp at this
  · rw [he, ← e3]
    intro h
    have hj : j = 3 := a1_add_nsmul_injective _ h
    subst hj
    have hc := coeff_ne_zero_of_mem_bends γ (b := _) (by rw [hb]; exact List.mem_cons_self)
    apply hc
    have h0 : (![-1, 0] : Fin 2 → ℤ) 0 = -1 := by simp
    change ((v ^ (((3 : ℕ) : ℤ) * (![-1, 0] : Fin 2 → ℤ) 0) : ℚˣ) : ℚ) *
      PowerSeries.coeff 3 (wallFactor v (1 + PowerSeries.X) ((![-1, 0] : Fin 2 → ℤ) 0)) = 0
    rw [h0, wallFactor_neg_one, PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X]
    norm_num

end TypeA1

/-! ### The diagram of type `A₂` -/

section TypeA2

open WallSanity DiagramSanity ConsistentSanity

/-- The coefficient of a term of a crossing at a point through which the diagram has only one
wall that contributes to this term: the product is the product of that wall. -/
theorem bendCoeff_of_forall_iff {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    {k : Type*} [CommRing k] (𝔇 : ScatteringDiagram B k) (v : kˣ)
    {x : ι → ℝ} {n : ex →₀ ℕ} {j : ℕ} (W : Wall B k)
    (hW : ∀ W' : Wall B k,
      (W' ∈ 𝔇.walls ∧ x ∈ W'.support ∧ W'.NontrivialAt (j * n.degree)) ↔ W' = W)
    (m : ι → ℤ) :
    𝔇.bendCoeff v x n m j =
      ((v ^ ((j : ℤ) * wallHeight n m) : kˣ) : k) *
        PowerSeries.coeff j (wallFactor v W.series (wallHeight n m)) := by
  unfold ScatteringDiagram.bendCoeff
  congr 2
  have hp : ∀ W' : Wall B k,
      (W' ∈ 𝔇.walls ∧ x ∈ W'.support ∧ W'.NontrivialAt (j * n.degree)) =
        (W' ∈ ({W} : Set (Wall B k))) := fun W' => propext (hW W')
  rw [finprod_congr fun W' => finprod_congr_Prop (hp W') fun _ => rfl, finprod_mem_singleton]

/-- In type `A₂`, the coefficient of the first term of the crossing of a monomial of height
`-1` is `1`, for every quantum parameter. -/
theorem coeff_one_wallFactor_neg_one (v : ℚˣ) :
    ((v ^ (((1 : ℕ) : ℤ) * 1 * (-1)) : ℚˣ) : ℚ) *
      PowerSeries.coeff 1 (wallFactor v (1 + PowerSeries.X : PowerSeries ℚ) (-1)) = 1 := by
  rw [wallFactor_neg_one, PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  simp

/-- A broken line of type `A₂` with two bends, for the exponent `(0, -1)` and an end point `Q`
in the open first quadrant: it comes from below on the line `x₁ = -Q₂`, bends on the second
wall at `(-Q₂, 0)`, where its exponent becomes `(-1, -1)`, bends on the first wall at
`(0, Q₂)`, where its exponent becomes `(-1, 0)`, and runs to `Q`. -/
noncomputable def a2TwoBends (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    QuantumBrokenLine a2Diagram v ![0, -1] Q where
  bends := [(-Q 0 - Q 1, 1, ![-1, -1]), (-Q 0, 1, ![-1, 0])]
  initial_ne_zero := fun h => by
    have := congrFun h 1
    simp at this
  endpoint_notMem := a2_notMem_support_of_pos hQ0 hQ1
  times_increasing := by
    rw [List.pairwise_pair]
    change -Q 0 - Q 1 < -Q 0
    linarith
  times_neg := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · change -Q 0 - Q 1 < 0
      linarith
    · change -Q 0 < 0
      linarith
  bend_rule := by
    have hlt : ¬ (-Q 0 ≤ -Q 0 - Q 1) := by linarith
    have hle : -Q 0 - Q 1 ≤ -Q 0 := by linarith
    -- the two bend points
    have hx1 : brokenPath ![0, -1] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(-Q 0 - Q 1, 1, ![-1, -1]), (-Q 0, 1, ![-1, 0])]) Q (-Q 0 - Q 1) = ![-Q 1, 0] := by
      funext i
      fin_cases i <;> simp [brokenPath, hle]
    have hx2 : brokenPath ![0, -1] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(-Q 0 - Q 1, 1, ![-1, -1]), (-Q 0, 1, ![-1, 0])]) Q (-Q 0) = ![0, Q 1] := by
      funext i
      fin_cases i <;> simp [brokenPath, hlt]
    -- the walls through the two bend points
    have hdeg : ∀ i : Fin 2, (a2e i).degree = 1 := fun i => by simp [a2e]
    have hnt : ∀ W : Wall a2B ℚ, W.normal.degree = 1 → W.series = 1 + PowerSeries.X →
        W.NontrivialAt 1 := by
      intro W h1 h2
      refine ⟨1, one_pos, by rw [h1], ?_⟩
      rw [h2, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp
    have hw1 : ∀ W : Wall a2B ℚ, W ∈ a2Diagram.walls →
        (![-Q 1, 0] : Fin 2 → ℝ) ∈ W.support → W = a2Wall2 := by
      intro W hW hx
      rcases hW with rfl | rfl | rfl
      · rw [a2Wall1_support] at hx
        have : -Q 1 = 0 := hx
        linarith
      · rfl
      · rw [a2Wall3_support] at hx
        obtain ⟨t, ht, h⟩ := hx
        have := congrFun h 0
        simp at this
        linarith
    have hw2 : ∀ W : Wall a2B ℚ, W ∈ a2Diagram.walls →
        (![0, Q 1] : Fin 2 → ℝ) ∈ W.support → W = a2Wall1 := by
      intro W hW hx
      rcases hW with rfl | rfl | rfl
      · rfl
      · rw [a2Wall2_support] at hx
        have : Q 1 = 0 := hx
        linarith
      · rw [a2Wall3_support] at hx
        obtain ⟨t, ht, h⟩ := hx
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        linarith
    rw [List.isChain_cons_cons, List.isChain_pair]
    refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_, ?_⟩
    · have := congrFun h 0
      simp at this
    · rw [hx1]
      refine ⟨a2e 1, fun W hW hx => by rw [hw1 W hW hx]; rfl, 1, one_pos, ?_, ?_, one_ne_zero⟩
      · rw [a2_wallExponent]
        funext i
        fin_cases i <;> simp [a2e]
      · rw [bendCoeff_of_forall_iff a2Diagram v a2Wall2 (fun W' => ⟨fun h => hw1 W' h.1 h.2.1,
          fun h => ?_⟩), a2_wallHeight_one]
        · exact (coeff_one_wallFactor_neg_one v).symm ▸ (one_mul (1 : ℚ)).symm
        · rw [h]
          refine ⟨Or.inr (Or.inl rfl), by rw [a2Wall2_support]; rfl, ?_⟩
          rw [hdeg, mul_one]
          exact hnt a2Wall2 (hdeg 1) rfl
    · have := congrFun h 1
      simp at this
    · rw [hx2]
      refine ⟨a2e 0, fun W hW hx => by rw [hw2 W hW hx]; rfl, 1, one_pos, ?_, ?_, one_ne_zero⟩
      · rw [a2_wallExponent]
        funext i
        fin_cases i <;> simp [a2e]
      · rw [bendCoeff_of_forall_iff a2Diagram v a2Wall1 (fun W' => ⟨fun h => hw2 W' h.1 h.2.1,
          fun h => ?_⟩), a2_wallHeight_zero]
        · exact (coeff_one_wallFactor_neg_one v).symm ▸ (one_mul (1 : ℚ)).symm
        · rw [h]
          refine ⟨Or.inl rfl, by rw [a2Wall1_support]; rfl, ?_⟩
          rw [hdeg, mul_one]
          exact hnt a2Wall1 (hdeg 0) rfl
  avoids_singularLocus := by
    intro t ht
    rw [a2Diagram_singularLocus]
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    by_cases h1t : t ≤ -Q 0 - Q 1
    · simp [brokenPath, h1t, show -Q 0 - Q 1 ≤ -Q 0 by linarith] at h0
      linarith
    · by_cases h2t : t ≤ -Q 0
      · simp [brokenPath, h1t, h2t] at h0 h1
        linarith
      · simp [brokenPath, h1t, h2t] at h1
        linarith

/-- The line `a2TwoBends` has two bends, at the points `(-Q₂, 0)` of the second wall and
`(0, Q₂)` of the first wall, and its last segment carries the monomial `z ^ (-1, 0)`: its final
exponent is `(-1, 0)` and its final coefficient is `1`, for every quantum parameter. -/
theorem a2TwoBends_final (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    (a2TwoBends v hQ0 hQ1).bends.length = 2 ∧
      (a2TwoBends v hQ0 hQ1).path (-Q 0 - Q 1) = ![-Q 1, 0] ∧
      (a2TwoBends v hQ0 hQ1).path (-Q 0) = ![0, Q 1] ∧
      (a2TwoBends v hQ0 hQ1).finalExponent = ![-1, 0] ∧
      (a2TwoBends v hQ0 hQ1).finalCoeff = 1 := by
  have hlt : ¬ (-Q 0 ≤ -Q 0 - Q 1) := by linarith
  have hle : -Q 0 - Q 1 ≤ -Q 0 := by linarith
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · funext i
    fin_cases i <;> simp [QuantumBrokenLine.path, a2TwoBends, brokenPath, hle]
  · funext i
    fin_cases i <;> simp [QuantumBrokenLine.path, a2TwoBends, brokenPath, hlt]

/-- In type `A₂` there is a broken line with two bends: the theta function of `(0, -1)` at a
point of the open first quadrant has a term `z ^ (-1, 0)` that comes from a line bending on
both walls. -/
theorem exists_brokenLine_bends_length_eq_two (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0)
    (hQ1 : 0 < Q 1) :
    ∃ γ : QuantumBrokenLine a2Diagram v ![0, -1] Q,
      γ.bends.length = 2 ∧ γ.finalExponent = ![-1, 0] ∧ γ.finalCoeff = 1 :=
  ⟨a2TwoBends v hQ0 hQ1, rfl, rfl, rfl⟩

/-- In type `A₂`, the coefficient of the first term of the crossing of a monomial of height
`-2` is the quantum integer `v + v⁻¹`, for every quantum parameter. -/
theorem coeff_one_wallFactor_neg_two (v : ℚˣ) :
    ((v ^ (((1 : ℕ) : ℤ) * (-2)) : ℚˣ) : ℚ) *
      PowerSeries.coeff 1 (wallFactor v (1 + PowerSeries.X : PowerSeries ℚ) (-2)) =
        (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) := by
  have h2 : (-2 : ℤ).natAbs = 2 := rfl
  have hs : SignType.sign (-2 : ℤ) = -1 := by
    rw [sign_eq_neg_one_iff]
    norm_num
  have hv : (v : ℚ) ≠ 0 := v.ne_zero
  simp only [wallFactor, h2, hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one, zero_add,
    Finset.sum_singleton, Function.Embedding.refl_apply, PowerSeries.coeff_rescale, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_X]
  simp only [SignType.coe_neg_one, neg_neg, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
    one_mul, mul_one, if_true, one_ne_zero, zero_ne_one, if_false, add_zero, pow_zero, pow_one,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  norm_num
  field_simp

/-- The quantum integer `v + v⁻¹` of a rational quantum parameter is not zero. -/
theorem add_inv_ne_zero (v : ℚˣ) : (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) ≠ 0 := by
  have hv : (v : ℚ) ≠ 0 := v.ne_zero
  rw [Units.val_inv_eq_inv_val]
  intro h
  field_simp at h
  nlinarith [sq_nonneg (v : ℚ)]

/-- A broken line of type `A₂` with two bends whose coefficients multiply, for the exponent
`(0, -2)` and an end point `Q` of the open first quadrant above the diagonal: it comes from
below on the line `x₁ = -(Q₂ - Q₁) / 2`, bends on the second wall at `(-(Q₂ - Q₁) / 2, 0)`,
where its monomial becomes `(v + v⁻¹) z ^ (-1, -2)`, bends on the first wall at
`(0, Q₂ - Q₁)`, where its monomial becomes `(v + v⁻¹) z ^ (-1, -1)`, and runs to `Q`. -/
noncomputable def a2TwoBendsQuantum (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ : Q 0 < Q 1) :
    QuantumBrokenLine a2Diagram v ![0, -2] Q where
  bends := [(-(Q 0 + Q 1) / 2, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -2]),
    (-Q 0, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -1])]
  initial_ne_zero := fun h => by
    have := congrFun h 1
    simp at this
  endpoint_notMem := a2_notMem_support_of_pos hQ0 (hQ0.trans hQ)
  times_increasing := by
    rw [List.pairwise_pair]
    change -(Q 0 + Q 1) / 2 < -Q 0
    linarith
  times_neg := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · change -(Q 0 + Q 1) / 2 < 0
      linarith
    · change -Q 0 < 0
      linarith
  bend_rule := by
    have hlt : ¬ (-Q 0 ≤ -(Q 0 + Q 1) / 2) := by
      intro h
      linarith
    have hle : -(Q 0 + Q 1) / 2 ≤ -Q 0 := by linarith
    -- the two bend points
    have hx1 : brokenPath ![0, -2] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(-(Q 0 + Q 1) / 2, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -2]),
          (-Q 0, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -1])]) Q (-(Q 0 + Q 1) / 2) =
        ![-(Q 1 - Q 0) / 2, 0] := by
      simp only [List.map_cons, List.map_nil, brokenPath, if_pos hle, le_refl, if_true]
      funext i
      fin_cases i <;> simp <;> ring
    have hx2 : brokenPath ![0, -2] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(-(Q 0 + Q 1) / 2, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -2]),
          (-Q 0, (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ), ![-1, -1])]) Q (-Q 0) = ![0, Q 1 - Q 0] := by
      simp only [List.map_cons, List.map_nil, brokenPath, if_neg hlt, le_refl, if_true]
      funext i
      fin_cases i <;> simp
      ring
    -- the walls through the two bend points
    have hdeg : ∀ i : Fin 2, (a2e i).degree = 1 := fun i => by simp [a2e]
    have hnt : ∀ W : Wall a2B ℚ, W.normal.degree = 1 → W.series = 1 + PowerSeries.X →
        W.NontrivialAt 1 := by
      intro W h1 h2
      refine ⟨1, one_pos, by rw [h1], ?_⟩
      rw [h2, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp
    have hw1 : ∀ W : Wall a2B ℚ, W ∈ a2Diagram.walls →
        (![-(Q 1 - Q 0) / 2, 0] : Fin 2 → ℝ) ∈ W.support → W = a2Wall2 := by
      intro W hW hx
      rcases hW with rfl | rfl | rfl
      · rw [a2Wall1_support] at hx
        have : -(Q 1 - Q 0) / 2 = 0 := hx
        linarith
      · rfl
      · rw [a2Wall3_support] at hx
        obtain ⟨t, ht, h⟩ := hx
        have := congrFun h 0
        simp at this
        linarith
    have hw2 : ∀ W : Wall a2B ℚ, W ∈ a2Diagram.walls →
        (![0, Q 1 - Q 0] : Fin 2 → ℝ) ∈ W.support → W = a2Wall1 := by
      intro W hW hx
      rcases hW with rfl | rfl | rfl
      · rfl
      · rw [a2Wall2_support] at hx
        have : Q 1 - Q 0 = 0 := hx
        linarith
      · rw [a2Wall3_support] at hx
        obtain ⟨t, ht, h⟩ := hx
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        linarith
    rw [List.isChain_cons_cons, List.isChain_pair]
    refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_, ?_⟩
    · have := congrFun h 0
      simp at this
    · rw [hx1]
      refine ⟨a2e 1, fun W hW hx => by rw [hw1 W hW hx]; rfl, 1, one_pos, ?_, ?_,
        add_inv_ne_zero v⟩
      · rw [a2_wallExponent]
        funext i
        fin_cases i <;> simp [a2e]
      · rw [bendCoeff_of_forall_iff a2Diagram v a2Wall2 (fun W' => ⟨fun h => hw1 W' h.1 h.2.1,
          fun h => ?_⟩), a2_wallHeight_one, one_mul]
        · exact (coeff_one_wallFactor_neg_two v).symm
        · rw [h]
          refine ⟨Or.inr (Or.inl rfl), by rw [a2Wall2_support]; rfl, ?_⟩
          rw [hdeg, mul_one]
          exact hnt a2Wall2 (hdeg 1) rfl
    · have := congrFun h 1
      simp at this
    · rw [hx2]
      refine ⟨a2e 0, fun W hW hx => by rw [hw2 W hW hx]; rfl, 1, one_pos, ?_, ?_,
        add_inv_ne_zero v⟩
      · rw [a2_wallExponent]
        funext i
        fin_cases i <;> simp [a2e]
      · rw [bendCoeff_of_forall_iff a2Diagram v a2Wall1 (fun W' => ⟨fun h => hw2 W' h.1 h.2.1,
          fun h => ?_⟩), a2_wallHeight_zero]
        · exact (coeff_one_wallFactor_neg_one v).symm ▸ (mul_one _).symm
        · rw [h]
          refine ⟨Or.inl rfl, by rw [a2Wall1_support]; rfl, ?_⟩
          rw [hdeg, mul_one]
          exact hnt a2Wall1 (hdeg 0) rfl
  avoids_singularLocus := by
    intro t ht
    rw [a2Diagram_singularLocus]
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have hle : -(Q 0 + Q 1) / 2 ≤ -Q 0 := by linarith
    by_cases h1t : t ≤ -(Q 0 + Q 1) / 2
    · simp only [List.map_cons, List.map_nil, brokenPath, if_pos h1t, if_pos hle] at h0
      simp at h0
      linarith
    · by_cases h2t : t ≤ -Q 0
      · simp only [List.map_cons, List.map_nil, brokenPath, if_neg h1t, if_pos h2t] at h0 h1
        simp at h0 h1
        linarith
      · simp only [List.map_cons, List.map_nil, brokenPath, if_neg h1t, if_neg h2t] at h0 h1
        simp at h0 h1
        linarith

/-- The coefficients of the bends multiply along a broken line. In type `A₂`, for an end point
`Q` of the open first quadrant above the diagonal, there is a broken line for the exponent
`(0, -2)` with two bends: on the second wall it takes the middle term of the image
`z ^ (0, -2) + (v + v⁻¹) z ^ (-1, -2) + z ^ (-2, -2)` of its monomial, whose coefficient is
the quantum integer `[2]`, on the first wall it takes the term of the image of `z ^ (-1, -2)`
other than this monomial, whose coefficient is `1`, and its final monomial is
`(v + v⁻¹) z ^ (-1, -1)`. -/
theorem exists_brokenLine_finalCoeff_eq_quantum_two (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0)
    (hQ : Q 0 < Q 1) :
    ∃ γ : QuantumBrokenLine a2Diagram v ![0, -2] Q,
      γ.bends.length = 2 ∧ γ.finalExponent = ![-1, -1] ∧
        γ.finalCoeff = (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) :=
  ⟨a2TwoBendsQuantum v hQ0 hQ, rfl, rfl, rfl⟩

/-- The bends at a point of a single wall with the wall function `1 + X`: a monomial whose
height with respect to the wall is `0` does not bend there, and a monomial of height `-1` has
exactly one bend, to the monomial with the same coefficient whose exponent is larger by
`p*(n₀)`. -/
theorem isBend_of_forall_eq {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {v : kˣ}
    {x : ι → ℝ} {c c' : k} {m m' : ι → ℤ} {W : Wall B k} (hW : W ∈ 𝔇.walls)
    (hx : x ∈ W.support) (huniq : ∀ W' ∈ 𝔇.walls, x ∈ W'.support → W' = W)
    (hser : W.series = 1 + PowerSeries.X) (h : 𝔇.IsBend v x c m c' m') :
    wallHeight W.normal m ≠ 0 ∧
      (wallHeight W.normal m = -1 → m' = m + wallExponent B W.normal ∧ c' = c) := by
  obtain ⟨n, hn, j, hj, hm', hc', hc0⟩ := h
  have hnW : W.normal = n := hn W hW hx
  subst hnW
  have : Nontrivial k := nontrivial_of_ne c' 0 hc0
  have hnt : W.NontrivialAt (j * W.normal.degree) := by
    refine ⟨1, one_pos, Nat.mul_le_mul_right _ hj, ?_⟩
    rw [hser, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp
  rw [bendCoeff_of_forall_iff 𝔇 v W (fun W' => ⟨fun h' => huniq W' h'.1 h'.2.1,
    fun h' => by rw [h']; exact ⟨hW, hx, hnt⟩⟩) m] at hc'
  constructor
  · intro h0
    rw [h0, wallFactor_zero, PowerSeries.coeff_one, if_neg hj.ne', mul_zero, mul_zero] at hc'
    exact hc0 hc'
  · intro h1
    rw [h1, wallFactor_neg_one, PowerSeries.coeff_rescale, hser, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X, if_neg hj.ne', zero_add] at hc'
    by_cases hj1 : j = 1
    · subst hj1
      rw [one_smul] at hm'
      refine ⟨hm', ?_⟩
      rw [hc', if_pos rfl, mul_one, pow_one, ← Units.val_mul]
      simp
    · rw [if_neg hj1, mul_zero, mul_zero, mul_zero] at hc'
      exact absurd hc' hc0

/-- The converse: at a point of a single wall with the wall function `1 + X`, a monomial of
height `-1` with a non-zero coefficient bends to the monomial with the same coefficient whose
exponent is larger by `p*(n₀)`. -/
theorem isBend_of_wallHeight_eq_neg_one {ι : Type*} [Fintype ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
    {𝔇 : ScatteringDiagram B k} {v : kˣ} {x : ι → ℝ} {c : k} {m : ι → ℤ} {W : Wall B k}
    (hW : W ∈ 𝔇.walls) (hx : x ∈ W.support) (huniq : ∀ W' ∈ 𝔇.walls, x ∈ W'.support → W' = W)
    (hser : W.series = 1 + PowerSeries.X) (hh : wallHeight W.normal m = -1) (hc : c ≠ 0) :
    𝔇.IsBend v x c m c (m + wallExponent B W.normal) := by
  have : Nontrivial k := nontrivial_of_ne c 0 hc
  have hnt : W.NontrivialAt (1 * W.normal.degree) := by
    refine ⟨1, one_pos, le_rfl, ?_⟩
    rw [hser, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp
  refine ⟨W.normal, fun W' hW' hx' => by rw [huniq W' hW' hx'], 1, one_pos, by rw [one_smul],
    ?_, hc⟩
  rw [bendCoeff_of_forall_iff 𝔇 v W (fun W' => ⟨fun h' => huniq W' h'.1 h'.2.1,
    fun h' => by rw [h']; exact ⟨hW, hx, hnt⟩⟩) m, hh, wallFactor_neg_one,
    PowerSeries.coeff_rescale, hser, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    if_neg one_ne_zero, if_pos rfl, zero_add, mul_one, pow_one, ← Units.val_mul]
  simp

/-- The exponents of the normals of the three walls of type `A₂`. -/
theorem a2_wallExponent_walls : wallExponent a2B (a2e 0) = ![0, 1] ∧
    wallExponent a2B (a2e 1) = ![-1, 0] ∧ wallExponent a2B (a2e 0 + a2e 1) = ![-1, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [a2_wallExponent]
    funext i
    fin_cases i <;> simp [a2e]

/-- Through a point of the support of the diagram of type `A₂` other than the origin there is
only one wall: the first wall for a point of the line `x₁ = 0`, the second wall for a point of
the line `x₂ = 0`, the third wall for a point of the open ray of `(1, -1)`. -/
theorem a2_walls_of_mem_support {x : Fin 2 → ℝ} (hx0 : x ≠ 0) (hx : x ∈ a2Diagram.support) :
    (x 0 = 0 ∧ x 1 ≠ 0 ∧ ∀ W ∈ a2Diagram.walls, x ∈ W.support → W = a2Wall1) ∨
      (x 1 = 0 ∧ x 0 ≠ 0 ∧ ∀ W ∈ a2Diagram.walls, x ∈ W.support → W = a2Wall2) ∨
      (0 < x 0 ∧ x 1 = -x 0 ∧ ∀ W ∈ a2Diagram.walls, x ∈ W.support → W = a2Wall3) := by
  have hzero : x 0 = 0 → x 1 = 0 → False := fun h0 h1 => hx0 (by
    funext i
    fin_cases i
    · exact h0
    · exact h1)
  have hray : ∀ t : ℝ, x = t • ![1, -1] → x 0 = t ∧ x 1 = -t := fun t h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  rw [a2Diagram_support] at hx
  rcases hx with (h | h) | ⟨t, ht, h⟩
  · have h0 : x 0 = 0 := h
    refine Or.inl ⟨h0, fun h1 => hzero h0 h1, ?_⟩
    intro W hW hxW
    rcases hW with rfl | rfl | rfl
    · rfl
    · rw [a2Wall2_support] at hxW
      exact (hzero h0 hxW).elim
    · rw [a2Wall3_support] at hxW
      obtain ⟨s, -, hs⟩ := hxW
      obtain ⟨e0, e1⟩ := hray s hs
      exact (hzero h0 (by rw [e1, ← e0, h0, neg_zero])).elim
  · have h1 : x 1 = 0 := h
    refine Or.inr (Or.inl ⟨h1, fun h0 => hzero h0 h1, ?_⟩)
    intro W hW hxW
    rcases hW with rfl | rfl | rfl
    · rw [a2Wall1_support] at hxW
      exact (hzero hxW h1).elim
    · rfl
    · rw [a2Wall3_support] at hxW
      obtain ⟨s, -, hs⟩ := hxW
      obtain ⟨e0, e1⟩ := hray s hs
      exact (hzero (by rw [e0]; linarith) h1).elim
  · obtain ⟨e0, e1⟩ := hray t h
    have ht0 : 0 < t := lt_of_le_of_ne ht fun h0 => hzero (by rw [e0, ← h0])
      (by rw [e1, ← h0, neg_zero])
    refine Or.inr (Or.inr ⟨by rw [e0]; exact ht0, by rw [e1, e0], ?_⟩)
    intro W hW hxW
    rcases hW with rfl | rfl | rfl
    · rw [a2Wall1_support] at hxW
      have : x 0 = 0 := hxW
      linarith
    · rw [a2Wall2_support] at hxW
      have : x 1 = 0 := hxW
      linarith
    · rfl

/-- The bends of the diagram of type `A₂` at a point other than the origin. On the line
`x₁ = 0` a monomial `z ^ m` bends only if `m₁ ≠ 0`, and for `m₁ = -1` its only bend is to
`z ^ (m + (0, 1))`. On the line `x₂ = 0` it bends only if `m₂ ≠ 0`, and for `m₂ = -1` its only
bend is to `z ^ (m + (-1, 0))`. On the ray of `(1, -1)` it bends only if `m₁ + m₂ ≠ 0`, and for
`m₁ + m₂ = -1` its only bend is to `z ^ (m + (-1, 1))`. These bends keep the coefficient. -/
theorem a2_isBend {v : ℚˣ} {x : Fin 2 → ℝ} (hx0 : x ≠ 0) {c c' : ℚ} {m m' : Fin 2 → ℤ}
    (h : a2Diagram.IsBend v x c m c' m') :
    (x 0 = 0 ∧ x 1 ≠ 0 ∧ m 0 ≠ 0 ∧ (m 0 = -1 → m' = m + ![0, 1] ∧ c' = c)) ∨
      (x 1 = 0 ∧ x 0 ≠ 0 ∧ m 1 ≠ 0 ∧ (m 1 = -1 → m' = m + ![-1, 0] ∧ c' = c)) ∨
      (0 < x 0 ∧ x 1 = -x 0 ∧ m 0 + m 1 ≠ 0 ∧
        (m 0 + m 1 = -1 → m' = m + ![-1, 1] ∧ c' = c)) := by
  obtain ⟨e1, e2, e3⟩ := a2_wallExponent_walls
  rcases a2_walls_of_mem_support hx0 (mem_support_of_isBend h) with ⟨h0, h1, hu⟩ | ⟨h1, h0, hu⟩ |
    ⟨h0, h1, hu⟩
  · have := isBend_of_forall_eq (𝔇 := a2Diagram) (W := a2Wall1) (Or.inl rfl)
      (by rw [a2Wall1_support]; exact h0) hu rfl h
    rw [show a2Wall1.normal = a2e 0 from rfl, a2_wallHeight_zero, e1] at this
    exact Or.inl ⟨h0, h1, this⟩
  · have := isBend_of_forall_eq (𝔇 := a2Diagram) (W := a2Wall2) (Or.inr (Or.inl rfl))
      (by rw [a2Wall2_support]; exact h1) hu rfl h
    rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one, e2] at this
    exact Or.inr (Or.inl ⟨h1, h0, this⟩)
  · have := isBend_of_forall_eq (𝔇 := a2Diagram) (W := a2Wall3) (Or.inr (Or.inr rfl))
      (by
        rw [a2Wall3_support]
        refine ⟨x 0, h0.le, ?_⟩
        funext i
        fin_cases i <;> simp [h1]) hu rfl h
    rw [show a2Wall3.normal = a2e 0 + a2e 1 from rfl, a2_wallHeight_add, e3] at this
    exact Or.inr (Or.inr ⟨h0, h1, this⟩)

/-- The sums of exponents that occur along the broken lines of type `A₂` for `(0, -1)`. -/
theorem a2_exponent_sums : (![0, -1] + ![-1, 0] : Fin 2 → ℤ) = ![-1, -1] ∧
    (![0, -1] + ![-1, 1] : Fin 2 → ℤ) = ![-1, 0] ∧
    (![-1, -1] + ![0, 1] : Fin 2 → ℤ) = ![-1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i
    fin_cases i <;> simp

/-- **The broken lines of type `A₂` for the exponent `(0, -1)`** that end at a point `Q` of the
open upper half-plane: the straight line, the line that bends once, on the second wall, at the
time `-Q₂`, and the line that bends on the second wall, at the time `-Q₁ - Q₂`, and on the
first wall, at the time `-Q₁`. Every bend keeps the coefficient `1`. -/
theorem a2_bends (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ1 : 0 < Q 1)
    (γ : QuantumBrokenLine a2Diagram v ![0, -1] Q) :
    γ.bends = [] ∨ γ.bends = [(-Q 1, 1, ![-1, -1])] ∨
      γ.bends = [(-Q 0 - Q 1, 1, ![-1, -1]), (-Q 0, 1, ![-1, 0])] := by
  obtain ⟨e1, e2, e3⟩ := a2_exponent_sums
  have hr : List.IsChain (fun a b : ℝ × ℚ × (Fin 2 → ℤ) => b.2.2 ≠ a.2.2 ∧
      a2Diagram.IsBend v (γ.path b.1) a.2.1 a.2.2 b.2.1 b.2.2) ((0, 1, ![0, -1]) :: γ.bends) :=
    γ.bend_rule
  have hne : ∀ t ≤ (0 : ℝ), γ.path t ≠ 0 := fun t ht h => by
    have := γ.avoids_singularLocus t ht
    rw [a2Diagram_singularLocus] at this
    exact this h
  have hinc := γ.times_increasing
  have hneg := γ.times_neg
  have hQ := path_zero γ
  -- the coordinates of the path on the segment after a bend
  have hseg : ∀ {l₁ l₂ : List (ℝ × ℚ × (Fin 2 → ℤ))} {b : ℝ × ℚ × (Fin 2 → ℤ)},
      γ.bends = l₁ ++ b :: l₂ → ∀ {t : ℝ}, b.1 ≤ t → (∀ c ∈ l₂, t ≤ c.1) → ∀ i : Fin 2,
        γ.path t i = γ.path b.1 i + (b.1 - t) * ((b.2.2 i : ℤ) : ℝ) :=
    fun h _ hb h₂ i => congrFun (path_of_bends_eq_append γ h hb h₂) i
  rcases hb : γ.bends with _ | ⟨⟨t₁, c₁, m₁⟩, l₁⟩
  · exact Or.inl rfl
  rw [hb] at hr hinc hneg
  rw [List.isChain_cons_cons] at hr
  obtain ⟨⟨-, hb₁⟩, hr⟩ := hr
  dsimp only at hb₁
  have ht₁ : t₁ < 0 := hneg _ List.mem_cons_self
  rcases a2_isBend (hne t₁ ht₁.le) hb₁ with ⟨-, -, h, -⟩ | ⟨hx1, hx0, -, h⟩ | ⟨hx0, hx1, -, h⟩
  · exact absurd (by simp) h
  · -- the first bend is on the second wall
    obtain ⟨hm₁, hc₁⟩ := h (by simp)
    rw [e1] at hm₁
    subst hm₁ hc₁
    rcases l₁ with _ | ⟨⟨t₂, c₂, m₂⟩, l₂⟩
    · refine Or.inr (Or.inl ?_)
      have h1 := hseg (l₁ := []) hb ht₁.le (fun c hc => absurd hc List.not_mem_nil) 1
      rw [hQ, hx1] at h1
      simp at h1
      have ht : t₁ = -Q 1 := by linarith
      rw [ht]
    · rw [List.isChain_cons_cons] at hr
      obtain ⟨⟨-, hb₂⟩, hr⟩ := hr
      dsimp only at hb₂
      rw [List.pairwise_cons] at hinc
      have ht₁₂ : t₁ < t₂ := hinc.1 _ List.mem_cons_self
      have ht₂ : t₂ < 0 := hneg _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hle : ∀ c ∈ (t₂, c₂, m₂) :: l₂, t₂ ≤ c.1 := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact ((List.pairwise_cons.1 hinc.2).1 c hc).le
      have h0 := hseg (l₁ := []) hb ht₁₂.le hle 0
      have h1 := hseg (l₁ := []) hb ht₁₂.le hle 1
      rw [hx1] at h1
      simp at h0 h1
      rcases a2_isBend (hne t₂ ht₂.le) hb₂ with ⟨hy0, -, -, h⟩ | ⟨hy1, -, -, -⟩ | ⟨hy0, hy1, -, -⟩
      · -- the second bend is on the first wall
        obtain ⟨hm₂, hc₂⟩ := h (by simp)
        rw [e3] at hm₂
        subst hm₂ hc₂
        rcases l₂ with _ | ⟨⟨t₃, c₃, m₃⟩, l₃⟩
        · refine Or.inr (Or.inr ?_)
          have hb' : γ.bends = [(t₁, 1, ![-1, -1])] ++ (t₂, 1, ![-1, 0]) :: [] := hb
          have k0 := hseg hb' ht₂.le (fun c hc => absurd hc List.not_mem_nil) 0
          have k1 := hseg hb' ht₂.le (fun c hc => absurd hc List.not_mem_nil) 1
          rw [hQ] at k0 k1
          simp at k0 k1
          have e2' : t₂ = -Q 0 := by linarith
          have e1' : t₁ = -Q 0 - Q 1 := by linarith
          rw [e1', e2']
        · exfalso
          rw [List.isChain_cons_cons] at hr
          obtain ⟨⟨-, hb₃⟩, -⟩ := hr
          dsimp only at hb₃
          have hinc2 := hinc.2
          rw [List.pairwise_cons] at hinc2
          have ht₂₃ : t₂ < t₃ := hinc2.1 _ List.mem_cons_self
          have ht₃ : t₃ < 0 :=
            hneg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hle' : ∀ c ∈ (t₃, c₃, m₃) :: l₃, t₃ ≤ c.1 := by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact le_rfl
            · exact ((List.pairwise_cons.1 hinc2.2).1 c hc).le
          have hb' : γ.bends = [(t₁, 1, ![-1, -1])] ++ (t₂, 1, ![-1, 0]) ::
              (t₃, c₃, m₃) :: l₃ := hb
          have k0 := hseg hb' ht₂₃.le hle' 0
          have k1 := hseg hb' ht₂₃.le hle' 1
          simp at k0 k1
          rcases a2_isBend (hne t₃ ht₃.le) hb₃ with ⟨hz0, -, -, -⟩ | ⟨hz1, -, -, -⟩ |
            ⟨hz0, hz1, -, -⟩ <;> linarith
      · exfalso
        linarith
      · exfalso
        linarith
  · -- a first bend on the third wall leads below the first quadrant
    exfalso
    obtain ⟨hm₁, hc₁⟩ := h (by simp)
    rw [e2] at hm₁
    subst hm₁ hc₁
    rcases l₁ with _ | ⟨⟨t₂, c₂, m₂⟩, l₂⟩
    · have h1 := hseg (l₁ := []) hb ht₁.le (fun c hc => absurd hc List.not_mem_nil) 1
      rw [hQ, hx1] at h1
      simp at h1
      linarith
    · rw [List.isChain_cons_cons] at hr
      obtain ⟨⟨-, hb₂⟩, -⟩ := hr
      dsimp only at hb₂
      rw [List.pairwise_cons] at hinc
      have ht₁₂ : t₁ < t₂ := hinc.1 _ List.mem_cons_self
      have ht₂ : t₂ < 0 := hneg _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hle : ∀ c ∈ (t₂, c₂, m₂) :: l₂, t₂ ≤ c.1 := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact ((List.pairwise_cons.1 hinc.2).1 c hc).le
      have h0 := hseg (l₁ := []) hb ht₁₂.le hle 0
      have h1 := hseg (l₁ := []) hb ht₁₂.le hle 1
      rw [hx1] at h1
      simp at h0 h1
      rcases a2_isBend (hne t₂ ht₂.le) hb₂ with ⟨hy0, -, -, -⟩ | ⟨hy1, -, -, -⟩ |
        ⟨hy0, hy1, -, -⟩ <;> linarith

/-- The broken line of type `A₂` with one bend, for the exponent `(0, -1)` and an end point `Q`
of the open first quadrant off the diagonal: it comes from below on the line `x₁ = Q₁ - Q₂`,
bends on the second wall at `(Q₁ - Q₂, 0)`, where its exponent becomes `(-1, -1)`, and runs to
`Q`; if `Q₁ < Q₂` it crosses the first wall on the way, without a bend. For `Q₁ = Q₂` this path
passes through the origin, the joint of the diagram, and there is no such broken line. -/
noncomputable def a2OneBend (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1)
    (hne : Q 0 ≠ Q 1) : QuantumBrokenLine a2Diagram v ![0, -1] Q where
  bends := [(-Q 1, 1, ![-1, -1])]
  initial_ne_zero := fun h => by
    have := congrFun h 1
    simp at this
  endpoint_notMem := a2_notMem_support_of_pos hQ0 hQ1
  times_increasing := List.pairwise_singleton _ _
  times_neg := by
    intro b hb
    rw [List.mem_singleton.1 hb]
    change -Q 1 < 0
    linarith
  bend_rule := by
    have hx : brokenPath ![0, -1] (List.map (fun b : ℝ × ℚ × (Fin 2 → ℤ) => (b.1, b.2.2))
        [(-Q 1, 1, ![-1, -1])]) Q (-Q 1) = ![Q 0 - Q 1, 0] := by
      funext i
      fin_cases i <;> simp [brokenPath]
      ring
    have hx0 : (![Q 0 - Q 1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
      exact hne (by linarith)
    have hmem : (![Q 0 - Q 1, 0] : Fin 2 → ℝ) ∈ a2Diagram.support := by
      rw [a2Diagram_support]
      exact Or.inl (Or.inr rfl)
    rw [List.isChain_pair]
    refine ⟨fun h => ?_, ?_⟩
    · have := congrFun h 0
      simp at this
    · rw [hx]
      rcases a2_walls_of_mem_support hx0 hmem with ⟨h0, -, -⟩ | ⟨-, -, hu⟩ | ⟨h0, h1, -⟩
      · simp at h0
        exact absurd (by linarith) hne
      · have h := isBend_of_wallHeight_eq_neg_one (𝔇 := a2Diagram) (v := v) (W := a2Wall2)
          (m := ![0, -1]) (Or.inr (Or.inl rfl)) (by rw [a2Wall2_support]; rfl) hu rfl
          (by rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp)
          (one_ne_zero (α := ℚ))
        rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallExponent_walls.2.1,
          a2_exponent_sums.1] at h
        exact h
      · simp at h0 h1
        linarith
  avoids_singularLocus := by
    intro t ht
    rw [a2Diagram_singularLocus]
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    by_cases h1t : t ≤ -Q 1
    · simp [brokenPath, h1t] at h0
      exact hne (by linarith)
    · simp [brokenPath, h1t] at h1
      linarith

/-- **A theta function of type `A₂`**: for every quantum parameter, at a point `Q` of the open
first quadrant off the diagonal, the theta function of the exponent `(0, -1)` is
`z ^ (0, -1) + z ^ (-1, -1) + z ^ (-1, 0)`, the sum of the monomials of the straight line, of
the line with one bend and of the line with two bends. In the variables `A₁ = z ^ (1, 0)` and
`A₂ = z ^ (0, 1)` it is `(1 + A₁ + A₂) / (A₁ A₂)`, the form of a cluster variable of type
`A₂`. -/
theorem a2_quantumTheta (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) (hne : Q 0 ≠ Q 1)
    (a : Fin 2 → ℤ) :
    a2Diagram.quantumTheta v Q ![0, -1] a =
      if a = ![0, -1] ∨ a = ![-1, -1] ∨ a = ![-1, 0] then 1 else 0 := by
  have hm : (![0, -1] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 1
    simp at this
  have hs : ∀ t ≤ (0 : ℝ), (Q - t • fun i => (((![0, -1] : Fin 2 → ℤ) i : ℤ) : ℝ)) ∉
      a2Diagram.singularLocus := by
    intro t _
    rw [a2Diagram_singularLocus]
    intro h
    have := congrFun h 0
    simp at this
    linarith
  have d01 : (![0, -1] : Fin 2 → ℤ) ≠ ![-1, -1] := fun h => by
    have := congrFun h 0
    simp at this
  have d02 : (![0, -1] : Fin 2 → ℤ) ≠ ![-1, 0] := fun h => by
    have := congrFun h 0
    simp at this
  have d12 : (![-1, -1] : Fin 2 → ℤ) ≠ ![-1, 0] := fun h => by
    have := congrFun h 1
    simp at this
  have hall : ∀ γ : QuantumBrokenLine a2Diagram v ![0, -1] Q,
      γ = straight a2Diagram v hm (a2_notMem_support_of_pos hQ0 hQ1) hs ∨
        γ = a2OneBend v hQ0 hQ1 hne ∨ γ = a2TwoBends v hQ0 hQ1 := by
    intro γ
    rcases a2_bends v hQ1 γ with h | h | h
    · exact Or.inl (eq_of_bends_eq h)
    · exact Or.inr (Or.inl (eq_of_bends_eq h))
    · exact Or.inr (Or.inr (eq_of_bends_eq h))
  have hfin : ∀ γ : QuantumBrokenLine a2Diagram v ![0, -1] Q, γ.finalCoeff = 1 ∧
      ((γ = straight a2Diagram v hm (a2_notMem_support_of_pos hQ0 hQ1) hs ∧
          γ.finalExponent = ![0, -1]) ∨
        (γ = a2OneBend v hQ0 hQ1 hne ∧ γ.finalExponent = ![-1, -1]) ∨
        (γ = a2TwoBends v hQ0 hQ1 ∧ γ.finalExponent = ![-1, 0])) := by
    intro γ
    rcases hall γ with h | h | h
    · exact ⟨by rw [h]; rfl, Or.inl ⟨h, by rw [h]; rfl⟩⟩
    · exact ⟨by rw [h]; rfl, Or.inr (Or.inl ⟨h, by rw [h]; rfl⟩)⟩
    · exact ⟨by rw [h]; rfl, Or.inr (Or.inr ⟨h, by rw [h]; rfl⟩)⟩
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm]
  by_cases h0 : a = ![0, -1]
  · rw [if_pos (Or.inl h0),
      finsum_eq_single _ (straight a2Diagram v hm (a2_notMem_support_of_pos hQ0 hQ1) hs)]
    · rw [if_pos (by rw [h0]; rfl)]
      rfl
    · intro γ hγ
      rcases (hfin γ).2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hγ
      · rw [if_neg (by rw [h, h0]; exact d01.symm)]
      · rw [if_neg (by rw [h, h0]; exact d02.symm)]
  · by_cases h1 : a = ![-1, -1]
    · rw [if_pos (Or.inr (Or.inl h1)), finsum_eq_single _ (a2OneBend v hQ0 hQ1 hne)]
      · rw [if_pos (by rw [h1]; rfl)]
        rfl
      · intro γ hγ
        rcases (hfin γ).2 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · rw [if_neg (by rw [h, h1]; exact d01)]
        · exact absurd h hγ
        · rw [if_neg (by rw [h, h1]; exact d12.symm)]
    · by_cases h2 : a = ![-1, 0]
      · rw [if_pos (Or.inr (Or.inr h2)), finsum_eq_single _ (a2TwoBends v hQ0 hQ1)]
        · rw [if_pos (by rw [h2]; rfl)]
          rfl
        · intro γ hγ
          rcases (hfin γ).2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
          · rw [if_neg (by rw [h, h2]; exact d02)]
          · rw [if_neg (by rw [h, h2]; exact d12)]
          · exact absurd h hγ
      · rw [if_neg (by tauto)]
        apply finsum_eq_zero_of_forall_eq_zero
        intro γ
        rcases (hfin γ).2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · rw [if_neg (by rw [h]; exact fun h' => h0 h'.symm)]
        · rw [if_neg (by rw [h]; exact fun h' => h1 h'.symm)]
        · rw [if_neg (by rw [h]; exact fun h' => h2 h'.symm)]

/-- The role of the singular locus: in type `A₂`, for an end point `Q` of the open first
quadrant, the straight line for the exponent `(-1, -1)` is a broken line exactly when `Q` is
off the diagonal. For `Q` on the diagonal it passes through the origin, the joint of the
diagram. -/
theorem a2_exists_bends_eq_nil_iff (v : ℚˣ) {Q : Fin 2 → ℝ} (hQ0 : 0 < Q 0) (hQ1 : 0 < Q 1) :
    (∃ γ : QuantumBrokenLine a2Diagram v ![-1, -1] Q, γ.bends = []) ↔ Q 0 ≠ Q 1 := by
  have hm : (![-1, -1] : Fin 2 → ℤ) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  constructor
  · rintro ⟨γ, h⟩ hQ
    have hs := γ.avoids_singularLocus (-Q 0) (by linarith)
    rw [a2Diagram_singularLocus, h] at hs
    apply hs
    change Q - (-Q 0) • (fun i => (((![-1, -1] : Fin 2 → ℤ) i : ℤ) : ℝ)) = 0
    funext i
    fin_cases i <;> simp
    linarith
  · intro hne
    refine ⟨straight a2Diagram v hm (a2_notMem_support_of_pos hQ0 hQ1) ?_, rfl⟩
    intro t _
    rw [a2Diagram_singularLocus]
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact hne (by linarith)

end TypeA2

/-! ### The coefficients of theta functions are finite sums -/

section Finite

open WallSanity

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {v : kˣ} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-- A bend takes place on a wall that is non-trivial to its degree, the monomial has a non-zero
height on this wall, and the wall gives the normal of the bend. -/
theorem exists_wall_of_isBend {x : ι → ℝ} {c c' : k} {m m' : ι → ℤ}
    (h : 𝔇.IsBend v x c m c' m') :
    ∃ (W : Wall B k) (j : ℕ), W ∈ 𝔇.walls ∧ x ∈ W.support ∧ 0 < j ∧
      W.NontrivialAt (j * W.normal.degree) ∧ wallHeight W.normal m ≠ 0 ∧
      m' = m + j • wallExponent B W.normal ∧ c' = c * 𝔇.bendCoeff v x W.normal m j := by
  obtain ⟨n, hn, j, hj, hm, hc, hc'⟩ := h
  by_contra hne
  apply hc'
  rw [hc]
  unfold ScatteringDiagram.bendCoeff
  have h1 : (∏ᶠ (W : Wall B k) (_ : W ∈ 𝔇.walls ∧ x ∈ W.support ∧
      W.NontrivialAt (j * n.degree)), wallFactor v W.series (wallHeight n m)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun W => ?_
    by_cases hcond : W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)
    swap
    · have : IsEmpty (W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)) := ⟨hcond⟩
      exact finprod_of_isEmpty _
    have : Unique (W ∈ 𝔇.walls ∧ x ∈ W.support ∧ W.NontrivialAt (j * n.degree)) :=
      uniqueProp hcond
    rw [finprod_unique]
    obtain ⟨hW, hx, hN⟩ := hcond
    have hWn := hn W hW hx
    subst hWn
    by_cases h0 : wallHeight W.normal m = 0
    · rw [h0, ConsistentSanity.wallFactor_zero]
    · exact absurd ⟨W, j, hW, hx, hj, hN, h0, hm, hc⟩ hne
  rw [h1, PowerSeries.coeff_one, if_neg hj.ne']
  simp

omit [Fintype ι] in
/-- A multiple of a primitive vector of `N⁺` determines the multiple and the vector. -/
theorem eq_of_nsmul_eq_nsmul {n n' : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hn' : Finset.univ.gcd n' = 1) {j j' : ℕ} (hj : 0 < j) (h : j • n = j' • n') :
    j = j' ∧ n = n' := by
  have hf : (fun i => j * n i) = fun i => j' * n' i := funext fun i => by
    simpa using DFunLike.congr_fun h i
  have hg := congrArg (Finset.univ.gcd) hf
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hn, hn'] at hg
  simp only [normalize_eq, mul_one] at hg
  subst hg
  exact ⟨rfl, Finsupp.ext fun i => Nat.eq_of_mul_eq_mul_left hj (congrFun hf i)⟩

/-- The old exponent and the new one determine the normal and the order of a bend, as `p*` is
injective. -/
theorem eq_of_add_nsmul_eq {W W' : Wall B k} {m : ι → ℤ} {j j' : ℕ} (hj : 0 < j)
    (h : m + j • wallExponent B W.normal = m + j' • wallExponent B W'.normal) :
    j = j' ∧ W.normal = W'.normal := by
  rw [← wallExponent_nsmul, ← wallExponent_nsmul] at h
  exact eq_of_nsmul_eq_nsmul W.normal_primitive W'.normal_primitive hj
    (wallExponent_injective W (add_left_cancel h))

/-- An exponent pairs with the hyperplane of `n` through the height of `n`. -/
theorem intPairing_wallNormal_intCast (n : ex →₀ ℕ) (m : ι → ℤ) :
    intPairing (wallNormal n) (fun i => (m i : ℝ)) = (wallHeight n m : ℝ) := by
  rw [intPairing_eq_sum]
  simp [wallHeight, dotProduct, mul_comm]

/-- Adding a multiple of `p*(n)` to an exponent does not change its height on `n`, the form
being skew-symmetric. -/
theorem wallHeight_add_nsmul_wallExponent (W : Wall B k) (m : ι → ℤ) (j : ℕ) :
    wallHeight W.normal (m + j • wallExponent B W.normal) = wallHeight W.normal m := by
  unfold wallHeight
  rw [add_dotProduct, smul_dotProduct, dotProduct_wallExponent_wallNormal W.skew, smul_zero,
    add_zero]

/-- The part of the bending rule that does not mention coefficients: the exponent changes by a
positive multiple of `p*(n₀)` at a point of the hyperplane of a normal `n₀` on which the
exponent has non-zero height. -/
def Crosses (𝔇 : ScatteringDiagram B k) (x : ι → ℝ) (m m' : ι → ℤ) : Prop :=
  ∃ (W : Wall B k) (j : ℕ), W ∈ 𝔇.walls ∧ x ∈ wallHyperplane W.normal ∧ 0 < j ∧
    wallHeight W.normal m ≠ 0 ∧ m' = m + j • wallExponent B W.normal

/-- Two lists of bends with the same exponents and the same end point have the same times: the
time of the last bend is the one at which the line into `Q` meets the hyperplane of the bend,
and so on backwards. -/
theorem eq_of_map_snd_eq (p : ℝ × (ι → ℤ)) (l l' : List (ℝ × (ι → ℤ)))
    (he : l.map Prod.snd = l'.map Prod.snd) (hl : l.Pairwise fun a b => a.1 < b.1)
    (hl' : l'.Pairwise fun a b => a.1 < b.1) (p' : ℝ × (ι → ℤ)) (hp : p.2 = p'.2)
    (h : List.IsChain (fun a b => Crosses 𝔇 (brokenPath p.2 l Q b.1) a.2 b.2) (p :: l))
    (h' : List.IsChain (fun a b => Crosses 𝔇 (brokenPath p.2 l' Q b.1) a.2 b.2) (p' :: l')) :
    l = l' := by
  induction l generalizing p p' l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons => simp at he
  | cons b l ih =>
    obtain _ | ⟨b', l'⟩ := l'
    · simp at he
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨heb, hel⟩ := he
    rw [List.pairwise_cons] at hl hl'
    rw [List.isChain_cons_cons] at h h'
    have hnext : ∀ (c : ℝ × (ι → ℤ)) (L : List (ℝ × (ι → ℤ))) (t : ℝ), c.1 < t →
        brokenPath p.2 (c :: L) Q t = brokenPath c.2 L Q t := fun c L t ht => by
      simp only [brokenPath, if_neg (not_le.2 ht)]
    have htail : l = l' := by
      refine ih b l' hel hl.2 hl'.2 b' heb ?_ ?_
      · refine h.2.imp_of_mem_tail_imp ?_
        intro a c _ hc hac
        rwa [hnext b l c.1 (hl.1 c hc)] at hac
      · refine h'.2.imp_of_mem_tail_imp ?_
        intro a c _ hc hac
        rw [hnext b' l' c.1 (hl'.1 c hc)] at hac
        rwa [heb]
    subst htail
    obtain ⟨W, j, hW, hx, hj, hh, hm⟩ := h.1
    obtain ⟨W', j', hW', hx', hj', hh', hm'⟩ := h'.1
    rw [← hp, ← heb, hm] at hm'
    obtain ⟨-, hnn⟩ := eq_of_add_nsmul_eq hj hm'
    rw [← hnn] at hx'
    -- both crossing points lie on the straight segment with the exponent after the bend
    have hs : ∀ (c : ℝ × (ι → ℤ)), (∀ d ∈ l, c.1 < d.1) →
        brokenPath p.2 (c :: l) Q c.1 = brokenPath c.2 l Q c.1 := fun c _ => by
      simp [brokenPath]
    change intPairing (wallNormal W.normal) _ = 0 at hx hx'
    rw [hs b hl.1] at hx
    rw [hs b' hl'.1, ← heb, brokenPath_of_forall_le b.2 l Q (t' := b.1)
      (fun d hd => (hl'.1 d hd).le) (fun d hd => (hl.1 d hd).le), intPairing_add,
      intPairing_smul, intPairing_wallNormal_intCast, hx, zero_add] at hx'
    have hne : (wallHeight W.normal b.2 : ℝ) ≠ 0 := by
      rw [hm, wallHeight_add_nsmul_wallExponent]
      exact_mod_cast hh
    rcases mul_eq_zero.1 hx' with ht | ht
    · rw [Prod.ext (sub_eq_zero.1 ht) heb]
    · exact absurd ht hne

/-- Two lists of bends along one path with the same times and exponents have the same
coefficients. -/
theorem eq_of_map_fst_snd_eq (P : ℝ → ι → ℝ) (p : ℝ × k × (ι → ℤ))
    (l l' : List (ℝ × k × (ι → ℤ)))
    (he : l.map (fun b => (b.1, b.2.2)) = l'.map (fun b => (b.1, b.2.2)))
    (h : List.IsChain (fun a b => 𝔇.IsBend v (P b.1) a.2.1 a.2.2 b.2.1 b.2.2) (p :: l))
    (h' : List.IsChain (fun a b => 𝔇.IsBend v (P b.1) a.2.1 a.2.2 b.2.1 b.2.2) (p :: l')) :
    l = l' := by
  induction l generalizing p l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons => simp at he
  | cons b l ih =>
    obtain _ | ⟨⟨t', c', e'⟩, l'⟩ := l'
    · simp at he
    obtain ⟨t, c, e⟩ := b
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, hel⟩ := he
    rw [List.isChain_cons_cons] at h h'
    obtain ⟨W, j, -, -, hj, -, -, hm, hc⟩ := exists_wall_of_isBend h.1
    obtain ⟨W', j', -, -, -, -, -, hm', hc'⟩ := exists_wall_of_isBend h'.1
    rw [hm] at hm'
    obtain ⟨rfl, hnn⟩ := eq_of_add_nsmul_eq hj hm'
    rw [← hnn] at hc'
    obtain rfl : c = c' := hc.trans hc'.symm
    rw [ih _ l' hel h.2 h'.2]

/-- A broken line is determined by the exponents that it carries. -/
theorem eq_of_map_exponent_eq {γ γ' : QuantumBrokenLine 𝔇 v m₀ Q}
    (h : γ.bends.map (fun b => b.2.2) = γ'.bends.map (fun b => b.2.2)) : γ = γ' := by
  have hcross : ∀ δ : QuantumBrokenLine 𝔇 v m₀ Q,
      List.IsChain (fun a b : ℝ × (ι → ℤ) => Crosses 𝔇
          (brokenPath m₀ (δ.bends.map fun b => (b.1, b.2.2)) Q b.1) a.2 b.2)
        ((0, m₀) :: δ.bends.map fun b => (b.1, b.2.2)) ∧
      (δ.bends.map fun b => (b.1, b.2.2)).Pairwise fun a b => a.1 < b.1 := by
    intro δ
    refine ⟨?_, δ.times_increasing.map _ fun a b hab => hab⟩
    have := δ.bend_rule
    rw [← List.map_cons (f := fun b : ℝ × k × (ι → ℤ) => (b.1, b.2.2)) (a := (0, 1, m₀)),
      List.isChain_map]
    refine this.imp ?_
    rintro a b ⟨-, hb⟩
    obtain ⟨W, j, hW, hx, hj, -, hh, hm, -⟩ := exists_wall_of_isBend hb
    exact ⟨W, j, hW, support_subset_wallHyperplane W hx, hj, hh, hm⟩
  have he : γ.bends.map (fun b => (b.1, b.2.2)) = γ'.bends.map (fun b => (b.1, b.2.2)) := by
    refine eq_of_map_snd_eq (0, m₀) _ _ ?_ (hcross γ).2 (hcross γ').2 (0, m₀) rfl (hcross γ).1
      (hcross γ').1
    simpa [List.map_map, Function.comp_def] using h
  apply eq_of_bends_eq
  refine eq_of_map_fst_snd_eq γ.path (0, 1, m₀) _ _ he (γ.bend_rule.imp fun _ _ hab => hab.2) ?_
  unfold QuantumBrokenLine.path
  rw [he]
  exact γ'.bend_rule.imp fun _ _ hab => hab.2

/-- In a chain of bends the exponents grow by exponents `p*(n)` with `n ≠ 0`: there is an `N`
with the sum of all, and its degree bounds the length of the chain and the degree of the
partial sums. -/
theorem exists_bound_of_isChain {P : ℝ → ι → ℝ} (p : ℝ × k × (ι → ℤ))
    (l : List (ℝ × k × (ι → ℤ)))
    (h : List.IsChain (fun a b => 𝔇.IsBend v (P b.1) a.2.1 a.2.2 b.2.1 b.2.2) (p :: l)) :
    ∃ N : ex →₀ ℕ, ((l.getLast?.map fun b => b.2.2).getD p.2.2) = p.2.2 + wallExponent B N ∧
      l.length ≤ N.degree ∧
      ∀ b ∈ l, ∃ n : ex →₀ ℕ, b.2.2 = p.2.2 + wallExponent B n ∧ n.degree ≤ N.degree := by
  induction l generalizing p with
  | nil => exact ⟨0, by simp [wallExponent_zero], by simp, by simp⟩
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    obtain ⟨W, j, -, -, hj, -, -, hm, -⟩ := exists_wall_of_isBend h.1
    obtain ⟨N, hN, hlen, hall⟩ := ih b h.2
    have hdeg : 0 < (j • W.normal).degree := by
      rw [map_nsmul, smul_eq_mul]
      exact Nat.mul_pos hj (degree_normal_pos W)
    have hlast : ((b :: l).getLast?.map fun c => c.2.2).getD p.2.2 =
        (l.getLast?.map fun c => c.2.2).getD b.2.2 := by
      cases l with
      | nil => simp
      | cons c l =>
        obtain ⟨d, hd⟩ : ∃ d, (c :: l).getLast? = some d :=
          ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil c l)⟩
        simp [List.getLast?_cons_cons, hd]
    refine ⟨j • W.normal + N, ?_, ?_, ?_⟩
    · rw [hlast, hN, hm, wallExponent_add, wallExponent_nsmul, add_assoc]
    · rw [List.length_cons, map_add]
      omega
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨j • W.normal, by rw [hm, wallExponent_nsmul], by rw [map_add]; omega⟩
      · obtain ⟨n, hn, hd⟩ := hall c hc
        exact ⟨j • W.normal + n, by rw [hn, hm, wallExponent_add, wallExponent_nsmul, add_assoc],
          by rw [map_add, map_add]; omega⟩

/-- **The coefficient of a theta function is a finite sum.** Only finitely many broken lines
for `m₀` with end point `Q` have a given final exponent, in every scattering diagram: this is
where the source needs the exponents `p*(N⁺)` to lie in a strictly convex cone, and its
Injectivity Assumption, which every wall carries, suffices. -/
theorem finite_setOf_finalExponent_eq (a : ι → ℤ) :
    {γ : QuantumBrokenLine 𝔇 v m₀ Q | γ.finalExponent = a}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty 𝔇.walls with hempty | ⟨W₀, -⟩
  · refine Set.Subsingleton.finite fun γ _ γ' _ => eq_of_bends_eq ?_
    rw [bends_eq_nil_of_walls_eq_empty hempty γ, bends_eq_nil_of_walls_eq_empty hempty γ']
  by_cases hne : ∃ γ : QuantumBrokenLine 𝔇 v m₀ Q, γ.finalExponent = a
  swap
  · refine Set.Finite.subset Set.finite_empty fun γ hγ => ?_
    exact absurd ⟨γ, hγ⟩ hne
  obtain ⟨γ₀, hγ₀⟩ := hne
  obtain ⟨N₀, hN₀⟩ := exists_finalExponent_eq γ₀
  rw [hγ₀] at hN₀
  -- the exponents of degree at most that of `a - m₀`
  let T : Set (ι → ℤ) := (fun n => m₀ + wallExponent B n) '' {n | n.degree ≤ N₀.degree}
  have hTfin : T.Finite := Set.Finite.image _ (Finsupp.finite_of_degree_le _)
  have hinj : Function.Injective fun γ : QuantumBrokenLine 𝔇 v m₀ Q =>
      γ.bends.map fun b => b.2.2 := fun γ γ' h => eq_of_map_exponent_eq h
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  have : Finite T := hTfin.to_subtype
  refine ((List.finite_length_le T N₀.degree).image (List.map Subtype.val)).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hchain : List.IsChain (fun a b : ℝ × k × (ι → ℤ) =>
      𝔇.IsBend v (γ.path b.1) a.2.1 a.2.2 b.2.1 b.2.2) ((0, 1, m₀) :: γ.bends) :=
    γ.bend_rule.imp fun _ _ hab => hab.2
  obtain ⟨N, hN, hlen, hall⟩ := exists_bound_of_isChain (0, 1, m₀) γ.bends hchain
  have hNN : N = N₀ := by
    apply wallExponent_injective W₀
    have : γ.finalExponent = m₀ + wallExponent B N := hN
    rw [hγ, hN₀] at this
    exact (add_left_cancel this).symm
  subst hNN
  have hmem : ∀ e ∈ γ.bends.map (fun b => b.2.2), e ∈ T := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    obtain ⟨n, hn, hd⟩ := hall b hb
    exact ⟨n, hd, hn.symm⟩
  refine ⟨(γ.bends.map fun b => b.2.2).attach.map fun e => ⟨e.1, hmem e.1 e.2⟩, ?_, ?_⟩
  · simpa using hlen
  · simp [List.map_map, Function.comp_def]

/-- The theta function has no junk coefficient: it is the sum over the finite set of the broken
lines with the given final exponent. -/
theorem quantumTheta_eq_sum (hm : m₀ ≠ 0) (a : ι → ℤ) :
    𝔇.quantumTheta v Q m₀ a =
      ∑ γ ∈ (finite_setOf_finalExponent_eq (𝔇 := 𝔇) (v := v) (m₀ := m₀) (Q := Q) a).toFinset,
        γ.finalCoeff := by
  unfold ScatteringDiagram.quantumTheta
  rw [if_neg hm, finsum_eq_sum_of_support_subset _
    (s := (finite_setOf_finalExponent_eq (𝔇 := 𝔇) (v := v) (m₀ := m₀) (Q := Q) a).toFinset)]
  · refine Finset.sum_congr rfl fun γ hγ => if_pos ?_
    simpa using hγ
  · intro γ hγ
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra h
    exact hγ (if_neg h)

end Finite

end BrokenLineSanity

end Cluster
