import Canon.Braid.Closure.Sanity
import Canon.ColoredJones.LinkFunction
import Canon.ColoredJones.StateSum.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.Braid.FramedMarkov
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.Existence
import Canon.Lemmas.ColoredJones.FramedNormalizedTrefoil
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.RefinedNotions.ColoredJones.QuantumTraceMirror
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.ColoredJones.ColouredMirror

/-!
# Tests for the coloured Jones function of a framed link

* Every braid word has a closed braid which, with the vertical field, has the quantum trace of
  the word along its cycles as coloured Jones function; a framed link has a coloured Jones
  function exactly when it is a closure of a braid with the blackboard framing
  (`Braid.IsBlackboardClosure`); the relation is kept by isotopies of framed links, and
  renumbering the components permutes the variables.
* Values that every coloured Jones function takes: `1` when all components carry the colour `1`
  of the trivial module, and `0` as soon as one component carries the colour `0`; so the zero
  function is the coloured Jones function of no framed link.  For a knot the function is the
  quantum trace of a word all of whose strands carry one colour, and at a colour `N ≥ 1` it is
  `[N]` times the polynomial of the word with its first strand cut open, which is the factor of
  the framing times a Laurent polynomial in `q = T⁴` with integer coefficients.
* The braid word does not matter: two braid words whose closed braids, with the vertical field,
  are isotopic framed links have Markov equivalent braids with the same exponent sum
  (`Braid.markovEquiv_and_exponentSum_eq_of_framed_isotopic`, Markov's theorem for framed
  links).  Hence a framed knot has at most one coloured Jones function, and all coloured Jones
  functions of a framed link agree when every component carries the same colour.
* The closed braid does not matter for links with coloured components either.  By Markov's
  theorem for links with numbered components (`Braid.lMarkovEquiv_of_isotopic_closedBraids`)
  the two braids, their slots labelled by the components through them, are joined by Markov
  moves that respect the labels; conjugation keeps the quantum trace and a stabilisation
  multiplies it by the factor of a kink on one component; and the framing of a component fixes
  the signed number of its self-crossings in a closed braid
  (`Braid.weightedExponent_diag_eq_of_framed_isotopic`).  Hence a framed link has at most one
  coloured Jones function, variable by variable, and for an unknot with one kink next to a round
  unknot the function with its two variables exchanged is not a coloured Jones function.  With
  Alexander's theorem for framed links, every framed link in `ℝ³` has exactly one coloured Jones
  function.
* The variable: when `T` is the source's `q^(1/4)` and the source's generators close to negative
  crossings, its recipe gives the function of this file with `T⁻¹` for `T`.
* Examples: the round circle with the vertical field has the function `n ↦ [n]`, and so has the
  closed braid of `σ₀ σ₁⁻¹` on three strands, an unknot with two kinks of opposite signs; the
  closures of the generator on two strands and of its inverse, unknots with one kink, have
  `n ↦ T^(∓(n² - 1)) [n]`, and in the closed braid of the generator the strand that moves away
  from the axis passes over the other, a positive crossing; at the colour `2` the value of a
  kink is not `[2]` times a Laurent polynomial in
  `q = T⁴`, while every closed braid that is a knot with the framing `0` has a function whose
  quotient by `[N]` is one; a right-handed trefoil with framing `0` has the value
  `[2] (t + t³ - t⁴)`, `t = T⁴`, at the colour `2`, and with `T⁻¹` for the source's `q^(1/4)` it
  has the value of the source's formula at every colour; the unlink of two components has
  `n ↦ [n 0] [n 1]`; the closure of the square of the generator, a Hopf link, takes the values
  `[4]`, `[2]` and `[6]` at the colours `(2, 2)`, `(1, 2)` and `(2, 3)`; for an unknot with one
  kink next to a round unknot the first variable is the colour of the component with the kink.
-/

namespace ColoredJones

open LaurentPolynomial
open scoped Manifold

section General

/-- A closed braid of a word with the vertical field has the quantum trace of the word, with
the strand in position `k` coloured by the variable of the component `c k` that passes through
its starting point, as coloured Jones function. -/
theorem isColoredJonesFunction_of_isClosedBraid {m p : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} (hK : Braid.IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) (c : Fin m → Fin p)
    (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k')
    (hcK : ∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) :
    IsColoredJonesFunction K fun n => quantumTraceB w fun k => n (c k) :=
  ⟨m, w, K, c, hK, hb, Knot.FramedLink.IsotopicB.refl K, hc, hcK, fun _ => rfl⟩

/-- Let `f j` be base slots of the cycles of the permutation of the word `w`, one in each cycle,
and let `c k` be the number of the cycle of the slot `k`.  Then the closed braid of `w` whose
component `j` starts in the slot `f j`, at the point `(m - f j, 0, 0)`, has with the vertical
field the coloured Jones function `n ↦ quantumTraceB w (n ∘ c)`. -/
theorem exists_isColoredJonesFunction_of_base {m p : ℕ} (w : List (Fin (m - 1) × Bool))
    (f : Fin p → Fin m) (c : Fin m → Fin p) (hf : ∀ j, c (f j) = j)
    (hc : ∀ k, (Braid.strandPerm w).SameCycle (f (c k)) k)
    (hc' : ∀ k k', (Braid.strandPerm w).SameCycle k k' → c k = c k') :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p,
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧
        (∀ j, K.toFun j 0 = !₂[(m : ℝ) - f j, 0, 0]) ∧
        IsColoredJonesFunction K fun n => quantumTraceB w fun k => n (c k) := by
  have hex : ∀ k : Fin m, ∃! j : Fin p, (Braid.strandPerm w).SameCycle (f j) k := by
    intro k
    refine ⟨c k, hc k, fun j hj => ?_⟩
    rw [← hf j]
    exact hc' _ _ hj
  have hL := Braid.ClosedBraid.isClosedBraid_closedBraid w f hex
  have hLf := Braid.ClosedBraid.isClosedBraidFrom_closedBraid w f hex
  refine ⟨Braid.upright _ hL.isBraided, hL, Braid.isBlackboard_upright _ _,
    fun j => Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hLf j, ?_⟩
  refine isColoredJonesFunction_of_isClosedBraid (K := Braid.upright _ hL.isBraided) hL
    (Braid.isBlackboard_upright _ _) c (fun k k' => ⟨fun h => ?_, hc' k k'⟩)
    (fun k => exists_apply_eq_of_isClosedBraidFrom hLf (hc k))
  have h1 := hc k
  rw [h] at h1
  exact h1.symm.trans (hc k')

/-- Every braid word has a closed braid `K` which, with the vertical field, has a coloured Jones
function: the quantum trace of the word in which the strands are coloured along the cycles of
the permutation of the word, `c k` being the number of the component of `K` that closes the
cycle of the slot `k`. -/
theorem exists_isColoredJonesFunction {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    ∃ (p : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) (c : Fin m → Fin p),
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧
        Function.Surjective c ∧
        (∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k') ∧
        IsColoredJonesFunction K fun n => quantumTraceB w fun k => n (c k) := by
  set ρ := Braid.strandPerm w with hρ
  set f := Braid.ClosedBraid.cycleMin ρ with hf
  have hex := Braid.ClosedBraid.existsUnique_sameCycle_cycleMin ρ
  set c : Fin m → Fin (Braid.ClosedBraid.numCycles ρ) := fun k => (hex k).choose with hcdef
  have hc : ∀ k, ρ.SameCycle (f (c k)) k := fun k => (hex k).choose_spec.1
  have hcu : ∀ k y, ρ.SameCycle (f y) k → y = c k := fun k y hy => (hex k).choose_spec.2 y hy
  have hfc : ∀ j, c (f j) = j := fun j => (hcu (f j) j (Equiv.Perm.SameCycle.refl _ _)).symm
  have hc' : ∀ k k', ρ.SameCycle k k' → c k = c k' := fun k k' h => hcu k' (c k) ((hc k).trans h)
  obtain ⟨K, hK, hb, -, hJ⟩ := exists_isColoredJonesFunction_of_base w f c hfc hc hc'
  refine ⟨_, K, c, hK, hb, fun j => ⟨f j, hfc j⟩, fun k k' => ⟨fun h => ?_, hc' k k'⟩, hJ⟩
  have h1 := hc k
  rw [h] at h1
  exact h1.symm.trans (hc k')

/-- A framed link has a coloured Jones function exactly when it is a closure of some braid with
the blackboard framing (`Braid.IsBlackboardClosure`): the closed braid of a word with the
vertical field, isotopic to the link as a framed link, is what both relations ask for. -/
theorem exists_isColoredJonesFunction_iff_isBlackboardClosure {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    (∃ J : (Fin p → ℕ) → ℤ[T;T⁻¹], IsColoredJonesFunction L J) ↔
      ∃ (m : ℕ) (β : Braid.BraidGroup m), Braid.IsBlackboardClosure β L := by
  constructor
  · rintro ⟨J, m, w, K, c, hK, hb, hiso, -⟩
    exact ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w), w, K, rfl, hK, hb, hiso⟩
  · rintro ⟨m, β, h⟩
    exact exists_isColoredJonesFunction_of_isBlackboardClosure h

/-- A coloured Jones function of a framed link is one of every framed link isotopic to it. -/
theorem isColoredJonesFunction_of_isotopic {p : ℕ}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (hL : L.IsotopicB L') : IsColoredJonesFunction L' J := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  exact ⟨m, w, K, c, hK, hb, hiso.trans hL, hc, hcK, hJ⟩

/-- The variables of the coloured Jones function follow the numbering of the components: if the
components of `L` are renumbered, the `j`-th component of `L.reindex σ` being the `σ j`-th
component of `L`, then the variables of the function are permuted in the same way. -/
theorem isColoredJonesFunction_reindex {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (σ : Equiv.Perm (Fin p)) :
    IsColoredJonesFunction (L.reindex σ) fun n => J fun i => n (σ.symm i) := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  refine ⟨m, w, K.reindex σ, fun k => σ.symm (c k), hK.reindex σ, fun i t => hb (σ i) t,
    hiso.reindex σ, fun k k' => ?_, fun k => ?_, fun n => hJ _⟩
  · rw [Equiv.apply_eq_iff_eq]
    exact hc k k'
  · obtain ⟨t, ht⟩ := hcK k
    refine ⟨t, ?_⟩
    rw [Knot.FramedLink.reindex_toFun, Equiv.apply_symm_apply]
    exact ht

/-- The coloured Jones function of a framed link takes the value `1` when all components carry
the colour `1`. -/
theorem isColoredJonesFunction_apply_one {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) : J (fun _ => 1) = 1 := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  rw [hJ]
  exact quantumTrace_colour_one w

/-- The coloured Jones function of a framed link vanishes as soon as one component carries the
colour `0`. -/
theorem isColoredJonesFunction_eq_zero_of_colour_zero {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (n : Fin p → ℕ) (i : Fin p) (hi : n i = 0) : J n = 0 := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  obtain ⟨f, hf, -⟩ := hK
  have hinj : Function.Injective fun j => c (f j) := by
    intro j j' hjj
    exact (hf (f j')).unique ((hc _ _).1 hjj) (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hinj) i
  rw [hJ]
  refine quantumTrace_eq_zero_of_colour_zero w _ (f j) ?_
  have hj' : c (f j) = i := hj
  rw [hj', hi]

/-- The zero function is the coloured Jones function of no framed link. -/
theorem not_isColoredJonesFunction_zero {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    ¬ IsColoredJonesFunction L (fun _ => 0) := by
  intro h
  have h1 := isColoredJonesFunction_apply_one h
  exact zero_ne_one h1

/-- The coloured Jones function of a framed knot is the quantum trace of a braid word all of
whose strands carry the colour of the knot. -/
theorem isColoredJonesFunction_knot {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} (h : IsColoredJonesFunction K J) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)), ∀ n, J n = quantumTraceB w fun _ => n 0 := by
  obtain ⟨m, w, K', c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  refine ⟨m, w, fun n => ?_⟩
  rw [hJ]
  congr 1
  funext k
  rw [Subsingleton.elim (c k) 0]

/-- **A knot with one strand cut open.**  A framed knot is isotopic to the closed braid, with
its blackboard framing, of a braid word `w` such that at every colour `N ≥ 1` the coloured Jones
function of the knot is the quantum integer `[N]` times the factor `T^(-(N² - 1) e)` of the
framing, `e` being the exponent sum of `w`, times the polynomial
`ColoredJones.normalized N m w` of the word with its first strand cut open. -/
theorem isColoredJonesFunction_knot_eq_qInt_mul
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction K J) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosedBraid w K'.toLink ∧ K'.IsBlackboard ∧
        K'.IsotopicB K ∧ ∀ N : ℕ, 1 ≤ N → J (fun _ => N) =
          QuantumGroup.qInt v N *
            (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N m w) := by
  obtain ⟨m, w, K', c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  refine ⟨m, w, K', hK, hb, hiso, fun N hN => ?_⟩
  have hm : 0 < m := by
    obtain ⟨f, -⟩ := hK
    exact Nat.pos_of_ne_zero fun h0 => (h0 ▸ f 0).elim0
  rw [hJ, quantumTrace_eq_unnormalized N m hN hm w, unnormalized_of_ne_zero N hm.ne',
    mul_left_comm]

/-- **Integrality.**  A framed knot is isotopic to the closed braid, with its blackboard
framing, of a braid word `w` such that at every colour `N ≥ 1` the coloured Jones function of
the knot is the quantum integer `[N]` times the factor `T^(-(N² - 1) e)` of the framing, `e`
being the exponent sum of `w`, times a Laurent polynomial in `q = T⁴` with integer
coefficients.  So the fractional power `q^(1/4) = T` enters through the framing only, and for
the framing `e = 0` the quotient of the function by `[N]` lies in `ℤ[q, q⁻¹]`. -/
theorem isColoredJonesFunction_knot_integral
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction K J) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosedBraid w K'.toLink ∧ K'.IsBlackboard ∧
        K'.IsotopicB K ∧ ∀ N : ℕ, 1 ≤ N → ∃ P : ℤ[T;T⁻¹], J (fun _ => N) =
          QuantumGroup.qInt v N *
            (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) *
              AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P) := by
  obtain ⟨m, w, K', c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  refine ⟨m, w, K', hK, hb, hiso, fun N hN => ?_⟩
  have hm : 0 < m := by
    obtain ⟨f, -⟩ := hK
    exact Nat.pos_of_ne_zero fun h0 => (h0 ▸ f 0).elim0
  have hw : (Braid.strandPerm w).IsCycleOn Set.univ :=
    ⟨(Braid.strandPerm w).bijective.bijOn_univ, fun x _ y _ =>
      (hc x y).1 (Subsingleton.elim _ _)⟩
  obtain ⟨P, hP⟩ := exists_mapDomain_eq_normalized N m hN hm w hw
  refine ⟨P, ?_⟩
  rw [hJ, hP, quantumTrace_eq_unnormalized N m hN hm w, unnormalized_of_ne_zero N hm.ne',
    mul_left_comm]

/-- **The braid word does not matter when all components carry one colour.**  Two coloured
Jones functions of one framed link, read off any two closed braid presentations, take the same
value when every component carries the colour `N`: by Markov's theorem the two braids are Markov
equivalent, the framings give the two words the same exponent sum, and the quantum trace at one
colour is invariant under the Markov moves up to the factor of the framing. -/
theorem isColoredJonesFunction_apply_const_unique {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J J' : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (h' : IsColoredJonesFunction L J') (N : ℕ) :
    J (fun _ => N) = J' fun _ => N := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  obtain ⟨m', w', K', c', hK', hb', hiso', hc', hcK', hJ'⟩ := h'
  rw [hJ, hJ']
  change quantumTraceB w (fun _ => N) = quantumTraceB w' fun _ => N
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    obtain ⟨f, hf, -⟩ := hK
    obtain ⟨f', hf', -⟩ := hK'
    have hm : m = 0 := Nat.eq_zero_of_not_pos fun h0 => (hf ⟨0, h0⟩).choose.elim0
    have hm' : m' = 0 := Nat.eq_zero_of_not_pos fun h0 => (hf' ⟨0, h0⟩).choose.elim0
    subst hm hm'
    have hw : ∀ u : List (Fin (0 - 1) × Bool), u = [] := fun u =>
      List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
    rw [hw w, hw w']
  · have hm : 1 ≤ m := by
      obtain ⟨f, -⟩ := hK
      exact (f ⟨0, hp⟩).pos
    have hm' : 1 ≤ m' := by
      obtain ⟨f', -⟩ := hK'
      exact (f' ⟨0, hp⟩).pos
    obtain ⟨hM, he'⟩ := Braid.markovEquiv_and_exponentSum_eq_of_framed_isotopic hK hb hK' hb'
      (hiso.trans hiso'.symm)
    have he : wordExponent w = wordExponent w' := by
      rw [wordExponent_eq_exponentSum, wordExponent_eq_exponentSum, he']
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [quantumTrace_eq_zero_of_colour_zero w _ ⟨0, hm⟩ h0,
        quantumTrace_eq_zero_of_colour_zero w' _ ⟨0, hm'⟩ h0]
    · rw [quantumTrace_eq_unnormalized N m h0 hm w, quantumTrace_eq_unnormalized N m' h0 hm' w',
        unnormalized_eq_of_markovEquiv N w w' hM, he]

/-- **A framed knot has at most one coloured Jones function**: the braid word chosen in
`IsColoredJonesFunction` does not matter for a knot. -/
theorem isColoredJonesFunction_knot_unique {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {J J' : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} (h : IsColoredJonesFunction L J)
    (h' : IsColoredJonesFunction L J') : J = J' := by
  funext n
  have e : (fun _ : Fin 1 => n 0) = n := funext fun i => by rw [Subsingleton.elim i 0]
  have h1 := isColoredJonesFunction_apply_const_unique h h' (n 0)
  rwa [e] at h1

/-- The colours at the end of a braid word are the colours at the start, moved by the
permutation of the strands of the word. -/
theorem colourAfter_eq_comp_strandPerm {α : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n : Fin m → α) : colourAfter w n = n ∘ ⇑(Braid.strandPerm w) := by
  rw [colourAfter_eq_comp_toPerm, Braid.strandPerm_eq_toPerm_inv]

/-- Colours that are read off a labelling of the slots which is constant on the cycles of the
permutation of the word come back to their places at the end of the word. -/
theorem colourAfter_of_forall_strandPerm {ι : Type*} {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (N : ι → ℕ) (lab : Fin m → ι) (hlab : ∀ k, lab (Braid.strandPerm w k) = lab k) :
    colourAfter w (fun k => N (lab k)) = fun k => N (lab k) := by
  rw [colourAfter_eq_comp_strandPerm]
  funext k
  exact congrArg N (hlab k)

/-- **The quantum trace of a braid with coloured components under the Markov moves.**  Let the
slots of two braid words be labelled by the numbers of `p` components, constantly along the
cycles of the permutation of the strands, and let the two labelled braids be joined by Markov
moves that respect the labels.  For colours `N` of the components, the quantum trace of each
word, its strands coloured through the labels, times the power of `T` whose exponent is the sum
over the crossings of two strands of one component `i` of `±(N i ^ 2 - 1)` is the same for the
two words: conjugation does not change the quantum trace, and a stabilisation on the component
`i` multiplies it by `T ^ (∓(N i ^ 2 - 1))`. -/
theorem quantumTrace_mul_eq_of_lMarkovEquiv {p m m' : ℕ} (N : Fin p → ℕ)
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool)) (c : Fin m → Fin p)
    (c' : Fin m' → Fin p) (hc : ∀ k, c (Braid.strandPerm w k) = c k)
    (h : Braid.LMarkovEquiv (⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w), c⟩ :
        (n : ℕ) × Braid.BraidGroup n × (Fin n → Fin p))
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w'), c'⟩) :
    quantumTraceB w (fun k => N (c k)) *
        T (Braid.weightedExponent (fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0) w c) =
      quantumTraceB w' (fun k => N (c' k)) *
        T (Braid.weightedExponent (fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0) w' c') := by
  set φ : Fin p → Fin p → ℤ := fun x y => if x = y then (N x : ℤ) ^ 2 - 1 else 0 with hφ
  refine Braid.rel_of_lMarkovEquiv
    (R := fun x y => quantumTraceB x.2.1 (fun k => N (x.2.2 k)) *
        T (Braid.weightedExponent φ x.2.1 x.2.2) =
      quantumTraceB y.2.1 (fun k => N (y.2.2 k)) * T (Braid.weightedExponent φ y.2.1 y.2.2))
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ ?_ ?_ ?_ w w' c c' hc h
  · -- two words of one braid
    intro n u u' lab hlab hmk
    change quantumTraceB u (fun k => N (lab k)) * T (Braid.weightedExponent φ u lab) =
      quantumTraceB u' (fun k => N (lab k)) * T (Braid.weightedExponent φ u' lab)
    rw [quantumTrace_eq_of_braid_eq hmk _ (colourAfter_of_forall_strandPerm u N lab hlab),
      Braid.weightedExponent_congr φ hmk lab]
  · -- conjugation
    intro n w₁ w₂ lab lab' hlab hlab'
    change quantumTraceB (w₁ ++ w₂) (fun k => N (lab k)) *
        T (Braid.weightedExponent φ (w₁ ++ w₂) lab) =
      quantumTraceB (w₂ ++ w₁) (fun k => N (lab' k)) *
        T (Braid.weightedExponent φ (w₂ ++ w₁) lab')
    have h2 : colourAfter w₂ (fun k => N (lab k)) = fun k => N (lab' k) := by
      rw [colourAfter_eq_comp_strandPerm]
      funext k
      have e1 := hlab ((Braid.strandPerm w₁)⁻¹ k)
      have e2 := hlab' ((Braid.strandPerm w₁)⁻¹ k)
      have e3 : Braid.strandPerm w₁ ((Braid.strandPerm w₁)⁻¹ k) = k := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [Braid.strandPerm_append, Equiv.Perm.mul_apply, e3] at e1
      rw [e3] at e2
      exact congrArg N (e1.trans e2.symm)
    rw [quantumTrace_append_comm_of_colourAfter w₁ w₂ _
      (colourAfter_of_forall_strandPerm (w₁ ++ w₂) N lab hlab), h2,
      Braid.weightedExponent_append_comm φ w₁ w₂ lab lab' hlab hlab']
  · -- stabilisation
    intro n hn u e lab lab' hlab h1 h2
    obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 1 := ⟨n - 1, by omega⟩
    set um : List (Fin (m₀ + 1 + 1 - 1) × Bool) :=
      u.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), x.2) with hum
    change quantumTraceB (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
        (fun k => N (lab' k)) *
        T (Braid.weightedExponent φ (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
          lab') =
      quantumTraceB u (fun k => N (lab k)) * T (Braid.weightedExponent φ u lab)
    -- the labelling of the larger word is constant along the new letter and along the old word
    have hlast : lab ⟨m₀ + 1 - 1, by omega⟩ = lab (Fin.last m₀) := rfl
    have hswap : ∀ k, lab' (Braid.strandPerm
        [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] k) = lab' k := by
      intro k
      rw [Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul, Braid.BraidGroup.adjSwap,
        Equiv.swap_apply_def]
      split_ifs with ha hb
      · rw [ha]
        have e1 : lab' ⟨m₀ + 1 - 1 + 1, by omega⟩ = lab' (Fin.last (m₀ + 1)) := rfl
        have e0 : lab' ⟨m₀ + 1 - 1, by omega⟩ = lab ⟨m₀ + 1 - 1, by omega⟩ :=
          h1 ⟨m₀ + 1 - 1, by omega⟩
        rw [e1, h2, e0]
      · rw [hb]
        have e1 : lab' ⟨m₀ + 1 - 1 + 1, by omega⟩ = lab' (Fin.last (m₀ + 1)) := rfl
        have e0 : lab' ⟨m₀ + 1 - 1, by omega⟩ = lab ⟨m₀ + 1 - 1, by omega⟩ :=
          h1 ⟨m₀ + 1 - 1, by omega⟩
        rw [e1, h2, e0]
      · rfl
    have hum' : ∀ k, lab' (Braid.strandPerm um k) = lab' k := by
      rw [Braid.forall_strandPerm_iff, hum, ← Braid.BraidGroup.inclSucc_mk_mk]
      intro k
      induction k using Fin.lastCases with
      | last => rw [Braid.BraidGroup.toPerm_inclSucc_last]
      | cast j =>
        rw [Braid.BraidGroup.toPerm_inclSucc_castSucc, h1, h1]
        exact (Braid.forall_strandPerm_iff u lab).1 hlab j
    have hall : ∀ k, lab' (Braid.strandPerm
        ([((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] ++ um) k) = lab' k := by
      intro k
      rw [Braid.strandPerm_append, Equiv.Perm.mul_apply, hum', hswap]
    have hsnoc : (fun k => N (lab' k)) =
        (Fin.snoc (fun k => N (lab k)) (N (lab (Fin.last m₀))) : Fin (m₀ + 2) → ℕ) := by
      funext k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last, h2, hlast]
      | cast j => rw [Fin.snoc_castSucc, h1]
    have hword : (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um) =
        [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] ++ um := rfl
    have hstabw : um ++ [((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e)] = stabWord u e :=
      rfl
    have hq : quantumTraceB (((⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1 + 1 - 1)), e) :: um)
        (fun k => N (lab' k)) =
        T (-(((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) * (bif e then 1 else -1))) *
          quantumTraceB u (fun k => N (lab k)) := by
      rw [hword, quantumTrace_append_comm_of_colourAfter _ um _
        (colourAfter_of_forall_strandPerm _ N lab' hall),
        colourAfter_of_forall_strandPerm um N lab' hum', hstabw, hsnoc]
      exact quantumTrace_stabWord_of_colourAfter u e (fun k => N (lab k))
        (colourAfter_of_forall_strandPerm u N lab hlab)
    have hw := Braid.weightedExponent_stab φ hn u e lab lab' h1 h2
    have hφl : φ (lab ⟨m₀ + 1 - 1, by omega⟩) (lab ⟨m₀ + 1 - 1, by omega⟩) =
        (N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1 := by
      rw [hφ]
      simp only [if_true]
      rfl
    rw [hφl] at hw
    rw [hq, hw, T_add, mul_mul_mul_comm, ← mul_assoc, ← T_add]
    have hz : -(((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) * (bif e then 1 else -1)) +
        (if e = true then 1 else -1) * ((N (lab (Fin.last m₀)) : ℤ) ^ 2 - 1) = 0 := by
      cases e <;> simp
    rw [mul_comm (T _) (quantumTraceB u _), mul_assoc (quantumTraceB u _), ← T_add, hz, zero_add]

/-- **A framed link has at most one coloured Jones function.**  The closed braid presentation
chosen in `IsColoredJonesFunction` does not matter, for any number of components and any
colours, variable by variable: by Markov's theorem for links with numbered components the two
braids, their slots labelled by the components through them, are joined by Markov moves that
respect the labels; the quantum trace changes under these moves by the factors of the kinks
added to each component; and the framing of each component fixes the signed number of its
self-crossings in a closed braid. -/
theorem isColoredJonesFunction_unique {p : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J J' : (Fin p → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction L J) (h' : IsColoredJonesFunction L J') : J = J' := by
  obtain ⟨m, w, K, c, hK, hb, hiso, hc, hcK, hJ⟩ := h
  obtain ⟨m', w', K', c', hK', hb', hiso', hc', hcK', hJ'⟩ := h'
  funext N
  rw [hJ, hJ']
  obtain ⟨f, hf⟩ := id hK
  obtain ⟨f', hf'⟩ := id hK'
  have hcf : ∀ j, c (f j) = j := fun j => by
    obtain ⟨t, ht⟩ := hcK (f j)
    exact (K.toLink.injective
      (ht.trans (Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf j).symm)).1
  have hcf' : ∀ j, c' (f' j) = j := fun j => by
    obtain ⟨t, ht⟩ := hcK' (f' j)
    exact (K'.toLink.injective
      (ht.trans (Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf' j).symm)).1
  have hlab : ∀ k, c (Braid.strandPerm w k) = c k := fun k =>
    ((hc k (Braid.strandPerm w k)).2 ⟨1, by rw [zpow_one]⟩).symm
  have hlab' : ∀ k, c' (Braid.strandPerm w' k) = c' k := fun k =>
    ((hc' k (Braid.strandPerm w' k)).2 ⟨1, by rw [zpow_one]⟩).symm
  have hKK' : K.IsotopicB K' := hiso.trans hiso'.symm
  have hM := Braid.lMarkovEquiv_of_isotopic_closedBraids hf hf' hKK'.toLink hlab hcf hlab' hcf'
  have h1 := quantumTrace_mul_eq_of_lMarkovEquiv N w w' c c' hlab hM
  rw [Braid.weightedExponent_diag_eq_of_framed_isotopic hf hb hf' hb' hKK' hlab hcf hlab' hcf'
    fun x => (N x : ℤ) ^ 2 - 1] at h1
  exact (isUnit_T _).mul_left_inj.1 h1

/-- **Every framed link has exactly one coloured Jones function.**  By Alexander's theorem for
framed links, a framed oriented link in `ℝ³` is isotopic, as a framed link, to a closed braid
with its blackboard framing: the link is made to wind around the vertical axis, and the twists
by which its field differs from the vertical field are traded for kinks.  So the link has a
coloured Jones function, and by `isColoredJonesFunction_unique` it has only one. -/
theorem existsUnique_isColoredJonesFunction {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) :
    ∃! J : (Fin p → ℕ) → ℤ[T;T⁻¹], IsColoredJonesFunction L J := by
  obtain ⟨L₁, h01, hbr⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := L.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨N, w, C, hC, hw, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  have hcl : Braid.IsBlackboardClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) L :=
    ⟨w, Braid.upright C hC, rfl, hw, Braid.isBlackboard_upright C hC,
      (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))).symm⟩
  obtain ⟨J, hJ⟩ := exists_isColoredJonesFunction_of_isBlackboardClosure hcl
  exact ⟨J, hJ, fun J' hJ' => isColoredJonesFunction_unique hJ' hJ⟩

/-- **The source's recipe in the source's variable** (Garoufalidis and Lê, pages 1262 to 1264).
Read `T` as the source's `q ^ (1 / 4) = v ^ (1 / 2)`, as in `quantumTraceB`, and let the generator
`σ_i`, on which the braiding operator `B₊` acts, close to a negative crossing: the closed braid `K`
belongs to the word with every letter inverted.  A function `J` is the quantum trace of a braid that
closes in this way to `L`, restricted to the colours of the components, exactly when `J` with `T⁻¹`
for `T` is the coloured Jones function of `L` in the sense of `IsColoredJonesFunction`.  That the
generators close to negative crossings is what the source's value for the right-hand trefoil asks
(`isColoredJonesFunction_rightTrefoil`). -/
theorem isColoredJonesFunction_invert_iff_negative_crossings {p : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p) (J : (Fin p → ℕ) → ℤ[T;T⁻¹]) :
    IsColoredJonesFunction L (fun n => invert (J n)) ↔
      ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)
        (c : Fin m → Fin p),
        Braid.IsClosedBraid (w.map fun x => (x.1, !x.2)) K.toLink ∧ K.IsBlackboard ∧
          K.IsotopicB L ∧ (∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k') ∧
          (∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) ∧
          ∀ n, J n = quantumTraceB w fun k => n (c k) := by
  have key {m : ℕ} (w : List (Fin (m - 1) × Bool)) (c : Fin m → Fin p)
      (hc : ∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k') (n : Fin p → ℕ) :
      quantumTraceB (w.map fun x => (x.1, !x.2)) (fun k => n (c k)) =
        invert (quantumTraceB w fun k => n (c k)) :=
    RefinedNotions.ColoredJones.quantumTrace_mirror w _ <|
      colourAfter_of_forall_strandPerm w n c fun k =>
        (hc _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hmm {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
      (w.map fun x => (x.1, !x.2)).map (fun x => (x.1, !x.2)) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => by simp).trans (List.map_id w)
  constructor
  · rintro ⟨m, w, K, c, h1, h2, h3, h4, h5, h6⟩
    refine ⟨m, w.map fun x => (x.1, !x.2), K, c, (hmm w).symm ▸ h1, h2, h3,
      (Braid.ClosedBraid.strandPerm_map_not w).symm ▸ h4, h5, fun n => ?_⟩
    rw [key w c h4, ← h6]
    exact (involutive_invert (J n)).symm
  · rintro ⟨m, w, K, c, h1, h2, h3, h4, h5, h6⟩
    exact ⟨m, _, K, c, h1, h2, h3, (Braid.ClosedBraid.strandPerm_map_not w).symm ▸ h4, h5, fun n =>
      (congrArg invert (h6 n)).trans (key w c h4 n).symm⟩

end General

section Examples

/-- The round circle `t ↦ (cos t, sin t, 0)` with the constant vertical field: the unknot with
framing `0`. -/
noncomputable def unknotFramed : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := Knot.unknot
  framing := fun _ _ => EuclideanSpace.single 2 1
  contDiff_framing' := fun _ => contDiff_const
  periodic_framing' := fun _ _ => rfl
  not_tangent' := fun i t c => Braid.isBraided_unknot.not_tangent i t c

/-- The unknot with framing `0` has the coloured Jones function `n ↦ [n]`. -/
theorem isColoredJonesFunction_unknotFramed :
    IsColoredJonesFunction unknotFramed fun n => QuantumGroup.qInt v (n 0) := by
  obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
  have h := isColoredJonesFunction_of_isClosedBraid (K := unknotFramed)
    Braid.ClosedBraid.isClosedBraid_nil_unknot (fun _ _ => rfl) (fun _ => 0)
    (fun k k' => by
      rw [Subsingleton.elim k k']
      exact iff_of_true rfl (Equiv.Perm.SameCycle.refl _ _))
    (fun k => ⟨0, by
      rw [Subsingleton.elim k (f 0)]
      exact Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf 0⟩)
  have hval : (fun n : Fin 1 → ℕ =>
      quantumTraceB ([] : List (Fin (1 - 1) × Bool)) fun _ => n 0) =
        fun n => QuantumGroup.qInt v (n 0) := by
    funext n
    rw [quantumTrace_nil_eq]
    simp
  rw [← hval]
  exact h

/-- A braid word on `m` strands whose permutation has one cycle has a closed braid `K` with one
component, a knot, which has with the vertical field the coloured Jones function
`n ↦ quantumTraceB w (n, …, n)`. -/
theorem exists_isColoredJonesFunction_knot {m : ℕ} (w : List (Fin (m - 1) × Bool)) (k₀ : Fin m)
    (h : ∀ k, (Braid.strandPerm w).SameCycle k₀ k) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧
        IsColoredJonesFunction K fun n => quantumTraceB w fun _ => n 0 := by
  obtain ⟨K, hK, hb, -, hJ⟩ := exists_isColoredJonesFunction_of_base w (fun _ => k₀)
    (fun _ => (0 : Fin 1)) (fun j => (Subsingleton.elim j 0).symm) h (fun _ _ _ => rfl)
  exact ⟨K, hK, hb, hJ⟩

/-- **Integrality at the framing `0`.**  A braid word on `m + 1` strands whose permutation of
the strands is a single cycle and whose exponent sum is `0` has a closed braid which, with the
vertical field, is a framed knot with the framing `0`; its coloured Jones function `J` is at
every colour `N ≥ 1` the quantum integer `[N]` times a Laurent polynomial in `q = T⁴` with
integer coefficients: `J(N) / [N]` lies in `ℤ[q, q⁻¹]`. -/
theorem exists_isColoredJonesFunction_knot_framing_zero {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) (hw : ∀ k, (Braid.strandPerm w).SameCycle 0 k)
    (he : wordExponent w = 0) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧ IsColoredJonesFunction K J ∧
        ∀ N : ℕ, 1 ≤ N → ∃ P : ℤ[T;T⁻¹], J (fun _ => N) =
          QuantumGroup.qInt v N * AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_knot w 0 hw
  refine ⟨K, _, hK, hb, hJ, fun N hN => ?_⟩
  have hcyc : (Braid.strandPerm w).IsCycleOn Set.univ :=
    ⟨(Braid.strandPerm w).bijective.bijOn_univ, fun x _ y _ => (hw x).symm.trans (hw y)⟩
  obtain ⟨P, hP⟩ := exists_mapDomain_eq_normalized N (m + 1) hN (Nat.succ_pos m) w hcyc
  refine ⟨P, ?_⟩
  rw [hP, quantumTrace_eq_unnormalized N (m + 1) hN (Nat.succ_pos m) w, unnormalized_succ, he,
    mul_zero, neg_zero, T_zero, one_mul]

/-- The closed braid of one crossing of two strands with the vertical field, an unknot with one
kink, has the coloured Jones function `n ↦ T^(-(n² - 1)) [n]` for the generator and
`n ↦ T^(n² - 1) [n]` for its inverse. -/
theorem exists_isColoredJonesFunction_kink (s : Bool) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), s)] K.toLink ∧
        K.IsBlackboard ∧
        IsColoredJonesFunction K fun n =>
          T (-(((n 0 : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * QuantumGroup.qInt v (n 0) := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_knot [((0 : Fin (2 - 1)), s)] 0
    (fun k => by
      have hperm : Braid.strandPerm [((0 : Fin (2 - 1)), s)] = Equiv.swap (0 : Fin 2) 1 := by
        rw [Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
        rfl
      rw [hperm]
      fin_cases k
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩)
  refine ⟨K, hK, hb, ?_⟩
  have hval : (fun n : Fin 1 → ℕ =>
      quantumTraceB [((0 : Fin (2 - 1)), s)] fun _ => n 0) = fun n =>
        T (-(((n 0 : ℤ) ^ 2 - 1) * (bif s then 1 else -1))) * QuantumGroup.qInt v (n 0) := by
    funext n
    exact quantumTrace_kink (n 0) s
  rw [← hval]
  exact hJ

/-- **The sign of the crossing.**  Take the closed braid of the generator on two strands that
starts in the outer slot, at the point `(2, 0, 0)`, with the vertical field.  At the start its
velocity has positive second coordinate: it turns counterclockwise around the axis.  After one
turn it is in the inner slot, at the point `(1, 0, 0)`.  At its crossing, half a turn from the
start, it passes at height `-1 / 2` on its first turn, on which it moves towards the axis, and
at height `1 / 2` on its second turn, on which it moves away from the axis: the strand that
moves away from the axis passes over the other, a positive crossing.  Its coloured Jones
function is `n ↦ T^(-(n² - 1)) [n]`, the value of a positive kink. -/
theorem isColoredJonesFunction_kink_crossing
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid [((0 : Fin (2 - 1)), true)] K.toLink) (hb : K.IsBlackboard)
    (h0 : K.toFun 0 0 = !₂[2, 0, 0]) :
    0 < deriv (K.toFun 0) 0 1 ∧ K.toFun 0 Real.pi = !₂[1, 0, 0] ∧
      K.toFun 0 (Real.pi / 2) = !₂[-(3 / 2), 0, -(1 / 2)] ∧
      K.toFun 0 (3 * Real.pi / 2) = !₂[-(3 / 2), 0, 1 / 2] ∧
      IsColoredJonesFunction K fun n =>
        T (-((n 0 : ℤ) ^ 2 - 1)) * QuantumGroup.qInt v (n 0) := by
  have hturn : 0 < deriv (K.toFun 0) 0 1 := by
    have h := hK.angular_velocity_pos 0 0
    have h' : 0 < K.toFun 0 0 0 * deriv (K.toFun 0) 0 1 - K.toFun 0 0 1 * deriv (K.toFun 0) 0 0 :=
      h
    rw [h0] at h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero] at h'
    linarith
  obtain ⟨f, hf⟩ := hK
  obtain ⟨L, ⟨g, hg⟩, -, hL0, hLπ, hL1, hL2⟩ := Braid.ClosureSanity.isClosedBraid_σ_crossing
  have hf0 : f 0 = 0 := by
    have h := Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hf 0
    have h' : K.toFun 0 0 = !₂[((2 : ℕ) : ℝ) - ((f 0 : Fin 2) : ℕ), 0, 0] := h
    rw [h0] at h'
    have h2 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h') 0
    simp only [Matrix.cons_val_zero, Nat.cast_ofNat] at h2
    have h3 : (((f 0 : Fin 2) : ℕ) : ℝ) = 0 := by linarith
    exact_mod_cast h3
  have hg0 : g 0 = 0 := by
    have h := Braid.ClosedBraid.apply_zero_of_isClosedBraidFrom hg 0
    rw [hL0] at h
    have h2 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp) h) 0
    simp only [Matrix.cons_val_zero, Nat.cast_ofNat] at h2
    have h3 : (((g 0 : Fin 2) : ℕ) : ℝ) = 0 := by linarith
    exact_mod_cast h3
  have hfg : f = g := funext fun c => by rw [Subsingleton.elim c 0, hf0, hg0]
  subst hfg
  have key : ∀ t, K.toFun 0 t = L 0 t := fun t => (hf.2 0 t).trans (hg.2 0 t).symm
  refine ⟨hturn, (key _).trans hLπ, (key _).trans hL1, (key _).trans hL2, ?_⟩
  have hperm : Braid.strandPerm [((0 : Fin (2 - 1)), true)] = Equiv.swap (0 : Fin 2) 1 := by
    rw [Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
    rfl
  have hcyc : ∀ k k' : Fin 2,
      (Braid.strandPerm [((0 : Fin (2 - 1)), true)]).SameCycle k k' := by
    rw [hperm]
    intro k k'
    fin_cases k <;> fin_cases k'
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact Equiv.Perm.SameCycle.refl _ _
  have hJ := isColoredJonesFunction_of_isClosedBraid (K := K) ⟨f, hf⟩ hb (fun _ => (0 : Fin 1))
    (fun k k' => ⟨fun _ => hcyc k k', fun _ => rfl⟩)
    (fun k => by
      fin_cases k
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨Real.pi, by rw [key, hLπ]; norm_num⟩)
  have hval : (fun n : Fin 1 → ℕ =>
      quantumTraceB [((0 : Fin (2 - 1)), true)] fun _ => n 0) = fun n =>
        T (-((n 0 : ℤ) ^ 2 - 1)) * QuantumGroup.qInt v (n 0) := by
    funext n
    rw [quantumTrace_kink (n 0) true]
    simp
  rw [← hval]
  exact hJ

/-- **The fractional power in general.**  Without the framing `0` integrality fails: the closed
braid of the generator on two strands with the vertical field, an unknot with the framing `1`,
has a coloured Jones function whose value `T⁻³ [2]` at the colour `2` is not `[2]` times a
Laurent polynomial in `q = T⁴`: it contains the fractional power `q^(1/4) = T`. -/
theorem exists_isColoredJonesFunction_kink_not_integral :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), true)] K.toLink ∧ K.IsBlackboard ∧
        IsColoredJonesFunction K J ∧
        ¬ ∃ P : ℤ[T;T⁻¹], J (fun _ => 2) =
          QuantumGroup.qInt v 2 * AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_kink true
  refine ⟨K, _, hK, hb, hJ, ?_⟩
  rintro ⟨P, hP⟩
  have h2 : (QuantumGroup.qInt v 2 : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h0
    have hq : (QuantumGroup.qInt v 2 : ℤ[T;T⁻¹]) = T 2 + T (-2) := by
      have := QuantumGroup.qInt_natCast (v := v) 2
      rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at this
      rw [this]
      simp [Finset.sum_range_succ, val_v_zpow]
    simp only [hq] at h1
    simp at h1
  have h3 : (T (-3) : ℤ[T;T⁻¹]) = AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P := by
    apply mul_left_cancel₀ h2
    rw [← hP, mul_comm]
    norm_num
  have h4 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (-3)) h3
  have h5 : (AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P).coeff (-3) = 0 := by
    change Finsupp.mapDomain (fun k : ℤ => 4 * k) P.coeff (-3) = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    simp only at hk
    omega
  simp only [h5] at h4
  simp at h4

/-- The closed braid of `σ₀ σ₁⁻¹` on three strands with the vertical field, an unknot with a
positive and a negative kink, has the coloured Jones function `n ↦ [n]` of the round circle
with the vertical field, to which it is isotopic as a framed knot. -/
theorem exists_isColoredJonesFunction_opposite_kinks :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid [((0 : Fin (3 - 1)), true), (1, false)] K.toLink ∧
        K.IsBlackboard ∧
        IsColoredJonesFunction K fun n => QuantumGroup.qInt v (n 0) := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_knot
    [((0 : Fin (3 - 1)), true), (1, false)] 0 (by decide)
  refine ⟨K, hK, hb, ?_⟩
  have hval : (fun n : Fin 1 → ℕ =>
      quantumTraceB [((0 : Fin (3 - 1)), true), (1, false)] fun _ => n 0) = fun n =>
        QuantumGroup.qInt v (n 0) := by
    funext n
    exact quantumTrace_opposite_kinks (n 0)
  rw [← hval]
  exact hJ

/-- The closed braid of `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands with the vertical field, a
right-handed trefoil with framing `0`, has a coloured Jones function whose value at the colour
`2` is `[2] (t + t³ - t⁴)` with `t = T⁴`: the value `[2]` of the unknot times the Jones
polynomial of the right-handed trefoil. -/
theorem exists_isColoredJonesFunction_trefoil :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (5 - 1)), true), (0, true), (0, true), (1, false),
          (2, false), (3, false)] K.toLink ∧
        K.IsBlackboard ∧ IsColoredJonesFunction K J ∧
        J ![2] = (T 2 + T (-2)) * (T 4 + T 12 - T 16) := by
  obtain ⟨K, hK, hb, hJ⟩ := exists_isColoredJonesFunction_knot
    [((0 : Fin (5 - 1)), true), (0, true), (0, true), (1, false), (2, false), (3, false)] 0
    (by decide)
  exact ⟨K, _, hK, hb, hJ, quantumTrace_trefoil_framing_zero⟩

/-- **The source's value for the trefoil.**  In the variable of the statements on
`q`-holonomicity, where `T⁻¹` stands for the source's `q^(1/4)`, the value at the colour `2` of
the coloured Jones function of the right-handed trefoil with framing `0` is
`[2] (q⁻¹ + q⁻³ - q⁻⁴)`, `q = T⁴`: the value at `n = 2` of the source's formula for the
right-hand trefoil with framing `0`. -/
theorem exists_isColoredJonesFunction_trefoil_invert :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (5 - 1)), true), (0, true), (0, true), (1, false),
          (2, false), (3, false)] K.toLink ∧
        K.IsBlackboard ∧ IsColoredJonesFunction K J ∧
        invert (J ![2]) = (T 2 + T (-2)) * (T (-4) + T (-12) - T (-16)) := by
  obtain ⟨K, J, hK, hb, hJ, h2⟩ := exists_isColoredJonesFunction_trefoil
  refine ⟨K, J, hK, hb, hJ, ?_⟩
  rw [h2]
  simp [add_comm]

/-- **The framing of a closed braid.**  A knot that is the closed braid of a word, with the vertical
field, has the exponent sum of the word as self-linking number. -/
theorem isSelfLinkingNumber_wordExponent {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : Braid.IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) : K.IsSelfLinkingNumber (wordExponent w) := by
  obtain ⟨f, hf⟩ := id hK
  have h := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_writhe hb
    hf.isProjectionOf_planeDiagram
  rwa [hK.writhe_eq_exponentSum hf.isProjectionOf_planeDiagram, ← wordExponent_eq_exponentSum] at h

/-- **The source's formula for the trefoil** (Garoufalidis and Lê, page 1254), at every colour `n`.
Let `K` be a right-handed trefoil with framing `0`: a framed knot isotopic to `Knot.rightTrefoil`
with self-linking number `0`.  For the source's `q ^ (1 / 4)` take `T⁻¹`, that is, apply `invert` to
the values of the coloured Jones function of `K`.  Then, with `q = T ^ 4` after this substitution,
`J_K(n) = q ^ (1 / 2 - n / 2) / (1 - q⁻¹) *
  ∑_{k < n} q ^ (-k n) (1 - q ^ (-n)) (1 - q ^ (1 - n)) ⋯ (1 - q ^ (k - n))`,
here with the denominator `1 - q⁻¹` on the other side. -/
theorem isColoredJonesFunction_rightTrefoil {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} (hK : K.toLink.IsotopicB Knot.rightTrefoil)
    (h0 : K.IsSelfLinkingNumber 0) (hJ : IsColoredJonesFunction K J) (n : ℕ) :
    (1 - T (-4)) * invert (J ![n]) =
      T (2 * (1 - (n : ℤ))) * ∑ k ∈ Finset.range n, T (-(4 * ((k : ℤ) * n))) *
        ∏ j ∈ Finset.range (k + 1), (1 - T (4 * ((j : ℤ) - n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isColoredJonesFunction_eq_zero_of_colour_zero hJ ![0] 0 rfl]
    simp
  obtain ⟨m, w, K', hw, hb, hiso, hJ'⟩ := isColoredJonesFunction_knot_eq_qInt_mul hJ
  have he : wordExponent w = 0 := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
    (Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_of_isotopic hiso
      (isSelfLinkingNumber_wordExponent hw hb)) h0
  have hnorm := normalized_eq_normalized_of_isClosure
    ⟨w, K'.toLink, rfl, hw, Knot.Link.IsotopicB.refl _⟩ isClosure_mk_cube_rightTrefoil
    (Knot.Link.equivalent_iff_isotopic.2 (hiso.toLink.trans hK)) n
  have hJn : J ![n] = QuantumGroup.qInt v n *
      normalized n 2 [(0, true), (0, true), (0, true)] := by
    rw [← hnorm, show (![n] : Fin 1 → ℕ) = fun _ => n from funext fun i => by simp, hJ' n hn, he]
    simp
  have hf : framedNormalized n 5
      [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] =
        invert (normalized n 2 [(0, true), (0, true), (0, true)]) := by
    have he5 : wordExponent ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) = 0 := by simp [wordExponent]
    have hw5 : ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) =
        stabWord (m := 3) (stabWord (m := 2) (stabWord (m := 1)
          (([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool)).map
            fun x => (x.1, !x.2)) true) true) true := rfl
    rw [framedNormalized_eq_T_mul_normalized, he5, mul_zero, neg_zero, T_zero, one_mul, hw5,
      normalized_stabWord, normalized_stabWord, normalized_stabWord, normalized_mirror n 1]
  rw [hJn, ← one_sub_mul_unknot_mul_framedNormalized_leftTrefoil, hf, map_mul, invert_qInt,
    quantumTrace_const_one_nil]

/-- The closed braid of the trivial braid on two strands with the vertical field, an unlink of
two round circles, has the coloured Jones function `n ↦ [n 0] [n 1]`. -/
theorem exists_isColoredJonesFunction_unlink :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2,
      Braid.IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) K.toLink ∧
        K.IsBlackboard ∧
        IsColoredJonesFunction K fun n =>
          QuantumGroup.qInt v (n 0) * QuantumGroup.qInt v (n 1) := by
  obtain ⟨K, hK, hb, -, hJ⟩ := exists_isColoredJonesFunction_of_base
    ([] : List (Fin (2 - 1) × Bool)) id id (fun _ => rfl)
    (fun _ => Equiv.Perm.SameCycle.refl _ _)
    (fun k k' h => by
      rw [Braid.strandPerm_nil] at h
      exact Equiv.Perm.sameCycle_one.1 h)
  refine ⟨K, hK, hb, ?_⟩
  have hval : (fun n : Fin 2 → ℕ =>
      quantumTraceB ([] : List (Fin (2 - 1) × Bool)) fun k => n (id k)) = fun n =>
        QuantumGroup.qInt v (n 0) * QuantumGroup.qInt v (n 1) := by
    funext n
    rw [quantumTrace_nil_eq, Fin.prod_univ_two]
    rfl
  rw [← hval]
  exact hJ

/-- The closed braid of the square of the generator on two strands with the vertical field, a
Hopf link, has a coloured Jones function with the values `[4]`, `[2]` and `[6]` at the colours
`(2, 2)`, `(1, 2)` and `(2, 3)`. -/
theorem exists_isColoredJonesFunction_hopf :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2) (J : (Fin 2 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (2 - 1)), true), (0, true)] K.toLink ∧
        K.IsBlackboard ∧ IsColoredJonesFunction K J ∧
        J ![2, 2] = T 6 + T 2 + T (-2) + T (-6) ∧ J ![1, 2] = T 2 + T (-2) ∧
        J ![2, 3] = T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10) := by
  have hperm : Braid.strandPerm [((0 : Fin (2 - 1)), true), (0, true)] = 1 := by
    rw [Braid.strandPerm_cons, Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
    exact Equiv.swap_mul_self _ _
  obtain ⟨K, hK, hb, -, hJ⟩ := exists_isColoredJonesFunction_of_base
    [((0 : Fin (2 - 1)), true), (0, true)] id id (fun _ => rfl)
    (fun _ => Equiv.Perm.SameCycle.refl _ _)
    (fun k k' h => by
      rw [hperm] at h
      exact Equiv.Perm.sameCycle_one.1 h)
  exact ⟨K, _, hK, hb, hJ, quantumTrace_hopf_two_two, quantumTrace_hopf_one_two,
    quantumTrace_hopf_two_three⟩

/-- The variables follow the components.  The closed braid of the generator `σ₀` on three
strands has two components: the component `0`, which starts in the outermost slot at the point
`(3, 0, 0)`, runs through the crossing and is an unknot with one kink, and the component `1`,
which starts at the point `(1, 0, 0)`, is a round circle.  Its coloured Jones function takes
the value `T⁻³ [2]` at the colours `(2, 1)` and the value `[2]` at the colours `(1, 2)`: the
first variable is the colour of the component with the kink. -/
theorem exists_isColoredJonesFunction_kink_unknot :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2) (J : (Fin 2 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (3 - 1)), true)] K.toLink ∧
        K.IsBlackboard ∧ K.toFun 0 0 = !₂[3, 0, 0] ∧
        K.toFun 1 0 = !₂[1, 0, 0] ∧ IsColoredJonesFunction K J ∧
        J ![2, 1] = T (-3) * (T 2 + T (-2)) ∧ J ![1, 2] = T 2 + T (-2) := by
  obtain ⟨K, hK, hb, hstart, hJ⟩ := exists_isColoredJonesFunction_of_base
    [((0 : Fin (3 - 1)), true)] ![0, 2] ![0, 0, 1] (by decide) (by decide) (by decide)
  refine ⟨K, _, hK, hb, ?_, ?_, hJ, ?_, ?_⟩
  · rw [hstart 0]
    norm_num
  · rw [hstart 1]
    norm_num
  · have hcol : (fun k : Fin 3 => (![2, 1] : Fin 2 → ℕ) ((![0, 0, 1] : Fin 3 → Fin 2) k)) =
        ![2, 2, 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hcol, quantumTrace_singleton_eq, sum_states_triple]
    simp only [letterEntry_triple_left, Finset.sum_range_succ, Finset.sum_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.sum_univ_three,
      if_true, zero_add]
    norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one, mul_add, add_mul, sub_mul,
      mul_sub, ← T_add]
    abel
  · have hcol : (fun k : Fin 3 => (![1, 2] : Fin 2 → ℕ) ((![0, 0, 1] : Fin 3 → Fin 2) k)) =
        ![1, 1, 2] := by
      funext k
      fin_cases k <;> rfl
    rw [hcol, quantumTrace_singleton_eq, sum_states_triple]
    simp only [letterEntry_triple_left, Finset.sum_range_succ, Finset.sum_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.sum_univ_three,
      if_true, zero_add]
    norm_num [-T_mul, bPlus, fPlus_at_zero, mul_add, add_mul, sub_mul, mul_sub, ← T_add]
    abel

/-- **The variables cannot be exchanged.**  For the closed braid of the generator `σ₀` on three
strands, an unknot with one kink next to a round unknot, the coloured Jones function with its
two variables exchanged is not a coloured Jones function of the same framed link: a framed link
has only one coloured Jones function, and the value `T⁻³ [2]` at the colours `(2, 1)` is not the
value `[2]` at the colours `(1, 2)`. -/
theorem exists_isColoredJonesFunction_kink_unknot_not_swap :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2) (J : (Fin 2 → ℕ) → ℤ[T;T⁻¹]),
      Braid.IsClosedBraid [((0 : Fin (3 - 1)), true)] K.toLink ∧
        K.IsBlackboard ∧ IsColoredJonesFunction K J ∧
        ¬ IsColoredJonesFunction K fun n => J fun i => n (Equiv.swap 0 1 i) := by
  obtain ⟨K, J, hK, hb, -, -, hJ, h21, h12⟩ := exists_isColoredJonesFunction_kink_unknot
  refine ⟨K, J, hK, hb, hJ, fun h => ?_⟩
  have e := congrFun (isColoredJonesFunction_unique hJ h) ![2, 1]
  have hsw : (fun i : Fin 2 => (![2, 1] : Fin 2 → ℕ) (Equiv.swap 0 1 i)) = ![1, 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hsw, h21, h12] at e
  have h3 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 (by norm_num))) e
  simp only [map_mul, map_add, eval₂_T] at h3
  norm_num at h3

end Examples

end ColoredJones
