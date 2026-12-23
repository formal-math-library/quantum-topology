/-
Tests of the signed Bollobás–Riordan polynomial.
-/
import Canon.Combinatorics.RibbonGraph.SignedBollobasRiordan
import Canon.Combinatorics.RibbonGraph.BollobasRiordan.Sanity
import Canon.Diagram.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Tests of the signed Bollobás–Riordan polynomial

* One bridge: `x + 1` when positive, `x^(1/2) y^(1/2) + x^(1/2) y^(-1/2)` when negative.
* On a negative bridge Chmutov–Pak's substitution gives the bracket `B + A d` of a crossing.
* One loop: `1 + y` when positive, `x^(-1/2) y^(1/2) + x^(1/2) y^(1/2)` when negative.
* Two interlaced loops with the signs `+` and `-`, with the term in `z ^ 2` of the torus.
* With all edges positive it gives back the unsigned polynomial after `x ↦ x + 1`, `z ↦ z ^ 2`.
-/

namespace Combinatorics.RibbonGraph

namespace SignedBollobasRiordanSanity

open AddMonoidAlgebra

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- Without negative edges the signed polynomial, evaluated at squares, is the unsigned
polynomial with `x + 1` for `x` and `z ^ 2` for `z`: its exponent of `z` is twice the genus. -/
theorem signed_empty_eval (u v z : ℚ) :
    ((G.signedBollobasRiordan ∅).coeff.sum fun e m => (m : ℚ) * (u ^ e.1.1 * v ^ e.1.2 * z ^ e.2)) =
      MvPolynomial.aeval ![u ^ 2 + 1, v ^ 2, z ^ 2] G.bollobasRiordan := by
  classical
  have := Fintype.ofFinite G.Edge
  have hle : ∀ F : Set G.Edge, G.underlyingGraph.rank F ≤ G.underlyingGraph.rank Set.univ :=
    fun F => rank_le_univ G F
  unfold signedBollobasRiordan bollobasRiordan
  rw [map_sum, coeff_sum]
  rw [← Finsupp.sum_finset_sum_index]
  · refine Finset.sum_congr rfl fun F _ => ?_
    rw [coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, add_sub_cancel_right]
    have e1 : (2 * ((G.underlyingGraph.rank Set.univ : ℤ) - G.underlyingGraph.rank ↑F) +
        ((((↑F : Set G.Edge) ∩ ∅).ncard : ℤ) - (((∅ : Set G.Edge) \ ↑F).ncard : ℤ))) =
        ((2 * (G.underlyingGraph.rank Set.univ - G.underlyingGraph.rank ↑F) : ℕ) : ℤ) := by
      have := hle ↑F
      simp
      omega
    rw [e1]
    have e2 : (2 * (G.underlyingGraph.nullity ↑F : ℤ) -
        ((((↑F : Set G.Edge) ∩ ∅).ncard : ℤ) - (((∅ : Set G.Edge) \ ↑F).ncard : ℤ))) =
        ((2 * G.underlyingGraph.nullity ↑F : ℕ) : ℤ) := by simp
    obtain ⟨g, hg, -, -⟩ := BollobasRiordanSanity.exponent_eq G (↑F : Set G.Edge)
    rw [e2, zpow_natCast, zpow_natCast, pow_mul, pow_mul, hg, Nat.mul_div_cancel_left _ two_pos,
      pow_mul z 2 g]
    simp
  · intro a; simp
  · intro a b₁ b₂; push_cast; ring
where
  rank_le_univ (G : RibbonGraph V H) (F : Set G.Edge) :
      G.underlyingGraph.rank F ≤ G.underlyingGraph.rank Set.univ := by
    refine Nat.sub_le_sub_left ?_ _
    refine Nat.card_le_card_of_surjective (Quotient.map' id fun a b h => ?_) fun q => ?_
    · exact Relation.EqvGen.mono (fun a b ⟨e, _, he⟩ => ⟨e, Set.mem_univ e, he⟩) _ _ h
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk'' a, rfl⟩

/-- Without negative edges the half-integral powers of `x` and `y` are integral. -/
theorem even_exponents {V H : Type} [Finite V] [Finite H] (G : RibbonGraph V H)
    (e : (ℤ × ℤ) × ℕ) (he : (G.signedBollobasRiordan ∅).coeff e ≠ 0) :
    Even e.1.1 ∧ Even e.1.2 := by
  classical
  have := Fintype.ofFinite G.Edge
  unfold signedBollobasRiordan at he
  rw [coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨F, -, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_single, Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hF
  obtain ⟨rfl, -⟩ := hF
  constructor <;> simp

/-- One edge between two vertices. -/
def bridge : RibbonGraph Bool Bool where
  vert := id
  flip := (!·)
  flip_flip := Bool.not_not
  flip_ne h := by simp
  next := 1
  vert_next _ := rfl
  exists_pow_next_eq h h' e := ⟨0, e⟩

/-- One loop. -/
def loop : RibbonGraph Unit Bool where
  vert _ := ()
  flip := (!·)
  flip_flip := Bool.not_not
  flip_ne h := by simp
  next := Equiv.swap false true
  vert_next _ := rfl
  exists_pow_next_eq h h' _ := by
    refine ⟨if h = h' then 0 else 1, ?_⟩
    cases h <;> cases h' <;> decide

/-- Two loops at one vertex, their ends alternating: the spine of a torus. -/
def interlaced : RibbonGraph Unit (Fin 4) where
  vert _ := ()
  flip h := h + 2
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.addRight 1
  vert_next _ := rfl
  exists_pow_next_eq h h' _ := by
    refine ⟨(h' - h).val, ?_⟩
    revert h h'
    decide

/-- The rank of a set of edges without edges is zero. -/
theorem rank_empty : G.underlyingGraph.rank ∅ = 0 := by
  have e : Quotient (Relation.EqvGen.setoid fun u v : ↥G.underlyingGraph.vertexSet =>
      ∃ a ∈ (∅ : Set G.Edge), G.underlyingGraph.IsLink a u v) ≃ V :=
    { toFun := Quotient.lift (fun u => u.1) fun a b h => by
        induction h with
        | rel a b h => obtain ⟨_, h, _⟩ := h; exact h.elim
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      invFun v := Quotient.mk _ ⟨v, Set.mem_univ v⟩
      left_inv q := by obtain ⟨a, rfl⟩ := Quotient.exists_rep q; rfl
      right_inv _ := rfl }
  unfold Graph.rank
  rw [Nat.card_congr e]
  simp [underlyingGraph, Set.ncard_univ]

/-- In a graph with one vertex every set of edges has rank zero. -/
theorem rank_of_unit {H : Type*} [Finite H] (G : RibbonGraph Unit H) (F : Set G.Edge) :
    G.underlyingGraph.rank F = 0 := by
  have : Subsingleton ↥G.underlyingGraph.vertexSet := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Nonempty ↥G.underlyingGraph.vertexSet := ⟨⟨(), Set.mem_univ _⟩⟩
  have : Nonempty (Quotient (Relation.EqvGen.setoid fun u v : ↥G.underlyingGraph.vertexSet =>
      ∃ e ∈ F, G.underlyingGraph.IsLink e u v)) := ⟨Quotient.mk _ ⟨(), Set.mem_univ _⟩⟩
  unfold Graph.rank
  rw [Nat.card_unique]
  simp [underlyingGraph]

/-- The bridge has rank one. -/
theorem rank_bridge : bridge.underlyingGraph.rank Set.univ = 1 := by
  have hall : ∀ a b : ↥bridge.underlyingGraph.vertexSet, Relation.EqvGen
      (fun u v : ↥bridge.underlyingGraph.vertexSet =>
      ∃ e ∈ (Set.univ : Set bridge.Edge), bridge.underlyingGraph.IsLink e u v) a b := by
    rintro ⟨a, _⟩ ⟨b, _⟩
    by_cases h : a = b
    · subst h; exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.rel _ _ ⟨bridge.edgeOf a, Set.mem_univ _, a, rfl, rfl, ?_⟩
      cases a <;> cases b <;> simp_all [bridge]
  have hsub : Subsingleton (Quotient (Relation.EqvGen.setoid fun u v :
      ↥bridge.underlyingGraph.vertexSet =>
      ∃ e ∈ (Set.univ : Set bridge.Edge), bridge.underlyingGraph.IsLink e u v)) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun a b => Quotient.sound (hall a b)⟩
  have : Nonempty (Quotient (Relation.EqvGen.setoid fun u v :
      ↥bridge.underlyingGraph.vertexSet =>
      ∃ e ∈ (Set.univ : Set bridge.Edge), bridge.underlyingGraph.IsLink e u v)) :=
    ⟨Quotient.mk _ ⟨true, Set.mem_univ _⟩⟩
  unfold Graph.rank
  rw [Nat.card_unique]
  simp [underlyingGraph]

/-- The number of cycles as the count of a finite type. -/
theorem numBoundary_of_eq [Fintype H] [DecidableEq H] (F : Set G.Edge) (σ : Equiv.Perm H)
    (n : ℕ) (hσ : G.next * G.flipOn F = σ)
    (hn : Diagram.numCycles σ = n)
    (hv : (Set.range G.vert)ᶜ = ∅) : G.numBoundary F = n := by
  unfold numBoundary
  rw [hσ, hv, Set.ncard_empty, Nat.add_zero, ← hn]
  unfold Diagram.numCycles
  classical
  rw [Nat.card_eq_fintype_card]
  exact @Fintype.card_congr _ _ (_) (_) (Equiv.refl _)

/-- No band is crossed when there is no edge. -/
theorem flipOn_empty : G.flipOn ∅ = 1 := by
  ext h
  simp [flipOn]

/-- A band that is there is crossed. -/
theorem flipOn_apply_of_mem (F : Set G.Edge) (h : H) (hF : G.edgeOf h ∈ F) :
    G.flipOn F h = G.flip h := by
  unfold flipOn
  exact if_pos hF

/-- The edges of the underlying graph are all edges. -/
theorem edgeSet_eq : G.underlyingGraph.edgeSet = Set.univ := rfl

/-- The only edge of the bridge. -/
theorem edge_bridge (e : bridge.Edge) : e = bridge.edgeOf true := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep e
  cases h
  · exact bridge.edgeOf_flip true
  · rfl

/-- The only edge of the loop. -/
theorem edge_loop (e : loop.Edge) : e = loop.edgeOf true := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep e
  cases h
  · exact loop.edgeOf_flip true
  · rfl

/-- A bridge has two boundary circles without its edge and one with it. -/
theorem numBoundary_bridge :
    bridge.numBoundary ∅ = 2 ∧ bridge.numBoundary {bridge.edgeOf true} = 1 := by
  constructor
  · refine numBoundary_of_eq bridge _ 1 2 ?_ (by decide) (by rw [Set.compl_empty_iff]; exact Set.range_eq_univ.2 fun v => ⟨v, rfl⟩)
    rw [flipOn_empty, mul_one]
    rfl
  · refine numBoundary_of_eq bridge _ (Equiv.swap false true) 1 ?_ (by decide) (by rw [Set.compl_empty_iff]; exact Set.range_eq_univ.2 fun v => ⟨v, rfl⟩)
    refine Equiv.ext fun h => ?_
    have : bridge.edgeOf h ∈ ({bridge.edgeOf true} : Set bridge.Edge) := edge_bridge _
    rw [Equiv.Perm.mul_apply, flipOn_apply_of_mem _ _ _ this]
    cases h <;> rfl

/-- A loop has one boundary circle without its edge and two with it. -/
theorem numBoundary_loop :
    loop.numBoundary ∅ = 1 ∧ loop.numBoundary {loop.edgeOf true} = 2 := by
  constructor
  · refine numBoundary_of_eq loop _ (Equiv.swap false true) 1 ?_ (by decide) (by rw [Set.compl_empty_iff]; exact Set.range_eq_univ.2 fun v => ⟨true, rfl⟩)
    rw [flipOn_empty, mul_one]
    rfl
  · refine numBoundary_of_eq loop _ 1 2 ?_ (by decide) (by rw [Set.compl_empty_iff]; exact Set.range_eq_univ.2 fun v => ⟨true, rfl⟩)
    refine Equiv.ext fun h => ?_
    have : loop.edgeOf h ∈ ({loop.edgeOf true} : Set loop.Edge) := edge_loop _
    rw [Equiv.Perm.mul_apply, flipOn_apply_of_mem _ _ _ this]
    cases h <;> rfl

/-- The sum over the subgraphs of a graph with one edge. -/
theorem signed_of_one (e₀ : G.Edge) (h : ∀ e, e = e₀) (N : Set G.Edge) :
    G.signedBollobasRiordan N =
      single ((2 * ((G.underlyingGraph.rank Set.univ : ℤ) - G.underlyingGraph.rank ∅) - N.ncard,
          2 * (G.underlyingGraph.nullity ∅ : ℤ) + N.ncard),
        G.numComponentsOn ∅ + G.underlyingGraph.nullity ∅ - G.numBoundary ∅) 1 +
      single ((2 * ((G.underlyingGraph.rank Set.univ : ℤ) - G.underlyingGraph.rank {e₀}) + N.ncard,
          2 * (G.underlyingGraph.nullity {e₀} : ℤ) - N.ncard),
        G.numComponentsOn {e₀} + G.underlyingGraph.nullity {e₀} - G.numBoundary {e₀}) 1 := by
  classical
  have hN : {e₀} ∩ N = N ∧ N \ {e₀} = (∅ : Set G.Edge) := by
    constructor <;> ext e <;> simp [h e]
  unfold signedBollobasRiordan
  refine (Finset.sum_congr (s₂ := ({∅, {e₀}} : Finset (Finset G.Edge))) ?_ fun _ _ => rfl).trans ?_
  · ext F
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hF : e₀ ∈ F
    · right; ext e; simp [h e, hF]
    · left; ext e; simp [h e, hF]
  · rw [Finset.sum_pair (by simp [Finset.ext_iff])]
    simp [Finset.coe_singleton, hN.1, hN.2, sub_eq_add_neg]

/-- The nullity of no edges is zero. -/
theorem nullity_empty : G.underlyingGraph.nullity ∅ = 0 := by
  simp [Graph.nullity]

/-- One positive bridge: `x + 1`. -/
theorem signed_bridge :
    bridge.signedBollobasRiordan ∅ = single ((2, 0), 0) 1 + single ((0, 0), 0) 1 := by
  have hu : ({bridge.edgeOf true} : Set bridge.Edge) = Set.univ :=
    Set.eq_univ_of_forall edge_bridge
  have hn : bridge.underlyingGraph.nullity {bridge.edgeOf true} = 0 := by
    rw [Graph.nullity, hu, edgeSet_eq, Set.inter_univ, rank_bridge, ← hu, Set.ncard_singleton]
  rw [signed_of_one bridge _ edge_bridge, nullity_empty, rank_empty, hn, numBoundary_bridge.1,
    numBoundary_bridge.2]
  simp [numComponentsOn, rank_empty, hu, rank_bridge]

/-- One negative bridge: `x^(1/2) y^(1/2) + x^(1/2) y^(-1/2)`. -/
theorem signed_bridge_neg :
    bridge.signedBollobasRiordan Set.univ =
      single ((1, 1), 0) 1 + single ((1, -1), 0) 1 := by
  have hu : ({bridge.edgeOf true} : Set bridge.Edge) = Set.univ :=
    Set.eq_univ_of_forall edge_bridge
  have hn : bridge.underlyingGraph.nullity {bridge.edgeOf true} = 0 := by
    rw [Graph.nullity, hu, edgeSet_eq, Set.inter_univ, rank_bridge, ← hu, Set.ncard_singleton]
  have hc : (Set.univ : Set bridge.Edge).ncard = 1 := by rw [← hu, Set.ncard_singleton]
  rw [signed_of_one bridge _ edge_bridge, nullity_empty, rank_empty, hn, numBoundary_bridge.1,
    numBoundary_bridge.2, hc]
  simp [numComponentsOn, rank_empty, hu, rank_bridge]

/-- Chmutov–Pak's substitution on one negative bridge, a crossing whose two splittings give one
and two circles: the bracket `B + A d` comes out, with `A = a ^ 2`, `B = b ^ 2`, `d = c ^ 2`.  With
`s(F)` of the opposite sign the sum would be `A ^ 2 / B + B d`, which is no polynomial. -/
theorem signed_bridge_neg_bracket (a b c : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 2 * ((bridge.signedBollobasRiordan Set.univ).coeff.sum fun e m =>
      (m : ℚ) * ((b * c / a) ^ e.1.1 * (a * c / b) ^ e.1.2 * (1 / c ^ 2) ^ e.2)) =
      b ^ 2 + a ^ 2 * c ^ 2 := by
  rw [signed_bridge_neg, coeff_add, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by push_cast; ring), coeff_single, coeff_single,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [zpow_one, zpow_neg, pow_zero, mul_one, Int.cast_one, one_mul]
  field_simp
  ring

/-- One positive loop: `1 + y`. -/
theorem signed_loop :
    loop.signedBollobasRiordan ∅ = single ((0, 0), 0) 1 + single ((0, 2), 0) 1 := by
  have hn : loop.underlyingGraph.nullity {loop.edgeOf true} = 1 := by
    rw [Graph.nullity, edgeSet_eq, Set.univ_inter, rank_of_unit, Set.ncard_singleton]
  rw [signed_of_one loop _ edge_loop, nullity_empty, rank_of_unit, rank_of_unit, rank_of_unit, hn,
    numBoundary_loop.1, numBoundary_loop.2]
  simp [numComponentsOn, rank_of_unit]

/-- One negative loop: `x^(-1/2) y^(1/2) + x^(1/2) y^(1/2)`. -/
theorem signed_loop_neg :
    loop.signedBollobasRiordan Set.univ = single ((-1, 1), 0) 1 + single ((1, 1), 0) 1 := by
  have hu : ({loop.edgeOf true} : Set loop.Edge) = Set.univ := Set.eq_univ_of_forall edge_loop
  have hn : loop.underlyingGraph.nullity {loop.edgeOf true} = 1 := by
    rw [Graph.nullity, edgeSet_eq, Set.univ_inter, rank_of_unit, Set.ncard_singleton]
  have hc : (Set.univ : Set loop.Edge).ncard = 1 := by rw [← hu, Set.ncard_singleton]
  rw [signed_of_one loop _ edge_loop, nullity_empty, rank_of_unit, rank_of_unit, rank_of_unit, hn,
    numBoundary_loop.1, numBoundary_loop.2, hc]
  simp [numComponentsOn, rank_of_unit]

/-- The two edges of the interlaced loops. -/
theorem edge_interlaced (e : interlaced.Edge) :
    e = interlaced.edgeOf 0 ∨ e = interlaced.edgeOf 1 := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep e
  fin_cases h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (interlaced.edgeOf_flip 0)
  · exact Or.inr (interlaced.edgeOf_flip 1)

/-- The two edges are different. -/
theorem edge_interlaced_ne : interlaced.edgeOf 0 ≠ interlaced.edgeOf 1 := fun e => by
  rcases (Quotient.exact e : (1 : Fin 4) = 0 ∨ (1 : Fin 4) = interlaced.flip 0) with e | e <;>
    exact absurd e (by decide)

/-- The edge of an end of the interlaced loops. -/
theorem edgeOf_interlaced (h : Fin 4) : interlaced.edgeOf h =
    if h = 0 ∨ h = 2 then interlaced.edgeOf 0 else interlaced.edgeOf 1 := by
  fin_cases h
  · rfl
  · rfl
  · exact interlaced.edgeOf_flip 0
  · exact interlaced.edgeOf_flip 1

/-- The boundary circles of the four subgraphs of the interlaced loops. -/
theorem numBoundary_interlaced :
    interlaced.numBoundary ∅ = 1 ∧ interlaced.numBoundary {interlaced.edgeOf 0} = 2 ∧
      interlaced.numBoundary {interlaced.edgeOf 1} = 2 ∧
      interlaced.numBoundary Set.univ = 1 := by
  have hv : (Set.range interlaced.vert)ᶜ = ∅ := by
    rw [Set.compl_empty_iff]
    exact Set.range_eq_univ.2 fun v => ⟨0, rfl⟩
  refine ⟨numBoundary_of_eq interlaced _ (Equiv.addRight 1) 1 ?_ (by decide +kernel) hv,
    numBoundary_of_eq interlaced _ (Equiv.swap 0 3 * Equiv.swap 1 2) 2 ?_ (by decide +kernel) hv,
    numBoundary_of_eq interlaced _ (Equiv.swap 0 1 * Equiv.swap 2 3) 2 ?_ (by decide +kernel) hv,
    numBoundary_of_eq interlaced _ (Equiv.addRight 3) 1 ?_ (by decide +kernel) hv⟩
  · rw [flipOn_empty, mul_one]
    rfl
  · refine Equiv.ext fun h => ?_
    show interlaced.next (interlaced.flipOn _ h) = _
    by_cases hh : h = 0 ∨ h = 2
    · rw [flipOn_apply_of_mem _ _ _ (by simp [edgeOf_interlaced h, hh])]
      rcases hh with rfl | rfl <;> rfl
    · rw [show interlaced.flipOn _ h = h from if_neg (by
        simp [edgeOf_interlaced h, hh, edge_interlaced_ne.symm])]
      revert hh
      revert h
      decide
  · refine Equiv.ext fun h => ?_
    show interlaced.next (interlaced.flipOn _ h) = _
    by_cases hh : h = 0 ∨ h = 2
    · rw [show interlaced.flipOn _ h = h from if_neg (by
        simp [edgeOf_interlaced h, hh, edge_interlaced_ne])]
      rcases hh with rfl | rfl <;> rfl
    · rw [flipOn_apply_of_mem _ _ _ (by simp [edgeOf_interlaced h, hh])]
      revert hh
      revert h
      decide
  · refine Equiv.ext fun h => ?_
    show interlaced.next (interlaced.flipOn _ h) = _
    rw [flipOn_apply_of_mem _ _ _ (Set.mem_univ _)]
    revert h
    decide

/-- Two interlaced loops with the signs `+` and `-`: the term with both loops has `z ^ 2`. -/
theorem signed_interlaced :
    interlaced.signedBollobasRiordan {interlaced.edgeOf 1} =
      single ((-1, 1), 0) 1 + single ((-1, 3), 0) 1 + single ((1, 1), 0) 1 +
        single ((1, 3), 2) 1 := by
  classical
  have h01 := edge_interlaced_ne
  have hu : ({interlaced.edgeOf 0, interlaced.edgeOf 1} : Set interlaced.Edge) = Set.univ :=
    Set.eq_univ_of_forall fun e => by simpa using edge_interlaced e
  unfold signedBollobasRiordan
  refine (Finset.sum_congr (s₂ := ({∅, {interlaced.edgeOf 0}, {interlaced.edgeOf 1},
    {interlaced.edgeOf 0, interlaced.edgeOf 1}} : Finset (Finset interlaced.Edge))) ?_
      fun _ _ => rfl).trans ?_
  · ext F
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hF : ∀ G' : Finset interlaced.Edge, (interlaced.edgeOf 0 ∈ F ↔ interlaced.edgeOf 0 ∈ G') →
        (interlaced.edgeOf 1 ∈ F ↔ interlaced.edgeOf 1 ∈ G') → F = G' := fun G' a b => by
      ext e
      rcases edge_interlaced e with rfl | rfl
      · exact a
      · exact b
    by_cases a : interlaced.edgeOf 0 ∈ F <;> by_cases b : interlaced.edgeOf 1 ∈ F
    · exact Or.inr (Or.inr (Or.inr (hF _ (by simp [a]) (by simp [b]))))
    · exact Or.inr (Or.inl (hF _ (by simp [a]) (by simp [b, h01.symm])))
    · exact Or.inr (Or.inr (Or.inl (hF _ (by simp [a, h01]) (by simp [b]))))
    · exact Or.inl (hF _ (by simp [a]) (by simp [b]))
  · have hne : ∀ e : interlaced.Edge, ∀ F : Finset interlaced.Edge, e ∈ F → (∅ : Finset _) ≠ F :=
      fun e F he h => absurd (h ▸ he) (Finset.notMem_empty e)
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne _ _ (Finset.mem_singleton_self _), hne _ _ (Finset.mem_singleton_self _),
          hne _ _ (Finset.mem_insert_self _ _)⟩),
      Finset.sum_insert (by simp [Finset.ext_iff, h01, h01.symm]),
      Finset.sum_pair (by simp [Finset.ext_iff, h01, h01.symm])]
    obtain ⟨n0, n1, n2, n3⟩ := numBoundary_interlaced
    simp [Graph.nullity, edgeSet_eq, rank_of_unit, numComponentsOn, hu, n0, n1, n2, n3,
      Set.ncard_pair, h01, h01.symm, ← add_assoc]
    have hc : Nat.card interlaced.Edge = 2 := by
      rw [← Set.ncard_univ, ← hu, Set.ncard_pair h01]
    simp [hc]

end SignedBollobasRiordanSanity

end Combinatorics.RibbonGraph
