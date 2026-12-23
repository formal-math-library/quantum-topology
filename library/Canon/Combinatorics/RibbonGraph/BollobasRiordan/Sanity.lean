import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Combinatorics.RibbonGraph.Sanity
import Canon.Diagram.Basic
import Canon.Graph.Tutte
import Canon.Lemmas.CombinatorialMap.SubmapCount
import Canon.Lemmas.Graph.RankDeletionContraction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic

/-!
# Tests for the spanning subgraphs and the polynomial of a ribbon graph
-/

namespace Combinatorics.RibbonGraph.BollobasRiordanSanity

open MvPolynomial

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- The rank of a set of edges is the number of vertices less the number of components. -/
theorem rank_eq (F : Set G.Edge) :
    G.underlyingGraph.rank F = Nat.card V - Nat.card (Quotient (Relation.EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet => ∃ e ∈ F, G.underlyingGraph.IsLink e u v)) := by
  have h : G.underlyingGraph.vertexSet.ncard = Nat.card V := Set.ncard_univ V
  rw [← h]; rfl

/-- The components of a spanning subgraph are the classes of vertices under its edges. -/
theorem numComponentsOn_eq (F : Set G.Edge) :
    G.numComponentsOn F = Nat.card (Quotient (Relation.EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet => ∃ e ∈ F, G.underlyingGraph.IsLink e u v)) := by
  have hle := Nat.card_le_card_of_surjective
    (Quotient.mk (Relation.EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet => ∃ e ∈ F, G.underlyingGraph.IsLink e u v))
    Quotient.mk_surjective
  have hV : Nat.card G.underlyingGraph.vertexSet = Nat.card V :=
    Nat.card_congr (Equiv.Set.univ V)
  rw [numComponentsOn, rank_eq]
  omega

/-- With all edges the components are those of the underlying graph. -/
theorem numComponentsOn_univ :
    G.numComponentsOn Set.univ = G.underlyingGraph.numComponentsB := by
  rw [numComponentsOn_eq, Graph.numComponentsB]
  simp only [Set.mem_univ, true_and]

/-- Successive half-edges at a vertex are exactly those at one vertex. -/
theorem sameCycle_next_iff (h h' : H) : G.next.SameCycle h h' ↔ G.vert h = G.vert h' := by
  constructor
  · intro e
    obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, G.vert_next]
      exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · intro e
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' e
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩

/-- The vertices with a half-edge are the cycles of the successor. -/
theorem card_cycles_next :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.next)) = (Set.range G.vert).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun h => (⟨G.vert h, h, rfl⟩ : Set.range G.vert))
      fun a b e => Subtype.ext ((sameCycle_next_iff G a b).1 e)) ⟨?_, ?_⟩)
  · intro p q
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound ((sameCycle_next_iff G x y).2 (congrArg Subtype.val e))
  · rintro ⟨v, h, rfl⟩
    exact ⟨Quotient.mk _ h, rfl⟩

/-- A band is crossed exactly at the edges of the subgraph. -/
theorem flipOn_apply (F : Set G.Edge) [DecidablePred (· ∈ F)] (h : H) :
    G.flipOn F h = if G.edgeOf h ∈ F then G.flip h else h := by
  rw [flipOn]
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

/-- Without edges no band is crossed. -/
theorem flipOn_empty : G.flipOn ∅ = 1 :=
  Equiv.ext fun h => by classical rw [flipOn_apply, if_neg (Set.notMem_empty _)]; rfl

/-- With all edges every band is crossed. -/
theorem flipOn_univ : ⇑(G.flipOn Set.univ) = G.flip :=
  funext fun h => by classical rw [flipOn_apply, if_pos (Set.mem_univ _)]

/-- Without edges the surface is a disc for each vertex, with one boundary circle each. -/
theorem numBoundary_empty : G.numBoundary ∅ = Nat.card V := by
  rw [numBoundary, flipOn_empty, mul_one, card_cycles_next, Set.ncard_add_ncard_compl]

/-- The half-edges of the edges in a set are twice as many as the edges. -/
theorem card_halfEdges_in (F : Set G.Edge) :
    Nat.card {h : H // G.edgeOf h ∈ F} = 2 * F.ncard := by
  classical
  have hex : ∀ e : G.Edge, ∃ h, G.edgeOf h = e := Quotient.exists_rep
  choose r hr using hex
  rw [← Nat.card_coe_set_eq]
  refine Eq.trans (Nat.card_congr (β := Bool × F) ?_) (by simp [Nat.card_prod])
  refine Equiv.ofBijective (fun h => (decide (h.1 = r (G.edgeOf h.1)), ⟨_, h.2⟩)) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    simp only [Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at e
    obtain ⟨e1, e2⟩ := e
    refine Subtype.ext ?_
    rcases (Quotient.exact e2 : b = a ∨ b = G.flip a) with h | h
    · exact h.symm
    · rcases (Quotient.exact (hr (G.edgeOf a)) :
          a = r (G.edgeOf a) ∨ a = G.flip (r (G.edgeOf a))) with h1 | h1
      · exact h1.trans ((congrArg r e2).trans (e1.1 h1).symm)
      · have h2 : b = r (G.edgeOf a) := by rw [h, h1, G.flip_flip, ← h1]
        exact (e1.2 (h2.trans (congrArg r e2))).trans h2.symm
  · rintro ⟨b, ⟨e, he⟩⟩
    cases b
    · refine ⟨⟨G.flip (r e), by rwa [edgeOf_flip, hr]⟩, ?_⟩
      simp [edgeOf_flip, hr, G.flip_ne]
    · exact ⟨⟨r e, by rwa [hr]⟩, by simp [hr]⟩

/-- Every edge has exactly two ends, parallel edges and loops included. -/
theorem two_mul_card_edge : 2 * Nat.card G.Edge = Nat.card H := by
  rw [← Set.ncard_univ G.Edge, ← card_halfEdges_in G Set.univ]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun h => Set.mem_univ _)

/-- The orbits of the successor and of the exchange across the bands of a subgraph, with the
vertices without half-edges, are its components. -/
theorem card_orbits_add_isolated (F : Set G.Edge) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.next ⊔
        Equiv.Perm.SameCycle.setoid (G.flipOn F))) + (Set.range G.vert)ᶜ.ncard =
      G.numComponentsOn F := by
  classical
  rw [numComponentsOn_eq, ← Nat.card_coe_set_eq, ← Nat.card_sum]
  set S := Equiv.Perm.SameCycle.setoid G.next ⊔ Equiv.Perm.SameCycle.setoid (G.flipOn F)
  set R := Relation.EqvGen.setoid
    fun u v : G.underlyingGraph.vertexSet => ∃ e ∈ F, G.underlyingGraph.IsLink e u v
  let c : H → Quotient R := fun h => Quotient.mk R ⟨G.vert h, Set.mem_univ _⟩
  have hstep : ∀ h, c (G.flipOn F h) = c h := by
    intro h
    rw [flipOn_apply]
    split
    · next hF =>
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨G.edgeOf h, hF, G.flip h,
        G.edgeOf_flip h, rfl, congrArg G.vert (G.flip_flip h)⟩)
    · rfl
  have hc : S ≤ Setoid.ker c := sup_le
    (fun a b e => congrArg (Quotient.mk R) (Subtype.ext ((sameCycle_next_iff G a b).1 e)))
    (fun a b e => by
      obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq e
      show c a = c _
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep]
        exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)))
  let back : V → Quotient S ⊕ ↥(Set.range G.vert)ᶜ := fun v =>
    if hv : v ∈ Set.range G.vert then Sum.inl (Quotient.mk S hv.choose) else Sum.inr ⟨v, hv⟩
  have hback : ∀ h, back (G.vert h) = Sum.inl (Quotient.mk S h) := by
    intro h
    have hv : G.vert h ∈ Set.range G.vert := ⟨h, rfl⟩
    simp only [back, dif_pos hv, Sum.inl.injEq]
    exact Quotient.sound ((le_sup_left : Equiv.Perm.SameCycle.setoid G.next ≤ S)
      ((sameCycle_next_iff G _ _).2 hv.choose_spec))
  refine Nat.card_congr
    { toFun := Sum.elim (Quotient.lift c fun a b e => hc e)
        fun v => Quotient.mk R ⟨v.1, Set.mem_univ _⟩
      invFun := Quotient.lift (fun v => back v.1) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro u v e
    induction e with
    | rel u v huv =>
      obtain ⟨e, he, h, hh, hu, hv⟩ := huv
      rw [← hu, ← hv, hback, hback]
      refine congrArg Sum.inl (Quotient.sound
        ((le_sup_right : Equiv.Perm.SameCycle.setoid (G.flipOn F) ≤ S) ⟨1, ?_⟩))
      rw [zpow_one, flipOn_apply, hh, if_pos he]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro (q | ⟨v, hv⟩)
    · induction q using Quotient.inductionOn with
      | _ h => exact hback h
    · exact dif_neg hv
  · intro q
    induction q using Quotient.inductionOn with
    | _ v =>
      obtain ⟨v, hv'⟩ := v
      by_cases hv : v ∈ Set.range G.vert
      · obtain ⟨h, rfl⟩ := hv
        simp only [Quotient.lift_mk, hback, Sum.elim_inl]
        rfl
      · simp only [Quotient.lift_mk, back, dif_neg hv, Sum.elim_inr]

/-- Euler's formula: vertices and boundary circles of a spanning subgraph fall short of its edges
plus twice its components by twice a natural number, so the genus is a natural number and no
subtraction in the polynomial is cut off. -/
theorem exists_genus_subgraph (F : Set G.Edge) :
    ∃ g : ℕ, Nat.card V + G.numBoundary F + 2 * g = F.ncard + 2 * G.numComponentsOn F := by
  classical
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_genus G.next (G.flipOn F)
  refine ⟨g, ?_⟩
  have hinv : ∀ h, G.flipOn F (G.flipOn F h) = h := by
    intro h
    classical
    by_cases hF : G.edgeOf h ∈ F
    · rw [flipOn_apply G F h, if_pos hF, flipOn_apply, edgeOf_flip, if_pos hF, G.flip_flip]
    · simp [flipOn_apply, hF]
  have hmoved : Nat.card {h // G.flipOn F h ≠ h} = 2 * F.ncard := by
    rw [← card_halfEdges_in]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    classical
    rw [flipOn_apply]
    split <;> simp_all [G.flip_ne]
  have h1 := CombinatorialMapB.numOrbits_singleton_add_eq_card hinv hmoved
  rw [CombinatorialMapB.numOrbits_singleton] at h1
  have h2 := card_cycles_next G
  have h3 : (Set.range G.vert).ncard + (Set.range G.vert)ᶜ.ncard = Nat.card V :=
    Set.ncard_add_ncard_compl _
  have h4 := card_orbits_add_isolated G F
  rw [numBoundary]
  omega

/-- `k + n - bc` is twice the genus of the subgraph, so nothing is lost by halving it. -/
theorem exponent_eq (F : Set G.Edge) :
    ∃ g : ℕ, G.numComponentsOn F + G.underlyingGraph.nullity F - G.numBoundary F = 2 * g ∧
      G.numBoundary F ≤ G.numComponentsOn F + G.underlyingGraph.nullity F ∧
      Nat.card V + G.numBoundary F + 2 * g = F.ncard + 2 * G.numComponentsOn F := by
  obtain ⟨g, hg⟩ := exists_genus_subgraph G F
  have hE : (G.underlyingGraph.edgeSet ∩ F).ncard = F.ncard := by
    rw [show G.underlyingGraph.edgeSet = Set.univ from rfl, Set.univ_inter]
  have hn : G.underlyingGraph.nullity F = F.ncard - G.underlyingGraph.rank F := by
    rw [Graph.nullity, hE]
  have hr : G.underlyingGraph.rank F ≤ Nat.card V := by rw [rank_eq]; omega
  have hk : G.numComponentsOn F = Nat.card V - G.underlyingGraph.rank F := rfl
  have hrank : G.underlyingGraph.rank F ≤ F.ncard := by
    rw [← hE]
    exact Graph.rank_le_ncard_edgeSet_inter (Set.toFinite _) (Set.toFinite _) F
  exact ⟨g, by omega, by omega, hg⟩

/-- The genus `g` satisfies `V - E + bc = 2 k - 2 g`. -/
theorem two_mul_genus :
    Nat.card V + G.numBoundary Set.univ + 2 * G.genus =
      Nat.card G.Edge + 2 * G.numComponentsOn Set.univ := by
  obtain ⟨g, hg⟩ := exists_genus_subgraph G Set.univ
  rw [Set.ncard_univ] at hg
  rw [genus]
  omega

/-- At `z = 1` the polynomial is the Tutte polynomial at `(x, y + 1)`. -/
theorem bollobasRiordan_z_one :
    aeval (![X 0, X 1, 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) G.bollobasRiordan =
      aeval (![X 0, X 1 + 1] : Fin 2 → MvPolynomial (Fin 2) ℤ)
        G.underlyingGraph.tuttePolynomialB := by
  classical
  have := Fintype.ofFinite G.Edge
  have hfin : G.underlyingGraph.vertexSet.Finite ∧ G.underlyingGraph.edgeSet.Finite :=
    ⟨Set.toFinite _, Set.toFinite _⟩
  have hE : hfin.2.toFinset = Finset.univ := by ext; simp [underlyingGraph]
  rw [Graph.tuttePolynomialB, dif_pos hfin, bollobasRiordan, map_sum, map_sum, hE,
    Finset.powerset_univ]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun F _ => ?_
  simp [underlyingGraph]

/-- The exponent of `z` at the whole graph is its genus. -/
theorem exponent_univ :
    (G.numComponentsOn Set.univ + G.underlyingGraph.nullity Set.univ -
      G.numBoundary Set.univ) / 2 = G.genus := by
  obtain ⟨g, h1, -, h3⟩ := exponent_eq G Set.univ
  have h := two_mul_genus G
  rw [Set.ncard_univ] at h3
  omega

/-! ### Examples -/

/-- The cycles of a permutation, counted by a computation. -/
theorem card_cycles {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g)) = Diagram.numCycles g := by
  have : DecidableRel (Equiv.Perm.SameCycle.setoid g).r := fun a b =>
    inferInstanceAs (Decidable (g.SameCycle a b))
  unfold Diagram.numCycles
  convert Nat.card_eq_fintype_card

/-- The polynomial is the sum over any finite set that holds all the sets of edges. -/
theorem bollobasRiordan_eq (s : Finset (Finset G.Edge)) (h : ∀ F, F ∈ s) :
    G.bollobasRiordan = ∑ F ∈ s,
      (X 0 - 1) ^ (G.underlyingGraph.rank Set.univ - G.underlyingGraph.rank ↑F) *
        X 1 ^ G.underlyingGraph.nullity ↑F *
        X 2 ^ ((G.numComponentsOn ↑F + G.underlyingGraph.nullity ↑F - G.numBoundary ↑F) / 2) := by
  unfold bollobasRiordan
  refine Finset.sum_congr (Finset.ext fun F => ?_) fun F _ => rfl
  simp [h]

/-- A graph with one vertex has rank zero. -/
theorem rank_of_unit {H : Type*} [Finite H] (G : RibbonGraph Unit H) (F : Set G.Edge) :
    G.underlyingGraph.rank F = 0 := by
  have h := numComponentsOn_eq G F
  have : 0 < Nat.card (Quotient (Relation.EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet => ∃ e ∈ F, G.underlyingGraph.IsLink e u v)) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ ⟨(), Set.mem_univ _⟩⟩, inferInstance⟩
  have h1 : Nat.card Unit = 1 := by simp
  rw [numComponentsOn] at h
  omega

/-- A graph with one vertex is connected, every spanning subgraph of it too. -/
theorem numComponentsOn_of_unit {H : Type*} [Finite H] (G : RibbonGraph Unit H) (F : Set G.Edge) :
    G.numComponentsOn F = 1 := by
  simp [numComponentsOn, rank_of_unit]

/-- A graph with one vertex has nullity the number of edges. -/
theorem nullity_of_unit {H : Type*} [Finite H] (G : RibbonGraph Unit H) (F : Set G.Edge) :
    G.underlyingGraph.nullity F = F.ncard := by
  rw [Graph.nullity, rank_of_unit, show G.underlyingGraph.edgeSet = Set.univ from rfl,
    Set.univ_inter, Nat.sub_zero]

/-- A graph with one vertex has the polynomial `∑ y ^ n z ^ g` over its spanning subgraphs, with
`n` the number of edges of the subgraph and `g` its genus, `1 + bc + 2 g = n + 2`. -/
theorem bollobasRiordan_of_unit {H : Type*} [Finite H] (G : RibbonGraph Unit H)
    [Fintype G.Edge] :
    ∃ g : Finset G.Edge → ℕ, (∀ F : Finset G.Edge, 1 + G.numBoundary ↑F + 2 * g F = F.card + 2) ∧
      G.bollobasRiordan = ∑ F : Finset G.Edge, X 1 ^ F.card * X 2 ^ g F := by
  classical
  choose g hg hle hE using fun F : Finset G.Edge => exponent_eq G (↑F : Set G.Edge)
  refine ⟨g, fun F => ?_, ?_⟩
  · have h := hE F
    rw [numComponentsOn_of_unit, Set.ncard_coe_finset, Nat.card_unique] at h
    omega
  · rw [bollobasRiordan_eq G Finset.univ fun F => Finset.mem_univ F]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hg F, Nat.mul_div_cancel_left _ two_pos]
    simp [rank_of_unit, nullity_of_unit]

/-- A graph with one vertex, with an edge: the boundary is counted by the cycles alone. -/
theorem numBoundary_of_unit {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (G : RibbonGraph Unit H) (F : Set G.Edge) (σ : Equiv.Perm H)
    (hσ : ∀ h, G.flipOn F h = σ h) : G.numBoundary F = Diagram.numCycles (G.next * σ) := by
  have hr : (Set.range G.vert)ᶜ = (∅ : Set Unit) := by
    rw [Set.compl_empty_iff]
    exact Set.eq_univ_of_forall fun v => ⟨Classical.arbitrary H, Subsingleton.elim _ v⟩
  rw [numBoundary, hr, Set.ncard_empty, Nat.add_zero, card_cycles, Equiv.ext hσ]

/-- One vertex without edges: the polynomial is `1`, the disc has one boundary circle and genus
zero. -/
theorem point (G : RibbonGraph Unit Empty) :
    G.bollobasRiordan = 1 ∧ G.numBoundary ∅ = 1 ∧ G.genus = 0 := by
  have hE : IsEmpty G.Edge := ⟨fun e => by obtain ⟨h, -⟩ := Quotient.exists_rep e; exact h.elim⟩
  have hu : (Set.univ : Set G.Edge) = ∅ := Subsingleton.elim _ _
  have hb : G.numBoundary ∅ = 1 := by rw [numBoundary_empty]; simp
  refine ⟨?_, hb, ?_⟩
  · rw [bollobasRiordan_eq G {∅} (fun F => Finset.mem_singleton.2 (Subsingleton.elim _ _)),
      Finset.sum_singleton]
    simp [hu, numComponentsOn_of_unit, nullity_of_unit, rank_of_unit, hb]
  · simp [genus, hu, numComponentsOn_of_unit, hb]

/-- Two discs without bands: two components, two boundary circles, genus zero. -/
theorem two_points (G : RibbonGraph (Fin 2) Empty) :
    G.numComponentsOn Set.univ = 2 ∧ G.numBoundary Set.univ = 2 ∧ G.genus = 0 := by
  have hE : IsEmpty G.Edge := ⟨fun e => by obtain ⟨h, -⟩ := Quotient.exists_rep e; exact h.elim⟩
  have hu : (Set.univ : Set G.Edge) = ∅ := Subsingleton.elim _ _
  have hb : G.numBoundary ∅ = 2 := by rw [numBoundary_empty]; simp
  have hr : G.underlyingGraph.rank ∅ = 0 := by
    simpa using Graph.rank_le_ncard_edgeSet_inter (G := G.underlyingGraph)
      (Set.toFinite _) (Set.toFinite _) (∅ : Set G.Edge)
  refine ⟨by simp [hu, numComponentsOn, hr], hu ▸ hb, ?_⟩
  simp [genus, hu, numComponentsOn, hr, hb]

/-- The graph of one loop. -/
def loop : RibbonGraph Unit (Fin 2) where
  vert := fun _ => ()
  flip := Equiv.swap 0 1
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.swap 0 1
  vert_next := fun _ => rfl
  exists_pow_next_eq := fun h h' _ => ⟨(h' - h).val, by revert h h'; decide⟩

/-- One loop is an annulus, with two boundary circles and genus zero, and its polynomial is
`1 + y`. -/
theorem loop_values :
    loop.numBoundary Set.univ = 2 ∧ loop.genus = 0 ∧ loop.bollobasRiordan = 1 + X 1 := by
  classical
  have hE : ∀ e : loop.Edge, e = loop.edgeOf 0 := by
    intro e
    induction e using Quotient.inductionOn with
    | _ h => exact Quotient.sound (by show (0 : Fin 2) = h ∨ (0 : Fin 2) = loop.flip h
                                      revert h; decide)
  have hb : loop.numBoundary Set.univ = 2 := by
    rw [numBoundary_of_unit loop Set.univ (Equiv.swap 0 1)
      fun h => congrFun (flipOn_univ loop) h]
    decide
  have hb0 : loop.numBoundary ∅ = 1 := by rw [numBoundary_empty]; simp
  have hc : Nat.card loop.Edge = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => (hE a).trans (hE b).symm⟩, ⟨loop.edgeOf 0⟩⟩
  refine ⟨hb, ?_, ?_⟩
  · simp [genus, numComponentsOn_of_unit, hb, hc]
  · have hs : ∀ F : Finset loop.Edge,
        F ∈ ({∅, {loop.edgeOf 0}} : Finset (Finset loop.Edge)) := by
      intro F
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : loop.edgeOf 0 ∈ F
      · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun e _ => hE e⟩)
      · exact Or.inl (Finset.eq_empty_of_forall_notMem fun e he => h (hE e ▸ he))
    have hu : ({loop.edgeOf 0} : Set loop.Edge) = Set.univ :=
      Set.eq_univ_of_forall fun e => hE e
    rw [bollobasRiordan_eq loop _ hs, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [Finset.coe_singleton, hu, hb, hb0, numComponentsOn_of_unit, nullity_of_unit,
      rank_of_unit, hc]

/-- The graph of one bridge. -/
def bridge : RibbonGraph (Fin 2) (Fin 2) where
  vert := id
  flip := Equiv.swap 0 1
  flip_flip := by decide
  flip_ne := by decide
  next := 1
  vert_next := fun _ => rfl
  exists_pow_next_eq := fun h h' e => ⟨0, e⟩

/-- One bridge is a disc, and its polynomial is `x`. -/
theorem bridge_values :
    bridge.numBoundary Set.univ = 1 ∧ bridge.genus = 0 ∧ bridge.bollobasRiordan = X 0 := by
  classical
  have hE : ∀ e : bridge.Edge, e = bridge.edgeOf 0 := by
    intro e
    induction e using Quotient.inductionOn with
    | _ h => exact Quotient.sound (by show (0 : Fin 2) = h ∨ (0 : Fin 2) = bridge.flip h
                                      revert h; decide)
  have hiso : (Set.range bridge.vert)ᶜ = (∅ : Set (Fin 2)) := by simp [bridge]
  have hb : bridge.numBoundary Set.univ = 1 := by
    rw [numBoundary, hiso, Set.ncard_empty, Nat.add_zero, card_cycles,
      show bridge.flipOn Set.univ = Equiv.swap 0 1 from
        Equiv.ext fun h => congrFun (flipOn_univ bridge) h]
    decide
  have hb0 : bridge.numBoundary ∅ = 2 := by rw [numBoundary_empty]; simp
  have hc : Nat.card bridge.Edge = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => (hE a).trans (hE b).symm⟩, ⟨bridge.edgeOf 0⟩⟩
  have hn : (Set.univ : Set bridge.Edge).ncard = 1 := by rw [Set.ncard_univ, hc]
  obtain ⟨g, hg⟩ := exists_genus_subgraph bridge Set.univ
  obtain ⟨g₀, hg₀⟩ := exists_genus_subgraph bridge ∅
  have hr : bridge.underlyingGraph.rank Set.univ ≤ 1 := hn ▸ by
    simpa [underlyingGraph] using Graph.rank_le_ncard_edgeSet_inter (G := bridge.underlyingGraph)
      (Set.toFinite _) (Set.toFinite _) Set.univ
  have hr0 : bridge.underlyingGraph.rank ∅ = 0 := by
    simpa using Graph.rank_le_ncard_edgeSet_inter (G := bridge.underlyingGraph)
      (Set.toFinite _) (Set.toFinite _) (∅ : Set bridge.Edge)
  have hk : bridge.numComponentsOn Set.univ = 1 := by
    rw [numComponentsOn_eq]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨0, Set.mem_univ _⟩⟩⟩
    induction p using Quotient.inductionOn with
    | _ x =>
      induction q using Quotient.inductionOn with
      | _ y =>
        refine Quotient.sound ?_
        obtain ⟨x, hx⟩ := x
        obtain ⟨y, hy⟩ := y
        by_cases hxy : x = y
        · subst hxy; exact Relation.EqvGen.refl _
        · refine Relation.EqvGen.rel _ _ ⟨bridge.edgeOf x, Set.mem_univ _, x, rfl, rfl, ?_⟩
          show Equiv.swap (0 : Fin 2) 1 x = y
          have k : ∀ a b : Fin 2, a ≠ b → Equiv.swap (0 : Fin 2) 1 a = b := by decide
          exact k x y hxy
  have hr1 : bridge.underlyingGraph.rank Set.univ = 1 := by
    rw [numComponentsOn, Nat.card_fin] at hk
    omega
  have hk0 : bridge.numComponentsOn ∅ = 2 := by simp [numComponentsOn, hr0]
  refine ⟨hb, ?_, ?_⟩
  · simp [genus, hk, hb, hc]
  · have hs : ∀ F : Finset bridge.Edge,
        F ∈ ({∅, {bridge.edgeOf 0}} : Finset (Finset bridge.Edge)) := by
      intro F
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : bridge.edgeOf 0 ∈ F
      · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun e _ => hE e⟩)
      · exact Or.inl (Finset.eq_empty_of_forall_notMem fun e he => h (hE e ▸ he))
    have hu : ({bridge.edgeOf 0} : Set bridge.Edge) = Set.univ :=
      Set.eq_univ_of_forall fun e => hE e
    rw [bollobasRiordan_eq bridge _ hs, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [Finset.coe_singleton, hu, hr0, hr1, hk, hk0, hb, hb0, Graph.nullity, hn,
      show bridge.underlyingGraph.edgeSet = Set.univ from rfl]

open RibbonGraph.Sanity in
/-- Two loops at one vertex: with the ends of each loop next to each other the surface has three
boundary circles and genus zero, with alternating ends one circle and genus one; the polynomials
are `1 + 2 y + y ^ 2` and `1 + 2 y + y ^ 2 z`. -/
theorem eight_values :
    (eightPlanar.numBoundary Set.univ = 3 ∧ eightPlanar.genus = 0 ∧
      eightPlanar.bollobasRiordan = 1 + 2 * X 1 + X 1 ^ 2) ∧
    (eightTorus.numBoundary Set.univ = 1 ∧ eightTorus.genus = 1 ∧
      eightTorus.bollobasRiordan = 1 + 2 * X 1 + X 1 ^ 2 * X 2) := by
  classical
  have key : ∀ (G : RibbonGraph Unit (Fin 4)) (b : ℕ),
      (∀ h, G.flip h = Equiv.swap (0 : Fin 4) 1 (Equiv.swap 2 3 h)) →
      Diagram.numCycles (G.next * (Equiv.swap 0 1 * Equiv.swap 2 3)) = b →
      Diagram.numCycles (G.next * Equiv.swap 0 1) = 2 →
      Diagram.numCycles (G.next * Equiv.swap 2 3) = 2 → b ≤ 3 →
      G.numBoundary Set.univ = b ∧ G.genus = (3 - b) / 2 ∧
        G.bollobasRiordan = 1 + 2 * X 1 + X 1 ^ 2 * X 2 ^ ((3 - b) / 2) := by
    intro G b hf hb ha hc hb3
    have hedge : ∀ h, G.edgeOf h = G.edgeOf 0 ↔ h = 0 ∨ h = 1 := by
      intro h
      refine Iff.trans Quotient.eq ?_
      show (0 = h ∨ 0 = G.flip h) ↔ _
      rw [hf]; revert h; decide
    have hedge' : ∀ h, G.edgeOf h = G.edgeOf 2 ↔ h = 2 ∨ h = 3 := by
      intro h
      refine Iff.trans Quotient.eq ?_
      show (2 = h ∨ 2 = G.flip h) ↔ _
      rw [hf]; revert h; decide
    have hall : ∀ e : G.Edge, e = G.edgeOf 0 ∨ e = G.edgeOf 2 := by
      intro e
      obtain ⟨h, rfl⟩ := Quotient.exists_rep e
      have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by revert h; decide
      rcases this with h1 | h1 | h1 | h1
      · exact Or.inl ((hedge h).2 (Or.inl h1))
      · exact Or.inl ((hedge h).2 (Or.inr h1))
      · exact Or.inr ((hedge' h).2 (Or.inl h1))
      · exact Or.inr ((hedge' h).2 (Or.inr h1))
    have hne : G.edgeOf 0 ≠ G.edgeOf 2 := fun e => by
      have := (hedge 2).1 e.symm; revert this; decide
    have hB : G.numBoundary Set.univ = b := by
      rw [numBoundary_of_unit G Set.univ (Equiv.swap 0 1 * Equiv.swap 2 3) fun h => by
        rw [flipOn_univ, hf]; rfl, hb]
    have hA : G.numBoundary {G.edgeOf 0} = 2 := by
      rw [numBoundary_of_unit G _ (Equiv.swap 0 1) fun h => by
        simp only [flipOn_apply, Set.mem_singleton_iff, hedge, hf]
        revert h; decide, ha]
    have hC : G.numBoundary {G.edgeOf 2} = 2 := by
      rw [numBoundary_of_unit G _ (Equiv.swap 2 3) fun h => by
        simp only [flipOn_apply, Set.mem_singleton_iff, hedge', hf]
        revert h; decide, hc]
    have h0 : G.numBoundary ∅ = 1 := by rw [numBoundary_empty]; simp
    have hu : ({G.edgeOf 0, G.edgeOf 2} : Set G.Edge) = Set.univ :=
      Set.eq_univ_of_forall fun e => hall e
    have hcard : Nat.card G.Edge = 2 := by
      rw [← Set.ncard_univ, ← hu, Set.ncard_pair hne]
    refine ⟨hB, ?_, ?_⟩
    · simp only [genus, numComponentsOn_of_unit, hB, hcard, Nat.card_unique]
      omega
    · have hs : ∀ F : Finset G.Edge, F ∈ ({∅, {G.edgeOf 0}, {G.edgeOf 2},
          {G.edgeOf 0, G.edgeOf 2}} : Finset (Finset G.Edge)) := by
        intro F
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases ha : G.edgeOf 0 ∈ F <;> by_cases hc : G.edgeOf 2 ∈ F
        · refine Or.inr (Or.inr (Or.inr (Finset.ext fun e => ?_)))
          rcases hall e with rfl | rfl <;> simp [ha, hc]
        · refine Or.inr (Or.inl (Finset.ext fun e => ?_))
          rcases hall e with rfl | rfl <;> simp [ha, hc, Ne.symm hne]
        · refine Or.inr (Or.inr (Or.inl (Finset.ext fun e => ?_)))
          rcases hall e with rfl | rfl <;> simp [ha, hc, hne]
        · refine Or.inl (Finset.ext fun e => ?_)
          rcases hall e with rfl | rfl <;> simp [ha, hc]
      have n1 : ({G.edgeOf 0} : Finset G.Edge) ≠ {G.edgeOf 2} := by simpa using hne
      have n2 : ({G.edgeOf 0} : Finset G.Edge) ≠ {G.edgeOf 0, G.edgeOf 2} := fun e =>
        hne ((Finset.mem_singleton.1 (e ▸ by simp : G.edgeOf 2 ∈ ({G.edgeOf 0} : Finset G.Edge))).symm)
      have n3 : ({G.edgeOf 2} : Finset G.Edge) ≠ {G.edgeOf 0, G.edgeOf 2} := fun e =>
        hne (Finset.mem_singleton.1 (e ▸ by simp : G.edgeOf 0 ∈ ({G.edgeOf 2} : Finset G.Edge)))
      have n0 : (∅ : Finset G.Edge) ≠ {G.edgeOf 0, G.edgeOf 2} := (Finset.insert_ne_empty _ _).symm
      rw [bollobasRiordan_eq G _ hs, Finset.sum_insert (by simp [n0]), Finset.sum_insert (by simp [n1, n2]),
        Finset.sum_insert (by simp [n3]), Finset.sum_singleton]
      simp [Finset.coe_singleton, hu, hA, hB, hC, h0, numComponentsOn_of_unit,
        nullity_of_unit, rank_of_unit, hcard]
      ring
  obtain ⟨p1, p2, p3⟩ := key eightPlanar 3 (fun _ => rfl) (by decide) (by decide) (by decide)
    le_rfl
  obtain ⟨t1, t2, t3⟩ := key eightTorus 1 (fun _ => rfl) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨⟨p1, p2, by simpa using p3⟩, t1, t2, by simpa using t3⟩

/-- Two interlaced loops at a vertex that a bridge joins to a second vertex. -/
def pendant : RibbonGraph (Fin 2) (Fin 6) where
  vert := ![0, 0, 0, 0, 0, 1]
  flip := ![2, 3, 0, 1, 5, 4]
  flip_flip := by decide
  flip_ne := by decide
  next := ⟨![1, 2, 3, 4, 0, 5], ![4, 0, 1, 2, 3, 5], by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  vert_next := by decide
  exists_pow_next_eq := by
    intro h h' e
    have : ∃ n : Fin 6, ((⟨![1, 2, 3, 4, 0, 5], ![4, 0, 1, 2, 3, 5],
        by unfold Function.LeftInverse; decide,
        by unfold Function.RightInverse Function.LeftInverse; decide⟩ : Equiv.Perm (Fin 6)) ^
          (n : ℕ)) h = h' := by
      revert e; revert h h'; decide
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn⟩

/-- A bridge gives a factor `x`, and a subgraph has the genus of its own components: the two loops
without the bridge already have genus one. -/
theorem pendant_values : pendant.bollobasRiordan = X 0 * (1 + 2 * X 1 + X 1 ^ 2 * X 2) := by
  classical
  let i : Fin 6 → Fin 3 := ![0, 1, 0, 1, 2, 2]
  have hi : ∀ h, i (pendant.flip h) = i h := by decide
  let ε : Fin 3 ≃ pendant.Edge :=
    { toFun := fun j => pendant.edgeOf (![0, 1, 4] j)
      invFun := Quotient.lift i fun a b e => by
        rcases (e : b = a ∨ b = pendant.flip a) with rfl | rfl
        · rfl
        · exact (hi a).symm
      left_inv := fun j => (by decide : ∀ j, i (![0, 1, 4] j) = j) j
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ h =>
          exact Quotient.sound ((by decide : ∀ h, h = ![(0 : Fin 6), 1, 4] (i h) ∨
            h = pendant.flip (![0, 1, 4] (i h))) h) }
  have hmem : ∀ (S : Finset (Fin 3)) (h : Fin 6),
      pendant.edgeOf h ∈ (↑(S.map ε.toEmbedding) : Set pendant.Edge) ↔ i h ∈ S := by
    intro S h
    rw [Finset.mem_coe, Finset.mem_map_equiv]
    rfl
  let : Fintype pendant.Edge := Fintype.ofEquiv _ ε
  let k : Finset (Fin 3) → ℕ := fun S => if 2 ∈ S then 1 else 2
  let g : Finset (Fin 3) → ℕ := fun S => if 0 ∈ S ∧ 1 ∈ S then 1 else 0
  have hk : ∀ S : Finset (Fin 3), pendant.numComponentsOn ↑(S.map ε.toEmbedding) = k S := by
    intro S
    rw [numComponentsOn_eq]
    by_cases h2 : 2 ∈ S
    · rw [show k S = 1 from if_pos h2]
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨0, Set.mem_univ _⟩⟩⟩
      induction p using Quotient.inductionOn with
      | _ x =>
        induction q using Quotient.inductionOn with
        | _ y =>
          refine Quotient.sound ?_
          obtain ⟨x, hx⟩ := x
          obtain ⟨y, hy⟩ := y
          by_cases hxy : x = y
          · subst hxy; exact Relation.EqvGen.refl _
          · obtain ⟨h, h5, h3, h4⟩ := (by decide : ∀ x y : Fin 2, x ≠ y → ∃ h : Fin 6,
              i h = 2 ∧ pendant.vert h = x ∧ pendant.vert (pendant.flip h) = y) x y hxy
            exact Relation.EqvGen.rel _ _
              ⟨pendant.edgeOf h, (hmem S h).2 (h5 ▸ h2), h, rfl, h3, h4⟩
    · rw [show k S = 2 from if_neg h2]
      refine Eq.trans (Nat.card_eq_of_bijective
        (Quotient.lift (fun v => v.1) fun a b e => ?_) ⟨?_, fun v => ?_⟩) (Nat.card_fin 2)
      · induction e with
        | rel u v huv =>
          obtain ⟨e, he, h, rfl, hu, hv⟩ := huv
          have h5 : i h ≠ 2 := fun h5 => h2 (h5 ▸ (hmem S h).1 he)
          rw [← hu, ← hv]
          exact (by decide : ∀ h, i h ≠ 2 → pendant.vert h = pendant.vert (pendant.flip h)) h h5
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · intro p q
        induction p using Quotient.inductionOn with
        | _ x =>
          induction q using Quotient.inductionOn with
          | _ y => exact fun e => congrArg (Quotient.mk _) (Subtype.ext e)
      · exact ⟨Quotient.mk _ ⟨v, Set.mem_univ _⟩, rfl⟩
  let σ : Finset (Fin 3) → Equiv.Perm (Fin 6) := fun S =>
    (if 0 ∈ S then Equiv.swap 0 2 else 1) * (if 1 ∈ S then Equiv.swap 1 3 else 1) *
      (if 2 ∈ S then Equiv.swap 4 5 else 1)
  have hσ' : ∀ S h, σ S h = if i h ∈ S then pendant.flip h else h := by decide
  have hσ : ∀ S : Finset (Fin 3),
      Diagram.numCycles (pendant.next * σ S) + 2 * g S + 2 = S.card + 2 * k S := by decide
  have hbc : ∀ S : Finset (Fin 3),
      pendant.numBoundary ↑(S.map ε.toEmbedding) + 2 * g S + 2 = S.card + 2 * k S := by
    intro S
    have hr : (Set.range pendant.vert)ᶜ = (∅ : Set (Fin 2)) := by
      rw [Set.compl_empty_iff]
      exact Set.eq_univ_of_forall (by decide : ∀ v, ∃ h, pendant.vert h = v)
    have hf : pendant.flipOn ↑(S.map ε.toEmbedding) = σ S := Equiv.ext fun h => by
      rw [flipOn_apply, hσ']
      simp only [hmem]
    rw [numBoundary, hr, Set.ncard_empty, Nat.add_zero, hf, card_cycles]
    exact hσ S
  have hterm : ∀ S : Finset (Fin 3),
      pendant.underlyingGraph.rank ↑(S.map ε.toEmbedding) = 2 - k S ∧
      pendant.underlyingGraph.nullity ↑(S.map ε.toEmbedding) = S.card - (2 - k S) ∧
      (pendant.numComponentsOn ↑(S.map ε.toEmbedding) + (S.card - (2 - k S)) -
        pendant.numBoundary ↑(S.map ε.toEmbedding)) / 2 = g S := by
    intro S
    have h0 := hk S
    have h1 := hbc S
    have hle : pendant.underlyingGraph.rank ↑(S.map ε.toEmbedding) ≤ 2 := by
      rw [rank_eq, Nat.card_fin]; omega
    rw [numComponentsOn, Nat.card_fin] at h0
    have hr : pendant.underlyingGraph.rank ↑(S.map ε.toEmbedding) = 2 - k S := by omega
    have hk2 : k S = 1 ∧ 0 < S.card ∨ k S = 2 := by
      by_cases h2 : 2 ∈ S
      · exact Or.inl ⟨if_pos h2, Finset.card_pos.2 ⟨_, h2⟩⟩
      · exact Or.inr (if_neg h2)
    refine ⟨hr, ?_, ?_⟩
    · rw [Graph.nullity, hr, show pendant.underlyingGraph.edgeSet = Set.univ from rfl,
        Set.univ_inter, Set.ncard_coe_finset, Finset.card_map]
    · rw [hk]; omega
  rw [bollobasRiordan_eq pendant
    ((Finset.univ : Finset (Finset (Fin 3))).map ε.finsetCongr.toEmbedding)
    (fun F => Finset.mem_map_equiv.2 (Finset.mem_univ _)), Finset.sum_map]
  have hu : pendant.underlyingGraph.rank Set.univ = 1 := by
    rw [← Finset.coe_univ, ← Finset.map_univ_equiv ε, (hterm Finset.univ).1]
    simp [k]
  have hall : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, hterm, hu, hall]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp [k, g]
  ring

/-- Two points without half-edges are two components of the underlying multigraph. -/
theorem numComponentsB_two_points (G : RibbonGraph (Fin 2) Empty) :
    G.underlyingGraph.numComponentsB = 2 := by
  rw [← numComponentsOn_univ]
  exact (two_points G).1

/-- Two half-edges at two vertices are one edge that links the two vertices. -/
theorem numComponentsB_of_vert_eq_id (G : RibbonGraph (Fin 2) (Fin 2)) (hv : G.vert = id) :
    G.underlyingGraph.numComponentsB = 1 := by
  have hf : G.flip 0 = 1 := by
    have := G.flip_ne 0
    omega
  rw [Graph.numComponentsB]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨0, Set.mem_univ _⟩⟩⟩
  induction p using Quotient.inductionOn with
  | _ a =>
    induction q using Quotient.inductionOn with
    | _ b =>
      refine Quotient.sound ?_
      have key : ∀ x : G.underlyingGraph.vertexSet, Relation.EqvGen
          (fun u v : G.underlyingGraph.vertexSet => ∃ e, G.underlyingGraph.IsLink e u v)
          ⟨0, Set.mem_univ _⟩ x := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ ⟨G.edgeOf 0, 0, rfl, by rw [hv]; rfl, by rw [hv, hf]; rfl⟩
      exact ((key a).symm _ _).trans _ _ _ (key b)

end Combinatorics.RibbonGraph.BollobasRiordanSanity
