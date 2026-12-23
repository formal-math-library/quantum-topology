import Canon.AlgebraicGeometry.GromovWitten.Localization.Sanity
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Witnesses.EquivariantParameter
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Annulus
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Descendants
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Insertions
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Canon.Lemmas.RefinedNotions.TorusKnotBrane.DiscInsertion
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DegreeBound
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ToricInvariant
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FinCases
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant.Sanity

/-!
# Tests for the open invariants of the torus-knot branes
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane.Sanity

open Finset FurtherNotions

variable {g d n a b e P Q : ℕ}

/-! ### Weights and disc factors -/

/-- The weights at both points add up to zero, and the summands `O(-1)` change by the weight of
the base line from one end to the other. -/
theorem tangentWeights_relations (P Q : ℕ) :
    ∑ i, tangentWeights P Q 0 i = 0 ∧ ∑ i, tangentWeights P Q 1 i = 0 ∧
      tangentWeights P Q 1 0 = -tangentWeights P Q 0 0 ∧
      tangentWeights P Q 1 1 = tangentWeights P Q 0 1 + tangentWeights P Q 0 0 ∧
      tangentWeights P Q 1 2 = tangentWeights P Q 0 2 + tangentWeights P Q 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [tangentWeights, Fin.sum_univ_three]

/-- The weights for `(P, Q) = (1, 2)`. -/
theorem tangentWeights_one_two :
    tangentWeights 1 2 0 = ![-3, 1, 2] ∧ tangentWeights 1 2 1 = ![3, -2, -1] := by
  norm_num [tangentWeights]

/-- The products of the weights are the Euler classes `∓(P + Q) P Q` at the two fixed points. -/
theorem prod_tangentWeights (P Q : ℕ) :
    ∏ i, tangentWeights P Q 0 i = -(((P : ℚ) + Q) * P * Q) ∧
      ∏ i, tangentWeights P Q 1 i = ((P : ℚ) + Q) * P * Q := by
  constructor <;> simp [tangentWeights, Fin.prod_univ_three] <;> ring

/-- Disc factors of low winding. -/
theorem diskFactor_values :
    diskFactor 1 1 1 = -1 ∧ diskFactor 1 2 1 = 1 ∧ diskFactor 2 1 1 = 1 ∧
      diskFactor 1 1 2 = -3 / 2 ∧ diskFactor 1 2 2 = -5 / 2 := by
  unfold diskFactor
  decide +kernel

/-- **The disc factor in closed form**: up to its sign it is
`((P + Q) μ - 1)! / ((P μ)! (Q μ)!)`. -/
theorem diskFactor_eq {μ : ℕ} (h : 0 < Q * μ) :
    diskFactor P Q μ = (-1) ^ ((P + Q) * μ - 1) * ((P + Q) * μ - 1).factorial /
      ((P * μ).factorial * (Q * μ).factorial) := by
  have h1 : ∏ m ∈ Icc 1 (Q * μ - 1), (P * μ + m) = (P * μ + 1).ascFactorial (Q * μ - 1) := by
    rw [Nat.ascFactorial_eq_prod_range, ← Ico_succ_right_eq_Icc, prod_Ico_eq_prod_range]
    exact prod_congr (by simp) fun i _ => by ring
  have h2 := Nat.factorial_mul_ascFactorial (P * μ) (Q * μ - 1)
  rw [← h1, show P * μ + (Q * μ - 1) = (P + Q) * μ - 1 by rw [add_mul]; omega] at h2
  have h3 : ((P * μ).factorial : ℚ) ≠ 0 := by exact_mod_cast (P * μ).factorial_ne_zero
  rw [diskFactor, ← h2]
  push_cast
  field_simp

/-- The brane is that of the `(P, Q)` and of the `(Q, P)` torus knot: the disc factors agree. -/
theorem diskFactor_comm {μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) :
    diskFactor P Q μ = diskFactor Q P μ := by
  rw [diskFactor_eq (Nat.mul_pos hQ hμ), diskFactor_eq (Nat.mul_pos hP hμ), add_comm P Q,
    mul_comm ((P * μ).factorial : ℚ)]

/-! ### Graphs -/

theorem fixedGraph_ext {Γ Δ : FixedGraph g d n a b e} (h₁ : Γ.genus = Δ.genus)
    (h₂ : Γ.ends = Δ.ends) (h₃ : Γ.degree = Δ.degree) (h₄ : Γ.leg = Δ.leg) : Γ = Δ := by
  cases Γ; cases Δ; simp_all

/-- No graph has two components that no line joins. -/
theorem no_graph_of_disjoint : IsEmpty (FixedGraph g d n 1 1 0) := ⟨fun Γ => by
  obtain ⟨p⟩ := Γ.connected.preconnected (Sum.inl 0) (Sum.inr 0)
  cases p with
  | cons hadj _ => simp [incidenceGraph, SimpleGraph.fromRel_adj] at hadj⟩

/-- One contracted curve of genus `g` at `p₀` with `n` discs. -/
def pointGraph (g n : ℕ) : FixedGraph g 0 n 1 0 0 where
  genus := fun _ => Fin.last g
  ends := Fin.elim0
  degree := Fin.elim0
  leg := fun _ => 0
  connected := by
    have : Subsingleton (Fin 1 ⊕ Fin 0) := (Equiv.sumEmpty _ _).subsingleton
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  degree_pos := fun i => i.elim0
  degree_sum := by simp
  genus_eq := by simp

/-- A graph of degree zero with a disc is one vertex. -/
theorem sumFixedGraph_degree_zero {K : Type*} [Field K]
    (f : ∀ {a b e : ℕ}, FixedGraph g 0 (n + 1) a b e → K) :
    sumFixedGraph g 0 (n + 1) f = f (pointGraph g (n + 1)) := by
  have h (b : ℕ) : IsEmpty (FixedGraph g 0 (n + 1) 0 b 0) := ⟨fun Γ => (Γ.leg 0).elim0⟩
  have := h 0
  have := h 1
  have := no_graph_of_disjoint (g := g) (d := 0) (n := n + 1)
  have hs : ∑ Γ : FixedGraph g 0 (n + 1) 1 0 0, f Γ = f (pointGraph g (n + 1)) := by
    refine Finset.sum_eq_single _ (fun Γ _ hΓ => absurd ?_ hΓ) (by simp)
    refine fixedGraph_ext (funext fun v => Fin.ext ?_) (funext fun i => i.elim0)
      (funext fun i => i.elim0) (funext fun j => Subsingleton.elim _ _)
    rcases v with v | v
    · have := Γ.genus_eq
      simp [Fintype.sum_sum_type] at this
      rw [Subsingleton.elim v 0]
      simpa [pointGraph] using this
    · exact v.elim0
  simp [sumFixedGraph, Finset.sum_range_succ, hs]

/-- Two covers of degree one between the same two points: a graph of genus one and degree two. -/
def loopGraph : FixedGraph 1 2 0 1 1 2 where
  genus := fun _ => 0
  ends := fun _ => (0, 0)
  degree := fun _ => 1
  leg := Fin.elim0
  connected := by
    refine ⟨fun u v => ?_⟩
    have h : (incidenceGraph fun _ : Fin 2 => ((0, 0) : Fin 1 × Fin 1)).Adj (Sum.inl 0)
        (Sum.inr 0) := by
      simp [incidenceGraph, SimpleGraph.fromRel_adj]
    rcases u with u | u <;> rcases v with v | v <;>
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    exacts [h.reachable, h.reachable.symm]
  degree_pos := fun i => by simp
  degree_sum := by simp
  genus_eq := by simp

/-- The loop is a graph of genus one and degree two with no genus at its vertices, and there is
no such graph of degree one or of genus zero. -/
theorem loop_examples : Nonempty (FixedGraph 1 2 0 1 1 2) ∧
    IsEmpty (FixedGraph 1 1 0 1 1 2) ∧ IsEmpty (FixedGraph 0 2 0 1 1 2) := by
  refine ⟨⟨loopGraph⟩, ⟨fun Γ => ?_⟩, ⟨fun Γ => ?_⟩⟩
  · have := Γ.degree_sum
    have := Γ.degree_pos 0
    have := Γ.degree_pos 1
    rw [Fin.sum_univ_two] at *
    omega
  · have := Γ.genus_eq
    omega

/-- A graph has at most `d` edges, and at most one vertex more than edges. -/
theorem shape_le (Γ : FixedGraph g d n a b e) : e ≤ d ∧ a + b ≤ e + 1 := by
  classical
  constructor
  · calc e = ∑ _i : Fin e, 1 := by simp
      _ ≤ ∑ i, (Γ.degree i : ℕ) := Finset.sum_le_sum fun i _ => Γ.degree_pos i
      _ = d := Γ.degree_sum
  have hv := Γ.connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hv
  refine hv.trans (Nat.add_le_add_right ?_ 1)
  have hs : (incidenceGraph Γ.ends).edgeSet ⊆
      ↑(univ.image fun i => s(Sum.inl (Γ.ends i).1, Sum.inr (Γ.ends i).2)) := by
    intro x hx
    induction x using Sym2.ind with
    | h u v =>
      simp only [SimpleGraph.mem_edgeSet, incidenceGraph, SimpleGraph.fromRel_adj] at hx
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
      rcases hx.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, Sym2.eq_swap⟩
  calc Nat.card (incidenceGraph Γ.ends).edgeSet ≤ _ := Nat.card_mono (Finset.finite_toSet _) hs
    _ ≤ e := by
      simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact card_image_le.trans (by simp)

/-- The loop counts one half: its two lines may be exchanged. -/
theorem sumFixedGraph_loop : sumFixedGraph 1 2 0
    (fun {a b e} _ => if a = 1 ∧ b = 1 ∧ e = 2 then (1 : ℚ) else 0) = 1 / 2 := by
  have h : ∀ Γ : FixedGraph 1 2 0 1 1 2, Γ = loopGraph := fun Γ => by
    have h1 := Γ.genus_eq
    have h2 := Γ.degree_sum
    have h3 := Γ.degree_pos
    rw [Fin.sum_univ_two] at h2
    refine fixedGraph_ext (funext fun v => Fin.ext ?_)
      (funext fun i => Subsingleton.elim _ _) (funext fun i => Fin.ext ?_)
      (funext fun j => j.elim0)
    · have := single_le_sum (f := fun v => (Γ.genus v : ℕ)) (fun _ _ => Nat.zero_le _)
        (mem_univ v)
      simp only [loopGraph, Fin.val_zero]
      omega
    · have := h3 0
      have := h3 1
      simp only [loopGraph]
      fin_cases i <;> simp <;> omega
  have : Unique (FixedGraph 1 2 0 1 1 2) := ⟨⟨loopGraph⟩, h⟩
  rw [sumFixedGraph, sum_eq_single_of_mem 2 (by simp) fun e _ he => ?_,
    sum_eq_single_of_mem 1 (by simp) fun a _ ha => ?_,
    sum_eq_single_of_mem 1 (by simp) fun b _ hb => ?_]
  · simp
  · simp [hb]
  · simp [ha]
  · simp [he]

/-! ### Isomorphism classes -/

/-- The renumberings of the vertices and edges. -/
abbrev Renumbering (a b e : ℕ) := Equiv.Perm (Fin a) × Equiv.Perm (Fin b) × Equiv.Perm (Fin e)

/-- A graph with its vertices and edges renumbered. -/
def renumber (s : Renumbering a b e) (Γ : FixedGraph g d n a b e) : FixedGraph g d n a b e where
  genus := Γ.genus ∘ Sum.map s.1.symm s.2.1.symm
  ends := fun i => Prod.map s.1 s.2.1 (Γ.ends (s.2.2.symm i))
  degree := Γ.degree ∘ s.2.2.symm
  leg := s.1 ∘ Γ.leg
  connected := by
    have hiso : incidenceGraph Γ.ends ≃g
        incidenceGraph fun i => Prod.map s.1 s.2.1 (Γ.ends (s.2.2.symm i)) :=
      { toEquiv := Equiv.sumCongr s.1 s.2.1
        map_rel_iff' := fun {u v} => by
          rcases u with u | u <;> rcases v with v | v <;>
            simp [incidenceGraph, SimpleGraph.fromRel_adj] <;>
            exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩,
              fun ⟨i, h⟩ => ⟨s.2.2 i, by rwa [Equiv.symm_apply_apply]⟩⟩ }
    exact hiso.connected_iff.1 Γ.connected
  degree_pos := fun i => Γ.degree_pos _
  degree_sum := (Equiv.sum_comp s.2.2.symm fun i => (Γ.degree i : ℕ)).trans Γ.degree_sum
  genus_eq := by
    have := Equiv.sum_comp (Equiv.sumCongr s.1.symm s.2.1.symm) fun v => (Γ.genus v : ℕ)
    simp only [Equiv.sumCongr_apply] at this
    simpa [this] using Γ.genus_eq

instance : MulAction (Renumbering a b e) (FixedGraph g d n a b e) where
  smul := renumber
  one_smul Γ := fixedGraph_ext (funext fun v => by rcases v with v | v <;> rfl)
    (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => rfl)
  mul_smul s t Γ := fixedGraph_ext (funext fun v => by rcases v with v | v <;> rfl)
    (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => rfl)

/-- **The sum over numbered graphs**, divided by the numbers of their numberings, is the sum over
the isomorphism classes, each divided by the order of its automorphism group. -/
theorem sumFixedGraph_eq_sum_classes {K : Type*} [Field K] [CharZero K]
    (f : ∀ {a b e : ℕ}, FixedGraph g d n a b e → K)
    (hf : ∀ {a b e : ℕ} (s : Renumbering a b e) (Γ : FixedGraph g d n a b e), f (s • Γ) = f Γ) :
    sumFixedGraph g d n f = ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
      ∑ᶠ ω : MulAction.orbitRel.Quotient (Renumbering a b e) (FixedGraph g d n a b e),
        f ω.out / Nat.card (MulAction.stabilizer (Renumbering a b e) ω.out) := by
  classical
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hG : Nat.card (Renumbering a b e) = a.factorial * b.factorial * e.factorial := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, mul_assoc]
  let π : FixedGraph g d n a b e →
      MulAction.orbitRel.Quotient (Renumbering a b e) (FixedGraph g d n a b e) := Quotient.mk''
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise π, sum_div]
  refine sum_congr rfl fun ω => ?_
  have hmem : ∀ Γ, π Γ = ω ↔ Γ ∈ MulAction.orbit (Renumbering a b e) ω.out := fun Γ => by
    rw [← MulAction.orbitRel_apply]
    conv_lhs => rw [← ω.out_eq]
    exact Quotient.eq''
  have hconst : ∀ Γ : {Γ // π Γ = ω}, f Γ.1 = f ω.out := fun Γ => by
    obtain ⟨s, hs⟩ := (hmem Γ.1).1 Γ.2
    rw [← hs, hf]
  rw [sum_congr rfl fun Γ _ => hconst Γ, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_congr (Equiv.subtypeEquivRight hmem)]
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Renumbering a b e) ω.out
  rw [← hG]
  simp only [Nat.card_eq_fintype_card]
  rw [← hos]
  push_cast
  have : Nonempty (MulAction.orbit (Renumbering a b e) ω.out) :=
    ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
  have h1 : (Fintype.card (MulAction.orbit (Renumbering a b e) ω.out) : K) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  simp

/-- The product of a graph does not see the numbering. -/
theorem weight_renumber {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 2 → Fin 3 → K) (z : Fin n → K)
    (s : Renumbering a b e) (Γ : FixedGraph g d n a b e) (c : Fin a ⊕ Fin b → Multiset ℕ) :
    (s • Γ).weight w z (c ∘ Sum.map s.1.symm s.2.1.symm) = Γ.weight w z c := by
  change (renumber s Γ).weight w z _ = _
  have hz : ∀ v, (renumber s Γ).genus (Sum.map s.1 s.2.1 v) = Γ.genus v := by
    rintro (v | v) <;> simp [renumber]
  have hc : ∀ v, (c ∘ Sum.map s.1.symm s.2.1.symm) (Sum.map s.1 s.2.1 v) = c v := by
    rintro (v | v) <;> simp
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact Equiv.prod_comp s.2.2.symm fun i => edgeContribution _ _ _ _ _ (Γ.degree i : ℕ)
  · refine (Fintype.prod_equiv s.1 _ _ fun v => ?_).symm
    let f : {j // Γ.leg j = v} ⊕ {i // (Γ.ends i).1 = v} ≃
        {j // (renumber s Γ).leg j = s.1 v} ⊕ {i // ((renumber s Γ).ends i).1 = s.1 v} :=
      Equiv.sumCongr (Equiv.subtypeEquiv (Equiv.refl _) fun j => by simp [renumber])
        (Equiv.subtypeEquiv s.2.2 fun i => by simp [renumber])
    have h := FurtherTheory.TorusKnotBrane.flagVertex_congr w 0 (Γ.genus (.inl v)) f
      (x := Sum.elim (fun j => z j) fun i => w 0 0 / ((renumber s Γ).degree i : ℕ))
      (y := Sum.elim (fun j => z j) fun i => w 0 0 / (Γ.degree i : ℕ))
      (by
        rintro (j | i)
        exacts [rfl, congrArg (fun i => w 0 0 / (Γ.degree i : ℕ)) (s.2.2.symm_apply_apply i.1)])
      (c (.inl v))
    rw [← h, ← hz, ← hc]
    rfl
  · refine (Fintype.prod_equiv s.2.1 _ _ fun v => ?_).symm
    let f : {i // (Γ.ends i).2 = v} ≃ {i // ((renumber s Γ).ends i).2 = s.2.1 v} :=
      Equiv.subtypeEquiv s.2.2 fun i => by simp [renumber]
    have h := FurtherTheory.TorusKnotBrane.flagVertex_congr w 1 (Γ.genus (.inr v)) f
      (x := fun i => w 1 0 / ((renumber s Γ).degree i : ℕ)) (y := fun i => w 1 0 / (Γ.degree i : ℕ))
      (fun i => congrArg (fun i => w 1 0 / (Γ.degree i : ℕ)) (s.2.2.symm_apply_apply i.1))
      (c (.inr v))
    rw [← h, ← hz, ← hc]
    rfl

/-- **The integral over the locus of a graph does not see the numbering.** -/
theorem integral_renumber (hPQ : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) {μ : Fin n → ℕ}
    (hμ : ∀ j, 0 < μ j) (s : Renumbering a b e) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → List ℕ) :
    (s • Γ).integral P Q v μ (c ∘ Sum.map s.1.symm s.2.1.symm) = Γ.integral P Q v μ c := by
  rw [FixedGraph.integral_eq hPQ hv hμ, FixedGraph.integral_eq hPQ hv hμ,
    ← weight_renumber _ _ s Γ]
  rfl

/-! ### Discs -/

/-- **The contribution of a disc**: the Euler class of its obstructions over that of its
deformations, divided by the number of its automorphisms, is `D(μ)`. -/
theorem discClass_div (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    discClass P Q μ 1 / μ = diskFactor P Q μ :=
  discClass_one_div hP hQ hμ

/-- The branes `L_ε` of the torus knot all give the same class of a disc. -/
theorem discClass_eq_of_brane (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) (ε : ℝ) (v : ℂ) :
    discClass P Q μ v = (-1) ^ ((P + Q) * μ - 1) * movingEuler (discH1 P Q ε μ).ρ (v / μ) /
      movingEuler (discH0 P Q ε μ).ρ (v / μ) := by
  refine congrArg₂ (fun x y : ℂ => (-1) ^ ((P + Q) * μ - 1) * x / y) (finprod_congr fun k => ?_)
    (finprod_congr fun k => ?_)
  · rw [TorusKnotBrane.finrank_weightPart_discH1 hP hQ hμ,
      TorusKnotBrane.finrank_weightPart_discH1 hP hQ hμ]
  · rw [TorusKnotBrane.finrank_weightPart_discH0 hP hQ hμ _ k.succ_pos,
      TorusKnotBrane.finrank_weightPart_discH0 hP hQ hμ _ k.succ_pos]

/-- The double cover of the disc of the unknot has the deformations of weights `1/2` and `1` and an
obstruction of weight `3/2`, and the sign `-1`. -/
theorem discClass_one_one_two :
    (∀ k, Module.finrank ℝ (weightPart (discH0 1 1 1 2).ρ (k + 1)) =
        if k < 2 then 2 else 0) ∧
      (∀ k, Module.finrank ℝ (weightPart (discH1 1 1 1 2).ρ (k + 1)) =
        if k = 2 then 2 else 0) ∧
      discClass 1 1 2 1 = -(3 / 2) / (1 / 2 * 1) := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · rw [TorusKnotBrane.finrank_weightPart_discH0 one_pos one_pos two_pos 1 k.succ_pos]
    rfl
  · rw [TorusKnotBrane.finrank_weightPart_discH1 one_pos one_pos two_pos 1]
    exact if_congr (by omega) rfl rfl
  · have h := discClass_div one_pos one_pos two_pos
    rw [diskFactor_values.2.2.2.1, Nat.cast_ofNat, div_eq_iff two_ne_zero] at h
    rw [h]
    norm_num

/-! ### Degree zero -/

/-- **Constant maps**: the insertions are integrated against the Hodge classes of the two fixed
points. -/
theorem fixedPointInvariant_constant_maps (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) (g : ℕ)
    (γ : List (ℕ × (Fin 2 → ℂ))) :
    fixedPointInvariant P Q g 0 v γ = ∑ α, (∏ i, tangentWeights P Q α i * v)⁻¹ *
      hodgeIntegral g (γ.map Prod.fst : List ℕ)
        (∏ i, dualHodgePolynomial g (tangentWeights P Q α i * v)) *
          (γ.map fun x => x.2 α).prod := by
  simp only [← Rat.smul_def]
  exact (fixedPointInvariant_eq h hv γ).trans
    (FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero _ _)

/-- Classes alone on a contracted curve that is not stable count no map, so in degree zero the
invariant is `0` in genus zero with fewer than three classes and in genus one with none. -/
theorem fixedPointInvariant_unstable (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0)
    (γ : List (ℕ × (Fin 2 → ℂ))) (hγ : 2 * g + γ.length ≤ 2) :
    fixedPointInvariant P Q g 0 v γ = 0 := by
  rw [fixedPointInvariant_constant_maps h hv]
  refine sum_eq_zero fun α _ => ?_
  rw [hodgeIntegral_of_le_two (by simpa using hγ), mul_zero, zero_mul]

/-- Three classes in degree zero: the sum over the fixed points of the products of the restrictions
over the Euler classes. -/
theorem fixedPointInvariant_three_classes (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0)
    (γ δ ε : Fin 2 → ℂ) : fixedPointInvariant P Q 0 0 v [(0, γ), (0, δ), (0, ε)] =
      ∑ α, γ α * δ α * ε α / ∏ i, tangentWeights P Q α i * v := by
  rw [fixedPointInvariant_constant_maps h hv]
  refine sum_congr rfl fun α _ => ?_
  rw [hodgeIntegral_zero_prod_dual, psiNumber_zero_three _ (by simp) (by simp)]
  simp
  ring

/-- Four classes, one of them with `ψ`: its integral over the space of four points is `1`. -/
theorem fixedPointInvariant_four_classes (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0)
    (γ δ ε ζ : Fin 2 → ℂ) : fixedPointInvariant P Q 0 0 v [(1, γ), (0, δ), (0, ε), (0, ζ)] =
      ∑ α, γ α * δ α * ε α * ζ α / ∏ i, tangentWeights P Q α i * v := by
  rw [fixedPointInvariant_constant_maps h hv]
  refine sum_congr rfl fun α _ => ?_
  have h4 : psiNumber 0 ([1, 0, 0, 0] : List ℕ) = 1 := by decide +kernel
  rw [hodgeIntegral_zero_prod_dual]
  simp [h4]
  ring

/-! ### Single graphs -/

/-- The weights of the tangent lines at a vertex, for the parameter `v` and discs of windings `μ`. -/
abbrev flagsAt (Γ : FixedGraph g d n a b e) (P Q : ℕ) (v : ℂ) (μ : Fin n → ℕ)
    (u : Fin a ⊕ Fin b) : List ℂ :=
  Γ.flags P Q v μ u

/-- The integral over the locus of a graph is a product over its vertices. -/
theorem integral_eq_prod {v : ℂ} {μ : Fin n → ℕ} (Γ : FixedGraph g d n a b e)
    {c : Fin a ⊕ Fin b → List ℕ} {L : Fin a ⊕ Fin b → List ℂ} (hL : ∀ u, flagsAt Γ P Q v μ u = L u)
    (h : ∀ u, ∀ x ∈ L u, x ≠ 0) :
    Γ.integral P Q v μ c = (∏ j, discClass P Q (μ j) v / μ j) *
      ((∏ j, coverClass (tangentWeights P Q 0 0 * v) (fun t => tangentWeights P Q 0 t * v)
        ![2, -1, -1] (Γ.degree j)) *
      (∏ u, markedVertexContribution (Γ.genus u) (fun t => tangentWeights P Q (vertexPlace u) t * v)
        (fun j : Fin (L u).length => (L u)[j]) (c u)) / ∏ j, ((Γ.degree j : ℕ) : ℂ)) := by
  obtain rfl : flagsAt Γ P Q v μ = L := funext hL
  let F (w : Fin 2 → Fin 3 → ℂ) (x : Fin n → ℂ) (u : Fin a ⊕ Fin b) : List ℂ :=
    ((List.finRange n).filter fun j => Sum.inl (Γ.leg j) = u).map x ++
      ((List.finRange e).filter fun j => Sum.inl (Γ.ends j).1 = u ∨ Sum.inr (Γ.ends j).2 = u).map
        fun j => w (vertexPlace u) 0 / Γ.degree j
  have key (w : Fin 2 → Fin 3 → ℂ) (x : Fin n → ℂ) (hz : ∀ u, ∀ y ∈ F w x u, y ≠ 0) :
      FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
        (fun i => w (vertexPlace (finSumFinEquiv.symm i)))
        (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
        (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) (fun i => c (finSumFinEquiv.symm i))
        (fun i => ((List.finRange n).filter fun j =>
          .inl (Γ.leg j) = finSumFinEquiv.symm i).map x) =
      (∏ j, coverClass (w 0 0) (w 0) ![2, -1, -1] (Γ.degree j)) *
        (∏ u, markedVertexContribution (Γ.genus u) (w (vertexPlace u))
          (fun j : Fin (F w x u).length => (F w x u)[j]) (c u)) /
            ∏ j, ((Γ.degree j : ℕ) : ℂ) := by
    rw [FixedLocus.integral_eq_prod _ _ _ (FixedLocus.branches_bipartite _ _ _ _ _) fun i => hz _]
    have hp := finSumFinEquiv.symm.prod_comp fun u =>
      markedVertexContribution (Γ.genus u) (w (vertexPlace u))
        (fun j : Fin (F w x u).length => (F w x u)[j]) (c u)
    refine (congrArg (fun y => _ * y / _) hp).trans ?_
    simp only [cond_false, Equiv.symm_apply_apply]
    rfl
  have hk := congrArg ((∏ j, discClass P Q (μ j) v / μ j) * ·)
    (key (fun α t => tangentWeights P Q α t * v) (fun j => v / μ j) h)
  exact hk

/-- One line of degree `d` with nothing on it. -/
def lineGraph (d : ℕ) (hd : 0 < d) : FixedGraph 0 d 0 1 1 1 where
  genus := fun _ => 0
  ends := fun _ => (0, 0)
  degree := fun _ => Fin.last d
  leg := Fin.elim0
  connected := by
    refine ⟨fun u v => ?_⟩
    have h : (incidenceGraph fun _ : Fin 1 => ((0, 0) : Fin 1 × Fin 1)).Adj (Sum.inl 0)
        (Sum.inr 0) := by
      simp [incidenceGraph, SimpleGraph.fromRel_adj]
    rcases u with u | u <;> rcases v with v | v <;>
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    exacts [h.reachable, h.reachable.symm]
  degree_pos := fun i => by simpa using hd
  degree_sum := by simp
  genus_eq := by simp

/-- There is no other graph of this shape. -/
theorem eq_lineGraph (hd : 0 < d) (Γ : FixedGraph 0 d 0 1 1 1) : Γ = lineGraph d hd :=
  fixedGraph_ext (funext fun v => Fin.fin_one_eq_zero _) (funext fun i => Subsingleton.elim _ _)
    (funext fun i => Fin.ext (by
      have := Γ.degree_sum
      rw [Fin.sum_univ_one] at this
      rw [Subsingleton.elim i 0]
      simpa [lineGraph] using this)) (funext fun j => j.elim0)

/-- A vertex of genus zero with one flag, at which no curve is contracted. -/
theorem vertex_one (w : Fin 3 → ℂ) (x : ℂ) :
    markedVertexContribution 0 w (fun j : Fin [x].length => [x][j]) ([] : List ℕ) = x :=
  vertex_zero_one w _

/-- A disc whose flag has the weight `x`. -/
theorem integral_one_disc {v x : ℂ} {μ : ℕ} (Γ : FixedGraph 0 0 1 1 0 0)
    (hx : flagsAt Γ P Q v ![μ] (.inl 0) = [x]) (h0 : x ≠ 0) :
    Γ.integral P Q v ![μ] (fun _ => []) = discClass P Q μ v / μ * x := by
  have hg : ∀ u, (Γ.genus u : ℕ) = 0 := fun u => congrArg Fin.val (Fin.fin_one_eq_zero (Γ.genus u))
  rw [integral_eq_prod Γ (L := fun _ => [x]) (by
    rintro (u | u)
    exacts [Subsingleton.elim 0 u ▸ hx, u.elim0]) (by simpa using h0)]
  simp only [hg, vertex_one]
  simp

/-- A line whose flags have the weights `x` at `p₀` and `y` at `p₁`. -/
theorem integral_one_line {v x y : ℂ} (Γ : FixedGraph 0 d 0 1 1 1)
    (hx : flagsAt Γ P Q v ![] (.inl 0) = [x]) (hy : flagsAt Γ P Q v ![] (.inr 0) = [y]) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) : Γ.integral P Q v ![] (fun _ => []) =
      coverClass (tangentWeights P Q 0 0 * v) (fun t => tangentWeights P Q 0 t * v) ![2, -1, -1] d *
        (x * y) / d := by
  have hg : ∀ u, (Γ.genus u : ℕ) = 0 := fun u => congrArg Fin.val (Fin.fin_one_eq_zero (Γ.genus u))
  have hd := Γ.degree_sum
  rw [Fin.sum_univ_one] at hd
  rw [integral_eq_prod Γ (L := Sum.elim (fun _ => [x]) fun _ => [y]) (by
    rintro (u | u)
    exacts [Subsingleton.elim 0 u ▸ hx, Subsingleton.elim 0 u ▸ hy]) (by
      rintro (u | u) <;> simpa)]
  simp only [hg, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, vertex_one]
  simp [hd]

/-- **A disc alone** gives `D(μ) / μ`. -/
theorem integral_disc (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    Nonempty (FixedGraph 0 0 1 1 0 0) ∧ ∀ Γ : FixedGraph 0 0 1 1 0 0,
      Γ.integral P Q 1 ![μ] (fun _ => []) = diskFactor P Q μ / μ := by
  refine ⟨⟨pointGraph 0 1⟩, fun Γ => ?_⟩
  have hμ' : (μ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hμ.ne'
  have hl : Γ.leg 0 = 0 := Subsingleton.elim _ _
  rw [← discClass_div hP hQ hμ, integral_one_disc Γ (x := 1 / μ)
    (by simp [flagsAt, FixedGraph.flags, List.finRange_succ, hl]) (one_div_ne_zero hμ')]
  ring

/-- The class of the covers of degree `d`. -/
theorem coverClass_eq (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) {d : ℕ} (hd : 0 < d) :
    coverClass (tangentWeights P Q 0 0 * v) (fun t => tangentWeights P Q 0 t * v) ![2, -1, -1] d =
      d * edgeContribution (-((P + Q) * v)) (P * v) (Q * v) (-1) (-1) d := by
  have hS : -(((P : ℂ) + Q) * v) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast h.ne') hv)
  have hw : (fun t => (tangentWeights P Q 0 t : ℂ) * v) = ![-((P + Q) * v), P * v, Q * v] := by
    ext t
    fin_cases t <;> simp [tangentWeights]
    ring
  have hl : ∀ i ≠ 0, (![2, -1, -1] : Fin 3 → ℤ) i = -1 := by decide
  have h0 : (tangentWeights P Q 0 0 : ℂ) * v = -((P + Q) * v) := congrFun hw 0
  rw [h0, hw]
  exact coverClass_eq_edgeContribution hS rfl hd.ne' fun i hi k hk => by
    rw [hl i hi, mem_Icc] at hk
    omega

/-- **The double cover of the line** gives `(P - Q)² / (8 (P + Q)²)`.  This is not the invariant of
degree two, to which two lines that meet contribute as well. -/
theorem integral_double_cover (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) :
    Nonempty (FixedGraph 0 2 0 1 1 1) ∧ ∀ Γ : FixedGraph 0 2 0 1 1 1,
      Γ.integral P Q v ![] (fun _ => []) = ((P : ℂ) - Q) ^ 2 / (8 * ((P : ℂ) + Q) ^ 2) := by
  refine ⟨⟨lineGraph 2 two_pos⟩, fun Γ => ?_⟩
  have hS : ((P : ℂ) + Q) ≠ 0 := by exact_mod_cast h.ne'
  rw [eq_lineGraph two_pos Γ, integral_one_line (lineGraph 2 two_pos) (x := -((P + Q) * v) / 2)
    (y := (P + Q) * v / 2) ?_ ?_ (by simp [hS, hv]) (by simp [hS, hv]), coverClass_eq h hv two_pos]
  · simp [edgeContribution, lineBundleFactor, -neg_add_rev]
    field_simp
    ring
  · simp [flagsAt, FixedGraph.flags, List.finRange_succ, lineGraph, tangentWeights, vertexPlace]
    ring
  · simp [flagsAt, FixedGraph.flags, List.finRange_succ, lineGraph, tangentWeights, vertexPlace]

/-- **A contracted curve** with three marked points at `p₀` gives the inverse of the Euler class. -/
theorem integral_three_points (P Q : ℕ) (v : ℂ) :
    Nonempty (FixedGraph 0 0 0 1 0 0) ∧ ∀ Γ : FixedGraph 0 0 0 1 0 0,
      Γ.integral P Q v ![] (fun _ => [0, 0, 0]) = (∏ i, tangentWeights P Q 0 i * v)⁻¹ := by
  refine ⟨⟨pointGraph 0 0⟩, fun Γ => ?_⟩
  have hw : ∀ w : Fin 3 → ℂ, markedVertexContribution 0 w
      (fun j : Fin ([] : List ℂ).length => ([] : List ℂ)[j]) ([0, 0, 0] : List ℕ) =
        (∏ i, w i)⁻¹ := fun w => by
    simp [markedVertexContribution, hodgeIntegral_zero_prod_dual, psiNumber_zero_three]
    erw [card_univ, Fintype.card_unique, Nat.cast_one, mul_one]
  have hg : ∀ u, (Γ.genus u : ℕ) = 0 := fun u => congrArg Fin.val (Fin.fin_one_eq_zero (Γ.genus u))
  rw [integral_eq_prod Γ (L := fun _ => []) (by
    rintro (u | u)
    exacts [rfl, u.elim0]) (by simp)]
  simp only [hg, hw]
  simp [vertexPlace]

/-! ### Lines -/

/-- A vertex of genus zero with one flag `z`, at which no curve is contracted: `z`, or `(-z)^c` if
it is marked with the power `c` of `ψ`. -/
theorem flagVertex_one {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 2 → Fin 3 → K) (α : Fin 2)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = 1) {z : ι → K} {x : K} (hz : ∀ i, z i = x) :
    flagVertex w α 0 z = x ∧ ∀ c, flagVertex w α 0 z {c} = (-x) ^ c := by
  simp [flagVertex, markedVertexContribution, vertexContribution, hι, hz]

/-- **A class with a power of its cotangent class on the rigid line**, `t = (P + Q) v` the weight at
`p₁`. -/
theorem fixedPointInvariant_line_marking (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) (c : ℕ)
    (γ : Fin 2 → ℂ) {t : ℂ} (ht : t = (P + Q) * v) :
    fixedPointInvariant P Q 0 1 v [(c, γ)] = ((-t) ^ c * γ 1 - t ^ c * γ 0) / t := by
  have ht0 : t ≠ 0 := ht ▸ mul_ne_zero (by exact_mod_cast h.ne') hv
  have hs : ∀ {a b e}, FixedGraph 0 1 0 a b e → a = 1 ∧ b = 1 ∧ e = 1 := fun {a b e} Γ => by
    have h1 := shape_le Γ
    have he : 0 < e := Nat.pos_of_ne_zero fun he => by subst he; simpa using Γ.degree_sum
    have h2 := (Γ.ends ⟨0, he⟩).1.pos
    have h3 := (Γ.ends ⟨0, he⟩).2.pos
    omega
  have := isEmpty_subtype (fun j : Fin 0 => (lineGraph 1 one_pos).leg j = 0) |>.2 fun j => j.elim0
  have h0 : Fintype.card ({j // (lineGraph 1 one_pos).leg j = 0} ⊕
      {i // ((lineGraph 1 one_pos).ends i).1 = 0}) = 1 := by
    rw [Fintype.card_sum, Fintype.card_eq_zero]
    simp [lineGraph]
  have h1 : Fintype.card {i // ((lineGraph 1 one_pos).ends i).2 = 0} = 1 := by simp [lineGraph]
  have hl := flagVertex_one (FurtherTheory.TorusKnotBrane.weightsAt P Q v) 0 h0 (x := -t)
    (z := Sum.elim (fun j => (0 : ℂ)) fun i => FurtherTheory.TorusKnotBrane.weightsAt P Q v 0 0 /
      ((lineGraph 1 one_pos).degree i : ℕ)) (by
    rintro (j | i)
    · exact j.1.elim0
    · rw [Sum.elim_inr]
      simp [lineGraph, tangentWeights, Rat.smul_def, ht]
      ring)
  have hr := flagVertex_one (FurtherTheory.TorusKnotBrane.weightsAt P Q v) 1 h1 (x := t)
    (z := fun i => FurtherTheory.TorusKnotBrane.weightsAt P Q v 1 0 /
      ((lineGraph 1 one_pos).degree i : ℕ)) fun i => by
    simp [lineGraph, tangentWeights, Rat.smul_def, ht]
  rw [fixedPointInvariant_eq h hv, FurtherTheory.TorusKnotBrane.closedGraphSum_cons,
    sum_eq_single_of_mem 1 (by simp) fun e _ he => sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
      rw [sum_eq_zero fun Γ _ => absurd (hs Γ).2.2 he, zero_div],
    sum_eq_single_of_mem 1 (by simp) fun a _ ha => sum_eq_zero fun b _ => by
      rw [sum_eq_zero fun Γ _ => absurd (hs Γ).1 ha, zero_div],
    sum_eq_single_of_mem 1 (by simp) fun b _ hb => by
      rw [sum_eq_zero fun Γ _ => absurd (hs Γ).2.1 hb, zero_div],
    Fintype.sum_eq_single (lineGraph 1 one_pos) fun Γ hΓ => absurd (eq_lineGraph one_pos Γ) hΓ]
  have hm : ∀ (x : Fin 0 → Fin 1 ⊕ Fin 1) u, FurtherTheory.TorusKnotBrane.markPowers
      ([] : List (ℕ × (Fin 2 → ℂ))) x u = 0 := fun _ _ => rfl
  have hg : ∀ u, ((lineGraph 1 one_pos).genus u : ℕ) = 0 := fun _ => rfl
  have he : edgeContribution (FurtherTheory.TorusKnotBrane.weightsAt P Q v 0 0)
      (FurtherTheory.TorusKnotBrane.weightsAt P Q v 0 1)
      (FurtherTheory.TorusKnotBrane.weightsAt P Q v 0 2) (-1) (-1)
      ((lineGraph 1 one_pos).degree 0 : ℕ) = -1 / t ^ 2 := by
    simp [lineGraph, edgeContribution, lineBundleFactor, tangentWeights, Rat.smul_def, ht,
      -neg_add_rev]
  simp only [List.length_nil, Fintype.sum_unique, Fintype.sum_sum_type, FixedGraph.weight,
    Fin.prod_univ_one, Fin.default_eq_zero, hm, hg, he, Function.update_self, ne_eq, reduceCtorEq,
    not_false_eq_true, Function.update_of_ne, Multiset.cons_zero, univ_eq_empty, prod_empty, hl.1,
    hl.2, hr.1, hr.2]
  simp [vertexPlace]
  field_simp
  ring

/-- **An equivariant value**: for the class `H` with the restrictions `0` and `(P + Q) v` the
invariant `⟨τ₁(H)⟩` of degree one is `-(P + Q) v`. -/
theorem fixedPointInvariant_tau_one (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0) :
    fixedPointInvariant P Q 0 1 v [(1, ![0, (P + Q) * v])] = -((P + Q) * v) := by
  have h0 : ((P : ℂ) + Q) * v ≠ 0 := mul_ne_zero (by exact_mod_cast h.ne') hv
  rw [fixedPointInvariant_line_marking h hv 1 _ rfl]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pow_one, mul_zero, sub_zero]
  exact mul_div_cancel_right₀ _ h0

/-! ### The invariants for the two-torus -/

/-- **The invariant is the equivariant descendant invariant** of the resolved conifold, in every
genus and degree and with all insertions: for the two-torus that is a fraction `f / h` of
polynomials in the two equivariant parameters, and the circle, on which these are `P v` and `Q v`,
has its value there.  A class restricts to the fixed points with the polynomials `p`. -/
theorem fixedPointInvariant_eq_descendantInvariant (hP : 0 < P) (hQ : 0 < Q) {v : ℂ} (hv : v ≠ 0)
    (g d : ℕ) (γ : List (ℕ × (Fin 2 → ℂ))) (p : Fin γ.length → Fin 2 → MvPolynomial (Fin 2) ℚ)
    (hp : ∀ i α, MvPolynomial.aeval ![P * v, Q * v] (p i α) = (γ.get i).2 α) :
    ∃ f h : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval ![P * v, Q * v] h ≠ 0 ∧
      resolvedConifold.descendantInvariant g (conifoldClass d) (fun i => (γ.get i).1)
          (fun i α => algebraMap _ EquivariantField (p i α)) =
        algebraMap _ EquivariantField f / algebraMap _ EquivariantField h ∧
      fixedPointInvariant P Q g d v γ =
        MvPolynomial.aeval ![P * v, Q * v] f / MvPolynomial.aeval ![P * v, Q * v] h := by
  obtain ⟨f, h, h0, h1, h2⟩ := FurtherNotions.TorusKnotBrane.hasValue_descendantInvariant hP hQ hv g d
    (γ := γ) (δ := fun i α => algebraMap _ EquivariantField (p i α)) fun i α =>
      hp i α ▸ .polynomial (p i α)
  have h3 : algebraMap _ EquivariantField h ≠ 0 := fun h' => h0 (by
    rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EquivariantField
      (h'.trans (map_zero _).symm), map_zero])
  exact ⟨f, h, h0, (eq_div_iff h3).2 h1, (eq_div_iff h0).2 h2⟩

/-- **The multiple covers**: without insertions the invariant of degree `d` is `1 / d³` in genus `0`
and `1 / (12 d)` in genus `1`, whatever the weights and the parameter of the circle. -/
theorem fixedPointInvariant_multiple_covers (hP : 0 < P) (hQ : 0 < Q) {v : ℂ} (hv : v ≠ 0)
    (hd : 0 < d) : fixedPointInvariant P Q 0 d v [] = 1 / (d : ℂ) ^ 3 ∧
      fixedPointInvariant P Q 1 d v [] = 1 / (12 * (d : ℂ)) := by
  have h : ∀ {g}, HasHodgeNumbers g →
      fixedPointInvariant P Q g d v [] = GopakumarVafa.conifoldNumber g d := fun {g} H => by
    have h1 := FurtherNotions.TorusKnotBrane.hasValue_descendantInvariant hP hQ hv g d (γ := [])
      (δ := fun _ _ => 1) fun i => i.elim0
    have h2 := GopakumarVafa.gwInvariant_conifoldClass H hd
    rw [eq_ratCast] at h2
    refine (h1.unique ((congrArg (FurtherNotions.TorusKnotBrane.HasValue _ · _) ?_).mp
      (.rational (GopakumarVafa.conifoldNumber g d)))).trans (eq_ratCast _ _)
    exact h2.symm.trans (congrArg (resolvedConifold.descendantInvariant g _ · _)
      (Subsingleton.elim _ _))
  constructor
  · rw [h (hasHodgeNumbers_one.mono zero_le_one), GopakumarVafa.conifoldNumber_zero]
    push_cast
    rfl
  · rw [h hasHodgeNumbers_one, GopakumarVafa.conifoldNumber_of_pos one_ne_zero]
    norm_num [bernoulli_two]
    field_simp
    norm_num

/-- **The dilaton equation** in every genus and degree: `ψ` with the class `1` multiplies an
invariant by `2g - 2` plus the number of its other insertions. -/
theorem fixedPointInvariant_dilaton (h : 0 < P + Q) {v : ℂ} (hv : v ≠ 0)
    (γ : List (ℕ × (Fin 2 → ℂ))) (hγ : 0 < γ.length + d) :
    fixedPointInvariant P Q g d v ((1, 1) :: γ) =
      (2 * g - 2 + γ.length) * fixedPointInvariant P Q g d v γ := by
  rw [fixedPointInvariant_eq h hv, fixedPointInvariant_eq h hv,
    FurtherTheory.TorusKnotBrane.closedGraphSum_dilaton _ _ (by omega), Nat.cast_zero, zero_add]

/-! ### Open invariants -/

/-- **The open invariant is the integral over the fixed maps**, a rational number. -/
theorem openInvariant_eq_fixedIntegral (P Q g d : ℕ) (μ : Fin n → ℕ) (γ : List (Fin 2 → ℚ)) :
    (openInvariant P Q g d μ γ : ℂ) =
      fixedIntegral P Q g d 1 μ (γ.map fun c => (0, fun α => (c α : ℂ))) :=
  (existsUnique_ratCast_eq_fixedIntegral P Q g d μ γ).choose_spec.1

/-- **The parameter `1` is no loss**: with the restrictions of the classes multiplied by `v`, the
integral at the parameter `v` is that at `1`, times `v` for every cotangent line class in it. -/
theorem fixedIntegral_parameter (hP : 0 < P) (hQ : 0 < Q) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    {v : ℂ} (hv : v ≠ 0) (γ : List (ℕ × (Fin 2 → ℂ))) :
    fixedIntegral P Q g d v μ (γ.map fun x => (x.1, fun α => v * x.2 α)) =
      v ^ (γ.map Prod.fst).sum * fixedIntegral P Q g d 1 μ γ :=
  TorusKnotBrane.fixedIntegral_mul hP hQ hμ hv γ

/-- **A disc** at any parameter `v`: alone it gives `D(μ) / μ`, and with one marked point its class at
`p₀` and minus the weight `v / μ` of its tangent line for every cotangent line class. -/
theorem fixedIntegral_disc (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) {v : ℂ} (hv : v ≠ 0)
    (c : ℕ) (γ : Fin 2 → ℂ) :
    fixedIntegral P Q 0 0 v ![μ] [] = diskFactor P Q μ / μ ∧
      fixedIntegral P Q 0 0 v ![μ] [(c, γ)] = diskFactor P Q μ / v * (-(v / μ)) ^ c * γ 0 := by
  have hd : discClass P Q μ v / μ = diskFactor P Q μ / v := by
    rw [TorusKnotBrane.discClass_eq_div hP hQ hμ, div_right_comm, discClass_div hP hQ hμ]
  constructor <;>
    rw [fixedIntegral_eq (Nat.add_pos_left hP Q) hv (Fin.forall_fin_one.2 hμ), Fin.prod_univ_one,
      FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_disc, Matrix.cons_val_zero, hd]
  · rw [List.map_nil, Multiset.coe_nil, vertex_zero_one]
    simp
    field_simp
  · simp [markedVertexContribution]
    ring

/-- Degree zero: one curve contracted to `p₀` with the discs as flags. -/
theorem openInvariant_degree_zero (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ}
    (hμ : ∀ j, 0 < μ j) : openInvariant P Q g 0 μ = (∏ j, diskFactor P Q (μ j)) *
      markedVertexContribution g (tangentWeights P Q 0) (fun j => 1 / (μ j : ℚ)) 0 := by
  rw [openInvariant_eq_mul hP hQ hμ, FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_disc,
    FurtherTheory.TorusKnotBrane.weightsAt_one]
  simp

/-- **Discs**: the disc of winding `μ` in degree zero gives `D(μ) / μ`, and `D(μ)` with the class
`1`. -/
theorem openInvariant_disc (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ) :
    openInvariant P Q 0 0 ![μ] = diskFactor P Q μ / μ ∧
      openInvariant P Q 0 0 ![μ] [1] = diskFactor P Q μ := by
  have h : openInvariant P Q 0 0 ![μ] = diskFactor P Q μ / μ := by
    rw [openInvariant_degree_zero hP hQ (Fin.forall_fin_one.2 hμ), vertex_zero_one]
    simp [div_eq_mul_inv]
  have hμ' : (μ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hμ.ne'
  refine ⟨h, ?_⟩
  rw [FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ (Fin.forall_fin_one.2 hμ), h]
  simp
  field_simp

/-- Annuli in degree zero: `D(μ) D(ν)` times the Euler class at `p₀` over `1/μ + 1/ν`. -/
theorem openInvariant_annulus (hP : 0 < P) (hQ : 0 < Q) {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) :
    openInvariant P Q 0 0 ![μ, ν] = -(diskFactor P Q μ * diskFactor P Q ν) *
      (((P : ℚ) + Q) * P * Q) / (1 / μ + 1 / ν) := by
  have h (k : ℕ) (hk : 0 < k) : 1 / (k : ℚ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.2 hk.ne')
  rw [openInvariant_degree_zero hP hQ (Fin.forall_fin_two.2 ⟨hμ, hν⟩),
    vertex_zero_two _ (Fin.forall_fin_two.2 ⟨h μ hμ, h ν hν⟩), ← Fin.prod_univ_three,
    (prod_tangentWeights P Q).1]
  simp
  ring

/-- Three boundaries of winding one: `-4` for `(1, 1)` and `36` for `(1, 2)`. -/
theorem openInvariant_pants :
    openInvariant 1 1 0 0 ![1, 1, 1] = -4 ∧ openInvariant 1 2 0 0 ![1, 1, 1] = 36 := by
  have h : ∀ {P Q}, 0 < P → 0 < Q → openInvariant P Q 0 0 ![1, 1, 1] =
      diskFactor P Q 1 ^ 3 * (((P : ℚ) + Q) * P * Q) ^ 2 := fun {P Q} hP hQ => by
    rw [openInvariant_degree_zero hP hQ (by decide),
      show (fun j => 1 / ((![1, 1, 1] : Fin 3 → ℕ) j : ℚ)) = ![1, 1, 1] by
        ext j; fin_cases j <;> simp,
      LocalizationSanity.markedVertex_three, ← Fin.prod_univ_three, (prod_tangentWeights P Q).1,
      Fin.prod_univ_three]
    simp only [Matrix.cons_val]
    ring
  rw [h one_pos one_pos, h one_pos two_pos, diskFactor_values.1, diskFactor_values.2.1]
  norm_num

/-- The surface of genus one with one boundary of winding one: `-1 / 24`. -/
theorem openInvariant_elliptic : openInvariant 1 1 1 0 ![1] = -(1 / 24) := by
  have h : (fun j => 1 / ((![1] : Fin 1 → ℕ) j : ℚ)) = ![1] := by ext j; fin_cases j; simp
  have hw : tangentWeights 1 1 0 = ![1, 1, -2] ∘ Equiv.swap 0 2 := by
    ext i; fin_cases i <;> simp [tangentWeights, Equiv.swap_apply_def]; norm_num
  have hπ : ∀ (w : Fin 3 → ℚ) (π : Equiv.Perm (Fin 3)),
      markedVertexContribution 1 (w ∘ π) ![(1 : ℚ)] 0 = markedVertexContribution 1 w ![1] 0 :=
    fun w π => by
      simp only [markedVertexContribution, vertexContribution, Function.comp_apply,
        Equiv.prod_comp π w, Equiv.prod_comp π (fun i => dualHodgePolynomial 1 (w i))]
  rw [openInvariant_degree_zero (μ := ![1]) one_pos one_pos (by decide), h, hw, hπ,
    LocalizationSanity.markedVertex_line_elliptic]
  simp [diskFactor_values.1]

/-- The graph with its discs in another order. -/
def permuteDiscs (σ : Equiv.Perm (Fin n)) : FixedGraph g d n a b e ≃ FixedGraph g d n a b e where
  toFun Γ := { Γ with leg := Γ.leg ∘ σ }
  invFun Γ := { Γ with leg := Γ.leg ∘ σ.symm }
  left_inv Γ := fixedGraph_ext rfl rfl rfl (by ext j; simp)
  right_inv Γ := fixedGraph_ext rfl rfl rfl (by ext j; simp)

theorem weight_permuteDiscs {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 2 → Fin 3 → K)
    (z : Fin n → K) (σ : Equiv.Perm (Fin n)) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → Multiset ℕ) : (permuteDiscs σ Γ).weight w (z ∘ σ) c = Γ.weight w z c := by
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (prod_congr rfl fun v _ => ?_)) rfl
  let f : {j // (permuteDiscs σ Γ).leg j = v} ⊕ {i // (Γ.ends i).1 = v} ≃
      {j // Γ.leg j = v} ⊕ {i // (Γ.ends i).1 = v} :=
    Equiv.sumCongr (Equiv.subtypeEquiv σ fun _ => Iff.rfl) (Equiv.refl _)
  refine (FurtherTheory.TorusKnotBrane.flagVertex_congr w 0 _ f (fun i => ?_) _).symm
  rcases i with i | i <;> rfl

/-- **The order of the boundary circles does not matter.** -/
theorem openInvariant_comp_perm (hP : 0 < P) (hQ : 0 < Q) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    (γ : List (Fin 2 → ℚ)) (σ : Equiv.Perm (Fin n)) :
    openInvariant P Q g d (μ ∘ σ) γ = openInvariant P Q g d μ γ := by
  have h (z : Fin n → ℚ) (c : List (ℕ × (Fin 2 → ℚ))) :
      closedGraphSum P Q g d 1 c n (z ∘ σ) = closedGraphSum P Q g d 1 c n z := by
    unfold closedGraphSum sumFixedGraph
    refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (permuteDiscs σ)]
    simp only [FixedGraph.markedWeight, weight_permuteDiscs]
  rw [openInvariant_eq_mul (μ := μ ∘ σ) hP hQ fun j => hμ (σ j), openInvariant_eq_mul hP hQ hμ,
    show (fun j => 1 / ((μ ∘ σ) j : ℚ)) = (fun j => 1 / (μ j : ℚ)) ∘ σ from rfl, h,
    ← Equiv.prod_comp σ fun j => diskFactor P Q (μ j)]
  simp only [Function.comp_apply]

/-- **The localisation formula**, disc by disc, in every genus and degree: a disc of winding `m` is
the insertion `D(m) [p₀] / (1/m - ψ)` at a marked point.  For large `z` the insertion
`[p₀] / (z - ψ)` is the generating series of the descendants of the class of `p₀`.  It is a rational
function `f / h` of `z`, which also gives its value at `1/m`, where the series need not converge. -/
theorem openInvariant_cons (hP : 0 < P) (hQ : 0 < Q) {m : ℕ} (hm : 0 < m) {μ : Fin n → ℕ}
    (hμ : ∀ j, 0 < μ j) (γ : List (Fin 2 → ℚ)) (hs : 2 ≤ 2 * (g + d) + n + γ.length) :
    ∃ f h : Polynomial ℚ, h.eval (1 / (m : ℚ)) ≠ 0 ∧
      openInvariant P Q g d (Fin.cons m μ : Fin (n + 1) → ℕ) γ =
        diskFactor P Q m * (f.eval (1 / (m : ℚ)) / h.eval (1 / (m : ℚ))) ∧
      ∀ z : ℚ, (P : ℚ) + Q < |z| → HasSum (fun k => (z : ℂ)⁻¹ ^ (k + 1) *
          fixedIntegral P Q g d 1 μ ((k, ![∏ i, (tangentWeights P Q 0 i : ℂ), 0]) ::
            γ.map fun c => (0, fun α => (c α : ℂ)))) ((f.eval z / h.eval z : ℚ) : ℂ) := by
  obtain ⟨f, h, h0, h1, h2⟩ := RefinedNotions.TorusKnotBrane.exists_fixedIntegral_cons (g := g)
    (d := d) hP hQ hm hμ (γ.map fun c => (0, c)) (by simpa using hs)
  simp only [List.map_map, Function.comp_def] at h1 h2
  exact ⟨f, h, h0, Rat.cast_injective ((openInvariant_eq_fixedIntegral ..).trans h1), h2⟩

/-- **Open invariants from closed ones**, for one disc in every genus and degree: here the
descendants of the formula are closed invariants. -/
theorem openInvariant_one_disc (hP : 0 < P) (hQ : 0 < Q) {μ : ℕ} (hμ : 0 < μ)
    (γ : List (Fin 2 → ℚ)) (hs : 2 ≤ 2 * (g + d) + γ.length) :
    ∃ f h : Polynomial ℚ, h.eval (1 / (μ : ℚ)) ≠ 0 ∧
      openInvariant P Q g d ![μ] γ =
        diskFactor P Q μ * (f.eval (1 / (μ : ℚ)) / h.eval (1 / (μ : ℚ))) ∧
      ∀ z : ℚ, (P : ℚ) + Q < |z| → HasSum (fun k => (z : ℂ)⁻¹ ^ (k + 1) *
          fixedPointInvariant P Q g d 1 ((k, ![∏ i, (tangentWeights P Q 0 i : ℂ), 0]) ::
            γ.map fun c => (0, fun α => (c α : ℂ)))) ((f.eval z / h.eval z : ℚ) : ℂ) :=
  openInvariant_cons (μ := ![]) hP hQ hμ (fun j => j.elim0) γ hs

/-- **The string and divisor equations**: the unit class multiplies an open invariant by the sum
of the windings, the hyperplane class, which restricts to `0` at `p₀` and to `P + Q` at `p₁`, by
the degree. -/
theorem openInvariant_string_divisor (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) → ℕ}
    (hμ : ∀ j, 0 < μ j) :
    openInvariant P Q g d μ [1] = (∑ j, (μ j : ℚ)) * openInvariant P Q g d μ ∧
      openInvariant P Q g d μ [![0, (P : ℚ) + Q]] = d * openInvariant P Q g d μ := by
  have h : (P : ℚ) + Q ≠ 0 := by positivity
  constructor <;>
    rw [FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ] <;> simp [h]

/-- **The trefoil**: its discs of winding one give `(1 - q) (2 - q)`, up to sign the value `1 - q`
of the unknot times the HOMFLY polynomial `2 - q + z²` of the trefoil at `z = 0`. -/
theorem openInvariant_trefoil (d : ℕ) :
    openInvariant 3 2 0 d ![1] =
      if d = 0 then 2 else if d = 1 then -3 else if d = 2 then 1 else 0 := by
  rcases le_or_gt d 2 with hd | hd
  · rw [FurtherTheory.TorusKnotBrane.openInvariant_disc (by norm_num) two_pos (by norm_num) one_pos
      hd]
    interval_cases d <;> norm_num [Nat.factorial]
  · rw [FurtherTheory.TorusKnotBrane.openInvariant_disc_eq_zero (by norm_num) two_pos (by norm_num)
      one_pos hd, if_neg (by omega), if_neg (by omega), if_neg hd.ne']

/-! ### The potential -/

/-- A coefficient of the potential in the windings, the degree and the two parameters. -/
theorem coeff_openPotential (P Q g : ℕ) {n : ℕ} (μ : Fin n →₀ ℕ) (d : ℕ) (l : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff l (PowerSeries.coeff d (MvPowerSeries.coeff μ (openPotential P Q g n))) =
      if ∀ j, 0 < μ j then
        openInvariant P Q g d μ
          (List.replicate (l 0) 1 ++ List.replicate (l 1) ![0, (P : ℚ) + Q]) /
            (((l 0).factorial * (l 1).factorial : ℕ) : ℚ)
      else 0 := by
  simp only [MvPowerSeries.coeff_apply, openPotential]
  erw [PowerSeries.coeff_mk]

/-- **The parameters of the potential**: the windings `μ` and the degree `d` carry the exponential
of `τ₀ ∑ μ_j + τ₁ d`. -/
theorem openPotential_exponential (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) →₀ ℕ}
    (hμ : ∀ j, 0 < μ j) (l : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff l (PowerSeries.coeff d (MvPowerSeries.coeff μ
      (openPotential P Q g (n + 1)))) =
        (∑ j, (μ j : ℚ)) ^ l 0 / (l 0).factorial * ((d : ℚ) ^ l 1 / (l 1).factorial) *
          openInvariant P Q g d μ := by
  have h : (P : ℚ) + Q ≠ 0 := by positivity
  rw [coeff_openPotential, if_pos hμ,
    FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ, List.map_append,
    List.map_replicate, List.map_replicate, List.prod_append, List.prod_replicate,
    List.prod_replicate]
  simp [h]
  ring

/-- Coefficients of the potentials of one and two boundaries, for the unknot of framing one: `τ₁`
goes with the degree, and only positive windings occur. -/
theorem openPotential_coeff :
    let F := openPotential 1 1 0 1
    MvPowerSeries.coeff 0 (PowerSeries.coeff 0
        (MvPowerSeries.coeff (Finsupp.single 0 2) F)) = -3 / 4 ∧
      (∀ l, MvPowerSeries.coeff (Finsupp.single 1 l) (PowerSeries.coeff 1
        (MvPowerSeries.coeff (Finsupp.single 0 1) F)) = 1 / (l.factorial : ℚ)) ∧
      MvPowerSeries.coeff (Finsupp.single 1 1) (PowerSeries.coeff 0
        (MvPowerSeries.coeff (Finsupp.single 0 1) F)) = 0 ∧
      MvPowerSeries.coeff 0 (PowerSeries.coeff 0 (MvPowerSeries.coeff 0 F)) = 0 ∧
      MvPowerSeries.coeff 0 (PowerSeries.coeff 0
        (MvPowerSeries.coeff (Finsupp.single 0 1) (openPotential 1 1 0 2))) = 0 := by
  dsimp only
  have e : ∀ k : ℕ, (⇑(Finsupp.single (0 : Fin 1) k) : Fin 1 → ℕ) = ![k] := fun k => by
    ext j; fin_cases j; simp
  refine ⟨?_, fun l => ?_, ?_, ?_, ?_⟩
  · rw [openPotential_exponential one_pos one_pos (by simp), e,
      (openInvariant_disc one_pos one_pos two_pos).1, diskFactor_values.2.2.2.1]
    norm_num
  · rw [openPotential_exponential one_pos one_pos (by simp), e,
      FurtherTheory.TorusKnotBrane.openInvariant_disc one_pos one_pos (by norm_num) one_pos
        (by norm_num)]
    norm_num
  · rw [openPotential_exponential one_pos one_pos (by simp)]
    simp
  · rw [coeff_openPotential]
    simp
  · rw [coeff_openPotential, if_neg fun h => by simpa using h 1]

/-- The genus passes to the potential: the coefficient of `X 𝔔^0` in genus one. -/
theorem openPotential_elliptic :
    MvPowerSeries.coeff 0 (PowerSeries.coeff 0 (MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm ![1]) (openPotential 1 1 1 1))) = -(1 / 24) := by
  rw [openPotential_exponential one_pos one_pos (by simp), ← openInvariant_elliptic]
  simp

/-- **The potential is symmetric in its variables.** -/
theorem openPotential_symmetric (hP : 0 < P) (hQ : 0 < Q) (μ : Fin n →₀ ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MvPowerSeries.coeff (μ.equivMapDomain σ) (openPotential P Q g n) =
      MvPowerSeries.coeff μ (openPotential P Q g n) := by
  ext d l
  have h : (∀ j, 0 < μ.equivMapDomain σ j) ↔ ∀ j, 0 < μ j :=
    σ.symm.forall_congr_right (q := fun j => 0 < μ j)
  rw [coeff_openPotential, coeff_openPotential]
  by_cases hμ : ∀ j, 0 < μ j
  · rw [if_pos hμ, if_pos (h.2 hμ)]
    exact congrArg (· / _) (openInvariant_comp_perm hP hQ hμ _ σ.symm)
  · rw [if_neg hμ, if_neg (mt h.1 hμ)]

/-- **The potential of the page is the value at `𝔔 = 1`**: for every winding the coefficient is a
polynomial `p` in the Novikov variable, and the terms of order `ℓ` of `p 1` at the numbers `t₀` and
`t₁` are the sum over all degrees of `⟨(t₀ 1 + t₁ H)^ℓ⟩ / ℓ!`.  The hypothesis `H` on the Hodge
integrals holds in every genus, by the theorem of Madsen and Weiss. -/
theorem openPotential_restriction (H : HasHodgeNumbers g) (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P.Coprime Q) {μ : Fin (n + 1) →₀ ℕ} (hμ : ∀ j, 0 < μ j) :
    ∃ p : Polynomial (MvPowerSeries (Fin 2) ℚ),
      (p : PowerSeries (MvPowerSeries (Fin 2) ℚ)) =
        MvPowerSeries.coeff μ (openPotential P Q g (n + 1)) ∧
      ∀ (ℓ : ℕ) (t₀ t₁ : ℚ), ∑ l ∈ antidiagonal ℓ,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![l.1, l.2]) (p.eval 1) *
          (t₀ ^ l.1 * t₁ ^ l.2) =
        ∑ᶠ d, openInvariant P Q g d μ
            (List.replicate ℓ fun α => t₀ + t₁ * (![0, (P : ℚ) + Q] : Fin 2 → ℚ) α) /
          ℓ.factorial := by
  have h : (P : ℚ) + Q ≠ 0 := by positivity
  have h0 : ∀ d, Q * ∑ j, μ j < d → openInvariant P Q g d μ = 0 := fun d hd =>
    FurtherNotions.TorusKnotBrane.openInvariant_eq_zero hP hQ hPQ H hμ hd
  set F := MvPowerSeries.coeff μ (openPotential P Q g (n + 1)) with hF
  refine ⟨PowerSeries.trunc (Q * ∑ j, μ j + 1) F, ?_, fun ℓ t₀ t₁ => ?_⟩
  · ext d l
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hd
    · rfl
    · rw [hF, openPotential_exponential hP hQ hμ, h0 d (by omega), mul_zero, map_zero]
  · have h1 : ∀ d, openInvariant P Q g d μ
        (List.replicate ℓ fun α => t₀ + t₁ * (![0, (P : ℚ) + Q] : Fin 2 → ℚ) α) / ℓ.factorial =
          ∑ l ∈ antidiagonal ℓ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![l.1, l.2])
            (PowerSeries.coeff d F) * (t₀ ^ l.1 * t₁ ^ l.2) := fun d => by
      have h2 : t₁ * ((P : ℚ) + Q) * d / (P + Q) = t₁ * d := by field_simp
      rw [FurtherTheory.TorusKnotBrane.openInvariant_insertions hP hQ hμ, List.map_replicate,
        List.prod_replicate]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, add_sub_cancel_left,
        h2]
      rw [(Commute.all _ _).add_pow', sum_mul, sum_div]
      refine sum_congr rfl fun l hl => ?_
      have h3 : (ℓ.choose l.1 : ℚ) * l.1.factorial * l.2.factorial = ℓ.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro (mem_antidiagonal.1 hl))
        rw [← Nat.eq_sub_of_add_eq' (mem_antidiagonal.1 hl)] at this
        exact_mod_cast this
      rw [hF, openPotential_exponential hP hQ hμ, nsmul_eq_mul, ← h3]
      have := Nat.choose_pos (Nat.le.intro (mem_antidiagonal.1 hl))
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      ring
    simp only [h1]
    rw [finsum_eq_sum_of_support_subset (s := range (Q * ∑ j, μ j + 1)) _ fun d hd => by
      by_contra h2
      refine hd (sum_eq_zero fun l _ => ?_)
      rw [hF, openPotential_exponential hP hQ hμ, h0 d (by simpa using h2), mul_zero, zero_mul],
      sum_comm, Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]
    simp only [RingHom.id_apply, one_pow, mul_one, map_sum, sum_mul]

/-- The number `B_(0,1) (w, d)` of the mirror curve at the exponent `w = Q μ`: up to the sign
`(-1)^((P+Q)μ-d-1)` it is `∏_(m=1)^(w-1) (m - d + P w / Q) / (w d! (w-d)!)`. -/
def mirrorDiscNumber (P Q μ d : ℕ) : ℚ :=
  (-1) ^ ((P + Q) * μ + d + 1) * (∏ m ∈ Icc 1 (Q * μ - 1), (m - d + (P : ℚ) * (Q * μ) / Q)) /
    ((Q * μ) * (d.factorial * (Q * μ - d).factorial))

/-- **The disc theorem in all degrees**: the coefficients of `F_(0,1)` are `Q` times the numbers
`B_(0,1)` of the mirror curve at the exponents `Q μ`, and so vanish for `d > Q μ`. -/
theorem openPotential_disc (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ : ℕ} (hμ : 0 < μ)
    (d : ℕ) :
    MvPowerSeries.coeff 0 (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.single 0 μ)
      (openPotential P Q 0 1))) = if d ≤ Q * μ then Q * mirrorDiscNumber P Q μ d else 0 := by
  have e : (⇑(Finsupp.single (0 : Fin 1) μ) : Fin 1 → ℕ) = ![μ] := by
    ext j; fin_cases j; simp
  have hQ' : (Q : ℚ) ≠ 0 := by positivity
  rw [openPotential_exponential hP hQ (fun j => by rw [e]; fin_cases j; exact hμ), e]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul]
  split_ifs with hd
  · rw [FurtherTheory.TorusKnotBrane.openInvariant_disc hP hQ hPQ hμ hd, mirrorDiscNumber]
    have h1 : ∀ m : ℕ, (((P * μ : ℕ) : ℚ) - d + m) = m - d + (P : ℚ) * (Q * μ) / Q := fun m => by
      push_cast
      field_simp
      ring
    simp only [h1]
    field_simp
  · exact FurtherTheory.TorusKnotBrane.openInvariant_disc_eq_zero hP hQ hPQ hμ (not_le.1 hd)

/-- **The annuli in all degrees**: with `c_N n` the coefficient of `t^n` in
`((1 - q t) / (1 - t))^N` the coefficient of `X₁^μ X₂^ν` in `F_(0,2)` is
`-(-1)^((P+Q)(μ+ν)) / (μ ν) ∑_(h ≥ 1) h c_(Pμ) (Qμ + h) c_(Pν) (Qν - h)`, a polynomial in `q`. -/
theorem openPotential_annulus (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {μ ν : ℕ}
    (hμ : 0 < μ) (hν : 0 < ν) (d : ℕ) :
    MvPowerSeries.coeff 0 (PowerSeries.coeff d (MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm ![μ, ν]) (openPotential P Q 0 2))) =
        -(-1) ^ ((P + Q) * (μ + ν)) / (μ * ν) * ∑ h ∈ range (Q * ν), ((h + 1 : ℕ) : ℚ) *
          (FurtherTheory.TorusKnotBrane.ratioPoly (P * μ) (Q * μ + (h + 1)) *
            FurtherTheory.TorusKnotBrane.ratioPoly (P * ν) (Q * ν - (h + 1))).coeff d := by
  rw [openPotential_exponential hP hQ fun j => by fin_cases j; exacts [hμ, hν],
    Finsupp.coe_equivFunOnFinite_symm,
    FurtherTheory.TorusKnotBrane.openInvariant_annulus hP hQ hPQ hμ hν]
  simp

/-- The annuli of windings `1, 1` for the unknot of framing one: `-1 + q`. -/
theorem openInvariant_annulus_one_one (d : ℕ) :
    openInvariant 1 1 0 d ![1, 1] = if d = 0 then -1 else if d = 1 then 1 else 0 := by
  rw [FurtherTheory.TorusKnotBrane.openInvariant_annulus one_pos one_pos (by norm_num) one_pos
    one_pos]
  rcases d with _ | _ | d <;>
    norm_num [FurtherTheory.TorusKnotBrane.ratioPoly, Finset.sum_range_succ,
      Polynomial.coeff_monomial]

/-- **The potential in terms of descendants**, in degree zero, where the sum is finite: the
coefficient of `X^μ` and `τ₀^l₀ τ₁^l₁` in
`∑_a ∑_ℓ ⟨τ^ℓ, τ_(a_1)(φ⁰), …, τ_(a_n)(φ⁰)⟩ / ℓ! ∏_j Φ_(a_j)(X_j)`, with the class `φ⁰` of `p₀`
and the series `Φ_a` of the coefficients `D(μ) μ^(a+1)`. -/
theorem openPotential_descendants (hP : 0 < P) (hQ : 0 < Q) {μ : Fin (n + 1) →₀ ℕ}
    (hμ : ∀ j, 0 < μ j) (hs : 2 < 2 * g + (n + 1)) (l : Fin 2 →₀ ℕ) {N : ℕ}
    (hN : 3 * g + (n + 1) + (l 0 + l 1) < N) :
    ((MvPowerSeries.coeff l (PowerSeries.coeff 0 (MvPowerSeries.coeff μ
      (openPotential P Q g (n + 1)))) : ℚ) : ℂ) = ∑ k : Fin (n + 1) → Fin N,
        fixedPointInvariant P Q g 0 1 (List.replicate (l 0) (0, 1) ++
          List.replicate (l 1) (0, ![0, (P : ℂ) + Q]) ++
            List.ofFn fun j => ((k j : ℕ), ![∏ i, (tangentWeights P Q 0 i : ℂ), 0])) /
          ((l 0).factorial * (l 1).factorial) *
            ∏ j, diskFactor P Q (μ j) * (μ j : ℂ) ^ ((k j : ℕ) + 1) := by
  have hc : (fun α => (((![0, (P : ℚ) + Q] : Fin 2 → ℚ) α : ℚ) : ℂ)) = ![0, (P : ℂ) + Q] := by
    ext α; fin_cases α <;> simp
  have hw : ∏ i, FurtherTheory.TorusKnotBrane.weightsAt P Q (1 : ℂ) 0 i =
      ∏ i, (tangentWeights P Q 0 i : ℂ) := by simp [Rat.smul_def]
  rw [coeff_openPotential, if_pos hμ, Rat.cast_div, openInvariant_eq_fixedIntegral,
    fixedIntegral_eq (Nat.add_pos_left hP Q) one_ne_zero hμ,
    prod_congr rfl fun j _ => discClass_one_div hP hQ (hμ j), List.map_append,
    List.map_replicate, List.map_replicate,
    FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_eq_sum hP hQ
      one_ne_zero _ _ (by omega) (N := N) (by simpa using hN), mul_sum, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, fixedPointInvariant_eq (Nat.add_pos_left hP Q) one_ne_zero, hw, hc]
  simp only [one_div, inv_inv, Pi.one_apply, Rat.cast_one, Nat.cast_mul]
  push_cast
  rw [show (fun _ : Fin 2 => (1 : ℂ)) = 1 from rfl]
  ring

/-! ### The normalisation of the discs -/

/-- The coefficient of `X^μ` in the series `Φ_a`, at the parameter `1`. -/
def phiCoeff (P Q : ℕ) (a : ℤ) (μ : ℕ) : ℚ :=
  diskFactor P Q μ * (μ : ℚ) ^ a * μ

/-- The coefficient of `X^μ q^d` at which the computation before the disc theorem arrives:
`∏_(m=1)^(Qμ-1) (P μ - d + m) / (d! (Qμ-d)!)` with the sign `(-1)^((P+Q)μ-d-1)`. -/
def computedDiscNumber (P Q μ d : ℕ) : ℚ :=
  (-1) ^ ((P + Q) * μ + d + 1) * (∏ m ∈ Icc 1 (Q * μ - 1), ((P : ℚ) * μ - d + m)) /
    (d.factorial * (Q * μ - d).factorial)

/-- That computation has one factor `μ` more than the disc theorem. -/
theorem computedDiscNumber_eq (P : ℕ) {Q μ : ℕ} (hQ : 0 < Q) (hμ : 0 < μ) (d : ℕ) :
    computedDiscNumber P Q μ d = μ * (Q * mirrorDiscNumber P Q μ d) := by
  have hQ' : (Q : ℚ) ≠ 0 := by positivity
  have hμ' : (μ : ℚ) ≠ 0 := by positivity
  have h1 : ∀ m : ℕ, (m - d + (P : ℚ) * (Q * μ) / Q) = (P : ℚ) * μ - d + m := fun m => by
    field_simp
    ring
  rw [computedDiscNumber, mirrorDiscNumber]
  simp only [h1]
  field_simp

/-- **The normalisation of the discs**: for two windings of the brane of the unknot the disc
theorem has `-3 / 4`, the value of the invariant and of `Φ_(-2)`, where the computation has
`-3 / 2`. -/
theorem disc_normalisation :
    openInvariant 1 1 0 0 ![2] = -(3 / 4) ∧ 1 * mirrorDiscNumber 1 1 2 0 = -(3 / 4) ∧
      phiCoeff 1 1 (-2) 2 = -(3 / 4) ∧ computedDiscNumber 1 1 2 0 = -(3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(openInvariant_disc one_pos one_pos two_pos).1, diskFactor_values.2.2.2.1]
    norm_num
  all_goals norm_num [mirrorDiscNumber, computedDiscNumber, phiCoeff, diskFactor, Nat.factorial]

end GromovWitten.TorusKnotBrane.Sanity

end
