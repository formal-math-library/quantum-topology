import Canon.Jacobi.LegFiltration
import Canon.Jacobi.Primitive.Sanity
import Canon.Lemmas.Jacobi.OneLeg
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests for the leg filtration of the primitive space of closed diagrams
-/

namespace Jacobi.LegFiltrationSanity

open TangleDiagram TangleSpace SmallDiagram PrimitiveSanity

/-! ### The primitive space -/

/-- Every term of the filtration by the number of legs lies in the primitive space. -/
theorem primitiveFiltration_le_primitivePart (k : Type*) [CommRing k] (n j : ℕ) :
    primitiveFiltration k n j ≤ primitivePart k n :=
  Submodule.span_mono fun _ ⟨D, hc, hd, _, hx⟩ => ⟨D, hc, hd, hx⟩

/-- The primitive space `P_n` is the term `P_n^(n+1)`: a connected closed diagram of degree `n`
has at most `n + 1` legs. -/
theorem primitivePart_eq_primitiveFiltration (k : Type*) [CommRing k] (n : ℕ) :
    primitivePart k n = primitiveFiltration k n (n + 1) := by
  refine le_antisymm (Submodule.span_mono ?_) (primitiveFiltration_le_primitivePart k n _)
  rintro x ⟨D, hc, hd, rfl⟩
  exact ⟨D, hc, hd, hd ▸ numLegs_le_degree_add_one D hc, rfl⟩

/-- The primitive space `P_n` lies in the part of degree `n` of the space of closed diagrams. -/
theorem primitivePart_le_degreePart (k : Type*) [CommRing k] (n : ℕ) :
    primitivePart k n ≤ degreePart k (fun _ : Unit => SiteKind.circle) n :=
  Submodule.span_le.mpr fun _ ⟨D, _, hd, hx⟩ => hx ▸ hd ▸ of_mem_degreePart k _ D

/-- There is no connected diagram of degree zero: `P_0 = 0`. -/
theorem primitivePart_zero (k : Type*) [CommRing k] : primitivePart k 0 = ⊥ := by
  rw [primitivePart_eq_primitiveFiltration, primitiveFiltration_zero_left]

/-- The class of a connected closed diagram of degree `n` lies in `P_n`. -/
theorem of_mem_primitivePart (k : Type*) [CommRing k] (D : TangleDiagram Unit)
    (h : D.graph.Connected) : of k _ D ∈ primitivePart k D.degree :=
  Submodule.subset_span ⟨D, h, rfl, rfl⟩

/-- The strut, one chord on the Wilson loop, is connected. -/
theorem strut_connected : strut.graph.Connected := by
  have h01 : strut.graph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
    strut.graph.linked_pair (Sum.inr (0 : Fin 2))
  have key : ∀ a : Empty ⊕ Fin 2, strut.graph.Linked (Sum.inr (0 : Fin 2)) a := by
    rintro (v | i)
    · exact v.elim
    · fin_cases i
      · exact Diagram.Linked.refl _ _
      · exact h01
  exact ⟨⟨Sum.inr (0 : Fin 2)⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The chord diagram with one chord spans a non-zero part of `P_1`: over a non-trivial ring
the primitive space `P_1` is not zero. -/
theorem primitivePart_one_ne_bot (k : Type*) [CommRing k] [Nontrivial k] :
    primitivePart k 1 ≠ ⊥ := fun h =>
  of_ne_zero_of_card_eq_zero k _ strut rfl
    ((Submodule.mem_bot k).mp (h ▸ of_mem_primitivePart k strut strut_connected))

/-- Two chords side by side form a closed diagram that is not connected, and its class is not
primitive: it lies in no `P_n`. -/
theorem of_parallelChords_notMem_primitivePart (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    of k _ parallelChords ∉ primitivePart k n := by
  intro h
  rw [primitivePart_eq_primitiveFiltration] at h
  have h0 := vertexFree_eq_zero_of_mem_primitiveFiltration k (m := 4) (by norm_num) n (n + 1) h
  rw [vertexFree_of, if_pos ⟨rfl, rfl⟩] at h0
  exact one_ne_zero h0

/-! ### The filtration -/

/-- The term `P_n^j` of the leg filtration, seen in the space of closed diagrams, is the term
`Jacobi.primitiveFiltration k n j` of the filtration of the space of closed diagrams. -/
theorem map_subtype_legFiltration (k : Type*) [CommRing k] (n j : ℕ) :
    (legFiltration k n j).map (primitivePart k n).subtype = primitiveFiltration k n j := by
  change ((primitiveFiltration k n j).comap (primitivePart k n).subtype).map _ = _
  rw [Submodule.map_comap_subtype, inf_eq_right]
  exact primitiveFiltration_le_primitivePart k n j

/-- The term `P_n^j` is the subspace of `P_n` spanned by the classes of the connected closed
diagrams of degree `n` with at most `j` legs. -/
theorem legFiltration_eq_span (k : Type*) [CommRing k] (n j : ℕ) :
    legFiltration k n j = Submodule.span k {x : primitivePart k n | ∃ D : TangleDiagram Unit,
      D.graph.Connected ∧ D.degree = n ∧ D.numLegs () ≤ j ∧ (x : ClosedSpace k) = of k _ D} := by
  refine Submodule.map_injective_of_injective (primitivePart k n).injective_subtype ?_
  rw [map_subtype_legFiltration, Submodule.map_span]
  refine congrArg (Submodule.span k) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨D, hc, hd, hl, rfl⟩
    exact ⟨⟨of k _ D, Submodule.subset_span ⟨D, hc, hd, rfl⟩⟩, ⟨D, hc, hd, hl, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨D, hc, hd, hl, hx⟩, rfl⟩
    exact ⟨D, hc, hd, hl, hx⟩

/-- The class of a connected closed diagram of degree `n` with at most `j` legs lies in
`P_n^j`. -/
theorem of_mem_legFiltration (k : Type*) [CommRing k] (D : TangleDiagram Unit)
    (h : D.graph.Connected) {j : ℕ} (hj : D.numLegs () ≤ j) :
    (⟨of k _ D, of_mem_primitivePart k D h⟩ : primitivePart k D.degree)
      ∈ legFiltration k D.degree j :=
  Submodule.subset_span (s := {x | ∃ D' : TangleDiagram Unit,
    D'.graph.Connected ∧ D'.degree = D.degree ∧ D'.numLegs () ≤ j ∧ x = of k _ D'})
    ⟨D, h, rfl, hj, rfl⟩

/-- The filtration is exhausted at `n + 1` legs: `P_n^j = P_n` for all `j ≥ n + 1`. -/
theorem legFiltration_eq_top (k : Type*) [CommRing k] (n : ℕ) {j : ℕ} (h : n + 1 ≤ j) :
    legFiltration k n j = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : (x : ClosedSpace k) ∈ primitiveFiltration k n (n + 1) :=
    primitivePart_eq_primitiveFiltration k n ▸ x.2
  exact primitiveFiltration_mono k n h hx

/-- The filtration starts with zero: a closed diagram with one leg has class zero by the STU
relation, so `P_n^1 = 0`. -/
theorem legFiltration_one (k : Type*) [CommRing k] (n : ℕ) : legFiltration k n 1 = ⊥ := by
  rw [legFiltration_eq_span]
  refine Submodule.span_eq_bot.mpr ?_
  rintro x ⟨D, hc, -, hl, hx⟩
  refine Subtype.ext (hx.trans ?_)
  rcases Nat.lt_or_ge (D.numLegs ()) 1 with h0 | h1
  · exfalso
    have hL : IsEmpty D.L :=
      Fintype.card_eq_zero_iff.mp (by rw [card_legs_eq_numLegs]; omega)
    obtain ⟨a⟩ := hc.1
    rcases a with v | l
    · obtain ⟨l, -⟩ := D.linked_leg v
      exact hL.false l
    · exact hL.false l
  · exact of_eq_zero_of_numLegs_eq_one D (le_antisymm hl h1)

/-- No connected diagram is without legs: `P_n^0 = 0`. -/
theorem legFiltration_zero (k : Type*) [CommRing k] (n : ℕ) : legFiltration k n 0 = ⊥ :=
  le_bot_iff.mp ((legFiltration k n).monotone zero_le_one |>.trans (legFiltration_one k n).le)

/-- In degree one the filtration is `0 = P_1^1 ⊂ P_1^2 = P_1`: the only step is strict. -/
theorem legFiltration_one_lt_two (k : Type*) [CommRing k] [Nontrivial k] :
    legFiltration k 1 1 < legFiltration k 1 2 := by
  rw [legFiltration_one, bot_lt_iff_ne_bot]
  intro h
  have hs : (⟨of k _ strut, of_mem_primitivePart k strut strut_connected⟩ : primitivePart k 1)
      ∈ legFiltration k 1 2 := of_mem_legFiltration k strut strut_connected le_rfl
  rw [h, Submodule.mem_bot] at hs
  exact of_ne_zero_of_card_eq_zero k _ strut rfl (congrArg Subtype.val hs)

/-- The number of legs is not a grading of `P_2`: the tripod on the Wilson loop has three legs,
and by the STU relation its class is half the class of the wheel with two spokes, which has two
legs; so it lies in `P_2^2`. -/
theorem of_tripod_mem_legFiltration (k : Type*) [CommRing k] [Invertible (2 : k)] :
    of k (fun _ : Unit => SiteKind.circle) tripod
      ∈ (legFiltration k 2 2).map (primitivePart k 2).subtype := by
  rw [map_subtype_legFiltration]
  have h1 : of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) ∈ primitiveFiltration k 2 2 :=
    closedWheel_mem_primitiveFiltration k 1
  have h2 : of k (fun _ : Unit => SiteKind.circle) tripod
      = (⅟ (2 : k)) • of k (fun _ : Unit => SiteKind.circle) (wheelDiagram 2) := by
    rw [of_wheelDiagram_two, ← of_tripod_eq_sub, two_nsmul, ← two_smul k, smul_smul,
      invOf_mul_self, one_smul]
  exact h2 ▸ Submodule.smul_mem _ _ h1

/-- In degree two the term `P_2^2` is not zero, while `P_2^1 = 0`. -/
theorem legFiltration_two_two_ne_bot : legFiltration ℚ 2 2 ≠ ⊥ := by
  intro h
  have h1 : of ℚ (fun _ : Unit => SiteKind.circle) (wheelDiagram 2)
      ∈ (legFiltration ℚ 2 2).map (primitivePart ℚ 2).subtype := by
    rw [map_subtype_legFiltration]
    exact closedWheel_mem_primitiveFiltration ℚ 1
  rw [h, Submodule.map_bot, Submodule.mem_bot, of_wheelDiagram_two, two_nsmul,
    ← two_smul ℚ, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ h1

end Jacobi.LegFiltrationSanity
