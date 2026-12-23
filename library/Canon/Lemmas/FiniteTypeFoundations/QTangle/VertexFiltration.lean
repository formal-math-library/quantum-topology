/-
The filtration of diagrams on intervals by the number of vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.VertexPart
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.RingTheory.GradedCompletionFiltration

/-!
# The filtration by vertices

On intervals a diagram with `n` vertices is, modulo diagrams with more vertices, determined by
its graph and the places of its legs, by the theorem of Poincaré, Birkhoff and Witt.  So the
commutator of diagrams with at least `a` and `b` vertices has at least `a + b + 1` of them, and
the values of the lower central series of a group in series of chord diagrams climb this
filtration by one step for each commutator.

## Main definitions

* `FiniteTypeFoundations.vertexSpan`: the diagrams on intervals with at least `m` vertices.
* `FiniteTypeFoundations.chordVertexSpan`: the combinations of chord diagrams read into it.
* `FiniteTypeFoundations.chordVertexFilter`: the same in every degree of a series.

## Main results

* `FiniteTypeFoundations.of_stack_sub_of_stack_mem`: stacks commute up to one more vertex.
* `FiniteTypeFoundations.sub_one_mem_chordVertexFilter`: the lower central series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable (X : Type) [Fintype X] [DecidableEq X]

/-- The combinations of diagrams on the intervals `X` with at least `m` trivalent vertices. -/
def vertexSpan (m : ℕ) : Submodule ℚ (TangleSpace ℚ (skeletonKinds fun _ : X => false)) :=
  Submodule.span ℚ {x | ∃ D : TangleDiagram X, m ≤ Fintype.card D.V ∧ x = TangleSpace.of ℚ _ D}

omit [Fintype X] [DecidableEq X] in
/-- A skeleton of intervals has intervals only. -/
theorem skeletonKinds_false_interval (x : X) :
    skeletonKinds (fun _ : X => false) x = SiteKind.interval ∨
      skeletonKinds (fun _ : X => false) x = SiteKind.asterisk :=
  Or.inl rfl

variable {X}

omit [Fintype X] [DecidableEq X] in
theorem of_mem_vertexSpan {m : ℕ} {D : TangleDiagram X} (h : m ≤ Fintype.card D.V) :
    TangleSpace.of ℚ _ D ∈ vertexSpan X m :=
  Submodule.subset_span ⟨D, h, rfl⟩

omit [Fintype X] [DecidableEq X] in
theorem vertexSpan_anti {m n : ℕ} (h : m ≤ n) : vertexSpan X n ≤ vertexSpan X m :=
  Submodule.span_mono fun _ ⟨D, hD, e⟩ => ⟨D, h.trans hD, e⟩

omit [Fintype X] [DecidableEq X] in
theorem vertexSpan_zero : vertexSpan X 0 = ⊤ :=
  eq_top_iff.2 ((TangleSpace.span_range_of (k := ℚ)
    (κ := skeletonKinds fun _ : X => false)).ge.trans
    (Submodule.span_mono (by rintro _ ⟨D, rfl⟩; exact ⟨D, Nat.zero_le _, rfl⟩)))

/-- **Two stacks commute up to one more vertex.** -/
theorem of_stack_sub_of_stack_mem (D E : TangleDiagram X) :
    TangleSpace.of ℚ (skeletonKinds fun _ : X => false) (D.stack E) -
      TangleSpace.of ℚ _ (E.stack D) ∈
        vertexSpan X (Fintype.card D.V + Fintype.card E.V + 1) := by
  classical
  set n := Fintype.card D.V + Fintype.card E.V with hn
  let l := (Finset.univ : Finset X).toList
  let κ₀ : X → SiteKind := fun _ => SiteKind.asterisk
  let hl := Finset.nodup_toList (Finset.univ : Finset X)
  have hall : ∀ t : X, t ∈ l := fun t => Finset.mem_toList.2 (Finset.mem_univ t)
  let S := symmetrizationEquiv ℚ l κ₀ (skeletonKinds fun _ : X => false) hl
    (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (hall t) ht) (fun _ h => nomatch h)
  have hfuse : ∀ (A : TangleDiagram X) (p q : A.L) (hpq : p ≠ q),
      Fintype.card (A.fuse p q hpq).V = Fintype.card A.V + 1 := fun A p q hpq =>
    (Fintype.card_congr (Equiv.refl (Option A.V))).trans Fintype.card_option
  have key : ∀ A : TangleDiagram X, n ≤ Fintype.card A.V →
      S.symm (TangleSpace.of ℚ _ A) - TangleSpace.of ℚ κ₀ A ∈
        Submodule.span ℚ {x | ∃ B : TangleDiagram X, n + 1 ≤ Fintype.card B.V ∧
          x = TangleSpace.of ℚ κ₀ B} := fun A hA => by
    have h := symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := ℚ) (l := l) (κ := κ₀)
      (κ' := skeletonKinds fun _ : X => false) hl (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (hall t) ht) (fun _ h => nomatch h)
      (P := fun B => n ≤ Fintype.card B.V)
      (fun B s p q hpq hB _ _ _ => by have := hfuse B p q hpq; omega) hA
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨B, s, p, q, hpq, hB, -, -, -, rfl⟩
    exact Submodule.subset_span ⟨_, by have := hfuse B p q hpq; omega, rfl⟩
  have hDE : n ≤ Fintype.card (D.stack E).V :=
    (Fintype.card_sum (α := D.V) (β := E.V)).ge
  have hED : n ≤ Fintype.card (E.stack D).V :=
    le_of_eq ((Nat.add_comm _ _).trans (Fintype.card_sum (α := E.V) (β := D.V)).symm)
  have hcomm : TangleSpace.of ℚ κ₀ (D.stack E) = TangleSpace.of ℚ κ₀ (E.stack D) :=
    TangleSpace.of_iso ⟨Equiv.sumComm E.V D.V, Equiv.sumComm E.L D.L,
      Diagram.sum_comm E.graph D.graph, fun t => by
        show List.Perm _ _
        change List.Perm ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr)
          (((E.legs t).map Sum.inl ++ (D.legs t).map Sum.inr).map (Equiv.sumComm E.L D.L))
        rw [List.map_append, List.map_map, List.map_map]
        exact List.perm_append_comm⟩
  have h' := sub_mem (key _ hDE) (key _ hED)
  rw [hcomm, sub_sub_sub_cancel_right, ← map_sub] at h'
  have h'' := symmetrization_mem_span (l := l) (κ := κ₀)
    (κ' := skeletonKinds fun _ : X => false) hl (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (hall t) ht) (P := fun B => n + 1 ≤ Fintype.card B.V)
    (fun _ _ _ hB _ => hB) h'
  exact (congrArg (fun z => z ∈ vertexSpan X (n + 1)) (S.apply_symm_apply _)).mp h''

omit [Fintype X] [DecidableEq X] in
/-- Stacks have the vertices of both factors. -/
theorem stack_mem_vertexSpan {a b : ℕ}
    {x y : TangleSpace ℚ (skeletonKinds fun _ : X => false)}
    (hx : x ∈ vertexSpan X a) (hy : y ∈ vertexSpan X b) :
    TangleSpace.stack ℚ _ (skeletonKinds_false_interval X) x y ∈ vertexSpan X (a + b) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  | smul r u _ hu => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hu
  | mem u hu =>
    obtain ⟨D, hD, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
    | mem v hv =>
      obtain ⟨E, hE, rfl⟩ := hv
      rw [TangleSpace.stack_of_of]
      exact of_mem_vertexSpan ((Nat.add_le_add hD hE).trans
        (Fintype.card_sum (α := D.V) (β := E.V)).ge)

/-- Stacks of elements commute up to one more vertex. -/
theorem stack_sub_stack_mem_vertexSpan {a b : ℕ}
    {x y : TangleSpace ℚ (skeletonKinds fun _ : X => false)}
    (hx : x ∈ vertexSpan X a) (hy : y ∈ vertexSpan X b) :
    TangleSpace.stack ℚ _ (skeletonKinds_false_interval X) x y -
      TangleSpace.stack ℚ _ (skeletonKinds_false_interval X) y x ∈ vertexSpan X (a + b + 1) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [map_add, LinearMap.add_apply, add_sub_add_comm]
    exact add_mem hu hv
  | smul r u _ hu =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
    exact Submodule.smul_mem _ r hu
  | mem u hu =>
    obtain ⟨D, hD, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, LinearMap.add_apply, add_sub_add_comm]
      exact add_mem hu hv
    | smul r u _ hu =>
      simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
      exact Submodule.smul_mem _ r hu
    | mem v hv =>
      obtain ⟨E, hE, rfl⟩ := hv
      rw [TangleSpace.stack_of_of, TangleSpace.stack_of_of]
      exact vertexSpan_anti (by omega) (of_stack_sub_of_stack_mem D E)

/-- The vertex part below the number of vertices vanishes. -/
theorem keep_vertexCount_symm_eq_zero {m n : ℕ} (h : m < n)
    {x : TangleSpace ℚ (skeletonKinds fun _ : X => false)} (hx : x ∈ vertexSpan X n) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)
      (ofOpenSpace X (intervalEquiv.symm x)) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add u v _ _ hu hv => simp only [map_add, hu, hv, add_zero]
  | smul r u _ hu => simp only [map_smul, hu, smul_zero]
  | mem u hu =>
    obtain ⟨D, hD, rfl⟩ := hu
    rw [keep_vertexCount_intervalEquiv_symm_of m D (by omega), if_neg (by omega)]

/-! ## Chord diagrams -/

variable (X) in
/-- The combinations of chord diagrams that read as diagrams with at least `m` vertices. -/
def chordVertexSpan (m : ℕ) : Submodule ℚ (ChordAlgebra ℚ X) :=
  (vertexSpan X m).comap (chordsToJacobi ℚ fun _ => false)

omit [Fintype X] in
theorem chordVertexSpan_anti {m n : ℕ} (h : m ≤ n) :
    chordVertexSpan X n ≤ chordVertexSpan X m :=
  Submodule.comap_mono (vertexSpan_anti h)

omit [Fintype X] in
theorem mul_mem_chordVertexSpan {a b : ℕ} {x y : ChordAlgebra ℚ X}
    (hx : x ∈ chordVertexSpan X a) (hy : y ∈ chordVertexSpan X b) :
    x * y ∈ chordVertexSpan X (a + b) := by
  show chordsToJacobi ℚ (fun _ => false) (x * y) ∈ vertexSpan X (a + b)
  rw [chordsToJacobi_mul ℚ (skeletonKinds_false_interval X), Nat.add_comm]
  exact stack_mem_vertexSpan hy hx

theorem commutator_mem_chordVertexSpan {a b : ℕ} {x y : ChordAlgebra ℚ X}
    (hx : x ∈ chordVertexSpan X a) (hy : y ∈ chordVertexSpan X b) :
    x * y - y * x ∈ chordVertexSpan X (a + b + 1) := by
  show chordsToJacobi ℚ (fun _ => false) (x * y - y * x) ∈ vertexSpan X (a + b + 1)
  rw [map_sub, chordsToJacobi_mul ℚ (skeletonKinds_false_interval X),
    chordsToJacobi_mul ℚ (skeletonKinds_false_interval X), Nat.add_comm a b]
  exact stack_sub_stack_mem_vertexSpan hy hx

variable (X) in
/-- The series whose every degree reads as diagrams with at least `m` vertices. -/
def chordVertexFilter (m : ℕ) : Submodule ℚ (CompletedChordAlgebra ℚ X) :=
  ⨅ d, (chordVertexSpan X m).comap (GradedCompletion.component _ d)

omit [Fintype X] in
theorem mem_chordVertexFilter {m : ℕ} {x : CompletedChordAlgebra ℚ X} :
    x ∈ chordVertexFilter X m ↔
      ∀ d, GradedCompletion.component _ d x ∈ chordVertexSpan X m := by
  simp [chordVertexFilter]

omit [Fintype X] in
theorem mem_chordVertexFilter_zero (x : CompletedChordAlgebra ℚ X) :
    x ∈ chordVertexFilter X 0 :=
  mem_chordVertexFilter.2 fun _ => by
    simp [chordVertexSpan, vertexSpan_zero]

omit [Fintype X] in
theorem mul_mem_chordVertexFilter {a b : ℕ} {x y : CompletedChordAlgebra ℚ X}
    (hx : x ∈ chordVertexFilter X a) (hy : y ∈ chordVertexFilter X b) :
    x * y ∈ chordVertexFilter X (a + b) :=
  mem_chordVertexFilter.2 fun d => by
    rw [GradedCompletion.component_mul]
    exact Submodule.sum_mem _ fun p _ => mul_mem_chordVertexSpan
      (mem_chordVertexFilter.1 hx p.1) (mem_chordVertexFilter.1 hy p.2)

/-- Series commute up to one more vertex. -/
theorem commutator_mem_chordVertexFilter {a b : ℕ} {x y : CompletedChordAlgebra ℚ X}
    (hx : x ∈ chordVertexFilter X a) (hy : y ∈ chordVertexFilter X b) :
    x * y - y * x ∈ chordVertexFilter X (a + b + 1) :=
  mem_chordVertexFilter.2 fun d => by
    rw [map_sub, GradedCompletion.component_mul, GradedCompletion.component_mul,
      ← Finset.Nat.sum_antidiagonal_swap (n := d)
        (f := fun p => GradedCompletion.component _ p.1 y * GradedCompletion.component _ p.2 x),
      ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun p _ => commutator_mem_chordVertexSpan
      (mem_chordVertexFilter.1 hx p.1) (mem_chordVertexFilter.1 hy p.2)

/-- **The lower central series climbs the filtration by vertices.** -/
theorem sub_one_mem_chordVertexFilter {G : Type*} [Group G]
    (ρ : G →* (CompletedChordAlgebra ℚ X)ˣ) (k : ℕ) {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    (ρ g : CompletedChordAlgebra ℚ X) - 1 ∈ chordVertexFilter X k := by
  induction k generalizing g with
  | zero => exact mem_chordVertexFilter_zero _
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, -, rfl⟩ := hx
      have hinv : ∀ c : G, (ρ c : CompletedChordAlgebra ℚ X) *
          (ρ c⁻¹ : (CompletedChordAlgebra ℚ X)ˣ) = 1 := fun c => by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [commutatorElement_def, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
        Units.val_mul, GradedCompletion.commutator_sub_one_eq (hinv a) (hinv b)]
      have h := mul_mem_chordVertexFilter
        (commutator_mem_chordVertexFilter (ih ha) (mem_chordVertexFilter_zero
          ((ρ b : CompletedChordAlgebra ℚ X) - 1)))
        (mem_chordVertexFilter_zero
          ((ρ a⁻¹ : CompletedChordAlgebra ℚ X) * (ρ b⁻¹ : CompletedChordAlgebra ℚ X)))
      simpa using h
    | one =>
      rw [map_one, Units.val_one, sub_self]
      exact zero_mem _
    | mul x y _ _ hx hy =>
      rw [map_mul, Units.val_mul, show (ρ x : CompletedChordAlgebra ℚ X) * ρ y - 1 =
        ((ρ x : CompletedChordAlgebra ℚ X) - 1) * ρ y + ((ρ y : CompletedChordAlgebra ℚ X) - 1) by
          rw [sub_mul, one_mul, sub_add_sub_cancel]]
      refine add_mem ?_ hy
      simpa using mul_mem_chordVertexFilter hx (mem_chordVertexFilter_zero
        (ρ y : CompletedChordAlgebra ℚ X))
    | inv x _ hx =>
      have h : (ρ x⁻¹ : CompletedChordAlgebra ℚ X) - 1 =
          -((ρ x⁻¹ : CompletedChordAlgebra ℚ X) * (ρ x - 1)) := by
        rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
          neg_sub]
      rw [h]
      simpa using mul_mem_chordVertexFilter
        (mem_chordVertexFilter_zero (ρ x⁻¹ : CompletedChordAlgebra ℚ X)) hx

end FiniteTypeFoundations

end
