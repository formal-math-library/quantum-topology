/-
Two vertex defects that no string joins.
-/
import Canon.Lemmas.AdditionalLemmas.WalkerWang.FirstEdge
import Canon.Lemmas.AdditionalLemmas.WalkerWang.LinkedGraph
import Canon.Lemmas.AdditionalLemmas.WalkerWang.LocalChange
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.FurtherTheorems.WalkerWang.BulkStrings
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimGroundState
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms

/-!
# Two vertex defects that no string joins

Two vertices are linked to the rest of the graph by one edge each. Near each of them an operator
makes a loop of Fibonacci anyons with a tail that ends at the vertex. Together they violate the
terms of these two vertices alone, and they commute with all terms elsewhere, as the string operator
of a path between the vertices may do. But they leave both links empty, while every string from one
vertex to the other fills the link at which it starts.

## Main definitions

* `AdditionalLemmas.WalkerWang.LinkedGraph.tadpole`: the operator near one of the two vertices.
* `AdditionalLemmas.WalkerWang.LinkedGraph.link`: a string from one vertex to the other.

## Main results

* `AdditionalLemmas.WalkerWang.LinkedGraph.vertexProj_tadpoles_ne_iff`,
  `AdditionalLemmas.WalkerWang.LinkedGraph.exists_config_of_tadpoles`,
  `AdditionalLemmas.WalkerWang.LinkedGraph.commute_tadpoles`: the two operators seem to make a pair of
  deconfined excitations at the ends of a string.
* `AdditionalLemmas.WalkerWang.LinkedGraph.tadpoles_apply_ne_smul_op`: no string does what they do.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherTheorems.WalkerWang
  FurtherNotions.BoundaryStrings FurtherNotions.WalkerWang

namespace AdditionalLemmas.WalkerWang.LinkedGraph

section General

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {c : (x : Fin 12 ⊕ Fin 8) → T.SiteBasis graph x}
  {Ω : EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) → T.SiteBasis graph x)}

/-- If the edges at which the two-cells start are empty, then all edges are. -/
theorem dartLabel_eq_one_of_start (hc : ∀ v, T.IsAdmissibleAt graph branching.1 c v)
    (h : ∀ p, T.dartLabel graph c (branching.1 (graph.edge (cells.start p).1)) = T.one)
    (e : Fin 12) :
    T.dartLabel graph c (branching.1 e) = T.one := by
  have step (d₁ d₂ d : Fin 24) (h₁ : graph.vert d₂ = graph.vert d₁) (hne : d₁ ≠ d₂)
      (hd : graph.vert d = graph.vert d₁)
      (e₁ : T.dartLabel graph c (branching.1 (graph.edge d₁)) = T.one)
      (e₂ : T.dartLabel graph c (branching.1 (graph.edge d₂)) = T.one) :
      T.dartLabel graph c (branching.1 (graph.edge d)) = T.one :=
    dartLabel_dir_eq_one_iff.2 (dartLabel_eq_one_of_isAdmissibleAt T branching cells.trivalent h₁
      hne (hc _) (dartLabel_dir_eq_one_iff.1 e₁) (dartLabel_dir_eq_one_iff.1 e₂) hd)
  have h₃ := h 0
  have h₄ := h 1
  have h₅ := h 2
  have h₁₀ := h 3
  have h₁₁ := h 4
  have h₂ := step 4 5 3 (by decide) (by decide) (by decide) h₃ h₄
  have h₁ := step 7 8 6 (by decide) (by decide) (by decide) h₄ h₃
  have h₀ := step 1 2 0 (by decide) (by decide) (by decide) h₁ h₂
  have h₆ := step 9 10 11 (by decide) (by decide) (by decide) h₀ h₅
  have h₇ := step 13 14 12 (by decide) (by decide) (by decide) h₆ h₅
  have h₉ := step 19 20 18 (by decide) (by decide) (by decide) h₁₀ h₁₁
  have h₈ := step 22 23 21 (by decide) (by decide) (by decide) h₁₁ h₁₀
  fin_cases e
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]

/-- A configuration of a state without violated vertices is admissible. -/
theorem isAdmissibleAt_of_apply_ne_zero (hΩ : ∀ v, T.vertexProj graph branching v Ω = Ω)
    (h : Ω c ≠ 0) (v : Fin 8) : T.IsAdmissibleAt graph branching.1 c v :=
  not_not.1 fun h' => StringPath.vertexProj_apply_ne h h' (hΩ v)

variable (B) in
/-- **All edges are empty with some amplitude** in a state that the terms of the model fix. -/
theorem exists_forall_dartLabel_eq_one (hv : ∀ v, T.vertexProj graph branching v Ω = Ω)
    (hp : ∀ p, cells.plaquetteOp T B branching p Ω = Ω) (h0 : Ω ≠ 0) :
    ∃ c, Ω c ≠ 0 ∧ ∀ e, T.dartLabel graph c (branching.1 e) = T.one := by
  have key (S : Finset (Fin 5)) :
      ∀ w : EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) → T.SiteBasis graph x),
      (∀ v, T.vertexProj graph branching v w = w) →
      (∀ p ∈ S, cells.plaquetteOp T B branching p w = w) → w ≠ 0 →
      ∃ c, w c ≠ 0 ∧ ∀ p ∈ S,
        T.dartLabel graph c (branching.1 (graph.edge (cells.start p).1)) = T.one := by
    induction S using Finset.induction_on with
    | empty =>
      intro w _ _ h0
      obtain ⟨c, hc⟩ := not_forall.1 fun h => h0 (PiLp.ext h)
      exact ⟨c, hc, by simp⟩
    | insert p S hpS ih =>
      intro w hv hp h0
      have hne : labelPart T branching (graph.edge (cells.start p).1) T.one w ≠ 0 := fun h => by
        have hn := norm_labelPart_sq_start B branching (L := cells) (p := p) (fun x hx h₁ h₂ => by
          obtain ⟨n, rfl⟩ := cells.mem_loop_iff_iterate.1 hx
          exact system.once p n 0 h₁ (system.start_mid p) h₂)
          (hp p (Finset.mem_insert_self _ _)) T.one
        rw [h, norm_zero, zero_pow two_ne_zero] at hn
        exact (mul_pos (div_pos (pow_pos (T.qdim_pos _) 2) (Finset.sum_pos
          (fun s _ => pow_pos (T.qdim_pos s) 2) ⟨T.one, Finset.mem_univ _⟩))
            (pow_pos (norm_pos_iff.2 h0) 2)).ne hn
      have hq q (hq : q ∈ S) : cells.plaquetteOp T B branching q
          (labelPart T branching (graph.edge (cells.start p).1) T.one w) =
            labelPart T branching (graph.edge (cells.start p).1) T.one w := by
        rw [plaquetteOp_labelPart B branching fun x hx _ he => hpS ?_,
          hp q (Finset.mem_insert_of_mem hq)]
        obtain rfl : q = p := eq_of_edge_eq_start hx he
        exact hq
      obtain ⟨c, hc, h⟩ := ih _ (fun v => by rw [vertexProj_labelPart, hv]) hq hne
      rw [labelPart_apply] at hc
      obtain ⟨h₁, h₂⟩ := ite_ne_right_iff.1 hc
      exact ⟨c, h₂, (Finset.forall_mem_insert _ _ _).2 ⟨h₁, h⟩⟩
  obtain ⟨c, hc, h⟩ := key Finset.univ Ω hv (fun p _ => hp p) h0
  exact ⟨c, hc, dartLabel_eq_one_of_start (isAdmissibleAt_of_apply_ne_zero hv hc)
    fun p => h p (Finset.mem_univ p)⟩

/-- **The two links are empty** in each configuration of a ground state. -/
theorem dartLabel_link_eq_one (hΩ : Ω ∈ cells.groundSpace T B branching) (h : Ω c ≠ 0) {e : Fin 12}
    (he : e = 0 ∨ e = 7) : T.dartLabel graph c (branching.1 e) = T.one := by
  have hp p : cells.plaquetteOp T B branching p
      (labelPart T branching e (T.dartLabel graph c (branching.1 e)) Ω) =
        labelPart T branching e (T.dartLabel graph c (branching.1 e)) Ω := by
    rw [plaquetteOp_labelPart B branching fun x hx _ hxe => ?_, plaquetteOp_of_mem_groundSpace hΩ]
    obtain ⟨h₁, h₂⟩ := edge_ne_of_mem_loop hx
    rcases he with rfl | rfl
    exacts [h₁ hxe, h₂ hxe]
  obtain ⟨c', hc', h'⟩ := exists_forall_dartLabel_eq_one B
    (fun v => by rw [vertexProj_labelPart, vertexProj_of_mem_groundSpace hΩ]) hp
    fun h0 => h (by simpa [labelPart_apply] using congrArg (fun w => w c) h0)
  rw [labelPart_apply] at hc'
  exact (ite_ne_right_iff.1 hc').1.symm.trans (h' e)

variable (T B) in
/-- The model has a ground state. -/
theorem exists_groundState : ∃ Ω ∈ cells.groundSpace T B branching, Ω ≠ 0 :=
  exists_groundState_ne_zero B system branching (l := [0, 1, 2, 3, 4]) (by decide) (by
    have key {p q : Fin 5} (h : p ≠ q) : ∀ x ∈ cells.loop q, x.2.1 = false →
        graph.edge x.1 ≠ graph.edge (cells.start p).1 := fun x hx _ he =>
      h (eq_of_edge_eq_start hx he).symm
    exact (by decide : List.Pairwise (· ≠ ·) [(0 : Fin 5), 1, 2, 3, 4]).imp key)

end General

set_option synthInstance.maxSize 2000 in
/-- One curve on the top sheet, which runs from the vertex `0` to the vertex `5` and back. -/
def line : PlaquetteCurves graph (Fin 1) where
  trivalent := by decide
  mid e top := bif top && decide (e = 0 ∨ e = 5 ∨ e = 7) then 2 else 0
  corner := fun _ => 0
  chord := ⟨pairingOfTable (fun d c top => (bif c || !top then d else
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 14, 13, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23] d, c))
      (by decide), pairingOfTable (fun d c top => (bif c || !top then d else
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 14, 13, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23] d, c))
      (by decide), by decide +kernel, by decide +kernel⟩
  start _ := ⟨9, false, true, ⟨0, by decide⟩⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide +kernel
  cover := cover_of_periodic _ _ 6 (by decide) (by decide +kernel) (by decide +kernel)

/-- A string from the vertex `0` to the vertex `5`. -/
def link : StringPath line where
  start := ⟨9, false, true, (0 : Fin 2)⟩
  inner := [⟨14, false, true, (0 : Fin 2)⟩]
  stop := ⟨15, false, true, (0 : Fin 2)⟩
  source := 0
  target := 5
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by decide +kernel
  once := by decide +kernel
  closed_or_open := by decide +kernel

/-- The sites near one of the two vertices: the edges of the two triangles there. -/
def near (right : Bool) : Finset (Fin 12 ⊕ Fin 8) :=
  bif right then {Sum.inl 8, Sum.inl 9, Sum.inl 10, Sum.inl 11} else
    {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4}

/-- The configuration of Fibonacci anyons with the labels `l` on the edges. -/
def config (l : Fin 12 → Bool) : (x : Fin 12 ⊕ Fin 8) → fibonacci.SiteBasis graph x
  | Sum.inl e => ⟨fun _ => l e, fun _ => rfl⟩
  | Sum.inr _ => none

/-- The operator that makes a loop with a tail near one of the two vertices. -/
noncomputable def tadpole (right : Bool) :
    EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) → fibonacci.SiteBasis graph x) →L[ℂ]
      EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) → fibonacci.SiteBasis graph x) :=
  changeAt (near right) (config fun _ => false)
    (config ![false, false, true, true, true, false, false, false, false, true, true, true])

variable {B : fibonacci.Braiding} {c : (x : Fin 12 ⊕ Fin 8) → fibonacci.SiteBasis graph x}
  {Ω : EuclideanSpace ℂ ((x : Fin 12 ⊕ Fin 8) → fibonacci.SiteBasis graph x)}

/-- Fibonacci anyons may meet at a vertex if the number of labels `τ` there is not one. -/
theorem isAdmissibleAt_of_ne_one {v : Fin 8} (h : ∀ r, graph.vert r = v →
    (fibonacci.dartLabel graph c r).toNat + (fibonacci.dartLabel graph c (graph.rot r)).toNat +
      (fibonacci.dartLabel graph c (graph.rot (graph.rot r))).toNat ≠ 1) :
    fibonacci.IsAdmissibleAt graph branching.1 c v := by
  intro r hr _
  have hN : Anyon.fibN (fibonacci.stateLabels graph branching.1 c r).1
      (fibonacci.stateLabels graph branching.1 c r).2.1
      (fibonacci.stateLabels graph branching.1 c r).2.2 := by
    have h := h r hr
    rw [fibN_iff_toNat]
    unfold stateLabels
    split_ifs <;> simp only [dual_fibonacci] <;> omega
  refine ⟨⟨_, _, _, ⟨hN⟩⟩, rfl, ?_⟩
  have hv (o : Option {x : Σ a b c, fibonacci.V a b c //
      1 < Fintype.card (fibonacci.V x.1 x.2.1 x.2.2.1)}) : o = none := by
    obtain _ | ⟨x, hx⟩ := o
    exacts [rfl, absurd hx (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2 inferInstance))]
  rw [hv (c (Sum.inr (graph.vert r)))]
  exact Fintype.card_eq_one_iff.2 ⟨⟨hN⟩, fun _ => Subsingleton.elim _ _⟩

/-- The sites near one vertex are away from the others, except for those of the two triangles. -/
theorem isAwayFrom_near (right : Bool) {v : Fin 8}
    (hv : ∀ d, graph.vert d = v → Sum.inl (graph.edge d) ∉ near right) :
    IsAwayFrom graph (near right) v :=
  ⟨by cases right <;> simp [near], hv⟩

/-- The operator commutes with the terms of all vertices but the one at which the tail ends. -/
theorem commute_tadpole_vertexProj (right : Bool) {v : Fin 8} (hv : v ≠ bif right then 5 else 0) :
    Commute (tadpole right) (fibonacci.vertexProj graph branching v) := by
  refine commute_changeAt_vertexProj fun c hc => ?_
  by_cases h : ∀ d, graph.vert d = v → Sum.inl (graph.edge d) ∉ near right
  · exact isAdmissibleAt_piecewise_iff cells.trivalent (isAwayFrom_near right h)
  have hnear : ∀ d, graph.vert d = v → Sum.inl (graph.edge d) ∈ near right := by
    clear hc
    revert right v
    decide
  have hrot d : graph.vert (graph.rot d) = graph.vert d := graph.vert_rot_apply d
  refine iff_of_true (isAdmissibleAt_of_ne_one fun r hr => ?_)
    (isAdmissibleAt_of_ne_one fun r hr => ?_)
  · have key d (hd : graph.vert d = v) : fibonacci.dartLabel graph
        ((near right).piecewise (config fun _ => false) c) d = false := by
      rw [dartLabel, Finset.piecewise_eq_of_mem _ _ _ (hnear d hd)]
      rfl
    rw [key r hr, key _ ((hrot r).trans hr), key _ ((hrot _).trans ((hrot r).trans hr))]
    decide
  · have key d (hd : graph.vert d = v) : fibonacci.dartLabel graph c d =
        ![false, false, true, true, true, false, false, false, false, true, true, true]
          (graph.edge d) := by
      rw [dartLabel, hc _ (hnear d hd)]
      rfl
    rw [key r hr, key _ ((hrot r).trans hr), key _ ((hrot _).trans ((hrot r).trans hr))]
    clear key hc hrot
    revert right v r
    decide

/-- It commutes with the terms of the two-cells that do not pass this vertex. -/
theorem commute_tadpole_plaquetteOp (right : Bool) {p : Fin 5}
    (hp : (bif right then 5 else 0) ∉ cells.plaquetteVertices p) :
    Commute (tadpole right) (cells.plaquetteOp fibonacci B branching p) := by
  refine commute_changeAt_plaquetteOp fun v hv => isAwayFrom_near right fun d hd => ?_
  rw [mem_plaquetteVertices_iff] at hp hv
  revert right p v d
  decide

/-- The two operators together act at the edges of the four triangles. -/
theorem tadpole_mul_tadpole : tadpole false * tadpole true =
    changeAt (near false ∪ near true) (config fun _ => false)
      (config ![false, false, true, true, true, false, false, false, false, true, true, true]) :=
  changeAt_mul_changeAt (by decide)

/-- The labels in the state that the two operators make of a ground state: two loops with tails, and
nothing on the two links. -/
theorem dartLabel_of_tadpoles (hΩ : Ω ∈ cells.groundSpace fibonacci B branching)
    (h : (tadpole false * tadpole true) Ω c ≠ 0) {d : Fin 24}
    (hd : graph.edge d ≠ 5 ∧ graph.edge d ≠ 6) : fibonacci.dartLabel graph c d =
      ![false, false, true, true, true, false, false, false, false, true, true, true]
        (graph.edge d) := by
  rw [tadpole_mul_tadpole, changeAt_apply] at h
  obtain ⟨h₁, h₂⟩ := ite_ne_right_iff.1 h
  by_cases hn : Sum.inl (graph.edge d) ∈ near false ∪ near true
  · rw [dartLabel, h₁ _ hn]
    rfl
  · have he : graph.edge d = 0 ∨ graph.edge d = 7 := by
      clear h h₁ h₂
      revert d
      decide
    have := dartLabel_dir_eq_one_iff.1 (dartLabel_link_eq_one hΩ h₂ he)
    rw [dartLabel_piecewise hn] at this
    rw [this]
    obtain he | he := he <;> rw [he] <;> rfl

/-- The tail of a loop ends at the vertex `0`, and another one at the vertex `5`. -/
theorem exists_config_of_tadpoles (hΩ : Ω ∈ cells.groundSpace fibonacci B branching)
    (h : (tadpole false * tadpole true) Ω c ≠ 0) {v : Fin 8} (hv : v = 0 ∨ v = 5) :
    ¬ fibonacci.IsAdmissibleAt graph branching.1 c v ∧
      ∃ d c₀, graph.vert d = v ∧ graph.vert (graph.flip d) ≠ v ∧
        fibonacci.IsAdmissibleAt graph branching.1 c₀ v ∧
          (∀ x, x ≠ Sum.inl (graph.edge d) → c x = c₀ x) ∧
            Nonempty (fibonacci.V true (fibonacci.dartLabel graph c₀ d)
              (fibonacci.dartLabel graph c d)) := by
  have key {d : Fin 24} (hd : graph.edge d ≠ 5 ∧ graph.edge d ≠ 6) := dartLabel_of_tadpoles hΩ h hd
  obtain ⟨d, hd, hd', hd₁, hd₂⟩ : ∃ d, graph.vert d = v ∧ graph.vert (graph.flip d) ≠ v ∧
      (graph.edge d = 2 ∨ graph.edge d = 9) ∧
        ∀ d', graph.vert d' = v → d' ≠ d → graph.edge d' = 0 ∨ graph.edge d' = 1 ∨
          graph.edge d' = 7 ∨ graph.edge d' = 8 := by
    clear key h
    revert v
    decide
  have hl : fibonacci.dartLabel graph c d = true := by
    obtain hd₁ | hd₁ := hd₁ <;> rw [key (by rw [hd₁]; decide), hd₁] <;> rfl
  have hl' d' (h : graph.vert d' = v) (hne : d' ≠ d) : fibonacci.dartLabel graph c d' = false := by
    obtain h | h | h | h := hd₂ d' h hne <;> rw [key (by rw [h]; decide), h] <;> rfl
  have h₀ d' (h : graph.vert d' = v) : fibonacci.dartLabel graph
      (Function.update c (Sum.inl (graph.edge d)) (config (fun _ => false) _)) d' = false := by
    by_cases hne : d' = d
    · subst hne
      rw [dartLabel, Function.update_self]
      rfl
    · rw [dartLabel, Function.update_of_ne fun he => ?_]
      · exact hl' d' h hne
      · obtain he | he := (graph.edge_eq_iff _ _).1 (Sum.inl_injective he)
        exacts [hne he.symm, hd' (by rw [he, graph.flip_flip, h])]
  refine ⟨fun hc => ?_, d, Function.update c (Sum.inl (graph.edge d)) (config (fun _ => false) _),
    hd, hd', isAdmissibleAt_of_ne_one fun r hr => ?_,
    fun x hx => (Function.update_of_ne hx _ _).symm, ?_⟩
  · subst hd
    have h := dartLabel_eq_one_of_forall cells.trivalent hc fun d' h hne =>
      dartLabel_dir_eq_one_iff.2 (hl' d' h hne)
    exact Bool.noConfusion (hl.symm.trans (dartLabel_dir_eq_one_iff.1 h))
  · have hr₁ := (graph.vert_rot_apply r).trans hr
    rw [h₀ r hr, h₀ _ hr₁, h₀ _ ((graph.vert_rot_apply _).trans hr₁)]
    decide
  · rw [h₀ d hd, hl, nonempty_V_fibonacci_iff]
    decide

/-- The two operators commute with the terms of all other vertices and of all two-cells that pass
neither of the two vertices. -/
theorem commute_tadpoles : (∀ v, v ≠ 0 → v ≠ 5 →
      Commute (tadpole false * tadpole true) (fibonacci.vertexProj graph branching v)) ∧
    ∀ p, 0 ∉ cells.plaquetteVertices p → 5 ∉ cells.plaquetteVertices p →
      Commute (tadpole false * tadpole true) (cells.plaquetteOp fibonacci B branching p) :=
  ⟨fun _ h h' => (commute_tadpole_vertexProj false h).mul_left (commute_tadpole_vertexProj true h'),
    fun _ h h' => (commute_tadpole_plaquetteOp false h).mul_left
      (commute_tadpole_plaquetteOp true h')⟩

/-- They do not kill a ground state. -/
theorem tadpoles_apply_ne_zero (hΩ : Ω ∈ cells.groundSpace fibonacci B branching) (h0 : Ω ≠ 0) :
    ∃ c, (tadpole false * tadpole true) Ω c ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_forall_dartLabel_eq_one B (vertexProj_of_mem_groundSpace hΩ)
    (plaquetteOp_of_mem_groundSpace hΩ) h0
  refine ⟨(near false ∪ near true).piecewise (config
    ![false, false, true, true, true, false, false, false, false, true, true, true]) c, ?_⟩
  rw [tadpole_mul_tadpole, changeAt_apply, if_pos fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx]
  convert hc using 2
  funext x
  by_cases hx : x ∈ near false ∪ near true
  · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
    obtain e | v := x
    · exact (apply_inl_eq_of_dartLabel_eq (b := branching) (h e)).symm
    · exact absurd hx (by revert v; decide)
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hx]

/-- **They make a pair of vertex defects**: in the state that they make of a ground state the terms
of the two vertices are violated and those of all others are not. -/
theorem vertexProj_tadpoles_ne_iff (hΩ : Ω ∈ cells.groundSpace fibonacci B branching) (h0 : Ω ≠ 0)
    (v : Fin 8) : fibonacci.vertexProj graph branching v ((tadpole false * tadpole true) Ω) ≠
      (tadpole false * tadpole true) Ω ↔ v = 0 ∨ v = 5 := by
  constructor
  · intro h
    by_contra! hv
    exact h (vertexProj_apply_eq_of_commute (commute_tadpoles (B := B).1 v hv.1 hv.2) hΩ)
  · intro hv
    obtain ⟨c, hc⟩ := tadpoles_apply_ne_zero hΩ h0
    exact StringPath.vertexProj_apply_ne hc (exists_config_of_tadpoles hΩ hc hv).1

/-- The path of a string between the two vertices starts with the link at its source. -/
theorem edge_start_eq {Q : Type*} {K : PlaquetteCurves graph Q} {C : StringPath K}
    (hC : C.stop ≠ C.start) (h : s(0, 5) = s(C.source, C.target)) :
    graph.edge C.start.1 = 0 ∨ graph.edge C.start.1 = 7 := by
  by_contra! he
  have hd := C.source_eq
  have key {U : Set (Fin 8)} := C.target_mem_of_start_mem hC (U := U)
  generalize C.start.1 = d at he hd key
  obtain ⟨hs, ht⟩ | ⟨ht, hs⟩ := Sym2.eq_iff.1 h <;> rw [← hs] at hd key <;> rw [← ht] at key
  · have := key (U := {1, 2}) (by decide) (by clear key; revert d; decide)
    revert this
    decide
  · have := key (U := {6, 7}) (by decide) (by clear key; revert d; decide)
    revert this
    decide

/-- **No string joins them**: whatever string is laid on a path from one vertex to the other, it
fills the link at which it starts, and the two operators leave this link empty. -/
theorem tadpoles_apply_ne_smul_op {Q : Type*} {K : PlaquetteCurves graph Q} (C : StringPath K)
    (hC : C.stop ≠ C.start) (h : s(0, 5) = s(C.source, C.target)) (s : Bool) (a : ℂ)
    (hΩ : Ω ∈ cells.groundSpace fibonacci B branching) (h0 : Ω ≠ 0) :
    (tadpole false * tadpole true) Ω ≠ a • C.op fibonacci B branching s Ω := by
  intro he
  obtain ⟨c, hc⟩ := tadpoles_apply_ne_zero hΩ h0
  have hop : C.op fibonacci B branching s Ω c ≠ 0 := fun h => hc (by
    rw [he, PiLp.smul_apply, h, smul_zero])
  obtain rfl | rfl := s.eq_false_or_eq_true.symm
  · -- the string with the unit label leaves its source as it is
    have hne : C.source ≠ C.target := fun he => by
      rw [he] at h
      revert h
      generalize C.target = v
      revert v
      decide
    obtain ⟨⟨d, c₀, -, -, h₀, hoff, ⟨ψ⟩⟩, -⟩ :=
      C.exists_config_of_op_apply_ne_zero hC hne (vertexProj_of_mem_groundSpace hΩ) hop
    refine (exists_config_of_tadpoles hΩ hc ?_).1
      ((eq_of_dartLabel_eq hoff (fibonacci.vacuum_left _ _ ψ).symm).symm ▸ h₀)
    obtain ⟨h, -⟩ | ⟨-, h⟩ := Sym2.eq_iff.1 h
    exacts [Or.inl h.symm, Or.inr h.symm]
  · have hstart := edge_start_eq hC h
    refine StringPath.dartLabel_start_ne_one hC (by decide) (fun c hc =>
      dartLabel_dir_eq_one_iff.1 (dartLabel_link_eq_one hΩ hc hstart)) hop
        ((dartLabel_of_tadpoles hΩ hc ?_).trans ?_)
    · obtain h | h := hstart <;> rw [h] <;> decide
    · obtain h | h := hstart <;> rw [h] <;> rfl

end AdditionalLemmas.WalkerWang.LinkedGraph
