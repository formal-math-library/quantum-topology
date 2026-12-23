/-
The link diagram with a crossing in place of every wide edge of a closed graph without arcs.
-/
import Canon.Lemmas.Diagram.Raw.Checkerboard
import Canon.Lemmas.KhovanovRozansky.VertexBridge

/-!
# The link diagram of a closed graph without arcs

In a closed marked graph without arcs every mark lies at the end of one wide edge and at the start
of one.  So the wide edges, each replaced by a crossing, form the code of an oriented link diagram
whose arcs are the marks.  The faces and the connected pieces of this code are those of the graph,
hence the code is planar when the graph is.

## Main definitions and results

* `Checks.KhovanovRozansky.diagram`, `Checks.KhovanovRozansky.orientation`: the oriented link
  diagram of a closed graph without arcs.
* `Checks.KhovanovRozansky.exists_equiv_vertexMarks`: the marks of the graph are the marks of the
  diagram, one on every arc.
-/

open CombinatorialMapB KhovanovRozansky

namespace Checks.KhovanovRozansky

variable {M : Type} (Γ : ClosedGraph M)

/-- The mark on the thin edge at an end of a strand, when every wide edge of a closed graph is
replaced by a crossing: the ends `0` and `1` are those of the edges that leave the wide edge on
the right and on the left, and the ends `2` and `3` those of the edges that enter it on the left
and on the right. -/
def endMark (d : Fin Γ.wide.length × ZMod 4) : M :=
  Γ.wide.get d.1 ((![1, 0, 3, 2] : Fin 4 → Fin 4) d.2)

/-- Whether a strand leaves its crossing at an end. -/
def endOut (i : ZMod 4) : Bool := decide (i = 0 ∨ i = 1)

variable {Γ}

/-- In a closed graph without arcs every mark lies at two ends, one at which a strand leaves and
one at which a strand arrives. -/
theorem bijective_endMark_endOut (h : Γ.arcs = []) :
    Function.Bijective fun d : Fin Γ.wide.length × ZMod 4 => (endMark Γ d, endOut d.2) := by
  have := Γ.finite
  refine Function.Surjective.bijective_of_nat_card_le ?_ ?_
  · rintro ⟨m, b⟩
    cases b
    · have hm := Γ.mem_tailMarks m
      rw [h, tailMarks, List.map_nil, List.append_nil, List.mem_flatMap] at hm
      obtain ⟨t, ht, hm⟩ := hm
      obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨(c, 2), rfl⟩
      · exact ⟨(c, 3), rfl⟩
    · have hm := Γ.mem_headMarks m
      rw [h, headMarks, List.map_nil, List.append_nil, List.mem_flatMap] at hm
      obtain ⟨t, ht, hm⟩ := hm
      obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨(c, 1), rfl⟩
      · exact ⟨(c, 0), rfl⟩
  · have hM := Γ.natCard_eq_two_mul_add
    rw [h, List.length_nil, add_zero] at hM
    rw [Nat.card_prod, Nat.card_prod, hM, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, ZMod.card, Fintype.card_bool]
    omega

/-- The code of the diagram with a crossing in place of every wide edge of a closed graph without
arcs, before its planarity is shown. -/
noncomputable def rawDiagram (h : Γ.arcs = []) : Diagram.RawPD where
  numCrossings := Γ.wide.length
  edge d := (Equiv.ofBijective _ (bijective_endMark_endOut h)).symm (endMark Γ d, !endOut d.2)
  edge_edge d := by
    have e := (Equiv.ofBijective _ (bijective_endMark_endOut h)).apply_symm_apply
      (endMark Γ d, !endOut d.2)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₁, e₂, Bool.not_not]
    exact (Equiv.ofBijective _ (bijective_endMark_endOut h)).symm_apply_apply d
  edge_ne d e := by
    have e' := (Equiv.ofBijective _ (bijective_endMark_endOut h)).apply_symm_apply
      (endMark Γ d, !endOut d.2)
    rw [e] at e'
    exact Bool.not_ne_self _ (Prod.mk.inj e').2.symm
  isOver d := decide (d.2 = 0 ∨ d.2 = 2)
  isOver_rot _ i :=
    (by decide : ∀ i : ZMod 4, decide (i + 1 = 0 ∨ i + 1 = 2) = !decide (i = 0 ∨ i = 2)) i
  loops := Γ.loops

/-- The two ends of an arc of the diagram carry one mark, and a strand leaves its crossing at one
of them. -/
theorem endMark_edge (h : Γ.arcs = []) (d : Fin Γ.wide.length × ZMod 4) :
    endMark Γ ((rawDiagram h).edge d) = endMark Γ d ∧
      endOut ((rawDiagram h).edge d).2 = !endOut d.2 :=
  Prod.mk.inj ((Equiv.ofBijective _ (bijective_endMark_endOut h)).apply_symm_apply
    (endMark Γ d, !endOut d.2))

/-- Two ends that carry one mark are equal or are joined by an arc of the diagram. -/
theorem eq_or_eq_edge_of_endMark_eq (h : Γ.arcs = []) {d d' : Fin Γ.wide.length × ZMod 4}
    (e : endMark Γ d = endMark Γ d') : d' = d ∨ d' = (rawDiagram h).edge d := by
  have hb := (bijective_endMark_endOut h).1
  by_cases ho : endOut d.2 = endOut d'.2
  · exact Or.inl (hb (Prod.ext e.symm ho.symm))
  · refine Or.inr (hb (Prod.ext (e.symm.trans (endMark_edge h d).1.symm) ?_))
    exact (Bool.eq_not_of_ne (Ne.symm ho)).trans (endMark_edge h d).2.symm

/-- The sides of the marks at an end of a strand and at the next end counterclockwise, between
which a face lies, are next to each other along a face of the graph. -/
theorem alongFace_endMark_succ (c : Fin Γ.wide.length) (i : ZMod 4) :
    AlongFace Γ.wide Γ.arcs (endMark Γ (c, i), endOut i) (endMark Γ (c, i + 1), !endOut (i + 1)) ∨
      AlongFace Γ.wide Γ.arcs (endMark Γ (c, i + 1), !endOut (i + 1))
        (endMark Γ (c, i), endOut i) := by
  have ht : Γ.wide.get c ∈ Γ.wide := List.get_mem _ c
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨_, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  · exact Or.inr (Or.inr ⟨_, ht, Or.inl ⟨rfl, rfl⟩⟩)
  · exact Or.inl (Or.inr ⟨_, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
  · exact Or.inl (Or.inr ⟨_, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

/-- Two sides of marks that are next to each other along a face of the graph are those at an end
of a strand and at the next end counterclockwise. -/
theorem exists_endMark_of_alongFace (h : Γ.arcs = []) {a b : M × Bool}
    (hab : AlongFace Γ.wide Γ.arcs a b) : ∃ (c : Fin Γ.wide.length) (i : ZMod 4),
      (a = (endMark Γ (c, i), endOut i) ∧ b = (endMark Γ (c, i + 1), !endOut (i + 1))) ∨
      (a = (endMark Γ (c, i + 1), !endOut (i + 1)) ∧ b = (endMark Γ (c, i), endOut i)) := by
  rcases hab with ⟨-, hab⟩ | ⟨t, ht, hab⟩
  · rw [h] at hab
    exact absurd hab List.not_mem_nil
  · obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ht
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨c, 1, Or.inr ⟨rfl, rfl⟩⟩, ⟨c, 3, Or.inl ⟨rfl, rfl⟩⟩, ⟨c, 0, Or.inr ⟨rfl, rfl⟩⟩,
      ⟨c, 2, Or.inl ⟨rfl, rfl⟩⟩]

/-- The faces of the graph are those of the diagram. -/
theorem natCard_quot_alongFace_eq_numFaces (h : Γ.arcs = []) :
    Nat.card (Quot (AlongFace Γ.wide Γ.arcs)) = (rawDiagram h).numFaces := by
  classical
  have hb := bijective_endMark_endOut h
  let R := rawDiagram h
  let ψ : R.Dart ⊕ Empty → M × Bool := Sum.elim (fun d => (endMark Γ d, !endOut d.2)) Empty.elim
  have hψ : ∀ e : R.Dart, ψ (Sum.inl (R.edge e)) = (endMark Γ e, endOut e.2) := fun e =>
    Prod.ext (endMark_edge h e).1 ((congrArg (!·) (endMark_edge h e).2).trans (Bool.not_not _))
  have horb : ∀ e : R.Dart, MulAction.orbitRel
      (Subgroup.closure ({R.rotPerm * R.edgePerm} : Set (Equiv.Perm R.Dart))) R.Dart
      (e.1, e.2 + 1) (R.edge e) := fun e => by
    have h' := orbitRel_closure_of_mem (S := {R.rotPerm * R.edgePerm}) (Set.mem_singleton _)
      (R.edge e)
    rwa [Equiv.Perm.mul_apply, show R.edgePerm (R.edge e) = e from R.edge_edge e] at h'
  have key := natCard_quot_eq_numOrbits_add ({R.rotPerm * R.edgePerm})
    (AlongFace Γ.wide Γ.arcs) ψ ?_ ?_ ?_ ?_
  · rw [key, Diagram.RawPD.numFaces, Diagram.RawPD.numCycles_eq_numOrbits, Nat.card_eq_zero.2
      (Or.inl inferInstance), add_zero]
  · rintro ⟨m, b⟩
    obtain ⟨d, hd⟩ := hb.2 (m, b)
    exact ⟨Sum.inl (R.edge d), (hψ d).trans hd⟩
  · rintro (d | d) (d' | d') e
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Or.inl (congrArg Sum.inl (hb.1 (Prod.ext e₁ (Bool.not_inj e₂))))
    · exact d'.elim
    · exact d.elim
    · exact d.elim
  · rintro g rfl x
    obtain ⟨⟨c, i⟩, rfl⟩ : ∃ e, x = R.edge e := ⟨R.edge x, (R.edge_edge x).symm⟩
    rw [hψ, Equiv.Perm.mul_apply, show R.edgePerm (R.edge (c, i)) = (c, i) from R.edge_edge _]
    rcases alongFace_endMark_succ c i with e | e
    · exact Relation.EqvGen.rel _ _ e
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ e)
  · intro a b hab
    obtain ⟨c, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_endMark_of_alongFace h hab
    · exact Or.inr ⟨R.edge (c, i), (c, i + 1), (hψ _).symm, rfl, Setoid.symm' _ (horb (c, i))⟩
    · exact Or.inr ⟨(c, i + 1), R.edge (c, i), rfl, (hψ _).symm, horb (c, i)⟩

/-- The connected pieces of the graph that carry marks are those of the diagram. -/
theorem natCard_quot_onPiece_eq_numPieces (h : Γ.arcs = []) :
    Nat.card (Quot (OnPiece Γ.wide Γ.arcs)) = (rawDiagram h).numPieces := by
  classical
  have hb := bijective_endMark_endOut h
  let R := rawDiagram h
  let ψ : R.Dart ⊕ Empty → M := Sum.elim (endMark Γ) Empty.elim
  have hρ : R.rotPerm ∈ ({R.rotPerm, R.edgePerm} : Set (Equiv.Perm R.Dart)) :=
    Set.mem_insert _ _
  have hα : R.edgePerm ∈ ({R.rotPerm, R.edgePerm} : Set (Equiv.Perm R.Dart)) :=
    Set.mem_insert_of_mem _ rfl
  have key := natCard_quot_eq_numOrbits_add ({R.rotPerm, R.edgePerm})
    (OnPiece Γ.wide Γ.arcs) ψ ?_ ?_ ?_ ?_
  · rw [key, Diagram.RawPD.numOrbits_rotPerm_edgePerm, Nat.card_eq_zero.2
      (Or.inl inferInstance), add_zero]
  · intro m
    obtain ⟨d, hd⟩ := hb.2 (m, true)
    exact ⟨Sum.inl d, congrArg Prod.fst hd⟩
  · rintro (d | d) (d' | d') e
    · rcases eq_or_eq_edge_of_endMark_eq h e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨d, _, rfl, rfl, Setoid.symm' _ (orbitRel_closure_of_mem hα d)⟩
    · exact d'.elim
    · exact d.elim
    · exact d.elim
  · rintro g (rfl | rfl) ⟨c, i⟩
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨_, List.get_mem _ c, _, _, rfl, rfl⟩)
    · rw [show ψ (Sum.inl (R.edgePerm (c, i))) = ψ (Sum.inl (c, i)) from (endMark_edge h _).1]
      exact Relation.EqvGen.refl _
  · rintro a b (hab | ⟨t, ht, k, k', rfl, rfl⟩)
    · rw [h] at hab
      exact absurd hab List.not_mem_nil
    · obtain ⟨c, rfl⟩ := List.mem_iff_get.1 ht
      have hk : ∀ k : Fin 4, ∃ i : ZMod 4, Γ.wide.get c k = endMark Γ (c, i) := fun k => by
        fin_cases k
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      obtain ⟨i, hi⟩ := hk k
      obtain ⟨i', hi'⟩ := hk k'
      refine Or.inr ⟨(c, i), (c, i'), hi, hi', Setoid.symm' _ ?_⟩
      obtain ⟨n, hn⟩ := (R.sameCycle_rotPerm c i).symm.trans (R.sameCycle_rotPerm c i')
      rw [MulAction.orbitRel_apply]
      exact ⟨⟨R.rotPerm ^ n, zpow_mem (Subgroup.subset_closure hρ) n⟩, hn⟩

/-- The code of the diagram of a closed graph without arcs is planar. -/
theorem isPlanar_rawDiagram (h : Γ.arcs = []) : (rawDiagram h).IsPlanar := by
  have hΓ := Γ.isPlanar
  unfold IsPlanar at hΓ
  rwa [natCard_quot_alongFace_eq_numFaces h, natCard_quot_onPiece_eq_numPieces h] at hΓ

/-- The link diagram with a crossing in place of every wide edge of a closed graph without
arcs. -/
noncomputable def diagram (h : Γ.arcs = []) : Diagram.PD :=
  (rawDiagram h).toPD (isPlanar_rawDiagram h)

/-- The orientation of the diagram of a closed graph by the directions of its thin edges. -/
def orientation (h : Γ.arcs = []) : (diagram h).Orientation where
  out d := endOut d.2
  out_edge d := (endMark_edge h d).2
  out_opp d := (by decide : ∀ i : ZMod 4, endOut (i + 2) = !endOut i) d.2
  loopDir _ := true

/-- The marks of the graph are the marks of the diagram, one on every arc, and the four marks
around a wide edge are those next to its crossing. -/
theorem exists_equiv_vertexMarks (h : Γ.arcs = []) :
    ∃ φ : M ≃ (Marking.minimal (TangleB.PD.ofLinkCode (diagram h))).Mark
        (linkOrientation (diagram h) (orientation h)),
      ∀ c, vertexMarks (diagram h) (orientation h) c = φ ∘ Γ.wide.get c := by
  have hb := bijective_endMark_endOut h
  set D := diagram h
  set o := orientation h
  let f : D.Dart → (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o) :=
    fun d => (Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
      (Sum.inl d)
  have hf : ∀ d d' : D.Dart, f d = f d' ↔ endMark Γ d = endMark Γ d' := by
    intro d d'
    constructor
    · intro e
      have e' : D.mirror.edgeOf d = D.mirror.edgeOf d' :=
        (markEdge_nearMark D o d.1 d.2).symm.trans
          ((congrArg (markEdge D o) e).trans (markEdge_nearMark D o d'.1 d'.2))
      rcases Quotient.exact (Sum.inl.inj e') with rfl | rfl
      · rfl
      · exact (endMark_edge h d).1.symm
    · intro e
      rcases eq_or_eq_edge_of_endMark_eq h e with rfl | rfl
      · rfl
      · exact (nearMark_minimal_edge D o d).symm
  have hs : ∀ m, ∃ d : D.Dart, endMark Γ d = m := fun m => by
    obtain ⟨d, hd⟩ := hb.2 (m, true)
    exact ⟨d, congrArg Prod.fst hd⟩
  choose g hg using hs
  refine ⟨Equiv.ofBijective (fun m => f (g m)) ⟨fun m m' e => ?_, fun m => ?_⟩, fun c => ?_⟩
  · rw [← hg m, ← hg m']
    exact (hf _ _).1 e
  · obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m
    refine ⟨endMark Γ d, ((hf _ _).2 (hg _)).trans ?_⟩
    exact markEdge_injective D o ((markEdge_nearMark D o d.1 d.2).trans hd.symm)
  · have hd : ∀ d : D.Dart, f d = f (g (endMark Γ d)) := fun d => (hf _ _).2 (hg _).symm
    funext k
    fin_cases k
    exacts [hd (c, 1), hd (c, 0), hd (c, 3), hd (c, 2)]

end Checks.KhovanovRozansky
