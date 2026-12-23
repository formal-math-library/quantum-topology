import Canon.Lemmas.KhovanovRozansky.BaseIndex
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingStrands

/-!
# Matchings of steps as matchings of dressed steps

A matching made by a step is the translation of a matching of the translated diagrams.  Seen
through the inverse relabellings of a dressed step that underlies an isotopy of the plane, a
birth, a death or a saddle, this matching is made by the step that is dressed.

## Main results

* `Canon.Bridge.KhovanovRozansky.exists_eq_discMatching`;
* `Canon.Bridge.KhovanovRozansky.hasDistinctBoundary_of_discMatching`;
* `Canon.Bridge.KhovanovRozansky.isMadeBy_dress_inverse`.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching cornerSlot relabelMark Mark
  pointMark)
open LinkHomology (DressedStep)
open _root_.KhovanovRozansky (linkOrientation outIndex DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A map with a partial inverse as a partial bijection. -/
def injectionPEquiv {A P : Type*} (i : A → P) (p : P → Option A)
    (h : ∀ r a, p r = some a ↔ r = i a) : A ≃. P :=
  ⟨fun a => some (i a), p, fun a r => (h r a).trans ⟨fun e => e ▸ rfl, fun e =>
    (Option.some.inj e).symm⟩⟩

/-- The partial equivalence of an injection relates each element to its image only. -/
theorem mem_injectionPEquiv {A P : Type*} {i : A → P} {p : P → Option A}
    {h : ∀ r a, p r = some a ↔ r = i a} {a : A} {r : P} :
    r ∈ injectionPEquiv i p h a ↔ i a = r :=
  Option.some_inj

/-- A matching between two injected sets, seen on the sets. -/
theorem mem_trans_injectionPEquiv {A P B Q : Type*} {i : A → P} {p : P → Option A}
    {hp : ∀ r a, p r = some a ↔ r = i a} {j : B → Q} {q : Q → Option B}
    {hq : ∀ r b, q r = some b ↔ r = j b} (f : P ≃. Q) {a : A} {b : B} :
    b ∈ ((injectionPEquiv i p hp).trans f).trans (injectionPEquiv j q hq).symm a ↔
      j b ∈ f (i a) := by
  simp only [PEquiv.mem_trans, PEquiv.mem_iff_mem, mem_injectionPEquiv]
  constructor
  · rintro ⟨r, ⟨r', rfl, h⟩, rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨_, rfl, h⟩, rfl⟩

/-- A matching of marked diagrams that match outside is the translation of a matching of the
translated diagrams. -/
theorem exists_eq_discMatching (L : DiscMatching X Y)
    (hm : ∀ l, 0 < L.marking.loopMarks l) (hm' : ∀ l, 0 < L.marking'.loopMarks l)
    (hout : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) :
    ∃ (m : _root_.KhovanovRozansky.LinkMarking X) (m' : _root_.KhovanovRozansky.LinkMarking Y)
      (σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings)
      (τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark)
      (α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length)
      (_ : ∀ k, 0 < (toLinkMarking X.2 m).circleMarks k)
      (_ : ∀ k, 0 < (toLinkMarking Y.2 m').circleMarks k) (_ : ∀ c c', c' ∈ σ c →
        (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c)
      (_ : ∀ c c', c' ∈ σ c → ∀ k : Fin 4, ∃ u u', u' ∈ τ u ∧
        (toLinkMarking X.2 m).slotVariable (c, k) = MvPolynomial.X u ∧
        (toLinkMarking Y.2 m').slotVariable (c', k) = MvPolynomial.X u')
      (_ : ∀ j j', j' ∈ α j → ∃ u u' v v', u' ∈ τ u ∧ v' ∈ τ v ∧
        (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X v) ∧
        (toLinkMarking Y.2 m').arcs.get j' = (MvPolynomial.X u', MvPolynomial.X v')),
      L = discMatching m m' σ τ α := by
  obtain ⟨m, m', P, M⟩ := L
  let τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark :=
    ((internalMarkEquiv X.2 m).toPEquiv.trans M).trans (internalMarkEquiv Y.2 m').symm.toPEquiv
  have hτ : ∀ u u', u' ∈ τ u ↔
      internalMarkEquiv Y.2 m' u' ∈ M (internalMarkEquiv X.2 m u) := by
    intro u u'
    constructor
    · intro h
      obtain ⟨y, hy, hy'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
      obtain ⟨x, hx, hxy⟩ := (PEquiv.mem_trans _ _ _ _).1 hy
      obtain rfl : internalMarkEquiv X.2 m u = x := Option.some.inj hx
      obtain rfl : (internalMarkEquiv Y.2 m').symm y = u' := Option.some.inj hy'
      rwa [Equiv.apply_symm_apply]
    · exact fun h => (PEquiv.mem_trans _ _ _ _).2 ⟨_, (PEquiv.mem_trans _ _ _ _).2 ⟨_, rfl, h⟩,
        congrArg some ((internalMarkEquiv Y.2 m').symm_apply_apply u')⟩
  have hcr : ∀ (Z : Σ P : Diagram.PD, P.Orientation) (μ : _root_.KhovanovRozansky.LinkMarking Z)
      (r : μ.Position) (c : Z.1.Crossing),
      Sum.elim some (fun _ => none) r = some c ↔ r = .inl c := fun Z μ r c => by
    rcases r with c' | r <;> simp
  have har : ∀ (Z : Σ P : Diagram.PD, P.Orientation) (μ : _root_.KhovanovRozansky.LinkMarking Z)
      (r : μ.Position) (j : Fin (toLinkMarking Z.2 μ).arcs.length),
      Sum.elim (fun _ => none) (Sum.elim (fun a => some (arcEquiv μ a)) fun _ => none) r = some j ↔
        r = .inr (.inl ((arcEquiv μ).symm j)) := fun Z μ r j => by
    rcases r with c | a | k <;> simp [Equiv.eq_symm_apply]
  let σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings :=
    ((injectionPEquiv _ _ (hcr X m)).trans P).trans (injectionPEquiv _ _ (hcr Y m')).symm
  let α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length :=
    ((injectionPEquiv _ _ (har X m)).trans P).trans (injectionPEquiv _ _ (har Y m')).symm
  have hσ : ∀ c c', c' ∈ σ c ↔ Sum.inl c' ∈ P (.inl c) := fun c c' => mem_trans_injectionPEquiv P
  have hα : ∀ j j', j' ∈ α j ↔ Sum.inr (Sum.inl ((arcEquiv m').symm j')) ∈
      P (.inr (.inl ((arcEquiv m).symm j))) := fun j j' => mem_trans_injectionPEquiv P
  have h₃ : ∀ c c', c' ∈ σ c →
      (Y.1.toLinkDiagram Y.2).isPositive c' = (X.1.toLinkDiagram X.2).isPositive c := by
    intro c c' h
    have e : _root_.KhovanovRozansky.complex.isPositive _ (linkOrientation X.1 X.2) c =
        _root_.KhovanovRozansky.complex.isPositive _ (linkOrientation Y.1 Y.2) c' :=
      Sum.inl.inj (hout _ _ ((hσ c c').1 h)).1
    rw [isPositive_eq, isPositive_eq] at e
    exact (Bool.not_inj e).symm
  refine ⟨m, m', σ, τ, α, hm, hm', h₃, fun c c' h k => ?_, fun j j' h => ?_, ?_⟩
  · have hinj : ∀ b : Bool, Function.Surjective
        (if b then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) := by decide
    obtain ⟨i, hi⟩ := hinj _ k
    have e : cornerSlot (Y.1.toLinkDiagram Y.2) c' = cornerSlot (X.1.toLinkDiagram X.2) c :=
      congrArg (fun p : Bool => if p then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0])
        (h₃ c c' h)
    obtain rfl : cornerSlot (X.1.toLinkDiagram X.2) c i = k := hi
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 (hout _ _ ((hσ c c').1 h)).2
    have g := crossing_ends_getElem m c i
    have g' := crossing_ends_getElem m' c' i
    have hi₁ : (i : ℕ) < (m.ends (.inl c)).length := (length_ends_crossing m c).symm ▸ i.2
    have hi₂ : (i : ℕ) < (m'.ends (.inl c')).length := (length_ends_crossing m' c').symm ▸ i.2
    have hM := hget i hi₁ hi₂
    simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.some.injEq]
      at g g'
    rw [List.get_eq_getElem, List.get_eq_getElem, g, g', e] at hM
    refine ⟨_, _, (hτ _ _).2 ?_, markAt_slotDart m _, markAt_slotDart m' _⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hM
  · have g := get_arcEquiv m ((arcEquiv m).symm j)
    have g' := get_arcEquiv m' ((arcEquiv m').symm j')
    rw [Equiv.apply_symm_apply] at g g'
    obtain ⟨-, hget⟩ := List.forall₂_iff_get.1 (hout _ _ ((hα j j').1 h)).2
    refine ⟨_, _, _, _, (hτ _ _).2 ?_, (hτ _ _).2 ?_, g, g'⟩ <;>
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · exact hget 1 Nat.one_lt_two Nat.one_lt_two
    · exact hget 0 Nat.two_pos Nat.two_pos
  · have hM : M = markMatching m m' τ := by
      refine PEquiv.ext fun x => Option.ext fun x' => ?_
      rw [← Option.mem_def, ← Option.mem_def, mem_markMatching, hτ, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    have none_circle : ∀ {Z : Σ P : Diagram.PD, P.Orientation}
        {μ : _root_.KhovanovRozansky.LinkMarking Z} (_ : ∀ l, 0 < μ.loopMarks l)
        (q : Fin μ.marklessLoops.length), False := fun h q =>
      Fin.elim0 (Fin.cast (congrArg List.length
        (_root_.KhovanovRozansky.LinkMarking.marklessLoops_eq_nil h)) q)
    have hP : P = positionMatching m m' σ α := by
      refine PEquiv.ext fun r => Option.ext fun r' => ?_
      rw [← Option.mem_def, ← Option.mem_def]
      rcases r with c | a | q
      · rw [mem_positionMatching_crossing]
        constructor
        · intro h
          rcases r' with c' | r'
          · exact ⟨c', (hσ c c').2 h, rfl⟩
          · rcases r' with a' | q' <;> exact absurd (hout _ _ h).1 (by simp)
        · rintro ⟨c', h, rfl⟩
          exact (hσ c c').1 h
      · rw [mem_positionMatching_arc]
        constructor
        · intro h
          rcases r' with c' | a' | q'
          · exact absurd (hout _ _ h).1 (by simp)
          · refine ⟨arcEquiv m' a', (hα _ _).2 ?_, by rw [Equiv.symm_apply_apply]⟩
            rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          · exact (none_circle hm' q').elim
        · rintro ⟨j', h, rfl⟩
          have := (hα _ _).1 h
          rwa [Equiv.symm_apply_apply] at this
      · exact (none_circle hm q).elim
    rw [hP, hM]
    rfl

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}

/-- Boundary marks that are distinct in the translated matching are so before translation. -/
theorem hasDistinctBoundary_of_discMatching {h₁ h₂ h₃ h₄ h₅}
    (hL : (discMatching m m' σ τ α).HasDistinctBoundary) :
    DiagramMatching.HasDistinctBoundary (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ := by
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  intro e e' u u' hu he he'
  have hx : markMatching m m' τ (internalMarkEquiv X.2 m u) ≠ none := fun hn => by
    rw [markMatching_eq_none, Equiv.symm_apply_apply] at hn
    exact Option.not_mem_none _ (hn ▸ hu)
  have hinj : ∀ p : Bool, Function.Bijective
      (if p then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) := by decide
  have back : ∀ e, L.innerEnd e = MvPolynomial.X u →
      ∃ (r : m.Position) (i : ℕ), positionMatching m m' σ α r = none ∧
        (m.ends r)[i]? = some (internalMarkEquiv X.2 m u) ∧
        ((∃ (c : Fin X.1.numCrossings) (hc : σ c = none) (k : Fin 4), r = .inl c ∧ i = k.1 ∧
            e = .inl ⟨(c, cornerSlot (X.1.toLinkDiagram X.2) c k), hc⟩) ∨
          ∃ (a : Fin m.linkArcs.length) (ha : α (arcEquiv m a) = none) (b : Bool),
            r = .inr (.inl a) ∧ i = cond b 1 0 ∧ e = .inr (⟨arcEquiv m a, ha⟩, b)) := by
    rintro (⟨⟨c, t⟩, hc⟩ | ⟨⟨j, hj⟩, b⟩) he
    · obtain ⟨k, hk⟩ := (hinj _).2 t
      obtain rfl : cornerSlot (X.1.toLinkDiagram X.2) c k = t := hk
      refine ⟨.inl c, k, positionMatching_crossing_eq_none.2 hc, ?_,
        .inl ⟨c, hc, k, rfl, rfl, rfl⟩⟩
      refine (crossing_ends_getElem m c k).trans ?_
      exact congrArg some ((internalMarkEquiv X.2 m).eq_symm_apply.1
        (MvPolynomial.X_injective ((markAt_slotDart m _).symm.trans he)).symm).symm
    · obtain ⟨a, rfl⟩ := (arcEquiv m).surjective j
      refine ⟨.inr (.inl a), cond b 1 0, positionMatching_arc_eq_none.2 hj, ?_,
        .inr ⟨a, hj, b, rfl, rfl, rfl⟩⟩
      have g := get_arcEquiv m a
      cases b
      · refine congrArg some ((internalMarkEquiv X.2 m).eq_symm_apply.1
          (MvPolynomial.X_injective ((congrArg Prod.snd g).symm.trans he)).symm).symm
      · refine congrArg some ((internalMarkEquiv X.2 m).eq_symm_apply.1
          (MvPolynomial.X_injective ((congrArg Prod.fst g).symm.trans he)).symm).symm
  obtain ⟨r, i, hr, hi, h⟩ := back e he
  obtain ⟨r', i', hr', hi', h'⟩ := back e' he'
  obtain ⟨rfl, rfl⟩ := hL _ hx r r' hr hr' i i' hi hi'
  rcases h with ⟨c, hc, k, rfl, rfl, rfl⟩ | ⟨a, ha, b, rfl, rfl, rfl⟩
  · rcases h' with ⟨c', hc', k', e, hk, rfl⟩ | ⟨a', ha', b', e, -, -⟩
    · obtain rfl := Sum.inl.inj e
      obtain rfl : k = k' := Fin.ext hk
      rfl
    · exact absurd e Sum.inl_ne_inr
  · rcases h' with ⟨c', hc', k', e, -, -⟩ | ⟨a', ha', b', e, hb, rfl⟩
    · exact absurd e Sum.inr_ne_inl
    · obtain rfl := Sum.inl.inj (Sum.inr.inj e)
      obtain rfl : b = b' := by
        cases b <;> cases b' <;> first | rfl | exact absurd hb (by decide)
      rfl

variable {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- A step joins a circle to an edge only as the step beneath it does. -/
theorem exists_circleSlot_of_loopDart (hμ : μ.Underlies s) {k : Fin X.1.loops}
    {y : Fin Y.1.numCrossings × Fin 4} (h : s.loopDart k (Y.1.slotDart Y.2 y)) :
    μ.step.stepRel.circleSlot (μ.pre.circle k) (μ.post.crossing.symm y.1, y.2) := by
  rcases (hμ.2.2.2.1 k y).1 h with ⟨j, -, hj⟩ | ⟨d, ⟨j, rfl, hj⟩ | ⟨d', hd, -⟩, hd'⟩
  · exact hj.elim
  · obtain rfl : d = μ.post.crossing.symm y.1 :=
      μ.post.crossing.eq_symm_apply.2 hd'.symm
    exact hj
  · exact hd.elim

/-- A step joins an edge to a circle only as the step beneath it does. -/
theorem exists_slotCircle_of_dartLoop (hμ : μ.Underlies s) {x : Fin X.1.numCrossings × Fin 4}
    {l : Fin Y.1.loops} (h : s.dartLoop (X.1.slotDart X.2 x) l) :
    μ.step.stepRel.slotCircle (μ.pre.crossing x.1, x.2) (μ.post.circle.symm l) := by
  rcases (hμ.2.2.2.2 x l).1 h with ⟨j, ⟨j', hj', -⟩ | ⟨d, rfl, hd⟩, hl⟩ | ⟨d, -, hd⟩
  · exact hj'.elim
  · obtain rfl : j = μ.post.circle.symm l := μ.post.circle.eq_symm_apply.2 hl.symm
    exact hd
  · exact hd.elim

/-- The edge at a slot goes with a relabelling. -/
theorem markAt_relabel {D E : LinkDiagram} (M : D.Relabelling E)
    (x : {y // D.isOutgoing y = true}) {y : Fin D.numCrossings × Fin 4}
    (hy : y = x.1 ∨ y = D.edge x.1) :
    LinkHomology.KhovanovRozansky.markAt E (M.crossing y.1, y.2) = relabelMark M (.inl x) := by
  obtain ⟨z, hz⟩ : ∃ z, relabelMark M (.inl x) = .inl z := ⟨_, rfl⟩
  have e : z.1 = (M.crossing x.1.1, x.1.2) := congrArg Subtype.val (Sum.inl.inj hz).symm
  rw [hz]
  refine (LinkHomology.KhovanovRozansky.markAt_eq_inl_iff _ z).2 ?_
  rcases hy with rfl | rfl
  · exact .inl e
  · refine .inr (e.trans ((E.edge_edge _).symm.trans (congrArg E.edge ?_)))
    exact (M.edge_eq x.1).symm

/-- A point with a slot on its edge has that edge. -/
theorem pointMark_eq_of_onEdge {D : LinkDiagram}
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} {y : Fin D.numCrossings × Fin 4}
    (h : D.OnEdge p y) : pointMark D p = LinkHomology.KhovanovRozansky.markAt D y := by
  obtain ⟨z, rfl, rfl | rfl⟩ := h
  · rfl
  · exact (LinkHomology.KhovanovRozansky.markAt_edge D z).symm

/-- The inverse of the inverse of a relabelling moves marks as the relabelling. -/
theorem relabelMark_inverse_inverse {D E : LinkDiagram} (M : D.Relabelling E) (z : Mark D) :
    relabelMark M.inverse.inverse z = relabelMark M z := by
  rcases z with ⟨y, hy⟩ | f <;> rfl

/-- Matched crossings, seen through the inverse relabellings of a dressed step that has the darts
of a step between the codes, are related by the step that is dressed. -/
theorem crossing_of_mem_dress_inverse {h₁ h₂ h₃ h₄ h₅}
    (hμ : ∀ x y, s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) → μ.stepRel.crossing x.1 y.1)
    (hL : (discMatching m m' σ τ α).IsMadeBy s) {d : Fin μ.source.numCrossings}
    {d' : Fin μ.target.numCrossings} (h : d' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).crossings d) :
    μ.step.stepRel.crossing d d' := by
  obtain ⟨c', hc', rfl⟩ := (DiagramMatching.mem_crossings_dress _ _ _ d d').1 h
  have hpos : Sum.inl c' ∈ positionMatching m m' σ α (.inl (μ.pre.inverse.crossing d)) :=
    mem_positionMatching_crossing.2 ⟨c', hc', rfl⟩
  have hs := (hL.2.2.1 _ _ hpos).2.2 _ _ rfl rfl
  have hsl : ∀ (P : Σ P : Diagram.PD, P.Orientation) (c : P.1.Crossing),
      (c, outIndex (linkOrientation P.1 P.2) c) =
        P.1.slotDart P.2 (c, cornerSlot (P.1.toLinkDiagram P.2) c 1) := fun P c => by
    rw [slotDart_cornerSlot]
    simp
  replace hs := (congrArg₂ s.dart (hsl X _) (hsl Y _)).mp hs
  obtain ⟨d', ⟨d₀, hd₀, hR⟩, he⟩ := hμ _ _ hs
  obtain rfl : d₀ = d := hd₀.trans (μ.pre.crossing.apply_symm_apply d)
  obtain rfl : μ.post.inverse.crossing c' = d' := μ.post.crossing.symm_apply_eq.2 he
  exact hR

/-- The places of matched marks, seen through the inverse relabellings of a dressed step, are those
of marks that follow the step between the codes. -/
theorem exists_locationFollows_of_mem_dress_inverse {h₁ h₂ h₃ h₄ h₅}
    (hL : (discMatching m m' σ τ α).IsMadeBy s) {v v'}
    (h : v' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).marks v) :
    ∃ z z', DiscMatching.LocationFollows s (markPlace X z) (markPlace Y z') ∧
      LinkMarking.toMark _ v = relabelMark μ.pre z ∧
      LinkMarking.toMark _ v' = relabelMark μ.post.inverse z' := by
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  obtain ⟨u, rfl⟩ := (DiagramMatching.preRelabelling μ.pre.inverse L).mark.surjective v
  obtain ⟨u', rfl⟩ := (DiagramMatching.postRelabelling μ.post.inverse L).mark.surjective v'
  have hu : internalMarkEquiv Y.2 m' u' ∈ markMatching m m' τ (internalMarkEquiv X.2 m u) := by
    rw [mem_markMatching, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (DiagramMatching.mem_marks_dress μ.pre.inverse μ.post.inverse L u u').1 h
  have hf := hL.2.2.2.2.2.1 _ _ hu
  erw [markLocation_internalMarkEquiv, markLocation_internalMarkEquiv] at hf
  exact ⟨_, _, hf, (DiagramMatching.toMark_preRelabelling μ.pre.inverse μ.post.inverse L u).trans
      (relabelMark_inverse_inverse μ.pre _),
    DiagramMatching.toMark_postRelabelling μ.pre.inverse μ.post.inverse L u'⟩

/-- A matching made by an isotopy of the plane, a birth, a death or a saddle, translated and seen
through the inverse relabellings of a dressed step that underlies it, is made by that step. -/
theorem isMadeBy_dress_inverse (hμ : μ.Underlies s) (hk : s.kind ≠ .reidemeister)
    {h₁ h₂ h₃ h₄ h₅} (hL : (discMatching m m' σ τ α).IsMadeBy s) :
    (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step := by
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  obtain ⟨-, -, -, hd, hd', -, -, hshape⟩ := id hL
  have hbd : L.HasDistinctBoundary := hasDistinctBoundary_of_discMatching hd
  have hbd' : L.symm.HasDistinctBoundary := by
    rw [symm_discMatching] at hd'
    exact hasDistinctBoundary_of_discMatching hd'
  have b₀ := hbd.dress μ.pre.inverse μ.post.inverse
  have b₁ := hbd'.dress_symm μ.pre.inverse μ.post.inverse L
  obtain ⟨c₀, a₀, k₀⟩ := DiagramMatching.card_dress μ.pre.inverse μ.post.inverse L
  obtain ⟨c₁, a₁, k₁⟩ := DiagramMatching.card_dress_symm μ.pre.inverse μ.post.inverse L
  have hc : ∀ d d', d' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).crossings d →
      μ.step.stepRel.crossing d d' := fun _ _ h =>
    crossing_of_mem_dress_inverse (fun x y h => ((hμ.2.1 x y).1 h).1) hL h
  have hmem := fun v v' h => exists_locationFollows_of_mem_dress_inverse (μ := μ) (h₁ := h₁)
    (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hL (v := v) (v' := v') h
  have hcc : ∀ v v' f g, v' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marks v →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking v =
        .inr f →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking' v' =
        .inr g →
      μ.step.stepRel.circle f g ∨ s.kind = .saddle ∧ (∀ k, ¬μ.step.stepRel.circle f k) ∧
        ∀ k, ¬μ.step.stepRel.circle k g := by
    intro v v' f g h e e'
    obtain ⟨z, z', hf, hz, hz'⟩ := hmem v v' h
    rw [e] at hz
    rw [e'] at hz'
    rcases z with x | i
    · exact absurd hz Sum.inr_ne_inl
    rcases z' with x' | l
    · exact absurd hz' Sum.inr_ne_inl
    obtain rfl : f = μ.pre.circle i := Sum.inr.inj hz
    obtain rfl : g = μ.post.circle.symm l := Sum.inr.inj hz'
    rcases hf with hf | ⟨hs, hi, hl⟩
    · obtain ⟨g, hg, rfl⟩ := circle_of_loop hμ hf
      exact .inl (by rwa [Equiv.symm_apply_apply])
    · refine .inr ⟨hs, fun k hR => hi (μ.post.circle k) ?_,
        fun k hR => hl (μ.pre.circle.symm k) ?_⟩
      · have := loop_of_circle hμ hR
        rwa [Equiv.symm_apply_apply] at this
      · have := loop_of_circle hμ hR
        rwa [Equiv.apply_symm_apply] at this
  have hce : ∀ v v' f x, v' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marks v →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking v =
        .inr f →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking' v' =
        .inl x →
      ∃ y, μ.step.stepRel.circleSlot f y ∧
        LinkHomology.KhovanovRozansky.markAt μ.target y = .inl x := by
    intro v v' f x h e e'
    obtain ⟨z, z', hf, hz, hz'⟩ := hmem v v' h
    rw [e] at hz
    rw [e'] at hz'
    rcases z with x₀ | i
    · exact absurd hz Sum.inr_ne_inl
    rcases z' with x' | l
    rotate_left
    · exact absurd hz' Sum.inl_ne_inr
    obtain rfl : f = μ.pre.circle i := Sum.inr.inj hz
    rcases hf with hf | hf
    · exact ⟨_, exists_circleSlot_of_loopDart hμ hf,
        (markAt_relabel μ.post.inverse x' (.inl rfl)).trans hz'.symm⟩
    · replace hf := (congrArg (s.loopDart i)
        (Diagram.PD.slotDart_toLinkDiagram_edge Y.1 Y.2 x'.1).symm).mp hf
      exact ⟨_, exists_circleSlot_of_loopDart hμ hf,
        (markAt_relabel μ.post.inverse x' (.inr rfl)).trans hz'.symm⟩
  have hec : ∀ v v' x g, v' ∈ (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marks v →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking v =
        .inl x →
      LinkMarking.toMark (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking' v' =
        .inr g →
      ∃ y, μ.step.stepRel.slotCircle y g ∧
        LinkHomology.KhovanovRozansky.markAt μ.source y = .inl x := by
    intro v v' x g h e e'
    obtain ⟨z, z', hf, hz, hz'⟩ := hmem v v' h
    rw [e] at hz
    rw [e'] at hz'
    rcases z' with x' | l
    · exact absurd hz' Sum.inr_ne_inl
    rcases z with x₀ | i
    rotate_left
    · exact absurd hz Sum.inl_ne_inr
    obtain rfl : g = μ.post.circle.symm l := Sum.inr.inj hz'
    rcases hf with hf | hf
    · exact ⟨_, exists_slotCircle_of_dartLoop hμ hf,
        (markAt_relabel μ.pre x₀ (.inl rfl)).trans hz.symm⟩
    · replace hf := (congrArg (s.dartLoop · l)
        (Diagram.PD.slotDart_toLinkDiagram_edge X.1 X.2 x₀.1).symm).mp hf
      exact ⟨_, exists_slotCircle_of_dartLoop hμ hf,
        (markAt_relabel μ.pre x₀ (.inr rfl)).trans hz.symm⟩
  have hshape₀ : ∀ c a k c' a' k', (discMatching m m' σ τ α).HasInside c a k →
      (discMatching m m' σ τ α).symm.HasInside c' a' k' →
      (Nat.card {x // σ x = none} = c ∧ Nat.card {j // α j = none} = a ∧
          Nat.card {u // τ u = none} = k) ∧
        Nat.card {x // σ.symm x = none} = c' ∧ Nat.card {j // α.symm j = none} = a' ∧
          Nat.card {u // τ.symm u = none} = k' := by
    intro c a k c' a' k' h h'
    rw [symm_discMatching] at h'
    exact ⟨hasInside_discMatching_iff.1 h, hasInside_discMatching_iff.1 h'⟩
  have hkind := hμ.1
  obtain ⟨S, T, pre, step, post⟩ := μ
  have kind_eq : ∀ k, step.codeKind = k → s.kind = k := fun k h => hkind.symm.trans h
  cases step with
  | move M => exact absurd (kind_eq .reidemeister rfl) hk
  | unmove M => exact absurd (kind_eq .reidemeister rfl) hk
  | relabel M =>
    rw [kind_eq .isotopy rfl] at hshape hcc
    obtain ⟨⟨i₁, i₂, i₃⟩, j₁, j₂, j₃⟩ := hshape₀ _ _ _ _ _ _ hshape.1 hshape.2
    exact DiagramMatching.isPrescribed_of_matched b₀ b₁
      (DiagramMatching.ne_none_of_card_eq_zero (c₀.trans i₁))
      (fun c c' h => (hc c c' h).symm)
      (fun i v v' hi h => by
        rcases e : LinkMarking.toMark _ v' with x | g
        · obtain ⟨y, hy, -⟩ := hce v v' i x h hi e
          exact hy.elim
        · exact ⟨_, rfl, congrArg Sum.inr ((hcc v v' i g h hi e).resolve_right
            fun h => Knot.MoveKind.noConfusion h.1)⟩)
      (DiagramMatching.ne_none_of_card_eq_zero (k₀.trans i₃))
      (fun w => iff_of_false (DiagramMatching.ne_none_of_card_eq_zero (k₁.trans j₃) w) (by simp))
      (fun z hz => absurd hz List.not_mem_nil) (a₀.trans i₂) (a₁.trans j₂)
  | birth E =>
    rw [kind_eq .birth rfl] at hshape hcc
    obtain ⟨⟨i₁, i₂, i₃⟩, j₁, j₂, j₃⟩ := hshape₀ _ _ _ _ _ _ hshape.1 hshape.2
    exact DiagramMatching.isBirth_of_inside b₀ b₁ (fun c c' h => (hc c c' h).symm)
      (c₀.trans i₁) (a₀.trans i₂) (k₀.trans i₃) (a₁.trans j₂) (k₁.trans j₃)
      (fun v v' f g h e e' => (hcc v v' f g h e e').resolve_right
        fun h => Knot.MoveKind.noConfusion h.1)
      (fun v v' f x h e e' => (hce v v' f x h e e').elim fun _ hy => hy.1)
      (fun v v' x g h e e' => (hec v v' x g h e e').elim fun _ hy => hy.1)
  | death E =>
    rw [kind_eq .death rfl] at hshape hcc
    obtain ⟨⟨i₁, i₂, i₃⟩, j₁, j₂, j₃⟩ := hshape₀ _ _ _ _ _ _ hshape.1 hshape.2
    exact DiagramMatching.isBirth_of_inside b₁ b₀
      (fun c c' h => hc c' c ((PEquiv.mem_iff_mem _).1 h))
      (c₁.trans j₁) (a₁.trans j₂) (k₁.trans j₃) (a₀.trans i₂) (k₀.trans i₃)
      (fun v v' f g h e e' => (hcc v' v g f ((PEquiv.mem_iff_mem _).1 h) e' e).resolve_right
        fun h => Knot.MoveKind.noConfusion h.1)
      (fun v v' f x h e e' =>
        (hec v' v x f ((PEquiv.mem_iff_mem _).1 h) e' e).elim fun _ hy => hy.1)
      (fun v v' x g h e e' =>
        (hce v' v g x ((PEquiv.mem_iff_mem _).1 h) e' e).elim fun _ hy => hy.1)
  | saddle D b =>
    rw [kind_eq .saddle rfl] at hshape
    obtain ⟨⟨i₁, i₂, i₃⟩, j₁, j₂, j₃⟩ := hshape₀ _ _ _ _ _ _ hshape.1 hshape.2
    exact DiagramMatching.isSaddle_of_inside b₀ b₁ (fun c c' h => (hc c c' h).symm)
      (c₀.trans i₁) (a₀.trans i₂) (k₀.trans i₃) (c₁.trans j₁) (a₁.trans j₂) (k₁.trans j₃)
      (fun v v' i g h e e' => (hcc v v' i g h e e').imp_right fun h => h.2)
      (fun v v' i x h e e' => by
        obtain ⟨y, ⟨hi, hy⟩, hx⟩ := hce v v' i x h e e'
        exact ⟨hi, hy.imp (fun h => (pointMark_eq_of_onEdge h).trans hx)
          fun h => (pointMark_eq_of_onEdge h).trans hx⟩)
      (fun v v' x g h e e' => by
        obtain ⟨y, ⟨hg, hy⟩, hx⟩ := hec v v' x g h e e'
        exact ⟨hg, hy.imp (fun h => (pointMark_eq_of_onEdge h).trans hx)
          fun h => (pointMark_eq_of_onEdge h).trans hx⟩)

end Canon.Bridge.KhovanovRozansky

end
