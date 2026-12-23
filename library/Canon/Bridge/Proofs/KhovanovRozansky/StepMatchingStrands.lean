import Canon.Bridge.Proofs.KhovanovRozansky.SaddleMadeBy

/-!
# Matchings with the inside of a Morse move

In a matching with all crossings matched the marks after the last arc inside on an edge stay on the
edge at its last slot, and a free circle without arcs inside goes onto a whole free circle.  Hence
a matching that has inside what a birth or a saddle has, and whose marks on free circles follow it,
is made by the birth or saddle.

## Main results

* `DiagramMatching.toMark_image_of_isLastHead`, `DiagramMatching.exists_mem_on_circle`;
* `DiagramMatching.isBirth_of_inside`, `DiagramMatching.isSaddle_of_inside`.
-/

noncomputable section

open MvPolynomial

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkDiagram.SaddleBand

variable {D : LinkDiagram} (b : D.SaddleBand)

/-- A free circle at an end of the band becomes part of the first side; it is the first end, or
the two sides are one. -/
theorem point_eq_newEnds_fst {i : Fin D.numFreeCircles}
    (h : b.ends.1 = .inr i ∨ b.ends.2 = .inr i) :
    b.point (.inr i) = b.newEnds.1 ∧ (b.ends.1 = .inr i ∨ b.newEnds.1 = b.newEnds.2) := by
  cases b with
  | betweenEdges x u => exact h.elim (fun e => (Sum.inl_ne_inr e).elim) fun e =>
      (Sum.inl_ne_inr e).elim
  | edgeCircle x j =>
    obtain rfl : j = i := Sum.inr.inj (h.resolve_left Sum.inl_ne_inr)
    exact ⟨dif_pos rfl, .inr rfl⟩
  | onEdge x => exact h.elim (fun e => (Sum.inl_ne_inr e).elim) fun e =>
      (Sum.inl_ne_inr e).elim
  | betweenCircles j k ne =>
    refine ⟨congrArg Sum.inr ?_, .inr rfl⟩
    rcases h with e | e
    · obtain rfl : j = i := Sum.inr.inj e
      exact dif_neg ne
    · obtain rfl : k = i := Sum.inr.inj e
      exact dif_pos rfl
  | onCircle j =>
    obtain rfl : j = i := Sum.inr.inj (h.elim id id)
    exact ⟨rfl, .inl rfl⟩

/-- A free circle after the saddle to which none away from the band goes is at a side of it. -/
theorem newEnds_eq_inr {g : Fin (D.saddle b).numFreeCircles}
    (h : ∀ k, ¬(b.ends.1 ≠ .inr k ∧ b.ends.2 ≠ .inr k ∧ b.point (.inr k) = .inr g)) :
    b.newEnds.1 = .inr g ∨ b.newEnds.2 = .inr g := by
  cases b with
  | betweenEdges x u => exact (h g ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, rfl⟩).elim
  | edgeCircle x i =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := (skipEquiv i).surjective g
    exact (h k ⟨Sum.inl_ne_inr, fun e => hk (Sum.inr.inj e).symm, dif_neg hk⟩).elim
  | onEdge x =>
    induction g using Fin.lastCases with
    | last => exact .inr rfl
    | cast k => exact (h k ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, rfl⟩).elim
  | betweenCircles i j ne =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := (skipEquiv j).surjective g
    by_cases e : k = i
    · subst e
      exact .inl rfl
    · exact (h k ⟨fun e' => e (Sum.inr.inj e').symm, fun e' => hk (Sum.inr.inj e').symm,
        congrArg Sum.inr (dif_neg hk)⟩).elim
  | onCircle i =>
    induction g using Fin.lastCases with
    | last => exact .inr rfl
    | cast k =>
      by_cases e : k = i
      · subst e
        exact .inl rfl
      · exact (h k ⟨fun e' => e (Sum.inr.inj e').symm, fun e' => e (Sum.inr.inj e').symm, rfl⟩).elim

end LinkDiagram.SaddleBand

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'}

/-- Without crossings inside, a mark into which a strand runs from inside is the head of an arc
inside. -/
theorem exists_arc_of_isInnerAt (hc : ∀ c, L.crossings c ≠ none) {m : L.marking.InternalMark}
    (h : L.IsInnerAt m true) : ∃ j, L.arcs j = none ∧ (L.marking.arcs.get j).1 = X m := by
  obtain ⟨y | ⟨j, q⟩, he, hv, hq⟩ := h
  · exact absurd he (hc _)
  · obtain rfl : q = true := hq
    exact ⟨j, he, hv⟩

/-- The head of an arc inside has a strand running into it from inside. -/
theorem isInnerAt_of_arc {m : L.marking.InternalMark} {j : Fin L.marking.arcs.length}
    (hj : L.arcs j = none) (h : (L.marking.arcs.get j).1 = X m) : L.IsInnerAt m true :=
  ⟨.inr (j, true), hj, h, rfl⟩

/-- Two different heads of arcs inside on the points give the arcs inside at them. -/
theorem hasInnerArcsAt_of_heads (hc : ∀ c, L.crossings c ≠ none) {m m' : L.marking.InternalMark}
    (hne : m ≠ m') (hm : L.IsInnerAt m true) (hm' : L.IsInnerAt m' true)
    {z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (hz : L.marking.toMark m = pointMark D z) (hz' : L.marking.toMark m' = pointMark D z') :
    L.HasInnerArcsAt z z' := by
  obtain ⟨j, hj, e⟩ := exists_arc_of_isInnerAt hc hm
  obtain ⟨j', hj', e'⟩ := exists_arc_of_isInnerAt hc hm'
  exact ⟨j, j', m, m', fun h => hne (by subst h; exact X_injective (e.symm.trans e')), hj, hj',
    e, (L.marking.markLiesOn_iff _ _).2 hz, e', (L.marking.markLiesOn_iff _ _).2 hz'⟩

/-- A mark at a matched slot goes to the edge at the matched slot. -/
theorem toMark_image_of_slot {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (hc : c' ∈ L.crossings c) {t : Fin 4} {v : L.marking.InternalMark}
    (hv : L.marking.slotVariable (c, t) = X v) {v' : L.marking'.InternalMark}
    (h : v' ∈ L.marks v) : L.marking'.toMark v' = markAt D' (c', t) := by
  obtain ⟨a, a', ha, e, e'⟩ := L.slot_eq c c' hc t
  obtain rfl := X_injective (e.symm.trans hv)
  obtain rfl : a' = v' := Option.some.inj (ha.symm.trans h)
  exact LinkMarking.toMark_of_slotVariable e'

/-- The first mark of an edge goes to the edge at the matched first slot. -/
theorem toMark_image_firstMark {x : {y // D.isOutgoing y = true}} {c' : Fin D'.numCrossings}
    (hc : c' ∈ L.crossings x.1.1) {v' : L.marking'.InternalMark}
    (h : v' ∈ L.marks (L.marking.firstMark L.circleMarks_pos (.inl x))) :
    L.marking'.toMark v' = markAt D' (c', x.1.2) := by
  obtain ⟨⟨c, t⟩, hy⟩ := x
  exact toMark_image_of_slot hc (L.marking.slotVariable_of_isSource hy) h

/-- A mark of an edge with no head of an arc inside after it goes to the edge at the matched last
slot. -/
theorem toMark_image_of_isLastHead {v : L.marking.InternalMark}
    {x : {y // D.isOutgoing y = true}} (hv : L.marking.toMark v = .inl x)
    {c' : Fin D'.numCrossings} (hc : c' ∈ L.crossings (D.edge x.1).1)
    (hmax : ∀ m, L.IsInnerAt m true → L.marking.toMark m = .inl x →
      L.marking.markRank m ≤ L.marking.markRank v)
    {v' : L.marking'.InternalMark} (h : v' ∈ L.marks v) :
    L.marking'.toMark v' = markAt D' (c', (D.edge x.1).2) := by
  rcases v with ⟨⟨y | i, hy⟩, k, hk⟩ | ⟨f, k⟩
  rotate_left
  · exact i.elim0
  · exact absurd hv Sum.inr_ne_inl
  obtain rfl : x = ⟨y, hy⟩ := (Sum.inl.inj hv).symm
  obtain ⟨d, hd⟩ : ∃ d, k + d + 1 = L.marking.edgeMarks ⟨.inl y, hy⟩ :=
    ⟨L.marking.edgeMarks ⟨.inl y, hy⟩ - 1 - k, by omega⟩
  clear hv
  induction d generalizing k v' with
  | zero =>
    have hs : ¬isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl (D.edge y)) = true := by
      show ¬isSource _ ((VirtualTangleDiagram.ofLinkDiagram D).edge (.inl y)) = true
      simp [isSource_edge, hy]
    refine toMark_image_of_slot hc ?_ h
    show L.marking.slotVariable (D.edge y) = _
    rw [L.marking.slotVariable_of_not_isSource hs ⟨.inl y, hy⟩
      (congrArg Sum.inl (D.edge_edge y).symm)]
    exact congrArg (fun i => X (Sum.inl (Sigma.mk _ i))) (Fin.ext (by simp only; omega))
  | succ d ih =>
    have hk' : k + 1 < L.marking.edgeMarks ⟨.inl y, hy⟩ := by omega
    obtain ⟨j, hj⟩ := L.marking.exists_get_eq_arcOfMark
      (m := .inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk'⟩⟩) (Nat.succ_ne_zero k)
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 fun hn =>
      absurd (hmax _ (isInnerAt_of_arc hn (congrArg Prod.fst hj)) rfl) (Nat.not_succ_le_self k)
    obtain ⟨a, a', b, b', haa, hbb, e, e'⟩ := L.arc_eq j j' hj'
    obtain rfl := X_injective (congrArg Prod.fst (e.symm.trans hj))
    have hb : b = .inl ⟨⟨.inl y, hy⟩, ⟨k, hk⟩⟩ :=
      X_injective (congrArg Prod.snd (e.symm.trans hj))
    subst hb
    obtain rfl : b' = v' := Option.some.inj (hbb.symm.trans h)
    obtain ⟨p, q, hpq, hsame⟩ := L.marking'.exists_arc_eq j'
    obtain rfl : a' = p := X_injective (congrArg Prod.fst (e'.symm.trans hpq))
    obtain rfl : b' = q := X_injective (congrArg Prod.snd (e'.symm.trans hpq))
    exact hsame.symm.trans (ih (k + 1) hk'
      haa (fun m hm hx => (hmax m hm hx).trans (Nat.le_succ k)) (by omega))

/-- A free circle without arcs inside that meets another free circle goes onto all of it. -/
theorem exists_mem_on_circle {v : L.marking.InternalMark} {v' : L.marking'.InternalMark}
    (h : v' ∈ L.marks v) {f : Fin D.numFreeCircles} (hv : L.marking.toMark v = .inr f)
    {g : Fin D'.numFreeCircles} (hv' : L.marking'.toMark v' = .inr g)
    (hhead : ∀ m, L.IsInnerAt m true → L.marking.toMark m ≠ .inr f) {w' : L.marking'.InternalMark}
    (hw' : L.marking'.toMark w' = .inr g) : ∃ w, w' ∈ L.marks w ∧ L.marking.toMark w = .inr f := by
  have step : ∀ (w' : L.marking'.InternalMark), L.marking'.toMark w' = .inr g →
      (∃ w, w' ∈ L.marks w ∧ L.marking.toMark w = .inr f) →
      ∃ w, L.marking'.neighbour w' ∈ L.marks w ∧ L.marking.toMark w = .inr f := by
    rintro w' hg ⟨w, hww, hwf⟩
    rcases w with ⟨⟨y | i, hy⟩, k⟩ | ⟨f', k⟩
    · exact absurd hwf Sum.inl_ne_inr
    · exact i.elim0
    obtain ⟨j, hj⟩ := L.marking.exists_get_eq_arcOfMark (m := .inr ⟨f', k⟩) trivial
    obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 fun hn =>
      hhead _ (isInnerAt_of_arc hn (congrArg Prod.fst hj))
        ((L.marking.toMark_neighbour _).trans hwf)
    obtain ⟨a, a', b, b', haa, hbb, e, e'⟩ := L.arc_eq j j' hj'
    obtain rfl := X_injective (congrArg Prod.fst (e.symm.trans hj))
    obtain rfl := X_injective (congrArg Prod.snd (e.symm.trans hj))
    obtain rfl : b' = w' := Option.some.inj (hbb.symm.trans hww)
    obtain ⟨l, hl, el⟩ := L.marking'.mem_arcs.1 (List.get_mem L.marking'.arcs j')
    rw [e'] at el
    rcases l with l | l
    · obtain rfl := X_injective (congrArg Prod.snd el)
      rcases l with ⟨⟨z | i, hz⟩, p⟩
      · exact absurd hg Sum.inl_ne_inr
      · exact i.elim0
    · obtain rfl := X_injective (congrArg Prod.snd el)
      obtain rfl := X_injective (congrArg Prod.fst el)
      exact ⟨_, haa, (L.marking.toMark_neighbour _).trans hwf⟩
  rcases v' with ⟨⟨z | i, hz⟩, p⟩ | ⟨g', p⟩
  · exact absurd hv' Sum.inl_ne_inr
  · exact i.elim0
  obtain rfl : g' = g := Sum.inr.inj hv'
  have key : ∀ t : ℕ, ∃ w, (Sum.inr ⟨g', ⟨((p : ℕ) + t) % L.marking'.circleMarks g',
      Nat.mod_lt _ (L.circleMarks_pos' g')⟩⟩ : L.marking'.InternalMark) ∈ L.marks w ∧
        L.marking.toMark w = .inr f := by
    intro t
    induction t with
    | zero =>
      refine ⟨v, ?_, hv⟩
      rwa [show (⟨((p : ℕ) + 0) % L.marking'.circleMarks g',
          Nat.mod_lt _ (L.circleMarks_pos' g')⟩ : Fin (L.marking'.circleMarks g')) = p from
        Fin.ext (by simp [Nat.mod_eq_of_lt p.2])]
    | succ t ih =>
      obtain ⟨w, hw, hwf⟩ := step _ (show L.marking'.toMark _ = .inr g' from rfl) ih
      refine ⟨w, ?_, hwf⟩
      rwa [show (Sum.inr ⟨g', ⟨((p : ℕ) + (t + 1)) % L.marking'.circleMarks g',
          Nat.mod_lt _ (L.circleMarks_pos' g')⟩⟩ : L.marking'.InternalMark) =
        L.marking'.neighbour (.inr ⟨g', ⟨((p : ℕ) + t) % L.marking'.circleMarks g',
          Nat.mod_lt _ (L.circleMarks_pos' g')⟩⟩) from
        congrArg (fun i => Sum.inr (Sigma.mk g' i)) (Fin.ext (by
          simp [Nat.mod_add_mod, Nat.add_assoc]))]
  rcases w' with ⟨⟨z | i, hz⟩, q⟩ | ⟨g'', q⟩
  · exact absurd hw' Sum.inl_ne_inr
  · exact i.elim0
  obtain rfl : g'' = g' := Sum.inr.inj hw'
  obtain ⟨w, hw, hwf⟩ := key ((q : ℕ) + L.marking'.circleMarks g'' - p)
  refine ⟨w, ?_, hwf⟩
  rwa [show (⟨((p : ℕ) + ((q : ℕ) + L.marking'.circleMarks g'' - p)) %
      L.marking'.circleMarks g'', Nat.mod_lt _ (L.circleMarks_pos' g'')⟩ :
        Fin (L.marking'.circleMarks g'')) = q from Fin.ext (by
    have := p.2
    simp only
    rw [show (p : ℕ) + ((q : ℕ) + L.marking'.circleMarks g'' - p) =
      q + L.marking'.circleMarks g'' by omega, Nat.add_mod_right, Nat.mod_eq_of_lt q.2])] at hw

/-- A matching with nothing inside before it follows the prescription if its crossings, its marks
on free circles, and its marks inside after it do. -/
theorem isPrescribed_of_matched {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)} {k k' : ℕ}
    (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hall : ∀ c, L.crossings c ≠ none) (hold : ∀ c c', c' ∈ L.crossings c → old c = c')
    (hplace : ∀ i m m', L.marking.toMark m = .inr i → m' ∈ L.marks m →
      ∃ z, point i z ∧ L.marking'.toMark m' = pointMark D' z)
    (hm : ∀ m, L.marks m ≠ none)
    (hsides : ∀ m', L.marks.symm m' = none ↔ ∃ z ∈ sides', L.marking'.MarkLiesOn m' z)
    (hone : ∀ z ∈ sides', ∀ m l, L.marking'.MarkLiesOn m z → L.marking'.MarkLiesOn l z → m = l)
    (hk : Nat.card {j // L.arcs j = none} = k)
    (hk' : Nat.card {j // L.arcs.symm j = none} = k') :
    L.IsPrescribed ∅ old point [] sides' k k' := by
  refine ⟨fun c c' => ⟨fun h => ⟨Finset.notMem_empty _, hold c c' h⟩, fun ⟨_, h⟩ => ?_⟩,
    fun i m m' hi hmm => ?_, hbd, hbd', fun m => iff_of_false (hm m) (by simp), hsides,
    fun z hz => absurd hz List.not_mem_nil, hone, hk, hk'⟩
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hall c)
    exact (hold c d hd).symm.trans h ▸ hd
  · obtain ⟨z, hz, e⟩ := hplace i m m' ((L.marking.markLiesOn_iff _ _).1 hi) hmm
    exact ⟨z, hz, (L.marking'.markLiesOn_iff _ _).2 e⟩

/-- Nothing is inside where the number of what is inside is zero. -/
theorem ne_none_of_card_eq_zero {A B : Type*} [Finite A] {f : A ≃. B}
    (h : Nat.card {a // f a = none} = 0) (a : A) : f a ≠ none := fun ha =>
  ((Nat.card_eq_zero.1 h).resolve_right fun hi => hi.not_finite inferInstance).false ⟨a, ha⟩

/-- A matching with the inside of a birth, whose free circles follow it, is made by it. -/
theorem isBirth_of_inside {E : LinkDiagram} {L : DiagramMatching E E.addCircle}
    (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hc : ∀ c c', c' ∈ L.crossings c → c = c')
    (c₀ : Nat.card {c // L.crossings c = none} = 0) (a₀ : Nat.card {j // L.arcs j = none} = 0)
    (k₀ : Nat.card {m // L.marks m = none} = 0)
    (a₁ : Nat.card {j // L.arcs.symm j = none} = 1)
    (k₁ : Nat.card {m // L.marks.symm m = none} = 1)
    (hcc : ∀ v v' f g, v' ∈ L.marks v → L.marking.toMark v = .inr f →
      L.marking'.toMark v' = .inr g → g = (f.castSucc : Fin (E.numFreeCircles + 1)))
    (hce : ∀ v v' f x, v' ∈ L.marks v → L.marking.toMark v = .inr f →
      L.marking'.toMark v' ≠ .inl x)
    (hec : ∀ v v' x g, v' ∈ L.marks v → L.marking.toMark v = .inl x →
      L.marking'.toMark v' ≠ .inr g) :
    IsBirth E L := by
  let last : Fin E.addCircle.numFreeCircles := Fin.last E.numFreeCircles
  have hlast : ∀ w, L.marking'.toMark w = .inr last → L.marks.symm w = none := by
    refine fun w hw => Option.eq_none_iff_forall_not_mem.2 fun v hv => ?_
    have h := (PEquiv.mem_iff_mem _).1 hv
    rcases e : L.marking.toMark v with x | f
    · exact hec v w x last h e hw
    · exact Fin.castSucc_ne_last f (hcc v w f last h e hw).symm
  have huniq : ∀ w w', L.marks.symm w = none → L.marks.symm w' = none → w = w' := fun w w' h h' =>
    have := (Nat.card_eq_one_iff_unique.1 k₁).1
    congrArg Subtype.val
      (Subsingleton.elim (⟨w, h⟩ : {m // L.marks.symm m = none}) ⟨w', h'⟩)
  refine isPrescribed_of_matched hbd hbd' (ne_none_of_card_eq_zero c₀) hc
    (fun i v v' hv h => ?_) (ne_none_of_card_eq_zero k₀) (fun w => ?_) ?_ a₀ a₁
  · rcases e : L.marking'.toMark v' with x | g
    · exact absurd e (hce v v' i x h hv)
    · exact ⟨_, rfl, congrArg Sum.inr (hcc v v' i g h hv e)⟩
  · let u := L.marking'.firstMark L.circleMarks_pos' (.inr last)
    have hu := L.marking'.toMark_firstMark L.circleMarks_pos' (.inr last)
    refine ⟨fun hw => ⟨_, List.mem_singleton_self _, (L.marking'.markLiesOn_iff _ _).2 ?_⟩, ?_⟩
    · rw [huniq w u hw (hlast u hu)]
      exact hu
    · rintro ⟨z, hz, hwz⟩
      obtain rfl := List.mem_singleton.1 hz
      exact hlast w ((L.marking'.markLiesOn_iff _ _).1 hwz)
  · intro z hz w w' hw hw'
    obtain rfl := List.mem_singleton.1 hz
    exact huniq w w' (hlast w ((L.marking'.markLiesOn_iff _ _).1 hw))
      (hlast w' ((L.marking'.markLiesOn_iff _ _).1 hw'))

/-- Among heads of arcs inside on one edge or circle there is one of greatest rank. -/
theorem exists_lastHead {m₀ : L.marking.InternalMark} (h : L.IsInnerAt m₀ true) :
    ∃ m, L.IsInnerAt m true ∧ L.marking.toMark m = L.marking.toMark m₀ ∧
      ∀ l, L.IsInnerAt l true → L.marking.toMark l = L.marking.toMark m₀ →
        L.marking.markRank l ≤ L.marking.markRank m := by
  obtain ⟨m, ⟨hm, hm₀⟩, hmax⟩ := Set.exists_max_image
    {m | L.IsInnerAt m true ∧ L.marking.toMark m = L.marking.toMark m₀} L.marking.markRank
    (Set.toFinite _) ⟨m₀, h, rfl⟩
  exact ⟨m, hm, hm₀, fun l hl he => hmax l ⟨hl, he⟩⟩

/-- An edge whose first and last slots are not on one edge afterwards has a head of an arc
inside. -/
theorem exists_head_on_edge (hm : ∀ m, L.marks m ≠ none) {x : {y // D.isOutgoing y = true}}
    {c c' : Fin D'.numCrossings} (hc : c ∈ L.crossings x.1.1)
    (hc' : c' ∈ L.crossings (D.edge x.1).1)
    (hne : markAt D' (c, x.1.2) ≠ markAt D' (c', (D.edge x.1).2)) :
    ∃ m, L.IsInnerAt m true ∧ L.marking.toMark m = .inl x := by
  by_contra h
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1
    (hm (L.marking.firstMark L.circleMarks_pos (.inl x)))
  exact hne ((toMark_image_firstMark hc hv').symm.trans
    (toMark_image_of_isLastHead (L.marking.toMark_firstMark L.circleMarks_pos (.inl x)) hc'
      (fun m hm hx => absurd ⟨m, hm, hx⟩ h) hv'))

section Saddle

variable {b : D.SaddleBand} {L : DiagramMatching D (D.saddle b)}

/-- The free circle is away from the band and goes to the free circle. -/
def IsKept (b : D.SaddleBand) (i : Fin D.numFreeCircles)
    (g : Fin (D.saddle b).numFreeCircles) : Prop :=
  b.ends.1 ≠ .inr i ∧ b.ends.2 ≠ .inr i ∧ b.point (.inr i) = .inr g

/-- A matching with the inside of a saddle, whose free circles follow it, is made by it. -/
theorem isSaddle_of_inside (hbd : L.HasDistinctBoundary) (hbd' : L.symm.HasDistinctBoundary)
    (hc : ∀ c c', c' ∈ L.crossings c → c = c')
    (c₀ : Nat.card {c // L.crossings c = none} = 0) (a₀ : Nat.card {j // L.arcs j = none} = 2)
    (k₀ : Nat.card {m // L.marks m = none} = 0)
    (c₁ : Nat.card {c // L.crossings.symm c = none} = 0)
    (a₁ : Nat.card {j // L.arcs.symm j = none} = 2)
    (k₁ : Nat.card {m // L.marks.symm m = none} = 0)
    (hcc : ∀ v v' i g, v' ∈ L.marks v → L.marking.toMark v = .inr i →
      L.marking'.toMark v' = .inr g →
        IsKept b i g ∨ (∀ k, ¬IsKept b i k) ∧ ∀ k, ¬IsKept b k g)
    (hce : ∀ v v' i x, v' ∈ L.marks v → L.marking.toMark v = .inr i →
      L.marking'.toMark v' = .inl x →
        (b.ends.1 = .inr i ∨ b.ends.2 = .inr i) ∧
          (pointMark (D.saddle b) b.newEnds.1 = .inl x ∨
            pointMark (D.saddle b) b.newEnds.2 = .inl x))
    (hec : ∀ v v' x g, v' ∈ L.marks v → L.marking.toMark v = .inl x →
      L.marking'.toMark v' = .inr g →
        (b.newEnds.1 = .inr g ∨ b.newEnds.2 = .inr g) ∧
          (pointMark D b.ends.1 = .inl x ∨ pointMark D b.ends.2 = .inl x)) :
    L.IsSaddle b := by
  have hall := ne_none_of_card_eq_zero c₀
  have hall' : ∀ c, L.symm.crossings c ≠ none := ne_none_of_card_eq_zero c₁
  have hm := ne_none_of_card_eq_zero k₀
  have hm' : ∀ m, L.symm.marks m ≠ none := ne_none_of_card_eq_zero k₁
  have hid : ∀ c, c ∈ L.crossings c := fun c => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hall c)
    exact (hc c d hd).symm ▸ hd
  have hid' : ∀ c, c ∈ L.symm.crossings c := fun c => (PEquiv.mem_iff_mem _).2 (hid c)
  -- a mark on a free circle of the first diagram
  have place : ∀ v v' i, v' ∈ L.marks v → L.marking.toMark v = .inr i →
      ((b.ends.1 = .inr i ∨ b.ends.2 = .inr i) ∧
          (L.marking'.toMark v' = pointMark (D.saddle b) b.newEnds.1 ∨
            L.marking'.toMark v' = pointMark (D.saddle b) b.newEnds.2)) ∨
        ∃ g, IsKept b i g ∧ L.marking'.toMark v' = .inr g := by
    intro v v' i h hv
    rcases e : L.marking'.toMark v' with x | g
    · exact .inl ((hce v v' i x h hv e).imp_right (Or.imp Eq.symm Eq.symm))
    rcases hcc v v' i g h hv e with hk | ⟨hi, hg⟩
    · exact .inr ⟨g, hk, rfl⟩
    refine .inl ⟨?_, ?_⟩
    · by_contra hne
      obtain ⟨h₁, h₂⟩ := not_or.1 hne
      obtain ⟨l, hl, -, -⟩ := b.exists_point_eq_inr_ne h₁ h₂
      exact hi l ⟨h₁, h₂, hl⟩
    · exact (b.newEnds_eq_inr hg).imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl
  -- a mark on a free circle of the second diagram
  have place' : ∀ v v' g, v' ∈ L.marks v → L.marking'.toMark v' = .inr g →
      (L.marking.toMark v = pointMark D b.ends.1 ∨ L.marking.toMark v = pointMark D b.ends.2) ∨
        ∃ i, IsKept b i g := by
    intro v v' g h hv'
    rcases e : L.marking.toMark v with x | i
    · exact .inl ((hec v v' x g h e hv').2.imp Eq.symm Eq.symm)
    rcases hcc v v' i g h e hv' with hk | ⟨hi, -⟩
    · exact .inr ⟨i, hk⟩
    refine .inl ?_
    by_contra hne
    obtain ⟨h₁, h₂⟩ := not_or.1 hne
    have n₁ : b.ends.1 ≠ .inr i := fun he => h₁ (by rw [he]; rfl)
    have n₂ : b.ends.2 ≠ .inr i := fun he => h₂ (by rw [he]; rfl)
    obtain ⟨l, hl, -, -⟩ := b.exists_point_eq_inr_ne n₁ n₂
    exact hi l ⟨n₁, n₂, hl⟩
  -- images of heads
  have image : ∀ v, L.IsInnerAt v true → ∃ v', v' ∈ L.marks v ∧ L.symm.IsInnerAt v' true :=
    fun v hv =>
      have ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 (hm v)
      ⟨v', hv', (L.isInnerAt_iff hv' true).2 hv⟩
  have preimage : ∀ v', L.symm.IsInnerAt v' true → ∃ v, v' ∈ L.marks v ∧ L.IsInnerAt v true :=
    fun v' hv' => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hm' v')
      have h : v' ∈ L.marks v := (PEquiv.mem_iff_mem _).1 hv
      exact ⟨v, h, (L.isInnerAt_iff h true).1 hv'⟩
  have image_ne : ∀ {v w v' w'}, v' ∈ L.marks v → w' ∈ L.marks w → v ≠ w → v' ≠ w' :=
    fun {v w v' w'} hv hw hne e => hne (L.marks.inj hv (e ▸ hw))
  refine ⟨isPrescribed_of_matched hbd hbd' hall hc (fun i v v' hv h => ?_) hm
    (fun w => iff_of_false (hm' w) (by simp)) (fun z hz => absurd hz List.not_mem_nil) a₀ a₁, ?_⟩
  · rcases place v v' i h hv with ⟨hi, he⟩ | ⟨g, ⟨-, -, hg⟩, he⟩
    · obtain ⟨hp, ho⟩ := b.point_eq_newEnds_fst hi
      rcases he with he | he
      · exact ⟨_, .inl hp.symm, he⟩
      · rcases ho with ho | ho
        · exact ⟨_, .inr ⟨ho, rfl⟩, he⟩
        · exact ⟨_, .inl (ho.symm.trans hp.symm), he⟩
    · exact ⟨_, .inl hg.symm, he⟩
  suffices H : ∃ m₁ m₂ v₁ v₂, m₁ ≠ m₂ ∧ L.IsInnerAt m₁ true ∧ L.IsInnerAt m₂ true ∧
      L.marking.toMark m₁ = pointMark D b.ends.1 ∧ L.marking.toMark m₂ = pointMark D b.ends.2 ∧
      v₁ ≠ v₂ ∧ L.symm.IsInnerAt v₁ true ∧ L.symm.IsInnerAt v₂ true ∧
      L.marking'.toMark v₁ = pointMark (D.saddle b) b.newEnds.1 ∧
      L.marking'.toMark v₂ = pointMark (D.saddle b) b.newEnds.2 by
    obtain ⟨m₁, m₂, v₁, v₂, hne, h₁, h₂, e₁, e₂, hne', h₁', h₂', e₁', e₂'⟩ := H
    exact ⟨hasInnerArcsAt_of_heads hall hne h₁ h₂ e₁ e₂,
      hasInnerArcsAt_of_heads (L := L.symm) hall' hne' h₁' h₂' e₁' e₂'⟩
  clear hcc hce hec hbd hbd'
  cases b with
  | betweenEdges x u hx hu ne inFace =>
    let D' := D.saddle (.betweenEdges x u hx hu ne inFace)
    have hout : ∀ a c, D.isOutgoing a = true → D.isOutgoing c = true → a ≠ D.edge c :=
      fun a c ha hc e => Bool.false_ne_true
        (((D.edge_outgoing c).trans (congrArg not hc)).symm.trans ((congrArg _ e.symm).trans ha))
    have dx : D'.edge (D.edge x) = u := by
      show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge (D.edge x))) = u
      rw [D.edge_edge, Equiv.swap_apply_of_ne_of_ne (hout x x hx hx) (hout x u hx hu),
        Equiv.swap_apply_left]
    have du : D'.edge (D.edge u) = x := by
      show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge (D.edge u))) = x
      rw [D.edge_edge, Equiv.swap_apply_of_ne_of_ne (hout u x hu hx) (hout u u hu hu),
        Equiv.swap_apply_right]
    have ex : D'.edge x = D.edge u := (congrArg D'.edge du.symm).trans (D'.edge_edge _)
    have eu : D'.edge u = D.edge x := (congrArg D'.edge dx.symm).trans (D'.edge_edge _)
    have hx' : markAt D' x = .inl ⟨x, hx⟩ := markAt_of_isOutgoing (D := D') hx
    have hu' : markAt D' u = .inl ⟨u, hu⟩ := markAt_of_isOutgoing (D := D') hu
    have hxD : markAt D x = .inl ⟨x, hx⟩ := markAt_of_isOutgoing hx
    have huD : markAt D u = .inl ⟨u, hu⟩ := markAt_of_isOutgoing hu
    obtain ⟨m₁, h₁, e₁⟩ := exists_head_on_edge hm (x := ⟨x, hx⟩) (hid _) (hid _) (by
      show markAt D' x ≠ markAt D' (D.edge x)
      exact fun e => ne (congrArg Subtype.val (Sum.inl.inj (hx'.symm.trans (e.trans
        (((congrArg (markAt D') eu.symm).trans (markAt_edge D' u)).trans hu'))))))
    obtain ⟨m₂, h₂, e₂⟩ := exists_head_on_edge hm (x := ⟨u, hu⟩) (hid _) (hid _) (by
      show markAt D' u ≠ markAt D' (D.edge u)
      exact fun e => ne.symm (congrArg Subtype.val (Sum.inl.inj (hu'.symm.trans (e.trans
        (((congrArg (markAt D') ex.symm).trans (markAt_edge D' x)).trans hx'))))))
    obtain ⟨v₁, h₁', e₁'⟩ := exists_head_on_edge (L := L.symm) hm'
      (x := (⟨x, hx⟩ : {y // D'.isOutgoing y = true})) (hid' _) (hid' _) (by
      show markAt D x ≠ markAt D (D'.edge x)
      exact fun e => ne (congrArg Subtype.val (Sum.inl.inj (hxD.symm.trans (e.trans
        (((congrArg (markAt D) ex).trans (markAt_edge D u)).trans huD))))))
    obtain ⟨v₂, h₂', e₂'⟩ := exists_head_on_edge (L := L.symm) hm'
      (x := (⟨u, hu⟩ : {y // D'.isOutgoing y = true})) (hid' _) (hid' _) (by
      show markAt D u ≠ markAt D (D'.edge u)
      exact fun e => ne.symm (congrArg Subtype.val (Sum.inl.inj (huD.symm.trans (e.trans
        (((congrArg (markAt D) eu).trans (markAt_edge D x)).trans hxD))))))
    refine ⟨m₁, m₂, v₁, v₂, ?_, h₁, h₂, e₁.trans hxD.symm, e₂.trans huD.symm, ?_, h₁', h₂',
      e₁'.trans hx'.symm, e₂'.trans hu'.symm⟩
    · rintro rfl
      exact ne (congrArg Subtype.val (Sum.inl.inj (e₁.symm.trans e₂)))
    · rintro rfl
      exact ne (congrArg Subtype.val (Sum.inl.inj (e₁'.symm.trans e₂')))
  | edgeCircle x i =>
    let D' := D.saddle (.edgeCircle x i)
    obtain ⟨⟨x₀, hout⟩, hx₀⟩ := exists_markAt_eq x
    have hx₀' : markAt D' x = .inl ⟨x₀, hout⟩ :=
      (markAt_eq_inl_iff (D := D') x ⟨x₀, hout⟩).2 ((markAt_eq_inl_iff x ⟨x₀, hout⟩).1 hx₀)
    have image_i : ∀ v v', v' ∈ L.marks v → L.marking.toMark v = .inr i →
        L.marking'.toMark v' = .inl ⟨x₀, hout⟩ := fun v v' h hv => by
      rcases place v v' i h hv with ⟨-, he | he⟩ | ⟨g, ⟨-, n, -⟩, -⟩
      · exact he.trans hx₀'
      · exact he.trans hx₀'
      · exact absurd rfl n
    obtain ⟨m₂, h₂, e₂⟩ : ∃ m, L.IsInnerAt m true ∧ L.marking.toMark m = .inr i := by
      by_contra hno
      let w := L.marking.firstMark L.circleMarks_pos (.inr i)
      have hw := L.marking.toMark_firstMark L.circleMarks_pos (.inr i)
      obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 (hm w)
      obtain ⟨f, hf⟩ := exists_toMark_eq_inr (L := L.symm)
        (fun j m l hj he hmi => hno ⟨m, isInnerAt_of_arc hj (congrArg Prod.fst he), hmi⟩)
        ((PEquiv.mem_iff_mem _).2 hw') hw
      exact Sum.inl_ne_inr ((image_i w w' hw' hw).symm.trans hf)
    obtain ⟨v₂, hv₂, h₂'⟩ := image m₂ h₂
    have e₂' := image_i m₂ v₂ hv₂ e₂
    obtain ⟨v₁, h₁', e₁', hlast⟩ := exists_lastHead h₂'
    obtain ⟨m₁, hv₁, h₁⟩ := preimage v₁ h₁'
    have e₁ : L.marking.toMark m₁ = .inl ⟨x₀, hout⟩ := by
      refine (toMark_image_of_isLastHead (L := L.symm) (e₁'.trans e₂') (hid' _)
        (fun l hl he => hlast l hl (he.trans e₂'.symm)) ((PEquiv.mem_iff_mem _).2 hv₁)).trans ?_
      show markAt D (D'.edge x₀) = _
      exact (markAt_edge D x₀).trans (markAt_of_isOutgoing hout)
    have hne : m₁ ≠ m₂ := fun e => Sum.inl_ne_inr (e₁.symm.trans ((congrArg _ e).trans e₂))
    exact ⟨m₁, m₂, v₁, v₂, hne, h₁, h₂, e₁.trans hx₀.symm, e₂, image_ne hv₁ hv₂ hne, h₁', h₂',
      (e₁'.trans e₂').trans hx₀'.symm, e₂'.trans hx₀'.symm⟩
  | onEdge x =>
    let D' := D.saddle (.onEdge x)
    let last : Fin D'.numFreeCircles := Fin.last D.numFreeCircles
    obtain ⟨⟨x₀, hout⟩, hx₀⟩ := exists_markAt_eq x
    have hx₀' : markAt D' x = .inl ⟨x₀, hout⟩ :=
      (markAt_eq_inl_iff (D := D') x ⟨x₀, hout⟩).2 ((markAt_eq_inl_iff x ⟨x₀, hout⟩).1 hx₀)
    have preimage_last : ∀ v v', v' ∈ L.marks v → L.marking'.toMark v' = .inr last →
        L.marking.toMark v = .inl ⟨x₀, hout⟩ := fun v v' h hv' => by
      rcases place' v v' last h hv' with (he | he) | ⟨k, -, -, hk⟩
      · exact he.trans hx₀
      · exact he.trans hx₀
      · exact absurd (Sum.inr.inj hk) (Fin.castSucc_ne_last k)
    obtain ⟨v₂, h₂', e₂'⟩ : ∃ v, L.symm.IsInnerAt v true ∧ L.marking'.toMark v = .inr last := by
      by_contra hno
      let w' := L.marking'.firstMark L.circleMarks_pos' (.inr last)
      have hw' := L.marking'.toMark_firstMark L.circleMarks_pos' (.inr last)
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hm' w')
      have hww : w' ∈ L.marks w := (PEquiv.mem_iff_mem _).1 hw
      obtain ⟨f, hf⟩ := exists_toMark_eq_inr (L := L)
        (fun j m l hj he hmi => hno ⟨m, isInnerAt_of_arc hj (congrArg Prod.fst he), hmi⟩) hww hw'
      exact Sum.inl_ne_inr ((preimage_last w w' hww hw').symm.trans hf)
    obtain ⟨m₂, hv₂, h₂⟩ := preimage v₂ h₂'
    have e₂ := preimage_last m₂ v₂ hv₂ e₂'
    obtain ⟨m₁, h₁, e₁, hlast⟩ := exists_lastHead h₂
    obtain ⟨v₁, hv₁, h₁'⟩ := image m₁ h₁
    have e₁' : L.marking'.toMark v₁ = .inl ⟨x₀, hout⟩ := by
      refine (toMark_image_of_isLastHead (e₁.trans e₂) (hid _)
        (fun l hl he => hlast l hl (he.trans e₂.symm)) hv₁).trans ?_
      show markAt D' (D'.edge x₀) = _
      exact (markAt_edge D' x₀).trans (markAt_of_isOutgoing (D := D') hout)
    have hne : v₁ ≠ v₂ := fun e => Sum.inl_ne_inr (e₁'.symm.trans ((congrArg _ e).trans e₂'))
    refine ⟨m₁, m₂, v₁, v₂, fun e => hne ?_, h₁, h₂, (e₁.trans e₂).trans hx₀.symm,
      e₂.trans hx₀.symm, hne, h₁', h₂', e₁'.trans hx₀'.symm, e₂'⟩
    exact Option.some.inj (hv₁.symm.trans (e ▸ hv₂))
  | betweenCircles i j ne =>
    let D' := D.saddle (.betweenCircles i j ne)
    let g : Fin D'.numFreeCircles := skipEquiv j ⟨i, ne⟩
    have image_ij : ∀ v v' k, (k = i ∨ k = j) → v' ∈ L.marks v → L.marking.toMark v = .inr k →
        L.marking'.toMark v' = .inr g := fun v v' k hk h hv => by
      rcases place v v' k h hv with ⟨-, he | he⟩ | ⟨l, ⟨n₁, n₂, -⟩, -⟩
      · exact he
      · exact he
      · rcases hk with rfl | rfl
        · exact absurd rfl n₁
        · exact absurd rfl n₂
    have head : ∀ k k', (k = i ∨ k = j) → (k' = i ∨ k' = j) → k ≠ k' →
        ∃ m, L.IsInnerAt m true ∧ L.marking.toMark m = .inr k := by
      intro k k' hk hk' hkk
      by_contra hno
      let v := L.marking.firstMark L.circleMarks_pos (.inr k)
      let w := L.marking.firstMark L.circleMarks_pos (.inr k')
      have hv := L.marking.toMark_firstMark L.circleMarks_pos (.inr k)
      have hw := L.marking.toMark_firstMark L.circleMarks_pos (.inr k')
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 (hm v)
      obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 (hm w)
      obtain ⟨u, hu, hu'⟩ := exists_mem_on_circle hv' hv (image_ij v v' k hk hv' hv)
        (fun m hm hmk => hno ⟨m, hm, hmk⟩) (image_ij w w' k' hk' hw' hw)
      obtain rfl : u = w := L.marks.inj hu hw'
      exact hkk (Sum.inr.inj (hu'.symm.trans hw))
    obtain ⟨m₁, h₁, e₁⟩ := head i j (.inl rfl) (.inr rfl) ne
    obtain ⟨m₂, h₂, e₂⟩ := head j i (.inr rfl) (.inl rfl) ne.symm
    obtain ⟨v₁, hv₁, h₁'⟩ := image m₁ h₁
    obtain ⟨v₂, hv₂, h₂'⟩ := image m₂ h₂
    have hne : m₁ ≠ m₂ := fun e => ne (Sum.inr.inj (e₁.symm.trans ((congrArg _ e).trans e₂)))
    exact ⟨m₁, m₂, v₁, v₂, hne, h₁, h₂, e₁, e₂, image_ne hv₁ hv₂ hne, h₁', h₂',
      image_ij m₁ v₁ i (.inl rfl) hv₁ e₁, image_ij m₂ v₂ j (.inr rfl) hv₂ e₂⟩
  | onCircle i =>
    let D' := D.saddle (.onCircle i)
    let g₁ : Fin D'.numFreeCircles := Fin.castSucc i
    let g₂ : Fin D'.numFreeCircles := Fin.last D.numFreeCircles
    have hg : g₁ ≠ g₂ := Fin.castSucc_ne_last i
    have preimage_g : ∀ v v' g, (g = g₁ ∨ g = g₂) → v' ∈ L.marks v →
        L.marking'.toMark v' = .inr g → L.marking.toMark v = .inr i := fun v v' g hgg h hv' => by
      rcases place' v v' g h hv' with (he | he) | ⟨k, n, -, hk⟩
      · exact he
      · exact he
      · have hk' : (Fin.castSucc k : Fin (D.numFreeCircles + 1)) = g := Sum.inr.inj hk
        rcases hgg with rfl | rfl
        · exact absurd (congrArg Sum.inr (Fin.castSucc_injective _ hk').symm) n
        · exact absurd hk' (Fin.castSucc_ne_last k)
    have head : ∀ g g', (g = g₁ ∨ g = g₂) → (g' = g₁ ∨ g' = g₂) → g ≠ g' →
        ∃ v, L.symm.IsInnerAt v true ∧ L.marking'.toMark v = .inr g := by
      intro g g' hgg hgg' hne
      by_contra hno
      let v' := L.marking'.firstMark L.circleMarks_pos' (.inr g)
      let w' := L.marking'.firstMark L.circleMarks_pos' (.inr g')
      have hv' := L.marking'.toMark_firstMark L.circleMarks_pos' (.inr g)
      have hw' := L.marking'.toMark_firstMark L.circleMarks_pos' (.inr g')
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hm' v')
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hm' w')
      obtain ⟨u, hu, hu'⟩ := exists_mem_on_circle (L := L.symm) hv hv'
        (preimage_g v v' g hgg ((PEquiv.mem_iff_mem _).1 hv) hv')
        (fun m hm hmk => hno ⟨m, hm, hmk⟩)
        (preimage_g w w' g' hgg' ((PEquiv.mem_iff_mem _).1 hw) hw')
      obtain rfl : u = w' := L.symm.marks.inj hu hw
      exact hne (Sum.inr.inj (hu'.symm.trans hw'))
    obtain ⟨v₁, h₁', e₁'⟩ := head g₁ g₂ (.inl rfl) (.inr rfl) hg
    obtain ⟨v₂, h₂', e₂'⟩ := head g₂ g₁ (.inr rfl) (.inl rfl) hg.symm
    obtain ⟨m₁, hv₁, h₁⟩ := preimage v₁ h₁'
    obtain ⟨m₂, hv₂, h₂⟩ := preimage v₂ h₂'
    have hne : v₁ ≠ v₂ := fun e => hg (Sum.inr.inj (e₁'.symm.trans ((congrArg _ e).trans e₂')))
    refine ⟨m₁, m₂, v₁, v₂, fun e => hne ?_, h₁, h₂, preimage_g m₁ v₁ g₁ (.inl rfl) hv₁ e₁',
      preimage_g m₂ v₂ g₂ (.inr rfl) hv₂ e₂', hne, h₁', h₂', e₁', e₂'⟩
    exact Option.some.inj (hv₁.symm.trans (e ▸ hv₂))

end Saddle

end LinkHomology.KhovanovRozansky.DiagramMatching

end Canon

end
