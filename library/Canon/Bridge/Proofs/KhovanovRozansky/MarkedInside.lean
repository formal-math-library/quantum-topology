import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.KhovanovRozansky.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Circles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Ends
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Pairing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MadeBy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Saddles

/-!
# Faces inside prescribed matchings

What a Reidemeister move has inside one of its diagrams is a face: corners, sides, and one mark
on each side.  This is read off a prescribed matching and carried along dressing to the matching
of the marked diagrams.

## Main definitions

* `Canon.LinkHomology.KhovanovRozansky.DiagramMatching.HasFace`: a face with its marks is inside.

## Main results

* `DiagramMatching.HasFace.of_orbit`, `HasFace.dress`, `HasFace.dress_symm`;
* `Canon.Bridge.KhovanovRozansky.boundsFace_discMatching`.
-/

noncomputable section

open MvPolynomial

namespace Canon

namespace LinkHomology.KhovanovRozansky

variable {D D' S T : LinkDiagram}

/-- Two slots have one edge when they are equal or the ends of an edge. -/
theorem markAt_eq_markAt_iff (x y : Fin D.numCrossings × Fin 4) :
    markAt D x = markAt D y ↔ x = y ∨ x = D.edge y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_markAt_eq y
    rcases (markAt_eq_inl_iff y z).1 hz with e | e <;>
      rcases (markAt_eq_inl_iff x z).1 (h.trans hz) with e' | e'
    all_goals
      first
      | exact .inl (e'.symm.trans e)
      | exact .inl (D.edge.injective (e'.symm.trans e))
      | exact .inr (e'.symm.trans e)
      | exact .inr (by rw [← e, e', D.edge_edge])
  · rintro (rfl | rfl)
    exacts [rfl, markAt_edge D y]

/-- A subtype of the values of an injective family has as many elements as the family. -/
theorem card_subtype_eq_of_injective {α : Type*} {k : ℕ} {f : Fin k → α}
    (hf : Function.Injective f) {p : α → Prop} (h : ∀ a, p a ↔ ∃ i, f i = a) :
    Nat.card {a // p a} = k := by
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans (Equiv.ofInjective f hf).symm),
    Nat.card_fin]

namespace DiagramMatching

variable (L : DiagramMatching D D')

/-- Going round a face with corner after corner: along the edge and on to the next slot. -/
abbrev faceStep (D : LinkDiagram) : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
  fun x => D.turn (D.edge x)

/-- What is inside the first diagram is a face with `k` corners: its crossings and one mark on
each side. -/
def HasFace (k : ℕ) : Prop :=
  (Nat.card {c // L.crossings c = none} = k ∧ Nat.card {j // L.arcs j = none} = 0 ∧
    Nat.card {m // L.marks m = none} = k) ∧
  ∃ x, (faceStep D)^[k] x = x ∧
    (∀ i < k, L.crossings ((faceStep D)^[i] x).1 = none ∧
      ∀ m, L.marking.slotVariable ((faceStep D)^[i] x) = X m → L.marks m = none) ∧
    Set.InjOn (fun i => ((faceStep D)^[i] x).1) (Set.Iio k)

/-- A closed walk round a face through different crossings is inside when the crossings inside are
its corners and the marks inside are those on its sides, one on each. -/
theorem HasFace.of_orbit {k : ℕ} {x : Fin D.numCrossings × Fin 4}
    (hper : (faceStep D)^[k] x = x)
    (hinj : Set.InjOn (fun i => ((faceStep D)^[i] x).1) (Set.Iio k))
    (hc : ∀ c, L.crossings c = none ↔ ∃ i < k, ((faceStep D)^[i] x).1 = c)
    (harcs : Nat.card {j // L.arcs j = none} = 0)
    (hm : ∀ m, L.marks m = none ↔
      ∃ i < k, L.marking.toMark m = markAt D ((faceStep D)^[i] x))
    (hone : ∀ i < k, ∀ m l, L.marking.toMark m = markAt D ((faceStep D)^[i] x) →
      L.marking.toMark l = markAt D ((faceStep D)^[i] x) → m = l) :
    L.HasFace k := by
  classical
  have hsucc : ∀ j < k, ∃ i < k, (faceStep D)^[i] x = faceStep D ((faceStep D)^[j] x) := by
    intro j hj
    by_cases h : j + 1 < k
    · exact ⟨j + 1, h, Function.iterate_succ_apply' ..⟩
    · refine ⟨0, by omega, ?_⟩
      rw [← Function.iterate_succ_apply' (faceStep D), show j.succ = k by omega, hper]
      rfl
  -- the sides are different edges
  have hne : ∀ i < k, ∀ j < k,
      markAt D ((faceStep D)^[i] x) = markAt D ((faceStep D)^[j] x) → i = j := by
    intro i hi j hj h
    rcases (markAt_eq_markAt_iff _ _).1 h with e | e
    · exact hinj hi hj (congrArg Prod.fst e)
    · obtain ⟨l, hl, hl'⟩ := hsucc j hj
      have e' : (faceStep D)^[l] x = D.turn ((faceStep D)^[i] x) := hl'.trans (congrArg D.turn e).symm
      have he : ((faceStep D)^[l] x).1 = ((faceStep D)^[i] x).1 := by rw [e']; rfl
      obtain rfl := hinj hl hi he
      exact absurd (congrArg Prod.snd e')
        (fun h => (by decide : ∀ s : Fin 4, s ≠ s + 1) _ h)
  refine ⟨⟨card_subtype_eq_of_injective (f := fun i : Fin k => ((faceStep D)^[i] x).1)
      (fun i j h => Fin.ext (hinj i.2 j.2 h)) fun c => ?_, harcs, ?_⟩, x, hper, fun i hi =>
      ⟨(hc _).2 ⟨i, hi, rfl⟩,
        fun m h => (hm m).2 ⟨i, hi, LinkMarking.toMark_of_slotVariable h⟩⟩, hinj⟩
  · rw [hc]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩
  · choose f hf using fun i : Fin k =>
      L.marking.exists_endVariable_eq (.inl ((faceStep D)^[i] x))
    have hf' : ∀ i, L.marking.toMark (f i) = markAt D ((faceStep D)^[i] x) := fun i =>
      LinkMarking.toMark_of_slotVariable (hf i)
    refine card_subtype_eq_of_injective (f := f)
      (fun i j h => Fin.ext (hne i i.2 j j.2 ((hf' i).symm.trans ((congrArg _ h).trans (hf' j)))))
      fun m => ?_
    rw [hm]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, hone i hi _ _ (hf' ⟨i, hi⟩) e⟩,
      fun ⟨i, e⟩ => ⟨i, i.2, e ▸ hf' i⟩⟩

/-- A face goes along a relabelling of marks that follows one of the crossings. -/
theorem HasFace.of_relabelling {A A' B B' : LinkDiagram} {L : DiagramMatching A B}
    {L' : DiagramMatching A' B'} {k : ℕ} (h : L.HasFace k)
    (R : Marking.Relabelling L.marking L'.marking) (e : A.Relabelling A')
    (he : ∀ c, LinkMarking.crossingEquiv R c = e.crossing c)
    (hc : ∀ c, L'.crossings (LinkMarking.crossingEquiv R c) = none ↔ L.crossings c = none)
    (hm : ∀ m, L'.marks (R.mark m) = none ↔ L.marks m = none)
    (ha : ∀ j, L'.arcs (R.arc j) = none ↔ L.arcs j = none) : L'.HasFace k := by
  obtain ⟨⟨c₀, a₀, k₀⟩, x, hper, hin, hinj⟩ := h
  have hsemi : Function.Semiconj (Prod.map e.crossing id) (faceStep A) (faceStep A') := fun y => by
    show Prod.map e.crossing id (A.turn (A.edge y)) = A'.turn (A'.edge (Prod.map e.crossing id y))
    rw [← e.edge_eq]
    rfl
  have hit : ∀ i, (faceStep A')^[i] (Prod.map e.crossing id x) =
      Prod.map e.crossing id ((faceStep A)^[i] x) := fun i =>
    ((hsemi.iterate_right i).eq x).symm
  refine ⟨⟨(Nat.card_congr ((LinkMarking.crossingEquiv R).subtypeEquiv
      fun c => (hc c).symm)).symm.trans c₀,
    (Nat.card_congr (R.arc.subtypeEquiv fun j => (ha j).symm)).symm.trans a₀,
    (Nat.card_congr (R.mark.subtypeEquiv fun m => (hm m).symm)).symm.trans k₀⟩,
    Prod.map e.crossing id x, (hit k).trans (congrArg _ hper), fun i hi => ?_,
    fun i hi j hj hij => hinj hi hj ?_⟩
  · rw [hit]
    refine ⟨(congrArg L'.crossings (he _)).symm.trans ((hc _).2 (hin i hi).1), fun m hmv => ?_⟩
    obtain ⟨m₀, m₁, hm₀, e₀, e₁⟩ := (LinkMarking.replacementOf L.circleMarks_pos
      L'.circleMarks_pos R).slot_eq ((faceStep A)^[i] x).1 _ rfl ((faceStep A)^[i] x).2
    obtain rfl : R.mark m₀ = m₁ := Option.some.inj hm₀
    have hslot : L'.marking.slotVariable (Prod.map e.crossing id ((faceStep A)^[i] x)) =
        X (R.mark m₀) := (congrArg (fun c => L'.marking.slotVariable (c, _)) (he _)).symm.trans e₁
    obtain rfl := X_injective (hmv.symm.trans hslot)
    exact (hm m₀).2 ((hin i hi).2 m₀ e₀)
  · simp only [hit] at hij
    exact e.crossing.injective hij

variable (pre : D.Relabelling S) (post : T.Relabelling D') (K : DiagramMatching S T)

/-- Dressing keeps a face inside the first diagram. -/
theorem HasFace.dress {k : ℕ} (hK : K.HasFace k) :
    (DiagramMatching.dress pre post K).HasFace k :=
  hK.of_relabelling (preRelabelling pre K) pre.inverse (fun _ => rfl)
    (fun c => eq_none_iff_of_mem_iff (mem_crossings_dress' pre post K) c)
    (dress_marks_eq_none pre post K) (dress_arcs_eq_none pre post K)

/-- Dressing keeps a face inside the second diagram. -/
theorem HasFace.dress_symm {k : ℕ} (hK : K.symm.HasFace k) :
    (DiagramMatching.dress pre post K).symm.HasFace k :=
  hK.of_relabelling (L' := (DiagramMatching.dress pre post K).symm) (postRelabelling post K) post
    (fun _ => rfl) (fun c => symm_eq_none_iff_of_mem_iff (mem_crossings_dress' pre post K) c)
    (dress_marks_symm_eq_none pre post K) (dress_arcs_symm_eq_none pre post K)

/-- The mark at a slot after dressing, in the first diagram. -/
theorem slotVariable_dress {x : Fin S.numCrossings × Fin 4} {m : K.marking.InternalMark}
    (h : K.marking.slotVariable x = X m) :
    (DiagramMatching.dress pre post K).marking.slotVariable (pre.crossing.symm x.1, x.2) =
      X ((preRelabelling pre K).mark m) := by
  obtain ⟨m₀, m₁, hm, e₀, e₁⟩ := (LinkMarking.replacementOf K.circleMarks_pos
    (DiagramMatching.dress pre post K).circleMarks_pos (preRelabelling pre K)).slot_eq x.1 _ rfl x.2
  obtain rfl : (preRelabelling pre K).mark m₀ = m₁ := Option.some.inj hm
  obtain rfl := X_injective (h.symm.trans e₀)
  exact e₁

/-- The mark at a slot after dressing, in the second diagram. -/
theorem slotVariable_dress' {x : Fin T.numCrossings × Fin 4} {m : K.marking'.InternalMark}
    (h : K.marking'.slotVariable x = X m) :
    (DiagramMatching.dress pre post K).marking'.slotVariable (post.crossing x.1, x.2) =
      X ((postRelabelling post K).mark m) := by
  obtain ⟨m₀, m₁, hm, e₀, e₁⟩ := (LinkMarking.replacementOf K.circleMarks_pos'
    (DiagramMatching.dress pre post K).circleMarks_pos'
    (postRelabelling post K)).slot_eq x.1 _ rfl x.2
  obtain rfl : (postRelabelling post K).mark m₀ = m₁ := Option.some.inj hm
  obtain rfl := X_injective (h.symm.trans e₀)
  exact e₁

variable {L} {S₀ : Finset (Fin D.numCrossings)} {old : Fin D.numCrossings → Fin D'.numCrossings}
  {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
  {sides : List (Fin D.numCrossings × Fin 4)} {sides' : List (Fin D'.numCrossings × Fin 4)}
  {k k' : ℕ}

/-- The crossings inside are those taken out. -/
theorem IsPrescribed.crossings_eq_none_iff {p q} (h : L.IsPrescribed S₀ old point p q k k')
    (c : Fin D.numCrossings) : L.crossings c = none ↔ c ∈ S₀ := by
  rw [Option.eq_none_iff_forall_not_mem]
  exact ⟨fun hc => by_contra fun hS => hc _ ((h.1 c _).2 ⟨hS, rfl⟩),
    fun hS c' hc' => ((h.1 c c').1 hc').1 hS⟩

/-- The crossings inside the second diagram are those that are no images of crossings outside. -/
theorem IsPrescribed.symm_crossings_eq_none_iff {p q} (h : L.IsPrescribed S₀ old point p q k k')
    (c' : Fin D'.numCrossings) :
    L.crossings.symm c' = none ↔ ∀ c, c ∉ S₀ → old c ≠ c' := by
  rw [Option.eq_none_iff_forall_not_mem]
  exact forall_congr' fun c => by rw [PEquiv.mem_iff_mem, h.1, not_and]

theorem IsPrescribed.marks_eq_none_iff
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k k')
    (m : L.marking.InternalMark) :
    L.marks m = none ↔ ∃ y ∈ sides, L.marking.toMark m = markAt D y := by
  rw [h.2.2.2.2.1]
  simp only [List.mem_map, exists_exists_and_eq_and, LinkMarking.markLiesOn_iff]
  rfl

theorem IsPrescribed.symm_marks_eq_none_iff
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k k')
    (m : L.marking'.InternalMark) :
    L.marks.symm m = none ↔ ∃ y ∈ sides', L.marking'.toMark m = markAt D' y := by
  rw [h.2.2.2.2.2.1]
  simp only [List.mem_map, exists_exists_and_eq_and, LinkMarking.markLiesOn_iff]
  rfl

/-- A slot has its mark inside exactly at the sides. -/
theorem IsPrescribed.slot_eq_none_iff
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k k')
    {x : Fin D.numCrossings × Fin 4} {m : L.marking.InternalMark}
    (hx : L.marking.slotVariable x = X m) :
    L.marks m = none ↔ x ∈ sides ∨ D.edge x ∈ sides := by
  rw [h.marks_eq_none_iff, LinkMarking.toMark_of_slotVariable hx]
  simp only [markAt_eq_markAt_iff]
  exact ⟨fun ⟨y, hy, e⟩ => e.imp (fun e => by rwa [e]) fun e => by rwa [e, D.edge_edge],
    fun h => h.elim (fun h => ⟨x, h, .inl rfl⟩) fun h => ⟨_, h, .inr (D.edge_edge x).symm⟩⟩

/-- A slot of the second diagram has its mark inside exactly at the sides. -/
theorem IsPrescribed.symm_slot_eq_none_iff
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k k')
    {x : Fin D'.numCrossings × Fin 4} {m : L.marking'.InternalMark}
    (hx : L.marking'.slotVariable x = X m) :
    L.marks.symm m = none ↔ x ∈ sides' ∨ D'.edge x ∈ sides' := by
  rw [h.symm_marks_eq_none_iff, LinkMarking.toMark_of_slotVariable hx]
  simp only [markAt_eq_markAt_iff]
  exact ⟨fun ⟨y, hy, e⟩ => e.imp (fun e => by rwa [e]) fun e => by rwa [e, D'.edge_edge],
    fun h => h.elim (fun h => ⟨x, h, .inl rfl⟩) fun h => ⟨_, h, .inr (D'.edge_edge x).symm⟩⟩

/-- The face of a prescribed matching inside the first diagram. -/
theorem IsPrescribed.hasFace
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) 0 k') {n : ℕ}
    {x : Fin D.numCrossings × Fin 4} (hper : (faceStep D)^[n] x = x)
    (hinj : Set.InjOn (fun i => ((faceStep D)^[i] x).1) (Set.Iio n))
    (hc : ∀ c, c ∈ S₀ ↔ ∃ i < n, ((faceStep D)^[i] x).1 = c)
    (hsides : ∀ y, (y ∈ sides ∨ D.edge y ∈ sides) ↔
      ∃ i < n, y = (faceStep D)^[i] x ∨ y = D.edge ((faceStep D)^[i] x)) :
    L.HasFace n := by
  refine .of_orbit L hper hinj (fun c => (h.crossings_eq_none_iff c).trans (hc c))
    h.2.2.2.2.2.2.2.2.1 (fun m => (h.marks_eq_none_iff m).trans ⟨fun ⟨y, hy, e⟩ => ?_, ?_⟩)
    fun i hi m l hm hl => ?_
  · obtain ⟨i, hi, hy'⟩ := (hsides y).1 (.inl hy)
    exact ⟨i, hi, e.trans ((markAt_eq_markAt_iff _ _).2 hy')⟩
  · rintro ⟨i, hi, e⟩
    rcases (hsides _).2 ⟨i, hi, .inl rfl⟩ with h' | h'
    exacts [⟨_, h', e⟩, ⟨_, h', e.trans (markAt_edge D _).symm⟩]
  · rcases (hsides _).2 ⟨i, hi, .inl rfl⟩ with h' | h'
    · exact h.2.2.2.2.2.2.1 _ (List.mem_map.2 ⟨_, h', rfl⟩) m l
        ((LinkMarking.markLiesOn_iff _ m _).2 hm) ((LinkMarking.markLiesOn_iff _ l _).2 hl)
    · exact h.2.2.2.2.2.2.1 _ (List.mem_map.2 ⟨_, h', rfl⟩) m l
        ((LinkMarking.markLiesOn_iff _ m _).2 (hm.trans (markAt_edge D _).symm))
        ((LinkMarking.markLiesOn_iff _ l _).2 (hl.trans (markAt_edge D _).symm))

/-- The face of a prescribed matching inside the second diagram. -/
theorem IsPrescribed.hasFace_symm
    (h : L.IsPrescribed S₀ old point (sides.map .inl) (sides'.map .inl) k 0) {n : ℕ}
    {x : Fin D'.numCrossings × Fin 4} (hper : (faceStep D')^[n] x = x)
    (hinj : Set.InjOn (fun i => ((faceStep D')^[i] x).1) (Set.Iio n))
    (hc : ∀ c', (∀ c, c ∉ S₀ → old c ≠ c') ↔ ∃ i < n, ((faceStep D')^[i] x).1 = c')
    (hsides : ∀ y, (y ∈ sides' ∨ D'.edge y ∈ sides') ↔
      ∃ i < n, y = (faceStep D')^[i] x ∨ y = D'.edge ((faceStep D')^[i] x)) :
    L.symm.HasFace n := by
  refine .of_orbit L.symm hper hinj (fun c => (h.symm_crossings_eq_none_iff c).trans (hc c))
    h.2.2.2.2.2.2.2.2.2 (fun m => (h.symm_marks_eq_none_iff m).trans ⟨fun ⟨y, hy, e⟩ => ?_, ?_⟩)
    fun i hi m l hm hl => ?_
  · obtain ⟨i, hi, hy'⟩ := (hsides y).1 (.inl hy)
    exact ⟨i, hi, e.trans ((markAt_eq_markAt_iff _ _).2 hy')⟩
  · rintro ⟨i, hi, e⟩
    rcases (hsides _).2 ⟨i, hi, .inl rfl⟩ with h' | h'
    exacts [⟨_, h', e⟩, ⟨_, h', e.trans (markAt_edge D' _).symm⟩]
  · rcases (hsides _).2 ⟨i, hi, .inl rfl⟩ with h' | h'
    · exact h.2.2.2.2.2.2.2.1 _ (List.mem_map.2 ⟨_, h', rfl⟩) m l
        ((LinkMarking.markLiesOn_iff _ m _).2 hm) ((LinkMarking.markLiesOn_iff _ l _).2 hl)
    · exact h.2.2.2.2.2.2.2.1 _ (List.mem_map.2 ⟨_, h', rfl⟩) m l
        ((LinkMarking.markLiesOn_iff _ m _).2 (hm.trans (markAt_edge D' _).symm))
        ((LinkMarking.markLiesOn_iff _ l _).2 (hl.trans (markAt_edge D' _).symm))

end DiagramMatching

end LinkHomology.KhovanovRozansky

namespace Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (DiagramMatching)
open _root_.KhovanovRozansky (DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}

/-- A face inside the translated diagram is one inside the diagram. -/
theorem boundsFace_discMatching {k : ℕ} {h₁ h₂ h₃ h₄ h₅}
    (h : DiagramMatching.HasFace (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ k) :
    (discMatching m m' σ τ α).BoundsFace k := by
  obtain ⟨hcount, x, hper, hin, hinj⟩ := h
  have hsemi : Function.Semiconj (X.1.slotDart X.2)
      (DiagramMatching.faceStep (X.1.toLinkDiagram X.2)) (fun d => X.1.rot (X.1.edge d)) :=
    fun y => by
      exact (X.1.slotDart_turn X.2 _).trans
        (congrArg X.1.rot (X.1.slotDart_toLinkDiagram_edge X.2 y))
  have hit : ∀ i, (fun d => X.1.rot (X.1.edge d))^[i] (X.1.slotDart X.2 x) =
      X.1.slotDart X.2 ((DiagramMatching.faceStep (X.1.toLinkDiagram X.2))^[i] x) := fun i =>
    ((hsemi.iterate_right i).eq x).symm
  refine ⟨hasInside_discMatching_iff.2 hcount, X.1.slotDart X.2 x,
    (hit k).trans (congrArg _ hper), fun i hi => ⟨?_, ?_⟩, fun i hi j hj hij => hinj hi hj ?_⟩
  · refine positionMatching_crossing_eq_none.2 ?_
    rw [hit]
    exact (hin i hi).1
  · refine markMatching_eq_none.2 ((hin i hi).2 _ ?_)
    rw [hit]
    exact markAt_slotDart m _
  · simp only [hit] at hij
    exact hij

/-- A face inside the translated second diagram is one inside the second diagram. -/
theorem boundsFace_symm_discMatching {k : ℕ} {h₁ h₂ h₃ h₄ h₅}
    (h : (DiagramMatching.symm (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).HasFace k) :
    (discMatching m m' σ τ α).symm.BoundsFace k := by
  rw [symm_discMatching]
  exact boundsFace_discMatching h

end Bridge.KhovanovRozansky

end Canon

end
