/-
A crossing behind the ends of a tangle with labels of the upper ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Extension

/-!
# A crossing behind

A crossing is added between the third end and the fourth one, behind what is there: in the state
graph its edge follows the old tangle.  The old circle at these ends becomes private.  The node at
the first old end may be a placeholder for the one outside, which serves to close a negative
tangle.

Route: Futer–Kalfagianni–Purcell, chapter 8.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.BehindStep`: labels before and after a crossing behind.

## Main results

* `SkeinStructure.Guts.UpperTangle.IsCertified.behind`
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Relation Sum

variable {T T' : TangleB.PD 2 2} {E : Fin 4 → Fin 2 ⊕ Fin 2}

/-- The pattern after a crossing behind. -/
def Shape.behind : Shape → Shape
  | .parallel => .series
  | _ => .general

/-- In a pattern with the last crossing behind, the nodes of the boundary differ as needed. -/
theorem Boundary.behind_facts {B : Boundary} {s : Shape} {A : Finset ℕ}
    (hB : B.Fits s.behind A) : [B.first, B.third, B.firstIn, B.thirdIn].Nodup ∧
      (∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn], B.secondOut ≠ v ∧ B.fourthOut ≠ v) ∧
      (s = .parallel → B.fourthOut = B.secondOut) ∧
      (s ≠ .parallel → B.fourthOut ≠ B.secondOut) := by
  have hn := hB.nodup
  have ht := hB.ties
  cases s <;> simp [Shape.behind, Boundary.Ties, Boundary.nodes] at hn ht ⊢
  · simp [ht, hn, Ne.symm hn.1.2.2.2, Ne.symm hn.2.1.2.2, Ne.symm hn.2.2.1.2, Ne.symm hn.2.2.2]
  all_goals
    simp [hn, Ne.symm hn.1.2.2.2.1, Ne.symm hn.1.2.2.2.2, Ne.symm hn.2.1.2.2.1,
      Ne.symm hn.2.1.2.2.2, Ne.symm hn.2.2.1.2.1, Ne.symm hn.2.2.1.2.2, Ne.symm hn.2.2.2.1.1,
      Ne.symm hn.2.2.2.1.2, Ne.symm hn.2.2.2.2]

/-- The boundary of the old tangle at a crossing behind. -/
def Boundary.inner (B : Boundary) (p E' r' y : ℕ) : Boundary :=
  { B with
    third := B.fourthOut, firstIn := p, thirdIn := B.third, fourthOut := y, faceE := E',
    circleR := r' }

/-- The situation at a crossing behind: the labels `g` of the old tangle with a private face `E'`
and a private circle `r'`, and their extension `f`, in which the node `p` is `B.firstIn`. -/
structure BehindStep (X : Extension T T' (E 3) (E 2) 0 1 3 2) (A A' : Finset ℕ) (B : Boundary)
    (p E' r' y : ℕ) (g : Labels T) (f : Labels T') (Fr' Fr : Finset ℕ) : Prop where
  bijective : Function.Bijective E
  cert : IsCertificate E A' (B.inner p E' r' y) g Fr'
  mem : B.first ∈ A ∧ B.third ∈ A ∧ B.firstIn ∈ A ∧ B.thirdIn ∈ A ∧ B.secondOut ∈ A ∧
    B.fourthOut ∈ A
  mem_labels : B.faceN ∈ A ∧ B.faceW ∈ A ∧ B.faceS ∈ A ∧ B.faceE ∈ A ∧ B.circleL ∈ A ∧
    B.circleR ∈ A
  faces_ne : B.faceN ≠ B.faceS
  subset : A ⊆ A'
  fresh : r' ∉ A ∧ r' ∈ A'
  subst_ne : B.first ≠ p ∧ B.third ≠ p ∧ B.secondOut ≠ p ∧ B.fourthOut ≠ p
  near_y : Near B Fr y
  disjoint : Disjoint Fr A
  frame : Fr' ⊆ Fr ∧ r' ∈ Fr ∧ A' ∪ Fr' ⊆ A ∪ Fr
  map_face : ∀ x, f.face (X.map x) = g.face x
  map_circle : ∀ x, f.circle (X.map x) = g.circle x
  map_value : ∀ x, f.value (X.map x) = if g.value x = p then B.firstIn else g.value x
  face_new : f.face (slot T' X.new 0) = E' ∧ f.face (slot T' X.new 1) = B.faceS ∧
    f.face (slot T' X.new 2) = B.faceE ∧ f.face (slot T' X.new 3) = B.faceN
  circle_new : f.circle (slot T' X.new 0) = r' ∧ f.circle (slot T' X.new 1) = r' ∧
    f.circle (slot T' X.new 2) = B.circleR ∧ f.circle (slot T' X.new 3) = B.circleR
  value_new : f.value (slot T' X.new 0) = B.fourthOut ∧ f.value (slot T' X.new 1) = B.third ∧
    f.value (slot T' X.new 2) = B.third ∧ f.value (slot T' X.new 3) = B.fourthOut
  third : f.face (inr (E 2)) = B.faceS ∧ f.circle (inr (E 2)) = B.circleR ∧
    f.value (inr (E 2)) = B.thirdIn
  fourth : f.face (inr (E 3)) = B.faceE ∧ f.circle (inr (E 3)) = B.circleR ∧
    f.value (inr (E 3)) = B.third

namespace BehindStep

variable {X : Extension T T' (E 3) (E 2) 0 1 3 2} {A A' : Finset ℕ} {B : Boundary}
  {p E' r' y : ℕ} {g : Labels T} {f : Labels T'} {Fr' Fr : Finset ℕ}

/-- The other ends are old. -/
theorem map_other (h : BehindStep X A A' B p E' r' y g f Fr' Fr) :
    inr (E 0) = X.map (inr (E 0)) ∧ inr (E 1) = X.map (inr (E 1)) := by
  constructor <;> refine (X.map_end _ ?_ ?_).symm <;> simp [h.bijective.injective.eq_iff]

/-- The edges at the new crossing and the two new ends. -/
theorem edges : T'.edge (slot T' X.new 0) = X.map (T.edge (inr (E 3))) ∧
    T'.edge (slot T' X.new 1) = X.map (T.edge (inr (E 2))) ∧
    T'.edge (inr (E 3)) = slot T' X.new 3 ∧ T'.edge (inr (E 2)) = slot T' X.new 2 :=
  ⟨by rw [← X.map_fst, X.map_edge], by rw [← X.map_snd, X.map_edge],
    by rw [← X.edge_fst, T'.edge_edge], by rw [← X.edge_snd, T'.edge_edge]⟩

variable (h : BehindStep X A A' B p E' r' y g f Fr' Fr)
include h

/-- A label of `A` is not private in the old tangle. -/
theorem not_mem_of_mem {v : ℕ} (hv : v ∈ A) : v ≠ r' ∧ v ∉ Fr' :=
  ⟨fun e => h.fresh.1 (e ▸ hv),
    fun e => Finset.disjoint_left.1 h.cert.disjoint e (h.subset hv)⟩

/-- The labels are valid. -/
theorem isValid : f.IsValid := by
  obtain ⟨p0, p1, -, -⟩ := edges (X := X)
  obtain ⟨F0, F1, F2, F3⟩ := h.face_new
  obtain ⟨C0, C1, C2, C3⟩ := h.circle_new
  obtain ⟨V0, V1, V2, V3⟩ := h.value_new
  refine X.isValid (φ := fun v => if v = p then B.firstIn else v) h.cert.valid h.map_face
    h.map_circle h.map_value (h.fourth.2.1.trans C3.symm) (h.third.2.1.trans C2.symm)
    (C1.trans C0.symm) (C3.trans C2.symm) ?_ ⟨?_, V0.trans V3.symm, ?_, V2.trans V1.symm⟩
  · intro j
    rcases slot_cases j with rfl | rfl | rfl | rfl
    · rw [show (0 - 1 : ZMod 4) = 3 by decide, p0, F3, h.map_face, h.cert.face_out.2.2.2]
      rfl
    · rw [show (1 - 1 : ZMod 4) = 0 by decide, p1, F0, h.map_face, h.cert.face_out.2.2.1]
      rfl
    · rw [show (2 - 1 : ZMod 4) = 1 by decide, X.edge_snd, F1, h.third.1]
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, X.edge_fst, F2, h.fourth.1]
  · rw [p1, V0, h.map_value, h.cert.value_out.2.2.1]
    exact if_neg h.subst_ne.2.2.2
  · rw [X.edge_fst, V2, h.fourth.2.2]

/-- The new over slots have no label that was private. -/
theorem not_mem_frame (j : ZMod 4) (hj : j = 1 ∨ j = 3) :
    f.face (slot T' X.new j) ∉ Fr' ∧ f.circle (slot T' X.new j) ∉ Fr' := by
  obtain ⟨hN, -, hS, -, -, hr⟩ := h.mem_labels
  rcases hj with rfl | rfl
  · rw [h.face_new.2.1, h.circle_new.2.1]
    exact ⟨(h.not_mem_of_mem hS).2,
      fun e => Finset.disjoint_left.1 h.cert.disjoint e h.fresh.2⟩
  · rw [h.face_new.2.2.2, h.circle_new.2.2.2]
    exact ⟨(h.not_mem_of_mem hN).2, (h.not_mem_of_mem hr).2⟩

/-- Joined strands go over, to any relation of circles that holds along them. -/
theorem lift {R : T'.Dart → T'.Dart → Prop} (hR : ∀ u v, CircleJoined T' u v → R u v)
    {u v : T.Dart} (huv : Joined g Fr' (CircleJoined T) u v) :
    Joined f Fr R (X.map u) (X.map v) :=
  X.joined h.map_face h.map_circle h.frame.1 h.not_mem_frame
    (fun _ _ e => hR _ _ (X.circleJoined e)) huv

/-- The labels at the ends. -/
theorem hasEnds : HasEnds E B f := by
  obtain ⟨-, -, q3, q2⟩ := edges (X := X)
  obtain ⟨m0, m1⟩ := h.map_other
  have hv := h.cert.value_in
  have ho := h.cert.value_out
  constructor
  · rw [m0, m1]
    exact ⟨by rw [h.map_value, hv.1]; exact if_pos rfl,
      by rw [h.map_value, hv.2.1]; exact if_neg h.subst_ne.1, h.third.2.2, h.fourth.2.2⟩
  · rw [m0, m1, X.map_edge, X.map_edge, q2, q3]
    exact ⟨by rw [h.map_value, ho.1]; exact if_neg h.subst_ne.1,
      by rw [h.map_value, ho.2.1]; exact if_neg h.subst_ne.2.2.1,
      h.value_new.2.2.1, h.value_new.2.2.2⟩
  · rw [m0, m1, h.map_face, h.map_face]
    exact ⟨h.cert.face_in.1, h.cert.face_in.2.1, h.third.1, h.fourth.1⟩
  · rw [m0, m1, X.map_edge, X.map_edge, q2, q3, h.map_face, h.map_face]
    exact ⟨h.cert.face_out.1, h.cert.face_out.2.1, h.face_new.2.2.1, h.face_new.2.2.2⟩
  · rw [m0, m1, h.map_circle, h.map_circle]
    exact ⟨h.cert.circle_end.1, h.cert.circle_end.2.1, h.third.2.1, h.fourth.2.1⟩

/-- The two circles at the ends. -/
theorem circle_round :
    CircleJoined T' (inr (E 0)) (inr (E 1)) ∧ CircleJoined T' (inr (E 2)) (inr (E 3)) := by
  obtain ⟨-, -, -, q2⟩ := edges (X := X)
  obtain ⟨m0, m1⟩ := h.map_other
  refine ⟨m0.symm ▸ m1.symm ▸ X.circleJoined h.cert.circle_round.1, ?_⟩
  have h2 : CircleJoined T' (inr (E 2)) (slot T' X.new 2) := q2 ▸ .rel _ _ (CircleStep.edge _)
  have h3 : CircleJoined T' (slot T' X.new 3) (inr (E 3)) :=
    X.edge_fst ▸ .rel _ _ (CircleStep.edge _)
  exact (h2.trans _ _ _ (.symm _ _ (.rel _ _ (CircleStep.arc' _)))).trans _ _ _ h3

/-- All labels are known or private. -/
theorem mem_union (u : T'.Dart) :
    f.face u ∈ A ∪ Fr ∧ f.circle u ∈ A ∪ Fr ∧ f.value u ∈ A ∪ Fr := by
  obtain ⟨hN, -, hS, hE, -, hr⟩ := h.mem_labels
  obtain ⟨-, hc, hn₁, hn₂, -, hy⟩ := h.mem
  have l : ∀ {v}, v ∈ A → v ∈ A ∪ Fr := fun hv => Finset.mem_union_left _ hv
  rcases X.dart_cases u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := h.cert.mem z
    rw [h.map_face, h.map_circle, h.map_value]
    refine ⟨h.frame.2.2 h₁, h.frame.2.2 h₂, ?_⟩
    split
    exacts [l hn₁, h.frame.2.2 h₃]
  · rw [h.face_new.2.2.2, h.circle_new.2.2.2, h.value_new.2.2.2]
    exact ⟨l hN, l hr, l hy⟩
  · rw [h.face_new.2.2.1, h.circle_new.2.2.1, h.value_new.2.2.1]
    exact ⟨l hE, l hr, l hc⟩
  · rw [h.fourth.1, h.fourth.2.1, h.fourth.2.2]
    exact ⟨l hE, l hr, l hc⟩
  · rw [h.third.1, h.third.2.1, h.third.2.2]
    exact ⟨l hS, l hr, l hn₂⟩

/-- An old node label that is near stays near and is not the placeholder. -/
theorem near {v : ℕ} (hp : p ∈ A') (hy : y ≠ p) (hv : Near (B.inner p E' r' y) Fr' v) :
    Near B Fr v ∧ v ≠ p := by
  rcases hv with hv | rfl | rfl | rfl | rfl
  · exact ⟨.inl (h.frame.1 hv), fun e => Finset.disjoint_left.1 h.cert.disjoint hv (e ▸ hp)⟩
  · exact ⟨.inr (.inl rfl), h.subst_ne.1⟩
  · exact ⟨.inr (.inr (.inr (.inr rfl))), h.subst_ne.2.2.2⟩
  · exact ⟨.inr (.inr (.inr (.inl rfl))), h.subst_ne.2.2.1⟩
  · exact ⟨h.near_y, hy⟩

/-- Every edge is the one of the third end or joins an old one with the same nodes. -/
theorem dart_pair (R : T'.Dart → T'.Dart → Prop) (u : T'.Dart) :
    (f.pair u = s(B.third, B.thirdIn) ∧ Joined f Fr R u (slot T' X.new 2)) ∨
    ∃ z, f.pair u = f.pair (X.map z) ∧ Joined f Fr R u (X.map z) := by
  obtain ⟨-, p1, q3, q2⟩ := edges (X := X)
  obtain ⟨-, V1, V2, V3⟩ := h.value_new
  have he : f.pair (X.map (inr (E 2))) = s(B.third, B.fourthOut) := by
    rw [X.map_snd]
    show s(f.value _, f.value _) = _
    rw [V1, p1, h.map_value, h.cert.value_out.2.2.1]
    exact congrArg (fun v => s(B.third, v)) (if_neg h.subst_ne.2.2.2)
  rcases X.dart_cases u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
  · exact .inr ⟨z, rfl, .refl _⟩
  · refine .inr ⟨inr (E 2), ?_, ?_⟩
    · rw [he]
      simp [Labels.pair, X.edge_fst, V3, h.fourth.2.2, Sym2.eq_swap]
    · rw [X.map_snd]
      exact .symm _ _ (.rel _ _ (.straightOn _))
  · refine .inl ⟨?_, .refl _⟩
    simp [Labels.pair, X.edge_snd, V2, h.third.2.2]
  · refine .inr ⟨inr (E 2), ?_, ?_⟩
    · rw [he]
      simp [Labels.pair, q3, V3, h.fourth.2.2]
    · rw [X.map_snd]
      exact (q3 ▸ .rel _ _ (.edge _) : Joined f Fr R (inr (E 3)) _).trans _ _ _
        (.symm _ _ (.rel _ _ (.straightOn _)))
  · refine .inl ⟨?_, ?_⟩
    · simp [Labels.pair, q2, V2, h.third.2.2, Sym2.eq_swap]
    · exact q2 ▸ .rel _ _ (.edge _)

/-- An old over slot has neither pair of labels of the new ones. -/
theorem over_map_ne (hl : B.circleL ≠ r') {z : T.Dart} (hz : IsOver T z) :
    ¬(g.face z = B.faceS ∧ g.circle z = r') ∧
      ¬(g.face z = B.faceN ∧ g.circle z = B.circleR) := by
  obtain ⟨hN, -, hS, -, -, hr⟩ := h.mem_labels
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · rcases h.cert.over_named hz (a ▸ h.subset hS) (b ▸ h.fresh.2) with ⟨e, -, -⟩ | ⟨-, e, -⟩
    · exact h.faces_ne (e.symm.trans a)
    · exact hl (e.symm.trans b)
  · rcases h.cert.over_named hz (a ▸ h.subset hN) (b ▸ h.subset hr) with ⟨-, e, -⟩ | ⟨e, -, -⟩
    · exact (h.not_mem_of_mem hr).1 (b.symm.trans e)
    · exact h.faces_ne (a.symm.trans e)

/-- The labels of the over slots. -/
theorem overLabels {u : T'.Dart} (hu : IsOver T' u) : f.face u ∈ Fr ∨ f.circle u ∈ Fr ∨
    (f.face u = B.faceN ∧ f.circle u = B.circleR ∧ f.value u = B.fourthOut) ∨
    (f.face u = B.faceS ∧ f.circle u = B.circleL ∧ f.value u = B.secondOut) := by
  rcases X.over_cases hu with ⟨z, hz, rfl⟩ | rfl | rfl
  · rw [h.map_face, h.map_circle, h.map_value]
    rcases h.cert.overLabels z hz with e | e | ⟨-, e, -⟩ | ⟨e, e', e''⟩
    · exact .inl (h.frame.1 e)
    · exact .inr (.inl (h.frame.1 e))
    · exact .inr (.inl (e ▸ h.frame.2.1))
    · exact .inr (.inr (.inr ⟨e, e', by rw [e'']; exact if_neg h.subst_ne.2.2.1⟩))
  · exact .inr (.inl (h.circle_new.2.1 ▸ h.frame.2.1))
  · exact .inr (.inr (.inl ⟨h.face_new.2.2.2, h.circle_new.2.2.2, h.value_new.2.2.2⟩))

/-- Face and circle determine the node of an over slot. -/
theorem determined (hl : B.circleL ≠ r') {u v : T'.Dart} (hu : IsOver T' u) (hv : IsOver T' v)
    (hf : f.face u = f.face v) (hc : f.circle u = f.circle v) : f.value u = f.value v := by
  rcases X.over_cases hu with ⟨z, hz, rfl⟩ | rfl | rfl <;>
    rcases X.over_cases hv with ⟨w, hw, rfl⟩ | rfl | rfl <;>
    simp only [h.map_face, h.map_circle, h.map_value, h.face_new.2.1, h.face_new.2.2.2,
      h.circle_new.2.1, h.circle_new.2.2.2] at hf hc ⊢
  · rw [h.cert.determined z w hz hw hf hc]
  · exact absurd ⟨hf, hc⟩ (h.over_map_ne hl hz).1
  · exact absurd ⟨hf, hc⟩ (h.over_map_ne hl hz).2
  · exact absurd ⟨hf.symm, hc.symm⟩ (h.over_map_ne hl hw).1
  · exact absurd hf.symm h.faces_ne
  · exact absurd ⟨hf.symm, hc.symm⟩ (h.over_map_ne hl hw).2
  · exact absurd hf h.faces_ne

/-- **The certificate after a crossing behind.** -/
theorem isCertificate (hp : p = B.firstIn) (hy : y ≠ B.firstIn ∧ y ≠ B.third ∧ y ≠ B.thirdIn)
    (hnd : [B.first, B.third, B.firstIn, B.thirdIn].Nodup)
    (hout : ∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn], B.secondOut ≠ v ∧ B.fourthOut ≠ v)
    (hlr : B.circleL ≠ r') : IsCertificate E A B f Fr := by
  subst hp
  obtain ⟨p0, -, q3, -⟩ := edges (X := X)
  obtain ⟨-, hc, hn₁, hn₂, -, -⟩ := h.mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hid : ∀ x, f.value (X.map x) = g.value x := fun x => by
    rw [h.map_value]
    split <;> rename_i e
    exacts [e.symm, rfl]
  have hmap : ∀ z, f.pair (X.map z) = g.pair z := fun z => by
    show s(f.value _, f.value _) = s(_, _)
    rw [X.map_edge, hid, hid]
  -- old nodes are neither `thirdIn` nor both at the middle
  have hold : ∀ z, g.pair z = s(B.firstIn, B.first) ∨ g.pair z = s(B.third, B.fourthOut) ∨
      (Near B Fr (g.value z) ∧ g.value z ≠ B.third ∧ g.value z ≠ B.thirdIn) ∧
        Near B Fr (g.value (T.edge z)) ∧ g.value (T.edge z) ≠ B.third ∧
          g.value (T.edge z) ≠ B.thirdIn := by
    intro z
    have key : ∀ v, Near (B.inner B.firstIn E' r' y) Fr' v →
        Near B Fr v ∧ v ≠ B.third ∧ v ≠ B.thirdIn := by
      intro v hv
      refine ⟨(h.near (h.subset hn₁) hy.1 hv).1, ?_⟩
      rcases hv with hv | rfl | rfl | rfl | rfl
      · exact ⟨fun e => (h.not_mem_of_mem hc).2 (e ▸ hv),
          fun e => (h.not_mem_of_mem hn₂).2 (e ▸ hv)⟩
      · exact ⟨hnd.1.1, hnd.1.2.2⟩
      · exact ⟨hout.2.1.2, hout.2.2.2.2⟩
      · exact ⟨hout.2.1.1, hout.2.2.2.1⟩
      · exact hy.2
    exact (h.cert.spectrum z).imp id fun e => e.imp id fun e => ⟨key _ e.1, key _ e.2⟩
  have hspec : ∀ u, f.pair u = s(B.thirdIn, B.third) ∨
      ∃ z, f.pair u = g.pair z ∧ Joined f Fr (CircleJoined T') u (X.map z) := fun u => by
    rcases h.dart_pair (CircleJoined T') u with ⟨e, -⟩ | ⟨z, e, j⟩
    exacts [.inl (e.trans Sym2.eq_swap), .inr ⟨z, e.trans (hmap z), j⟩]
  have hne₂ : ∀ z, g.pair z ≠ s(B.third, B.thirdIn) := by
    intro z e
    rcases hold z with a | a | ⟨⟨-, a, b⟩, -, a', b'⟩
    · rw [a, Sym2.eq_iff] at e
      rcases e with ⟨a, -⟩ | ⟨a, -⟩
      exacts [hnd.2.1.1 a.symm, hnd.2.2.1 a]
    · rw [a, Sym2.eq_iff] at e
      rcases e with ⟨-, a⟩ | ⟨a, -⟩
      exacts [hout.2.2.2.2 a, hnd.2.1.2 a]
    · rcases Sym2.eq_iff.1 e with ⟨c, -⟩ | ⟨c, -⟩
      exacts [a c, b c]
  constructor
  case toHasEnds => exact h.hasEnds
  case valid => exact h.isValid
  case disjoint => exact h.disjoint
  case mem => exact h.mem_union
  case face_round =>
    have h1 := X.faceJoined h.cert.face_round
    rw [← p0, ← h.map_other.1] at h1
    have := FaceStep.turn X.new 0
    rw [show (0 - 1 : ZMod 4) = 3 by decide] at this
    exact q3 ▸ ((EqvGen.rel _ _ this).symm _ _).trans _ _ _ h1
  case circle_round => exact h.circle_round
  case ne =>
    intro u e
    have hdiag : ∀ a b, f.pair u = s(a, b) → a = b := fun a b hpq => by
      have : s(f.value u, f.value u) = s(a, b) := by rw [← hpq, Labels.pair, ← e]
      rcases Sym2.eq_iff.1 this with ⟨x, z⟩ | ⟨x, z⟩
      exacts [x.symm.trans z, z.symm.trans x]
    rcases hspec u with a | ⟨z, a, -⟩
    · exact hnd.2.1.2 (hdiag _ _ a).symm
    · exact h.cert.ne z (hdiag _ _ a)
  case spectrum =>
    intro u
    have key : ∀ a b, f.pair u = s(a, b) → Near B Fr a → Near B Fr b →
        Near B Fr (f.value u) ∧ Near B Fr (f.value (T'.edge u)) := fun a b e ha hb => by
      rcases Sym2.eq_iff.1 e with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [c, d, ha, hb]
    rcases hspec u with a | ⟨z, a, -⟩
    · exact .inr (.inl a)
    rcases hold z with b | b | ⟨⟨b, -⟩, b', -⟩
    · exact .inl (a.trans b)
    · exact .inr (.inr (key _ _ (a.trans b) (.inr (.inr (.inl rfl)))
        (.inr (.inr (.inr (.inr rfl))))))
    · exact .inr (.inr (key _ _ a b b'))
  case middle =>
    intro u hu
    exfalso
    rcases hspec u with a | ⟨z, a, -⟩
    · rw [a, Sym2.eq_iff] at hu
      rcases hu with ⟨c, -⟩ | ⟨c, -⟩
      exacts [hnd.1.2.2 c.symm, hnd.2.1.2 c.symm]
    rw [a] at hu
    rcases hold z with b | b | ⟨⟨-, b, -⟩, -, b', -⟩
    · rw [b, Sym2.eq_iff] at hu
      rcases hu with ⟨c, -⟩ | ⟨c, -⟩
      exacts [hnd.1.2.1 c.symm, hnd.2.1.1 c.symm]
    · rw [b, Sym2.eq_iff] at hu
      rcases hu with ⟨c, -⟩ | ⟨-, c⟩
      exacts [hnd.1.1 c.symm, hout.1.2 c]
    · rcases Sym2.eq_iff.1 hu with ⟨-, c⟩ | ⟨c, -⟩
      exacts [b' c, b c]
  case joined =>
    intro u v huv
    rcases h.dart_pair (CircleJoined T') u with ⟨a, ju⟩ | ⟨z, a, ju⟩ <;>
      rcases h.dart_pair (CircleJoined T') v with ⟨b, jv⟩ | ⟨w, b, jv⟩
    · exact ju.trans _ _ _ (jv.symm _ _)
    · exact absurd ((hmap w).symm.trans (b.symm.trans (huv.symm.trans a))) (hne₂ w)
    · exact absurd ((hmap z).symm.trans (a.symm.trans (huv.trans b))) (hne₂ z)
    · refine ju.trans _ _ _ (EqvGen.trans _ _ _ ?_ (jv.symm _ _))
      exact h.lift (fun _ _ e => e) (h.cert.joined z w (by rw [← hmap, ← hmap, ← a, ← b, huv]))
  case overLabels => exact fun _ => h.overLabels
  case determined => exact fun _ _ => h.determined hlr
  case top => exact fun e => absurd e hout.1.2
  case bottom => exact fun e => absurd e hout.2.1.1

end BehindStep

/-- The labels after a crossing behind: for a node `p` that stands for `B.firstIn` and a
certificate of the old tangle, their extension. -/
theorem exists_behindStep (hE : Function.Bijective E) (X : Extension T T' (E 3) (E 2) 0 1 3 2)
    {A A' : Finset ℕ} {B : Boundary} {p E' r' y : ℕ} {g : Labels T} {Fr' Fr : Finset ℕ}
    (hg : IsCertificate E A' (B.inner p E' r' y) g Fr')
    (hA : ∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut, B.fourthOut, B.faceN,
      B.faceW, B.faceS, B.faceE, B.circleL, B.circleR], v ∈ A)
    (hN : B.faceN ≠ B.faceS) (hsub : A ⊆ A') (hr : r' ∉ A ∧ r' ∈ A')
    (hp : B.first ≠ p ∧ B.third ≠ p ∧ B.secondOut ≠ p ∧ B.fourthOut ≠ p)
    (hy : Near B Fr y) (hdis : Disjoint Fr A)
    (hFr : Fr' ⊆ Fr ∧ r' ∈ Fr ∧ A' ∪ Fr' ⊆ A ∪ Fr) :
    ∃ f, BehindStep X A A' B p E' r' y g f Fr' Fr := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨F, hF, hFs, hFe⟩ := X.exists_label g.face
    (fun j => if j = 0 then E' else if j = 1 then B.faceS else if j = 2 then B.faceE else B.faceN)
    (fun z => if z = E 2 then B.faceS else if z = E 3 then B.faceE else g.face (inr z))
    (by rw [hg.face_in.2.2.2]; rfl) (by rw [hg.face_in.2.2.1]; rfl)
    (fun z h₁ h₂ => by simp [h₁, h₂])
  obtain ⟨C, hC, hCs, hCe⟩ := X.exists_label g.circle
    (fun j => if j = 0 ∨ j = 1 then r' else B.circleR)
    (fun z => if z = E 2 ∨ z = E 3 then B.circleR else g.circle (inr z))
    (by rw [hg.circle_end.2.2.2]; rfl) (by rw [hg.circle_end.2.2.1]; rfl)
    (fun z h₁ h₂ => by simp [h₁, h₂])
  obtain ⟨V, hV, hVs, hVe⟩ := X.exists_label
    (fun x => if g.value x = p then B.firstIn else g.value x)
    (fun j => if j = 0 ∨ j = 3 then B.fourthOut else B.third)
    (fun z => if z = E 2 then B.thirdIn else if z = E 3 then B.third
      else if g.value (inr z) = p then B.firstIn else g.value (inr z))
    (by rw [hg.value_in.2.2.2]; exact (if_neg hp.2.2.2).symm)
    (by rw [hg.value_in.2.2.1]; exact (if_neg hp.2.1).symm)
    (fun z h₁ h₂ => by simp [h₁, h₂])
  have h32 : E 3 ≠ E 2 := by simp [hE.injective.eq_iff]
  refine ⟨⟨F, C, V⟩, ?_⟩
  constructor
  case bijective => exact hE
  case cert => exact hg
  case mem => exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1⟩
  case mem_labels => exact hA.2.2.2.2.2.2
  case faces_ne => exact hN
  case subset => exact hsub
  case fresh => exact hr
  case subst_ne => exact hp
  case near_y => exact hy
  case disjoint => exact hdis
  case frame => exact hFr
  case map_face => exact hF
  case map_circle => exact hC
  case map_value => exact hV
  case face_new => simp only [hFs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case circle_new => simp only [hCs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case value_new => simp only [hVs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case third => simp [hFe, hCe, hVe]
  case fourth => simp [hFe, hCe, hVe, h32]

/-- **A crossing behind.** -/
theorem IsCertified.behind {s : Shape} (hE : Function.Bijective E)
    (X : Extension T T' (E 3) (E 2) 0 1 3 2) (h : IsCertified T E s) :
    IsCertified T' E s.behind := by
  intro A B hB
  obtain ⟨hn, hout, hpar, hgen⟩ := Boundary.behind_facts hB
  have hA := hB.subset
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨hbA, hcA, hn₁A, hn₂A, hxA, hyA, hNA, hWA, hSA, hEA, hlA, hrA⟩ := hA
  -- three labels that are not in use
  obtain ⟨E', hE'⟩ := Infinite.exists_notMem_finset A
  obtain ⟨r', hr'⟩ := Infinite.exists_notMem_finset (insert E' A)
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (insert E' (insert r' A))
  simp only [Finset.mem_insert, not_or] at hr' he
  let y : ℕ := match s with
    | .parallel => B.first
    | .mixed => B.first
    | .series => B.secondOut
    | .general => e
  let A' : Finset ℕ := insert E' (insert r' (insert e A))
  have hne : ∀ {v}, v ∈ A → e ≠ v ∧ v ≠ e := fun {v} hv =>
    ⟨fun h => he.2.2 (h ▸ hv), fun h => he.2.2 (h ▸ hv)⟩
  have hsub : A ⊆ A' := fun v hv => by simp [A', hv]
  have hl : B.circleL ≠ r' := fun h => hr'.2 (h ▸ hlA)
  have hfit : (B.inner B.firstIn E' r' y).Fits s A' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    refine ⟨?_, ?_, ?_, hB.faces_ne, hl⟩
    · cases s <;>
        simp [Boundary.inner, y, A', hbA, hcA, hn₁A, hxA, hyA, hNA, hWA, hSA, hlA]
    · cases s <;> simp_all [Boundary.inner, y, Boundary.Ties]
    · cases s <;> simp [Boundary.inner, y, Boundary.nodes] <;>
        simp [hn, hne hbA, hne hcA, hne hn₁A, hne hxA, hne hyA, hout, Ne.symm hn.2.1.1,
          hgen, Ne.symm hout.1.1, Ne.symm hout.1.2, Ne.symm hout.2.1.1, Ne.symm hout.2.2.1.1]
  obtain ⟨g, Fr', hg⟩ := h A' _ hfit
  let Fr : Finset ℕ := insert E' (insert r' (insert e Fr'))
  have hnear : Near B Fr y := by cases s <;> simp [y, Near, Fr]
  have hyne : y ≠ B.firstIn ∧ y ≠ B.third ∧ y ≠ B.thirdIn := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
    cases s <;> simp [y, hn, hout, hne hn₁A, hne hcA, hne hn₂A]
  have hp : B.first ≠ B.firstIn ∧ B.third ≠ B.firstIn ∧ B.secondOut ≠ B.firstIn ∧
      B.fourthOut ≠ B.firstIn := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact ⟨hn.1.2.1, hn.2.1.1, (hout _ (by simp)).1, (hout _ (by simp)).2⟩
  have hdis : Disjoint Fr A := by
    simp only [Fr, Finset.disjoint_insert_left, hE', hr'.2, he.2.2, not_false_eq_true, true_and]
    exact Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 hg.disjoint hv (hsub hv')
  have hFr : Fr' ⊆ Fr ∧ r' ∈ Fr ∧ A' ∪ Fr' ⊆ A ∪ Fr := by
    refine ⟨fun v hv => by simp [Fr, hv], by simp [Fr], fun v hv => ?_⟩
    simp only [A', Fr, Finset.mem_union, Finset.mem_insert] at hv ⊢
    tauto
  obtain ⟨f, hf⟩ := exists_behindStep hE X hg hB.subset hB.faces_ne hsub
    ⟨hr'.2, by simp [A']⟩ hp hnear hdis hFr
  exact ⟨f, Fr, hf.isCertificate rfl hyne hn hout hl⟩

end SkeinStructure.Guts.UpperTangle
