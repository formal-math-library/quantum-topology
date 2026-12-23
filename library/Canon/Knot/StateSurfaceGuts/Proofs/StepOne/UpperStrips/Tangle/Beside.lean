/-
A crossing beside the ends of a tangle with labels of the upper ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Extension

/-!
# A crossing beside

A crossing is added between the fourth end and the first one, beside what is there: in the state
graph its edge runs parallel to the old tangle.  The old top face becomes private, and with the
new crossing it makes a bigon where the two strands at the old ends meet the same nodes.

Route: Futer–Kalfagianni–Purcell, chapter 8.

## Main results

* `SkeinStructure.Guts.UpperTangle.IsCertified.beside`
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Relation Sum

variable {T T' : TangleB.PD 2 2} {E : Fin 4 → Fin 2 ⊕ Fin 2}

/-- The pattern after a crossing beside. -/
def Shape.beside : Shape → Shape
  | .parallel => .parallel
  | _ => .mixed

/-- In a pattern with the last crossing beside, the nodes of the boundary differ as needed. -/
theorem Boundary.beside_facts {B : Boundary} {s : Shape} {A : Finset ℕ}
    (hB : B.Fits s.beside A) : B.fourthOut = B.first ∧
      [B.first, B.third, B.firstIn, B.thirdIn].Nodup ∧
      B.secondOut ≠ B.first ∧ B.secondOut ≠ B.firstIn ∧ B.secondOut ≠ B.thirdIn := by
  have hn := hB.nodup
  have ht := hB.ties
  cases s <;>
    simp only [Shape.beside, Boundary.Ties, Boundary.nodes, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hn ht ⊢
  · exact ⟨ht.2, hn, by rw [ht.1]; exact Ne.symm hn.1.1, by rw [ht.1]; exact hn.2.1.1,
      by rw [ht.1]; exact hn.2.1.2⟩
  all_goals exact ⟨ht, ⟨⟨hn.1.1, hn.1.2.1, hn.1.2.2.1⟩, ⟨hn.2.1.1, hn.2.1.2.1⟩, hn.2.2.1.1⟩,
    Ne.symm hn.1.2.2.2, Ne.symm hn.2.2.1.2, Ne.symm hn.2.2.2⟩

/-- The node of an old label in the new tangle: the placeholder `d` becomes the node `c`. -/
def substNode (d c v : ℕ) : ℕ := if v = d then c else v

/-- The situation at a crossing beside: the labels `g` of the old tangle for a boundary with a
placeholder `d` and a private top face `N'`, and their extension `f`. -/
structure BesideStep (X : Extension T T' (E 0) (E 3) 1 2 0 3) (A A' : Finset ℕ) (B : Boundary)
    (d N' y : ℕ) (g : Labels T) (f : Labels T') (Fr' Fr : Finset ℕ) : Prop where
  bijective : Function.Bijective E
  cert : IsCertificate E A' { B with firstIn := d, faceN := N', fourthOut := y } g Fr'
  mem : B.first ∈ A ∧ B.third ∈ A ∧ B.firstIn ∈ A ∧ B.thirdIn ∈ A ∧ B.secondOut ∈ A
  mem_labels : B.faceN ∈ A ∧ B.faceW ∈ A ∧ B.faceS ∈ A ∧ B.faceE ∈ A ∧ B.circleL ∈ A ∧
    B.circleR ∈ A
  fourthOut_eq : B.fourthOut = B.first
  nodup : [B.first, B.third, B.firstIn, B.thirdIn].Nodup
  secondOut_ne : B.secondOut ≠ B.firstIn ∧ B.secondOut ≠ B.thirdIn
  faces_ne : B.faceN ≠ B.faceS
  circles_ne : B.circleL ≠ B.circleR
  subset : A ⊆ A'
  fresh : d ∉ A ∧ N' ∉ A ∧ N' ∈ A' ∧ d ∈ A'
  y_ne : y ≠ d ∧ y ≠ B.firstIn ∧ y ≠ B.thirdIn
  near_y : Near B Fr y
  disjoint : Disjoint Fr A
  frame : Fr' ⊆ Fr ∧ N' ∈ Fr ∧ A' ∪ Fr' ⊆ A ∪ Fr
  map_face : ∀ x, f.face (X.map x) = g.face x
  map_circle : ∀ x, f.circle (X.map x) = g.circle x
  map_value : ∀ x, f.value (X.map x) = substNode d B.third (g.value x)
  face_new : f.face (slot T' X.new 0) = B.faceW ∧ f.face (slot T' X.new 1) = N' ∧
    f.face (slot T' X.new 2) = B.faceE ∧ f.face (slot T' X.new 3) = B.faceN
  circle_new : f.circle (slot T' X.new 0) = B.circleL ∧ f.circle (slot T' X.new 1) = B.circleL ∧
    f.circle (slot T' X.new 2) = B.circleR ∧ f.circle (slot T' X.new 3) = B.circleR
  value_new : f.value (slot T' X.new 0) = B.first ∧ f.value (slot T' X.new 1) = B.third ∧
    f.value (slot T' X.new 2) = B.third ∧ f.value (slot T' X.new 3) = B.first
  fst : f.face (inr (E 0)) = B.faceN ∧ f.circle (inr (E 0)) = B.circleL ∧
    f.value (inr (E 0)) = B.firstIn
  snd : f.face (inr (E 3)) = B.faceE ∧ f.circle (inr (E 3)) = B.circleR ∧
    f.value (inr (E 3)) = B.third

namespace BesideStep

variable {X : Extension T T' (E 0) (E 3) 1 2 0 3} {A A' : Finset ℕ} {B : Boundary} {d N' y : ℕ}
  {g : Labels T} {f : Labels T'} {Fr' Fr : Finset ℕ}

/-- The other ends are old. -/
theorem map_other (h : BesideStep X A A' B d N' y g f Fr' Fr) :
    inr (E 1) = X.map (inr (E 1)) ∧ inr (E 2) = X.map (inr (E 2)) := by
  constructor <;> refine (X.map_end _ ?_ ?_).symm <;> simp [h.bijective.injective.eq_iff]

/-- The edges at the new crossing and the two new ends. -/
theorem edges : T'.edge (slot T' X.new 1) = X.map (T.edge (inr (E 0))) ∧
    T'.edge (slot T' X.new 2) = X.map (T.edge (inr (E 3))) ∧
    T'.edge (inr (E 0)) = slot T' X.new 0 ∧ T'.edge (inr (E 3)) = slot T' X.new 3 :=
  ⟨by rw [← X.map_fst, X.map_edge], by rw [← X.map_snd, X.map_edge],
    by rw [← X.edge_fst, T'.edge_edge], by rw [← X.edge_snd, T'.edge_edge]⟩

variable (h : BesideStep X A A' B d N' y g f Fr' Fr)
include h

/-- A label of `A` is neither the placeholder nor private in the old tangle. -/
theorem ne_of_mem {v : ℕ} (hv : v ∈ A) : v ≠ d ∧ v ≠ N' ∧ v ∉ Fr' :=
  ⟨fun e => h.fresh.1 (e ▸ hv), fun e => h.fresh.2.1 (e ▸ hv),
    fun e => Finset.disjoint_left.1 h.cert.disjoint e (h.subset hv)⟩

/-- A label of `A` stays. -/
theorem subst_of_mem {v : ℕ} (hv : v ∈ A) : substNode d B.third v = v :=
  if_neg (h.ne_of_mem hv).1

/-- The labels are valid. -/
theorem isValid : f.IsValid := by
  obtain ⟨p1, p2, q0, q3⟩ := edges (X := X)
  obtain ⟨F0, F1, F2, F3⟩ := h.face_new
  obtain ⟨C0, C1, C2, C3⟩ := h.circle_new
  obtain ⟨V0, V1, V2, V3⟩ := h.value_new
  refine X.isValid h.cert.valid h.map_face h.map_circle h.map_value (h.fst.2.1.trans C0.symm)
    (h.snd.2.1.trans C3.symm) (C1.trans C0.symm) (C3.trans C2.symm) ?_
    ⟨?_, V0.trans V3.symm, ?_, V2.trans V1.symm⟩
  · intro j
    rcases slot_cases j with rfl | rfl | rfl | rfl
    · rw [show (0 - 1 : ZMod 4) = 3 by decide, X.edge_fst, F3, h.fst.1]
    · rw [show (1 - 1 : ZMod 4) = 0 by decide, p1, F0, h.map_face, h.cert.face_out.1]
    · rw [show (2 - 1 : ZMod 4) = 1 by decide, p2, F1, h.map_face, h.cert.face_out.2.2.2]
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, X.edge_snd, F2, h.snd.1]
  · rw [p1, V0, h.map_value, h.cert.value_out.1]
    exact h.subst_of_mem h.mem.1
  · rw [X.edge_snd, V2, h.snd.2.2]

/-- The new over slots have no label that was private. -/
theorem not_mem_frame (j : ZMod 4) (hj : j = 1 ∨ j = 3) :
    f.face (slot T' X.new j) ∉ Fr' ∧ f.circle (slot T' X.new j) ∉ Fr' := by
  obtain ⟨hN, -, -, -, hl, hr⟩ := h.mem_labels
  obtain ⟨-, F1, -, F3⟩ := h.face_new
  obtain ⟨-, C1, -, C3⟩ := h.circle_new
  rcases hj with rfl | rfl
  · rw [F1, C1]
    exact ⟨fun e => Finset.disjoint_left.1 h.cert.disjoint e h.fresh.2.2.1, (h.ne_of_mem hl).2.2⟩
  · rw [F3, C3]
    exact ⟨(h.ne_of_mem hN).2.2, (h.ne_of_mem hr).2.2⟩

/-- Joined strands go over. -/
theorem lift {u v : T.Dart} (huv : Joined g Fr' (CircleJoined T) u v) :
    Joined f Fr (CircleJoined T') (X.map u) (X.map v) :=
  X.joined h.map_face h.map_circle h.frame.1 h.not_mem_frame (fun _ _ => X.circleJoined) huv

/-- An old node label that is near stays near and is none of the outer ones. -/
theorem near {v : ℕ}
    (hv : Near { B with firstIn := d, faceN := N', fourthOut := y } Fr' v) :
    Near B Fr v ∧ v ≠ d ∧ v ≠ B.firstIn := by
  obtain ⟨hb, hc, hn₁, -, hx⟩ := h.mem
  have hn := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases hv with hv | rfl | rfl | rfl | rfl
  · exact ⟨.inl (h.frame.1 hv),
      fun e => Finset.disjoint_left.1 h.cert.disjoint hv (e ▸ h.fresh.2.2.2),
      fun e => Finset.disjoint_left.1 h.cert.disjoint hv (e ▸ h.subset hn₁)⟩
  · exact ⟨.inr (.inl rfl), (h.ne_of_mem hb).1, hn.1.2.1⟩
  · exact ⟨.inr (.inr (.inl rfl)), (h.ne_of_mem hc).1, hn.2.1.1⟩
  · exact ⟨.inr (.inr (.inr (.inl rfl))), (h.ne_of_mem hx).1, h.secondOut_ne.1⟩
  · exact ⟨h.near_y, h.y_ne.1, h.y_ne.2.1⟩

/-- The old edges: those with the placeholder get the pair of the strand behind, all others
keep theirs. -/
theorem pair_map (z : T.Dart) :
    (g.pair z = s(d, B.first) ∧ f.pair (X.map z) = s(B.third, B.first)) ∨
      (f.pair (X.map z) = g.pair z ∧ B.firstIn ∉ g.pair z ∧ g.value z ≠ d ∧
        g.value (T.edge z) ≠ d ∧ (g.pair z = s(B.thirdIn, B.third) ∨
          Near B Fr (g.value z) ∧ Near B Fr (g.value (T.edge z)))) := by
  have hp : f.pair (X.map z) =
      s(substNode d B.third (g.value z), substNode d B.third (g.value (T.edge z))) := by
    show s(f.value _, f.value _) = _
    rw [X.map_edge, h.map_value, h.map_value]
  obtain ⟨hb, hc, -, hn₂, -⟩ := h.mem
  rcases h.cert.spectrum z with e | e | ⟨e₁, e₂⟩
  · refine .inl ⟨e, hp.trans ?_⟩
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [a, b, show substNode d B.third B.first = B.first from h.subst_of_mem hb,
        show substNode d B.third d = B.third from if_pos rfl]
    exact Sym2.eq_swap
  · have hn := h.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩ <;>
      refine .inr ⟨?_, ?_, a ▸ (h.ne_of_mem ?_).1, b ▸ (h.ne_of_mem ?_).1, .inl e⟩
    all_goals first
      | exact hn₂
      | exact hc
      | (rw [hp, a, b, h.subst_of_mem hn₂, h.subst_of_mem hc]; simp [Labels.pair, a, b])
      | simp [Labels.pair, a, b, hn.2.2.1, Ne.symm hn.2.1.1]
  · obtain ⟨p₁, q₁, r₁⟩ := h.near e₁
    obtain ⟨p₂, q₂, r₂⟩ := h.near e₂
    refine .inr ⟨?_, ?_, q₁, q₂, .inr ⟨p₁, p₂⟩⟩
    · rw [hp, substNode, if_neg q₁, substNode, if_neg q₂]
      rfl
    · simp [Labels.pair, Ne.symm r₁, Ne.symm r₂]

/-- Every edge is the one of the first end or joins an old one with the same nodes. -/
theorem dart_pair (u : T'.Dart) : (f.pair u = s(B.firstIn, B.first) ∧
    Joined f Fr (CircleJoined T') u (slot T' X.new 0)) ∨
    ∃ z, f.pair u = f.pair (X.map z) ∧ Joined f Fr (CircleJoined T') u (X.map z) := by
  obtain ⟨p1, p2, q0, q3⟩ := edges (X := X)
  obtain ⟨V0, V1, V2, V3⟩ := h.value_new
  have he : f.pair (X.map (inr (E 0))) = s(B.third, B.first) := by
    rw [X.map_fst]
    show s(f.value _, f.value _) = _
    rw [V1, p1, h.map_value, h.cert.value_out.1]
    exact congrArg (fun v => s(B.third, v)) (h.subst_of_mem h.mem.1)
  rcases X.dart_cases u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
  · exact .inr ⟨z, rfl, .refl _⟩
  · refine .inl ⟨?_, .refl _⟩
    simp [Labels.pair, X.edge_fst, V0, h.fst.2.2, Sym2.eq_swap]
  · refine .inr ⟨inr (E 0), ?_, ?_⟩
    · rw [he]
      simp [Labels.pair, X.edge_snd, V3, h.snd.2.2, Sym2.eq_swap]
    · rw [X.map_fst]
      exact .symm _ _ (.rel _ _ (.straightOn _))
  · refine .inl ⟨?_, ?_⟩
    · simp [Labels.pair, q0, V0, h.fst.2.2]
    · exact q0 ▸ .rel _ _ (.edge _)
  · refine .inr ⟨inr (E 0), ?_, ?_⟩
    · rw [he]
      simp [Labels.pair, q3, V3, h.snd.2.2]
    · rw [X.map_fst]
      exact (q3 ▸ .rel _ _ (.edge _) : Joined f Fr (CircleJoined T') (inr (E 3)) _).trans _ _ _
        (.symm _ _ (.rel _ _ (.straightOn _)))

/-- An old over slot has neither pair of labels of the new ones. -/
theorem over_map_ne {z : T.Dart} (hz : IsOver T z) :
    ¬(g.face z = N' ∧ g.circle z = B.circleL) ∧
      ¬(g.face z = B.faceN ∧ g.circle z = B.circleR) := by
  obtain ⟨hN, -, hS, -, hl, hr⟩ := h.mem_labels
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · rcases h.cert.over_named hz (a ▸ h.fresh.2.2.1) (b ▸ h.subset hl) with ⟨-, e, -⟩ | ⟨e, -, -⟩
    · exact h.circles_ne (b.symm.trans e)
    · exact (h.ne_of_mem hS).2.1 (e.symm.trans a)
  · rcases h.cert.over_named hz (a ▸ h.subset hN) (b ▸ h.subset hr) with ⟨e, -, -⟩ | ⟨e, -, -⟩
    · exact (h.ne_of_mem hN).2.1 (a.symm.trans e)
    · exact h.faces_ne (a.symm.trans e)

/-- If the old top strand ends at the first node, the bigon at the old top face joins the strands
at the two old ends. -/
theorem joined_ends (hy : y = B.first) :
    Joined f Fr (CircleJoined T') (X.map (inr (E 3))) (X.map (inr (E 0))) := by
  obtain ⟨c, j, hj, hjf, hjc, hj0, hj3, hj0', hjj, -⟩ := h.cert.top hy
  obtain ⟨-, F1, -, F3⟩ := h.face_new
  obtain ⟨-, C1, -, -⟩ := h.circle_new
  have hb : IsBigon f Fr (CircleJoined T') (X.old c) j X.new 1 := by
    refine ⟨hj, .inl rfl, ?_, ?_, ?_, .inl (F1.symm ▸ h.frame.2.1), ?_⟩
    · rw [← X.map_slot, ← X.map_fst]
      exact X.faceJoined hj0
    · rw [← X.map_slot, ← X.map_fst]
      exact .symm _ _ (X.circleJoined hj0')
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, ← X.map_slot, ← X.map_snd]
      exact .symm _ _ (X.circleJoined hj3)
    · intro w hw hwf hwc
      rcases X.over_cases hw with ⟨w', hw', rfl⟩ | rfl | rfl
      · rw [h.map_face, F1] at hwf
        rw [h.map_circle, C1] at hwc
        exact absurd ⟨hwf, hwc⟩ (h.over_map_ne hw').1
      · rfl
      · exact absurd (F3.symm.trans (hwf.trans F1)) (h.ne_of_mem h.mem_labels.1).2.1
  have := (EqvGen.rel _ _ (Step.bigon hb) : Joined f Fr (CircleJoined T') _ _)
  rw [show (3 - 1 : ZMod 4) = 2 by decide, ← X.map_slot, ← X.map_snd] at this
  exact (this.symm _ _).trans _ _ _ (h.lift hjj)

/-- Edges with one pair of nodes are on joined strands. -/
theorem joined {u v : T'.Dart} (huv : f.pair u = f.pair v) :
    Joined f Fr (CircleJoined T') u v := by
  obtain ⟨hb, hc, -, -, -⟩ := h.mem
  have hn := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hout : ∀ z, f.pair (X.map z) ≠ s(B.firstIn, B.first) := by
    intro z hz
    rcases h.pair_map z with ⟨-, e⟩ | ⟨e, hno, -⟩
    · rw [e, Sym2.eq_iff] at hz
      rcases hz with ⟨a, -⟩ | ⟨a, b⟩
      exacts [hn.2.1.1 a, hn.1.1 a.symm]
    · exact hno (e ▸ hz ▸ Sym2.mem_mk_left _ _)
  rcases h.dart_pair u with ⟨hu, ju⟩ | ⟨z, hu, ju⟩ <;>
    rcases h.dart_pair v with ⟨hv, jv⟩ | ⟨w, hv, jv⟩
  · exact ju.trans _ _ _ (jv.symm _ _)
  · exact absurd (hv.symm.trans (huv.symm.trans hu)) (hout w)
  · exact absurd (hu.symm.trans (huv.trans hv)) (hout z)
  refine ju.trans _ _ _ (EqvGen.trans _ _ _ ?_ (jv.symm _ _))
  have hzw : f.pair (X.map z) = f.pair (X.map w) := hu.symm.trans (huv.trans hv)
  -- strands with the substituted label
  have hmerge : ∀ z w, g.pair z = s(d, B.first) → g.pair w = s(B.third, B.first) →
      Joined f Fr (CircleJoined T') (X.map z) (X.map w) := by
    intro z w hz hw
    have hy : y = B.first := h.cert.middle w (hw.trans Sym2.eq_swap)
    have h0 : g.pair (inr (E 0)) = s(d, B.first) := by
      simp [Labels.pair, h.cert.value_in.1, h.cert.value_out.1]
    have h3 : g.pair (inr (E 3)) = g.pair w := by
      rw [hw]
      simp [Labels.pair, h.cert.value_in.2.2.2, h.cert.value_out.2.2.2, hy]
    exact (h.lift (h.cert.joined _ _ (hz.trans h0.symm))).trans _ _ _
      (((h.joined_ends hy).symm _ _).trans _ _ _ (h.lift (h.cert.joined _ _ h3)))
  rcases h.pair_map z with ⟨hz, hz'⟩ | ⟨hz, -⟩ <;> rcases h.pair_map w with ⟨hw, hw'⟩ | ⟨hw, -⟩
  · exact h.lift (h.cert.joined _ _ (hz.trans hw.symm))
  · exact hmerge z w hz (by rw [← hw, ← hzw, hz'])
  · exact (hmerge w z hw (by rw [← hz, hzw, hw'])).symm _ _
  · exact h.lift (h.cert.joined _ _ (by rw [← hz, ← hw, hzw]))

/-- The two ends of an edge are different nodes. -/
theorem value_ne (u : T'.Dart) : f.value u ≠ f.value (T'.edge u) := by
  intro e
  have hn := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hdiag : ∀ p q, f.pair u = s(p, q) → p = q := fun p q hpq => by
    have : s(f.value u, f.value u) = s(p, q) := by rw [← hpq, Labels.pair, ← e]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    exacts [a.symm.trans b, b.symm.trans a]
  rcases h.dart_pair u with ⟨hu, -⟩ | ⟨z, hu, -⟩
  · exact hn.1.2.1 (hdiag _ _ hu).symm
  · rcases h.pair_map z with ⟨-, hz⟩ | ⟨hz, -⟩
    · exact hn.1.1 (hdiag _ _ (hu.trans hz)).symm
    · exact h.cert.ne z (hdiag _ _ (hu.trans hz))

/-- Every edge is at an outer end or joins near nodes. -/
theorem spectrum (u : T'.Dart) : f.pair u = s(B.firstIn, B.first) ∨
    f.pair u = s(B.thirdIn, B.third) ∨ Near B Fr (f.value u) ∧ Near B Fr (f.value (T'.edge u)) := by
  rcases h.dart_pair u with ⟨hu, -⟩ | ⟨z, hu, -⟩
  · exact .inl hu
  have key : ∀ p q, f.pair u = s(p, q) → Near B Fr p → Near B Fr q →
      Near B Fr (f.value u) ∧ Near B Fr (f.value (T'.edge u)) := fun p q e hp hq => by
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, hp, hq]
  rcases h.pair_map z with ⟨-, hz⟩ | ⟨hz, -, -, -, e | ⟨e₁, e₂⟩⟩
  · exact .inr (.inr (key _ _ (hu.trans hz) (.inr (.inr (.inl rfl))) (.inr (.inl rfl))))
  · exact .inr (.inl (hu.trans (hz.trans e)))
  · exact .inr (.inr (key _ _ (hu.trans hz) e₁ e₂))

/-- All labels are known or private. -/
theorem mem_union (u : T'.Dart) :
    f.face u ∈ A ∪ Fr ∧ f.circle u ∈ A ∪ Fr ∧ f.value u ∈ A ∪ Fr := by
  obtain ⟨hN, hW, hS, hE, hl, hr⟩ := h.mem_labels
  obtain ⟨hb, hc, hn₁, -, -⟩ := h.mem
  have l : ∀ {v}, v ∈ A → v ∈ A ∪ Fr := fun hv => Finset.mem_union_left _ hv
  rcases X.dart_cases u with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := h.cert.mem z
    rw [h.map_face, h.map_circle, h.map_value, substNode]
    refine ⟨h.frame.2.2 h₁, h.frame.2.2 h₂, ?_⟩
    split
    exacts [l hc, h.frame.2.2 h₃]
  · rw [h.face_new.1, h.circle_new.1, h.value_new.1]
    exact ⟨l hW, l hl, l hb⟩
  · rw [h.face_new.2.2.2, h.circle_new.2.2.2, h.value_new.2.2.2]
    exact ⟨l hN, l hr, l hb⟩
  · rw [h.fst.1, h.fst.2.1, h.fst.2.2]
    exact ⟨l hN, l hl, l hn₁⟩
  · rw [h.snd.1, h.snd.2.1, h.snd.2.2]
    exact ⟨l hE, l hr, l hc⟩

/-- The labels of the over slots. -/
theorem overLabels {u : T'.Dart} (hu : IsOver T' u) : f.face u ∈ Fr ∨ f.circle u ∈ Fr ∨
    (f.face u = B.faceN ∧ f.circle u = B.circleR ∧ f.value u = B.fourthOut) ∨
    (f.face u = B.faceS ∧ f.circle u = B.circleL ∧ f.value u = B.secondOut) := by
  rcases X.over_cases hu with ⟨z, hz, rfl⟩ | rfl | rfl
  · rw [h.map_face, h.map_circle, h.map_value]
    rcases h.cert.overLabels z hz with e | e | ⟨e, -, -⟩ | ⟨e, e', e''⟩
    · exact .inl (h.frame.1 e)
    · exact .inr (.inl (h.frame.1 e))
    · exact .inl (e ▸ h.frame.2.1)
    · exact .inr (.inr (.inr ⟨e, e', by rw [e'']; exact h.subst_of_mem h.mem.2.2.2.2⟩))
  · exact .inl (h.face_new.2.1 ▸ h.frame.2.1)
  · exact .inr (.inr (.inl ⟨h.face_new.2.2.2, h.circle_new.2.2.2,
      h.value_new.2.2.2.trans h.fourthOut_eq.symm⟩))

/-- Face and circle determine the node of an over slot. -/
theorem determined {u v : T'.Dart} (hu : IsOver T' u) (hv : IsOver T' v)
    (hf : f.face u = f.face v) (hc : f.circle u = f.circle v) : f.value u = f.value v := by
  have hN := (h.ne_of_mem h.mem_labels.1).2.1
  rcases X.over_cases hu with ⟨z, hz, rfl⟩ | rfl | rfl <;>
    rcases X.over_cases hv with ⟨w, hw, rfl⟩ | rfl | rfl <;>
    simp only [h.map_face, h.map_circle, h.map_value, h.face_new.2.1, h.face_new.2.2.2,
      h.circle_new.2.1, h.circle_new.2.2.2] at hf hc ⊢
  · exact congrArg _ (h.cert.determined z w hz hw hf hc)
  · exact absurd ⟨hf, hc⟩ (h.over_map_ne hz).1
  · exact absurd ⟨hf, hc⟩ (h.over_map_ne hz).2
  · exact absurd ⟨hf.symm, hc.symm⟩ (h.over_map_ne hw).1
  · exact absurd hf.symm hN
  · exact absurd ⟨hf.symm, hc.symm⟩ (h.over_map_ne hw).2
  · exact absurd hf hN

/-- The new crossing is on top. -/
theorem top : ∃ c j, (j = 1 ∨ j = 3) ∧ f.face (slot T' c j) = B.faceN ∧
    f.circle (slot T' c j) = B.circleR ∧ FaceJoined T' (slot T' c j) (inr (E 0)) ∧
    CircleJoined T' (slot T' c j) (inr (E 3)) ∧ CircleJoined T' (slot T' c (3 - j)) (inr (E 0)) ∧
    Joined f Fr (CircleJoined T') (slot T' c (3 - j)) (inr (E 0)) ∧
    ∀ z, IsOver T' z → f.face z = B.faceN → f.circle z = B.circleR → z = slot T' c j := by
  refine ⟨X.new, 3, .inr rfl, h.face_new.2.2.2, h.circle_new.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · have := FaceStep.turn X.new 0
    rw [X.edge_fst, show (0 - 1 : ZMod 4) = 3 by decide] at this
    exact .symm _ _ (.rel _ _ this)
  · exact X.edge_snd ▸ .rel _ _ (CircleStep.edge _)
  · rw [sub_self]
    exact X.edge_fst ▸ .rel _ _ (CircleStep.edge _)
  · rw [sub_self]
    exact X.edge_fst ▸ .rel _ _ (Step.edge _)
  · intro u hu hf hc
    rcases X.over_cases hu with ⟨z, hz, rfl⟩ | rfl | rfl
    · rw [h.map_face] at hf
      rw [h.map_circle] at hc
      exact absurd ⟨hf, hc⟩ (h.over_map_ne hz).2
    · exact absurd (hf.symm.trans h.face_new.2.1) (h.ne_of_mem h.mem_labels.1).2.1
    · rfl

/-- The old bottom crossing stays at the bottom. -/
theorem bottom (hx : B.secondOut = B.third) : ∃ c j, (j = 1 ∨ j = 3) ∧
    f.face (slot T' c j) = B.faceS ∧ f.circle (slot T' c j) = B.circleL ∧
    FaceJoined T' (slot T' c j) (inr (E 2)) ∧ CircleJoined T' (slot T' c j) (inr (E 1)) ∧
    CircleJoined T' (slot T' c (3 - j)) (inr (E 2)) ∧
    Joined f Fr (CircleJoined T') (slot T' c (3 - j)) (inr (E 2)) := by
  obtain ⟨c, j, hj, hjf, hjc, hj2, hj1, hj2', hjj⟩ := h.cert.bottom hx
  obtain ⟨m1, m2⟩ := h.map_other
  refine ⟨X.old c, j, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← X.map_slot]
  · exact (h.map_face _).trans hjf
  · exact (h.map_circle _).trans hjc
  · exact m2.symm ▸ X.faceJoined hj2
  · exact m1.symm ▸ X.circleJoined hj1
  · exact m2.symm ▸ X.circleJoined hj2'
  · exact m2.symm ▸ h.lift hjj

/-- **The certificate after a crossing beside.** -/
theorem isCertificate : IsCertificate E A B f Fr := by
  obtain ⟨p1, p2, q0, q3⟩ := edges (X := X)
  obtain ⟨m1, m2⟩ := h.map_other
  have hv := h.cert.value_in
  have ho := h.cert.value_out
  have hx := h.subst_of_mem h.mem.2.2.2.2
  have hb := h.subst_of_mem h.mem.1
  have hc := h.subst_of_mem h.mem.2.1
  have hn₂ := h.subst_of_mem h.mem.2.2.2.1
  constructor
  case valid => exact h.isValid
  case disjoint => exact h.disjoint
  case mem => exact h.mem_union
  case toHasEnds =>
    constructor
    case value_in =>
      rw [m1, m2]
      exact ⟨h.fst.2.2, by rw [h.map_value, hv.2.1]; exact hb,
        by rw [h.map_value, hv.2.2.1]; exact hn₂, h.snd.2.2⟩
    case value_out =>
      rw [m1, m2, X.map_edge, X.map_edge, q0, q3]
      exact ⟨h.value_new.1, by rw [h.map_value, ho.2.1]; exact hx,
        by rw [h.map_value, ho.2.2.1]; exact hc, h.value_new.2.2.2.trans h.fourthOut_eq.symm⟩
    case face_in =>
      rw [m1, m2, h.map_face, h.map_face]
      exact ⟨h.fst.1, h.cert.face_in.2.1, h.cert.face_in.2.2.1, h.snd.1⟩
    case face_out =>
      rw [m1, m2, X.map_edge, X.map_edge, q0, q3, h.map_face, h.map_face]
      exact ⟨h.face_new.1, h.cert.face_out.2.1, h.cert.face_out.2.2.1, h.face_new.2.2.2⟩
    case circle_end =>
      rw [m1, m2, h.map_circle, h.map_circle]
      exact ⟨h.fst.2.1, h.cert.circle_end.2.1, h.cert.circle_end.2.2.1, h.snd.2.1⟩
  case face_round =>
    have := FaceStep.turn X.new 0
    rw [X.edge_fst, show (0 - 1 : ZMod 4) = 3 by decide] at this
    exact q3 ▸ .symm _ _ (.rel _ _ this)
  case circle_round =>
    have h1 := X.circleJoined h.cert.circle_round.1
    have h2 := X.circleJoined h.cert.circle_round.2
    rw [X.map_fst, ← m1] at h1
    rw [X.map_snd, ← m2] at h2
    exact ⟨((q0 ▸ .rel _ _ (CircleStep.edge _) : CircleJoined T' (inr (E 0)) _).trans _ _ _
      (.symm _ _ (.rel _ _ (CircleStep.arc _)))).trans _ _ _ h1,
      h2.trans _ _ _ ((EqvGen.rel _ _ (CircleStep.arc' X.new)).symm _ _ |>.trans _ _ _
        (X.edge_snd ▸ .rel _ _ (CircleStep.edge _)))⟩
  case ne => exact h.value_ne
  case spectrum => exact h.spectrum
  case middle => exact fun _ _ => h.fourthOut_eq
  case joined => exact fun _ _ => h.joined
  case overLabels => exact fun _ => h.overLabels
  case determined => exact fun _ _ => h.determined
  case top => exact fun _ => h.top
  case bottom => exact h.bottom

end BesideStep

/-- **A crossing beside.** -/
theorem IsCertified.beside {s : Shape} (hE : Function.Bijective E)
    (X : Extension T T' (E 0) (E 3) 1 2 0 3) (h : IsCertified T E s) :
    IsCertified T' E s.beside := by
  intro A B hB
  obtain ⟨hy, hn, -, hxn₁, hxn₂⟩ := Boundary.beside_facts hB
  have hA := hB.subset
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨hbA, hcA, hn₁A, hn₂A, hxA, -, hNA, hWA, hSA, hEA, hlA, hrA⟩ := hA
  -- three labels that are not in use
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset A
  obtain ⟨N', hN'⟩ := Infinite.exists_notMem_finset (insert d A)
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (insert d (insert N' A))
  simp only [Finset.mem_insert, not_or] at hN' he
  let y : ℕ := match s with
    | .parallel => B.first
    | .mixed => B.first
    | .series => B.secondOut
    | .general => e
  let A' : Finset ℕ := insert d (insert N' (insert e A))
  have hne : ∀ {v}, v ∈ A → d ≠ v ∧ v ≠ d ∧ e ≠ v ∧ v ≠ e := fun {v} hv =>
    ⟨fun h => hd (h ▸ hv), fun h => hd (h ▸ hv), fun h => he.2.2 (h ▸ hv),
      fun h => he.2.2 (h ▸ hv)⟩
  have hde : d ≠ e ∧ e ≠ d := ⟨Ne.symm he.1, he.1⟩
  have hsub : A ⊆ A' := fun v hv => by simp [A', hv]
  have hfit : ({ B with firstIn := d, faceN := N', fourthOut := y } : Boundary).Fits s A' := by
    refine ⟨?_, ?_, ?_, fun h => hN'.2 ?_, hB.circles_ne⟩
    · cases s <;> simp [y, A', hbA, hcA, hn₂A, hxA, hWA, hSA, hEA, hlA, hrA]
    · have ht := hB.ties
      cases s <;> simp_all [y, Shape.beside, Boundary.Ties]
    · have hm := hB.nodup
      cases s <;> simp [y, Shape.beside, Boundary.nodes] at hm ⊢ <;>
        simp [hm, hde, hne hbA, hne hcA, hne hn₂A, hne hxA]
    · exact (show N' = B.faceS from h) ▸ hSA
  obtain ⟨g, Fr', hg⟩ := h A' _ hfit
  obtain ⟨F, hF, hFs, hFe⟩ := X.exists_label g.face
    (fun j => if j = 0 then B.faceW else if j = 1 then N' else if j = 2 then B.faceE else B.faceN)
    (fun z => if z = E 0 then B.faceN else if z = E 3 then B.faceE else g.face (inr z))
    (by rw [hg.face_in.1]; rfl) (by rw [hg.face_in.2.2.2]; rfl) (fun z h₁ h₂ => by simp [h₁, h₂])
  obtain ⟨C, hC, hCs, hCe⟩ := X.exists_label g.circle
    (fun j => if j = 0 ∨ j = 1 then B.circleL else B.circleR)
    (fun z => g.circle (inr z))
    (by rw [hg.circle_end.1]; rfl) (by rw [hg.circle_end.2.2.2]; rfl) (fun z _ _ => rfl)
  obtain ⟨V, hV, hVs, hVe⟩ := X.exists_label (fun x => substNode d B.third (g.value x))
    (fun j => if j = 0 ∨ j = 3 then B.first else B.third)
    (fun z => if z = E 0 then B.firstIn else if z = E 3 then B.third
      else substNode d B.third (g.value (inr z)))
    (by rw [hg.value_in.1]; exact (if_pos rfl).symm)
    (by rw [hg.value_in.2.2.2]; exact (if_neg (hne hcA).2.1).symm)
    (fun z h₁ h₂ => by simp [h₁, h₂])
  have h30 : E 3 ≠ E 0 := by simp [hE.injective.eq_iff]
  let Fr : Finset ℕ := insert d (insert N' (insert e Fr'))
  refine ⟨⟨F, C, V⟩, Fr, BesideStep.isCertificate (X := X) (A' := A') (d := d) (N' := N')
    (y := y) (g := g) (Fr' := Fr') ?_⟩
  constructor
  case bijective => exact hE
  case cert => exact hg
  case mem => exact ⟨hbA, hcA, hn₁A, hn₂A, hxA⟩
  case mem_labels => exact ⟨hNA, hWA, hSA, hEA, hlA, hrA⟩
  case fourthOut_eq => exact hy
  case nodup => exact hn
  case secondOut_ne => exact ⟨hxn₁, hxn₂⟩
  case faces_ne => exact hB.faces_ne
  case circles_ne => exact hB.circles_ne
  case subset => exact hsub
  case fresh => exact ⟨hd, hN'.2, by simp [A'], by simp [A']⟩
  case y_ne =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    cases s <;> simp [y, hne hbA, hne hxA, hne hn₁A, hne hn₂A, hde, hn.1.2.1, hn.1.2.2, hxn₁, hxn₂]
  case near_y => cases s <;> simp [y, Near, Fr]
  case disjoint =>
    simp only [Fr, Finset.disjoint_insert_left, hd, hN'.2, he.2.2, not_false_eq_true, true_and]
    exact Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 hg.disjoint hv (hsub hv')
  case frame =>
    refine ⟨fun v hv => by simp [Fr, hv], by simp [Fr], fun v hv => ?_⟩
    simp only [A', Fr, Finset.mem_union, Finset.mem_insert] at hv ⊢
    tauto
  case map_face => exact hF
  case map_circle => exact hC
  case map_value => exact hV
  case face_new => simp only [hFs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case circle_new => simp only [hCs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case value_new => simp only [hVs]; exact ⟨rfl, rfl, rfl, rfl⟩
  case fst => simp [hFe, hCe, hVe, hg.circle_end.1]
  case snd => simp [hFe, hCe, hVe, h30, hg.circle_end.2.2.2]

end SkeinStructure.Guts.UpperTangle
