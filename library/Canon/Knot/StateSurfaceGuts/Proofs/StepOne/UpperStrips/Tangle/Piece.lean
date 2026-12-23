/-
The tangles of an admissible Montesinos diagram as pieces of a row.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Behind
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Beside

/-!
# Pieces of a row

In the row a positive tangle keeps its certificate.  In a negative tangle the two nodes on the
left are one, so are the two on the right, and the upper and the lower circle are one: the last
crossing, which is behind, then makes bigons with the top and the bottom of the rest, where these
meet the same nodes.

Route: Futer–Kalfagianni–Purcell, chapter 8.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.IsPiece`: labels of a tangle that is part of a row.

## Main results

* `SkeinStructure.Guts.UpperTangle.IsCertified.exists_isPiece`: a positive tangle.
* `SkeinStructure.Guts.UpperTangle.IsCertified.exists_isPiece_behind`: a negative tangle.
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Relation Sum

variable {T T' : TangleB.PD 2 2} {E : Fin 4 → Fin 2 ⊕ Fin 2}

/-- The labels of a piece: the pairs of nodes without a private one are those at the four ends
and `mid`, and edges with one pair are on joined strands. -/
structure IsPiece (E : Fin 4 → Fin 2 ⊕ Fin 2) (A : Finset ℕ) (B : Boundary) (mid : Sym2 ℕ)
    (R : T.Dart → T.Dart → Prop) (f : Labels T) (Fr : Finset ℕ) : Prop extends HasEnds E B f where
  valid : f.IsValid
  disjoint : Disjoint Fr A
  mem : ∀ d, f.face d ∈ A ∪ Fr ∧ f.circle d ∈ A ∪ Fr ∧ f.value d ∈ A ∪ Fr
  circle_round : CircleJoined T (inr (E 0)) (inr (E 1)) ∧ CircleJoined T (inr (E 2)) (inr (E 3))
  ne : ∀ d, f.value d ≠ f.value (T.edge d)
  spectrum : ∀ d, (∃ k, f.pair d = f.pair (inr (E k))) ∨ f.pair d = mid ∨
    f.value d ∈ Fr ∨ f.value (T.edge d) ∈ Fr
  joined : ∀ d e, f.pair d = f.pair e → Joined f Fr R d e
  overLabels : ∀ z, IsOver T z → f.face z ∈ Fr ∨ f.circle z ∈ Fr ∨
    (f.face z = B.faceN ∧ f.circle z = B.circleR ∧ f.value z = B.fourthOut) ∨
    (f.face z = B.faceS ∧ f.circle z = B.circleL ∧ f.value z = B.secondOut)
  determined : ∀ z z', IsOver T z → IsOver T z' → f.face z = f.face z' →
    f.circle z = f.circle z' → f.value z = f.value z'

/-- An edge between two of three nodes has one of three pairs. -/
theorem sym2_of_mem_three {a b c v w : ℕ} (hne : v ≠ w) (hv : v = a ∨ v = b ∨ v = c)
    (hw : w = a ∨ w = b ∨ w = c) : s(v, w) = s(a, b) ∨ s(v, w) = s(a, c) ∨ s(v, w) = s(b, c) := by
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | simp

/-- Labels with the same faces and circles have the same joined strands. -/
theorem joined_congr {f f' : Labels T} {Fr Fr' : Finset ℕ} {R : T.Dart → T.Dart → Prop}
    (hf : f'.face = f.face) (hc : f'.circle = f.circle) (hFr : Fr ⊆ Fr') {u v : T.Dart}
    (h : Joined f Fr R u v) : Joined f' Fr' R u v := by
  refine EqvGen.mono (fun a b e => ?_) _ _ h
  cases e with
  | edge => exact .edge _
  | straightOn c => exact .straightOn c
  | bigon hb =>
    exact .bigon ⟨hb.isOver, hb.isOver', hb.face_joined, hb.circle_joined, hb.circle_joined',
      by rw [hf, hc]; exact hb.mem.imp (hFr ·) (hFr ·), by rw [hf, hc]; exact hb.unique⟩

/-- The labels with the node `a` renamed `b`. -/
def Labels.rename (f : Labels T) (a b : ℕ) : Labels T :=
  { f with value := fun x => if f.value x = a then b else f.value x }

/-- The node at the third end renamed: its edge gets the new pair, all others keep theirs, and
none of these had the new pair. -/
theorem IsCertificate.pair_rename {A : Finset ℕ} {B : Boundary} {g : Labels T} {Fr : Finset ℕ}
    {d b : ℕ} (hg : IsCertificate E (insert d A) { B with thirdIn := d } g Fr)
    (hA : B.first ∈ A ∧ B.third ∈ A ∧ B.firstIn ∈ A ∧ B.secondOut ∈ A ∧ B.fourthOut ∈ A)
    (hd : d ∉ A) (hbA : b ∈ A)
    (hb : b ≠ B.first ∧ b ≠ B.third ∧ b ≠ B.secondOut ∧ b ≠ B.fourthOut)
    (hn : B.first ≠ B.third ∧ B.firstIn ≠ B.third) (z : T.Dart) :
    (g.pair z = s(d, B.third) ∧ (g.rename d b).pair z = s(b, B.third)) ∨
      ((g.rename d b).value z = g.value z ∧ (g.rename d b).value (T.edge z) = g.value (T.edge z) ∧
        g.pair z ≠ s(b, B.third)) := by
  obtain ⟨hA₁, hA₂, hA₃, hA₄, hA₅⟩ := hA
  have key : ∀ v, Near ({ B with thirdIn := d } : Boundary) Fr v → v ≠ d ∧ v ≠ b := by
    have hout : ∀ {v}, v ∈ Fr → v ∉ insert d A := fun hv => Finset.disjoint_left.1 hg.disjoint hv
    intro v hv
    rcases hv with hv | rfl | rfl | rfl | rfl
    · exact ⟨fun e => hout hv (e ▸ Finset.mem_insert_self _ _),
        fun e => hout hv (e ▸ Finset.mem_insert_of_mem hbA)⟩
    exacts [⟨fun e => hd (e ▸ hA₁), Ne.symm hb.1⟩, ⟨fun e => hd (e ▸ hA₂), Ne.symm hb.2.1⟩,
      ⟨fun e => hd (e ▸ hA₄), Ne.symm hb.2.2.1⟩, ⟨fun e => hd (e ▸ hA₅), Ne.symm hb.2.2.2⟩]
  rcases hg.spectrum z with e | e | ⟨e₁, e₂⟩
  · have h₁ : B.firstIn ≠ d := fun e => hd (e ▸ hA₃)
    have h₂ : B.first ≠ d := fun e => hd (e ▸ hA₁)
    have hno : g.pair z ≠ s(b, B.third) := by
      intro e'
      rw [e] at e'
      rcases Sym2.eq_iff.1 e' with ⟨-, c⟩ | ⟨c, -⟩
      exacts [hn.1 c, hn.2 c]
    rcases Sym2.eq_iff.1 e with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      exact .inr ⟨if_neg (by rw [a]; assumption), if_neg (by rw [a']; assumption), hno⟩
  · refine .inl ⟨e, ?_⟩
    have h₂ : B.third ≠ d := fun e => hd (e ▸ hA₂)
    rcases Sym2.eq_iff.1 e with ⟨a, a'⟩ | ⟨a, a'⟩ <;> simp only at a a' <;>
      simp [Labels.pair, Labels.rename, a, a', h₂, Sym2.eq_swap]
  · refine .inr ⟨if_neg (key _ e₁).1, if_neg (key _ e₂).1, fun e => ?_⟩
    rcases Sym2.eq_iff.1 e with ⟨c, -⟩ | ⟨-, c⟩
    exacts [(key _ e₁).2 c, (key _ e₂).2 c]

/-- **A positive tangle in the row.**  The node arriving by the third end may be that arriving by
the first one. -/
theorem IsCertified.exists_isPiece {s : Shape} (h : IsCertified T E s.beside) {A : Finset ℕ}
    {B : Boundary} (hA : ∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut, B.fourthOut,
      B.faceN, B.faceW, B.faceS, B.faceE, B.circleL, B.circleR], v ∈ A)
    (hy : B.fourthOut = B.first) (hx : s.beside = .parallel → B.secondOut = B.third)
    (hx' : s.beside ≠ .parallel → B.secondOut ≠ B.third)
    (hn : [B.first, B.third, B.firstIn].Nodup)
    (hxb : B.secondOut ≠ B.first ∧ B.secondOut ≠ B.firstIn)
    (hn₂ : B.thirdIn ≠ B.first ∧ B.thirdIn ≠ B.third ∧ B.thirdIn ≠ B.secondOut)
    (hN : B.faceN ≠ B.faceS) (hlr : B.circleL ≠ B.circleR) :
    ∃ f Fr, IsPiece E A B s(B.third, B.secondOut) (CircleJoined T) f Fr := by
  have hA' := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA'
  obtain ⟨hbA, hcA, hn₁A, hn₂A, hxA, hyA, hA'⟩ := hA'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset A
  have hne : ∀ {v}, v ∈ A → d ≠ v ∧ v ≠ d := fun {v} hv =>
    ⟨fun h => hd (h ▸ hv), fun h => hd (h ▸ hv)⟩
  have hfit : ({ B with thirdIn := d } : Boundary).Fits s.beside (insert d A) := by
    refine ⟨?_, ?_, ?_, hN, hlr⟩
    · simp [hbA, hcA, hn₁A, hxA, hyA, hA']
    · cases s <;> simp [Shape.beside, Boundary.Ties, hy] at hx ⊢
      exact hx
    · cases s
      case parallel =>
        simp [Shape.beside, Boundary.nodes, hn.1, hn.2.1, hne hbA, hne hcA, hne hn₁A]
      all_goals
        have hxc := hx' (by simp [Shape.beside])
        simp [Shape.beside, Boundary.nodes, hn.1, hn.2.1, hne hbA, hne hcA, hne hn₁A, hne hxA,
          Ne.symm hxb.1, Ne.symm hxb.2, Ne.symm hxc]
  obtain ⟨g, Fr', hg⟩ := h (insert d A) _ hfit
  have hold := hg.pair_rename (b := B.thirdIn) ⟨hbA, hcA, hn₁A, hxA, hyA⟩ hd hn₂A
    ⟨hn₂.1, hn₂.2.1, hn₂.2.2, fun e => hn₂.1 (e.trans hy)⟩ ⟨hn.1.1, Ne.symm hn.2.1⟩
  let f : Labels T := g.rename d B.thirdIn
  have hk : ∀ {v}, v ∈ A → (if v = d then B.thirdIn else v) = v := fun hv => if_neg (hne hv).2
  have hends : HasEnds E B f := by
    obtain ⟨v0, v1, v2, v3⟩ := hg.value_in
    obtain ⟨w0, w1, w2, w3⟩ := hg.value_out
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hg.face_in, hg.face_out, hg.circle_end⟩ <;>
      simp [f, Labels.rename, v0, v1, v2, v3, w0, w1, w2, w3, hk hn₁A, hk hbA, hk hcA, hk hxA,
        hk hyA]
  have hpair : ∀ k, f.pair (inr (E k)) = s(f.value (inr (E k)), f.value (T.edge (inr (E k)))) :=
    fun k => rfl
  refine ⟨f, insert d Fr', ⟨hends, ?_, ?_, ?_, hg.circle_round, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hg.valid.circle_edge, hg.valid.circle_arc, hg.valid.circle_arc', hg.valid.face_edge,
      fun c => congrArg (fun v => if v = d then B.thirdIn else v) (hg.valid.value_edge c),
      fun c => congrArg (fun v => if v = d then B.thirdIn else v) (hg.valid.value_band c),
      fun c => congrArg (fun v => if v = d then B.thirdIn else v) (hg.valid.value_edge' c),
      fun c => congrArg (fun v => if v = d then B.thirdIn else v) (hg.valid.value_band' c)⟩
  · simp only [Finset.disjoint_insert_left, hd, not_false_eq_true, true_and]
    exact hg.disjoint.mono_right (Finset.subset_insert _ _)
  · intro z
    obtain ⟨h₁, h₂, h₃⟩ := hg.mem z
    have l : ∀ {v}, v ∈ insert d A ∪ Fr' → v ∈ A ∪ insert d Fr' := fun {v} hv => by
      simp only [Finset.mem_union, Finset.mem_insert] at hv ⊢
      tauto
    refine ⟨l h₁, l h₂, ?_⟩
    show (if g.value z = d then B.thirdIn else g.value z) ∈ _
    split
    exacts [Finset.mem_union_left _ hn₂A, l h₃]
  · intro z e
    rcases hold z with ⟨-, a⟩ | ⟨a, b, -⟩
    · have a' : s(f.value z, f.value z) = s(B.thirdIn, B.third) :=
        (congrArg (fun v => s(f.value z, v)) e).trans a
      rcases Sym2.eq_iff.1 a' with ⟨c, c'⟩ | ⟨c, c'⟩
      exacts [hn₂.2.1 (c.symm.trans c'), hn₂.2.1 (c'.symm.trans c)]
    · exact hg.ne z (a.symm.trans (e.trans b))
  · intro z
    rcases hold z with ⟨-, a⟩ | ⟨a, a', -⟩
    · exact .inl ⟨2, by
        rw [a, hpair, hends.value_in.2.2.1, hends.value_out.2.2.1]⟩
    have hz : f.pair z = g.pair z := by rw [Labels.pair, Labels.pair, a, a']
    rcases hg.spectrum z with e | e | ⟨e₁, e₂⟩
    · exact .inl ⟨0, by rw [hz, e, hpair, hends.value_in.1, hends.value_out.1]⟩
    · have hmem : d ∈ g.pair z := e ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hmem with c | c
      · have := a.trans c.symm
        simp [Labels.rename, ← c] at this
        exact absurd this (hne hn₂A).2
      · have := a'.trans c.symm
        simp [Labels.rename, ← c] at this
        exact absurd this (hne hn₂A).2
    rcases e₁ with e₁ | e₁
    · exact .inr (.inr (.inl (by rw [a]; exact Finset.mem_insert_of_mem e₁)))
    rcases e₂ with e₂ | e₂
    · exact .inr (.inr (.inr (by rw [a']; exact Finset.mem_insert_of_mem e₂)))
    have hv : ∀ {v}, v = B.first ∨ v = B.third ∨ v = B.secondOut ∨ v = B.fourthOut →
        v = B.first ∨ v = B.third ∨ v = B.secondOut := fun hv =>
      hv.elim .inl fun hv => hv.elim (fun e => .inr (.inl e)) fun hv =>
        hv.elim (fun e => .inr (.inr e)) fun e => .inl (e.trans hy)
    rcases sym2_of_mem_three (a := B.first) (b := B.third) (c := B.secondOut) (hg.ne z)
      (hv e₁) (hv e₂) with e | e | e
    · exact .inl ⟨3, hz.trans (e.trans (by
        rw [hpair, hends.value_in.2.2.2, hends.value_out.2.2.2, hy, Sym2.eq_swap]))⟩
    · exact .inl ⟨1, hz.trans (e.trans (by
        rw [hpair, hends.value_in.2.1, hends.value_out.2.1]))⟩
    · exact .inr (.inl (hz.trans e))
  · intro u v huv
    refine joined_congr (f := g) (f' := f) rfl rfl (Finset.subset_insert _ _) (hg.joined u v ?_)
    have hp : ∀ z, f.value z = g.value z → f.value (T.edge z) = g.value (T.edge z) →
        f.pair z = g.pair z := fun z a a' => by rw [Labels.pair, Labels.pair, a, a']
    rcases hold u with ⟨au, au'⟩ | ⟨au, au', nu⟩ <;>
      rcases hold v with ⟨av, av'⟩ | ⟨av, av', nv⟩
    · exact au.trans av.symm
    · exact absurd ((hp v av av').symm.trans (huv.symm.trans au')) nv
    · exact absurd ((hp u au au').symm.trans (huv.trans av')) nu
    · rw [← hp u au au', ← hp v av av', huv]
  · intro z hz
    rcases hg.overLabels z hz with e | e | ⟨e, e', e''⟩ | ⟨e, e', e''⟩
    · exact .inl (Finset.mem_insert_of_mem e)
    · exact .inr (.inl (Finset.mem_insert_of_mem e))
    · exact .inr (.inr (.inl ⟨e, e',
        (congrArg (fun v => if v = d then B.thirdIn else v) e'').trans (hk hyA)⟩))
    · exact .inr (.inr (.inr ⟨e, e',
        (congrArg (fun v => if v = d then B.thirdIn else v) e'').trans (hk hxA)⟩))
  · intro z z' hz hz' h₁ h₂
    exact congrArg (fun v => if v = d then B.thirdIn else v) (hg.determined z z' hz hz' h₁ h₂)

/-- The circles of a tangle whose first and fourth end are joined outside. -/
def TiedJoined (T : TangleB.PD 2 2) (E : Fin 4 → Fin 2 ⊕ Fin 2) : T.Dart → T.Dart → Prop :=
  EqvGen fun u v => CircleStep T u v ∨ u = inr (E 0) ∧ v = inr (E 3)

/-- Joined circles are tied. -/
theorem tiedJoined_of_circleJoined {u v : T.Dart} (h : CircleJoined T u v) :
    TiedJoined T E u v :=
  EqvGen.mono (fun _ _ e => Or.inl e) _ _ h

/-- The two ends that are joined outside are tied. -/
theorem tiedJoined_ends : TiedJoined T E (inr (E 0)) (inr (E 3)) :=
  .rel _ _ (.inr ⟨rfl, rfl⟩)

namespace BehindStep

variable {X : Extension T T' (E 3) (E 2) 0 1 3 2} {A A' : Finset ℕ} {B : Boundary}
  {p E' r' y : ℕ} {g : Labels T} {f : Labels T'} {Fr' Fr : Finset ℕ}
  (h : BehindStep X A A' B p E' r' y g f Fr' Fr)
include h

/-- Where the old top strand ends at the first node, the new crossing makes a bigon with it. -/
theorem joined_top (hy : y = B.first) (hl : B.circleR ≠ r') :
    Joined f Fr (TiedJoined T' E) (X.map (inr (E 3))) (X.map (inr (E 0))) := by
  obtain ⟨c, j, hj, hjf, hjc, hj0, hj3, hj0', hjj, hju⟩ := h.cert.top hy
  obtain ⟨p0, -, -, -⟩ := edges (X := X)
  obtain ⟨m0, -⟩ := h.map_other
  have hb : IsBigon f Fr (TiedJoined T' E) X.new 3 (X.old c) j := by
    refine ⟨.inr rfl, hj, ?_, ?_, ?_, .inr ?_, ?_⟩
    · have := FaceStep.turn X.new 0
      rw [p0, show (0 - 1 : ZMod 4) = 3 by decide] at this
      rw [← X.map_slot]
      exact ((EqvGen.rel _ _ this).symm _ _).trans _ _ _
        ((X.faceJoined h.cert.face_round).trans _ _ _ (.symm _ _ (X.faceJoined hj0)))
    · rw [sub_self, ← X.map_fst, ← X.map_slot]
      exact tiedJoined_of_circleJoined (X.circleJoined hj3)
    · rw [← X.map_slot]
      have h3 : CircleJoined T' (inr (E 3)) (slot T' X.new 3) :=
        X.edge_fst ▸ .symm _ _ (.rel _ _ (CircleStep.edge _))
      refine (tiedJoined_of_circleJoined (X.circleJoined hj0')).trans _ _ _ ?_
      rw [← m0]
      exact tiedJoined_ends.trans _ _ _ (tiedJoined_of_circleJoined h3)
    · rw [← X.map_slot, h.map_circle, hjc]
      exact h.frame.2.1
    · intro w hw hwf hwc
      rw [← X.map_slot] at hwf hwc ⊢
      rw [h.map_face, hjf] at hwf
      rw [h.map_circle, hjc] at hwc
      rcases X.over_cases hw with ⟨w', hw', rfl⟩ | rfl | rfl
      · rw [h.map_face] at hwf
        rw [h.map_circle] at hwc
        rw [hju w' hw' hwf hwc]
      · exact absurd (hwf.symm.trans h.face_new.2.1) h.faces_ne
      · exact absurd (h.circle_new.2.2.2.symm.trans hwc) hl
  have := (EqvGen.rel _ _ (Step.bigon hb) : Joined f Fr (TiedJoined T' E) _ _)
  rw [sub_self, ← X.map_fst, ← X.map_slot] at this
  exact this.trans _ _ _ (h.lift (fun _ _ => tiedJoined_of_circleJoined) hjj)

/-- Where the old bottom strand ends at the third node, the new crossing makes a bigon with it. -/
theorem joined_bottom (hx : B.secondOut = B.fourthOut) (hl : B.circleL ≠ r') :
    Joined f Fr (TiedJoined T' E) (X.map (inr (E 2))) (slot T' X.new 2) := by
  obtain ⟨c, j, hj, hjf, hjc, hj2, hj1, hj2', hjj⟩ := h.cert.bottom hx
  obtain ⟨-, m1⟩ := h.map_other
  have hb : IsBigon f Fr (TiedJoined T' E) (X.old c) j X.new 1 := by
    refine ⟨hj, .inl rfl, ?_, ?_, ?_, .inr (h.circle_new.2.1 ▸ h.frame.2.1), ?_⟩
    · rw [← X.map_slot, ← X.map_snd]
      exact X.faceJoined hj2
    · rw [← X.map_slot, ← X.map_snd]
      exact tiedJoined_of_circleJoined (.symm _ _ (X.circleJoined hj2'))
    · rw [show (3 - 1 : ZMod 4) = 2 by decide, ← X.map_slot]
      have h3 : CircleJoined T' (slot T' X.new 2) (inr (E 3)) :=
        (EqvGen.symm _ _ (.rel _ _ (CircleStep.arc' _))).trans _ _ _
          (X.edge_fst ▸ .rel _ _ (CircleStep.edge _))
      have h1 : CircleJoined T' (inr (E 0)) (X.map (slot T c j)) :=
        (m1 ▸ h.circle_round.1 : CircleJoined T' (inr (E 0)) (X.map (inr (E 1)))).trans _ _ _
          (.symm _ _ (X.circleJoined hj1))
      exact (tiedJoined_of_circleJoined h3).trans _ _ _
        ((tiedJoined_ends.symm _ _).trans _ _ _ (tiedJoined_of_circleJoined h1))
    · intro w hw hwf hwc
      rw [h.face_new.2.1] at hwf
      rw [h.circle_new.2.1] at hwc
      rcases X.over_cases hw with ⟨w', hw', rfl⟩ | rfl | rfl
      · rw [h.map_face] at hwf
        rw [h.map_circle] at hwc
        exact absurd ⟨hwf, hwc⟩ (h.over_map_ne hl hw').1
      · rfl
      · exact absurd (h.face_new.2.2.2.symm.trans hwf) h.faces_ne
  have := (EqvGen.rel _ _ (Step.bigon hb) : Joined f Fr (TiedJoined T' E) _ _)
  rw [show (3 - 1 : ZMod 4) = 2 by decide, ← X.map_slot] at this
  exact ((h.lift (fun _ _ => tiedJoined_of_circleJoined) hjj).symm _ _).trans _ _ _ this

/-- **A closed negative tangle**: the nodes on either side and the two circles are one. -/
theorem isPiece (hp : p ∈ A') (hfirst : B.firstIn = B.fourthOut) (hthird : B.thirdIn = B.secondOut)
    (hcirc : B.circleR = B.circleL) (hl : B.circleL ≠ r') (hy : y ≠ p ∧ y ≠ B.third)
    (hu : B.third ≠ B.first ∧ B.third ≠ B.fourthOut ∧ B.third ≠ B.secondOut)
    (ht : B.first ≠ B.fourthOut) :
    IsPiece E A B s(B.secondOut, B.fourthOut) (TiedJoined T' E) f Fr := by
  obtain ⟨-, hc, -, -, -, -⟩ := h.mem
  have hends := h.hasEnds
  -- the old edges
  have hmap : ∀ z, (g.pair z = s(p, B.first) ∧ f.pair (X.map z) = s(B.fourthOut, B.first)) ∨
      (f.pair (X.map z) = g.pair z ∧ (g.pair z = s(B.third, B.fourthOut) ∨
        (Near B Fr (g.value z) ∧ g.value z ≠ B.third) ∧
          Near B Fr (g.value (T.edge z)) ∧ g.value (T.edge z) ≠ B.third)) := by
    intro z
    have hpair : f.pair (X.map z) = s(if g.value z = p then B.firstIn else g.value z,
        if g.value (T.edge z) = p then B.firstIn else g.value (T.edge z)) := by
      show s(f.value _, f.value _) = _
      rw [X.map_edge, h.map_value, h.map_value]
    have key : ∀ v, Near (B.inner p E' r' y) Fr' v → Near B Fr v ∧ v ≠ B.third ∧ v ≠ p := by
      intro v hv
      obtain ⟨hn, hvp⟩ := h.near hp hy.1 hv
      refine ⟨hn, ?_, hvp⟩
      rcases hv with hv | rfl | rfl | rfl | rfl
      exacts [fun e => (h.not_mem_of_mem hc).2 (e ▸ hv), Ne.symm hu.1, Ne.symm hu.2.1,
        Ne.symm hu.2.2, hy.2]
    rcases h.cert.spectrum z with e | e | ⟨e₁, e₂⟩
    · refine .inl ⟨e, hpair.trans ?_⟩
      rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [Boundary.inner] at a b <;>
        rw [a, b, if_pos rfl, if_neg h.subst_ne.1, hfirst]
      exact Sym2.eq_swap
    · refine .inr ⟨?_, .inl e⟩
      rw [hpair]
      rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
      · rw [if_neg (a ▸ h.subst_ne.2.1), if_neg (b ▸ h.subst_ne.2.2.2)]
        rfl
      · rw [if_neg (a ▸ h.subst_ne.2.2.2), if_neg (b ▸ h.subst_ne.2.1)]
        rfl
    · obtain ⟨a₁, b₁, c₁⟩ := key _ e₁
      obtain ⟨a₂, b₂, c₂⟩ := key _ e₂
      refine .inr ⟨?_, .inr ⟨⟨a₁, b₁⟩, a₂, b₂⟩⟩
      rw [hpair, if_neg c₁, if_neg c₂]
      rfl
  have hne : ∀ u, f.value u ≠ f.value (T'.edge u) := by
    intro u e
    have hdiag : ∀ a b, f.pair u = s(a, b) → a = b := fun a b hpq => by
      have : s(f.value u, f.value u) = s(a, b) := by rw [← hpq, Labels.pair, ← e]
      rcases Sym2.eq_iff.1 this with ⟨x, z⟩ | ⟨x, z⟩
      exacts [x.symm.trans z, z.symm.trans x]
    rcases h.dart_pair (TiedJoined T' E) u with ⟨a, -⟩ | ⟨z, a, -⟩
    · exact hu.2.2 ((hdiag _ _ a).trans hthird)
    rcases hmap z with ⟨-, b⟩ | ⟨b, -⟩
    · exact ht (hdiag _ _ (a.trans b)).symm
    · exact h.cert.ne z (hdiag _ _ (a.trans b))
  refine ⟨hends, h.isValid, h.disjoint, h.mem_union, h.circle_round, hne, ?_, ?_,
    fun _ => h.overLabels, fun _ _ => h.determined hl⟩
  · intro u
    rcases h.dart_pair (TiedJoined T' E) u with ⟨a, -⟩ | ⟨z, a, -⟩
    · refine .inl ⟨2, a.trans ?_⟩
      simp [Labels.pair, hends.value_in.2.2.1, hends.value_out.2.2.1, Sym2.eq_swap]
    rcases hmap z with ⟨-, b⟩ | ⟨b, b'⟩
    · refine .inl ⟨0, a.trans (b.trans ?_)⟩
      simp [Labels.pair, hends.value_in.1, hends.value_out.1, hfirst]
    rcases b' with b' | ⟨⟨n₁, hn₁⟩, n₂, hn₁'⟩
    · refine .inl ⟨3, a.trans (b.trans (b'.trans ?_))⟩
      simp [Labels.pair, hends.value_in.2.2.2, hends.value_out.2.2.2]
    rw [a, b]
    have hu' : ∀ q, s(f.value u, f.value (T'.edge u)) = g.pair z → q ∈ Fr →
        (q = g.value z ∨ q = g.value (T.edge z)) →
          f.value u ∈ Fr ∨ f.value (T'.edge u) ∈ Fr := by
      intro q e hq hq'
      rcases Sym2.eq_iff.1 e with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩ <;> rcases hq' with rfl | rfl <;>
        simp [c₁, c₂, hq]
    by_cases h₁ : g.value z ∈ Fr
    · exact .inr (.inr (hu' _ (a.trans b) h₁ (.inl rfl)))
    by_cases h₂ : g.value (T.edge z) ∈ Fr
    · exact .inr (.inr (hu' _ (a.trans b) h₂ (.inr rfl)))
    have hthree : ∀ v, Near B Fr v → v ∉ Fr → v ≠ B.third →
        v = B.first ∨ v = B.secondOut ∨ v = B.fourthOut := by
      intro v hv hv' hv''
      rcases hv with e | e | e | e | e
      exacts [absurd e hv', .inl e, absurd e hv'', .inr (.inl e), .inr (.inr e)]
    rcases sym2_of_mem_three (h.cert.ne z) (hthree _ n₁ h₁ hn₁) (hthree _ n₂ h₂ hn₁') with e | e | e
    · exact .inl ⟨1, by
        rw [show g.pair z = _ from e]
        simp [Labels.pair, hends.value_in.2.1, hends.value_out.2.1]⟩
    · exact .inl ⟨0, by
        rw [show g.pair z = _ from e]
        simp [Labels.pair, hends.value_in.1, hends.value_out.1, hfirst, Sym2.eq_swap]⟩
    · exact .inr (.inl e)
  · -- edges with one pair
    intro u v huv
    have hR : ∀ a b, CircleJoined T' a b → TiedJoined T' E a b :=
      fun _ _ => tiedJoined_of_circleJoined
    have hr : B.circleR ≠ r' := hcirc ▸ hl
    have h2 : g.pair (inr (E 2)) = s(B.third, B.fourthOut) := by
      simp [Labels.pair, h.cert.value_in.2.2.1, h.cert.value_out.2.2.1, Boundary.inner]
    -- the edge of the third end meets an old one if the two sides have one node
    have hcross : ∀ z, f.pair (X.map z) = s(B.third, B.thirdIn) →
        Joined f Fr (TiedJoined T' E) (X.map z) (slot T' X.new 2) := by
      intro z hz
      rw [hthird] at hz
      rcases hmap z with ⟨-, b⟩ | ⟨b, b' | ⟨⟨-, b'⟩, -, b''⟩⟩
      · rw [b, Sym2.eq_iff] at hz
        rcases hz with ⟨c, -⟩ | ⟨-, c⟩
        exacts [absurd c.symm hu.2.1, absurd c.symm hu.1]
      · have hxy : B.secondOut = B.fourthOut := by
          rw [b, b', Sym2.eq_iff] at hz
          rcases hz with ⟨-, c⟩ | ⟨c, -⟩
          exacts [c.symm, absurd c hu.2.2]
        exact (h.lift hR (h.cert.joined _ _ (b'.trans h2.symm))).trans _ _ _
          (h.joined_bottom hxy hl)
      · rw [b] at hz
        rcases Sym2.eq_iff.1 hz with ⟨c, -⟩ | ⟨-, c⟩
        exacts [absurd c b', absurd c b'']
    -- strands with the substituted node
    have hmerge : ∀ z w, g.pair z = s(p, B.first) → g.pair w = s(B.fourthOut, B.first) →
        Joined f Fr (TiedJoined T' E) (X.map z) (X.map w) := by
      intro z w hz hw
      have hy1 : y = B.first := h.cert.middle w (hw.trans Sym2.eq_swap)
      have h0 : g.pair (inr (E 0)) = s(p, B.first) := by
        simp [Labels.pair, h.cert.value_in.1, h.cert.value_out.1, Boundary.inner]
      have h3 : g.pair (inr (E 3)) = g.pair w := by
        rw [hw]
        simp [Labels.pair, h.cert.value_in.2.2.2, h.cert.value_out.2.2.2, Boundary.inner, hy1]
      exact (h.lift hR (h.cert.joined _ _ (hz.trans h0.symm))).trans _ _ _
        (((h.joined_top hy1 hr).symm _ _).trans _ _ _ (h.lift hR (h.cert.joined _ _ h3)))
    rcases h.dart_pair (TiedJoined T' E) u with ⟨a, ju⟩ | ⟨z, a, ju⟩ <;>
      rcases h.dart_pair (TiedJoined T' E) v with ⟨b, jv⟩ | ⟨w, b, jv⟩
    · exact ju.trans _ _ _ (jv.symm _ _)
    · exact ju.trans _ _ _ (((hcross w (b.symm.trans (huv.symm.trans a))).symm _ _).trans _ _ _
        (jv.symm _ _))
    · exact ju.trans _ _ _ ((hcross z (a.symm.trans (huv.trans b))).trans _ _ _ (jv.symm _ _))
    refine ju.trans _ _ _ (EqvGen.trans _ _ _ ?_ (jv.symm _ _))
    have hzw : f.pair (X.map z) = f.pair (X.map w) := a.symm.trans (huv.trans b)
    rcases hmap z with ⟨hz, hz'⟩ | ⟨hz, -⟩ <;> rcases hmap w with ⟨hw, hw'⟩ | ⟨hw, -⟩
    · exact h.lift hR (h.cert.joined _ _ (hz.trans hw.symm))
    · exact hmerge z w hz (by rw [← hw, ← hzw, hz'])
    · exact (hmerge w z hw (by rw [← hz, hzw, hw'])).symm _ _
    · exact h.lift hR (h.cert.joined _ _ (by rw [← hz, ← hw, hzw]))

end BehindStep

/-- **A negative tangle in the row**, with its last crossing behind: a certificate of the rest
gives a piece. -/
theorem IsCertified.exists_isPiece_behind {s : Shape} (hE : Function.Bijective E)
    (X : Extension T T' (E 3) (E 2) 0 1 3 2) (h : IsCertified T E s) {A : Finset ℕ} {B : Boundary}
    (hA : ∀ v ∈ [B.first, B.third, B.firstIn, B.thirdIn, B.secondOut, B.fourthOut, B.faceN,
      B.faceW, B.faceS, B.faceE, B.circleL, B.circleR], v ∈ A)
    (hfirst : B.firstIn = B.fourthOut) (hthird : B.thirdIn = B.secondOut)
    (hcirc : B.circleR = B.circleL) (hN : B.faceN ≠ B.faceS)
    (hties : s = .parallel ↔ B.secondOut = B.fourthOut) (hne : B.first ≠ B.third)
    (hout : ∀ v ∈ [B.first, B.third], B.secondOut ≠ v ∧ B.fourthOut ≠ v) :
    ∃ f Fr, IsPiece E A B s(B.secondOut, B.fourthOut) (TiedJoined T' E) f Fr := by
  have hA' := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA'
  obtain ⟨hbA, hcA, -, -, hxA, hyA, hNA, hWA, hSA, -, hlA, -⟩ := hA'
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨⟨hxb, hyb⟩, hxc, hyc⟩ := hout
  -- four labels that are not in use
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset A
  obtain ⟨E', hE'⟩ := Infinite.exists_notMem_finset (insert p A)
  obtain ⟨r', hr'⟩ := Infinite.exists_notMem_finset (insert p (insert E' A))
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (insert p (insert E' (insert r' A)))
  simp only [Finset.mem_insert, not_or] at hE' hr' he
  let y : ℕ := match (generalizing := false) s with
    | .parallel => B.first
    | .mixed => B.first
    | .series => B.secondOut
    | .general => e
  let A' : Finset ℕ := insert p (insert E' (insert r' (insert e A)))
  have hne' : ∀ {v}, v ∈ A → p ≠ v ∧ v ≠ p ∧ e ≠ v ∧ v ≠ e := fun {v} hv =>
    ⟨fun h => hp (h ▸ hv), fun h => hp (h ▸ hv), fun h => he.2.2.2 (h ▸ hv),
      fun h => he.2.2.2 (h ▸ hv)⟩
  have hsub : A ⊆ A' := fun v hv => by simp [A', hv]
  have hl : B.circleL ≠ r' := fun h => hr'.2.2 (h ▸ hlA)
  have hfit : (B.inner p E' r' y).Fits s A' := by
    refine ⟨?_, ?_, ?_, hN, hl⟩
    · cases s <;> simp [Boundary.inner, y, A', hbA, hcA, hxA, hyA, hNA, hWA, hSA, hlA]
    · cases s
      case parallel => simp [Boundary.inner, y, Boundary.Ties, hties.1 rfl]
      all_goals simp [Boundary.inner, y, Boundary.Ties]
    · cases s
      case parallel =>
        simp [Boundary.inner, y, Boundary.nodes, hne' hbA, hne' hcA, hne' hyA, hne, hyc,
          Ne.symm hyb]
      all_goals
        have hxy : B.secondOut ≠ B.fourthOut := fun e => Shape.noConfusion (hties.2 e)
        simp [Boundary.inner, y, Boundary.nodes, hne' hbA, hne' hcA, hne' hxA, hne' hyA, hne, hyc,
          Ne.symm hxb, Ne.symm hyb, Ne.symm hxc, Ne.symm hxy, Ne.symm he.1]
  obtain ⟨g, Fr', hg⟩ := h A' _ hfit
  let Fr : Finset ℕ := insert p (insert E' (insert r' (insert e Fr')))
  have hnear : Near B Fr y := by cases s <;> simp [y, Near, Fr]
  have hyne : y ≠ p ∧ y ≠ B.third := by
    cases s <;> simp [y, hne' hbA, hne' hxA, hne' hcA, he.1, hne, hxc]
  have hdis : Disjoint Fr A := by
    simp only [Fr, Finset.disjoint_insert_left, hp, hE'.2, hr'.2.2, he.2.2.2, not_false_eq_true,
      true_and]
    exact Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 hg.disjoint hv (hsub hv')
  have hFr : Fr' ⊆ Fr ∧ r' ∈ Fr ∧ A' ∪ Fr' ⊆ A ∪ Fr := by
    refine ⟨fun v hv => by simp [Fr, hv], by simp [Fr], fun v hv => ?_⟩
    simp only [A', Fr, Finset.mem_union, Finset.mem_insert] at hv ⊢
    tauto
  obtain ⟨f, hf⟩ := exists_behindStep hE X hg hA hN hsub ⟨hr'.2.2, by simp [A']⟩
    ⟨(hne' hbA).2.1, (hne' hcA).2.1, (hne' hxA).2.1, (hne' hyA).2.1⟩ hnear hdis hFr
  exact ⟨f, Fr, hf.isPiece (by simp [A']) hfirst hthird hcirc hl hyne
    ⟨Ne.symm hne, Ne.symm hyc, Ne.symm hxc⟩ (Ne.symm hyb)⟩

end SkeinStructure.Guts.UpperTangle
