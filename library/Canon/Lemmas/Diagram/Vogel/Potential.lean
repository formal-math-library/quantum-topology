/-
The face potentials of the Seifert circles of an oriented code, and the sides they give.
-/
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Diagram.CircleCard

/-!
# The sides of a Seifert circle

A Seifert circle `k` of an oriented code is a flow: `1` at the darts at which it leaves, `-1` at
those at which it arrives.  On a planar code the flow has a face potential, unique up to a
constant on each connected piece.  On the piece of `k` the potential takes two values, one on
either side of `k`, and it is constant along every other circle.  Two circles of one piece are
incoherent when each sees the other on the same side.

The potential is evaluated on a circle at the darts at which it leaves, so that for the circle
itself the value is the one on a fixed side.

## Main definitions

* `Diagram.PD.DartsJoined`: two darts lie in one connected piece.
* `Diagram.PD.seifertFlow`, `Diagram.PD.IsSeifertPotential`: the flow of a Seifert circle and its
  face potentials.
* `Diagram.PD.sideValue`: the value of a face function at the leaving end of an arc.
* `Diagram.PD.IsIncoherentPair`, `Diagram.PD.numIncoherent`: incoherent pairs of circles and
  their number, both orders counted.

## Main results

* `Diagram.PD.IsSeifertPotential.sideValue_eq`: a potential is constant along every circle.
* `Diagram.PD.IsSeifertPotential.sideValue_sub`: it takes two values on the piece of its circle.
* `Diagram.PD.isIncoherentPair_iff`: incoherence does not depend on the chosen potentials.
-/

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation)

/-- Two darts lie in one connected piece: no function constant along arcs and around crossings
separates them. -/
def DartsJoined (a b : D.Dart) : Prop :=
  ∀ f : D.Dart → ℚ, (∀ d, f (D.edge d) = f d) → (∀ d, f (D.rot d) = f d) → f a = f b

/-- The flow of a Seifert circle: one at its leaving darts and minus one at its arriving ones. -/
def seifertFlow (k : D.Circle (D.seifertResolution o)) (d : D.Dart) : ℤ :=
  if D.dartCircle (D.seifertResolution o) d = k then (if o.out d then 1 else -1) else 0

/-- A face potential of the flow of a Seifert circle. -/
structure IsSeifertPotential (k : D.Circle (D.seifertResolution o)) (g : D.Dart → ℚ) : Prop where
  /-- The potential is constant around the faces. -/
  face : ∀ d, g (D.rot (D.edge d)) = g d
  /-- Its jump across an arc is the flow. -/
  jump : ∀ d, (D.seifertFlow o k d : ℚ) = g d - g (D.edge d)

/-- The value of a function at the leaving end of the arc of a dart. -/
def sideValue (g : D.Dart → ℚ) (d : D.Dart) : ℚ :=
  if o.out d then g d else g (D.edge d)

/-- Two different Seifert circles of one piece each see the other on the same side. -/
def IsIncoherentPair (k l : D.Circle (D.seifertResolution o)) : Prop :=
  k ≠ l ∧ ∃ (a b : D.Dart) (g h : D.Dart → ℚ), D.dartCircle (D.seifertResolution o) a = k ∧
    D.dartCircle (D.seifertResolution o) b = l ∧ D.DartsJoined a b ∧
    D.IsSeifertPotential o k g ∧ D.IsSeifertPotential o l h ∧
    D.sideValue o g b - D.sideValue o g a = D.sideValue o h a - D.sideValue o h b

/-- The number of incoherent pairs of Seifert circles, each pair counted in both orders. -/
noncomputable def numIncoherent : ℕ :=
  Nat.card {p : D.Circle (D.seifertResolution o) × D.Circle (D.seifertResolution o) //
    D.IsIncoherentPair o p.1 p.2}

variable {D o}

/-- Every dart is joined to itself. -/
theorem DartsJoined.refl (a : D.Dart) : D.DartsJoined a a := fun _ _ _ => rfl

/-- Being joined is symmetric. -/
theorem DartsJoined.symm {a b : D.Dart} (h : D.DartsJoined a b) : D.DartsJoined b a :=
  fun f h1 h2 => (h f h1 h2).symm

/-- Being joined is transitive. -/
theorem DartsJoined.trans {a b c : D.Dart} (h : D.DartsJoined a b) (h' : D.DartsJoined b c) :
    D.DartsJoined a c :=
  fun f h1 h2 => (h f h1 h2).trans (h' f h1 h2)

/-- The two ends of an arc lie in one piece. -/
theorem dartsJoined_edge (a : D.Dart) : D.DartsJoined a (D.edge a) := fun _ h1 _ => (h1 a).symm

variable (D) in
/-- The oriented smoothing turns to the neighbour of the other direction. -/
theorem smooth_seifert_eq (o : D.Orientation) (d : D.Dart) :
    D.smooth (D.seifertResolution o) d =
      if o.out (D.rot d) = !o.out d then D.rot d else (d.1, d.2 - 1) := by
  have hout := D.out_smooth_seifert o d
  have hopp : o.out (d.1, d.2 - 1) = !o.out (D.rot d) := by
    have h := o.out_opp (D.rot d)
    rw [← h]
    refine congrArg o.out (Prod.ext rfl ?_)
    show d.2 - 1 = d.2 + 1 + 2
    have key : ∀ i : ZMod 4, i - 1 = i + 1 + 2 := by decide
    exact key _
  unfold smooth at hout ⊢
  split_ifs at hout ⊢ with h1 h2 h2
  · rfl
  · exact absurd hout h2
  · rw [hopp, h2] at hout
    simp at hout
  · rfl

/-- Two darts on one Seifert circle are joined by arcs and oriented smoothings. -/
theorem circle_induction {d d' : D.Dart}
    (h : D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) d')
    {r : D.Dart → D.Dart → Prop} (hr : Equivalence r) (he : ∀ a, r a (D.edge a))
    (hs : ∀ a, r a (D.smooth (D.seifertResolution o) a)) : r d d' := by
  have h' := (D.dartCircle_eq_iff_circleSetoid _ d d').1 h
  change Relation.EqvGen _ d d' at h'
  clear h
  induction h' with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact he a
    · exact hs a
  | refl a => exact hr.refl a
  | symm a b _ ih => exact hr.symm ih
  | trans a b c _ _ ih ih' => exact hr.trans ih ih'

/-- A quarter turn stays in the piece. -/
theorem dartsJoined_rot (a : D.Dart) : D.DartsJoined a (D.rot a) := fun _ _ h2 => (h2 a).symm

/-- The smoothing of a crossing stays in the piece. -/
theorem dartsJoined_smooth (s : D.State) (a : D.Dart) : D.DartsJoined a (D.smooth s a) := by
  unfold smooth
  split_ifs
  · exact dartsJoined_rot a
  · have hback : D.rot (a.1, a.2 - 1) = a := Prod.ext rfl (sub_add_cancel a.2 1)
    have h := dartsJoined_rot (D := D) (a.1, a.2 - 1)
    rw [hback] at h
    exact h.symm

/-- The darts of one Seifert circle lie in one piece. -/
theorem dartsJoined_of_circle {a b : D.Dart}
    (h : D.dartCircle (D.seifertResolution o) a = D.dartCircle (D.seifertResolution o) b) :
    D.DartsJoined a b :=
  circle_induction h ⟨DartsJoined.refl, DartsJoined.symm, DartsJoined.trans⟩ dartsJoined_edge
    (dartsJoined_smooth _)

variable (D o) in
/-- Every Seifert circle of a code has a face potential. -/
theorem exists_isSeifertPotential (k : D.Circle (D.seifertResolution o)) :
    ∃ g, D.IsSeifertPotential o k g := by
  refine (D.isPlanar.exists_flow_potential (D.seifertFlow o k) (fun d => ?_)
    (fun c => ?_)).imp fun g h => ⟨h.1, h.2⟩
  · unfold seifertFlow
    rw [D.dartCircle_edge, o.out_edge]
    split_ifs with h1 h2 <;> simp_all
  · have hz : ∀ d, D.seifertFlow o k (D.smooth (D.seifertResolution o) d) =
        -D.seifertFlow o k d := fun d => by
      unfold seifertFlow
      rw [D.dartCircle_smooth, D.out_smooth_seifert]
      split_ifs with h1 h2 <;> simp_all
    have four : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    rw [four]
    have hm : ∀ i, D.smooth (D.seifertResolution o) (c, i) = (c, i + 1) ∨
        D.smooth (D.seifertResolution o) (c, i) = (c, i - 1) := fun i => by
      unfold smooth
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hinv := fun i => D.smooth_involutive (D.seifertResolution o) (c, i)
    rcases hm 0 with h0 | h0
    · have h01 : D.smooth (D.seifertResolution o) (c, 0) = (c, 1) := h0
      rcases hm 2 with h2 | h2
      · have h23 : D.smooth (D.seifertResolution o) (c, 2) = (c, 3) := h2
        have e1 := hz (c, 0)
        have e2 := hz (c, 2)
        rw [h01] at e1
        rw [h23] at e2
        omega
      · have h21 : D.smooth (D.seifertResolution o) (c, 2) = (c, 1) := h2
        exact absurd ((hinv 2).symm.trans ((congrArg _ (h21.trans h01.symm)).trans (hinv 0)))
          (fun h => absurd (congrArg Prod.snd h) (by decide : (2 : ZMod 4) ≠ 0))
    · have h03 : D.smooth (D.seifertResolution o) (c, 0) = (c, 3) := h0
      rcases hm 2 with h2 | h2
      · have h23 : D.smooth (D.seifertResolution o) (c, 2) = (c, 3) := h2
        exact absurd ((hinv 2).symm.trans ((congrArg _ (h23.trans h03.symm)).trans (hinv 0)))
          (fun h => absurd (congrArg Prod.snd h) (by decide : (2 : ZMod 4) ≠ 0))
      · have h21 : D.smooth (D.seifertResolution o) (c, 2) = (c, 1) := h2
        have e1 := hz (c, 0)
        have e2 := hz (c, 2)
        rw [h03] at e1
        rw [h21] at e2
        omega

namespace IsSeifertPotential

variable {k l : D.Circle (D.seifertResolution o)} {g g' : D.Dart → ℚ}

/-- Around a crossing the potential jumps as along the arc. -/
theorem rot_eq (hg : D.IsSeifertPotential o k g) (d : D.Dart) : g (D.rot d) = g (D.edge d) := by
  have h := hg.face (D.edge d)
  rwa [D.edge_edge] at h

/-- A potential is constant along every Seifert circle. -/
theorem sideValue_eq (hg : D.IsSeifertPotential o k g) {a b : D.Dart}
    (h : D.dartCircle (D.seifertResolution o) a = D.dartCircle (D.seifertResolution o) b) :
    D.sideValue o g a = D.sideValue o g b := by
  refine circle_induction h (r := fun a b => D.sideValue o g a = D.sideValue o g b)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun d => ?_) fun d => ?_
  · simp only [sideValue, o.out_edge, D.edge_edge]
    cases o.out d <;> rfl
  · have hflow : D.seifertFlow o k (D.smooth (D.seifertResolution o) d) =
        -D.seifertFlow o k d := by
      unfold seifertFlow
      rw [D.dartCircle_smooth, D.out_smooth_seifert]
      split_ifs with h1 h2 <;> simp_all
    have hout : o.out (D.smooth (D.seifertResolution o) d) = !o.out d :=
      D.out_smooth_seifert o d
    rw [D.smooth_seifert_eq] at hflow hout ⊢
    have j' := hg.jump d
    by_cases h1 : o.out (D.rot d) = !o.out d
    · rw [if_pos h1] at hflow hout ⊢
      have j := hg.jump (D.rot d)
      have e := hg.rot_eq d
      rw [hflow] at j
      push_cast at j
      cases hd : o.out d <;> simp [sideValue, hout, hd] <;> linarith
    · rw [if_neg h1] at hflow hout ⊢
      have hback : D.rot (d.1, d.2 - 1) = d := Prod.ext rfl (sub_add_cancel d.2 1)
      have j := hg.jump (d.1, d.2 - 1)
      have e := hg.rot_eq (d.1, d.2 - 1)
      rw [hback] at e
      rw [hflow] at j
      push_cast at j
      cases hd : o.out d <;> simp [sideValue, hout, hd] <;> linarith

/-- On the piece of its circle a potential takes the value at the circle and one less. -/
theorem sideValue_sub (hg : D.IsSeifertPotential o k g) {a b : D.Dart}
    (ha : D.dartCircle (D.seifertResolution o) a = k) (hab : D.DartsJoined a b) :
    D.sideValue o g b - D.sideValue o g a = 0 ∨ D.sideValue o g b - D.sideValue o g a = -1 := by
  classical
  let P : D.Dart → Prop := fun d =>
    g d - D.sideValue o g a = 0 ∨ g d - D.sideValue o g a = -1
  have hedge : ∀ d, P d → P (D.edge d) := by
    intro d hd
    have hj := hg.jump d
    unfold seifertFlow at hj
    split_ifs at hj with hk ho
    · have hv := hg.sideValue_eq (a := d) (b := a) (hk.trans ha.symm)
      rw [sideValue, if_pos ho] at hv
      push_cast at hj
      exact Or.inr (by linarith)
    · have hv := hg.sideValue_eq (a := d) (b := a) (hk.trans ha.symm)
      rw [sideValue, if_neg ho] at hv
      exact Or.inl (by linarith)
    · push_cast at hj
      exact hd.imp (fun h => by linarith) fun h => by linarith
  have hrot : ∀ d, P d ↔ P (D.rot d) := fun d => by
    show _ ↔ (g (D.rot d) - _ = 0 ∨ _)
    rw [hg.rot_eq d]
    exact ⟨hedge d, fun h => D.edge_edge d ▸ hedge _ h⟩
  have hf := hab (fun d => if P d then 1 else 0)
    (fun d => if_congr ⟨fun h => D.edge_edge d ▸ hedge _ h, hedge d⟩ rfl rfl)
    (fun d => if_congr (hrot d).symm rfl rfl)
  have hPa : P a := by
    cases ho : o.out a
    · have hj := hg.jump a
      simp only [seifertFlow, ha, ho, if_true] at hj
      simp only [P, sideValue, ho]
      right
      simp at hj ⊢
      linarith
    · simp [P, sideValue, ho]
  simp only [if_pos hPa] at hf
  have hPb : P b := by
    by_contra h
    simp [if_neg h] at hf
  cases ho : o.out b
  · have := hedge b hPb
    simpa [P, sideValue, ho] using this
  · simpa [P, sideValue, ho] using hPb

/-- Two potentials of one circle differ by a constant on each piece. -/
theorem sub_eq_sub (hg : D.IsSeifertPotential o k g) (hg' : D.IsSeifertPotential o k g')
    {a b : D.Dart} (hab : D.DartsJoined a b) :
    D.sideValue o g b - D.sideValue o g a = D.sideValue o g' b - D.sideValue o g' a := by
  have he : ∀ d, g (D.edge d) - g' (D.edge d) = g d - g' d := fun d => by
    have := hg.jump d
    have := hg'.jump d
    linarith
  have hr : ∀ d, g (D.rot d) - g' (D.rot d) = g d - g' d := fun d => by
    rw [hg.rot_eq, hg'.rot_eq, he]
  have hside : ∀ d, D.sideValue o g d - D.sideValue o g' d = g d - g' d := fun d => by
    cases ho : o.out d <;> simp [sideValue, ho, he]
  have := hab (fun d => g d - g' d) he hr
  have := hside a
  have := hside b
  linarith

end IsSeifertPotential

variable (D o) in
/-- Incoherence is read off any darts of the two circles and any potentials. -/
theorem isIncoherentPair_iff {k l : D.Circle (D.seifertResolution o)} {a b : D.Dart}
    {g h : D.Dart → ℚ} (hkl : k ≠ l) (ha : D.dartCircle (D.seifertResolution o) a = k)
    (hb : D.dartCircle (D.seifertResolution o) b = l) (hg : D.IsSeifertPotential o k g)
    (hh : D.IsSeifertPotential o l h) :
    D.IsIncoherentPair o k l ↔ D.DartsJoined a b ∧
      D.sideValue o g b - D.sideValue o g a = D.sideValue o h a - D.sideValue o h b := by
  constructor
  · rintro ⟨-, a', b', g', h', ha', hb', hj, hg', hh', heq⟩
    have hja := dartsJoined_of_circle (ha'.trans ha.symm)
    have hjb := dartsJoined_of_circle (hb'.trans hb.symm)
    have hab : D.DartsJoined a b := (hja.symm.trans hj).trans hjb
    refine ⟨hab, ?_⟩
    rw [hg.sub_eq_sub hg' hab, hh.sub_eq_sub hh' hab.symm]
    rw [hg'.sideValue_eq (hb'.trans hb.symm), hg'.sideValue_eq (ha'.trans ha.symm),
      hh'.sideValue_eq (hb'.trans hb.symm), hh'.sideValue_eq (ha'.trans ha.symm)] at heq
    exact heq
  · rintro ⟨hj, heq⟩
    exact ⟨hkl, a, b, g, h, ha, hb, hj, hg, hh, heq⟩

/-- Incoherence is symmetric. -/
theorem IsIncoherentPair.symm {k l : D.Circle (D.seifertResolution o)}
    (h : D.IsIncoherentPair o k l) : D.IsIncoherentPair o l k := by
  obtain ⟨hne, a, b, g, g', ha, hb, hj, hg, hg', heq⟩ := h
  exact ⟨hne.symm, b, a, g', g, hb, ha, hj.symm, hg', hg, heq.symm⟩

end PD

end Diagram
