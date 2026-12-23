/-
Vogel's moves lower the number of incoherent pairs of Seifert circles.
-/
import Canon.Lemmas.Diagram.Vogel.PushedCode

/-!
# The Vogel reduction

At a defect the two Seifert circles are incoherent, and after the move the two circles that
replace them are coherent.  A third circle is incoherent with as many of the new two as it was
with the old two.  So the number of incoherent pairs, counted in both orders, drops by two while
the number of Seifert circles stays, and after finitely many moves no defect is left.

## Main results

* `Diagram.PD.IsVogelStep.numCircles_eq`: a move keeps the number of Seifert circles.
* `Diagram.PD.IsVogelStep.numIncoherent_eq`: a move lowers the incoherent pairs by two.
* `Diagram.PD.exists_vogel_chain`: moves reach a code without defect.
-/

namespace Diagram

open scoped Classical in
/-- Two symmetric relations that differ at one pair of points, and agree in number between every
other point and these two, differ by two in the number of related pairs. -/
theorem card_pairs_eq_add_two {K : Type*} [Fintype K] {I I' : K → K → Prop} {i j : K}
    (hij : i ≠ j) (hs : ∀ k l, I k l → I l k) (hs' : ∀ k l, I' k l → I' l k)
    (hirr : ∀ k, ¬ I k k) (hirr' : ∀ k, ¬ I' k k) (hI : I i j) (hI' : ¬ I' i j)
    (hout : ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j → (I' k l ↔ I k l))
    (hk : ∀ k, k ≠ i → k ≠ j →
      (if I k i then (1 : ℤ) else 0) + (if I k j then 1 else 0) =
        (if I' k i then 1 else 0) + if I' k j then 1 else 0) :
    Nat.card {p : K × K // I' p.1 p.2} + 2 = Nat.card {p : K × K // I p.1 p.2} := by
  classical
  let F : K × K → ℤ := fun p =>
    (if I p.1 p.2 then 1 else 0) - (if I' p.1 p.2 then 1 else 0) -
      ((if p = (i, j) then 1 else 0) + if p = (j, i) then 1 else 0)
  let σ := Equiv.swap i j
  have hsymm : ∀ k l, F (k, l) = F (l, k) := fun k l => by
    simp only [F, Prod.mk.injEq]
    rw [if_congr (⟨hs k l, hs l k⟩ : I k l ↔ I l k) rfl rfl,
      if_congr (⟨hs' k l, hs' l k⟩ : I' k l ↔ I' l k) rfl rfl]
    simp only [and_comm (a := k = i), and_comm (a := k = j)]
    ring
  have hcol : ∀ k, k ≠ i → k ≠ j → F (k, i) + F (k, j) = 0 := fun k h1 h2 => by
    have := hk k h1 h2
    simp only [F, Prod.mk.injEq, h1, h2, false_and, if_false]
    linarith
  have hcorner : F (i, j) = 0 ∧ F (i, i) = 0 ∧ F (j, j) = 0 := by
    simp [F, hI, hI', hirr, hirr', hij, hij.symm]
  have hτ : ∀ k l, F (σ k, σ l) = -F (k, l) := by
    intro k l
    by_cases ki : k = i
    · subst ki
      by_cases li : l = k
      · subst li
        simp [σ, hcorner]
      by_cases lj : l = j
      · subst lj
        simp [σ, hcorner, hsymm l k]
      have := hcol l li lj
      rw [show σ k = j from Equiv.swap_apply_left k j,
        show σ l = l from Equiv.swap_apply_of_ne_of_ne li lj, hsymm j l, hsymm k l]
      linarith
    by_cases kj : k = j
    · subst kj
      by_cases li : l = i
      · subst li
        simp [σ, hcorner, hsymm k l]
      by_cases lj : l = k
      · subst lj
        simp [σ, hcorner]
      have := hcol l li lj
      rw [show σ k = i from Equiv.swap_apply_right i k,
        show σ l = l from Equiv.swap_apply_of_ne_of_ne li lj, hsymm i l, hsymm k l]
      linarith
    rw [show σ k = k from Equiv.swap_apply_of_ne_of_ne ki kj]
    have := hcol k ki kj
    by_cases li : l = i
    · subst li
      rw [show σ l = j from Equiv.swap_apply_left l j]
      linarith
    by_cases lj : l = j
    · subst lj
      rw [show σ l = i from Equiv.swap_apply_right i l]
      linarith
    rw [show σ l = l from Equiv.swap_apply_of_ne_of_ne li lj]
    simp [F, hout k l ki kj li lj, ki, kj]
  have hsum : ∑ p, F p = 0 := by
    have hh : ∑ p, F p = -∑ p, F p := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.prodCongr σ σ) F]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => hτ p.1 p.2
    linarith
  simp only [F, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  omega

namespace PD

/-- The Seifert circle through a dart. -/
abbrev seifertCircle (D : PD) (o : D.Orientation) (d : D.Dart) :
    D.Circle (D.seifertResolution o) :=
  D.dartCircle (D.seifertResolution o) d

namespace IsDefectPair

variable {D : PD} {o : D.Orientation} {x e : D.Dart} (h : D.IsDefectPair o x e) (ov : Bool)

include h in
/-- The two circles of a defect see each other on one side: the side of the potential of the
second circle at the first one. -/
theorem sideValue_sub_defect {gi gj : D.Dart → ℚ} (hi :
    D.IsSeifertPotential o (D.seifertCircle o x) gi)
    (hj : D.IsSeifertPotential o (D.seifertCircle o e) gj) :
    D.sideValue o gi e - D.sideValue o gi x = (if o.out x then 0 else -1) ∧
      D.sideValue o gj x - D.sideValue o gj e = (if o.out x then 0 else -1) := by
  have fi : gi x = gi (D.edge (D.edge e)) := h.face_eq gi hi.face
  have fj : gj x = gj (D.edge (D.edge e)) := h.face_eq gj hj.face
  rw [D.edge_edge] at fi fj
  have hne := h.dartCircle_ne
  have a1 := hi.jump x
  have a2 := hi.jump e
  have b1 := hj.jump x
  have b2 := hj.jump e
  simp only [seifertFlow, if_neg hne, if_neg (Ne.symm hne), if_true, ← h.2.1] at a1 a2 b1 b2
  cases hs : o.out x <;> simp [sideValue, hs, ← h.2.1] at a1 a2 b1 b2 ⊢ <;>
    constructor <;> linarith

include h in
/-- A potential of another circle has one value at the two arcs of a defect. -/
theorem sideValue_left_eq_right {k : D.Circle (D.seifertResolution o)} {g : D.Dart → ℚ}
    (hg : D.IsSeifertPotential o k g) (hkx : k ≠ D.seifertCircle o x) (hke :
        k ≠ D.seifertCircle o e) :
    g x = g (D.edge x) ∧ g (D.edge e) = g x ∧ D.sideValue o g x = g x ∧
      D.sideValue o g e = g x := by
  have f : g x = g (D.edge (D.edge e)) := h.face_eq g hg.face
  rw [D.edge_edge] at f
  have a1 := hg.jump x
  have a2 := hg.jump e
  simp only [seifertFlow, if_neg (Ne.symm hkx), if_neg (Ne.symm hke), Int.cast_zero] at a1 a2
  have e1 : g x = g (D.edge x) := by linarith
  have e2 : g (D.edge e) = g x := by linarith
  cases hs : o.out x <;> simp [sideValue, hs, ← h.2.1, ← e1, e2, f]

/-- The circle of the pushed code with a given label. -/
noncomputable abbrev pushed (k : D.Circle (D.seifertResolution o)) :
    (h.push ov).Circle ((h.push ov).seifertResolution (h.pushOrientation ov)) :=
  (h.circleEquiv ov).symm k

/-- The flow of a new circle, by the labels. -/
theorem seifertFlow_pushed (k : D.Circle (D.seifertResolution o)) (z : (h.push ov).Dart) :
    (h.push ov).seifertFlow (h.pushOrientation ov) (h.pushed ov k) z =
      if h.label ov z = k then (if (h.pushOrientation ov).out z then 1 else -1) else 0 := by
  unfold seifertFlow pushed
  refine if_congr ?_ rfl rfl
  rw [Equiv.eq_symm_apply, circleEquiv_dartCircle]

/-- The circle of an old dart off the second circle of the defect keeps its label. -/
theorem dartCircle_old_pushed {a : D.Dart} (ha : D.seifertCircle o a ≠ D.seifertCircle o e) :
    (h.push ov).dartCircle ((h.push ov).seifertResolution (h.pushOrientation ov)) (h.old ov a) =
      h.pushed ov (D.seifertCircle o a) := by
  rw [pushed, Equiv.eq_symm_apply, circleEquiv_dartCircle]
  simp [label, merged, ha]

/-- The small circle has the label of the second circle of the defect. -/
theorem dartCircle_near_pushed :
    (h.push ov).dartCircle ((h.push ov).seifertResolution (h.pushOrientation ov))
      (h.near ov 2) = h.pushed ov (D.seifertCircle o e) := by
  rw [pushed, Equiv.eq_symm_apply, circleEquiv_dartCircle]
  simp [label, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]

/-- The two sides of the bigon are on the small circle and leave in opposite directions. -/
theorem label_near :
    h.label ov (h.near ov 2) = D.seifertCircle o e ∧ h.label ov (h.near ov 3) =
        D.seifertCircle o e ∧
      (h.pushOrientation ov).out (h.near ov 2) = o.out x ∧
      (h.pushOrientation ov).out (h.near ov 3) = !o.out x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [label, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]
  · simp [label, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1)]
  · rw [out_near]
    rfl
  · rw [out_near]
    rfl

/-- The potential of a circle away from the defect, carried along by the move. -/
theorem isSeifertPotential_pushed {k : D.Circle (D.seifertResolution o)} {g : D.Dart → ℚ}
    (hg : D.IsSeifertPotential o k g) (hkx : k ≠ D.seifertCircle o x) (hke :
        k ≠ D.seifertCircle o e) :
    (h.push ov).IsSeifertPotential (h.pushOrientation ov) (h.pushed ov k)
      (h.pushPotential ov g (g x)) := by
  obtain ⟨e1, e2, -, -⟩ := h.sideValue_left_eq_right hg hkx hke
  obtain ⟨l2, l3, -, -⟩ := h.label_near ov
  refine h.isSeifertPotential_push ov hg.face (fun d => ?_) ?_ ?_
  · rw [seifertFlow_pushed, h.out_old, ← hg.jump d]
    simp only [seifertFlow, label, extend_old, merged]
    by_cases hd : D.seifertCircle o d = D.seifertCircle o e
    · simp [hd, Ne.symm hkx, Ne.symm hke]
    · simp [hd]
  · rw [seifertFlow_pushed, l3, if_neg (Ne.symm hke), e1]
    simp
  · rw [seifertFlow_pushed, l2, if_neg (Ne.symm hke), e2]
    simp

/-- The potential of the merged circle is the sum of the potentials of the two. -/
theorem isSeifertPotential_merged {gi gj : D.Dart → ℚ}
    (hi : D.IsSeifertPotential o (D.seifertCircle o x) gi) (hj :
        D.IsSeifertPotential o (D.seifertCircle o e) gj) :
    (h.push ov).IsSeifertPotential (h.pushOrientation ov) (h.pushed ov (D.seifertCircle o x))
      (h.pushPotential ov (fun d => gi d + gj d) (gi (D.edge e) + gj (D.edge e))) := by
  have hne := h.dartCircle_ne
  obtain ⟨l2, l3, -, -⟩ := h.label_near ov
  have fi : gi x = gi (D.edge (D.edge e)) := h.face_eq gi hi.face
  have fj : gj x = gj (D.edge (D.edge e)) := h.face_eq gj hj.face
  rw [D.edge_edge] at fi fj
  refine h.isSeifertPotential_push ov (fun d => ?_) (fun d => ?_) ?_ ?_
  · show gi _ + gj _ = gi d + gj d
    rw [hi.face, hj.face]
  · have a1 := hi.jump d
    have b1 := hj.jump d
    rw [seifertFlow_pushed, h.out_old]
    simp only [seifertFlow, label, extend_old, merged] at a1 b1 ⊢
    by_cases hd : D.seifertCircle o d = D.seifertCircle o e
    · simp [hd, Ne.symm hne] at a1 b1 ⊢
      linarith
    · by_cases hd' : D.seifertCircle o d = D.seifertCircle o x
      · simp [hd', hne] at a1 b1 ⊢
        linarith
      · simp [hd, hd'] at a1 b1 ⊢
        linarith
  · have a1 := hi.jump x
    have a2 := hi.jump e
    have b1 := hj.jump x
    have b2 := hj.jump e
    simp only [seifertFlow, if_neg hne, if_neg (Ne.symm hne), if_true, ← h.2.1] at a1 a2 b1 b2
    rw [seifertFlow_pushed, l3, if_neg (Ne.symm hne)]
    cases hs : o.out x <;> simp [hs] at a1 a2 b1 b2 ⊢ <;> linarith
  · rw [seifertFlow_pushed, l2, if_neg (Ne.symm hne)]
    simp

/-- The potential of the small circle vanishes outside the bigon. -/
theorem isSeifertPotential_small :
    (h.push ov).IsSeifertPotential (h.pushOrientation ov) (h.pushed ov (D.seifertCircle o e))
      (h.pushPotential ov (fun _ => 0) (if o.out x then -1 else 1)) := by
  obtain ⟨l2, l3, o2, o3⟩ := h.label_near ov
  refine h.isSeifertPotential_push ov (fun _ => rfl) (fun d => ?_) ?_ ?_
  · have := h.merged_ne (D.seifertCircle o d)
    rw [seifertFlow_pushed, label, extend_old, if_neg this]
    simp
  · rw [seifertFlow_pushed, if_pos l3, o3]
    cases o.out x <;> simp
  · rw [seifertFlow_pushed, if_pos l2, o2]
    cases o.out x <;> simp

/-- The value of an extended function at the small circle. -/
theorem sideValue_near (g : D.Dart → ℚ) (M : ℚ) :
    (h.push ov).sideValue (h.pushOrientation ov) (h.pushPotential ov g M) (h.near ov 2) =
      if o.out x then g (D.edge e) else M := by
  obtain ⟨-, -, n2, -⟩ := h.edge_near ov
  obtain ⟨-, -, o2, -⟩ := h.label_near ov
  simp only [sideValue, o2, n2]
  cases o.out x <;> simp [pushPotential, (by decide : (1 : ZMod 4) ≠ 0),
    (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]

/-- Among circles away from the defect the move changes nothing. -/
theorem isIncoherentPair_pushed_iff {k l : D.Circle (D.seifertResolution o)} (hkl : k ≠ l)
    (hkx : k ≠ D.seifertCircle o x) (hke : k ≠ D.seifertCircle o e) (hlx :
        l ≠ D.seifertCircle o x) (hle : l ≠ D.seifertCircle o e) :
    (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov k) (h.pushed ov l) ↔
      D.IsIncoherentPair o k l := by
  obtain ⟨g, hg⟩ := D.exists_isSeifertPotential o k
  obtain ⟨g', hg'⟩ := D.exists_isSeifertPotential o l
  constructor
  · rintro ⟨hne, a', b', G, G', ha', hb', hj, hG, hG', heq⟩
    have hlab : ∀ (z : (h.push ov).Dart) (m : D.Circle (D.seifertResolution o)),
        m ≠ D.seifertCircle o e →
        (h.push ov).dartCircle ((h.push ov).seifertResolution (h.pushOrientation ov)) z =
          h.pushed ov m → ∃ a, D.seifertCircle o a = m := fun z m hm hz => by
      have hz' := congrArg (h.circleEquiv ov) hz
      rw [circleEquiv_dartCircle, pushed, Equiv.apply_symm_apply] at hz'
      rcases h.exists_rep ov z with ⟨h1, -⟩ | ⟨d, h1, -⟩
      · exact absurd (hz'.symm.trans h1) hm
      · have h2 : h.merged (D.seifertCircle o d) = m := by simpa [label] using h1.symm.trans hz'
        unfold merged at h2
        split_ifs at h2 with h3
        · exact ⟨x, h2⟩
        · exact ⟨d, h2⟩
    obtain ⟨a, ha⟩ := hlab a' k hke ha'
    obtain ⟨b, hb⟩ := hlab b' l hle hb'
    have hA := h.dartCircle_old_pushed ov (a := a) (ha.symm ▸ hke)
    have hB := h.dartCircle_old_pushed ov (a := b) (hb.symm ▸ hle)
    rw [ha] at hA
    rw [hb] at hB
    have key := ((h.push ov).isIncoherentPair_iff (h.pushOrientation ov) hne hA hB
      (h.isSeifertPotential_pushed ov hg hkx hke) (h.isSeifertPotential_pushed ov hg' hlx hle)).1
      ⟨hne, a', b', G, G', ha', hb', hj, hG, hG', heq⟩
    rw [h.dartsJoined_push_iff, h.sideValue_pushPotential ov hg.face,
      h.sideValue_pushPotential ov hg.face, h.sideValue_pushPotential ov hg'.face,
      h.sideValue_pushPotential ov hg'.face] at key
    exact (D.isIncoherentPair_iff o hkl ha hb hg hg').2 key
  · rintro ⟨-, a, b, G, G', ha, hb, hj, hG, hG', heq⟩
    subst ha hb
    refine ((h.push ov).isIncoherentPair_iff (h.pushOrientation ov)
      (fun he => hkl ((h.circleEquiv ov).symm.injective he)) (h.dartCircle_old_pushed ov hke)
      (h.dartCircle_old_pushed ov hle) (h.isSeifertPotential_pushed ov hG hkx hke)
      (h.isSeifertPotential_pushed ov hG' hlx hle)).2 ?_
    rw [h.dartsJoined_push_iff, h.sideValue_pushPotential ov hG.face,
      h.sideValue_pushPotential ov hG.face, h.sideValue_pushPotential ov hG'.face,
      h.sideValue_pushPotential ov hG'.face]
    exact ⟨hj, heq⟩

include h in
/-- The two circles of a defect are incoherent. -/
theorem isIncoherentPair : D.IsIncoherentPair o (D.seifertCircle o x) (D.seifertCircle o e) := by
  obtain ⟨gi, hi⟩ := D.exists_isSeifertPotential o (D.seifertCircle o x)
  obtain ⟨gj, hj⟩ := D.exists_isSeifertPotential o (D.seifertCircle o e)
  obtain ⟨e1, e2⟩ := h.sideValue_sub_defect hi hj
  exact ⟨h.dartCircle_ne, x, e, gi, gj, rfl, rfl, h.dartsJoined, hi, hj, e1.trans e2.symm⟩

/-- The two circles that replace those of a defect are coherent. -/
theorem not_isIncoherentPair_pushed :
    ¬ (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov (D.seifertCircle o x))
      (h.pushed ov (D.seifertCircle o e)) := by
  obtain ⟨gi, hi⟩ := D.exists_isSeifertPotential o (D.seifertCircle o x)
  obtain ⟨gj, hj⟩ := D.exists_isSeifertPotential o (D.seifertCircle o e)
  intro hinc
  have key := ((h.push ov).isIncoherentPair_iff (h.pushOrientation ov)
    (fun he => h.dartCircle_ne ((h.circleEquiv ov).symm.injective he))
    (h.dartCircle_old_pushed ov h.dartCircle_ne) (h.dartCircle_near_pushed ov)
    (h.isSeifertPotential_merged ov hi hj) (h.isSeifertPotential_small ov)).1 hinc
  have fi : gi x = gi (D.edge (D.edge e)) := h.face_eq gi hi.face
  have fj : gj x = gj (D.edge (D.edge e)) := h.face_eq gj hj.face
  rw [D.edge_edge] at fi fj
  have hne := h.dartCircle_ne
  have a1 := hi.jump x
  have a2 := hi.jump e
  have b1 := hj.jump x
  have b2 := hj.jump e
  simp only [seifertFlow, if_neg hne, if_neg (Ne.symm hne), if_true, ← h.2.1] at a1 a2 b1 b2
  have hface : ∀ d, gi (D.rot (D.edge d)) + gj (D.rot (D.edge d)) = gi d + gj d := fun d => by
    rw [hi.face, hj.face]
  rw [sideValue_near, sideValue_near, h.sideValue_pushPotential ov hface,
    h.sideValue_pushPotential ov (fun _ => rfl)] at key
  have := key.2
  cases hs : o.out x <;> simp [sideValue, hs] at a1 a2 b1 b2 this <;> linarith

open scoped Classical in
/-- A third circle is incoherent with as many of the two new circles as of the two old ones. -/
theorem incoherent_count {k : D.Circle (D.seifertResolution o)} (hkx : k ≠ D.seifertCircle o x)
    (hke : k ≠ D.seifertCircle o e) :
    (if D.IsIncoherentPair o k (D.seifertCircle o x) then (1 : ℤ) else 0) +
        (if D.IsIncoherentPair o k (D.seifertCircle o e) then 1 else 0) =
      (if (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov k)
          (h.pushed ov (D.seifertCircle o x)) then 1 else 0) +
        if (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov k)
          (h.pushed ov (D.seifertCircle o e)) then 1 else 0 := by
  classical
  rcases D.exists_eq_dartCircle_or_eq_loopCircle _ k with ⟨a, rfl⟩ | ⟨l, rfl⟩
  swap
  · have hno : ∀ m, ¬ D.IsIncoherentPair o (D.loopCircle (D.seifertResolution o) l) m :=
      fun m ⟨_, a, _, _, _, ha, _⟩ => D.dartCircle_ne_loopCircle _ a l ha
    have hno' : ∀ m, ¬ (h.push ov).IsIncoherentPair (h.pushOrientation ov)
        (h.pushed ov (D.loopCircle (D.seifertResolution o) l)) m := by
      rintro m ⟨-, z, -, -, -, hz, -⟩
      have hz' := congrArg (h.circleEquiv ov) hz
      rw [circleEquiv_dartCircle, pushed, Equiv.apply_symm_apply] at hz'
      rcases h.exists_rep ov z with ⟨h1, -⟩ | ⟨d, h1, -⟩
      · exact D.dartCircle_ne_loopCircle _ e l (h1.symm.trans hz')
      · have h2 := h1.symm.trans hz'
        simp only [label, extend_old, merged] at h2
        split_ifs at h2
        · exact D.dartCircle_ne_loopCircle _ x l h2
        · exact D.dartCircle_ne_loopCircle _ d l h2
    simp [hno, hno']
  obtain ⟨gi, hi⟩ := D.exists_isSeifertPotential o (D.seifertCircle o x)
  obtain ⟨gj, hj⟩ := D.exists_isSeifertPotential o (D.seifertCircle o e)
  obtain ⟨gk, hk⟩ := D.exists_isSeifertPotential o (D.seifertCircle o a)
  have hinj := (h.circleEquiv ov).symm.injective
  have hA := h.dartCircle_old_pushed ov hke
  have pk := h.isSeifertPotential_pushed ov hk hkx hke
  have pm := h.isSeifertPotential_merged ov hi hj
  have hface : ∀ d, gi (D.rot (D.edge d)) + gj (D.rot (D.edge d)) = gi d + gj d := fun d => by
    rw [hi.face, hj.face]
  obtain ⟨e1, e2, ex, ee⟩ := h.sideValue_left_eq_right hk hkx hke
  have i1 := D.isIncoherentPair_iff o hkx (a := a) rfl (b := x) rfl hk hi
  have i2 := D.isIncoherentPair_iff o hke (a := a) rfl (b := e) rfl hk hj
  have i3 := (h.push ov).isIncoherentPair_iff (h.pushOrientation ov)
    (fun he => hkx (hinj he)) hA (h.dartCircle_old_pushed ov h.dartCircle_ne) pk pm
  have i4 := (h.push ov).isIncoherentPair_iff (h.pushOrientation ov)
    (fun he => hke (hinj he)) hA (h.dartCircle_near_pushed ov) pk
    (h.isSeifertPotential_small ov)
  rw [h.dartsJoined_push_iff, h.sideValue_pushPotential ov hk.face,
    h.sideValue_pushPotential ov hk.face, h.sideValue_pushPotential ov hface,
    h.sideValue_pushPotential ov hface] at i3
  rw [h.sideValue_pushPotential ov hk.face, h.sideValue_pushPotential ov (fun _ => rfl),
    sideValue_near, sideValue_near] at i4
  have hjx : D.DartsJoined x e := h.dartsJoined
  by_cases hax : D.DartsJoined a x
  swap
  · have hae : ¬ D.DartsJoined a e := fun hh => hax (hh.trans hjx.symm)
    have hA2 : ¬ (h.push ov).DartsJoined (h.old ov a) (h.near ov 2) := fun hh =>
      hax ((h.dartsJoined_push_iff ov).1 (hh.trans (h.dartsJoined_near_two ov).symm))
    simp [i1, i2, i3, i4, hax, hae, hA2]
  have hae : D.DartsJoined a e := hax.trans hjx
  have hA2 : (h.push ov).DartsJoined (h.old ov a) (h.near ov 2) :=
    ((h.dartsJoined_push_iff ov).2 hax).trans (h.dartsJoined_near_two ov)
  obtain ⟨hH, hH'⟩ := h.sideValue_sub_defect hi hj
  have ta := hi.sideValue_sub (a := x) rfl hax.symm
  have tb := hj.sideValue_sub (a := e) rfl hae.symm
  have tn := pm.sideValue_sub (h.dartCircle_old_pushed ov h.dartCircle_ne)
    ((h.dartsJoined_push_iff ov).2 hax.symm)
  rw [h.sideValue_pushPotential ov hface, h.sideValue_pushPotential ov hface] at tn
  have hsum : ∀ d, D.sideValue o (fun d => gi d + gj d) d =
      D.sideValue o gi d + D.sideValue o gj d := fun d => by
    cases hd : o.out d <;> simp [sideValue, hd]
  have hzero : D.sideValue o (fun _ => (0 : ℚ)) a = 0 := by
    cases hd : o.out a <;> simp [sideValue, hd]
  rw [hsum, hsum] at i3 tn
  rw [hzero] at i4
  simp only [i1, i2, i3, i4, hax, hae, hA2, true_and, ex, ee, e2]
  have tm : D.sideValue o gi a + D.sideValue o gj a - (D.sideValue o gi x + D.sideValue o gj x) =
      (D.sideValue o gi a - D.sideValue o gi x) + (D.sideValue o gj a - D.sideValue o gj e) -
        (D.sideValue o gj x - D.sideValue o gj e) := by ring
  rw [tm] at tn ⊢
  cases hs : o.out x <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at hH' ⊢ <;>
    rw [hH'] at tn ⊢ <;>
    rcases ta with ta | ta <;> rcases tb with tb | tb <;> rw [ta, tb] at tn ⊢ <;>
    first
      | (exfalso; rcases tn with tn | tn <;> linarith)
      | (norm_num <;> ring)

/-- A Vogel move lowers the incoherent pairs of Seifert circles, counted in both orders, by two. -/
theorem numIncoherent_push :
    (h.push ov).numIncoherent (h.pushOrientation ov) + 2 = D.numIncoherent o := by
  unfold numIncoherent
  refine Eq.trans (congrArg (· + 2) (Nat.card_congr
    (((h.circleEquiv ov).prodCongr (h.circleEquiv ov)).subtypeEquiv
      (q := fun p => (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov p.1)
        (h.pushed ov p.2)) fun p => by
      simp [pushed]))) ?_
  refine card_pairs_eq_add_two (I := D.IsIncoherentPair o)
    (I' := fun k l => (h.push ov).IsIncoherentPair (h.pushOrientation ov) (h.pushed ov k)
      (h.pushed ov l)) h.dartCircle_ne (fun _ _ => IsIncoherentPair.symm)
    (fun _ _ => IsIncoherentPair.symm) (fun _ hk => hk.1 rfl) (fun _ hk => hk.1 rfl)
    h.isIncoherentPair (h.not_isIncoherentPair_pushed ov) (fun k l h1 h2 h3 h4 => ?_)
    fun k h1 h2 => h.incoherent_count ov h1 h2
  by_cases hkl : k = l
  · subst hkl
    exact iff_of_false (fun hk => hk.1 rfl) fun hk => hk.1 rfl
  · exact h.isIncoherentPair_pushed_iff ov hkl h1 h2 h3 h4

end IsDefectPair

/-- A Vogel move keeps the number of Seifert circles. -/
theorem IsVogelStep.numCircles_eq {X Y : Σ D : PD, D.Orientation} (hs : IsVogelStep X Y) :
    Y.1.numCircles (Y.1.seifertResolution Y.2) = X.1.numCircles (X.1.seifertResolution X.2) := by
  obtain ⟨x, e, ov, h, rfl⟩ := hs
  exact h.numCircles_push ov

/-- A Vogel move lowers the number of incoherent pairs of Seifert circles. -/
theorem IsVogelStep.numIncoherent_eq {X Y : Σ D : PD, D.Orientation} (hs : IsVogelStep X Y) :
    Y.1.numIncoherent Y.2 + 2 = X.1.numIncoherent X.2 := by
  obtain ⟨x, e, ov, h, rfl⟩ := hs
  exact h.numIncoherent_push ov

/-- Vogel moves reach a code without defect, with as many Seifert circles. -/
theorem exists_vogel_chain (X : Σ D : PD, D.Orientation) :
    ∃ Y : Σ D : PD, D.Orientation, Relation.ReflTransGen IsVogelStep X Y ∧
      ¬ Y.1.HasDefect Y.2 ∧
      Y.1.numCircles (Y.1.seifertResolution Y.2) = X.1.numCircles (X.1.seifertResolution X.2) := by
  induction hn : X.1.numIncoherent X.2 using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hd : X.1.HasDefect X.2
    · obtain ⟨x, e, h⟩ := hd
      have hs : IsVogelStep X ⟨h.push true, h.pushOrientation true⟩ :=
        ⟨x, e, true, h, rfl⟩
      obtain ⟨Y, hY, hnd, hY'⟩ := ih _ (hn ▸ Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right two_pos)
        hs.numIncoherent_eq) _ rfl
      exact ⟨Y, Relation.ReflTransGen.head hs hY, hnd, hY'.trans hs.numCircles_eq⟩
    · exact ⟨X, Relation.ReflTransGen.refl, hd, rfl⟩

end PD

end Diagram
