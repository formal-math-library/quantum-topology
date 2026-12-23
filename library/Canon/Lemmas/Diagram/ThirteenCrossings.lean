/-
Parts of a prime knot diagram with six ends and few crossings.
-/
import Canon.Lemmas.Diagram.EightEnds

/-!
# Parts of a prime knot diagram with six ends and at most thirteen crossings

Such a part can be taken off crossing by crossing, or rather by parts with four ends, so that never
more than eight ends arise.

If this fails for a part `O` with six ends, and if `O` is as small as possible, then six different
crossings lie on its rim.  Beside each of them the taking off comes to a halt at a tight part, with
eight ends and at least eleven crossings, so at most two crossings of `O` are gone by then.  The
crossings that lie straight ahead of the six, seen from outside, lie inside `O`, are different from
each other and are joined to no further crossing on the rim.  So at most one crossing of `O` is left
for the other arcs.  But each of the six crossings on the rim needs one such arc, and a crossing has
only four.

## Main results

* `Diagram.PD.IsPrime.peel_induction`: what holds for single crossings, and is kept when a part with
  four ends is put on and no more than eight ends arise, holds for all these parts.
-/

namespace Diagram

namespace PD

variable {D : PD} {O X : Set D.Crossing}

/-- Eight arcs lead out of the part `X`, and more than eight as soon as a part with four ends is
taken off. -/
structure IsTight (D : PD) (X : Set D.Crossing) : Prop where
  /-- The part is cut out by a disc. -/
  isDiscPart : D.IsDiscPart X
  /-- Eight arcs lead out of it. -/
  numOut_eq : D.numOut X = 8
  /-- No part with four ends can be taken off without more ends arising. -/
  lt_numOut : ∀ U ⊂ X, U.Nonempty → D.numOut U = 4 → D.numOut X < D.numOut (X \ U)

/-- A tight part has more than one crossing. -/
theorem IsTight.one_lt_ncard (h : D.IsTight X) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) :
    1 < X.ncard := by
  by_contra h1
  obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 (le_antisymm (not_lt.1 h1) h.isDiscPart.nonempty.ncard_pos)
  have h2 := h.numOut_eq
  rw [numOut_singleton (hloop c)] at h2
  omega

/-- Each crossing of a tight part has at most one free end. -/
theorem IsTight.eq_of_edge_notMem (h : D.IsTight X) (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c)
    {d e : D.Dart} (hd : d.1 ∈ X) (hd' : (D.edge d).1 ∉ X) (he : e.1 = d.1)
    (he' : (D.edge e).1 ∉ X) : e = d := by
  have h1 := three_le_numTo (h.one_lt_ncard hloop) hloop h.lt_numOut hd
  have h2 := numTo_add_numTo_compl d.1 (X \ {d.1})
  refine Prod.ext he (eq_of_numTo_le_one (c := d.1) (S := (X \ {d.1})ᶜ) (by omega)
    (fun h => he' ?_) fun h => hd' h.1)
  rw [← he] at h
  exact h.1

/-- Straight ahead of a free end of a tight part lies a crossing without free ends. -/
theorem IsTight.edge_mem_of_opp (h : D.IsTight X) (hP : D.IsPrime)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) {d : D.Dart} (hd : d.1 ∈ X) (hd' : (D.edge d).1 ∉ X) :
    (D.edge (D.opp d)).1 ∈ X ∧ ∀ e : D.Dart, e.1 = (D.edge (D.opp d)).1 → (D.edge e).1 ∈ X := by
  have h1 : (D.edge (D.opp d)).1 ∈ X := by
    by_contra h2
    exact (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2
      (congrArg Prod.snd (h.eq_of_edge_notMem hloop hd hd' (e := D.opp d) rfl h2))
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨c, j⟩ := e
  obtain rfl : c = _ := he
  exact hP.edge_fst_mem_of_opp h.isDiscPart h.numOut_eq.le (h.one_lt_ncard hloop) hloop h.lt_numOut
    hd hd' rfl h1

/-- Let a part `O` with six ends and at most thirteen crossings have six different crossings on its
rim.  Then it does not contain a tight part beside each of them. -/
theorem IsPrime.exists_not_isTight (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    (hloop : ∀ c i, (D.edge (c, i)).1 ≠ c) (h6 : D.numOut O = 6) (h13 : O.ncard ≤ 13)
    (hring : ∀ d e : D.Dart, d.1 ∈ O → (D.edge d).1 ∉ O → e.1 = d.1 → (D.edge e).1 ∉ O → e = d) :
    ∃ d : D.Dart, d.1 ∈ O ∧ (D.edge d).1 ∉ O ∧ ∀ X ⊆ O \ {d.1}, ¬ D.IsTight X := by
  by_contra! hcon
  set F := {d : D.Dart | d.1 ∈ O ∧ (D.edge d).1 ∉ O} with hF
  have hF6 : F.ncard = 6 := h6
  choose! X hXO hX using hcon
  replace hXO : ∀ d ∈ F, X d ⊆ O ∧ d.1 ∉ X d := fun d hd =>
    ⟨fun c hc => (hXO d hd.1 hd.2 hc).1, fun h => (hXO d hd.1 hd.2 h).2 rfl⟩
  replace hX : ∀ d ∈ F, D.IsTight (X d) := fun d hd => hX d hd.1 hd.2
  have hinj : Set.InjOn (fun d : D.Dart => d.1) F := fun d hd e he hde =>
    hring e d he.1 he.2 hde hd.2
  -- at most two crossings lie between the two parts
  have hpair : ∀ d ∈ F, ∀ u ∈ O, ∀ v ∈ O, u ∉ X d → v ∉ X d → u ≠ d.1 → v ≠ d.1 → u = v := by
    intro d hd u hu v hv hu' hv' hud hvd
    by_contra huv
    have h1 := hP.five_mul_numOut_lt hk (hX d hd).isDiscPart ⟨_, (hXO d hd).2⟩
      (hX d hd).numOut_eq.le ((hX d hd).one_lt_ncard hloop) (hX d hd).lt_numOut
    rw [(hX d hd).numOut_eq] at h1
    have h2 : (insert d.1 (insert u {v}) ∪ X d).ncard ≤ O.ncard := by
      refine Set.ncard_le_ncard (Set.union_subset ?_ (hXO d hd).1) (Set.toFinite _)
      exact Set.insert_subset hd.1 (Set.insert_subset hu (Set.singleton_subset_iff.2 hv))
    rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_insert_of_notMem,
      Set.ncard_pair huv] at h2
    · omega
    · simp [hud.symm, hvd.symm]
    · rw [Set.disjoint_left]
      rintro c (rfl | rfl | rfl)
      exacts [(hXO d hd).2, hu', hv']
  -- a crossing between them has two arcs to the smaller one
  have htwo : ∀ d ∈ F, ∀ z ∈ O, z ∉ X d → z ≠ d.1 → D.numTo z (X d)ᶜ = 2 := by
    intro d hd z hz hz' hzd
    have h1 : D.numTo d.1 (O \ {d.1})ᶜ ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun i hi j hj => ?_
      have key : ∀ i, (D.edge (d.1, i)).1 ∈ (O \ {d.1})ᶜ → (D.edge (d.1, i)).1 ∉ O :=
        fun i hi h => hi ⟨h, hloop _ _⟩
      exact congrArg Prod.snd (hring (d.1, j) (d.1, i) hd.1 (key j hj) rfl (key i hi))
    have h2 := numTo_add_numTo_compl d.1 (O \ {d.1})
    have h3 : 0 < D.numTo d.1 (O \ {d.1})ᶜ := numTo_pos_iff.2 ⟨d.2, fun h => hd.2 h.1⟩
    have h4 := numOut_sdiff_singleton hd.1 (hloop d.1)
    have h5 := numOut_sdiff_singleton (X := O \ {d.1}) (c := z) ⟨hz, hzd⟩ (hloop z)
    have h6 : (O \ {d.1}) \ {z} = X d := by
      refine Set.Subset.antisymm (fun c hc => by_contra fun h => hc.2 ?_) fun c hc =>
        ⟨⟨(hXO d hd).1 hc, fun h => (hXO d hd).2 (h ▸ hc)⟩, fun h => hz' (h ▸ hc)⟩
      exact hpair d hd c hc.1.1 z hz h hz' hc.1.2 hzd
    rw [h6, (hX d hd).numOut_eq] at h5
    have h7 := numTo_add_numTo_compl z (X d)
    omega
  -- each crossing on the rim lies in one of the tight parts
  have hmem : ∀ d ∈ F, ∃ e ∈ F, d.1 ∈ X e := by
    intro d hd
    by_contra! hcon
    have h1 : (fun d : D.Dart => d.1) '' (F \ {d}) ⊆
        (fun i : ZMod 4 => (D.edge (d.1, i)).1) '' Set.univ := by
      rintro _ ⟨e, ⟨he, hed⟩, rfl⟩
      have h2 : d.1 ≠ e.1 := fun h => hed (hinj he hd h.symm)
      obtain ⟨j, hj, hjd⟩ := Set.exists_ne_of_one_lt_ncard
        (s := {i | (D.edge (d.1, i)).1 ∈ (X e)ᶜ})
        (lt_of_lt_of_eq one_lt_two (htwo e he d.1 hd.1 (hcon e he) h2).symm) d.2
      have h3 : (D.edge (d.1, j)).1 ∈ O := by
        by_contra h
        exact hjd (congrArg Prod.snd (hring d (d.1, j) hd.1 hd.2 rfl h))
      refine ⟨j, trivial, by_contra fun h => hloop d.1 j ?_⟩
      exact hpair e he _ h3 d.1 hd.1 hj (hcon e he) h h2
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_image_le (f := fun i : ZMod 4 => (D.edge (d.1, i)).1)
      (Set.toFinite Set.univ)
    rw [Set.InjOn.ncard_image (hinj.mono Set.sdiff_subset),
      Set.ncard_sdiff_singleton_of_mem hd] at h2
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h3
    omega
  -- the crossing straight ahead lies inside
  have hopp : ∀ d ∈ F, (D.edge (D.opp d)).1 ∈ O ∧
      ∀ e : D.Dart, e.1 = (D.edge (D.opp d)).1 → (D.edge e).1 ∈ O := by
    intro d hd
    obtain ⟨e, he, h⟩ := hmem d hd
    have h1 := (hX e he).edge_mem_of_opp hP hloop h fun h' => hd.2 ((hXO e he).1 h')
    exact ⟨(hXO e he).1 h1.1, fun u hu => (hXO e he).1 (h1.2 u hu)⟩
  have hne : ∀ e ∈ F, (D.edge (D.opp e)).1 ≠ e.1 := fun e _ => hloop e.1 _
  have hback : ∀ e : D.Dart, (D.edge (D.edge (D.opp e))).1 = e.1 := fun e => by
    rw [D.edge_edge]
    rfl
  have hoppinj : Set.InjOn (fun d : D.Dart => (D.edge (D.opp d)).1) F := by
    intro d hd e he hde
    by_contra hne'
    have hde' : d.1 ≠ e.1 := fun h => hne' (hinj hd he h)
    change (D.edge (D.opp d)).1 = (D.edge (D.opp e)).1 at hde
    by_cases h : d.1 ∈ X e
    · have h1 := ((hX e he).edge_mem_of_opp hP hloop h fun h' => hd.2 ((hXO e he).1 h')).2
        (D.edge (D.opp e)) hde.symm
      rw [hback] at h1
      exact (hXO e he).2 h1
    · have h1 : (D.edge (D.opp d)).1 ∈ X e := by
        by_contra h1
        exact hne d hd (hpair e he _ (hopp d hd).1 d.1 hd.1 h1 h (hde ▸ hne e he) hde')
      have h2 := (hX e he).eq_of_edge_notMem hloop h1 (by rwa [hback]) hde.symm
        (by rw [hback]; exact (hXO e he).2)
      have h3 := D.edgePerm.injective h2
      exact hne' (D.oppPerm.injective h3).symm
  set A := (fun d : D.Dart => d.1) '' F ∪ (fun d : D.Dart => (D.edge (D.opp d)).1) '' F with hA
  -- an arc that leaves the rim sideways and does not lead out of `A` ends beside the tight part
  have hside : ∀ d ∈ F, ∀ s : D.Dart, s.1 = d.1 → s ≠ D.opp d → (D.edge s).1 ∈ A →
      (D.edge s).1 ∉ X d := by
    intro d hd s hs hsd hsA hsX
    have hs' : (D.edge (D.edge s)).1 ∉ X d := by
      rw [D.edge_edge, hs]
      exact (hXO d hd).2
    rcases hsA with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · have h1 := (hX d hd).eq_of_edge_notMem hloop hsX hs' h fun h' => he.2 ((hXO d hd).1 h')
      refine he.2 ?_
      rw [h1, D.edge_edge, hs]
      exact hd.1
    · change (D.edge (D.opp e)).1 = _ at h
      by_cases heX : e.1 ∈ X d
      · exact hs' (((hX d hd).edge_mem_of_opp hP hloop heX fun h' =>
          he.2 ((hXO d hd).1 h')).2 (D.edge s) h.symm)
      · have h1 := (hX d hd).eq_of_edge_notMem hloop hsX hs' h (by rwa [hback])
        replace h1 : D.opp e = s := D.edgePerm.injective h1
        have h2 : e = d := hinj he hd ((congrArg Prod.fst h1 : (D.opp e).1 = s.1).trans hs)
        exact hsd (h2 ▸ h1).symm
  have hrest : ∀ d ∈ F, ∃ s : D.Dart, s.1 = d.1 ∧ (D.edge s).1 ∈ O \ A := by
    intro d hd
    by_contra! hcon
    have key : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 2 ∧
        i + 1 ≠ i + 3 := by
      decide
    obtain ⟨k1, k2, k3, k4, k5⟩ := key d.2
    have h1 : ∀ i, i ≠ d.2 → i ≠ d.2 + 2 → (D.edge (d.1, i)).1 ∈ O ∧ (D.edge (d.1, i)).1 ∈ A ∧
        (D.edge (d.1, i)).1 ∉ X d := by
      intro i hi hi'
      have h2 : (D.edge (d.1, i)).1 ∈ O := by
        by_contra h
        exact hi (congrArg Prod.snd (hring d (d.1, i) hd.1 hd.2 rfl h))
      have h3 := not_not.1 fun h => hcon (d.1, i) rfl ⟨h2, h⟩
      exact ⟨h2, h3, hside d hd _ rfl (fun h => hi' (congrArg Prod.snd h)) h3⟩
    obtain ⟨h2, h3, h4⟩ := h1 _ k1 k2
    obtain ⟨h5, -, h6⟩ := h1 _ k3 k4
    have h7 := hpair d hd _ h2 _ h5 h4 h6 (hloop _ _) (hloop _ _)
    set z := (D.edge (d.1, d.2 + 1)).1 with hz
    have h8 := htwo d hd z h2 h4 (hloop _ _)
    -- no third arc leads from it out of the tight part
    have h9 : ∀ u : D.Dart, u.1 = z → (D.edge u).1 ∉ X d →
        D.edge u = (d.1, d.2 + 1) ∨ D.edge u = (d.1, d.2 + 3) := by
      intro u hu hu'
      by_contra! hcon'
      have h10 : ({(D.edge (d.1, d.2 + 1)).2, (D.edge (d.1, d.2 + 3)).2, u.2} : Set (ZMod 4)) ⊆
          {i | (D.edge (z, i)).1 ∈ (X d)ᶜ} := by
        have h11 : ∀ i, z = (D.edge (d.1, i)).1 →
            (D.edge (z, (D.edge (d.1, i)).2)).1 ∈ (X d)ᶜ := fun i hi => by
          rw [hi, Prod.mk.eta, D.edge_edge]
          exact (hXO d hd).2
        rintro _ (rfl | rfl | rfl)
        · exact h11 _ rfl
        · exact h11 _ h7
        · change (D.edge (z, u.2)).1 ∉ X d
          rwa [← hu, Prod.mk.eta]
      have h11 := Set.ncard_le_ncard h10 (Set.toFinite _)
      have h12 : ∀ i, z = (D.edge (d.1, i)).1 → D.edge u ≠ (d.1, i) →
          (D.edge (d.1, i)).2 ≠ u.2 := fun i hi hne' h => hne' (by
        rw [← D.edge_edge (d.1, i)]
        exact congrArg D.edge (Prod.ext (hu.trans hi) h.symm))
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (h12 _ h7 hcon'.2)] at h11
      · exact absurd (h11.trans_eq h8) (by norm_num)
      · rintro (h | h)
        · have h13 := D.edgePerm.injective (Prod.ext (hz.symm.trans h7) h)
          exact k5 (congrArg Prod.snd h13)
        · exact h12 _ rfl hcon'.1 h
    rcases h3 with ⟨e, he, h⟩ | ⟨e, he, h⟩
    · refine he.2 ?_
      rcases h9 e h fun h' => he.2 ((hXO d hd).1 h') with h' | h' <;> rw [h'] <;> exact hd.1
    · change (D.edge (D.opp e)).1 = _ at h
      by_cases heX : e.1 ∈ X d
      · exact h4 (h ▸ ((hX d hd).edge_mem_of_opp hP hloop heX fun h' =>
          he.2 ((hXO d hd).1 h')).1)
      · have h10 := h9 _ h (by rwa [hback])
        rw [D.edge_edge] at h10
        have h11 : e = d := hinj he hd (h10.elim (congrArg Prod.fst : D.opp e = _ → (D.opp e).1 = _)
          (congrArg Prod.fst : D.opp e = _ → (D.opp e).1 = _))
        rw [h11] at h10
        rcases h10 with h' | h'
        exacts [k2 (congrArg Prod.snd h').symm, k4 (congrArg Prod.snd h').symm]
  -- so all six crossings on the rim are joined to one and the same crossing
  have hAO : A ⊆ O := by
    rintro _ (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    exacts [hd.1, (hopp d hd).1]
  have hA12 : A.ncard = 12 := by
    rw [hA, Set.ncard_union_eq, hinj.ncard_image, hoppinj.ncard_image, hF6]
    rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ ⟨e, he, h⟩
    exact hd.2 ((hopp e he).2 d h.symm)
  have hone : (O \ A).ncard ≤ 1 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hAO
    omega
  choose! s hs hsO using hrest
  obtain ⟨d₀, hd₀⟩ : F.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
  have h1 : Set.InjOn (fun d => (D.edge (s d)).2) F := by
    intro d hd e he hde
    have h2 := (Set.ncard_le_one (Set.toFinite _)).1 hone _ (hsO d hd) _ (hsO e he)
    have h3 : s d = s e := D.edgePerm.injective (Prod.ext h2 hde)
    exact hinj hd he ((hs d hd).symm.trans ((congrArg Prod.fst h3).trans (hs e he)))
  have h2 := h1.ncard_image.symm.le.trans (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))
  rw [hF6, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h2
  omega

/-- **Parts with at most six ends and at most thirteen crossings.**  What holds for the single
crossings of a prime knot diagram, and is kept when a part with four ends is put on so that no more
than eight ends arise, holds for all parts with at most six ends and at most thirteen crossings. -/
theorem IsPrime.peel_induction (hP : D.IsPrime) (hk : D.numComponentsB = 1)
    {p : Set D.Crossing → Prop} (h0 : ∀ c, p {c})
    (h1 : ∀ X U, D.IsDiscPart X → D.numOut X ≤ 8 → U ⊆ X → U.Nonempty → D.numOut U = 4 →
      D.IsDiscPart (X \ U) → D.numOut (X \ U) ≤ 8 → p (X \ U) → p X)
    (hO : D.IsDiscPart O) (hO' : Oᶜ.Nonempty) (h6 : D.numOut O ≤ 6) (h13 : O.ncard ≤ 13) :
    p O := by
  obtain ⟨n, hn⟩ : ∃ n, O.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing O with
  | _ n ih =>
    by_contra hpO
    have hO1 : 1 < O.ncard := by
      by_contra h
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (le_antisymm (not_lt.1 h) hO.nonempty.ncard_pos)
      exact hpO (hc ▸ h0 c)
    obtain ⟨x, hx⟩ := hO.nonempty
    obtain ⟨y, hy⟩ := hO'
    have hloop := hP.edge_fst_ne_self fun h : x = y => hy (h ▸ hx)
    -- whatever comes off leaves eight ends
    have hseven : ∀ U ⊆ O, U.Nonempty → D.numOut U = 4 → (O \ U).Nonempty →
        6 < D.numOut (O \ U) := by
      intro U hU hne hU4 hne'
      by_contra h
      have h2 := hP.isDiscPart_of_numOut_lt hne' (by omega)
      have h3 : (O \ U).ncard < O.ncard := Set.ncard_lt_ncard
        ⟨Set.sdiff_subset, fun h => hne.elim fun c hc => (h (hU hc)).2 hc⟩ (Set.toFinite _)
      exact hpO (h1 O U hO (by omega) hU hne hU4 h2 (by omega) (ih _ (hn ▸ h3) h2
        ⟨y, fun h => hy h.1⟩ (by omega) (by omega) rfl))
    obtain ⟨m, hm⟩ := D.even_numOut O
    have hthree : ∀ d : D.Dart, d.1 ∈ O → (D.edge d).1 ∉ O →
        D.numOut O = 6 ∧ D.numTo d.1 (O \ {d.1})ᶜ = 1 ∧ D.numOut (O \ {d.1}) = 8 := by
      intro d hd hd'
      obtain ⟨z, hz, hzd⟩ := (Set.one_lt_ncard_iff_nontrivial.1 hO1).exists_ne d.1
      have h2 := hseven {d.1} (Set.singleton_subset_iff.2 hd) (Set.singleton_nonempty _)
        (numOut_singleton (hloop d.1)) ⟨z, hz, hzd⟩
      have h3 := numOut_sdiff_singleton hd (hloop d.1)
      have h4 := numTo_add_numTo_compl d.1 (O \ {d.1})
      have h5 : 0 < D.numTo d.1 (O \ {d.1})ᶜ := numTo_pos_iff.2 ⟨d.2, fun h => hd' h.1⟩
      omega
    obtain ⟨d₀, hd₀, hd₀'⟩ : ∃ d : D.Dart, d.1 ∈ O ∧ (D.edge d).1 ∉ O := by
      have h2 := hP.four_le_numOut ⟨x, hx⟩ ⟨y, hy⟩
      exact (Set.ncard_pos (Set.toFinite _)).1 (lt_of_lt_of_le four_pos h2)
    obtain ⟨d, hd, hd', hX⟩ := hP.exists_not_isTight hk hloop (hthree d₀ hd₀ hd₀').1 h13
      fun d e hd hd' he he' => Prod.ext he (eq_of_numTo_le_one (hthree d hd hd').2.1.le
        (fun h => he' (by rw [show e = (d.1, e.2) from Prod.ext he rfl]; exact h.1))
        fun h => hd' h.1)
    obtain ⟨h6', h1', h8⟩ := hthree d hd hd'
    -- the crossing on the rim comes off
    obtain ⟨z, hz, hzd⟩ := (Set.one_lt_ncard_iff_nontrivial.1 hO1).exists_ne d.1
    have hdisc : D.IsDiscPart (O \ {d.1}) := by
      have hcompl : (O \ {d.1})ᶜ = insert d.1 Oᶜ := by
        rw [Set.compl_sdiff, Set.singleton_union]
      refine ⟨⟨z, hz, hzd⟩, SimpleGraph.preconnected_iff_closed.2 fun K hK hKne hKcl => ?_, ?_⟩
      · by_contra hKO
        have hL : ((O \ {d.1}) \ K).Nonempty := Set.sdiff_nonempty.2 fun h => hKO (hK.antisymm h)
        have h2 := numOut_union (D := D) (S := K) (K := (O \ {d.1}) \ K) (fun e he he' => he'.2
          (hKcl _ he _ he'.1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => he'.2 (h ▸ he),
            Or.inl ⟨e.2, rfl⟩⟩))) Set.disjoint_sdiff_right
        have h3 := numTo_union (D := D) (Set.disjoint_sdiff_right (s := K) (t := O \ {d.1})) d.1
        rw [Set.union_sdiff_cancel hK] at h2 h3
        have h4 := numTo_add_numTo_compl d.1 (O \ {d.1})
        have key : ∀ K L, K ∪ L = O \ {d.1} → Disjoint K L → K.Nonempty → L.Nonempty →
            D.numOut K = 4 → D.numOut L = 4 → D.numTo d.1 K ≤ 1 := by
          intro K L hKL hdis hK hL hK4 hL4
          have h5 : O \ L = insert d.1 K := by
            ext c
            have h6 := Set.ext_iff.1 hKL c
            have h7 : c ∈ K → c ∉ L := fun h => Set.disjoint_left.1 hdis h
            simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at h6
            rw [Set.mem_sdiff, Set.mem_insert_iff]
            rcases eq_or_ne c d.1 with rfl | hc <;> tauto
          have h6 := hseven L (fun c hc => (hKL.le (Or.inr hc)).1) hL hL4
            (h5 ▸ Set.insert_nonempty _ _)
          have h7 := numOut_insert (S := K) (c := d.1) (fun h => (hKL.le (Or.inl h)).2 rfl)
            (hloop d.1)
          rw [h5] at h6
          omega
        have h5 := hP.four_le_numOut hKne ⟨y, fun h => hy (hK h).1⟩
        have h6 := hP.four_le_numOut hL ⟨y, fun h => hy h.1.1⟩
        have h7 := key K _ (Set.union_sdiff_cancel hK) Set.disjoint_sdiff_right hKne hL (by omega)
          (by omega)
        have h8 := key _ K (Set.sdiff_union_of_subset hK) Set.disjoint_sdiff_left hL hKne (by omega)
          (by omega)
        omega
      · rw [hcompl]
        exact preconnected_induce_insert hO.outside (not_not.2 hd) ⟨d.2, hd'⟩
    -- a smallest part without the property is tight
    obtain ⟨X, ⟨hXO, hXd, hX8, hpX⟩, hmin⟩ := Set.exists_min_image
      {X | X ⊆ O \ {d.1} ∧ D.IsDiscPart X ∧ D.numOut X ≤ 8 ∧ ¬ p X} Set.ncard (Set.toFinite _)
      ⟨O \ {d.1}, subset_rfl, hdisc, h8.le, fun h => hpO (h1 O {d.1} hO (by omega)
        (Set.singleton_subset_iff.2 hd) (Set.singleton_nonempty _) (numOut_singleton (hloop _))
        hdisc h8.le h)⟩
    have hno : ∀ U ⊆ X, U.Nonempty → D.numOut U = 4 → D.IsDiscPart (X \ U) →
        8 < D.numOut (X \ U) := by
      intro U hUX hU hU4 hd2
      by_contra h
      refine hpX (h1 X U hXd hX8 hUX hU hU4 hd2 (not_lt.1 h) (by_contra fun h' => ?_))
      refine absurd (hmin (X \ U) ⟨Set.sdiff_subset.trans hXO, hd2, not_lt.1 h, h'⟩) (not_le.2 ?_)
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => hU.elim fun c hc => (h (hUX hc)).2 hc⟩
        (Set.toFinite _)
    have hX' : Xᶜ.Nonempty := ⟨y, fun h => hy (hXO h).1⟩
    have hX8' : D.numOut X = 8 := by
      refine hX8.antisymm (not_lt.1 fun h => ?_)
      obtain ⟨c, hc, hc4, hcX, hc8⟩ := hP.exists_isDiscPart_sdiff_singleton hXd hX' h (by
        by_contra h2
        obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (le_antisymm (not_lt.1 h2) hXd.nonempty.ncard_pos)
        exact hpX (hc ▸ h0 c))
      exact absurd hc8 (not_le.2 (hno {c} (Set.singleton_subset_iff.2 hc) (Set.singleton_nonempty c)
        hc4 hcX))
    refine hX X hXO ⟨hXd, hX8', fun U hUX hU hU4 => ?_⟩
    by_contra h
    obtain ⟨V, hV, hVne, hV4, hVd, hV8⟩ := hP.exists_isDiscPart_sdiff hXd hX8' hUX.subset hU hU4
      (hX8' ▸ not_lt.1 h)
    exact absurd hV8 (not_le.2 (hno V hV hVne hV4 hVd))

end PD

end Diagram
