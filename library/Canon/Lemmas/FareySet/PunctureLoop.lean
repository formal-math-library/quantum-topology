/-
Loops at punctures in lifted triangulations.
-/
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.FareySet.EnclosingLoop

/-!
# Loops at punctures and self-folded faces

A corner of a lifted triangulation with both sides over one edge is the corner of a self-folded
face: it is at a puncture, its far side is the loop around the edge and the puncture.  When the
triangulation has at least four edges as soon as some puncture has an arc to another point, that
is, apart from the once-punctured monogon and the thrice-punctured sphere, such a loop is no
boundary edge and encloses one arc only.

* `FareySet.IsPunctureCusp`, `IdealTriangulation.HasEnoughEdges`.
* `FareySet.IdealTriangulation.exists_turnsOnce_of_corner`.
* `FareySet.TurnsOnce.isInnerPair_loop`, `TurnsOnce.eq_of_loop_eq`.
-/

open Set Relation

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]

variable (G) in
/-- The cusp lies over a puncture: some deck transformation other than the identity fixes it. -/
def IsPunctureCusp (b : C) : Prop :=
  ∃ k : G, k ≠ 1 ∧ k • b = b

variable {g : G} {b u : C}

/-- A cusp with a turn once around it lies over a puncture. -/
theorem TurnsOnce.isPunctureCusp (h : TurnsOnce g b u) : IsPunctureCusp G b := by
  refine ⟨g, fun e => ?_, h.smul_eq⟩
  have := h.sbtw
  rw [e, one_smul] at this
  exact sbtw_irrefl_right this

variable [IsFareyAction G C]

omit [CircularOrder C] [IsFareyAction G C] in
/-- Deck transformations preserve the cusps over punctures. -/
theorem IsPunctureCusp.smul (h : IsPunctureCusp G b) (k : G) : IsPunctureCusp G (k • b) := by
  obtain ⟨j, hj, hjb⟩ := h
  refine ⟨k * j * k⁻¹, fun e => hj ?_, by rw [mul_smul, mul_smul, inv_smul_smul, hjb]⟩
  rwa [conj_eq_one_iff] at e

/-- A pair at a puncture has cusps on both sides. -/
theorem IsPunctureCusp.isInnerPair (h : IsPunctureCusp G b) (hu : b ≠ u) :
    IsInnerPair s(b, u) := by
  obtain ⟨k, hk1, hk⟩ := h
  have hku : k • u ≠ u := fun e => hk1 (IsFareyAction.eq_one_of_smul_eq k b u hu hk e)
  have hku' : k⁻¹ • u ≠ u := fun e => hku (inv_smul_eq_iff.1 e).symm
  have hkb : k • u ≠ b := fun e => hu (smul_left_cancel k (hk.trans e.symm))
  have hkb' : k⁻¹ • u ≠ b := fun e => hu ((inv_smul_eq_iff.1 e).trans hk).symm
  have h1 := sbtw_smul_iff k (a := b) (b := u) (c := k • u)
  have h2 := sbtw_smul_iff k (a := b) (b := k⁻¹ • u) (c := u)
  rw [hk, smul_inv_smul] at h2
  -- of the two translates one is on each side
  have key : (∃ c, sbtw b c u) ∧ ∃ c, sbtw u c b := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw b
    have := hbot u
    have := hbot (k • u)
    have := hbot (k⁻¹ • u)
    rcases lt_or_gt_of_ne hku with hlt | hlt
    · refine ⟨⟨k • u, ?_⟩, ⟨k⁻¹ • u, ?_⟩⟩ <;> simp only [hL] at * <;> grind
    · refine ⟨⟨k⁻¹ • u, ?_⟩, ⟨k • u, ?_⟩⟩ <;> simp only [hL] at * <;> grind
  intro x y e
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key.1
  · exact key.2

namespace IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- As soon as a puncture and a cusp over another point exist, the triangulation has at least
four edges: the surface is neither the once-punctured monogon nor the thrice-punctured sphere. -/
def HasEnoughEdges (_T : IdealTriangulation G p cusp ι) : Prop :=
  ∀ b u : C, IsPunctureCusp G b → (∀ k : G, k • b ≠ u) → 4 ≤ Nat.card ι

variable {T : IdealTriangulation G p cusp ι}

/-- A corner with both sides over one edge is at a puncture, and its far side is the loop around
that edge, which joins two different points. -/
theorem exists_turnsOnce_of_corner {v x y : C} (hc : IsCorner T.label v x y)
    (he : T.label s(v, x) = T.label s(v, y)) :
    ∃ g : G, TurnsOnce g v x ∧ g • x = y ∧ ∀ k : G, k • v ≠ x := by
  have hnc := T.not_crosses
  have hvx : v ≠ x := fun e => by subst e; exact sbtw_irrefl_left hc.1
  have hvy : v ≠ y := fun e => by subst e; exact sbtw_irrefl_left_right hc.1
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc.2.1
  obtain ⟨k, hk⟩ := T.exists_smul_eq _ _ _ hi (he.symm.trans hi)
  rw [Sym2.map_mk] at hk
  rcases Sym2.eq_iff.1 hk with ⟨hkv, hkx⟩ | ⟨hkv, hkx⟩
  swap
  · -- the face would be carried to itself
    have hc' : IsCorner T.label y v (k • y) := by
      have := hc.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← sbtw_smul_iff k, hkv, hkx] at this
        exact this
      · rw [Sym2.eq_swap, ← he]
        exact hc.2.1
      · have := (T.isEdge_smul_iff k).2 hc.2.2.1
        rwa [hkx] at this
      · have := (T.isEdge_smul_iff k).2 hc.2.2.2
        rwa [hkv] at this
    have hky : k • y = x := IsCorner.unique hnc hc'
      ⟨sbtw_cyclic_right hc.1, hc.2.2.2, hc.2.1, hc.2.2.1⟩
    have h3 : k ^ 3 = 1 := IsFareyAction.eq_one_of_smul_eq _ v x hvx
      (by simp [pow_succ, mul_smul, hkv, hky, hkx]) (by simp [pow_succ, mul_smul, hkv, hky, hkx])
    have := IsFareyAction.eq_one_of_pow_eq_one (C := C) k 3 (by norm_num) h3
    rw [this, one_smul] at hkv
    exact absurd hkv hvy
  have hk1 : k ≠ 1 := fun e => by
    rw [e, one_smul] at hkx
    subst hkx
    exact sbtw_irrefl_right hc.1
  obtain ⟨g, hg⟩ := T.exists_turnsOnce (b := v) (u := x) hc.2.1 ⟨k, hk1, hkv⟩
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hmono := hg.strictMono hbot hL
  obtain ⟨n, rfl⟩ := hg.eq_zpow k hkv
  have hn : n = 1 := by
    have h1 : x < g ^ n • x := by
      have := hbot x
      have := hbot y
      have := hc.1
      rw [hkx]
      simp only [hL] at *
      grind
    have h0 : 0 < n := hmono.lt_iff_lt.1 (by simpa using h1)
    by_contra hne
    have h2 := hmono (show (1 : ℤ) < n by omega)
    simp only [zpow_one] at h2
    refine hnc s(x, y) s(v, g • x) hc.2.2.1 ?_ ?_
    · have := (T.isEdge_smul_iff g).2 (show T.IsEdge s(v, x) from hc.2.1)
      rwa [hg.smul_eq] at this
    · rw [crosses_iff, ← hkx]
      have := hbot x
      have := hbot (g • x)
      have := hbot (g ^ n • x)
      have : x < g • x := hg.lt_smul hbot hL hvx.symm
      have := hg.sbtw
      simp only [hL] at *
      grind
  subst hn
  rw [zpow_one] at hkx
  refine ⟨g, hg, hkx, fun j hj => ?_⟩
  -- the edge would be turned around
  have hw : j⁻¹ • v ≠ v := fun e => hvx (by
    conv_lhs => rw [← smul_inv_smul j v, e, hj])
  have hjx : j⁻¹ • x = v := by rw [← hj, inv_smul_smul]
  have hedge : T.IsEdge s(v, j⁻¹ • v) := by
    have := (T.isEdge_smul_iff j⁻¹).2 (show T.IsEdge s(v, x) from hc.2.1)
    rwa [hjx, T.isEdge_comm] at this
  obtain ⟨n, hn | hn⟩ := hg.exists_between _ hw
  · have hswap : (g ^ (-n) * j⁻¹) • v = x ∧ (g ^ (-n) * j⁻¹) • x = v := by
      rw [mul_smul, mul_smul, hjx, ← hn, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero,
        one_smul]
      exact ⟨rfl, hg.zpow_smul _⟩
    have := eq_one_of_map_smul_eq (g := g ^ (-n) * j⁻¹) (s := s(v, x)) (by simpa using hvx)
      (by rw [Sym2.map_mk, hswap.1, hswap.2, Sym2.eq_swap])
    rw [this, one_smul] at hswap
    exact hvx hswap.1
  · refine hnc s(g ^ n • x, g ^ (n + 1) • x) s(v, j⁻¹ • v) ?_ hedge ?_
    · have := (T.isEdge_smul_iff (g ^ n)).2 (show T.IsEdge s(x, y) from hc.2.2.1)
      rwa [← hkx, ← mul_smul, ← zpow_add_one] at this
    · rw [crosses_iff]
      have := hbot (j⁻¹ • v)
      have := hbot (g ^ n • x)
      have := hbot (g ^ (n + 1) • x)
      have : g ^ n • x ≠ v := fun e => hvx.symm (smul_left_cancel (g ^ n)
        (e.trans (hg.zpow_smul n).symm))
      have := hmono (show n < n + 1 by omega)
      simp only [hL] at *
      grind

omit [IsFareyAction G C] in
/-- When the sides of one face have their labels in `L` and every face with a side labelled in
`L` has all three, all labels are in `L`. -/
theorem label_mem_of_closed {a c d : C} (hA : IsCorner T.label a c d) {L : Set (Option ι)}
    (h0 : T.label s(a, c) ∈ L ∧ T.label s(c, d) ∈ L ∧ T.label s(d, a) ∈ L)
    (hclosed : ∀ x v z, IsCorner T.label x v z → T.label s(x, v) ∈ L →
      T.label s(v, z) ∈ L ∧ T.label s(z, x) ∈ L) (i : ι) : some i ∈ L := by
  have := T.isFareyAction
  obtain ⟨s, hs⟩ := T.exists_label_eq i
  induction s using Sym2.ind with
  | _ x y =>
    have hxy : T.IsEdge s(x, y) := T.isEdge_of_label_eq_some hs
    have key : ∀ v w z, IsCorner T.label v w z →
        T.label s(v, w) ∈ L ∧ T.label s(w, z) ∈ L ∧ T.label s(z, v) ∈ L :=
      fun v w z h => T.forall_isCorner hA
        (P := fun v w z => T.label s(v, w) ∈ L ∧ T.label s(w, z) ∈ L ∧ T.label s(z, v) ∈ L) h0
        (fun _ _ _ _ h => ⟨h.2.1, h.2.2, h.1⟩)
        (fun v w _ z _ hY h => by
          have hwv : T.label s(w, v) ∈ L := by rw [Sym2.eq_swap]; exact h.1
          exact ⟨hwv, hclosed _ _ _ hY hwv⟩) h
    obtain ⟨e, f, r, hef, hfr, her⟩ := T.exists_three
    obtain ⟨c', hc'x, hc'y⟩ : ∃ c', x ≠ c' ∧ y ≠ c' := by
      by_cases h1 : x = e ∨ y = e
      · by_cases h2 : x = f ∨ y = f
        · exact ⟨r, by grind, by grind⟩
        · exact ⟨f, by tauto, by tauto⟩
      · exact ⟨e, by tauto, by tauto⟩
    rcases sbtw_or_sbtw hc'x.symm hc'y.symm hxy.ne with h | h
    · obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.1 hxy) (sbtw_cyclic_right h)
      have hh : IsCorner T.label x y z :=
        ⟨sbtw_cyclic_right hz, hxy, h1, h2⟩
      exact hs ▸ (key _ _ _ hh).1
    · obtain ⟨z, hz, h1, h2⟩ := T.exists_face hxy (sbtw_cyclic_right h)
      have hh : IsCorner T.label y x z :=
        ⟨sbtw_cyclic_right hz, T.isEdge_comm.1 hxy, h1, h2⟩
      exact hs ▸ (Sym2.eq_swap ▸ (key _ _ _ hh).1)

omit [IsFareyAction G C] in
/-- A closed set of at most three labels is too small. -/
theorem HasEnoughEdges.false_of_forall_mem (hι : T.HasEnoughEdges) (hb : IsPunctureCusp G b)
    (horb : ∀ k : G, k • b ≠ u) (l₁ l₂ l₃ : Option ι)
    (h : ∀ i, some i = l₁ ∨ some i = l₂ ∨ some i = l₃) : False := by
  have := T.finite_index
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have h4 := hι b u hb horb
  have hsub : (Finset.univ.map Function.Embedding.some : Finset (Option ι)) ⊆ {l₁, l₂, l₃} := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    simpa using h i
  have := (Finset.card_le_card hsub).trans Finset.card_le_three
  rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  omega

end IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {T : IdealTriangulation G p cusp ι}

/-- The loop around an arc and a puncture is no boundary pair. -/
theorem TurnsOnce.isInnerPair_loop (h : TurnsOnce g b u)
    (hab : PairCompatible G s(b, u) s(b, u)) (horb : ∀ k : G, k • b ≠ u)
    (hι : T.HasEnoughEdges) : IsInnerPair s(u, g • u) := by
  by_contra hni
  have hs := h.isSimplePair_loop hab horb
  obtain ⟨U, -, hU, -⟩ := T.exists_reflTransGen_isEdge h.ne fun k => by
    simpa using hab k
  have hUι : U.HasEnoughEdges := hι
  have hl : U.IsEdge s(u, g • u) := by
    by_contra hn
    obtain ⟨t, -, hc⟩ := U.exists_crosses _ hs.1 (U.label_eq_none_of_not_isEdge hn)
    exact not_crosses_of_not_isInnerPair hni t hc
  have hgb : U.IsEdge s(g • u, b) := by
    have := (U.isEdge_smul_iff g).2 hU
    rwa [h.smul_eq, U.isEdge_comm] at this
  have hA : IdealTriangulation.IsCorner U.label b u (g • u) := ⟨h.sbtw, hU, hl, hgb⟩
  have egb : U.label s(g • u, b) = U.label s(b, u) := by
    rw [Sym2.eq_swap]
    conv_lhs => rw [← h.smul_eq, U.label_smul_mk]
  obtain ⟨L, rfl⟩ : ∃ L : Set (Option ι), L = {U.label s(b, u), U.label s(u, g • u)} := ⟨_, rfl⟩
  have hclosed : ∀ x v z, IdealTriangulation.IsCorner U.label x v z →
      U.label s(x, v) ∈ ({U.label s(b, u), U.label s(u, g • u)} : Set (Option ι)) →
      U.label s(v, z) ∈ ({U.label s(b, u), U.label s(u, g • u)} : Set (Option ι)) ∧
        U.label s(z, x) ∈ ({U.label s(b, u), U.label s(u, g • u)} : Set (Option ι)) := by
    intro x v z hc hmem
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc.2.1
    simp only [mem_insert_iff, mem_singleton_iff, hi] at hmem ⊢
    have hsides : ∀ k : G, ∀ r, IdealTriangulation.IsCorner U.label (k • x) (k • v) r →
        k • z = r := fun k r hr => IdealTriangulation.IsCorner.unique U.not_crosses
      ⟨(sbtw_smul_iff k).2 hc.1, (U.isEdge_smul_iff k).2 hc.2.1, (U.isEdge_smul_iff k).2 hc.2.2.1,
        (U.isEdge_smul_iff k).2 hc.2.2.2⟩ hr
    rcases hmem with hm | hm
    · obtain ⟨k, hk⟩ := U.exists_smul_eq s(x, v) _ _ hi hm.symm
      rw [Sym2.map_mk] at hk
      rcases Sym2.eq_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e3 := hsides k (g • u) (e1 ▸ e2 ▸ hA)
        rw [← U.label_smul_mk k v z, ← U.label_smul_mk k z x, e1, e2, e3, egb]
        simp
      · have e3 := hsides (g * k) u (by
          rw [mul_smul, mul_smul, e1, e2, h.smul_eq]
          exact ⟨sbtw_cyclic_right hA.1, hA.2.2.2, hA.2.1, hA.2.2.1⟩)
        rw [← U.label_smul_mk (g * k) v z, ← U.label_smul_mk (g * k) z x, e3, mul_smul, mul_smul,
          e1, e2, h.smul_eq]
        simp
    · obtain ⟨k, hk⟩ := U.exists_smul_eq s(x, v) _ _ hi hm.symm
      rw [Sym2.map_mk] at hk
      rcases Sym2.eq_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have e3 := hsides k b (by
          rw [e1, e2]
          exact ⟨sbtw_cyclic_left hA.1, hl, hgb, hU⟩)
        rw [← U.label_smul_mk k v z, ← U.label_smul_mk k z x, e1, e2, e3, egb]
        simp
      · refine absurd (fun a c e => ?_) hni
        have h1 := (sbtw_smul_iff k).2 (sbtw_cyclic_left hc.1)
        rw [e1, e2] at h1
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨k • z, h1⟩
        · exact ⟨b, sbtw_cyclic_right h.sbtw⟩
  refine hUι.false_of_forall_mem h.isPunctureCusp horb (U.label s(b, u)) (U.label s(u, g • u))
    (U.label s(u, g • u)) fun i => ?_
  have := U.label_mem_of_closed hA ⟨by simp, by simp, by simp [egb]⟩ hclosed i
  simp only [mem_insert_iff, mem_singleton_iff] at this
  tauto

/-- The loop around an arc and a puncture determines both. -/
theorem TurnsOnce.eq_of_loop_eq (h : TurnsOnce g b u)
    (hab : PairCompatible G s(b, u) s(b, u)) (horb : ∀ k : G, k • b ≠ u) {g' : G} {b' u' : C}
    (h' : TurnsOnce g' b' u') (hab' : PairCompatible G s(b', u') s(b', u'))
    (horb' : ∀ k : G, k • b' ≠ u') (he : s(u', g' • u') = s(u, g • u)) (hι : T.HasEnoughEdges) :
    b' = b ∧ u' = u := by
  rcases h.eq_or_sbtw_of_loop_eq hab horb h' hab' horb' he with h0 | ⟨rfl, hgu', hside⟩
  · exact h0
  exfalso
  -- a triangulation with two self-folded faces along the loop
  have hs : IsSimplePair G s(b, u) := ⟨by simp [h.ne], hab⟩
  have hs' : IsSimplePair G s(b', g • u) := ⟨by simp [h'.ne], hab'⟩
  have hsl := h.isSimplePair_loop hab horb
  have h1 : PairCompatible G s(b, u) s(u, g • u) :=
    (h.pairCompatible_loop_iff hab horb hs).2 (Or.inl ⟨1, by simp⟩)
  have h2 : PairCompatible G s(b', g • u) s(u, g • u) := by
    rw [← he]
    exact (h'.pairCompatible_loop_iff hab' horb' hs').2 (Or.inl ⟨1, by simp⟩)
  have h3 : PairCompatible G s(b', g • u) s(b, u) := by
    rcases (h.pairCompatible_loop_iff hab horb hs').1 h2 with ⟨k, hk⟩ | ⟨h3, -⟩
    · rw [← hk, pairCompatible_map_left]
      exact hab
    · exact h3
  classical
  obtain ⟨U, -, hU⟩ := T.exists_reflTransGen_forall_isEdge {s(b, u), s(b', g • u), s(u, g • u)}
    (fun s hs'' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs''
      rcases hs'' with rfl | rfl | rfl
      exacts [hs.1, hs'.1, hsl.1])
    fun s hs'' t ht'' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs'' ht''
      rcases hs'' with rfl | rfl | rfl <;> rcases ht'' with rfl | rfl | rfl
      exacts [hab, h3.symm, h1, h3, hab', h2, h1.symm, h2.symm, hsl.2]
  have hUι : U.HasEnoughEdges := hι
  have e₁ : U.IsEdge s(b, u) := hU _ (by simp)
  have e₂ : U.IsEdge s(b', g • u) := hU _ (by simp)
  have e₃ : U.IsEdge s(u, g • u) := hU _ (by simp)
  have l₁ : U.label s(g • u, b) = U.label s(b, u) := by
    rw [Sym2.eq_swap]
    conv_lhs => rw [← h.smul_eq, U.label_smul_mk]
  have l₂ : U.label s(u, b') = U.label s(b', g • u) := by
    rw [Sym2.eq_swap]
    conv_lhs => rw [← h'.smul_eq, ← hgu', U.label_smul_mk]
  have hA : IdealTriangulation.IsCorner U.label b u (g • u) :=
    ⟨h.sbtw, e₁, e₃, by rw [l₁]; exact e₁⟩
  have hB : IdealTriangulation.IsCorner U.label b' (g • u) u := by
    refine ⟨by have := h'.sbtw; rwa [hgu'] at this, e₂, U.isEdge_comm.1 e₃, ?_⟩
    rw [l₂]
    exact e₂
  set L : Set (Option ι) :=
    {U.label s(b, u), U.label s(b', g • u), U.label s(u, g • u)} with hLdef
  -- the faces along the three edges have all sides among them
  have hgood : ∀ x v r, IdealTriangulation.IsCorner U.label x v r →
      U.label s(v, r) ∈ L → U.label s(r, x) ∈ L → ∀ z, IdealTriangulation.IsCorner U.label x v z →
      U.label s(v, z) ∈ L ∧ U.label s(z, x) ∈ L := fun x v r hr ha hb z hz => by
    obtain rfl := IdealTriangulation.IsCorner.unique U.not_crosses hr hz
    exact ⟨ha, hb⟩
  have hrot : ∀ {x v r : C}, IdealTriangulation.IsCorner U.label x v r →
      IdealTriangulation.IsCorner U.label v r x := fun hr =>
    ⟨sbtw_cyclic_left hr.1, hr.2.2.1, hr.2.2.2, hr.2.1⟩
  have hsmul : ∀ (k : G) {x v r : C}, IdealTriangulation.IsCorner U.label x v r →
      IdealTriangulation.IsCorner U.label (k • x) (k • v) (k • r) := fun k _ _ _ hr =>
    ⟨(sbtw_smul_iff k).2 hr.1, (U.isEdge_smul_iff k).2 hr.2.1, (U.isEdge_smul_iff k).2 hr.2.2.1,
      (U.isEdge_smul_iff k).2 hr.2.2.2⟩
  have mA : U.label s(b, u) ∈ L ∧ U.label s(u, g • u) ∈ L ∧ U.label s(g • u, b) ∈ L := by
    simp [hLdef, l₁]
  have mB : U.label s(b', g • u) ∈ L ∧ U.label s(g • u, u) ∈ L ∧ U.label s(u, b') ∈ L := by
    simp [hLdef, l₂, Sym2.eq_swap (a := g • u) (b := u)]
  have hclosed : ∀ x v z, IdealTriangulation.IsCorner U.label x v z → U.label s(x, v) ∈ L →
      U.label s(v, z) ∈ L ∧ U.label s(z, x) ∈ L := by
    intro x v z hc hmem
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc.2.1
    simp only [hLdef, mem_insert_iff, mem_singleton_iff] at hmem
    have fin : ∀ k : G, U.label s(k • v, k • z) ∈ L ∧ U.label s(k • z, k • x) ∈ L →
        U.label s(v, z) ∈ L ∧ U.label s(z, x) ∈ L := fun k hk => by
      rwa [U.label_smul_mk, U.label_smul_mk] at hk
    rcases hmem with hm | hm | hm <;> (
      obtain ⟨k, hk⟩ := U.exists_smul_eq s(x, v) _ _ hi (hm.symm.trans hi)
      rw [Sym2.map_mk] at hk
      have hck := hsmul k hc
      rcases Sym2.eq_iff.1 hk with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
        refine fin k (?_) <;> rw [f1, f2] at hck ⊢)
    · exact hgood _ _ _ hA mA.2.1 mA.2.2 _ hck
    · -- behind `{b, u}` lies the translate of the face by the turn back
      have hr := hrot (hrot (hsmul g⁻¹ hA))
      rw [inv_smul_eq_iff.2 h.smul_eq.symm, inv_smul_smul] at hr
      refine hgood _ _ _ hr ?_ ?_ _ hck
      · rw [← U.label_smul_mk g, h.smul_eq, smul_inv_smul]
        exact mA.1
      · rw [← U.label_smul_mk g, smul_inv_smul]
        exact mA.2.1
    · exact hgood _ _ _ hB mB.2.1 mB.2.2 _ hck
    · have hr := hrot (hrot (hsmul g'⁻¹ hB))
      rw [inv_smul_eq_iff.2 h'.smul_eq.symm, inv_smul_eq_iff.2 hgu'.symm] at hr
      refine hgood _ _ _ hr ?_ ?_ _ hck
      · rw [← U.label_smul_mk g', h'.smul_eq, smul_inv_smul]
        exact mB.1
      · rw [← U.label_smul_mk g', smul_inv_smul, hgu']
        exact mB.2.1
    · exact hgood _ _ _ (hrot hA) mA.2.2 mA.1 _ hck
    · exact hgood _ _ _ (hrot hB) mB.2.2 mB.1 _ hck
  refine hUι.false_of_forall_mem h.isPunctureCusp horb (U.label s(b, u))
    (U.label s(b', g • u)) (U.label s(u, g • u)) fun i => ?_
  simpa [hLdef] using U.label_mem_of_closed hA mA hclosed i

end FareySet
