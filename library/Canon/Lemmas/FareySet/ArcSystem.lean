/-
The arc system of a Farey set.
-/
import Canon.Lemmas.FareySet.PunctureLoop
import Canon.Lemmas.MarkedSurface.ArcSystem.Connected

/-!
# The arcs of a Farey set as an arc system

The marked points are the orbits of cusps, the punctures those with nontrivial stabilisers, the
arcs the orbits of simple inner pairs, and the loop around the arc `{b, u}` and the puncture `b`
is the orbit of `{u, g u}` where `g` turns once around `b`.  They form an arc system with flips,
as soon as one triangulation has enough edges, so that tagged triangulations, their flips and
their matrices are governed by `MarkedSurface.ArcSystem`.

* `FareySet.CuspOrbit`, `ArcOrbit.ends`, `IsLoopAround`.
* `FareySet.IdealTriangulation.arcSystem`, `hasFlips_arcSystem`.
* `FareySet.IdealTriangulation.reflTransGen_isFlipStep`, `exists_isTriangulation_enclosing`.
-/

open Set Relation

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]

variable (C G) in
/-- The points under the cusps: the orbits of cusps. -/
def CuspOrbit : Type _ :=
  Quotient (MulAction.orbitRel G C)

/-- The point under a cusp. -/
def CuspOrbit.mk (c : C) : CuspOrbit C G :=
  Quotient.mk _ c

omit [CircularOrder C] in
/-- Two cusps have one orbit exactly when an element of the group moves one to the other. -/
theorem CuspOrbit.mk_eq_mk_iff {c d : C} :
    (CuspOrbit.mk c : CuspOrbit C G) = CuspOrbit.mk d ↔ ∃ k : G, k • d = c :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

/-- The end points of an arc. -/
def ArcOrbit.ends (a : ArcOrbit C G) : Set (CuspOrbit C G) :=
  {q | ∃ s, Quotient.mk _ s = a.1 ∧ ∃ c ∈ s, CuspOrbit.mk c = q}

/-- The ends of the orbit of a pair are the orbits of its two cusps. -/
theorem ArcOrbit.ends_mk {x y : C} {hi : IsInnerPair s(x, y)} {hs : IsSimplePair G s(x, y)} :
    (ArcOrbit.mk s(x, y) hi hs).ends = {CuspOrbit.mk x, CuspOrbit.mk y} := by
  ext q
  constructor
  · rintro ⟨t, ht, c, hc, rfl⟩
    obtain ⟨k, rfl⟩ := Quotient.exact ht.symm
    rw [Sym2.map_mk, Sym2.mem_iff] at hc
    rcases hc with rfl | rfl
    · exact Or.inl (CuspOrbit.mk_eq_mk_iff.2 ⟨k, rfl⟩)
    · exact Or.inr (CuspOrbit.mk_eq_mk_iff.2 ⟨k, rfl⟩)
  · rintro (rfl | rfl)
    · exact ⟨s(x, y), rfl, x, Sym2.mem_mk_left _ _, rfl⟩
    · exact ⟨s(x, y), rfl, y, Sym2.mem_mk_right _ _, rfl⟩

/-- The arc `l` is the loop closely wrapped around the arc `a` and its end point `q`. -/
def IsLoopAround (l a : ArcOrbit C G) (q : CuspOrbit C G) : Prop :=
  ∃ (b u : C) (g : G), CuspOrbit.mk b = q ∧ TurnsOnce g b u ∧ (∀ k : G, k • b ≠ u) ∧
    a.1 = Quotient.mk _ s(b, u) ∧ l.1 = Quotient.mk _ s(u, g • u)

omit [CircularOrder C] in
/-- A point is a puncture. -/
def CuspOrbit.IsPuncture (q : CuspOrbit C G) : Prop :=
  ∃ b, CuspOrbit.mk b = q ∧ IsPunctureCusp G b

variable [IsFareyAction G C]

omit [CircularOrder C] [IsFareyAction G C] in
/-- A cusp over a puncture is a puncture cusp. -/
theorem CuspOrbit.isPunctureCusp_of_isPuncture {b : C}
    (h : (CuspOrbit.mk b : CuspOrbit C G).IsPuncture) : IsPunctureCusp G b := by
  obtain ⟨c, hc, hp⟩ := h
  obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 hc.symm
  exact hk ▸ hp.smul k

/-- A simple pair from the class of an arc. -/
theorem ArcOrbit.isSimplePair_of_mk_eq {a : ArcOrbit C G} {s : Sym2 C}
    (h : Quotient.mk _ s = a.1) : IsInnerPair s ∧ IsSimplePair G s := by
  obtain ⟨t, hi, hs, rfl⟩ := a.exists_mk
  obtain ⟨k, rfl⟩ := Quotient.exact h.symm
  exact ⟨hi.map k, hs.map k⟩

/-- The data of a loop, moved to any representative of the enclosed arc. -/
theorem IsLoopAround.ends_eq {l a : ArcOrbit C G} {q : CuspOrbit C G} (h : IsLoopAround l a q) :
    q.IsPuncture ∧ ∃ p, p ≠ q ∧ a.ends = {p, q} ∧ l.ends = {p} := by
  obtain ⟨b, u, g, rfl, hg, horb, ha, hl⟩ := h
  obtain ⟨hia, hsa⟩ := ArcOrbit.isSimplePair_of_mk_eq ha.symm
  obtain ⟨hil, hsl⟩ := ArcOrbit.isSimplePair_of_mk_eq hl.symm
  obtain rfl : a = ArcOrbit.mk _ hia hsa := Subtype.ext ha
  obtain rfl : l = ArcOrbit.mk _ hil hsl := Subtype.ext hl
  refine ⟨⟨b, rfl, hg.isPunctureCusp⟩, CuspOrbit.mk u, fun e => ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e
    exact horb k hk
  · rw [ArcOrbit.ends_mk, Set.pair_comm]
  · rw [ArcOrbit.ends_mk, show (CuspOrbit.mk (g • u) : CuspOrbit C G) = CuspOrbit.mk u from
      CuspOrbit.mk_eq_mk_iff.2 ⟨g, rfl⟩, Set.pair_eq_singleton]

/-- There is one loop around an arc and one of its end points. -/
theorem IsLoopAround.unique {l l' a : ArcOrbit C G} {q : CuspOrbit C G} (h : IsLoopAround l a q)
    (h' : IsLoopAround l' a q) : l = l' := by
  obtain ⟨b, u, g, hq, hg, horb, ha, hl⟩ := h
  obtain ⟨b', u', g', hq', hg', horb', ha', hl'⟩ := h'
  obtain ⟨k, hk⟩ := Quotient.exact (ha.symm.trans ha')
  rw [Sym2.map_mk] at hk
  rcases Sym2.eq_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := (hg.conj k)
    rw [e1, e2] at this
    obtain rfl := this.unique hg'
    refine Subtype.ext (hl.trans ((Quotient.sound
      (show ∃ j : G, Sym2.map (fun c => j • c) s(u, g • u) = _ from ⟨k, ?_⟩)).trans hl'.symm))
    rw [Sym2.map_mk, ← e2, mul_smul, mul_smul, inv_smul_smul]
  · obtain ⟨j, hj⟩ := CuspOrbit.mk_eq_mk_iff.1 (hq.trans hq'.symm)
    exact absurd (show (k * j) • b' = u' by rw [mul_smul, hj, e1]) (horb' _)

namespace IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- The arc system of the Farey set of a surface with enough edges. -/
def arcSystem (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges) :
    MarkedSurface.ArcSystem (ArcOrbit C G) (CuspOrbit C G) where
  puncture := CuspOrbit.IsPuncture
  ends := ArcOrbit.ends
  Compatible := ArcOrbit.Compatible
  IsLoop := IsLoopAround
  compatible_refl := ArcOrbit.compatible_self
  compatible_symm h := h.symm
  exists_ends_eq a := by
    obtain ⟨s, hi, hs, rfl⟩ := a.exists_mk
    induction s using Sym2.ind with
    | _ x y => exact ⟨_, _, ArcOrbit.ends_mk⟩
  ends_of_isLoop h := h.ends_eq
  not_isLoop_of_isLoop h a' q' h' := by
    obtain ⟨-, p, hp, he, -⟩ := h.ends_eq
    obtain ⟨-, p', -, -, he'⟩ := h'.ends_eq
    rw [he] at he'
    have h1 : p = p' := (Set.ext_iff.1 he' p).1 (mem_insert _ _)
    have h2 := (Set.ext_iff.1 he' _).1 (mem_insert_of_mem _ rfl)
    exact hp (h1.trans h2.symm)
  isLoop_unique h h' := h.unique h'
  eq_of_isLoop := by
    intro l a a' q q' ⟨b, u, g, hq, hg, horb, ha, hl⟩ ⟨b', u', g', hq', hg', horb', ha', hl'⟩
    obtain ⟨k, hk⟩ := Quotient.exact (hl'.symm.trans hl)
    rw [Sym2.map_mk] at hk
    have hconj := hg'.conj k
    have hk' : s(k • u', (k * g' * k⁻¹) • k • u') = s(u, g • u) := by
      rw [← hk, mul_smul, mul_smul, inv_smul_smul]
    have hs : PairCompatible G s(k • b', k • u') s(k • b', k • u') := by
      have := (ArcOrbit.isSimplePair_of_mk_eq ha'.symm).2.map k
      rw [Sym2.map_mk] at this
      exact this.2
    obtain ⟨e1, e2⟩ := hg.eq_of_loop_eq (ArcOrbit.isSimplePair_of_mk_eq ha.symm).2.2 horb hconj hs
      (fun j e => horb' (k⁻¹ * j * k) (by rw [mul_smul, mul_smul, e, inv_smul_smul])) hk' hι
    refine ⟨Subtype.ext (ha.trans ((Quotient.sound
      (show ∃ j : G, Sym2.map (fun c => j • c) s(b, u) = _ from ⟨k⁻¹, ?_⟩)).trans ha'.symm)), ?_⟩
    · rw [Sym2.map_mk, ← e1, ← e2, inv_smul_smul, inv_smul_smul]
    · rw [← hq, ← hq', ← e1]
      exact CuspOrbit.mk_eq_mk_iff.2 ⟨k, rfl⟩
  exists_isLoop := by
    intro a q p hq hqa hpa hpq
    obtain ⟨t, ht, b, hb, rfl⟩ := hqa
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hb
    obtain ⟨hi, hs⟩ := ArcOrbit.isSimplePair_of_mk_eq ht
    obtain rfl : a = ArcOrbit.mk _ hi hs := Subtype.ext ht.symm
    have horb : ∀ k : G, k • b ≠ u := fun k hk => hpq (by
      have e : (CuspOrbit.mk u : CuspOrbit C G) = CuspOrbit.mk b :=
        CuspOrbit.mk_eq_mk_iff.2 ⟨k, hk⟩
      rw [ArcOrbit.ends_mk, e, Set.pair_eq_singleton] at hpa
      exact hpa)
    obtain ⟨U, -, hU, -⟩ := T.exists_reflTransGen_isEdge (x := b) (y := u)
      (by simpa using hs.1) fun k => by simpa using hs.2 k
    obtain ⟨g, hg⟩ := U.exists_turnsOnce hU (CuspOrbit.isPunctureCusp_of_isPuncture hq)
    exact ⟨ArcOrbit.mk _ (hg.isInnerPair_loop hs.2 horb hι) (hg.isSimplePair_loop hs.2 horb),
      b, u, g, rfl, hg, horb, rfl, rfl⟩
  compatible_of_isLoop := by
    intro l a q ⟨b, u, g, _, hg, horb, ha, hl⟩
    obtain ⟨hia, hsa⟩ := ArcOrbit.isSimplePair_of_mk_eq ha.symm
    obtain ⟨hil, hsl⟩ := ArcOrbit.isSimplePair_of_mk_eq hl.symm
    obtain rfl : a = ArcOrbit.mk _ hia hsa := Subtype.ext ha
    obtain rfl : l = ArcOrbit.mk _ hil hsl := Subtype.ext hl
    exact (ArcOrbit.compatible_mk_iff.2
      ((hg.pairCompatible_loop_iff hsa.2 horb hsa).2 (Or.inl ⟨1, by simp⟩))).symm
  compatible_loop_iff := by
    intro l a q c ⟨b, u, g, hq, hg, horb, ha, hl⟩ hca
    obtain ⟨hia, hsa⟩ := ArcOrbit.isSimplePair_of_mk_eq ha.symm
    obtain ⟨hil, hsl⟩ := ArcOrbit.isSimplePair_of_mk_eq hl.symm
    obtain rfl : a = ArcOrbit.mk _ hia hsa := Subtype.ext ha
    obtain rfl : l = ArcOrbit.mk _ hil hsl := Subtype.ext hl
    obtain ⟨t, hi, hs, rfl⟩ := c.exists_mk
    induction t using Sym2.ind with
    | _ x y =>
      rw [ArcOrbit.compatible_mk_iff, ArcOrbit.compatible_mk_iff,
        hg.pairCompatible_loop_iff hsa.2 horb hs, ArcOrbit.ends_mk, ← hq]
      have hne : ¬ ∃ k : G, Sym2.map (fun c => k • c) s(b, u) = s(x, y) := fun ⟨k, hk⟩ =>
        hca (ArcOrbit.mk_eq_mk_iff.2 ⟨k⁻¹, by rw [← hk, map_smul_map_smul]; simp⟩)
      rw [or_iff_right hne]
      refine and_congr_right fun _ => ?_
      simp only [mem_insert_iff, mem_singleton_iff, CuspOrbit.mk_eq_mk_iff, not_or, not_exists]
      exact ⟨fun h => ⟨fun k e => (h k⁻¹).1 (inv_smul_eq_iff.2 e.symm),
        fun k e => (h k⁻¹).2 (inv_smul_eq_iff.2 e.symm)⟩,
        fun h k => ⟨fun e => h.1 k⁻¹ (inv_smul_eq_iff.2 e.symm),
          fun e => h.2 k⁻¹ (inv_smul_eq_iff.2 e.symm)⟩⟩

variable (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

/-- The arcs of a triangulation form a triangulation of the arc system. -/
theorem isTriangulation_arcs (U : IdealTriangulation G p cusp ι) :
    (T.arcSystem hι).IsTriangulation U.arcs :=
  U.maximal_arcs

/-- Triangulations of the arc system are the arcs of triangulations reached by flips. -/
theorem exists_arcs_eq {X : Set (ArcOrbit C G)} (hX : (T.arcSystem hι).IsTriangulation X) :
    ∃ U, ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U ∧
      U.arcs = X :=
  T.exists_arcs_eq_of_maximal hX.1 hX.2

omit [IsFareyAction G C] in
/-- A diagonal exchange replaces one arc. -/
theorem IsFlip.arcs_eq {U U' : IdealTriangulation G p cusp ι} {k : ι} (hf : U.IsFlip U' k)
    {s s' : Sym2 C} (hs : U.label s = some k) (hs' : U'.label s' = some k)
    {hi : IsInnerPair s} {hss : IsSimplePair G s} {hi' : IsInnerPair s'}
    {hss' : IsSimplePair G s'} :
    U'.arcs = insert (ArcOrbit.mk s' hi' hss') (U.arcs \ {ArcOrbit.mk s hi hss}) ∧
      ArcOrbit.mk s' hi' hss' ∉ U.arcs := by
  have hnot : ¬ U.IsEdge s' := fun he => by
    obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 he
    by_cases hjk : j = k
    · subst hjk
      refine hf.1 (ext_label_iff fun t l => ?_)
      by_cases hl : l = j
      · subst hl
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · obtain ⟨g, rfl⟩ := U.exists_smul_eq _ _ _ hj ht
          rw [U'.label_smul, hs']
        · obtain ⟨g, rfl⟩ := U'.exists_smul_eq _ _ _ hs' ht
          rw [U.label_smul, hj]
      · exact hf.2 t l hl
    · exact hjk (Option.some_injective _ (((hf.2 _ _ hjk).1 hj).symm.trans hs'))
  refine ⟨?_, fun h => hnot (U.mk_mem_arcs_iff.1 h)⟩
  ext a
  obtain ⟨t, hti, hts, rfl⟩ := a.exists_mk
  rw [mk_mem_arcs_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff, mk_mem_arcs_iff,
    ArcOrbit.mk_eq_mk_iff, ArcOrbit.mk_eq_mk_iff]
  constructor
  · intro he
    obtain ⟨j, hj⟩ := U'.isEdge_iff_exists.1 he
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨g, hg⟩ := U'.exists_smul_eq _ _ _ hj hs'
      exact Or.inl ⟨g, hg⟩
    · have := (hf.2 _ _ hjk).2 hj
      refine Or.inr ⟨U.isEdge_of_label_eq_some this, fun ⟨g, hg⟩ => hjk ?_⟩
      rw [← hg, U.label_smul] at hs
      exact Option.some_injective _ (this.symm.trans hs)
  · rintro (⟨g, hg⟩ | ⟨he, hne⟩)
    · rw [← U'.isEdge_map_smul_iff g, hg]
      exact U'.isEdge_of_label_eq_some hs'
    · obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 he
      by_cases hjk : j = k
      · subst hjk
        exact absurd (U.exists_smul_eq _ _ _ hj hs) hne
      · exact U'.isEdge_of_label_eq_some ((hf.2 _ _ hjk).1 hj)

/-- An edge over an arc enclosed by no loop of the triangulation can be exchanged. -/
theorem exists_isFlip_of_not_enclosed (U : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)
    {s : Sym2 C} {hi : IsInnerPair s} {hs : IsSimplePair G s} {k : ι} (hk : U.label s = some k)
    (hin : ∀ l ∈ U.arcs, ∀ q, ¬ IsLoopAround l (ArcOrbit.mk s hi hs) q) :
    ∃ U', U.IsFlip U' k := by
  refine U.exists_isFlip_of_isInnerEdge ((U.isInnerPair_iff hk).1 hi) ?_
  have hempty : U.cornerSet k k = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨v, y, z⟩ ⟨h1, h2, h3, h4⟩
    have hc : IsCorner U.label v y z := ⟨h1, U.isEdge_of_label_eq_some h2, h4, by
      rw [Sym2.eq_swap]
      exact U.isEdge_of_label_eq_some h3⟩
    obtain ⟨g, hg, hgy, horb⟩ := exists_turnsOnce_of_corner hc (h2.trans h3.symm)
    obtain ⟨j, hj⟩ := U.exists_smul_eq _ _ _ hk h2
    have hsv : IsSimplePair G s(v, y) := hj ▸ hs.map j
    have hl : U.IsEdge s(y, g • y) := hgy ▸ h4
    refine hin (ArcOrbit.mk _ (hg.isInnerPair_loop hsv.2 horb hι) (U.isSimplePair_of_isEdge hl))
      (U.mk_mem_arcs_iff.2 hl) _ ⟨v, y, g, rfl, hg, horb, ?_, rfl⟩
    exact Quotient.sound ⟨j, hj⟩
  unfold cornerCount
  rw [hempty, Set.image_empty, Set.ncard_empty]

/-- An arc enclosed by no loop of the triangulation has two different faces on its sides and can
be flipped in one way. -/
theorem existsUnique_flip_arcs (U : IdealTriangulation G p cusp ι) {x : ArcOrbit C G}
    (hx : x ∈ U.arcs) (hin : ∀ l ∈ U.arcs, ∀ q, ¬ IsLoopAround l x q) :
    ∃! x', x' ≠ x ∧ (T.arcSystem hι).IsTriangulation (insert x' (U.arcs \ {x})) := by
  obtain ⟨s, hi, hs, rfl⟩ := x.exists_mk
  obtain ⟨k, hk⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 hx)
  obtain ⟨U', hf⟩ := T.exists_isFlip_of_not_enclosed U hι hk hin
  obtain ⟨s', hs'⟩ := U'.exists_label_eq k
  have hi' : IsInnerPair s' := (U'.isInnerPair_iff hs').2 (isInnerEdge_of_isFlip hf.symm)
  have hss' := U'.isSimplePair_of_isEdge (U'.isEdge_of_label_eq_some hs')
  obtain ⟨hU', hnot⟩ := hf.arcs_eq hk hs' (hi := hi) (hss := hs) (hi' := hi') (hss' := hss')
  refine ⟨ArcOrbit.mk s' hi' hss',
    ⟨fun e => hnot (e ▸ hx), hU' ▸ T.isTriangulation_arcs hι U'⟩, ?_⟩
  rintro x'' ⟨hne, htri⟩
  by_contra hne'
  have hcomp : ∀ d ∈ U.arcs, d ≠ ArcOrbit.mk s hi hs → ArcOrbit.Compatible x'' d :=
    fun d hd hd' => htri.compatible (mem_insert _ _) (mem_insert_of_mem _ ⟨hd, hd'⟩)
  -- otherwise it would be compatible with the flipped triangulation too
  have hxnot : x'' ∉ U.arcs := fun h => by
    have hk' : ArcOrbit.mk s hi hs ∈ insert x'' (U.arcs \ {ArcOrbit.mk s hi hs}) :=
      htri.2 _ fun c hc => by
        have hc' : c ∈ U.arcs := hc.elim (fun e => e ▸ h) (fun e => e.1)
        by_cases e : ArcOrbit.mk s hi hs = c
        · exact e ▸ ArcOrbit.compatible_self _
        · exact U.maximal_arcs.1 hx hc' e
    exact hk'.elim (fun e => hne e.symm) fun e => e.2 rfl
  obtain ⟨t, hti, hts, rfl⟩ := x''.exists_mk
  induction t using Sym2.ind with
  | _ a c =>
    rw [mk_mem_arcs_iff] at hxnot
    -- edges other than the lifts of the flipped one are not crossed
    have hfree : ∀ e, U.IsEdge e → Crosses s(a, c) e → U.label e = some k := fun e he hc => by
      by_contra hek
      have hei : IsInnerPair e := by
        by_contra hei
        exact not_crosses_of_not_isInnerPair hei _ hc.symm
      refine (ArcOrbit.compatible_mk_iff.1
        (hcomp (ArcOrbit.mk e hei (U.isSimplePair_of_isEdge he)) (U.mk_mem_arcs_iff.2 he) ?_) 1)
        (by simpa using hc)
      rw [ne_eq, ArcOrbit.mk_eq_mk_iff]
      rintro ⟨j, hj⟩
      rw [← hj, U.label_smul] at hk
      exact hek hk
    obtain ⟨u, v, hft⟩ := U.exists_isFirstTriangle (by simpa using hts.1) hxnot
    have hkuv := hfree _ hft.2.2.1 hft.crosses
    obtain ⟨w, hq, hw⟩ := hft.exists_isLiftedSquare
    obtain ⟨-, hc2, hc3, -⟩ := hf.label_side_ne hq hkuv
    rcases hw with hw | hw | hw
    · refine hc2 (hfree _ hq.2.2.2.1 ?_)
      rw [crosses_iff]
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot u
      have := hbot v
      have := hbot w
      have := hbot c
      have := hft.1
      have := hft.2.1
      have := hq.1
      simp only [hL] at *
      grind
    · subst hw
      have hl := hf.label_diagonal hq hkuv
      obtain ⟨j, hj⟩ := U'.exists_smul_eq _ _ _ hl hs'
      exact hne' (ArcOrbit.mk_eq_mk_iff.2 ⟨j, hj⟩)
    · refine hc3 (hfree _ hq.2.2.2.2.1 ?_)
      rw [crosses_iff]
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot u
      have := hbot v
      have := hbot w
      have := hbot c
      have := hft.1
      have := hft.2.1
      have := hq.2.1
      simp only [hL] at *
      grind

/-- The Farey arc system has flips, ends at every puncture and no lonely loop. -/
theorem hasFlips_arcSystem : (T.arcSystem hι).HasFlips := by
  refine ⟨fun {X} hX x hx hin => ?_, fun {X} hX {q a} hq hqa => ?_,
    fun {X} hX x hx {q} hq hxq => ?_⟩
  · obtain ⟨U, -, rfl⟩ := T.exists_arcs_eq hι hX
    exact T.existsUnique_flip_arcs hι U hx hin
  · obtain ⟨U, -, rfl⟩ := T.exists_arcs_eq hι hX
    obtain ⟨t, ht, b, hb, rfl⟩ := hqa
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hb
    obtain ⟨-, hts⟩ := ArcOrbit.isSimplePair_of_mk_eq ht
    have hbu : b ≠ u := by simpa using hts.1
    obtain ⟨w, hw⟩ : ∃ w, U.IsEdge s(b, w) := by
      by_cases he : U.IsEdge s(b, u)
      · exact ⟨u, he⟩
      · obtain ⟨w, w', hft⟩ := U.exists_isFirstTriangle hbu he
        exact ⟨w, hft.2.2.2.1⟩
    refine ⟨ArcOrbit.mk s(b, w) ((CuspOrbit.isPunctureCusp_of_isPuncture hq).isInnerPair hw.ne)
      (U.isSimplePair_of_isEdge hw), U.mk_mem_arcs_iff.2 hw, ?_⟩
    show _ ∈ ArcOrbit.ends _
    rw [ArcOrbit.ends_mk]
    exact Or.inl rfl
  · obtain ⟨U, -, rfl⟩ := T.exists_arcs_eq hι hX
    obtain ⟨t, hti, hts, rfl⟩ := x.exists_mk
    induction t using Sym2.ind with
    | _ b w =>
      have he : U.IsEdge s(b, w) := U.mk_mem_arcs_iff.1 hx
      change ArcOrbit.ends _ = _ at hxq
      rw [ArcOrbit.ends_mk] at hxq
      have hb : CuspOrbit.mk b = q := (Set.ext_iff.1 hxq _).1 (mem_insert _ _)
      have hw : CuspOrbit.mk w = q := (Set.ext_iff.1 hxq _).1 (mem_insert_of_mem _ rfl)
      have hpb := CuspOrbit.isPunctureCusp_of_isPuncture (hb ▸ hq)
      obtain ⟨c, hc⟩ := hpb.isInnerPair he.ne w b Sym2.eq_swap
      obtain ⟨z, hz, hz1, hz2⟩ := U.exists_face (U.isEdge_comm.1 he) hc
      have hcor : IsCorner U.label b w z := ⟨sbtw_cyclic_right hz, he, hz1, hz2⟩
      have hzb : U.IsEdge s(b, z) := U.isEdge_comm.1 hz2
      refine ⟨ArcOrbit.mk s(b, z) (hpb.isInnerPair hzb.ne) (U.isSimplePair_of_isEdge hzb),
        U.mk_mem_arcs_iff.2 hzb, fun e => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := ArcOrbit.mk_eq_mk_iff.1 e
        obtain ⟨g, -, -, horb⟩ := exists_turnsOnce_of_corner hcor (by rw [← hj, U.label_smul])
        obtain ⟨j', hj'⟩ := CuspOrbit.mk_eq_mk_iff.1 (hb.trans hw.symm)
        exact horb j'⁻¹ (inv_smul_eq_iff.2 hj'.symm)
      · show _ ∈ ArcOrbit.ends _
        rw [ArcOrbit.ends_mk]
        exact Or.inl hb.symm

/-- Flips connect all triangulations of the arc system. -/
theorem reflTransGen_isFlipStep {X Y : Set (ArcOrbit C G)}
    (hX : (T.arcSystem hι).IsTriangulation X) (hY : (T.arcSystem hι).IsTriangulation Y) :
    ReflTransGen (T.arcSystem hι).IsFlipStep X Y := by
  obtain ⟨U, -, rfl⟩ := T.exists_arcs_eq hι hX
  obtain ⟨V, hV, rfl⟩ := U.exists_arcs_eq_of_maximal hY.1 hY.2
  refine hV.lift IdealTriangulation.arcs fun W W' ⟨k, hf⟩ => ?_
  obtain ⟨s, hs⟩ := W.exists_label_eq k
  obtain ⟨s', hs'⟩ := W'.exists_label_eq k
  obtain ⟨he, hnot⟩ := hf.arcs_eq hs hs' (hi := (W.isInnerPair_iff hs).2 (isInnerEdge_of_isFlip hf))
    (hss := W.isSimplePair_of_isEdge (W.isEdge_of_label_eq_some hs))
    (hi' := (W'.isInnerPair_iff hs').2 (isInnerEdge_of_isFlip hf.symm))
    (hss' := W'.isSimplePair_of_isEdge (W'.isEdge_of_label_eq_some hs'))
  exact ⟨T.isTriangulation_arcs hι W, T.isTriangulation_arcs hι W', _,
    W.mk_mem_arcs_iff.2 (W.isEdge_of_label_eq_some hs), _, hnot, he⟩

/-- An arc from a puncture to another point is enclosed by a loop of some triangulation. -/
theorem exists_isTriangulation_enclosing {a : ArcOrbit C G} {q p' : CuspOrbit C G}
    (hq : q.IsPuncture) (hqa : q ∈ a.ends) (hp : p' ∈ a.ends) (hne : p' ≠ q) :
    ∃ X, (T.arcSystem hι).IsTriangulation X ∧ ∃ l ∈ X, IsLoopAround l a q := by
  obtain ⟨l, hl⟩ := (T.arcSystem hι).exists_isLoop hq hqa hp hne
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {a, l}) (by
    intro x hx y hy hxy
    have h := (T.arcSystem hι).compatible_of_isLoop hl
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [absurd rfl hxy, (T.arcSystem hι).compatible_symm h, h, absurd rfl hxy])
  exact ⟨U.arcs, T.isTriangulation_arcs hι U, l, hU (by simp), hl⟩

end IdealTriangulation

end FareySet
