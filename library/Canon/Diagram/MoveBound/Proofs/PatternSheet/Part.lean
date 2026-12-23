/-
The paths that a pattern leaves in a part of the two-skeleton.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count

/-!
# Paths of a pattern in a part of the two-skeleton

In a set of triangles of which at most two meet at each point of a pattern, the arcs form paths and
circles.  A path ends at two points that lie in one triangle of the set only, so these ends come in
pairs, and each path is a chain with its two ends as boundary.

## Main definitions

* `LowDimensionalTopology.PatternPart`: a set of triangles with at most two at each point.
* `LowDimensionalTopology.PatternPart.IsEnd`, `endMate`, `path`, `pathChain`.

## Main results

* `LowDimensionalTopology.PatternPart.eq_endMate_of_rel`: a path has no third end.
* `LowDimensionalTopology.PatternPart.boundary_pathChain`: the boundary of a path.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern Equiv NormalSurfaces.Knottedness
  StateCircles

namespace LowDimensionalTopology

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- A set of triangles of which at most two meet at each point of a pattern. -/
structure PatternPart (P : K.Pattern) where
  /-- The triangles. -/
  tris : Finset (Finset V)
  subset_triangles : tris ⊆ K.triangles
  card_le_two : ∀ x ∈ P.pts, (tris.filter (x.1 ⊆ ·)).card ≤ 2

namespace PatternPart

variable {P : K.Pattern} (T : PatternPart P)

/-- The incidences in the part. -/
abbrev Inc : Type _ := {q : Finset V × (Finset V × ℤ) // q ∈ P.incidences ∧ q.1 ∈ T.tris}

/-- Two incidences in the part at one point are those of the only two triangles there. -/
theorem eq_of_three {x : Finset V × ℤ} (hx : x ∈ P.pts) {F G H : Finset V}
    (hF : F ∈ T.tris ∧ x.1 ⊆ F) (hG : G ∈ T.tris ∧ x.1 ⊆ G) (hH : H ∈ T.tris ∧ x.1 ⊆ H)
    (hFG : F ≠ G) (hHF : H ≠ F) : H = G := by
  by_contra hHG
  have h := (Finset.card_le_card (show ({F, G, H} : Finset (Finset V)) ⊆
    T.tris.filter (x.1 ⊆ ·) by simp [Finset.insert_subset_iff, hF, hG, hH])).trans
      (T.card_le_two x hx)
  rw [Finset.card_insert_of_notMem (by simp [hFG, hHF.symm]),
    Finset.card_pair (Ne.symm hHG)] at h
  omega

/-- The other end of the arc. -/
def arc : Perm T.Inc :=
  Function.Involutive.toPerm (fun q => ⟨(q.1.1, P.partner q.1.1 q.1.2),
      mem_incidences.2 (mem_incidences.1 q.2.1).partner, q.2.2⟩)
    fun q => Subtype.ext (Prod.ext rfl (mem_incidences.1 q.2.1).partner_partner)

open Classical in
/-- The other triangle of the part at the point, if there is one. -/
noncomputable def turn : Perm T.Inc :=
  Function.Involutive.toPerm (fun q =>
      if h : ∃ G ∈ T.tris, q.1.2.1 ⊆ G ∧ G ≠ q.1.1 then
        ⟨(h.choose, q.1.2), mem_incidences.2 ⟨T.subset_triangles h.choose_spec.1,
          (mem_incidences.1 q.2.1).2.1, h.choose_spec.2.1⟩, h.choose_spec.1⟩
      else q) fun q => by
    obtain ⟨⟨F, x⟩, hq, hF⟩ := q
    obtain ⟨-, hx, hxF⟩ := mem_incidences.1 hq
    dsimp only
    by_cases h : ∃ G ∈ T.tris, x.1 ⊆ G ∧ G ≠ F
    · have h' : ∃ G ∈ T.tris, x.1 ⊆ G ∧ G ≠ h.choose := ⟨F, hF, hxF, h.choose_spec.2.2.symm⟩
      rw [dif_pos h, dif_pos h']
      exact Subtype.ext (Prod.ext (T.eq_of_three hx ⟨h.choose_spec.1, h.choose_spec.2.1⟩
        ⟨hF, hxF⟩ ⟨h'.choose_spec.1, h'.choose_spec.2.1⟩ h.choose_spec.2.2 h'.choose_spec.2.2) rfl)
    · rw [dif_neg h, dif_neg h]

instance : Finite T.Inc :=
  Finite.of_injective (fun q => (⟨q.1, q.2.1⟩ : P.incidences)) fun _ _ h =>
    Subtype.ext (congrArg (fun r : P.incidences => r.1) h)

/-- An arc goes back along itself. -/
theorem arc_arc (q : T.Inc) : T.arc (T.arc q) = q := T.arc.left_inv q

/-- An arc has two different ends. -/
theorem arc_ne (q : T.Inc) : T.arc q ≠ q := fun e =>
  (mem_incidences.1 q.2.1).partner_ne (congrArg (fun r : T.Inc => r.1.2) e)

/-- Turning twice gives back the triangle. -/
theorem turn_turn (q : T.Inc) : T.turn (T.turn q) = q := T.turn.left_inv q

/-- Turning keeps the point. -/
theorem turn_snd (q : T.Inc) : (T.turn q).1.2 = q.1.2 := by
  classical
  show (dite _ _ _ : T.Inc).1.2 = _
  split <;> rfl

/-- A point at which only one triangle of the part is met. -/
def IsEnd (x : Finset V × ℤ) : Prop :=
  x ∈ P.pts ∧ (T.tris.filter (x.1 ⊆ ·)).card = 1

/-- Turning does nothing exactly at ends. -/
theorem turn_eq_self_iff (q : T.Inc) : T.turn q = q ↔ T.IsEnd q.1.2 := by
  classical
  obtain ⟨⟨F, x⟩, hq, hF⟩ := q
  obtain ⟨-, hx, hxF⟩ := mem_incidences.1 hq
  have hmem : F ∈ T.tris.filter (x.1 ⊆ ·) := Finset.mem_filter.2 ⟨hF, hxF⟩
  show dite _ _ _ = (⟨(F, x), hq, hF⟩ : T.Inc) ↔ _
  split
  next h =>
    refine iff_of_false (fun e => h.choose_spec.2.2 ?_) fun he => h.choose_spec.2.2 ?_
    · exact congrArg (fun r : T.Inc => r.1.1) e
    · exact Finset.card_le_one.1 he.2.le _
        (Finset.mem_filter.2 ⟨h.choose_spec.1, h.choose_spec.2.1⟩) _ hmem
  next h =>
    refine iff_of_true rfl ⟨hx, Finset.card_eq_one.2 ⟨F, Finset.ext fun G => ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hG => by_contra fun hne => h ⟨G, hG.1, hG.2, hne⟩, fun e => e ▸ ⟨hF, hxF⟩⟩

variable {T}

/-- An end is met in some triangle of the part. -/
theorem IsEnd.exists_inc {x : Finset V × ℤ} (h : T.IsEnd x) : ∃ q : T.Inc, q.1.2 = x := by
  obtain ⟨F, hF⟩ := Finset.card_eq_one.1 h.2
  obtain ⟨hFT, hxF⟩ := Finset.mem_filter.1 (hF.symm ▸ Finset.mem_singleton_self F)
  exact ⟨⟨(F, x), mem_incidences.2 ⟨T.subset_triangles hFT, h.1, hxF⟩, hFT⟩, rfl⟩

/-- The incidence at an end. -/
noncomputable def IsEnd.inc {x : Finset V × ℤ} (h : T.IsEnd x) : T.Inc :=
  h.exists_inc.choose

/-- The incidence at an end is at the end. -/
theorem IsEnd.inc_snd {x : Finset V × ℤ} (h : T.IsEnd x) : h.inc.1.2 = x :=
  h.exists_inc.choose_spec

/-- An end is met once. -/
theorem IsEnd.eq_inc {x : Finset V × ℤ} (h : T.IsEnd x) {q : T.Inc} (hq : q.1.2 = x) :
    q = h.inc := by
  have mem : ∀ r : T.Inc, r.1.2 = x → r.1.1 ∈ T.tris.filter (x.1 ⊆ ·) := fun r hr =>
    Finset.mem_filter.2 ⟨r.2.2, hr ▸ (mem_incidences.1 r.2.1).2.2⟩
  exact Subtype.ext (Prod.ext
    (Finset.card_le_one.1 h.2.le _ (mem q hq) _ (mem _ h.inc_snd)) (hq.trans h.inc_snd.symm))

/-- The triangle at an end does not depend on how part and end are given. -/
theorem IsEnd.inc_congr {T' : PatternPart P} {x y : Finset V × ℤ} (h : T.IsEnd x)
    (h' : T'.IsEnd y) (hT : T' = T) (hxy : y = x) : h'.inc.1 = h.inc.1 := by
  subst hT hxy
  rfl

/-- The incidence at an end does not turn. -/
theorem IsEnd.turn_inc {x : Finset V × ℤ} (h : T.IsEnd x) : T.turn h.inc = h.inc :=
  (T.turn_eq_self_iff _).2 (by rwa [h.inc_snd])

variable (T)

open Classical in
/-- The other end of the path from an end. -/
noncomputable def endMate (x : Finset V × ℤ) : Finset V × ℤ :=
  if h : T.IsEnd x then
    (existsUnique_other_fixed T.arc_arc T.arc_ne T.turn_turn h.turn_inc).exists.choose.1.2
  else x

variable {T} {x y : Finset V × ℤ}

/-- The other end is one on the same path. -/
theorem IsEnd.exists_endMate (h : T.IsEnd x) :
    T.IsEnd (T.endMate x) ∧ T.endMate x ≠ x ∧
      ∃ q : T.Inc, q.1.2 = T.endMate x ∧ circleSetoid T.arc T.turn h.inc q := by
  have hs := (existsUnique_other_fixed T.arc_arc T.arc_ne T.turn_turn h.turn_inc).exists.choose_spec
  obtain ⟨hne, hfix, hrel⟩ := hs
  have he := (T.turn_eq_self_iff _).1 hfix
  rw [endMate, dif_pos h]
  exact ⟨he, fun e => hne (h.eq_inc e), _, rfl, hrel⟩

/-- The other end is an end. -/
theorem IsEnd.endMate (h : T.IsEnd x) : T.IsEnd (T.endMate x) := h.exists_endMate.1

/-- A path has two different ends. -/
theorem IsEnd.endMate_ne (h : T.IsEnd x) : T.endMate x ≠ x := h.exists_endMate.2.1

/-- The incidences at the two ends are on one path. -/
theorem IsEnd.rel_endMate (h : T.IsEnd x) :
    circleSetoid T.arc T.turn h.inc h.endMate.inc := by
  obtain ⟨q, hq, hrel⟩ := h.exists_endMate.2.2
  rwa [← h.endMate.eq_inc hq]

/-- A path has no third end. -/
theorem eq_endMate_of_rel (h : T.IsEnd x) (hy : T.IsEnd y)
    (hrel : circleSetoid T.arc T.turn h.inc hy.inc) : y = x ∨ y = T.endMate x := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨z, -, huniq⟩ := existsUnique_other_fixed T.arc_arc T.arc_ne T.turn_turn h.turn_inc
  have key : ∀ w (hw : T.IsEnd w), w ≠ x → circleSetoid T.arc T.turn h.inc hw.inc → hw.inc = z :=
    fun w hw hwx hr => huniq _ ⟨fun e => hwx (by rw [← hw.inc_snd, e, h.inc_snd]), hw.turn_inc, hr⟩
  rw [← hy.inc_snd, key y hy hne hrel, ← key _ h.endMate h.endMate_ne h.rel_endMate,
    h.endMate.inc_snd]

/-- The other end of the other end is the first. -/
theorem IsEnd.endMate_endMate (h : T.IsEnd x) : T.endMate (T.endMate x) = x := by
  rcases eq_endMate_of_rel h.endMate h (Setoid.symm' _ h.rel_endMate) with e | e
  · exact absurd e.symm h.endMate_ne
  · exact e.symm

/-- An end on the path of another end is one of its two ends. -/
theorem IsEnd.eq_or_eq (h : T.IsEnd x) (hy : T.IsEnd y) {q : T.Inc} (hq : q.1.2 = y)
    (hrel : circleSetoid T.arc T.turn h.inc q) : y = x ∨ y = T.endMate x :=
  eq_endMate_of_rel h hy (by rwa [← hy.eq_inc hq])

open Classical in
/-- The chain of the path from an end. -/
noncomputable def pathChain (T : PatternPart P) (x : Finset V × ℤ) :
    Finset V → Finset V × ℤ → ZMod 2 :=
  fun F y => if ∃ (h : T.IsEnd x) (hq : (F, y) ∈ P.incidences ∧ F ∈ T.tris),
    circleSetoid T.arc T.turn h.inc ⟨(F, y), hq⟩ then 1 else 0

/-- A value of the chain of a path. -/
theorem pathChain_eq_one_iff {F : Finset V} :
    T.pathChain x F y = 1 ↔ ∃ (h : T.IsEnd x) (hq : (F, y) ∈ P.incidences ∧ F ∈ T.tris),
      circleSetoid T.arc T.turn h.inc ⟨(F, y), hq⟩ := by
  classical
  rw [pathChain]
  split <;> simp [*]

/-- The chain of a path lives in the part. -/
theorem pathChain_eq_zero {F : Finset V} (hF : F ∉ T.tris) : T.pathChain x F y = 0 := by
  classical
  exact if_neg fun ⟨_, hq, _⟩ => hF hq.2

/-- The chain of a path is a chain. -/
theorem pathChain_mem_chains (T : PatternPart P) (x : Finset V × ℤ) :
    T.pathChain x ∈ P.chains := by
  classical
  refine ⟨fun F y h => if_neg fun ⟨_, hq, _⟩ => h (mem_incidences.1 hq.1), fun F y hi => ?_⟩
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨h, hq, hrel⟩
  · refine ⟨h, ⟨mem_incidences.2 hi, hq.2⟩, Setoid.trans' _ hrel ?_⟩
    have e : T.arc ⟨(F, y), mem_incidences.2 hi, hq.2⟩ = ⟨(F, P.partner F y), hq⟩ :=
      Subtype.ext rfl
    exact Setoid.symm' _ (e ▸ circleSetoid_left T.arc T.turn _)
  · refine ⟨h, ⟨mem_incidences.2 hi.partner, hq.2⟩, Setoid.trans' _ hrel ?_⟩
    have e : T.arc ⟨(F, y), hq⟩ = ⟨(F, P.partner F y), mem_incidences.2 hi.partner, hq.2⟩ :=
      Subtype.ext rfl
    exact e ▸ circleSetoid_left T.arc T.turn _

/-- **The boundary of a path is its two ends.** -/
theorem IsEnd.boundary_pathChain (h : T.IsEnd x) :
    boundary (K := K) (T.pathChain x) = Pi.single x 1 + Pi.single (T.endMate x) 1 := by
  classical
  funext y
  show ∑ F ∈ K.trianglesAt y.1, T.pathChain x F y = _
  set S := (K.trianglesAt y.1).filter fun F => T.pathChain x F y = 1 with hS
  have hsum : ∑ F ∈ K.trianglesAt y.1, T.pathChain x F y = (S.card : ZMod 2) := by
    rw [hS, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hv : T.pathChain x F y = 1
    · rw [if_pos hv, hv]
    · rw [if_neg hv]
      exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hv
  rw [hsum]
  have hmem : ∀ {F}, F ∈ S ↔ ∃ hq : (F, y) ∈ P.incidences ∧ F ∈ T.tris,
      circleSetoid T.arc T.turn h.inc ⟨(F, y), hq⟩ := by
    intro F
    rw [hS, Finset.mem_filter, pathChain_eq_one_iff]
    exact ⟨fun ⟨_, _, hq, e⟩ => ⟨hq, e⟩, fun ⟨hq, e⟩ => ⟨Finset.mem_filter.2
      ⟨(mem_incidences.1 hq.1).1, (mem_incidences.1 hq.1).2.2⟩, h, hq, e⟩⟩
  by_cases hy : y = x ∨ y = T.endMate x
  · have hye : T.IsEnd y := hy.elim (· ▸ h) (· ▸ h.endMate)
    have hrel : circleSetoid T.arc T.turn h.inc hye.inc := by
      rcases hy with rfl | rfl
      exacts [Setoid.refl' _ _, h.rel_endMate]
    have hone : S = {hye.inc.1.1} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem.2 ?_, fun G hG => ?_⟩
      · have e : hye.inc.1 = (hye.inc.1.1, y) := Prod.ext rfl hye.inc_snd
        exact ⟨e ▸ hye.inc.2, by simpa only [← e] using hrel⟩
      · obtain ⟨hq, -⟩ := hmem.1 hG
        exact congrArg (·.1.1) (hye.eq_inc (q := ⟨(G, y), hq⟩) rfl)
    rw [hone, Finset.card_singleton, Pi.add_apply]
    rcases hy with rfl | rfl
    · simp [h.endMate_ne.symm]
    · simp [h.endMate_ne]
  · rw [Pi.add_apply, Pi.single_eq_of_ne (fun e => hy (.inl e)),
      Pi.single_eq_of_ne (fun e => hy (.inr e)), add_zero]
    by_cases hne : S.Nonempty
    · obtain ⟨F, hF⟩ := hne
      obtain ⟨hq, hrel⟩ := hmem.1 hF
      set q : T.Inc := ⟨(F, y), hq⟩ with hqdef
      have hturn : T.turn q ≠ q := fun e =>
        hy (h.eq_or_eq ((T.turn_eq_self_iff q).1 e) rfl hrel)
      have hy2 : (T.turn q).1.2 = y := T.turn_snd q
      have hG : (T.turn q).1.1 ≠ F := fun e => hturn (Subtype.ext (Prod.ext e hy2))
      have htwo : S = {F, (T.turn q).1.1} := by
        refine Finset.Subset.antisymm (fun H hH => ?_) ?_
        · obtain ⟨hH, -⟩ := hmem.1 hH
          obtain ⟨-, hyp, hyH⟩ := mem_incidences.1 hH.1
          rw [Finset.mem_insert, Finset.mem_singleton]
          refine or_iff_not_imp_left.2 fun hne => T.eq_of_three hyp
            ⟨hq.2, (mem_incidences.1 hq.1).2.2⟩ ⟨(T.turn q).2.2, ?_⟩ ⟨hH.2, hyH⟩ hG.symm hne
          exact hy2 ▸ (mem_incidences.1 (T.turn q).2.1).2.2
        · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          refine ⟨hF, hmem.2 ?_⟩
          have e : (T.turn q).1 = ((T.turn q).1.1, y) := Prod.ext rfl hy2
          refine ⟨e ▸ (T.turn q).2, ?_⟩
          have h2 := Setoid.trans' _ hrel (circleSetoid_right T.arc T.turn q)
          simpa only [← e] using h2
      rw [htwo, Finset.card_pair hG.symm]
      rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      rfl

end PatternPart

end LowDimensionalTopology
