import Canon.Lemmas.FareySet.FlipExistence

/-!
# The flip of a triangulation at an inner edge

A flip at the edge `a` is described on the page by the arcs alone: the arc `a` is taken away and
another arc is put in its place, so that the result is a triangulation again; at an inner edge
there is exactly one such arc. The relation `IsFlip` speaks of the indices of the edges instead.

* `exists_isFlip_reindex_iff`: up to the names of the edges, the triangulations related to `T` by
  `IsFlip` at the index `i` are those whose arcs are the arcs of `T` other than `i` together with
  one arc different from `i`.
* `existsUnique_arc`: when no deck transformation other than the identity fixes a cusp, as on a
  surface whose marked points lie on the boundary, every inner edge can be exchanged for exactly
  one other arc.
-/

namespace Checks.FlipAtInnerEdge

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The arcs of a flip: those of the triangulation without the exchanged one, and one new arc. -/
theorem isEdge_iff_of_isFlip {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i) :
    ∃ a b : C, T.label s(a, b) ≠ some i ∧
      (∀ s, T'.label s = some i ↔ ∃ g : G, s = s(g • a, g • b)) ∧
      ∀ s, T'.IsEdge s ↔ (T.IsEdge s ∧ T.label s ≠ some i) ∨ ∃ g : G, s = s(g • a, g • b) := by
  obtain ⟨s₀, hs₀⟩ := T'.exists_label_eq i
  induction s₀ using Sym2.ind with
  | _ a b =>
    have horb := label_eq_some_iff_exists_smul hs₀
    refine ⟨a, b, fun h => ?_, horb, fun s => ?_⟩
    · have := hf.label_eq_none h
      rw [hs₀] at this
      exact absurd this (by simp)
    · rw [← horb s]
      constructor
      · intro h
        obtain ⟨l, hl⟩ := T'.isEdge_iff_exists.mp h
        by_cases hli : l = i
        · exact Or.inr (hli ▸ hl)
        · have h1 := (hf.2 s l hli).mpr hl
          refine Or.inl ⟨T.isEdge_of_label_eq_some h1, ?_⟩
          rw [h1]
          exact fun h2 => hli (Option.some.inj h2)
      · rintro (⟨h1, h2⟩ | h)
        · obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp h1
          have hli : l ≠ i := fun h3 => h2 (h3 ▸ hl)
          exact T'.isEdge_of_label_eq_some ((hf.2 s l hli).mp hl)
        · exact T'.isEdge_of_label_eq_some h

/-- A triangulation whose arcs are those of `T` without the arc `i` and with one arc other than
`i` is a flip of `T` at `i` once its edges are named accordingly. -/
theorem exists_isFlip_of_isEdge_iff {T T' : IdealTriangulation G p cusp ι} {i : ι} {a b : C}
    (hab : T.label s(a, b) ≠ some i)
    (h : ∀ s, T'.IsEdge s ↔ (T.IsEdge s ∧ T.label s ≠ some i) ∨ ∃ g : G, s = s(g • a, g • b)) :
    ∃ α : Equiv.Perm ι, T.IsFlip (T'.reindex α) i ∧
      ∀ s, (T'.reindex α).label s = some i ↔ ∃ g : G, s = s(g • a, g • b) := by
  classical
  -- the new arc is not an edge of `T`
  have hnew : ∀ l, T.label s(a, b) ≠ some l := by
    intro l hl
    obtain ⟨s₀, hs₀⟩ := T.exists_label_eq i
    have hno : ¬ T'.IsEdge s₀ := by
      rw [h]
      rintro (⟨-, h1⟩ | ⟨g, rfl⟩)
      · exact h1 hs₀
      · rw [T.label_smul_mk] at hs₀
        exact hab hs₀
    have hdiag : ¬ s₀.IsDiag := fun hd => by
      rw [T.label_eq_none_of_isDiag s₀ hd] at hs₀
      exact absurd hs₀ (by simp)
    obtain ⟨t, ht, hcr⟩ := T'.exists_crosses s₀ hdiag (T'.label_eq_none_of_not_isEdge hno)
    have ht' : T.IsEdge t := by
      rcases (h t).mp ht with ⟨h1, -⟩ | ⟨g, rfl⟩
      · exact h1
      · exact T.isEdge_of_label_eq_some (by rw [T.label_smul_mk, hl])
    exact (T.isEdge_of_label_eq_some hs₀).not_crosses ht' hcr
  have hab' : T'.IsEdge s(a, b) := (h _).mpr (Or.inr ⟨1, by simp⟩)
  -- an arc for each index
  have hrep : ∀ l : ι, ∃ s, T'.IsEdge s ∧ (l ≠ i → T.label s = some l) ∧ (l = i → s = s(a, b)) := by
    intro l
    by_cases hl : l = i
    · exact ⟨s(a, b), hab', fun h1 => absurd hl h1, fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := T.exists_label_eq l
      refine ⟨s, (h s).mpr (Or.inl ⟨T.isEdge_of_label_eq_some hs, ?_⟩), fun _ => hs,
        fun h1 => absurd h1 hl⟩
      rw [hs]
      exact fun h2 => hl (Option.some.inj h2)
  choose r hr hr1 hr2 using hrep
  choose f hf using fun l => T'.isEdge_iff_exists.mp (hr l)
  -- the arcs with the name `f l` are the translates of the arc chosen for `l`
  have horb : ∀ l s, T'.label s = some (f l) ↔ ∃ g : G, s = Sym2.map (fun x => g • x) (r l) := by
    intro l s
    constructor
    · intro hs
      obtain ⟨g, hg⟩ := T'.exists_smul_eq (r l) s (f l) (hf l) hs
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, rfl⟩
      rw [T'.label_smul, hf]
  have hori : ∀ s, T'.label s = some (f i) ↔ ∃ g : G, s = s(g • a, g • b) := by
    intro s
    rw [horb, hr2 i rfl]
    simp only [Sym2.map_mk]
  have horn : ∀ l, l ≠ i → ∀ s, T'.label s = some (f l) ↔ T.label s = some l := by
    intro l hl s
    rw [horb]
    constructor
    · rintro ⟨g, rfl⟩
      rw [T.label_smul, hr1 l hl]
    · intro hs
      obtain ⟨g, hg⟩ := T.exists_smul_eq (r l) s l (hr1 l hl) hs
      exact ⟨g, hg.symm⟩
  have hinj : Function.Injective f := by
    have key : ∀ l m, l ≠ i → f l = f m → l = m := by
      intro l m hl hlm
      have h1 : T.label (r m) = some l := (horn l hl (r m)).mp (hlm ▸ hf m)
      by_cases hm : m = i
      · rw [hr2 m hm] at h1
        exact absurd h1 (hnew l)
      · rw [hr1 m hm] at h1
        exact (Option.some.inj h1).symm
    intro l m hlm
    by_cases hl : l = i
    · by_cases hm : m = i
      · rw [hl, hm]
      · exact (key m l hm hlm.symm).symm
    · exact key l m hl hlm
  have hsurj : Function.Surjective f := by
    intro m
    obtain ⟨s, hs⟩ := T'.exists_label_eq m
    rcases (h s).mp (T'.isEdge_of_label_eq_some hs) with ⟨h1, h2⟩ | h1
    · obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp h1
      have hli : l ≠ i := fun h3 => h2 (h3 ▸ hl)
      have h3 := (horn l hli s).mpr hl
      rw [hs] at h3
      exact ⟨l, (Option.some.inj h3).symm⟩
    · have h3 := (hori s).mpr h1
      rw [hs] at h3
      exact ⟨i, (Option.some.inj h3).symm⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ⟨fun heq => ?_, fun s j hj => ?_⟩, fun s => ?_⟩
  · have h1 : (T'.reindex (Equiv.ofBijective f ⟨hinj, hsurj⟩)).label s(a, b) = some i := by
      rw [label_reindex_eq_some_iff]
      exact (hori _).mpr ⟨1, by simp⟩
    rw [← heq] at h1
    exact hab h1
  · rw [label_reindex_eq_some_iff]
    exact (horn j hj s).symm
  · rw [label_reindex_eq_some_iff]
    exact hori s

/-- Up to the names of the edges, the flips of `T` at the edge `i` are the triangulations whose
arcs are the arcs of `T` other than `i` together with one arc different from `i`. -/
theorem exists_isFlip_reindex_iff {T T' : IdealTriangulation G p cusp ι} {i : ι} :
    (∃ α : Equiv.Perm ι, T.IsFlip (T'.reindex α) i) ↔
      ∃ a b : C, T.label s(a, b) ≠ some i ∧
        ∀ s, T'.IsEdge s ↔ (T.IsEdge s ∧ T.label s ≠ some i) ∨ ∃ g : G, s = s(g • a, g • b) := by
  constructor
  · rintro ⟨α, hf⟩
    obtain ⟨a, b, hab, -, h⟩ := isEdge_iff_of_isFlip hf
    exact ⟨a, b, hab, fun s => by rw [← h s, isEdge_reindex_iff]⟩
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨α, hα, -⟩ := exists_isFlip_of_isEdge_iff hab h
    exact ⟨α, hα⟩

/-- When no deck transformation other than the identity fixes a cusp, the sides of a face are
lifts of different edges. -/
theorem label_ne_of_face (T : IdealTriangulation G p cusp ι)
    (hfree : ∀ (g : G) (x : C), g • x = x → g = 1) {a b c : C} (habc : sbtw a b c)
    (hab : T.IsEdge s(a, b)) (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a)) :
    T.label s(a, b) ≠ T.label s(b, c) := by
  have := T.isFareyAction
  intro h
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hab
  obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := T.exists_smul_eq_mk hi (h ▸ hi)
  · exact T.not_smul_rotate_face habc.cyclic_left hbc hca hab g h2 h1
  · rw [hfree g b h2, one_smul] at h1
    exact hca.ne h1.symm

/-- At an inner edge, one with cusps on both sides, there is exactly one flip when no deck
transformation other than the identity fixes a cusp. -/
theorem existsUnique_isFlip (T : IdealTriangulation G p cusp ι)
    (hfree : ∀ (g : G) (x : C), g • x = x → g = 1) {i : ι} {x y c c' : C}
    (hi : T.label s(x, y) = some i) (hc : sbtw x c y) (hc' : sbtw y c' x) :
    ∃! T' : IdealTriangulation G p cusp ι, T.IsFlip T' i := by
  have := T.isFareyAction
  have hxy := T.isEdge_of_label_eq_some hi
  have hyx := T.isEdge_comm.mp hxy
  have hi' : T.label s(y, x) = some i := by rw [Sym2.eq_swap]; exact hi
  obtain ⟨v, hv, exv, evy⟩ := T.exists_face hxy hc
  obtain ⟨u, hu, eyu, eux⟩ := T.exists_face hyx hc'
  have hq : T.IsLiftedSquare u x v y := by
    refine ⟨?_, ?_, eux, exv, evy, eyu, hxy⟩
    · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
      have := hbot u
      have := hbot v
      have := hbot y
      simp only [hL] at *
      grind
    · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
      have := hbot u
      have := hbot v
      have := hbot y
      simp only [hL] at *
      grind
  have h1 : T.label s(x, v) ≠ some i := fun h =>
    label_ne_of_face T hfree hv.cyclic_right hyx exv evy (hi'.trans h.symm)
  have h2 : T.label s(v, y) ≠ some i := fun h =>
    label_ne_of_face T hfree hv.cyclic_left evy hyx exv (h.trans hi'.symm)
  have h3 : T.label s(y, u) ≠ some i := fun h =>
    label_ne_of_face T hfree hu.cyclic_right hxy eyu eux (hi.trans h.symm)
  have h4 : T.label s(u, x) ≠ some i := fun h =>
    label_ne_of_face T hfree hu.cyclic_left eux hxy eyu (h.trans hi.symm)
  obtain ⟨T', hT', -⟩ := hq.exists_isFlip hi h4 h1 h2 h3
  exact ⟨T', hT', fun T'' h => h.unique hT'⟩

/-- An inner edge `i` can be exchanged for exactly one other arc: there is exactly one orbit of
arcs, different from the lifts of `i`, which together with the lifts of the other edges is the set
of the lifted arcs of a triangulation. -/
theorem existsUnique_arc (T : IdealTriangulation G p cusp ι)
    (hfree : ∀ (g : G) (x : C), g • x = x → g = 1) {i : ι} {x y c c' : C}
    (hi : T.label s(x, y) = some i) (hc : sbtw x c y) (hc' : sbtw y c' x) :
    ∃! A : Set (Sym2 C), (∃ a b : C, A = {s | ∃ g : G, s = s(g • a, g • b)}) ∧
      A ≠ {s | T.label s = some i} ∧ ∃ T' : IdealTriangulation G p cusp ι,
        {s | T'.IsEdge s} = ({s | T.IsEdge s} \ {s | T.label s = some i}) ∪ A := by
  have := T.isFareyAction
  obtain ⟨T', hT', huniq⟩ := existsUnique_isFlip T hfree hi hc hc'
  obtain ⟨a, b, hab, horb, hE⟩ := isEdge_iff_of_isFlip hT'
  have hmem : ∀ a b : C, s(a, b) ∈ {s : Sym2 C | ∃ g : G, s = s(g • a, g • b)} := fun a b =>
    ⟨1, by simp⟩
  refine ⟨{s | T'.label s = some i}, ⟨⟨a, b, Set.ext horb⟩, fun h => ?_, T', ?_⟩, ?_⟩
  · have h1 : s(a, b) ∈ {s | T'.label s = some i} := (horb _).mpr ⟨1, by simp⟩
    rw [h] at h1
    exact hab h1
  · ext s
    rw [Set.mem_ofPred_eq, hE s, ← horb s]
    rfl
  · rintro A ⟨⟨a', b', rfl⟩, hA, U, hU⟩
    have hab' : T.label s(a', b') ≠ some i := fun h =>
      hA (Set.ext fun s => (label_eq_some_iff_exists_smul h s).symm)
    obtain ⟨α, hα, hα'⟩ := exists_isFlip_of_isEdge_iff (T' := U) hab' fun s => Set.ext_iff.mp hU s
    rw [huniq _ hα] at hα'
    exact Set.ext fun s => (hα' s).symm

end Checks.FlipAtInnerEdge
