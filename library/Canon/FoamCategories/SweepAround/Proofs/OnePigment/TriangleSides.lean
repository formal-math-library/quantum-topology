/-
The sides of the ends of three arcs that cross each other once in a disc.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Arcs
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.PolygonSide

/-!
# The sides of the ends of a triangle

Of three arcs across a disc each two cross once.  An arc has no further crossing with a second
after their common one and changes sides of that where it crosses it, so the crossings tell on
which sides of each arc the ends of the other two lie.

## Main definitions

* `FloerLinks.OnePigment.MakeCrossing`: two segments make a crossing.

## Main results

* `FloerLinks.OnePigment.rimSide_of_triangle`: the sides of the last ends.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.MovePlacement (IsArcIndex)
open FloerLinks.SameLink (point overParam underParam overParam_mem underParam_mem point_eq_cases
  point_injective point_overParam point_zero point_one mem_segment_iff)

namespace FloerLinks.OnePigment

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges}

/-- The segments `e` and `f` make the crossing `c`. -/
def MakeCrossing (D : DrawnDiagram) (c : Fin D.numCrossings) (e f : Fin D.numEdges) : Prop :=
  D.overEdge c = e ∧ D.underEdge c = f ∨ D.overEdge c = f ∧ D.underEdge c = e

theorem MakeCrossing.symm {c : Fin D.numCrossings} {e f : Fin D.numEdges}
    (h : MakeCrossing D c e f) : MakeCrossing D c f e :=
  Or.symm h

/-- A segment is in one crossing at most, with one other segment. -/
theorem MakeCrossing.unique {c c' : Fin D.numCrossings} {e f f' : Fin D.numEdges}
    (h : MakeCrossing D c e f) (h' : MakeCrossing D c' e f') : c = c' ∧ f = f' := by
  have hmix : ∀ x y, D.overEdge x ≠ D.underEdge y := fun x y e => Sum.inl_ne_inr
    (D.crossing_injective (a₁ := Sum.inl x) (a₂ := Sum.inr y) e)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
  · obtain rfl : c = c' := Sum.inl_injective (D.crossing_injective (h₁.trans h₁'.symm))
    exact ⟨rfl, h₂.symm.trans h₂'⟩
  · exact absurd (h₁.trans h₂'.symm) (hmix _ _)
  · exact absurd (h₁'.trans h₂.symm) (hmix _ _)
  · obtain rfl : c = c' := Sum.inr_injective (D.crossing_injective (h₂.trans h₂'.symm))
    exact ⟨rfl, h₁.symm.trans h₁'⟩

/-- The crossing is inside both segments, which meet there transversally. -/
theorem MakeCrossing.exists_params {c : Fin D.numCrossings} {e f : Fin D.numEdges}
    (h : MakeCrossing D c e f) : ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ τ ∈ Ioo (0 : ℝ) 1,
      point D e σ = point D f τ ∧ det2 (D.head e - D.tail e) (D.head f - D.tail f) ≠ 0 := by
  have hd := (D.crosses c).1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, overParam_mem c, _, underParam_mem c, point_overParam c, hd⟩
  · refine ⟨_, underParam_mem c, _, overParam_mem c, (point_overParam c).symm, fun e' => hd ?_⟩
    simp only [det2] at e' ⊢
    linarith

/-- The vertices of an arc. -/
def arcVertex (D : DrawnDiagram) (L : Fin a → ℕ) (g : Fin a → ℕ → Fin D.numEdges) (i : Fin a)
    (k : ℕ) : ℝ × ℝ :=
  if k < L i then D.tail (g i k) else D.head (g i (L i - 1))

theorem arcVertex_eq_tail {i : Fin a} {k : ℕ} (hk : k < L i) :
    arcVertex D L g i k = D.tail (g i k) := if_pos hk

theorem arcVertex_succ (h : IsArcIndex D U L g) {i : Fin a} {k : ℕ} (hk : k < L i) :
    arcVertex D L g i (k + 1) = D.head (g i k) := by
  rcases Nat.lt_or_ge (k + 1) (L i) with hk' | hk'
  · rw [arcVertex_eq_tail hk', h.next i k hk']
  · rw [arcVertex, if_neg (not_lt.2 hk'), show L i - 1 = k by omega]

/-- The segments of the path of an arc are those of the arc. -/
theorem segment_arcVertex (h : IsArcIndex D U L g) {i : Fin a} {k : ℕ} (hk : k < L i) :
    segment ℝ (arcVertex D L g i k) (arcVertex D L g i (k + 1)) =
      segment ℝ (D.tail (g i k)) (D.head (g i k)) := by
  rw [arcVertex_eq_tail hk, arcVertex_succ h hk]

/-- A point of an arc is one of its segments. -/
theorem exists_of_mem_pathSet (h : IsArcIndex D U L g) {i : Fin a} {z : ℝ × ℝ}
    (hz : z ∈ pathSet (arcVertex D L g i) (L i)) :
    ∃ k < L i, ∃ τ ∈ Icc (0 : ℝ) 1, point D (g i k) τ = z := by
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
  rw [Finset.mem_range] at hk
  rw [segment_arcVertex h hk] at hzk
  exact ⟨k, hk, mem_segment_iff.1 hzk⟩

/-- Points of a segment make a piece of it. -/
theorem exists_of_mem_segment_point {e : Fin D.numEdges} {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (point D e σ) (D.head e)) :
    ∃ τ ∈ Icc σ 1, point D e τ = z := by
  rw [← point_one (D := D) e, segment_eq_image_lineMap] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨σ + r * (1 - σ), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hr.1, hσ.2]
  · nlinarith [hr.2, hσ.2]
  · simp only [point, AffineMap.lineMap_apply_module']
    module

section Arcs

variable (h : IsArcIndex D U L g) (hU : StrictConvex ℝ U) (hD : FitsDisc D U m)
include h hU hD

/-- **Two arcs meet only in crossings in the disc.** -/
theorem meet_cases {i j : Fin a} (hij : i ≠ j) {k l : ℕ} (hk : k < L i) (hl : l < L j)
    {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (he : point D (g i k) τ = point D (g j l) σ) :
    ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ MakeCrossing D c (g i k) (g j l) ∧
      σ ∈ Ioo (0 : ℝ) 1 := by
  have hne : g i k ≠ g j l := fun e => hij (h.inj i j k hk l hl e).1
  rcases point_eq_cases hne hτ hσ he with ⟨hτe, hσe⟩ | ⟨c, hc⟩
  · exfalso
    rcases endpoint_cases hτe hσe he with ⟨e, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩
    · exact hne e
    · obtain ⟨l', hl', e'⟩ := h.arc_of_neighbours hk
        ⟨h.inDisc i k hk, h.inDisc j l hl, .inl e⟩
      exact hij (h.inj i j l' hl' l hl e').1
    · obtain ⟨l', hl', e'⟩ := h.arc_of_neighbours hk
        ⟨h.inDisc i k hk, h.inDisc j l hl, .inr e⟩
      exact hij (h.inj i j l' hl' l hl e').1
  · rcases hc with ⟨e₁, e₂, -, rfl⟩ | ⟨e₁, e₂, -, rfl⟩
    · exact ⟨c, (MoveWrithe.le_crossing_iff hU hD c).1 (.inl (e₁ ▸ h.inDisc i k hk)),
        .inl ⟨e₁.symm, e₂.symm⟩, underParam_mem c⟩
    · exact ⟨c, (MoveWrithe.le_crossing_iff hU hD c).1 (.inr (e₁ ▸ h.inDisc i k hk)),
        .inr ⟨e₂.symm, e₁.symm⟩, overParam_mem c⟩

variable (hUc : IsCompact U) (hUi : (interior U).Nonempty)
include hUc hUi

omit h hU hUi in
/-- The end of a segment outside that is in the disc is on its boundary. -/
theorem mem_frontier_of_end {e : Fin D.numEdges} (he : ¬InDisc D U e) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hxU : x ∈ U) : x ∈ frontier U := by
  rw [hUc.isClosed.frontier_eq]
  exact ⟨hxU, fun hi => (eq_empty_iff_forall_notMem.1 ((hD.2.1 e).resolve_left he)) x ⟨hx, hi⟩⟩

/-- An arc runs across the disc. -/
theorem isAcross_arc (i : Fin a) : IsAcross U (arcVertex D L g i) (L i) := by
  have hL := h.length_pos i
  refine ⟨hU, hUi, hL, fun k hk => ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [arcVertex, if_neg (lt_irrefl _)]
      exact (h.inDisc i _ (by omega)).2
    · rw [arcVertex_eq_tail hlt]
      exact (h.inDisc i k hlt).1
  · rw [arcVertex_eq_tail hL]
    obtain ⟨e, he, -⟩ := D.existsUnique_prev (g i 0)
    exact mem_frontier_of_end hD hUc ((h.isEntry i).2 e he)
      (he ▸ right_mem_segment ℝ _ _) (h.inDisc i 0 hL).1
  · rw [arcVertex, if_neg (lt_irrefl _)]
    obtain ⟨e, he, -⟩ := D.existsUnique_next (g i (L i - 1))
    exact mem_frontier_of_end hD hUc ((h.isExit i).2 e he)
      (he ▸ left_mem_segment ℝ _ _) (h.inDisc i _ (by omega)).2

/-- The side of the last end of another arc. -/
theorem pathSide_last {i j : Fin a} (hij : i ≠ j) :
    pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j (L j)) ↔
      rimSide U (D.tail (g i 0)) (D.head (g i (L i - 1))) (D.head (g j (L j - 1))) := by
  have hi := isAcross_arc h hU hD hUc hUi i
  have hj := isAcross_arc h hU hD hUc hUi j
  have hLj := h.length_pos j
  have e₀ : arcVertex D L g j (L j) = D.head (g j (L j - 1)) := if_neg (lt_irrefl _)
  rw [hi.pathSide_iff_rimSide hj.stop (hj.mem _ le_rfl) fun hm => ?_, e₀,
    arcVertex_eq_tail (h.length_pos i), arcVertex, if_neg (lt_irrefl _)]
  obtain ⟨k, hk, τ, hτ, e⟩ := exists_of_mem_pathSet h hm
  rw [e₀, ← point_one (D := D) (g j (L j - 1))] at e
  obtain ⟨c, -, -, hσ⟩ :=
    meet_cases h hU hD hij hk (Nat.sub_lt hLj one_pos) hτ (right_mem_Icc.2 zero_le_one) e
  exact lt_irrefl _ hσ.2

/-- From a point of an arc on, the side is that of the head if no crossing follows. -/
theorem pathSide_point_iff {i j : Fin a} (hij : i ≠ j) {l : ℕ} (hl : l < L j) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hno : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → ∀ k < L i,
      ¬MakeCrossing D c (g i k) (g j l)) :
    pathSide U (arcVertex D L g i) (L i) (point D (g j l) σ) ↔
      pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j (l + 1)) := by
  rw [arcVertex_succ h hl]
  refine (isAcross_arc h hU hD hUc hUi i).pathSide_iff_of_free
    (hU.convex.segment_subset (h.inDisc j l hl).1 (h.inDisc j l hl).2
      (mem_segment_iff.2 ⟨σ, hσ, rfl⟩)) (h.inDisc j l hl).2 (Set.disjoint_left.2 fun z hz hm => ?_)
  obtain ⟨σ', hσ', rfl⟩ := exists_of_mem_segment_point hσ hz
  obtain ⟨k, hk, τ, hτ, e⟩ := exists_of_mem_pathSet h hm
  obtain ⟨c, hcm, hc, -⟩ :=
    meet_cases h hU hD hij hk hl hτ ⟨hσ.1.trans hσ'.1, hσ'.2⟩ e
  exact hno c hcm k hk hc

/-- Along segments without crossings with an arc its side stays. -/
theorem pathSide_run {i j : Fin a} (hij : i ≠ j) {b b' : ℕ} (hb : b ≤ b') (hb' : b' ≤ L j)
    (hno : ∀ l, b ≤ l → l < b' → ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → ∀ k < L i,
      ¬MakeCrossing D c (g i k) (g j l)) :
    pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j b) ↔
      pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j b') := by
  induction b', hb using Nat.le_induction with
  | base => rfl
  | succ l hbl ih =>
    rw [ih (by omega) fun l' h₁ h₂ => hno l' h₁ (by omega),
      ← pathSide_point_iff h hU hD hUc hUi hij (l := l) (by omega) (σ := 0)
        (left_mem_Icc.2 zero_le_one) (hno l hbl (Nat.lt_succ_self l)),
      point_zero, arcVertex_eq_tail (show l < L j by omega)]

/-- **At a crossing with an arc its side changes.** -/
theorem pathSide_cross {i j : Fin a} (hij : i ≠ j) {k l : ℕ} (hk : k < L i) (hl : l < L j)
    {c : Fin D.numCrossings} (hc : MakeCrossing D c (g i k) (g j l)) :
    pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j l) ↔
      ¬pathSide U (arcVertex D L g i) (L i) (arcVertex D L g j (l + 1)) := by
  obtain ⟨τ, hτ, σ, hσ, e, hd⟩ := hc.exists_params
  have hopen : ∀ {f : Fin D.numEdges} {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      point D f s ∈ openSegment ℝ (D.tail f) (D.head f) := fun {f s} hs => by
    rw [openSegment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  rw [arcVertex_eq_tail hl, arcVertex_succ h hl]
  refine (isAcross_arc h hU hD hUc hUi i).pathSide_iff_not_of_cross (h.inDisc j l hl).1
    (h.inDisc j l hl).2 (x := point D (g j l) σ) (k := k) hk (hopen hσ) ?_ ?_ ?_ ?_
  · rw [arcVertex_eq_tail hk, arcVertex_succ h hk, ← e]
    exact hopen hτ
  · rwa [arcVertex_eq_tail hk, arcVertex_succ h hk]
  · intro k' hk' hne hm
    rw [segment_arcVertex h hk'] at hm
    obtain ⟨τ', hτ', e'⟩ := mem_segment_iff.1 hm
    obtain ⟨c', -, hc', -⟩ :=
      meet_cases h hU hD hij hk' hl hτ' (Ioo_subset_Icc_self hσ) e'
    exact hne (h.inj i i k' hk' k hk (hc'.symm.unique hc.symm).2).2
  · rintro z ⟨hz, hm⟩
    obtain ⟨σ', hσ', rfl⟩ := mem_segment_iff.1 hz
    obtain ⟨k', hk', τ', hτ', e'⟩ := exists_of_mem_pathSet h hm
    obtain ⟨c', -, hc', -⟩ := meet_cases h hU hD hij hk' hl hτ' hσ' e'
    obtain rfl := (h.inj i i k' hk' k hk (hc'.symm.unique hc.symm).2).2
    rw [mem_singleton_iff, ← e, ← e']
    have hne : g i k' ≠ g j l := fun q => hij (h.inj i j k' hk' l hl q).1
    rcases point_eq_cases hne hτ' hσ' e' with ⟨hend, hend'⟩ | ⟨x, hx⟩
    · obtain ⟨-, -, -, hin⟩ := meet_cases h hU hD hij hk' hl hτ' hσ' e'
      rcases hend' with rfl | rfl <;> linarith [hin.1, hin.2]
    rcases point_eq_cases hne (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self hσ) e with
      ⟨-, hend⟩ | ⟨y, hy⟩
    · rcases hend with rfl | rfl <;> linarith [hσ.1, hσ.2]
    rcases hx with ⟨a₁, a₂, rfl, -⟩ | ⟨a₁, a₂, rfl, -⟩ <;>
      rcases hy with ⟨b₁, b₂, rfl, -⟩ | ⟨b₁, b₂, rfl, -⟩
    · rw [Sum.inl_injective (D.crossing_injective (a₁.symm.trans b₁))]
    · exact absurd (D.crossing_injective (a₁ := .inl x) (a₂ := .inr y) (a₁.symm.trans b₁))
        Sum.inl_ne_inr
    · exact absurd (D.crossing_injective (a₁ := .inr x) (a₂ := .inl y) (a₁.symm.trans b₁))
        Sum.inr_ne_inl
    · rw [Sum.inr_injective (D.crossing_injective (a₁.symm.trans b₁))]

end Arcs

set_option maxHeartbeats 1000000 in
/-- **The sides of the last ends of a triangle.**  The last two arcs end on one side of the first
and the first two on one side of the last; the middle arc separates the ends of the others. -/
theorem rimSide_of_triangle {L : Fin 3 → ℕ} {g : Fin 3 → ℕ → Fin D.numEdges}
    (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hUi : (interior U).Nonempty) (hD : FitsDisc D U m) (h : IsArcIndex D U L g)
    {p p' : Fin 3 → ℕ} (hp : ∀ i, p i < p' i ∧ p' i < L i) {c₁ c₂ c₃ : Fin D.numCrossings}
    (h₁ : MakeCrossing D c₁ (g 0 (p 0)) (g 1 (p 1)))
    (h₂ : MakeCrossing D c₂ (g 0 (p' 0)) (g 2 (p 2)))
    (h₃ : MakeCrossing D c₃ (g 1 (p' 1)) (g 2 (p' 2)))
    (hall : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → c = c₁ ∨ c = c₂ ∨ c = c₃) :
    let s := fun i => D.tail (g i 0)
    let t := fun i => D.head (g i (L i - 1))
    (rimSide U (s 0) (t 0) (t 1) ↔ rimSide U (s 0) (t 0) (t 2)) ∧
      (rimSide U (s 1) (t 1) (t 0) ↔ ¬ rimSide U (s 1) (t 1) (t 2)) ∧
      (rimSide U (s 2) (t 2) (t 0) ↔ rimSide U (s 2) (t 2) (t 1)) := by
  have hlt : ∀ i, p i < L i := fun i => (hp i).1.trans (hp i).2
  have hlt' : ∀ i, p' i < L i := fun i => (hp i).2
  -- a crossing of two arcs is the one of the three
  have pair : ∀ {c c' : Fin D.numCrossings} {i j u v : Fin 3} {k l x y : ℕ},
      k < L i → l < L j → x < L u → y < L v → MakeCrossing D c (g i k) (g j l) →
      MakeCrossing D c' (g u x) (g v y) → c = c' →
      (i = u ∧ k = x ∧ j = v ∧ l = y) ∨ (i = v ∧ k = y ∧ j = u ∧ l = x) := by
    rintro c c' i j u v k l x y hk hl hx hy hc hc' rfl
    rcases hc with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hc' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    all_goals first
      | (have e₁ := h.inj i u k hk x hx (by rw [← a₁, ← b₁])
         have e₂ := h.inj j v l hl y hy (by rw [← a₂, ← b₂])
         exact .inl ⟨e₁.1, e₁.2, e₂.1, e₂.2⟩)
      | (have e₁ := h.inj i v k hk y hy (by rw [← a₁, ← b₁])
         have e₂ := h.inj j u l hl x hx (by rw [← a₂, ← b₂])
         exact .inr ⟨e₁.1, e₁.2, e₂.1, e₂.2⟩)
      | (have e₁ := h.inj i v k hk y hy (by rw [← a₂, ← b₂])
         have e₂ := h.inj j u l hl x hx (by rw [← a₁, ← b₁])
         exact .inr ⟨e₁.1, e₁.2, e₂.1, e₂.2⟩)
      | (have e₁ := h.inj i u k hk x hx (by rw [← a₂, ← b₂])
         have e₂ := h.inj j v l hl y hy (by rw [← a₁, ← b₁])
         exact .inl ⟨e₁.1, e₁.2, e₂.1, e₂.2⟩)
  have only : ∀ {i j : Fin 3} {c : Fin D.numCrossings} {k l : ℕ}, m ≤ (c : ℕ) → k < L i →
      l < L j → MakeCrossing D c (g i k) (g j l) →
      (i = 0 ∧ j = 1 ∧ l = p 1) ∨ (i = 1 ∧ j = 0 ∧ l = p 0) ∨ (i = 0 ∧ j = 2 ∧ l = p 2) ∨
        (i = 2 ∧ j = 0 ∧ l = p' 0) ∨ (i = 1 ∧ j = 2 ∧ l = p' 2) ∨ (i = 2 ∧ j = 1 ∧ l = p' 1) := by
    intro i j c k l hm hk hl hc
    rcases hall c hm with e | e | e
    · rcases pair hk hl (hlt 0) (hlt 1) hc h₁ e with ⟨a, -, b, d⟩ | ⟨a, -, b, d⟩
      exacts [.inl ⟨a, b, d⟩, .inr (.inl ⟨a, b, d⟩)]
    · rcases pair hk hl (hlt' 0) (hlt 2) hc h₂ e with ⟨a, -, b, d⟩ | ⟨a, -, b, d⟩
      exacts [.inr (.inr (.inl ⟨a, b, d⟩)), .inr (.inr (.inr (.inl ⟨a, b, d⟩)))]
    · rcases pair hk hl (hlt' 1) (hlt' 2) hc h₃ e with ⟨a, -, b, d⟩ | ⟨a, -, b, d⟩
      exacts [.inr (.inr (.inr (.inr (.inl ⟨a, b, d⟩)))),
        .inr (.inr (.inr (.inr (.inr ⟨a, b, d⟩))))]
  set S : Fin 3 → ℝ × ℝ → Prop := fun i => pathSide U (arcVertex D L g i) (L i) with hS
  have last : ∀ i j : Fin 3, i ≠ j → (S i (arcVertex D L g j (L j)) ↔
      rimSide U (D.tail (g i 0)) (D.head (g i (L i - 1))) (D.head (g j (L j - 1)))) :=
    fun i j hij => pathSide_last h hU hD hUc hUi hij
  -- the three crossing points
  obtain ⟨σP, hσP, τP, hτP, eP, -⟩ := h₁.exists_params
  obtain ⟨σQ, hσQ, τQ, hτQ, eQ, -⟩ := h₂.exists_params
  obtain ⟨σS, hσS, τS, hτS, eS, -⟩ := h₃.exists_params
  have run : ∀ {i j : Fin 3}, i ≠ j → ∀ {b b' : ℕ}, b ≤ b' → b' ≤ L j →
      (∀ l, b ≤ l → l < b' →
        ¬((i = 0 ∧ j = 1 ∧ l = p 1) ∨ (i = 1 ∧ j = 0 ∧ l = p 0) ∨ (i = 0 ∧ j = 2 ∧ l = p 2) ∨
          (i = 2 ∧ j = 0 ∧ l = p' 0) ∨ (i = 1 ∧ j = 2 ∧ l = p' 2) ∨
          (i = 2 ∧ j = 1 ∧ l = p' 1))) →
      (S i (arcVertex D L g j b) ↔ S i (arcVertex D L g j b')) :=
    fun {i j} hij {b b'} hb hb' hn => pathSide_run h hU hD hUc hUi hij hb hb'
      fun l h₁ h₂ c hm k hk hc => hn l h₁ h₂ (only hm hk (h₂.trans_le hb') hc)
  have at_point : ∀ {i j : Fin 3}, i ≠ j → ∀ {l : ℕ} {σ : ℝ}, l < L j → σ ∈ Ioo (0 : ℝ) 1 →
      ¬((i = 0 ∧ j = 1 ∧ l = p 1) ∨ (i = 1 ∧ j = 0 ∧ l = p 0) ∨ (i = 0 ∧ j = 2 ∧ l = p 2) ∨
        (i = 2 ∧ j = 0 ∧ l = p' 0) ∨ (i = 1 ∧ j = 2 ∧ l = p' 2) ∨
        (i = 2 ∧ j = 1 ∧ l = p' 1)) →
      (S i (point D (g j l) σ) ↔ S i (arcVertex D L g j (l + 1))) :=
    fun {i j} hij {l σ} hl hσ hn => pathSide_point_iff h hU hD hUc hUi hij hl
      (Ioo_subset_Icc_self hσ) fun c hm k hk hc => hn (only hm hk hl hc)
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have q0 := hp 0
  have q1 := hp 1
  have q2 := hp 2
  refine ⟨?_, ?_, ?_⟩
  · rw [← last 0 1 n01, ← last 0 2 n02,
      ← run n01 (b := p' 1 + 1) (by omega) le_rfl (fun l h h' => by simp; omega),
      ← at_point n01 (hlt' 1) hσS (by simp; omega), eS,
      at_point n02 (hlt' 2) hτS (by simp; omega),
      run n02 (b := p' 2 + 1) (by omega) le_rfl (fun l h h' => by simp; omega)]
  · rw [← last 1 0 n01.symm, ← last 1 2 n12,
      ← run n01.symm (b := p' 0 + 1) (by omega) le_rfl (fun l h h' => by simp; omega),
      ← at_point n01.symm (hlt' 0) hσQ (by simp; omega), eQ,
      at_point n12 (hlt 2) hτQ (by simp; omega),
      run n12 (b := p 2 + 1) (b' := p' 2) (by omega) (by omega)
        (fun l h h' => by simp; omega),
      ← run n12 (b := p' 2 + 1) (by omega) le_rfl (fun l h h' => by simp; omega)]
    exact pathSide_cross h hU hD hUc hUi n12 (hlt' 1) (hlt' 2) h₃
  · have c₀ := pathSide_cross h hU hD hUc hUi n02.symm (hlt 2) (hlt' 0) h₂.symm
    have c₁ := pathSide_cross h hU hD hUc hUi n12.symm (hlt' 2) (hlt' 1) h₃.symm
    have e₀ := at_point n02.symm (σ := σP) (hlt 0) hσP (by simp; omega)
    have e₁ := at_point n12.symm (σ := τP) (hlt 1) hτP (by simp; omega)
    rw [← eP, e₀] at e₁
    rw [run n02.symm (b := p 0 + 1) (b' := p' 0) (by omega) (by omega)
        (fun l h h' => by simp; omega),
      run n12.symm (b := p 1 + 1) (b' := p' 1) (by omega) (by omega)
        (fun l h h' => by simp; omega)] at e₁
    rw [← last 2 0 n02.symm, ← last 2 1 n12.symm,
      ← run n02.symm (b := p' 0 + 1) (by omega) le_rfl (fun l h h' => by simp; omega),
      ← run n12.symm (b := p' 1 + 1) (by omega) le_rfl (fun l h h' => by simp; omega)]
    exact not_iff_not.1 ((Iff.symm c₀).trans (e₁.trans c₁))

end FloerLinks.OnePigment

end
