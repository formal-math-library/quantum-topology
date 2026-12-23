/-
The words of the walls for the rows around two trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Ahead
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.AheadUnique
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.RowPoints

/-!
# The words of the walls around two trees

Every wall has one point in the smaller tree.  There it crosses the lower row, the upper one twice
and the lower row again.  A wall that is not closed also crosses the lower row next to its ends.

## Main definitions

* `DefectTQFT.RTDefect.IsCrossing S A c k`: the crossings of walls with the rows.
* `DefectTQFT.RTDefect.cutVertex l u k`: the vertices at the crossings.

## Main results

* `DefectTQFT.RTDefect.AreRings.exists_hasWords`: the words of the walls.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

/-- The crossings of walls with two rows: edges `k.1` of walls that leave the larger tree, and `k.2`
is true for the upper row, which is crossed by those that leave `A`. -/
def IsCrossing {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (A : List ℕ) (c : List (ℕ × ℕ))
    (k : (ℕ × ℕ) × Bool) : Prop :=
  k.1 ∈ c ∧ IsWallEdge S k.1.1 k.1.2 ∧ (k.2 → k.1.1 ∈ A)

instance {L : Fin 4 → Type u} {S : StratifiedComplex L 1} : Std.Symm (IsWallStep S) :=
  ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

/-- The vertices at the crossings. -/
def cutVertex (l u : ℕ × ℕ → ℕ) (k : (ℕ × ℕ) × Bool) : ℕ :=
  if k.2 then u (k.1.1, l k.1) else l k.1

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y p q : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u : ℕ × ℕ → ℕ} {X : ℕ → StrandLabel P E I} {g g' : (ℕ × ℕ) × Bool}
  (h : AreRings S I A B a x y t S₁ c l S₂ d u)
include h

theorem AreRings.label_cutVertex (hg : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g) :
    S₂.label {cutVertex l u g} = S.label {g.1.1, g.1.2} := by
  obtain ⟨hc, hw, hA⟩ := hg
  rw [cutVertex]
  split_ifs with hg
  · exact (h.upper.label_new _ (by simp [(h.mem_upper hc (hA hg) hw).1])).1.trans
      (h.lower.label_new _ hc).2.1
  · exact (h.upper.label_eq ((h.lower.mem_vertices_iff _).2 (.inr ⟨_, hc, rfl⟩))).trans
      (h.lower.label_new _ hc).1

theorem AreRings.crossing_notMem (hg : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g) :
    cutVertex l u g ∉ S.vertices := by
  obtain ⟨hc, hw, hA⟩ := hg
  rw [cutVertex]
  split_ifs with hg
  · exact fun h' => h.upper.notMem _ (by simp [(h.mem_upper hc (hA hg) hw).1])
      (h.lower.mem_vertices h')
  · exact h.lower.notMem _ hc

theorem AreRings.injOn_cutVertex :
    Set.InjOn (cutVertex l u) {g | IsCrossing S A ((a, y) :: c ++ [(a, x)]) g} := by
  have key {g g' : (ℕ × ℕ) × Bool} (hg : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g)
      (hg' : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g') (h₁ : g.2 = true) (h₂ : g'.2 = false) :
      cutVertex l u g ≠ cutVertex l u g' := fun h' => by
    refine h.upper.notMem (g.1.1, l g.1) (by simp [(h.mem_upper hg.1 (hg.2.2 h₁) hg.2.1).1]) ?_
    rw [cutVertex, if_pos h₁, cutVertex, if_neg (by simp [h₂])] at h'
    exact h' ▸ (h.lower.mem_vertices_iff _).2 (.inr ⟨_, hg'.1, rfl⟩)
  rintro ⟨e, b⟩ hg ⟨e', b'⟩ hg' h'
  cases b <;> cases b'
  · exact Prod.ext (h.lower.injOn hg.1 hg'.1 h') rfl
  · exact absurd h'.symm (key hg' hg rfl rfl)
  · exact absurd h' (key hg hg' rfl rfl)
  · have h' := h.upper.injOn (x₁ := (e.1, l e)) (x₂ := (e'.1, l e'))
      (by simp [(h.mem_upper hg.1 (hg.2.2 rfl) hg.2.1).1])
      (by simp [(h.mem_upper hg'.1 (hg'.2.2 rfl) hg'.2.1).1]) h'
    exact Prod.ext (h.lower.injOn hg.1 hg'.1 (Prod.mk.inj h').2) rfl

/-- The marks are the points of lines and the crossings. -/
theorem AreRings.mem_rowMarks_iff_cutVertex : q ∈ (rowMarks S₂ fun b =>
      if b then upperRow S d u else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) ↔
        (∃ x, S.label {q} = some ⟨1, x⟩) ∨
          ∃ g, IsCrossing S A ((a, y) :: c ++ [(a, x)]) g ∧ q = cutVertex l u g := by
  rw [h.mem_rowMarks_iff]
  refine or_congr_right ⟨?_, fun ⟨⟨e, b⟩, ⟨he, hw, hA⟩, hq⟩ => ⟨e, he, hw, ?_⟩⟩
  · rintro ⟨e, he, hw, hq | ⟨hA, hq⟩⟩
    exacts [⟨(e, false), ⟨he, hw, by simp⟩, hq⟩, ⟨(e, true), ⟨he, hw, fun _ => hA⟩, hq⟩]
  · cases b
    exacts [.inl hq, .inr ⟨hA rfl, hq⟩]

/-- The halves of an edge from the smaller tree in a wall. -/
theorem AreRings.isWallEdge_upper {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hA : e.1 ∈ A)
    (hw : IsWallEdge S e.1 e.2) :
    (IsWallEdge S₂ (u (e.1, l e)) e.1 ∧ (IsInward S₂ (u (e.1, l e)) e.1 ↔ IsInward S e.2 e.1)) ∧
      IsWallEdge S₂ (u (e.1, l e)) (l e) ∧
        (IsInward S₂ (u (e.1, l e)) (l e) ↔ IsInward S e.1 e.2) := by
  obtain ⟨hd, hw₁⟩ := h.mem_upper he hA hw
  have hd' : (e.1, l e) ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))] := by simp [hd]
  have h₁ := h.upper.isInward_iff _ hd' hw₁
  have h₂ := (h.lower.isInward_iff e he hw).1
  refine ⟨⟨(h.upper.isWallEdge_iff _ hd' _).2 ⟨.inl rfl, hw₁⟩, h₁.1.trans h₂⟩,
    (h.upper.isWallEdge_iff _ hd' _).2 ⟨.inr rfl, hw₁⟩, h₁.2.trans ?_⟩
  rw [isInward_iff_not hw₁.1, isInward_iff_not hw.1]
  exact not_congr h₂

/-- At a point of a line an edge in a wall is cut once. -/
theorem AreRings.isWallEdge_line {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hA : e.1 ∉ A)
    (hw : IsWallEdge S e.1 e.2) :
    IsWallEdge S₂ (l e) e.1 ∧ (IsInward S₂ (l e) e.1 ↔ IsInward S e.2 e.1) := by
  have hw₁ := (h.lower.isWallEdge_iff e he e.1).2 ⟨.inl rfl, hw⟩
  have hl := (h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩)
  have he₁ := h.lower.mem_vertices (h.right.mem_vertices ((h.lower_contour.mem_iff e).1 he).1)
  have hw₂ := (h.upper.isWallEdge_iff_of_mem hl he₁).2 ⟨hw₁, fun g hg h' => ?_⟩
  · refine ⟨hw₂, Iff.trans ?_ (h.lower.isInward_iff e he hw).1⟩
    rw [IsInward, IsInward, ((orient_eq_of_isEdgeCut h.upper.isEdgeCut).2 _ (mem_faces.2
      (by rw [hw₂.2.choose_spec]; rfl)) (by simp [hl, he₁])).2]
  · have hgA := ((h.upper_contour.mem_iff g).1 hg).1
    have h₁ : g.1 ∈ ({l e, e.1} : Finset ℕ) := h' ▸ by simp
    rcases Finset.mem_insert.1 h₁ with h₁ | h₁
    · exact h.lower.notMem e he (h₁ ▸ h.left.mem_vertices hgA)
    · exact hA (Finset.mem_singleton.1 h₁ ▸ hgA)

/-- No new vertex is a point of a line. -/
theorem AreRings.label_line_iff {z : LineLabel P E} :
    S₂.label {q} = some ⟨1, z⟩ ↔ S.label {q} = some ⟨1, z⟩ := by
  have hF := h.lower.isFiner.trans h.upper.isFiner
  exact ⟨fun hq => (hF.label_eq q (hF.mem_of_line q z hq)).symm.trans hq, fun hq =>
    (hF.label_eq q (mem_faces.2 (by rw [hq]; rfl))).trans hq⟩

omit h in
/-- Neighbouring marks. -/
theorem isAhead_of_isWallEdge {M : Set ℕ} (hp : p ∈ M) (hq : q ∈ M) (hw : IsWallEdge S p q)
    (hi : IsInward S q p) : IsAhead S M p q :=
  ⟨[], ⟨by simpa using hw.1, by simpa using hw, by simp [hp, hq]⟩, by simpa using hi⟩

/-- A wall that ends at a point of a line crosses the lower row next to it. -/
theorem AreRings.isAhead_line {M : Set ℕ} (hM : M = rowMarks S₂ fun b => if b then upperRow S d u
      else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)])
    (hA : e.1 ∉ A) (hw : IsWallEdge S e.1 e.2) : (∃ x, S₂.label {e.1} = some ⟨1, x⟩) ∧
      IsArc S₂ M [e.1, l e] ∧ (IsInward S e.1 e.2 → IsAhead S₂ M (l e) e.1) ∧
        (¬ IsInward S e.1 e.2 → IsAhead S₂ M e.1 (l e)) := by
  obtain ⟨h₁, h₂⟩ := h.isWallEdge_line he hA hw
  obtain ⟨z, hz⟩ := ((h.mem_iff _).1 ((h.lower_contour.mem_iff e).1 he).1).resolve_left hA
  have hM₁ : e.1 ∈ M := hM ▸ h.mem_rowMarks_iff_cutVertex.2 (.inl ⟨z, hz⟩)
  have hM₂ : l e ∈ M := hM ▸ h.mem_rowMarks_iff_cutVertex.2
    (.inr ⟨(e, false), ⟨he, hw, by simp⟩, rfl⟩)
  refine ⟨⟨z, h.label_line_iff.2 hz⟩, ⟨by simpa using h₁.1.symm, by simpa using h₁.symm,
    by simp [hM₁, hM₂]⟩, fun h' => isAhead_of_isWallEdge hM₂ hM₁ h₁ ?_,
      fun h' => isAhead_of_isWallEdge hM₁ hM₂ h₁.symm (h₂.2 ((isInward_iff_not hw.1.symm).2 h'))⟩
  exact (isInward_iff_not h₁.1.symm).2 fun h₃ => (isInward_iff_not hw.1).1 h' (h₂.1 h₃)

open Classical in
/-- The place of a crossing: whether it is next to the smaller tree, whether the wall runs into the
larger one, and the row. -/
noncomputable def crossingType {L : Fin 4 → Type u} (S : StratifiedComplex L 1) (A : List ℕ)
    (g : (ℕ × ℕ) × Bool) : Bool × Bool × Bool :=
  (decide (g.1.1 ∈ A), decide (IsInward S g.1.1 g.1.2), g.2)

open Classical in
/-- The crossings of the wall at a point of the smaller tree. -/
theorem AreRings.exists_word {M : Set ℕ} (hM : M = rowMarks S₂ fun b => if b then upperRow S d u
      else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) {z : ℕ} {w : WallLabel P} (hz : z ∈ A)
    (hw : S.label {z} = some ⟨2, w⟩) :
    ∃ K : List ((ℕ × ℕ) × Bool), (∀ g, g ∈ K ↔ IsCrossing S A ((a, y) :: c ++ [(a, x)]) g ∧
      Relation.ReflTransGen (IsWallStep S) g.1.2 z) ∧
        (K.map (cutVertex l u)).IsChain (IsAhead S₂ M) ∧ K.map (crossingType S A) =
          if IsClosedWord S₂ M (K.map (cutVertex l u)) then
            [(true, true, false), (true, true, true), (true, false, true), (true, false, false)]
          else [(false, false, false), (true, true, false), (true, true, true), (true, false, true),
            (true, false, false), (false, true, false)] := by
  have hS := h.isDefectSphere
  have hS₂ := isDefectSphere_of_isEdgeCut (D := higherData P E)
    (isDefectSphere_of_isEdgeCut (D := higherData P E) hS h.lower.isEdgeCut) h.upper.isEdgeCut
  have hM₁ (q : ℕ) := hM ▸ h.mem_rowMarks_iff_cutVertex (q := q)
  have hM₂ (q x) (hq : S₂.label {q} = some ⟨1, x⟩) : q ∈ M :=
    (hM₁ q).2 (.inl ⟨x, h.label_line_iff.1 hq⟩)
  have hB {e : ℕ × ℕ} (he : e.1 ∈ B) (hw : IsWallEdge S e.1 e.2) : e ∈ (a, y) :: c ++ [(a, x)] :=
    (h.lower_contour.mem_iff e).2 ⟨he, fun h' => h.not_isWallEdge _ he _ h' hw,
      mem_faces.2 (by rw [hw.2.choose_spec]; rfl)⟩
  have hsymm {p q} : _ → Relation.ReflTransGen (IsWallStep S) q p :=
    Relation.ReflTransGen.stdSymm.symm p q
  -- an edge that leaves the smaller tree
  have hstep {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hw : IsWallEdge S e.1 e.2)
      (hA : e.1 ∈ A) : IsWallStep S e.1 e.2 := by
    refine ⟨hw, (label_of_isWallEdge hS.1 hw).resolve_right fun ⟨x, hx⟩ => h.notMem _ hA x hx,
      (label_of_isWallEdge hS.1 hw.symm).resolve_right fun ⟨x, hx⟩ => ?_⟩
    exact ((h.lower_contour.mem_iff e).1 he).2.1 ((h.mem_iff _).2 (.inr ⟨x, hx⟩))
  obtain ⟨v, v', hvv, hv, hi⟩ := exists_wallEdges hS.1 hw
  have hzv := (hv v).2 (.inl rfl)
  have hzv' := (hv v').2 (.inr rfl)
  have hl : (z, v) ∈ (a, y) :: c ++ [(a, x)] := hB (h.mem_right hz) hzv
  have hl' : (z, v') ∈ (a, y) :: c ++ [(a, x)] := hB (h.mem_right hz) hzv'
  have hi₁ : IsInward S z v := (hi v hzv).2.2 rfl
  have hi₂ : ¬ IsInward S z v' := fun h' => hvv ((hi v' hzv').2.1 h').symm
  have h₁ {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hwe : IsWallEdge S e.1 e.2)
      (hA : e.1 ∈ A) (hez : Relation.ReflTransGen (IsWallStep S) e.2 z) :
      if IsInward S e.1 e.2 then e = (z, v) else e = (z, v') := by
    have hs := hstep he hwe hA
    obtain rfl := h.eq_of_mem _ hA z hz hs.2.1 (.head hs hez)
    split_ifs with h'
    · exact Prod.ext rfl ((hi _ hwe).2.1 h')
    · exact Prod.ext rfl (((hv _).1 hwe).resolve_left fun e => h' ((hi _ hwe).2.2 e))
  -- an edge at a point of a line
  have h₂ {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hwe : IsWallEdge S e.1 e.2)
      (hA : e.1 ∉ A) (hez : Relation.ReflTransGen (IsWallStep S) e.2 z) :
      if IsInward S e.1 e.2 then IsAhead S₂ M (l (z, v')) (l e) else
        IsAhead S₂ M (l e) (l (z, v)) := by
    obtain ⟨e', he', hw', hA', hee, h₁', h₂'⟩ := h.exists_isAhead he hwe
    have h₃ := h₁ he' hw' (hA'.resolve_left hA) ((hsymm hee).trans hez)
    split_ifs with h'
    · obtain ⟨h₄, h₅⟩ := h₂' h'
      rw [if_neg ((isInward_iff_not hw'.1.symm).1 h₄)] at h₃
      exact hM ▸ h₃ ▸ h₅
    · obtain ⟨h₄, h₅⟩ := h₁' ((isInward_iff_not hwe.1.symm).2 h')
      rw [if_pos h₄] at h₃
      exact hM ▸ h₃ ▸ h₅
  -- the crossings around the point of the smaller tree
  have hcr {e b} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hwe : IsWallEdge S e.1 e.2)
      (hb : b = true → e.1 ∈ A) : cutVertex l u (e, b) ∈ M :=
    (hM₁ _).2 (.inr ⟨_, ⟨he, hwe, hb⟩, rfl⟩)
  obtain ⟨⟨hu₁, hu₁'⟩, hu₂, hu₂'⟩ := h.isWallEdge_upper hl hz hzv
  obtain ⟨⟨hu₃, hu₃'⟩, hu₄, hu₄'⟩ := h.isWallEdge_upper hl' hz hzv'
  have a₁ : IsAhead S₂ M (l (z, v)) (u (z, l (z, v))) := isAhead_of_isWallEdge
    (hcr (b := false) hl hzv (by simp)) (hcr (b := true) hl hzv fun _ => hz) hu₂.symm (hu₂'.2 hi₁)
  have a₃ : IsAhead S₂ M (u (z, l (z, v'))) (l (z, v')) := isAhead_of_isWallEdge
    (hcr (b := true) hl' hzv' fun _ => hz) (hcr (b := false) hl' hzv' (by simp)) hu₄
      ((isInward_iff_not hu₄.1.symm).2 fun h => hi₂ (hu₄'.1 h))
  have a₂ : IsAhead S₂ M (u (z, l (z, v))) (u (z, l (z, v'))) := by
    have hzM : z ∉ M := fun h' => by
      rcases (hM₁ z).1 h' with ⟨x, hx⟩ | ⟨g, hg, h'⟩
      exacts [h.notMem z hz x hx, h.crossing_notMem hg (h' ▸ h.left.mem_vertices hz)]
    have hne : u (z, l (z, v)) ≠ u (z, l (z, v')) := fun h' => hvv (Prod.mk.inj (Prod.mk.inj
      (h.injOn_cutVertex (x₁ := ((z, v), true)) (x₂ := ((z, v'), true)) ⟨hl, hzv, fun _ => hz⟩
        ⟨hl', hzv', fun _ => hz⟩ h')).1).2
    have hm₁ := hcr (b := true) hl hzv fun _ => hz
    have hm₂ := hcr (b := true) hl' hzv' fun _ => hz
    refine ⟨[z], ⟨by simp [hne, hu₁.1, hu₃.1.symm], by simpa using ⟨hu₁, hu₃.symm⟩, ?_⟩, ?_⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.head?_cons, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some.injEq, true_or, or_true, iff_true, hne]
      exact ⟨hm₁, iff_of_false hzM (by simp [hu₁.1, hu₃.1]), hm₂⟩
    · refine List.isChain_cons_cons.2 ⟨(isInward_iff_not hu₁.1.symm).2 fun h' => ?_,
        List.isChain_pair.2 (hu₃'.2 ((isInward_iff_not hzv'.1.symm).2 hi₂))⟩
      exact (isInward_iff_not hzv.1).1 hi₁ (hu₁'.1 h')
  -- the next crossings outside of the larger tree
  obtain ⟨f, hf, hwf, -, hvf, h₃, -⟩ := h.exists_isAhead hl' hzv'
  obtain ⟨hif, haf⟩ := h₃ ((isInward_iff_not hzv'.1.symm).2 hi₂)
  obtain ⟨e, he, hwe, -, hve, -, h₄⟩ := h.exists_isAhead hl hzv
  obtain ⟨hie, hae⟩ := h₄ hi₁
  rw [← hM] at haf hae
  have hie' : ¬ IsInward S e.1 e.2 := (isInward_iff_not hwe.1.symm).1 hie
  have hvz : Relation.ReflTransGen (IsWallStep S) v z := hsymm (.single (hstep hl hzv hz))
  have hvz' : Relation.ReflTransGen (IsWallStep S) v' z := hsymm (.single (hstep hl' hzv' hz))
  have hez := (hsymm hve).trans hvz
  have hfz := (hsymm hvf).trans hvz'
  have hlab {e} (he : e ∈ (a, y) :: c ++ [(a, x)]) (hwe : IsWallEdge S e.1 e.2) :
      ∃ w, S₂.label {l e} = some ⟨2, w⟩ := by
    obtain ⟨w, hw⟩ := hwe.2
    exact ⟨w, (h.label_cutVertex (g := (e, false)) ⟨he, hwe, by simp⟩).trans hw⟩
  have hright {e} (he : e ∈ (a, y) :: c ++ [(a, x)]) (h' : IsAhead S₂ M (l (z, v')) (l e)) :
      e = f := by
    obtain ⟨w, hw⟩ := hlab hl' hzv'
    exact h.lower.injOn he hf (h'.right_unique hS₂.1 hM₂ hw haf)
  have hleft {f} (hf : f ∈ (a, y) :: c ++ [(a, x)]) (h' : IsAhead S₂ M (l f) (l (z, v))) :
      f = e := by
    obtain ⟨w, hw⟩ := hlab hl hzv
    exact h.lower.injOn hf he (h'.left_unique hS₂.1 hM₂ hw hae)
  have hiff (g : (ℕ × ℕ) × Bool) : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g ∧
      Relation.ReflTransGen (IsWallStep S) g.1.2 z ↔ g = (e, false) ∨ g.1 = (z, v) ∨
        g.1 = (z, v') ∨ g = (f, false) := by
    constructor
    · rintro ⟨⟨hg, hwg, hgA⟩, hgz⟩
      by_cases hA : g.1.1 ∈ A
      · have h' := h₁ hg hwg hA hgz
        split_ifs at h' <;> simp [h']
      · have h' := h₂ hg hwg hA hgz
        have hb : g.2 = false := by simpa using mt hgA hA
        split_ifs at h'
        · exact .inr (.inr (.inr (Prod.ext (hright hg h') hb)))
        · exact .inl (Prod.ext (hleft hg h') hb)
    · rcases g with ⟨g, b⟩
      rintro (h' | rfl | rfl | h')
      · cases h'
        exact ⟨⟨he, hwe, by simp⟩, hez⟩
      · exact ⟨⟨hl, hzv, fun _ => hz⟩, hvz⟩
      · exact ⟨⟨hl', hzv', fun _ => hz⟩, hvz'⟩
      · cases h'
        exact ⟨⟨hf, hwf, by simp⟩, hfz⟩
  by_cases hfA : f.1 ∈ A
  · have hf' := h₁ hf hwf hfA hfz
    rw [if_pos hif] at hf'
    subst hf'
    refine ⟨[((z, v), false), ((z, v), true), ((z, v'), true), ((z, v'), false)], fun g => ?_,
      by simpa [cutVertex] using ⟨a₁, a₂, a₃⟩, ?_⟩
    · rw [hiff, ← hleft hl' haf]
      rcases g with ⟨g, b⟩
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h' | h' | h' | h') <;> cases h' <;> simp
      · rintro (h' | rfl | rfl | h')
        · cases h'
          simp
        · cases b <;> simp
        · cases b <;> simp
        · cases h'
          simp
    · rw [if_pos ⟨_, rfl, _, rfl, haf⟩]
      simp [crossingType, hz, hi₁, hi₂]
  · have heA : e.1 ∉ A := fun heA => by
      have he' := h₁ he hwe heA hez
      rw [if_neg hie'] at he'
      exact hfA (hright hl (he' ▸ hae) ▸ hz)
    refine ⟨[(e, false), ((z, v), false), ((z, v), true), ((z, v'), true), ((z, v'), false),
      (f, false)], fun g => ?_, by simpa [cutVertex] using ⟨hae, a₁, a₂, a₃, haf⟩, ?_⟩
    · rw [hiff]
      rcases g with ⟨g, _ | _⟩ <;> simp
    · rw [if_neg]
      · simp [crossingType, hz, hi₁, hi₂, hfA, hif, hie', heA]
      · rintro ⟨p, hp, q, hq, h'⟩
        obtain rfl : l e = p := Option.some.inj hp
        obtain rfl : l f = q := Option.some.inj hq
        obtain ⟨w, hw⟩ := hlab hf hwf
        have hff := (h.isAhead_line hM hf hfA hwf).2.2.1 hif
        exact h.lower.notMem e he (h'.right_unique hS₂.1 hM₂ hw hff ▸
          h.right.mem_vertices ((h.lower_contour.mem_iff f).1 hf).1)

/-- A wall leaves a point of a line through the lower row. -/
theorem AreRings.exists_of_line {z : LineLabel P E} (hp : S.label {p} = some ⟨1, z⟩)
    (hw : IsWallEdge S₂ p q) : ∃ e ∈ (a, y) :: c ++ [(a, x)], IsWallEdge S e.1 e.2 ∧ e.1 = p ∧
      l e = q := by
  have hpS : p ∈ S.vertices := mem_faces.2 (by rw [hp]; rfl)
  have hpB : p ∈ B := (h.mem_iff p).2 (.inr ⟨z, hp⟩)
  have hB {q} (hq : q ∈ S.vertices) : ¬ IsWallEdge S₁ p q := fun h' => by
    obtain ⟨h', hc⟩ := (h.lower.isWallEdge_iff_of_mem hpS hq).1 h'
    exact hc _ ((h.lower_contour.mem_iff (p, q)).2 ⟨hpB, fun hB => h.not_isWallEdge _ hpB _ hB h',
      mem_faces.2 (by rw [h'.2.choose_spec]; rfl)⟩) rfl
  rcases (h.upper.mem_vertices_iff q).1 (mem_vertices_of_mem (mem_faces.2
    (by rw [hw.2.choose_spec]; rfl)) (by simp)) with hq | ⟨g, hg, rfl⟩
  · have hw₁ := ((h.upper.isWallEdge_iff_of_mem (h.lower.mem_vertices hpS) hq).1 hw).1
    obtain ⟨e, he, rfl⟩ := ((h.lower.mem_vertices_iff q).1 hq).resolve_left fun h' => hB h' hw₁
    obtain ⟨h', hw'⟩ := (h.lower.isWallEdge_iff e he p).1 hw₁.symm
    refine ⟨e, he, hw', (h'.resolve_right fun h' => ?_).symm, rfl⟩
    exact ((h.lower_contour.mem_iff e).1 he).2.1 (h' ▸ hpB)
  · obtain ⟨h', hw'⟩ := (h.upper.isWallEdge_iff g hg p).1 hw.symm
    have hgA := ((h.upper_contour.mem_iff g).1 hg).1
    rcases h' with rfl | rfl
    exacts [(h.notMem _ hgA z hp).elim, (hB (h.left.mem_vertices hgA) hw'.symm).elim]

/-- The strand at a crossing. -/
theorem AreRings.strand_cutVertex (hl : HasStrands S ((a, y) :: c ++ [(a, x)]) l X)
    (hu : HasStrands S₁ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u X)
    (hg : IsCrossing S A ((a, y) :: c ++ [(a, x)]) g) {w : WallLabel P}
    (hw : S.label {g.1.1, g.1.2} = some ⟨2, w⟩) :
    (cutVertex l u g ∈ upperRow S d u ↔ g.2 = true) ∧ ∃ h h', X (cutVertex l u g) =
      .inr (⟨w, h, h'⟩, if (crossingType S A g).2.1 then 1 else -1) := by
  classical
  obtain ⟨⟨e, b⟩, hc, hwe, hA⟩ := g, hg
  cases b
  · refine ⟨iff_of_false (fun h' => ?_) (by simp), ?_⟩
    · obtain ⟨f, hf, h' | ⟨h', ⟨x, hx⟩, -⟩⟩ := mem_upperRow.1 h'
      · exact h.upper.notMem f (by simp [hf]) (h' ▸ (h.lower.mem_vertices_iff _).2
          (.inr ⟨e, hc, rfl⟩))
      · exact h.lower.notMem e hc (mem_faces.2 (by rw [show l e = f.2 from h', hx]; rfl))
    · simpa [crossingType, cutVertex] using hl e hc w hw
  · obtain ⟨hd, hw₁⟩ := h.mem_upper hc (hA rfl) hwe
    refine ⟨iff_of_true (mem_upperRow.2 ⟨_, hd, .inl rfl⟩) rfl, ?_⟩
    have h' := hu (e.1, l e) (by simp [hd]) w ((h.lower.label_new e hc).2.1.trans hw)
    have hi : IsInward S₁ e.1 (l e) ↔ IsInward S e.1 e.2 := by
      rw [isInward_iff_not hw₁.1, isInward_iff_not hwe.1]
      exact not_congr (h.lower.isInward_iff e hc hwe).1
    simpa [crossingType, cutVertex, hi] using h'

/-- **The words of the walls for the rows around two trees.** -/
theorem AreRings.exists_hasWords (hl : HasStrands S ((a, y) :: c ++ [(a, x)]) l X)
    (hu : HasStrands S₁ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u X) :
    ∃ N, HasWords S₂ (rowMarks S₂ fun b => if b then upperRow S d u else
      lowerRow S t ((a, y) :: c ++ [(a, x)]) l)
        (fun v => (decide (v ∈ upperRow S d u), X v)) N := by
  choose K h₁ h₂ h₃ using fun z : {z // z ∈ A ∧ ∃ w, S.label {z} = some ⟨2, w⟩} =>
    h.exists_word rfl z.2.1 z.2.2.choose_spec
  have hK {z g} (hg : g ∈ K z) := ((h₁ z g).1 hg).1
  refine ⟨Set.range fun z => (K z).map (cutVertex l u), ?_, fun q => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine List.Nodup.map_on (fun g hg g' hg' h' => h.injOn_cutVertex (hK hg) (hK hg') h')
      (List.Nodup.of_map (crossingType S A) ?_)
    rw [h₃]
    split_ifs <;> decide
  · rintro ⟨_, ⟨z, rfl⟩, hq⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    exact ⟨h.mem_rowMarks_iff_cutVertex.2 (.inr ⟨g, hK hg, rfl⟩), (hK hg).2.1.2.imp fun w hw =>
      (h.label_cutVertex (hK hg)).trans hw⟩
  · rintro ⟨hq, w, hw⟩
    obtain ⟨g, hg, rfl⟩ := (h.mem_rowMarks_iff_cutVertex.1 hq).resolve_left fun ⟨x, hx⟩ => by
      simp [h.label_line_iff.2 hx] at hw
    obtain ⟨w, hw⟩ := (label_of_isWallEdge h.isDefectSphere.1 hg.2.1.symm).resolve_right
      fun ⟨x, hx⟩ => ((h.lower_contour.mem_iff g.1).1 hg.1).2.1 ((h.mem_iff _).2 (.inr ⟨x, hx⟩))
    obtain ⟨z, hz, hgz⟩ := h.exists_mem _ w hw
    have hzw : ∃ w, S.label {z} = some ⟨2, w⟩ := by
      rcases hgz.cases_tail with rfl | ⟨_, -, h'⟩
      exacts [⟨w, hw⟩, h'.2.2]
    exact ⟨_, ⟨⟨z, hz, hzw⟩, rfl⟩, List.mem_map_of_mem ((h₁ _ g).2 ⟨hg, hgz⟩)⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ q hq hq'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g', hg', h'⟩ := List.mem_map.1 hq'
    obtain rfl := h.injOn_cutVertex (hK hg') (hK hg) h'
    have hz := (Relation.ReflTransGen.stdSymm.symm _ _ ((h₁ z _).1 hg).2).trans ((h₁ z' _).1 hg').2
    rw [Subtype.ext (h.eq_of_mem z z.2.1 z' z'.2.1 z.2.2 hz)]
  · rintro _ ⟨z, rfl⟩
    exact h₂ z
  · rintro _ ⟨z, rfl⟩ hz
    have h₄ := h₃ z
    rw [if_neg hz] at h₄
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · obtain ⟨⟨e, b⟩, hg, hb⟩ := Option.map_eq_some_iff.1 (List.head?_map.symm.trans
        (congrArg List.head? h₄))
      simp only [crossingType, Prod.mk.injEq, decide_eq_false_iff_not] at hb
      obtain ⟨hA, hi, rfl⟩ := hb
      obtain rfl : l e = p := by simpa [hg, cutVertex] using hp
      obtain ⟨he, hw, -⟩ := hK (List.mem_of_mem_head? hg)
      obtain ⟨⟨x, hx⟩, -, -, h₅⟩ := h.isAhead_line rfl he hA hw
      exact ⟨e.1, x, hx, h₅ hi⟩
    · obtain ⟨⟨e, b⟩, hg, hb⟩ : ∃ g, (K z).getLast? = some g ∧
          crossingType S A g = (false, true, false) := Option.map_eq_some_iff.1
        (List.getLast?_map.symm.trans (congrArg List.getLast? h₄))
      simp only [crossingType, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq] at hb
      obtain ⟨hA, hi, rfl⟩ := hb
      obtain rfl : l e = q := by simpa [hg, cutVertex] using hq
      obtain ⟨he, hw, -⟩ := hK (List.mem_of_mem_getLast? hg)
      obtain ⟨⟨x, hx⟩, -, h₅, -⟩ := h.isAhead_line rfl he hA hw
      exact ⟨e.1, x, hx, h₅ hi⟩
  · intro p z q hp hw
    have hp' := h.label_line_iff.1 hp
    obtain ⟨e, he, hw', rfl, rfl⟩ := h.exists_of_line hp' hw
    exact ⟨[e.1], l e, hw'.2.choose,
      (h.isAhead_line rfl he (fun hA => h.notMem _ hA z hp') hw').2.1, List.prefix_rfl,
        (h.label_cutVertex (g := (e, false)) ⟨he, hw', by simp⟩).trans hw'.2.choose_spec⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ w hw hw' hc
    have h₄ : (K z).map (crossingType S A) = (K z').map (crossingType S A) := by
      rw [h₃, h₃, hc]
    have hl {z g} (hg : g ∈ K z)
        (hw : ∀ q ∈ (K z).map (cutVertex l u), S₂.label {q} = some ⟨2, w⟩) :=
      h.strand_cutVertex hl hu (hK hg) ((h.label_cutVertex (hK hg)).symm.trans
        (hw _ (List.mem_map_of_mem hg)))
    refine List.ext_getElem (by simpa using congrArg List.length h₄) fun n hn hn' => ?_
    simp only [List.length_map] at hn hn'
    have h₅ : crossingType S A (K z)[n] = crossingType S A (K z')[n] := by
      simpa [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn'] using congrArg (·[n]?) h₄
    obtain ⟨h₆, _, _, h₇⟩ := hl (List.getElem_mem hn) hw
    obtain ⟨h₆', _, _, h₇'⟩ := hl (List.getElem_mem hn') hw'
    have h₈ : (K z)[n].2 = (K z')[n].2 := congrArg (fun b => b.2.2) h₅
    simp [h₇, h₇', h₅, h₆, h₆', h₈]

end DefectTQFT.RTDefect
