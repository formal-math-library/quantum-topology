/-
The rows around two trees on a decorated sphere have tangent vectors.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.RowPoints

/-!
# Rows around two trees

The new vertices on the edges around two trees of a decorated sphere, with the points of lines
between them, are an upper and a lower row, and the tangent vectors point along the rows.

## Main result

* `DefectTQFT.RTDefect.AreRings.isRowed`: the two rows.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe u v

namespace DefectTQFT.RTDefect

section Lists

variable {α β : Type*} {q : α → Prop} [DecidablePred q] {p m : α → β} {c : List α}

/-- A chain with additional elements before some others. -/
theorem isChain_flatMap {r : β → β → Prop} {e₀ : α}
    (h : ∀ e e', [e, e'] <:+: e₀ :: c →
      if q e' then r (m e) (p e') ∧ r (p e') (m e') else r (m e) (m e')) :
    (m e₀ :: c.flatMap fun e => if q e then [p e, m e] else [m e]).IsChain r := by
  induction c generalizing e₀ with
  | nil => exact .singleton _
  | cons e c ih =>
    have h₁ := h e₀ e ⟨[], c, rfl⟩
    have h₂ := ih (e₀ := e) fun a b hab => h a b (hab.trans ⟨[e₀], [], by simp⟩)
    rw [List.flatMap_cons]
    split_ifs at h₁ ⊢
    · exact List.isChain_cons_cons.2 ⟨h₁.1, List.isChain_cons_cons.2 ⟨h₁.2, h₂⟩⟩
    · exact List.isChain_cons_cons.2 ⟨h₁, h₂⟩

end Lists

/-- The edges around a tree have one end in it. -/
theorem IsContour.ne_of_mem_iff {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {T : List ℕ}
    {c : List (ℕ × ℕ)} {p v : ℕ} (h : IsContour S T c) (hpv : p ∈ T ↔ v ∈ T) :
    ∀ e ∈ c, ({p, v} : Finset ℕ) ≠ {e.1, e.2} := by
  intro e he h'
  obtain ⟨h₁, h₂, -⟩ := (h.mem_iff e).1 he
  have h₃ : e.1 ∈ ({p, v} : Finset ℕ) := h' ▸ Finset.mem_insert_self _ _
  have h₄ : e.2 ∈ ({p, v} : Finset ℕ) := h' ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₃ h₄
  grind

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y p v : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u m : ℕ × ℕ → ℕ} {X : ℕ → StrandLabel P E I}

/-- The strand at a new vertex in a wall has its tangent vector along the row. -/
theorem IsRing.isTangentOf_new (h : IsRing S S' c m) (hX : HasStrands S c m X) {e e' : ℕ × ℕ}
    (he : [e, e'] <:+: c) (hw : IsWallEdge S e.1 e.2) (ε : ℤˣ) :
    IsTangentOf S' (X (m e)) ε (m e) (m e') := by
  have hec : e ∈ c := he.subset (by simp)
  obtain ⟨s, hs, hs'⟩ := h.exists_isStar e e' he hw
  have hi := h.isInward_iff e hec hw
  have hl := h.label_new e hec
  have hr : ¬ IsWallEdge S' (m e) (m e') := not_isWallEdge_of_region (h.exists_region e e' he).1
  obtain ⟨hne, w, hw⟩ := hw
  obtain ⟨h₁, h₂, hX⟩ := hX e hec w hw
  have hn := isInward_iff_not (S := S) hne
  have hn' := isInward_iff_not (S := S) hne.symm
  rw [hw] at hl
  have ho (s : List ℕ) : onWalls S' (m e) (m e' :: s) = onWalls S' (m e) s :=
    List.filter_cons_of_neg (by simpa using hr)
  rw [hX]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨s, by simpa using hs, hl.1, ?_⟩
    rw [ho, hs']
    refine .cons ⟨Finset.pair_comm (m e) e.1 ▸ hl.2.1, ?_⟩ (.cons ⟨hl.2.2, ?_⟩ .nil)
    · by_cases hi' : IsInward S e.1 e.2 <;> simp [hi.1, hn', hi']
    · by_cases hi' : IsInward S e.1 e.2 <;> simp [hi.2, hi']
  · refine ⟨s.reverse, ?_, hl.1, ?_⟩
    · rw [if_neg (by decide)]
      exact hs.of_isRotated (by simpa using List.isRotated_append (l := [m e']) (l' := s))
    · rw [ho, onWalls, List.filter_reverse, ← onWalls, hs']
      refine .cons ⟨hl.2.2, ?_⟩ (.cons ⟨Finset.pair_comm (m e) e.1 ▸ hl.2.1, ?_⟩ .nil)
      · by_cases hi' : IsInward S e.1 e.2 <;> simp [hi.2, hi']
      · by_cases hi' : IsInward S e.1 e.2 <;> simp [hi.1, hn', hi']

/-- The next vertex in a row of strands with the orientation `ε`. -/
def IsRowStep (S : StratifiedComplex (HigherLabel P E) 1) (X : ℕ → StrandLabel P E I) (ε : ℤˣ)
    (p v : ℕ) : Prop :=
  (∃ c, S.label {p, v} = some ⟨3, c⟩) ∧
    ((∀ c, S.label {p} ≠ some ⟨3, c⟩) → IsTangentOf S (X p) ε p v)

namespace AreRings

variable (h : AreRings S I A B a x y t S₁ c l S₂ d u)
  (hX : ∀ p x, S.label {p} = some ⟨1, x⟩ → ∃ h, X p = .inl ⟨x, h⟩)

include h

theorem isDefectSphere_left : IsDefectSphere (higherData P E).adjacency (i := 0) S₁ :=
  isDefectSphere_of_isEdgeCut (D := higherData P E) h.isDefectSphere h.lower.isEdgeCut

theorem isDefectSphere_right : IsDefectSphere (higherData P E).adjacency (i := 0) S₂ :=
  isDefectSphere_of_isEdgeCut (D := higherData P E) h.isDefectSphere_left h.upper.isEdgeCut

/-- Edges in the larger tree and outside of it. -/
theorem label_left (hp : p ∈ S.vertices) (hv : v ∈ S.vertices) (hpv : p ∈ B ↔ v ∈ B) :
    S₁.label {p, v} = S.label {p, v} :=
  h.lower.label_pair p hp v hv (h.lower_contour.ne_of_mem_iff hpv)

/-- Edges in the smaller tree and outside of it. -/
theorem label_right (hp : p ∈ S₁.vertices) (hv : v ∈ S₁.vertices) (hpv : p ∈ A ↔ v ∈ A) :
    S₂.label {p, v} = S₁.label {p, v} :=
  h.upper.label_pair p hp v hv (h.upper_contour.ne_of_mem_iff hpv)

theorem mem_vertices_lower {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) : l e ∈ S₁.vertices :=
  (h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩)

theorem lower_notMem {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) : l e ∉ A :=
  fun h' => h.lower.notMem e he (h.left.mem_vertices h')

theorem label_lower {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) :
    S₂.label {l e} = S.label {e.1, e.2} :=
  (h.upper.label_eq (h.mem_vertices_lower he)).trans (h.lower.label_new e he).1

/-- The ends of the rows. -/
theorem label_end (hv : v = y ∨ v = x) : (∃ r, S₂.label {u (a, l (a, v)), l (a, v)} = some ⟨3, r⟩) ∧
    (∃ r, S₂.label {u (a, l (a, v))} = some ⟨3, r⟩) ∧ ∃ r, S₂.label {l (a, v)} = some ⟨3, r⟩ := by
  have he : (a, v) ∈ (a, y) :: c ++ [(a, x)] := by rcases hv with rfl | rfl <;> simp
  obtain ⟨h₁, -, h₂⟩ := h.upper.label_new (a, l (a, v)) (by rcases hv with rfl | rfl <;> simp)
  rw [h₁, h₂, h.label_lower he, (h.lower.label_new _ he).2.1, and_self, and_self]
  rcases hv with rfl | rfl
  exacts [h.exists_region_right, h.exists_region_left]

include hX

/-- The edge from a point of a line to the trees. -/
theorem exists_tangent {z : LineLabel P E} (hp : S.label {p} = some ⟨1, z⟩) :
    ∃ b ∈ A, p ∉ A ∧ (∃ r, S.label {p, b} = some ⟨3, r⟩) ∧ (∃ r, S.label {b} = some ⟨3, r⟩) ∧
      (∀ b' ∈ B, b' ≠ p → {p, b'} ∈ S.faces → b' = b) ∧
        (∀ e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))], e.2 = p → e.1 = b) ∧
          IsTangentOf S (X p) (S.orient {p}) p b := by
  obtain ⟨b, hb, hr, hB, ht⟩ := h.exists_leaf p z hp
  obtain ⟨hz, hXp⟩ := hX p z hp
  have hpA : p ∉ A := fun h' => h.notMem p h' z hp
  have hpB : p ∈ B := (h.mem_iff _).2 (.inr ⟨z, hp⟩)
  have hf := (hB b (h.mem_right hb) (ne_of_mem_of_not_mem hb hpA)).2 rfl
  refine ⟨b, hb, hpA, exists_label_pair h.isDefectSphere hf hr, hr,
    fun b' hb' hne hf => (hB b' hb' hne).1 hf, ?_, hXp ▸ ht hz⟩
  rintro e he rfl
  obtain ⟨h₁, -, h₂⟩ := (h.upper_contour.mem_iff e).1 he
  have h₃ := h.mem_right h₁
  refine (hB e.1 h₃ (ne_of_mem_of_not_mem h₁ hpA)).1 (mem_faces.2 ?_)
  rw [Finset.pair_comm, ← h.label_left (h.right.mem_vertices h₃) (h.right.mem_vertices hpB)
    (iff_of_true h₃ hpB)]
  exact mem_faces.1 h₂

/-- Around the larger tree there is another edge at the same point of a line before the one to its
neighbour `t`. -/
theorem isNext_lower {z : LineLabel P E} (hp : S.label {p} = some ⟨1, z⟩) {e : ℕ × ℕ}
    (he : e ∈ (a, y) :: c ++ [(a, x)]) (hn : IsNext S e (p, t p)) :
    e.1 = p ∧ (∃ r, S.label {p, e.2} = some ⟨3, r⟩) ∧ (∃ r, S.label {p, t p} = some ⟨3, r⟩) ∧
      IsTangentOf S (X p) (S.orient {p}) p (t p) := by
  have hS := h.isDefectSphere
  obtain ⟨b, hb, hpA, hr, -, hB, -, ht⟩ := h.exists_tangent hX hp
  obtain ⟨w, h₁, h₂, h₃, h₄⟩ := h.exists_isTri p z hp b hb
    (mem_faces.2 (by obtain ⟨r, hr⟩ := hr; rw [hr]; rfl))
  have ht := (ht.of_triangle hS h₁.1 h₁.2.1 (not_isWallEdge_of_region hr)
    (not_isWallEdge_of_region h₃)).of_triangle hS h₂.1 h₂.2.1 (not_isWallEdge_of_region h₃)
      (not_isWallEdge_of_region h₄)
  rcases hn with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
  · obtain rfl : w = e.2 := h₂.rotate.unique hS.1 (h₅ ▸ h₆).rotate
    exact ⟨h₅, h₃, h₄, ht⟩
  · obtain rfl : w = e.1 := h₂.rotate.unique hS.1 (h₅ ▸ h₆).rotate.rotate
    have h₇ := h₂.1
    have h₈ := h₁.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₇ h₈
    refine absurd (hB e.1 ((h.lower_contour.mem_iff e).1 he).1 (Ne.symm h₇.1.1) ?_).symm h₈.2.1
    obtain ⟨r, h₃⟩ := h₃
    exact mem_faces.2 (by rw [h₃]; rfl)

/-- Around the smaller tree there is another edge at the same vertex before the one to a point of a
line. -/
theorem isNext_upper {z : LineLabel P E} {e e' : ℕ × ℕ} (hp : S.label {e'.2} = some ⟨1, z⟩)
    (he : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))])
    (he' : e' ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))]) (hn : IsNext S₁ e e') :
    e.1 = e'.1 ∧ (∃ r, S₁.label {e'.1} = some ⟨3, r⟩) ∧
      (∃ r, S₁.label {e'.1, e'.2} = some ⟨3, r⟩) ∧
        IsTangentOf S (X e'.2) (S.orient {e'.2}) e'.2 e'.1 := by
  obtain ⟨b, hb, hpA, hr, hr', -, hD, ht⟩ := h.exists_tangent hX hp
  obtain rfl := hD e' he' rfl
  refine ⟨hn.elim And.left fun h' => ?_, ?_, ?_, ht⟩
  · have := h'.2.1
    simp [hD e he h'.1] at this
  · rwa [h.lower.label_eq (h.left.mem_vertices hb)]
  · rwa [h.label_left (h.left.mem_vertices hb) (mem_faces.2 (by rw [hp]; rfl))
      (iff_of_true (h.mem_right hb) ((h.mem_iff _).2 (.inr ⟨z, hp⟩))), Finset.pair_comm]

/-- The lower row. -/
theorem isChain_lower (hl : HasStrands S ((a, y) :: c ++ [(a, x)]) l X) :
    (u (a, l (a, y)) :: lowerRow S t ((a, y) :: c ++ [(a, x)]) l ++ [u (a, l (a, x))]).IsChain
      (IsRowStep S₂ X (-1)) := by
  classical
  have ha : ¬ ∃ x, S.label {a} = some ⟨1, x⟩ := fun ⟨z, hz⟩ => h.notMem a h.mem_left z hz
  have key := isChain_flatMap (q := fun e : ℕ × ℕ =>
    (∃ x, S.label {e.1} = some ⟨1, x⟩) ∧ S.orient {e.1} ≠ 1 ∧ e.2 = t e.1) (p := Prod.fst) (m := l)
    (c := c ++ [(a, x)]) (r := IsRowStep S₂ X (-1)) (e₀ := (a, y)) fun e e' hee => ?_
  · have h₁ := h.label_end (.inl rfl)
    have h₂ := h.label_end (.inr rfl)
    have hrow : lowerRow S t ((a, y) :: c ++ [(a, x)]) l =
        l (a, y) :: (c.flatMap fun e => if (∃ x, S.label {e.1} = some ⟨1, x⟩) ∧
          S.orient {e.1} ≠ 1 ∧ e.2 = t e.1 then [e.1, l e] else [l e]) ++ [l (a, x)] := by
      simp [lowerRow, ha]
    rw [List.flatMap_append, List.flatMap_singleton, if_neg fun h => ha h.1] at key
    rw [hrow, List.isChain_append]
    refine ⟨List.isChain_cons_cons.2 ⟨⟨h₁.1, fun h' => ?_⟩, key⟩, .singleton _, fun p hp v hv => ?_⟩
    · obtain ⟨r, hr⟩ := h₁.2.1
      exact absurd hr (h' r)
    · obtain rfl : l (a, x) = p := by
        rw [← List.cons_append, List.getLast?_concat] at hp
        exact Option.some.inj hp
      obtain rfl : u (a, l (a, x)) = v := by simpa using hv
      refine ⟨Finset.pair_comm (u (a, l (a, x))) _ ▸ h₂.1, fun h' => ?_⟩
      obtain ⟨r, hr⟩ := h₂.2.2
      exact absurd hr (h' r)
  · have hn : IsNext S e e' :=
      List.isChain_pair.1 ((chain_coe_iff.1 h.lower_contour.chain).1.infix hee)
    have he : e ∈ (a, y) :: c ++ [(a, x)] := hee.subset (by simp)
    have he' : e' ∈ (a, y) :: c ++ [(a, x)] := hee.subset (by simp)
    split_ifs with hq
    · obtain ⟨⟨z, hz⟩, ho, ht⟩ := hq
      obtain ⟨p, v⟩ := e'
      simp only at hz ho ht ⊢
      subst ht
      obtain ⟨rfl, h₂, h₃, h₄⟩ := h.isNext_lower hX hz he hn
      have hpA : e.1 ∉ A := fun h' => h.notMem _ h' z hz
      have hp : e.1 ∈ S₁.vertices := h.lower.mem_vertices (mem_faces.2 (by rw [hz]; rfl))
      have key {e' : ℕ × ℕ} (he' : e' ∈ (a, y) :: c ++ [(a, x)]) (hp : e'.1 = e.1) :
          S₂.label {e.1, l e'} = S.label {e.1, e'.2} := by
        rw [h.label_right ‹_› (h.mem_vertices_lower he') (iff_of_false hpA (h.lower_notMem he')),
          ← hp]
        exact (h.lower.label_new e' he').2.1
      refine ⟨⟨?_, fun h' => ?_⟩, ?_, fun _ => ?_⟩
      · rwa [Finset.pair_comm, key he rfl]
      · obtain ⟨r, hr⟩ := h₂
        exact absurd ((h.label_lower he).trans hr) (h' r)
      · rwa [key he' rfl]
      · rw [(Int.units_eq_one_or _).resolve_left ho] at h₄
        exact h.upper.isTangentOf_of_ne I _ _ _ _ (h.upper_contour.ne_of_mem_iff
          (iff_of_false hpA (h.lower_notMem he'))) ((h.lower.isTangentOf I _ _ _ he').1 h₄)
    · refine ⟨?_, fun hr => ?_⟩
      · rw [h.label_right (h.mem_vertices_lower he) (h.mem_vertices_lower he')
          (iff_of_false (h.lower_notMem he) (h.lower_notMem he'))]
        exact (h.lower.exists_region e e' hee).1
      · rw [h.label_lower he] at hr
        obtain ⟨h₁, h₂, h₃⟩ := (h.lower_contour.mem_iff e).1 he
        have hw := (isWallEdge_or_exists_region (D := higherData P E) (ne_of_mem_of_not_mem h₁ h₂)
          h₃).resolve_right fun ⟨r, h'⟩ => hr r h'
        exact h.upper.isTangentOf_of_ne I _ _ _ _ (h.upper_contour.ne_of_mem_iff
          (iff_of_false (h.lower_notMem he) (h.lower_notMem he')))
            (h.lower.isTangentOf_new hl hee hw _)

/-- The upper row. -/
theorem isChain_upper (hu : HasStrands S₁ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u X) :
    (u (a, l (a, y)) :: upperRow S d u ++ [u (a, l (a, x))]).IsChain (IsRowStep S₂ X 1) := by
  classical
  have hlx : S.label {l (a, x)} = none := Option.not_isSome_iff_eq_none.1
    (h.lower.notMem (a, x) (by simp))
  have key := isChain_flatMap (q := fun e : ℕ × ℕ =>
    (∃ x, S.label {e.2} = some ⟨1, x⟩) ∧ S.orient {e.2} = 1) (p := Prod.snd) (m := u)
    (c := d ++ [(a, l (a, x))]) (r := IsRowStep S₂ X 1) (e₀ := (a, l (a, y))) fun e e' hee => ?_
  · rwa [List.flatMap_append, List.flatMap_singleton, if_neg (by simp [hlx])] at key
  have hn : IsNext S₁ e e' :=
    List.isChain_pair.1 ((chain_coe_iff.1 h.upper_contour.chain).1.infix hee)
  have he : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))] := hee.subset (by simp)
  have he' : e' ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))] := hee.subset (by simp)
  obtain ⟨h₁, h₂, h₃⟩ := (h.upper_contour.mem_iff e).1 he
  split_ifs with hq
  · obtain ⟨⟨z, hz⟩, ho⟩ := hq
    obtain ⟨h₄, h₅, h₆, h₇⟩ := h.isNext_upper hX hz he he' hn
    refine ⟨⟨(h.upper.exists_region e e' hee).2 h₄, fun h' => ?_⟩, ?_, fun _ => ?_⟩
    · obtain ⟨r, hr⟩ := exists_label_pair h.isDefectSphere_left (Finset.pair_comm e.1 e.2 ▸ h₃)
        (h₄ ▸ h₅)
      rw [Finset.pair_comm] at hr
      exact absurd ((h.upper.label_new e he).1.trans hr) (h' r)
    · rwa [Finset.pair_comm, (h.upper.label_new e' he').2.2]
    · rw [ho] at h₇
      exact (h.upper.isTangentOf I _ _ _ he').2 (h.lower.isTangentOf_of_ne I _ _ _ _
        (h.lower_contour.ne_of_mem_iff (iff_of_true ((h.mem_iff _).2 (.inr ⟨z, hz⟩))
          (h.mem_right ((h.upper_contour.mem_iff e').1 he').1))) h₇)
  · refine ⟨(h.upper.exists_region e e' hee).1, fun hr => ?_⟩
    rw [(h.upper.label_new e he).1] at hr
    exact h.upper.isTangentOf_new hu hee ((isWallEdge_or_exists_region (D := higherData P E)
      (ne_of_mem_of_not_mem h₁ h₂) h₃).resolve_right fun ⟨r, h'⟩ => hr r h') _

end AreRings

/-- **Rows around two trees.** -/
theorem AreRings.isRowed (h : AreRings S I A B a x y t S₁ c l S₂ d u)
    (hl : HasStrands S ((a, y) :: c ++ [(a, x)]) l X)
    (hu : HasStrands S₁ ((a, l (a, y)) :: d ++ [(a, l (a, x))]) u X)
    (hX : ∀ p x, S.label {p} = some ⟨1, x⟩ → ∃ h, X p = .inl ⟨x, h⟩) :
    IsRowed S₂ (u (a, l (a, y))) (u (a, l (a, x)))
      (fun b => if b then upperRow S d u else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) X := by
  have h₁ := h.isChain_lower hX hl
  have h₂ := h.isChain_upper hX hu
  refine ⟨h.isDefectSphere_right, h.nodup_rows, ?_, fun b => ?_, fun b p v hpv => ?_,
    fun p z hp => h.mem_row hp, fun p v hpv => h.exists_mem_row hpv⟩
  · simpa using ⟨(h.label_end (.inl rfl)).2.1, (h.label_end (.inr rfl)).2.1⟩
  · cases b
    exacts [h₁.imp fun _ _ h => h.1, h₂.imp fun _ _ h => h.1]
  · cases b
    · exact (List.isChain_pair.1 (h₁.infix (hpv.trans ⟨[_], [], by simp; rfl⟩))).2
    · exact (List.isChain_pair.1 (h₂.infix (hpv.trans ⟨[_], [], by simp; rfl⟩))).2

end DefectTQFT.RTDefect

end
