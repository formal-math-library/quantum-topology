/-
The points of the rows around two trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.TreeMarks

/-!
# The points of the rows around two trees

The rows around two trees on a decorated sphere have no point twice, they contain all points of
lines, each in the row of its sign, and they meet all walls.

## Main results

* `DefectTQFT.RTDefect.AreRings.mem_row`: the points of lines.
* `DefectTQFT.RTDefect.AreRings.exists_mem_row`: points of all walls.
* `DefectTQFT.RTDefect.AreRings.nodup_rows`: the points are different.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

/-- Neighbours in a wall remain joined in this wall when edges are cut. -/
theorem reflTransGen_isWallEdge {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1}
    {B : Set (Finset ℕ)} (h : Relation.ReflTransGen (IsEdgeCut B) S S') {v w : ℕ}
    (hvw : IsWallEdge S v w) : Relation.ReflTransGen (IsWallEdge S') v w := by
  induction h with
  | refl => exact .single hvw
  | @tail T _ _ h ih =>
    obtain ⟨a, b, m, hab, he, -, hm, rfl⟩ := h
    refine ih.lift' id fun v w hvw => ?_
    obtain ⟨hne, c, hc⟩ := id hvw
    by_cases h : ({v, w} : Finset ℕ) = {a, b}
    · have key {x : ℕ} (hx : x ∈ ({v, w} : Finset ℕ)) : IsWallEdge (T.starEdge a b m) m x :=
        (isWallEdge_starEdge_iff hab he hm).2 ⟨by simpa [h] using hx, c, h ▸ hc⟩
      have hv := key (x := v) (by simp)
      exact .head ⟨hv.1.symm, Finset.pair_comm m v ▸ hv.2⟩ (.single (key (by simp)))
    · have hf : {v, w} ∈ T.faces := mem_faces.2 (by rw [hc]; rfl)
      refine .single (show IsWallEdge (T.starEdge a b m) v w from ⟨hne, c, ?_⟩)
      rw [label_starEdge, starLabel, if_neg, starParent_of_notMem (notMem_of_mem_faces hm hf), hc]
      exact fun h' => h (Finset.eq_of_subset_of_card_le h'
        (by rw [Finset.card_pair hab, Finset.card_pair hne])).symm

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S S' S₁ S₂ : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y : ℕ} {t : ℕ → ℕ}
  {c d : List (ℕ × ℕ)} {l u m : ℕ × ℕ → ℕ}

/-- A ring is a finer triangulation. -/
theorem IsRing.isFiner (h : IsRing S S' c m) : IsFiner S S' := by
  have := h.isEdgeCut
  clear h
  induction this with
  | refl => exact .refl S
  | tail _ h ih =>
    obtain ⟨a, b, w, hab, he, -, hw, rfl⟩ := h
    exact ih.trans (isFiner_starEdge hab he hw)

section Rings

variable (h : AreRings S I A B a x y t S₁ c l S₂ d u)
include h

/-- All points of lines are in the row of their sign. -/
theorem AreRings.mem_row {p : ℕ} {z : LineLabel P E} (hp : S₂.label {p} = some ⟨1, z⟩) :
    p ∈ if decide (S₂.orient {p} = 1) = true then upperRow S d u
      else lowerRow S t ((a, y) :: c ++ [(a, x)]) l := by
  have hF := h.lower.isFiner.trans h.upper.isFiner
  have hpS := hF.mem_of_line p z hp
  rw [hF.label_eq p hpS] at hp
  rw [hF.orient_eq p hpS]
  split_ifs with ho
  · refine (h.mem_row_of_line hp).resolve_right fun h' => ?_
    obtain ⟨e, he, rfl | ⟨rfl, -, h', -⟩⟩ := mem_lowerRow.1 h'
    · exact h.lower.notMem e he hpS
    · exact h' (of_decide_eq_true ho)
  · refine (h.mem_row_of_line hp).resolve_left fun h' => ?_
    obtain ⟨e, he, rfl | ⟨rfl, -, h'⟩⟩ := mem_upperRow.1 h'
    · exact h.upper.notMem e (by simp [he]) (h.lower.mem_vertices hpS)
    · exact ho (decide_eq_true h')

/-- The rows meet all walls. -/
theorem AreRings.exists_mem_row {v w : ℕ} (hw : IsWallEdge S₂ v w) : ∃ (p : ℕ) (b : Bool),
    p ∈ (if b then upperRow S d u else lowerRow S t ((a, y) :: c ++ [(a, x)]) l) ∧
      (∀ c, S₂.label {p} ≠ some ⟨3, c⟩) ∧ Relation.ReflTransGen (IsWallEdge S₂) v p := by
  have hS := h.isDefectSphere
  have hS₂ := isDefectSphere_of_isEdgeCut (isDefectSphere_of_isEdgeCut hS h.lower.isEdgeCut)
    h.upper.isEdgeCut
  have ne {i j : Fin 4} {z z'} (hij : i ≠ j) {q : Finset ℕ} (hq : S₂.label q = some ⟨i, z⟩) :
      S₂.label q ≠ some ⟨j, z'⟩ := fun h => hij (Sigma.mk.inj (Option.some.inj (hq.symm.trans h))).1
  obtain ⟨z, hz⟩ | ⟨z, hz⟩ := label_of_isWallEdge hS₂.1 hw
  · have hv : v ∈ S₂.vertices := mem_faces.2 (by rw [hz]; rfl)
    rw [h.upper.mem_vertices_iff, h.lower.mem_vertices_iff] at hv
    obtain (hv | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩ := hv
    · rw [(h.lower.isFiner.trans h.upper.isFiner).label_eq v hv] at hz
      obtain ⟨r, hr, hvr⟩ := h.exists_mem v z hz
      obtain ⟨z', hz'⟩ : ∃ w, S.label {r} = some ⟨2, w⟩ := by
        obtain rfl | ⟨_, -, -, -, h⟩ := hvr.cases_tail
        · exact ⟨z, hz⟩
        · exact h
      obtain ⟨q, _, -, hq, -⟩ := exists_wallEdges hS.1 hz'
      have hrq : IsWallEdge S r q := (hq q).2 (.inl rfl)
      have he : (r, q) ∈ (a, y) :: c ++ [(a, x)] := (h.lower_contour.mem_iff _).2
        ⟨h.mem_right hr, fun hq => h.not_isWallEdge r (h.mem_right hr) q hq hrq,
          mem_faces.2 (by rw [hrq.2.choose_spec]; rfl)⟩
      obtain ⟨⟨b, hb⟩, hl⟩ := h.mem_rowMarks_iff.2 (.inr ⟨_, he, hrq, .inl rfl⟩)
      refine ⟨_, b, hb, hl, (hvr.lift' id fun _ _ h' => ?_).trans
        (reflTransGen_isWallEdge h.upper.isEdgeCut (h.mem_upper he hr hrq).2)⟩
      exact (reflTransGen_isWallEdge h.lower.isEdgeCut h'.1).lift' id fun _ _ =>
        reflTransGen_isWallEdge h.upper.isEdgeCut
    · exact ⟨_, false, mem_lowerRow.2 ⟨e, he, .inl rfl⟩, fun c => ne (by decide) hz, .refl⟩
    · refine ⟨_, true, mem_upperRow.2 ⟨e, ?_, .inl rfl⟩, fun c => ne (by decide) hz, .refl⟩
      have key {z : ℕ} (hz' : (a, z) ∈ (a, y) :: c ++ [(a, x)])
          (hr : ∃ c, S.label {a, z} = some ⟨3, c⟩) : e ≠ (a, l (a, z)) := by
        rintro rfl
        obtain ⟨c, hc⟩ := hr
        exact ne (by decide) hz ((h.upper.label_new _ he).1.trans
          ((h.lower.label_new _ hz').2.1.trans hc))
      simpa [key (z := y) (by simp) h.exists_region_right,
        key (z := x) (by simp) h.exists_region_left] using he
  · exact ⟨v, _, h.mem_row hz, fun c => ne (by decide) hz, .refl⟩

/-- A point of a line has one neighbour in the smaller tree, which lies in a region. -/
theorem AreRings.exists_neighbour {p : ℕ} {z : LineLabel P E} (hp : S.label {p} = some ⟨1, z⟩) :
    ∃ b, (∃ c, S.label {b} = some ⟨3, c⟩) ∧
      ∀ e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))], e.2 = p → e.1 = b := by
  obtain ⟨b, -, hc, hb, -⟩ := h.exists_leaf p z hp
  refine ⟨b, hc, fun e he he' => ?_⟩
  obtain ⟨hA, hA', hf⟩ := (h.upper_contour.mem_iff e).1 he
  rw [mem_faces, h.lower.label_pair e.1 (h.left.mem_vertices hA) e.2
    (he' ▸ mem_faces.2 (by rw [hp]; rfl)) fun g hg h' => h.lower.notMem_faces g hg (h' ▸ hf), he',
    Finset.pair_comm] at hf
  exact (hb e.1 (h.mem_right hA) fun h => hA' (he'.trans h.symm ▸ hA)).1 hf

/-- No point is twice in the rows. -/
theorem AreRings.nodup_rows : (u (a, l (a, y)) :: u (a, l (a, x)) ::
    (lowerRow S t ((a, y) :: c ++ [(a, x)]) l ++ upperRow S d u)).Nodup := by
  have hd := h.upper_contour.nodup
  rw [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or,
    List.nodup_append] at hd
  obtain ⟨⟨h₀, h₁⟩, hd, -, h₂⟩ := hd
  have hdU {e : ℕ × ℕ} (he : e ∈ d) : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))] := by simp [he]
  have hS {v : ℕ} (hv : ∃ z, S.label {v} = some ⟨1, z⟩) : v ∈ S.vertices ∧ v ∈ S₁.vertices :=
    have hv := mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hv.choose_spec⟩)
    ⟨hv, h.lower.mem_vertices hv⟩
  have hlow {v : ℕ} (hv : v ∈ lowerRow S t ((a, y) :: c ++ [(a, x)]) l) : v ∈ S₁.vertices := by
    obtain ⟨e, he, rfl | ⟨rfl, hz, -⟩⟩ := mem_lowerRow.1 hv
    · exact (h.lower.mem_vertices_iff _).2 (.inr ⟨e, he, rfl⟩)
    · exact (hS hz).2
  have hu {e : ℕ × ℕ} (he : e ∈ (a, l (a, y)) :: d ++ [(a, l (a, x))]) (hed : e ∉ d) :
      u e ∉ lowerRow S t ((a, y) :: c ++ [(a, x)]) l ++ upperRow S d u := by
    rw [List.mem_append, not_or, mem_upperRow]
    refine ⟨fun h' => h.upper.notMem e he (hlow h'), ?_⟩
    rintro ⟨e', he', h' | ⟨h', hz, -⟩⟩
    · exact hed (by rwa [h.upper.injOn he (hdU he') h'])
    · exact h.upper.notMem e he (by rw [h']; exact (hS hz).2)
  have hm {q : Prop} {_ : Decidable q} {v w m : ℕ} (h : v ∈ if q then [w, m] else [m]) :
      v = m ∨ v = w ∧ q := by
    split_ifs at h with hq <;> simpa [hq, or_comm] using h
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hu (by simp) fun h => h₂ _ h _ (by simp) rfl,
    List.nodup_append.2 ⟨?_, ?_, ?_⟩⟩⟩
  · rw [List.mem_cons, not_or]
    exact ⟨fun h' => h₁ (h.upper.injOn (by simp) (by simp) h'), hu (by simp) h₀⟩
  · refine List.nodup_flatMap.2 ⟨fun e he => ?_,
      h.lower_contour.nodup.pairwise_of_forall_ne fun e he e' he' hne v hv hv' => ?_⟩
    · split_ifs with hp
      · simpa using fun h' : e.1 = l e => h.lower.notMem e he (h' ▸ (hS hp.1).1)
      · simp
    · beta_reduce at hv hv'
      obtain rfl | ⟨rfl, hz, -, ht⟩ := hm hv <;> obtain h' | ⟨h', hz', -, ht'⟩ := hm hv'
      · exact hne (h.lower.injOn he he' h')
      · exact h.lower.notMem e he (h' ▸ (hS hz').1)
      · exact h.lower.notMem e' he' (h' ▸ (hS hz).1)
      · exact hne (Prod.ext h' (by rw [ht, ht', h']))
  · refine List.nodup_flatMap.2 ⟨fun e he => ?_,
      hd.pairwise_of_forall_ne fun e he e' he' hne v hv hv' => ?_⟩
    · split_ifs with hp
      · simpa using fun h' : e.2 = u e => h.upper.notMem e (hdU he) (h' ▸ (hS hp.1).2)
      · simp
    · beta_reduce at hv hv'
      obtain rfl | ⟨rfl, hz, -⟩ := hm hv <;> obtain h' | ⟨h', hz', -⟩ := hm hv'
      · exact hne (h.upper.injOn (hdU he) (hdU he') h')
      · exact h.upper.notMem e (hdU he) (h' ▸ (hS hz').2)
      · exact h.upper.notMem e' (hdU he') (h' ▸ (hS hz).2)
      · obtain ⟨b, -, hb⟩ := h.exists_neighbour hz.choose_spec
        exact hne (Prod.ext ((hb e (hdU he) rfl).trans (hb e' (hdU he') h'.symm).symm) h')
  · rintro v hv _ hv' rfl
    obtain ⟨e', he', rfl | ⟨rfl, hz', ho'⟩⟩ := mem_upperRow.1 hv'
    · exact h.upper.notMem e' (hdU he') (hlow hv)
    · obtain ⟨e, he, h' | ⟨h', hz, ho, -⟩⟩ := mem_lowerRow.1 hv
      · exact h.lower.notMem e he (h' ▸ (hS hz').1)
      · exact ho (h' ▸ ho')

end Rings

end DefectTQFT.RTDefect
