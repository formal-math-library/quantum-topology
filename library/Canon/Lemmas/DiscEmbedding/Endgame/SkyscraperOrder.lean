/-
The order of the sheets of a skyscraper tree.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperDesign

/-!
# The order of the sheets of a skyscraper tree

The sheet of a word is the image of its model, and what is below it the image of the part under
the levels of the word. Among the words of one length they increase with the position of the
interval of levels. Here we compare an arbitrary word with the first and with the last of the
words of a length that continue it, and locate the regions of longer words.

## Main results

* `DiscEmbedding.SkyscraperTree.sheet_subset_last`,
  `DiscEmbedding.SkyscraperTree.below_first_subset`:
  the last and the first continuation bound all others.
* `DiscEmbedding.SkyscraperTree.disjoint_region_below`,
  `DiscEmbedding.SkyscraperTree.region_subset_of_lower`: regions of inner words.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

theorem bottomRadius_replicate_false (w : List Bool) :
    ∀ k, bottomRadius (List.replicate k false ++ w) = bottomRadius w
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, bottomRadius_cons_false,
      bottomRadius_replicate_false w k]

theorem topRadius_replicate_true (w : List Bool) :
    ∀ k, topRadius (List.replicate k true ++ w) = topRadius w
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, topRadius_cons_true, topRadius_replicate_true w k]

theorem replicate_succ_append (k : ℕ) (b : Bool) (w : List Bool) :
    List.replicate (k + 1) b ++ w = List.replicate k b ++ b :: w := by
  simp [List.replicate_succ']

/-- A word is constant or has a last letter that differs. -/
theorem exists_replicate_or (b : Bool) : ∀ y : List Bool,
    y = List.replicate y.length b ∨ ∃ a k, y = a ++ (!b) :: List.replicate k b
  | [] => Or.inl rfl
  | x :: y => by
    rcases exists_replicate_or b y with h | ⟨a, k, h⟩
    · rcases eq_or_ne x b with rfl | hx
      · exact Or.inl (by rw [List.length_cons, List.replicate_succ, ← h])
      · refine Or.inr ⟨[], y.length, ?_⟩
        rw [List.nil_append, ← h, show (!b) = x by cases x <;> cases b <;> simp_all]
    · exact Or.inr ⟨x :: a, k, by rw [h, List.cons_append]⟩

variable {T : LevelTori ℂ (SolidTorus ℂ)}

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- The sheet of a word: the image of its model. -/
def sheet (w : List Bool) : Set (ℂ × ℂ) := S.emb w '' S.dom w

/-- What is below a word: the image of the part of its model under its levels. -/
def below (w : List Bool) : Set (ℂ × ℂ) := S.emb w '' S.lowDom w

theorem below_subset_sheet (w : List Bool) : S.below w ⊆ S.sheet w :=
  image_mono (S.lowDom_subset_dom w)

theorem isCompact_sheet (w : List Bool) : IsCompact (S.sheet w) :=
  (S.isCompact_dom w).image_of_continuousOn (S.continuousOn_emb w)

theorem below_subset_below_append (y w : List Bool) : S.below w ⊆ S.below (y ++ w) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, (S.lowDom_append hq).1, (S.lowDom_append hq).2⟩

theorem sheet_subset_below (u y y' : List Bool) :
    S.sheet (y ++ false :: u) ⊆ S.below (y' ++ true :: u) := by
  rintro _ ⟨z, hz, rfl⟩
  exact S.emb_mem_lowDom hz

/-- The last continuation of a length is above all others. -/
theorem sheet_subset_last (y : List Bool) : ∀ w,
    S.sheet (y ++ w) ⊆ S.sheet (List.replicate y.length true ++ w) := by
  induction y using List.reverseRecOn with
  | nil => exact fun w => subset_rfl
  | append_singleton y x ih =>
    intro w
    rw [List.length_append, List.length_singleton, replicate_succ_append, List.append_assoc,
      List.singleton_append]
    cases x
    · exact (S.sheet_subset_below w y _).trans (S.below_subset_sheet _)
    · exact ih (true :: w)

/-- The first continuation of a length is below all others. -/
theorem below_first_subset (y : List Bool) : ∀ w,
    S.below (List.replicate y.length false ++ w) ⊆ S.below (y ++ w) := by
  induction y using List.reverseRecOn with
  | nil => exact fun w => subset_rfl
  | append_singleton y x ih =>
    intro w
    rw [List.length_append, List.length_singleton, replicate_succ_append, List.append_assoc,
      List.singleton_append]
    cases x
    · exact ih (false :: w)
    · exact (S.below_subset_sheet _).trans (S.sheet_subset_below w _ y)

/-- The last continuation repeats the whole sheet of a word. -/
theorem mem_dom_last {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom w) (k : ℕ) :
    z ∈ S.dom (List.replicate k true ++ w) ∧
      S.emb (List.replicate k true ++ w) z = S.emb w z := by
  have ht : ‖z.2‖ ≤ topRadius (List.replicate k true ++ w) :=
    (topRadius_replicate_true w k).symm ▸ S.norm_snd_le_of_mem_dom hz
  exact ⟨S.mem_dom_append hz ht, S.emb_append _ _ hz ht⟩

theorem sheet_subset_sheet_last (w : List Bool) (k : ℕ) :
    S.sheet w ⊆ S.sheet (List.replicate k true ++ w) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, (S.mem_dom_last hz k).1, (S.mem_dom_last hz k).2⟩

/-- A band is not below the first continuations of its word. -/
theorem notMem_below_of_band {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.band w) (k : ℕ) :
    S.emb w z ∉ S.below (List.replicate k false ++ w) := by
  rintro ⟨q, hq, he⟩
  obtain rfl := S.eq_of_emb_eq hz.1 (S.lowDom_subset_dom _ hq) he
  have h1 : ‖q.2‖ < bottomRadius (List.replicate k false ++ w) := mem_ball_zero_iff.1 hq.1.2
  rw [bottomRadius_replicate_false] at h1
  exact not_le.2 h1 hz.2

/-- What lies over a cell of a word is in the region. -/
theorem emb_mem_region {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom w) {i : T.Index w}
    (hi : z ∈ S.cell w i) : S.emb w z ∈ S.region w i := by
  have ht : ‖z.2‖ ≤ topRadius (true :: w) :=
    (topRadius_cons_true w).symm ▸ S.norm_snd_le_of_mem_dom hz
  rw [← S.emb_cons true w ⟨hz, ht⟩]
  exact S.emb_mem true w i ⟨hi, S.mem_dom_append (y := [true]) hz ht⟩

theorem emb_mem_sheet_or_region (y w : List Bool) {z : ℂ × ℂ} (hz : z ∈ S.dom (y ++ w)) :
    S.emb (y ++ w) z ∈ S.sheet w ∨ ∃ i, S.emb (y ++ w) z ∈ S.region w i := by
  by_cases h : z ∈ S.dom w
  · exact Or.inl ⟨z, h, (S.emb_append y w h (S.norm_snd_le_of_mem_dom hz)).symm⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h' => h ⟨⟨hz.1.1, mem_closedBall_zero_iff.2
    ((S.norm_snd_le_of_mem_dom hz).trans (topRadius_append_le y w))⟩, h'⟩)
  exact Or.inr ⟨i, S.emb_mem_append y w (fun hy => by subst hy; exact h hz) i
    ⟨S.openCell_subset _ _ hi, hz⟩⟩

/-- The region of a continuation lies in a region of the word, which may be prescribed on the
cells. -/
theorem exists_region_append (y w : List Bool) (j : T.Index (y ++ w)) :
    ∃ i, S.cell (y ++ w) j ⊆ S.cell w i ∧ S.region (y ++ w) j ⊆ S.region w i := by
  rcases eq_or_ne y [] with rfl | hy
  · exact ⟨j, subset_rfl, subset_rfl⟩
  · obtain ⟨i, hi, hr⟩ := S.exists_cell_append y hy w j
    exact ⟨i, hi.trans (S.openCell_subset _ _), hr.trans interior_subset⟩

/-- The regions over the upper child of an inner word miss what is below a first continuation. -/
theorem disjoint_region_below (a t : List Bool) (k K : ℕ)
    (j : T.Index (a ++ true :: (List.replicate k false ++ t))) :
    Disjoint (S.region (a ++ true :: (List.replicate k false ++ t)) j)
      (S.below (List.replicate K false ++ t)) := by
  obtain ⟨i, -, hi⟩ := S.exists_region_append a (true :: (List.replicate k false ++ t)) j
  suffices key : ∀ u : List Bool, u = List.replicate k false ++ t → ∀ i : T.Index (true :: u),
      Disjoint (S.region (true :: u) i) (S.below (List.replicate K false ++ t)) from
    (key _ rfl i).mono_left hi
  intro u hu i
  refine disjoint_left.2 fun p hp hp' => ?_
  rcases le_or_gt K k with h | h
  · have hsub : S.below (List.replicate K false ++ t) ⊆ S.sheet u := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hu, Nat.add_comm, List.replicate_add, List.append_assoc]
      exact (S.below_subset_below_append _ _).trans (S.below_subset_sheet _)
    exact disjoint_left.1 ((S.disjoint_above u i).mono_right subset_union_left) hp (hsub hp')
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨q, hq, rfl⟩ := hp'
    have he : List.replicate (k + d + 1) false ++ t = List.replicate d false ++ false :: u := by
      rw [show k + d + 1 = d + 1 + k by omega, List.replicate_add, List.append_assoc,
        replicate_succ_append, hu]
    have hqd := S.lowDom_subset_dom _ hq
    rw [he] at hp hqd
    rcases S.emb_mem_sheet_or_region _ _ hqd with h' | ⟨i', h'⟩
    · exact disjoint_left.1 ((S.disjoint_above u i).mono_right subset_union_right) hp h'
    · exact disjoint_left.1 (S.disjoint_sibling u i' i) h' hp

/-- The regions over the lower child of an inner word lie in a last continuation or its
regions. -/
theorem region_subset_of_lower (a t : List Bool) (k K : ℕ)
    (j : T.Index (a ++ false :: (List.replicate k true ++ t))) :
    S.region (a ++ false :: (List.replicate k true ++ t)) j ⊆
      S.sheet (List.replicate K true ++ t) ∪ ⋃ i, S.region (List.replicate K true ++ t) i := by
  obtain ⟨i, -, hi⟩ := S.exists_region_append a (false :: (List.replicate k true ++ t)) j
  obtain ⟨l, -, hl⟩ := S.region_below _ i
  refine hi.trans (hl.trans ?_)
  clear hl hi
  set u := List.replicate k true ++ t with hu
  have hu1 : true :: u = List.replicate (k + 1) true ++ t := by
    rw [List.replicate_succ, List.cons_append, hu]
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  rcases le_or_gt K (k + 1) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have he : true :: u = List.replicate d true ++ (List.replicate K true ++ t) := by
      rw [hu1, hd, Nat.add_comm, List.replicate_add, List.append_assoc]
    have hqd := S.lowDom_subset_dom _ hq
    rw [he] at hqd ⊢
    rcases S.emb_mem_sheet_or_region _ _ hqd with h' | ⟨i', h'⟩
    · exact Or.inl h'
    · exact Or.inr (mem_iUnion.2 ⟨i', h'⟩)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show k + 1 + d + 1 = d + 1 + (k + 1) by omega, List.replicate_add, List.append_assoc,
      ← hu1]
    exact Or.inl (S.sheet_subset_sheet_last _ _ ⟨q, S.lowDom_subset_dom _ hq, rfl⟩)

end SkyscraperTree

end DiscEmbedding
