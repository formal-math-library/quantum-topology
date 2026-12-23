/-
Edges in regions away from two trees on a decorated sphere can be cut.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Ring
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Trees

/-!
# Cutting edges in regions

If an edge in a region is cut that does not lie in the larger one of two trees, they remain such
trees.

## Main results

* `DefectTQFT.RTDefect.IsTreePair.starEdge`: the trees after the cut.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe u v

namespace DefectTQFT.RTDefect

section Trees

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {T : List ℕ}

/-- The points of an induced tree are vertices. -/
theorem IsInducedTree.mem_vertices (h : IsInducedTree S T) {v : ℕ} (hv : v ∈ T) :
    v ∈ S.vertices := by
  induction h with
  | single h => exact List.mem_singleton.1 hv ▸ h
  | cons _ _ _ haw _ ih =>
    rcases List.mem_cons.1 hv with rfl | hv
    · exact mem_vertices_of_mem haw (by simp)
    · exact ih hv

/-- Whether a tree is induced depends on the edges between its points. -/
theorem IsInducedTree.congr (h : IsInducedTree S T)
    (hS : ∀ u ∈ T, ∀ v ∈ T, {u, v} ∈ S'.faces ↔ {u, v} ∈ S.faces) : IsInducedTree S' T := by
  induction h with
  | @single v hv =>
    have h := hS v (by simp) v (by simp)
    rw [Finset.pair_eq_singleton] at h
    exact .single (h.2 hv)
  | cons _ hw ha haw hu ih =>
    exact .cons (ih fun u hu v hv => hS u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      hw ha ((hS _ (List.mem_cons_of_mem _ ha) _ (by simp)).2 haw) fun b hb hbw =>
        hu b hb ((hS b (List.mem_cons_of_mem _ hb) _ (by simp)).1 hbw)

end Trees

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {p q w : ℕ} {c : HigherLabel P E 3}

/-- An edge in a region that does not lie in the larger tree can be cut. -/
theorem IsTreePair.starEdge (h : IsTreePair S I A B) (hpq : p ≠ q)
    (hc : S.label {p, q} = some ⟨3, c⟩) (hB : p ∈ B → q ∉ B) (hw : w ∉ S.vertices) :
    IsTreePair (S.starEdge p q w) I A B := by
  have he : {p, q} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
  have hBS {v : ℕ} (hv : v ∈ B) : v ∈ S.vertices := h.right.mem_vertices hv
  have hAB {v : ℕ} (hv : v ∈ A) : v ∈ B := (h.mem_iff v).2 (.inl hv)
  have hwB {v : ℕ} (hv : v ∈ B) : v ≠ w := ne_of_mem_of_not_mem (hBS hv) hw
  have hl {s : Finset ℕ} (hws : w ∉ s) (hs : ¬ {p, q} ⊆ s) :
      (S.starEdge p q w).label s = S.label s := by
    rw [label_starEdge, starLabel, if_neg hs, starParent_of_notMem hws]
  have hl₁ {v : ℕ} (hv : v ≠ w) : (S.starEdge p q w).label {v} = S.label {v} :=
    hl (by simpa using hv.symm) fun h => hpq (by
      simp only [Finset.insert_subset_iff, Finset.mem_singleton, Finset.singleton_subset_iff] at h
      exact h.1.trans h.2.symm)
  have hlw : (S.starEdge p q w).label {w} = some ⟨3, c⟩ := (label_starEdge_new hpq).trans hc
  have hne {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) : ¬ {p, q} ⊆ ({u, v} : Finset ℕ) := fun h => by
    simp only [Finset.insert_subset_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.singleton_subset_iff] at h
    have hp : p ∈ B := by rcases h.1 with rfl | rfl <;> assumption
    have hq : q ∈ B := by rcases h.2 with rfl | rfl <;> assumption
    exact hB hp hq
  have hl₂ {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) :
      (S.starEdge p q w).label {u, v} = S.label {u, v} :=
    hl (by simp [(hwB hu).symm, (hwB hv).symm]) (hne hu hv)
  have hf₂ {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) :
      {u, v} ∈ (S.starEdge p q w).faces ↔ {u, v} ∈ S.faces := by
    rw [mem_faces, mem_faces, hl₂ hu hv]
  have hstep : IsWallStep (S.starEdge p q w) = IsWallStep S := by
    have hwS (x : HigherLabel P E 2) : S.label {w} ≠ some ⟨2, x⟩ := fun hx =>
      hw (mem_faces.2 (by rw [hx]; rfl))
    ext u v
    unfold IsWallStep IsWallEdge
    rcases eq_or_ne u w with rfl | hu
    · simp [hlw, hwS]
    rcases eq_or_ne v w with rfl | hv
    · simp [hlw, hwS]
    rw [hl₁ hu, hl₁ hv]
    by_cases hs : {p, q} ⊆ ({u, v} : Finset ℕ)
    · rw [← Finset.eq_of_subset_of_card_le hs (Finset.card_pair hpq ▸ Finset.card_le_two), hc,
        label_starEdge, starLabel, if_pos subset_rfl]
      simp
    · rw [hl (by simp [hu.symm, hv.symm]) hs]
  have hS := h.isDefectSphere
  refine ⟨FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hpq hw he⟩ hS,
    fun i => (h.mem_regions i).trans ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩,
    h.left.congr fun u hu v hv => hf₂ (hAB hu) (hAB hv), h.right.congr fun u hu v hv => hf₂ hu hv,
    fun v => ?_, fun v hv => hl₁ (hwB (hAB hv)) ▸ h.notMem v hv, fun u hu v hv hx => ?_,
    fun u x hu => ?_, fun z hz z' hz' hx => ?_, ?_, fun p' x hx => ?_⟩
  · have hws : w ∉ s := fun hws => hw (mem_vertices_of_mem (mem_faces.2 (by rw [hs]; rfl)) hws)
    by_cases hpqs : {p, q} ⊆ s
    · have hpw : p ≠ w := ne_of_mem_of_not_mem (hpqs (by simp)) hws
      refine ⟨insert w (s.erase p), ?_⟩
      rw [label_starEdge, starLabel, if_neg fun h => by simpa [hpw] using h (x := p) (by simp),
        starParent, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert (by simp [hws]), ← hs]
      congr 1
      rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase (hpqs (by simp)),
        Finset.union_eq_left.2 (by simpa using hpqs (x := q) (by simp))]
    · exact ⟨s, (hl hws hpqs).trans hs⟩
  · rw [label_starEdge, starLabel] at hs
    split_ifs at hs
    exact ⟨_, hs⟩
  · rw [h.mem_iff]
    rcases eq_or_ne v w with rfl | hv
    · have hv : ∀ x, S.label {v} ≠ some ⟨1, x⟩ := fun x hx => hw (mem_faces.2 (by rw [hx]; rfl))
      simp [hlw, hv]
    · rw [hl₁ hv]
  · obtain ⟨hne, x, hx⟩ := hx
    exact h.not_isWallEdge u hu v hv ⟨hne, x, hl₂ hu hv ▸ hx⟩
  · rw [hstep]
    rcases eq_or_ne u w with rfl | hv
    · simp [hlw] at hu
    · exact h.exists_mem u x (hl₁ hv ▸ hu)
  · rw [hstep]
    exact h.eq_of_mem z hz z' hz' (hl₁ (hwB (hAB hz)) ▸ hx)
  · obtain ⟨a, ha, hr⟩ := h.exists_region
    exact ⟨a, ha, hl₁ (hwB (hAB ha)) ▸ hr⟩
  · have hp' : p' ≠ w := by
      rintro rfl
      simp [hlw] at hx
    rw [hl₁ hp'] at hx
    have hpB : p' ∈ B := (h.mem_iff _).2 (.inr ⟨x, hx⟩)
    obtain ⟨a, ha, hr, hb, ht⟩ := h.exists_leaf p' x hx
    refine ⟨a, ha, hl₁ (hwB (hAB ha)) ▸ hr, fun b hbB hbp => (hf₂ hpB hbB).trans (hb b hbB hbp),
      fun hx' => ?_⟩
    have hfp : {p'} ∈ (S.starEdge p q w).faces := mem_faces.2 (by rw [hl₁ hp', hx]; rfl)
    rw [orient_starEdge hfp (by simpa using hp'.symm)]
    exact (ht hx').starEdge hS hpq he hw fun h => hne hpB (hAB ha) h.ge

end DefectTQFT.RTDefect
