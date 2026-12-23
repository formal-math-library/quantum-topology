/-
A solid handle that joins two parts of a closed set.
-/
import Canon.Lemmas.BarNatan.Tube.Basic
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Solid handles

A solid cylinder `s × [a', b']` in space may meet a closed set `A` in its two ends `s × [a', a]` and
`s × [b, b']` only.  Then the boundary of the union arises from the boundary of `A` when two discs
are replaced by a tube.

## Main results

* `BarNatan.exists_isTube`: the boundary of a closed set with a solid handle.
-/

open Set Metric Topology

namespace BarNatan

open CylinderCobordism (solidCylinder)

variable {A : Set (ℂ × ℝ)} {s : Set ℂ} {a' a b b' : ℝ}

/-- The points of the middle part of the cylinder are limits of points off `A`. -/
theorem mem_closure_compl_of_handle (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (h : A ∩ s ×ˢ Icc a' b' = s ×ˢ (Icc a' a ∪ Icc b b')) {p : ℂ × ℝ} (hp : p ∈ s ×ˢ Icc a b) :
    p ∈ closure Aᶜ := by
  have h1 : MapsTo (fun t : ℝ => (p.1, t)) (Ioo a b) Aᶜ := fun t ht htA => by
    have h2 := h.subset ⟨htA, hp.1, ha.trans ht.1.le, ht.2.le.trans hb⟩
    exact h2.2.elim (fun h => h.2.not_gt ht.1) fun h => h.1.not_gt ht.2
  have h2 := h1.closure (by fun_prop)
  rw [closure_Ioo hab.ne] at h2
  exact h2 hp.2

/-- The boundary of `A` contains the two ends of the middle part of the cylinder. -/
theorem frontier_inter_of_handle (hA : IsClosed A) (hab : a < b) (ha : a' ≤ a) (hb : b ≤ b')
    (h : A ∩ s ×ˢ Icc a' b' = s ×ˢ (Icc a' a ∪ Icc b b')) :
    frontier A ∩ s ×ˢ Icc a b = s ×ˢ {a, b} := by
  ext ⟨z, t⟩
  rw [frontier_eq_closure_inter_closure, hA.closure_eq]
  constructor
  · rintro ⟨⟨h1, -⟩, hz, ht⟩
    have h2 := h.subset ⟨h1, hz, ha.trans ht.1, ht.2.trans hb⟩
    exact ⟨hz, h2.2.imp (fun h => h.2.antisymm ht.1) fun h => ht.2.antisymm h.1⟩
  · rintro ⟨hz, ht⟩
    have h1 : t ∈ Icc a b := by
      rcases ht with rfl | rfl
      exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
    refine ⟨⟨(h.symm.subset ⟨hz, ?_⟩).1, mem_closure_compl_of_handle hab ha hb h ⟨hz, h1⟩⟩, hz, h1⟩
    rcases ht with rfl | rfl
    exacts [Or.inl (right_mem_Icc.2 ha), Or.inr (left_mem_Icc.2 hb)]

/-- The boundary of the union contains the wall of the middle part of the cylinder. -/
theorem frontier_union_inter_of_handle (hA : IsClosed A) (hs : IsClosed s) (hab : a < b)
    (ha : a' < a) (hb : b < b') (h : A ∩ s ×ˢ Icc a' b' = s ×ˢ (Icc a' a ∪ Icc b b')) :
    frontier (A ∪ s ×ˢ Icc a' b') ∩ s ×ˢ Icc a b = frontier s ×ˢ Icc a b := by
  have hs' : frontier s ⊆ s := hs.frontier_subset
  ext ⟨z, t⟩
  constructor
  · rintro ⟨h1, hz, ht⟩
    refine ⟨⟨subset_closure hz, fun hz' => h1.2 ?_⟩, ht⟩
    refine interior_mono subset_union_right ?_
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hz', ha.trans_le ht.1, ht.2.trans_lt hb⟩
  · rintro ⟨hz, ht⟩
    refine ⟨?_, hs' hz, ht⟩
    have h1 : MapsTo (fun t : ℝ => (z, t)) (Ioo a b) (frontier (A ∪ s ×ˢ Icc a' b')) := by
      intro t ht
      have ht' : t ∈ Icc a' b' := ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
      refine ⟨subset_closure (Or.inr ⟨hs' hz, ht'⟩), fun h1 => hz.2 ?_⟩
      have h2 : (z, t) ∉ A := fun h2 => by
        have h2 := h.subset ⟨h2, hs' hz, ht'⟩
        exact h2.2.elim (fun h => h.2.not_gt ht.1) fun h => h.1.not_gt ht.2
      rw [mem_interior_iff_mem_nhds] at h1 ⊢
      have h3 := Filter.inter_mem h1 (hA.isOpen_compl.mem_nhds h2)
      rw [union_inter_distrib_right, inter_compl_self, empty_union] at h3
      exact (prod_mem_nhds_iff.1 (Filter.mem_of_superset h3 inter_subset_left)).1
    have h2 := h1.closure (by fun_prop)
    rw [closure_Ioo hab.ne, isClosed_frontier.closure_eq] at h2
    exact h2 ht

/-- Elsewhere the two boundaries are the same. -/
theorem frontier_union_sdiff_of_handle (hs : IsClosed s)
    (h : A ∩ s ×ˢ Icc a' b' = s ×ˢ (Icc a' a ∪ Icc b b')) :
    frontier (A ∪ s ×ˢ Icc a' b') \ s ×ˢ Icc a b = frontier A \ s ×ˢ Icc a b := by
  have ho : IsOpen (s ×ˢ Icc a b)ᶜ := (hs.prod isClosed_Icc).isOpen_compl
  have h1 : (A ∪ s ×ˢ Icc a' b') ∩ (s ×ˢ Icc a b)ᶜ = A ∩ (s ×ˢ Icc a b)ᶜ := by
    refine Subset.antisymm ?_ (inter_subset_inter_left _ subset_union_left)
    rintro ⟨z, t⟩ ⟨h2 | ⟨hz, ht⟩, h3⟩
    · exact ⟨h2, h3⟩
    · refine ⟨(h.symm.subset ⟨hz, ?_⟩).1, h3⟩
      rcases le_or_gt t a with h4 | h4
      · exact Or.inl ⟨ht.1, h4⟩
      · exact Or.inr ⟨le_of_not_ge fun h5 => h3 ⟨hz, h4.le, h5⟩, ht.2⟩
  rw [sdiff_eq, sdiff_eq, ← frontier_inter_open_inter ho, h1, frontier_inter_open_inter ho]

/-- **The boundary of a closed set with a solid handle** arises from the boundary of the closed set
when two discs are replaced by a tube.  Here the closed set lies in the part `B` of space, and `e`
puts this part into another space. -/
theorem exists_isTube {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e) (hA : IsClosed A)
    (hsc : Convex ℝ s) (hs : IsCompact s) (hne : (interior s).Nonempty) (hab : a < b) (ha : a' < a)
    (hb : b < b') (h : A ∩ s ×ˢ Icc a' b' = s ×ˢ (Icc a' a ∪ Icc b b')) {B C C' : Set (ℂ × ℝ)}
    (hB : s ×ˢ Icc a b ⊆ B) (hC : C ∩ e '' B = e '' (B ∩ frontier A))
    (hC' : C' ∩ e '' B = e '' (B ∩ frontier (A ∪ s ×ˢ Icc a' b')))
    (hCC' : C \ e '' B = C' \ e '' B) :
    ∃ φ, IsTube φ C C' ∧ φ '' solidCylinder = e '' (s ×ˢ Icc a b) ∧
      φ '' (closedBall 0 1 ×ˢ {0}) = e '' (s ×ˢ {a}) ∧
      φ '' (closedBall 0 1 ×ˢ {1}) = e '' (s ×ˢ {b}) := by
  obtain ⟨f, -, hf, hf'⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
    (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1) hsc hne
    ((NormedSpace.isVonNBounded_iff ℝ).2 hs.isBounded)
  rw [isClosed_closedBall.closure_eq, hs.isClosed.closure_eq] at hf
  rw [frontier_closedBall _ one_ne_zero] at hf'
  have hab' : 0 < b - a := sub_pos.2 hab
  let g : ℂ × ℝ ≃ₜ ℂ × ℝ := f.prodCongr (affineHomeomorph (b - a) a hab'.ne')
  have hg : ∀ (u : Set ℂ) (v : Set ℝ), e ∘ g '' (u ×ˢ v) =
      e '' ((f '' u) ×ˢ (affineHomeomorph (b - a) a hab'.ne' '' v)) := fun u v => by
    rw [image_comp]
    exact congrArg (e '' ·) (prodMap_image_prod _ _ _ _)
  have hI : affineHomeomorph (b - a) a hab'.ne' '' Icc 0 1 = Icc a b := by
    rw [affineHomeomorph_image_I _ _ hab', sub_add_cancel]
  have h0 : affineHomeomorph (b - a) a hab'.ne' '' {0} = {a} := by simp
  have h1 : affineHomeomorph (b - a) a hab'.ne' '' {1} = {b} := by simp
  have h01 : affineHomeomorph (b - a) a hab'.ne' '' {0, 1} = {a, b} := by simp [image_pair]
  have hZ : e ∘ g '' solidCylinder = e '' (s ×ˢ Icc a b) := by
    rw [solidCylinder, hg, hf, hI]
  have hsub : e '' (s ×ˢ Icc a b) ⊆ e '' B := image_mono hB
  have key : ∀ {D F : Set (ℂ × ℝ)}, D ∩ e '' B = e '' (B ∩ F) →
      D ∩ e '' (s ×ˢ Icc a b) = e '' (F ∩ s ×ˢ Icc a b) := fun {D F} hD => by
    rw [← inter_eq_self_of_subset_right hsub, ← inter_assoc, hD, ← image_inter he.injective,
      inter_right_comm, inter_eq_self_of_subset_right hB, inter_comm]
  refine ⟨e ∘ g, ⟨he.comp g.isOpenEmbedding, ?_, ?_, ?_⟩, hZ, by rw [hg, hf, h0],
    by rw [hg, hf, h1]⟩
  · rw [hZ, key hC, frontier_inter_of_handle hA hab ha.le hb.le h, hg, hf, h01]
  · rw [hZ, key hC', frontier_union_inter_of_handle hA hs.isClosed hab ha hb h, hg, hf', hI]
  · have h2 := frontier_union_sdiff_of_handle (a := a) (b := b) hs.isClosed h
    have h3 : ∀ {D F : Set (ℂ × ℝ)}, D ∩ e '' B = e '' (B ∩ F) →
        D \ e '' (s ×ˢ Icc a b) = D \ e '' B ∪ e '' (B ∩ (F \ s ×ˢ Icc a b)) := fun {D F} hD => by
      rw [← inter_sdiff_assoc, image_sdiff he.injective, ← hD]
      ext p
      have := @hsub p
      simp only [mem_sdiff, mem_union, mem_inter_iff]
      tauto
    rw [hZ, h3 hC, h3 hC', h2, hCC']

end BarNatan
