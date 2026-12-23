import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.Placing

/-!
# Making a word straight in a clear column

A clear column is moved, strictly between its ends, to one in which the word is shown straight.

## Main results

* `RibbonSkein.OtherBridge.IsColumnWord.exists_straightWord`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle ManifoldOrientation)
open Canon.Skein (RibbonPicture IsPositiveEmbedding columnBox columnBox_subset eq_of_range_eq
  IsStraightRow)
open Canon.Skein.RibbonExamples (Space)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- A row of graphs over heights at which the graph is straight is straight there. -/
theorem IsNestRow.apply_eq (hφ : IsPositiveEmbedding o φ) {s : List (TangleEnd κ)} {a b lo hi : ℝ}
    (h : IsNestRow φ T s a b) {g : Fin s.length → ℝ → Space} {e : Fin s.length → TangleEnd κ}
    (hg : IsGraphRow φ T g e lo hi) {y : ℝ} (hy : y ∈ Icc a b) (hy' : y ∈ Icc lo hi)
    (k : Fin s.length) : g k y = !₂[nestPlace k, y, 0] := by
  refine congrFun (eq_of_range_eq (f := fun k => g k y) (hg.strictMono y hy')
    (fun i j hij => by
      show (!₂[nestPlace i, y, 0] : Space) 0 < (!₂[nestPlace j, y, 0] : Space) 0
      simpa using nestPlace_strictMono (show (i : ℕ) < j from hij)) ?_) k
  rw [hg.range_eq hy']
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain rfl : z 1 = y := le_antisymm hz'.2.2.2 hz'.2.2.1
    obtain ⟨j, hj⟩ := IsStraightRow.exists_place h ((ribbonSet_slabPicture_eq hφ).superset
      ⟨hz, hz'.1, hz'.2.1, hy⟩) ⟨hz'.1, hz'.2.1, hy⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨h.mem_strandSet hφ j hy, by simpa using (h.abs_lt j).le, by simp, by simp⟩

/-- **A column without slices is made straight.** -/
theorem IsColumnWord.exists_nestRow [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {s t : List (TangleEnd κ)} {a b : ℝ} (h : IsColumnWord φ T [] s t a b) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon I M) (η : ℝ), 0 < η ∧
      IsMovedIn φ (columnBox (a + η) (b - η)) T T' ∧ IsNestRow φ T' s a b := by
  obtain rfl : s = t := h.isPath
  obtain ⟨η, hη, hη', hbot, htop⟩ := h.straight
  have hv : Canon.Skein.IsVertical ((slabPicture φ T a b).restrict {z | z 1 ∈ Icc a b}) s a b :=
    h.word
  rw [slabPicture_restrict hφ h.coupon le_rfl le_rfl] at hv
  obtain ⟨hQ, γ, ⟨hγ, hy, hset, hrib⟩, hord⟩ := hv
  rw [ribbonSet_slabPicture_eq hφ] at hset
  set lo := a + η / 4 with hlo
  set hi := b - η / 4 with hhi
  have hI : Icc lo hi ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have hsub : columnBox lo hi ⊆ columnBox a b := columnBox_subset (by linarith) (by linarith)
  have hmem : ∀ k, ∀ y ∈ Icc a b, γ k y ∈ strandSet φ T ∩ columnBox a b := fun k y hy' =>
    hset.superset (mem_iUnion.2 ⟨k, y, hy', rfl⟩)
  obtain ⟨g, hg, -⟩ := exists_graphRow_of_paths hφ (T := T) (γ := γ) (e := s.get)
    (show lo < hi by linarith) (fun k => (hγ k).mono hI) (fun k y hy' => hy k y (hI hy'))
    (fun y hy' i j hij => hord i j hij y (hI hy'))
    (fun k y hy' => h.strand _ (hmem k y (hI hy')).1 (hmem k y (hI hy')).2)
    (Subset.antisymm (fun z hz => by
        obtain ⟨k, y, hy', rfl⟩ := mem_iUnion.1 (hset.subset ⟨hz.1, hsub hz.2⟩)
        exact mem_iUnion.2 ⟨k, y, hy k y hy' ▸ hz.2.2.2, rfl⟩)
      (iUnion_subset fun k => by
        rintro _ ⟨y, hy', rfl⟩
        obtain ⟨h1, h2⟩ := hmem k y (hI hy')
        exact ⟨h1, h2.1, h2.2.1, (hy k y (hI hy')).symm ▸ hy'⟩))
    ((disjoint_couponSet_of_slab hφ h.coupon le_rfl le_rfl hQ).mono_right hsub)
    fun d hd k y hy' he => (hrib _ ⟨d, ⟨hd, he.symm ▸ (hmem k y (hI hy')).2⟩, rfl⟩).2 k y
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ he
  obtain ⟨-, -, -, -, -, T', hmv, -, hrow⟩ := hg.exists_straightened hφ (η := η / 16)
    (by positivity)
  refine ⟨T', η / 4, by positivity, hmv, IsNestRow.of_cover h.lt.le fun y hy' => ?_⟩
  have hout : ∀ a' b', b' < lo ∨ hi < a' → ∀ {u}, IsNestRow φ T u a' b' → IsNestRow φ T' u a' b' :=
    fun a' b' h' _ hu => hu.congr (hmv.restrict_eq hφ.1.injective (disjoint_left.2
      fun z hz hz' => by
      rcases h' with h' | h' <;> linarith [hz.2.2.1, hz.2.2.2, hz'.2.2.1, hz'.2.2.2]))
  rcases lt_or_ge y lo with h1 | h1
  · exact ⟨a, y, le_rfl, hy'.2, ⟨hy'.1, le_rfl⟩,
      hout a y (.inl h1) (hbot.mono le_rfl (by linarith))⟩
  rcases lt_or_ge hi y with h2 | h2
  · exact ⟨y, b, hy'.1, le_rfl, ⟨le_rfl, hy'.2⟩,
      hout y b (.inr h2) (htop.mono (by linarith) le_rfl)⟩
  refine ⟨lo, hi, by linarith, by linarith, ⟨h1, h2⟩,
    hrow lo hi le_rfl (by linarith) le_rfl (fun k u hu => straightTarget_eq (by positivity) k ?_)
      fun d hd hm => isFramedLeft_flattenPoint.1 (h.left _ ⟨d, ⟨hd, hsub hm⟩, rfl⟩)⟩
  rcases lt_or_ge u (a + η) with h3 | h3
  · exact .inl (hbot.apply_eq hφ hg ⟨(hI hu).1, h3.le⟩ hu k)
  rcases lt_or_ge (b - η) u with h4 | h4
  · exact .inl (htop.apply_eq hφ hg ⟨h4.le, (hI hu).2⟩ hu k)
  · exact .inr ⟨by linarith, by linarith⟩

/-- **A clear column is made straight.** -/
theorem IsColumnWord.exists_straightWord [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)} {a b : ℝ}
    (h : IsColumnWord φ T w s t a b) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon I M) (η : ℝ), 0 < η ∧
      IsMovedIn φ (columnBox (a + η) (b - η)) T T' ∧ IsStraightWord φ T' w s a b := by
  induction w generalizing T s a with
  | nil => exact h.exists_nestRow hφ
  | cons x w ih =>
    obtain ⟨T₁, η₁, hη₁, hmv₁, hrow, hslice, hcol⟩ := h.exists_placed hφ
    obtain ⟨T₂, η₂, hη₂, hmv₂, hword⟩ := ih hcol
    have hab := h.lt
    obtain ⟨rfl, -⟩ : x.src = s ∧ _ := h.isPath
    have hkeep := hmv₂.restrict_eq hφ.1.injective (D := columnBox a ((a + 3 * b) / 4))
      (disjoint_left.2 fun z hz hz' => by linarith [hz.2.2.2, hz'.2.2.1])
    refine ⟨T₂, min η₁ η₂, lt_min hη₁ hη₂, ?_, rfl,
      hrow.congr (restrict_columnBox_eq hkeep le_rfl (by linarith)),
      hslice.congr (restrict_columnBox_eq hkeep (by linarith) le_rfl), hword⟩
    exact (hmv₁.mono (columnBox_subset (by linarith [min_le_left η₁ η₂])
      (by linarith [min_le_left η₁ η₂]))).trans
        (hmv₂.mono (columnBox_subset (by linarith [min_le_right η₁ η₂])
          (by linarith [min_le_right η₁ η₂])))

end RibbonSkein.OtherBridge
