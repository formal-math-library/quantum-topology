/-
Checks on the polygons and cells along the carried parallels.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SpanBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageBlocks

/-!
# The cells along the carried parallels fit

The two polygons along the lower parallels of a side are embedded, their cells hold them and are
apart wherever the edges have no common end, and the cells of the lower parallel of a core are
apart from those of the upper one.  The distances are checked on numbers, in one evaluation for
each side so that the cells are worked out once; that the cells hold the polygons is clear from
their definition.

## Main results

* `FarFloer.HaydenSundberg.hullsFitB_imageCells`.
* `FarFloer.HaydenSundberg.hullsApartB_parallelCells`.
* `FarFloer.HaydenSundberg.embedded_imagePolygons`.
-/

open Knot Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Functionals that separate the cells of a side.  The axes come last: cells with meeting boxes
are not separated by them. -/
def imageDirections (s : Fin 2) : List Point :=
  [![(5, -137, 0), (1, -120, 0)] s, (1, 4, 0), (1, -4, 0), (0, 1, 1), (1, 0, 0), (0, 1, 0),
    (0, 0, 1)]

/-- The cells of the side `s` are apart where they have to be. -/
def sideFitsB (s : Fin 2) : Bool :=
  let ws := imageDirections s
  withSpanBlocks (imageCells s (-1) 0) fun A => withSpanBlocks (imageCells s (-1) 1) fun B =>
  withSpanBlocks (imageCells s 1 0) fun C => withSpanBlocks (imageCells s 1 1) fun D =>
    cyclicSpansB ws (imageCells s (-1) 0).length A &&
      cyclicSpansB ws (imageCells s (-1) 1).length B &&
      crossSpansB ws A B && crossSpansB ws A C && crossSpansB ws B D

set_option maxHeartbeats 1000000 in -- four evaluations of the kernel share one budget
set_option maxRecDepth 100000 in
/-- The evaluations, in one proof: the kernel is faster doing one after the other. -/
theorem sideChecks : ∀ s : Fin 2, sideFitsB s = true ∧
    validBlocksB 100000000000000000 (imagePolygons s (-1)) = true :=
  Fin.forall_fin_two.2
    ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The cells list the ends of the edges of both polygons, so that they hold them. -/
theorem hullsHoldB_imageCells (s i : Fin 2) {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) :
    hullsHoldB (imagePolygon s h i) (imageCells s h i) = true ∧
      hullsHoldB (perturbedPolygon s h i) (imageCells s h i) = true := by
  obtain ⟨hP, hC, hS, -⟩ := length_blocks s i h hh
  have hlen : (imageCells s h i).length = (imagePolygon s h i).length := hC.trans hP.symm
  have hper : (perturbedPolygon s h i).length = (imagePolygon s h i).length := by
    simp [perturbedPolygon]
  have hpos : 0 < (imagePolygon s h i).length := by
    rw [hP, hS, pieceStart]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := pieceCount s i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (show 0 < (pairCorePolygons i).length by fin_cases i <;> decide)))
    rw [pieceCount]
    split <;> omega
  have key : ∀ {v : List Point}, v.length = (imagePolygon s h i).length →
      (∀ k : ℕ, ∀ hk : k < (imageCells s h i).length, ∀ hv : k < v.length,
        v[k] ∈ (imageCells s h i)[k] ∧
          (v.rotate 1)[k]'(by simpa using hv) ∈ (imageCells s h i)[k]) →
      hullsHoldB v (imageCells s h i) = true := fun {v} hv hmem => by
    simp only [hullsHoldB, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, samePointB_iff, exists_eq_right']
    refine ⟨⟨hv ▸ hpos, hv.trans hlen.symm⟩, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_rotate, lt_min_iff] at hk
    simp only [List.getElem_zip]
    exact hmem k hk.1 hk.2.1
  refine ⟨key rfl fun k hk hv => ?_, key hper fun k hk hv => ?_⟩ <;>
    simp [imageCells, edgesOf, List.getElem_zipWith, List.getElem_zip]

/-- The checks of a side, one by one. -/
theorem sideFits (s : Fin 2) :
    hullsFitB (imageDirections s) (imagePolygons s (-1))
        [imageCells s (-1) 0, imageCells s (-1) 1] = true ∧
      ∀ i, ∀ C ∈ imageCells s (-1) i, ∀ D ∈ imageCells s 1 i,
        hullsApartB (imageDirections s) C D = true := by
  have h := (sideChecks s).1
  simp only [sideFitsB, withSpanBlocks_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨haa, hbb⟩, hab⟩, hac⟩, hbd⟩ := h
  have axes : (1, 0, 0) ∈ imageDirections s ∧ (0, 1, 0) ∈ imageDirections s ∧
      (0, 0, 1) ∈ imageDirections s := by
    simp [imageDirections]
  obtain ⟨hx, hy, hz⟩ := axes
  have hold := fun i h hh => (hullsHoldB_imageCells s i (h := h) hh).1
  have ne := fun i h hh => ne_nil_of_hullsHoldB (hold i h hh)
  have n₀ := ne 0 (-1) (by simp)
  have n₁ := ne 1 (-1) (by simp)
  refine ⟨?_, fun i => ?_⟩
  · simp only [hullsFitB, imagePolygons, Bool.and_eq_true, List.all_eq_true, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      listsApartB, List.all_nil, and_true, List.length_cons, List.length_nil, beq_self_eq_true,
      true_and]
    exact ⟨⟨⟨hold 0 _ (by simp), hold 1 _ (by simp)⟩,
      cyclicApartB_of_cyclicSpansB hx hy hz n₀ haa, cyclicApartB_of_cyclicSpansB hx hy hz n₁ hbb⟩,
      hullsApartB_of_crossSpansB hx hy hz n₀ n₁ hab⟩
  · fin_cases i
    · exact hullsApartB_of_crossSpansB hx hy hz n₀ (ne 0 1 (by simp)) hac
    · exact hullsApartB_of_crossSpansB hx hy hz n₁ (ne 1 1 (by simp)) hbd

/-- **The cells of the lower parallels fit their polygons.** -/
theorem hullsFitB_imageCells (s : Fin 2) :
    hullsFitB (imageDirections s) (imagePolygons s (-1))
      [imageCells s (-1) 0, imageCells s (-1) 1] = true :=
  (sideFits s).1

/-- **The cells of the lower parallel of a core are apart from those of the upper one.** -/
theorem hullsApartB_parallelCells (s i : Fin 2) :
    ∀ C ∈ imageCells s (-1) i, ∀ D ∈ imageCells s 1 i,
      hullsApartB (imageDirections s) C D = true :=
  (sideFits s).2 i

/-- **The polygons along the lower parallels are an embedded link.** -/
theorem embedded_imagePolygons (s : Fin 2) {r : ℝ} (hr : 0 < r) :
    (polyLink 2 r (imagePolygons s (-1))).Embedded :=
  embedded_of_validBlocksB hr (sideChecks s).2 rfl

end FarFloer.HaydenSundberg

end
