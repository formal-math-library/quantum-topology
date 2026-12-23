/-
The classes and linking integrals of the images of the parallels of the cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageChecks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageRuns
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBundles
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedLinking

/-!
# The images of the parallels

The images of the parallels of the cores under the map of the profiles run along the integer
polygons of their side, in the hulls round the edges.  So the two lower images form a link in the
class of their polygons, inside every open set that holds the hulls, and the linking integral of
the two images of a core is given by the signs of the crossings of the perturbed polygons.

## Main results

* `FarFloer.HaydenSundberg.isRoundedWithin_imagePolygons`,
  `FarFloer.HaydenSundberg.isRoundedBy_imagePolygons`.
* `FarFloer.HaydenSundberg.linkingIntegral_profilePlace_parallels`.
-/

open Set Function Knot Knot.PolygonChain
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

set_option maxRecDepth 100000 in
/-- Each polygon has at least five vertices. -/
private theorem five_le_length : ∀ s i : Fin 2, ∀ h ∈ [(-1 : ℤ), 1],
    5 ≤ (imagePolygon s h i).length := by
  decide +kernel

private theorem getD_pair {α : Type*} (f : Fin 2 → α) (d : α) (i : Fin 2) :
    [f 0, f 1].getD i d = f i := by
  fin_cases i <;> rfl

/-- The lower parallel, with the multiple read as a real. -/
private theorem coreParallel_neg_one (i : Fin 2) (t : ℝ) :
    coreParallel (-1) i t = pairCore i t + (-1 : ℝ) • pairCoreField := by
  rw [coreParallel, Int.cast_neg, Int.cast_one]

/-- The upper parallel, with the multiple read as a real. -/
private theorem coreParallel_one (i : Fin 2) (t : ℝ) :
    coreParallel 1 i t = pairCore i t + (1 : ℝ) • pairCoreField := by
  rw [coreParallel, Int.cast_one]

/-- The image of a parallel is smooth. -/
private theorem contDiff_image (s i : Fin 2) {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) :
    ContDiff ℝ ∞ fun t => profilePlace s (coreParallel h i t) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hb := ((isBundle_secondStep s).contDiffAt_bundlePlace pairSheet_isGood (s := 1)
    (coreParallel_mem_region hh i t)).comp (f := fun x : ℝ => ((1 : ℝ), coreParallel h i x)) t
      (contDiffAt_const.prodMk (contDiff_coreParallel h i).contDiffAt)
  rw [← bundlePlace_secondStep_one s]
  exact hb

/-- **The images of the lower parallels are in the class of their polygons inside every open set
that holds the hulls.** -/
theorem isRoundedWithin_imagePolygons (s : Fin 2) {U : Set E3} (hU : IsOpen U)
    (hsub : ∀ (i : Fin 2) (k : ℤ),
      cellSet (1/4000000000) (cyclicCell (imageCells s (-1) i) k) ⊆ U)
    (L : Link 𝓘(ℝ, E3) E3 2)
    (hL : ∀ i t, L i t = profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField)) :
    IsRoundedWithin U (polyLink 2 (1/4000000000) (imagePolygons s (-1))) L := by
  have hr : (0 : ℝ) < 1/4000000000 := by norm_num
  have hP : ∀ i : Fin 2, (imagePolygons s (-1)).getD i [] = imagePolygon s (-1) i :=
    getD_pair _ _
  have hQ : ∀ i : Fin 2, [imageCells s (-1) 0, imageCells s (-1) 1].getD i [] =
      imageCells s (-1) i := getD_pair (imageCells s (-1)) _
  choose e he using fun i => exists_imageRun s i (-1) (by simp)
  obtain ⟨hC, hcell, hd⟩ := cells_of_hullsFitB (n := 2) hr rfl (hullsFitB_imageCells s)
  refine isRoundedWithin_polyLink_of_runsAlong (embedded_imagePolygons s hr)
    (fun i => hP i ▸ five_le_length s i _ (by simp)) hC hcell hd hU
    (fun i k => by rw [hQ i]; exact hsub i k) L (e := e) fun i => ?_
  rw [hP i, hQ i, show (L i : ℝ → E3) = fun t => profilePlace s (coreParallel (-1) i t) from
    funext fun t => by rw [hL, coreParallel_neg_one]]
  exact he i

/-- **The images of the lower parallels are in the class of their polygons.** -/
theorem isRoundedBy_imagePolygons (s : Fin 2) (L : Link 𝓘(ℝ, E3) E3 2)
    (hL : ∀ i t, L i t = profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField)) :
    IsRoundedBy (polyLink 2 (1/4000000000) (imagePolygons s (-1))) L :=
  (isRoundedWithin_imagePolygons s isOpen_univ (fun _ _ => subset_univ _) L hL).isRoundedBy

/-- **The images of the two parallels of a core have linking integral zero.** -/
theorem linkingIntegral_profilePlace_parallels (s i : Fin 2) :
    linkingIntegral (fun t => profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField))
      (fun t => profilePlace s (pairCore i t + (1 : ℝ) • pairCoreField)) = 0 := by
  have hr : (0 : ℝ) < 1/4000000000 := by norm_num
  have hm : (-1 : ℤ) ∈ [(-1 : ℤ), 1] := by simp
  have hp : (1 : ℤ) ∈ [(-1 : ℤ), 1] := by simp
  have hlen : ∀ h : ℤ, (perturbedPolygon s h i).length = (imagePolygon s h i).length :=
    fun h => by simp [perturbedPolygon]
  have hpos : ∀ {h : ℤ}, h ∈ [(-1 : ℤ), 1] → 0 < (imagePolygon s h i).length := fun hh =>
    Nat.lt_of_lt_of_le (Nat.succ_pos 4) (five_le_length s i _ hh)
  obtain ⟨e, he⟩ := exists_imageRun s i _ hm
  obtain ⟨f, hf⟩ := exists_imageRun s i _ hp
  obtain ⟨hC, hD, hd⟩ := pair_cells_of_hullsApartB hr (hullsHoldB_imageCells s i hm).2
    (hullsHoldB_imageCells s i hp).2 (hullsApartB_parallelCells s i)
  have hper : ∀ h : ℤ, Periodic (fun t => profilePlace s (coreParallel h i t)) (2 * Real.pi) :=
    fun h t => congrArg (profilePlace s) (periodic_coreParallel h i t)
  have key := linkingIntegral_eq_crossingSum_of_runsIn hr (embedded_perturbedPair s i hr)
    (isGeneric_perturbedPair s i)
    (α := fun t => profilePlace s (coreParallel (-1) i t))
    (β := fun t => profilePlace s (coreParallel 1 i t))
    (C := fun k => cellSet (1/4000000000) (cyclicCell (imageCells s (-1) i) k))
    (D := fun k => cellSet (1/4000000000) (cyclicCell (imageCells s 1 i) k))
    (hlen (-1) ▸ he.runsIn (hpos hm)) (hlen 1 ▸ hf.runsIn (hpos hp))
    ((contDiff_image s i hm).of_le ENat.LEInfty.out)
    ((contDiff_image s i hp).of_le ENat.LEInfty.out)
    (hper _) (hper _) hC hD hd
  simpa only [coreParallel_neg_one, coreParallel_one, crossingSum_perturbedPair, Int.cast_zero,
    mul_zero] using key

end FarFloer.HaydenSundberg

end
