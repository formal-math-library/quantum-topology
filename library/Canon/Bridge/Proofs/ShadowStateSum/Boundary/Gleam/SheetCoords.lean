/-
The coordinates of the sheet cut open.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.Marks
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetSurface

/-!
# Coordinates on the cut-open sheet

The corners are unit vectors, so the coordinates of a point of the cut-open sheet are its
barycentric coordinates and tell its faces.

## Main definitions

* `Canon.ShadowRow.sheetMark`: the weighted middle of the copy of a face of a triangle.

## Main results

* `Canon.ShadowRow.exists_cornerLift_eq_single`: corners are unit vectors.
* `Canon.ShadowRow.mem_copy_iff`: the copy of a triangle in coordinates.
* `Canon.ShadowRow.sheetMark_mem_openFace`: the middles are inside their faces.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

/-- Unit vectors are different. -/
theorem single_injective {n : ℕ} :
    Function.Injective fun i : Fin n => (Pi.single i 1 : Fin n → ℝ) := fun i j e => by
  have := congrFun e i
  by_contra hne
  simp [Pi.single_eq_of_ne hne] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {hS : IsSpineComplex L} {t₀ t t' u : Finset E} {v : E}
  {y : SheetSpace hS t₀}

/-- A copy of a corner is a unit vector. -/
theorem exists_cornerLift_eq_single (ht : t ∈ sheet hS t₀) (hv : v ∈ t) :
    ∃ i, cornerLift hS t₀ t v = Pi.single i 1 := by
  classical
  exact ⟨_, by rw [cornerLift, cornerPoint, dif_pos (corner_mem ht hv)]⟩

/-- The coordinates of the corners of a triangle. -/
theorem exists_cornerIndices (ht : t ∈ sheet hS t₀) (hv : v ∈ t) :
    ∃ ι : E → Fin (sheetCorners hS t₀).card,
      (∀ x ∈ t, cornerLift hS t₀ t x = Pi.single (ι x) 1) ∧ InjOn ι t := by
  have : Nonempty (Fin (sheetCorners hS t₀).card) := ⟨(exists_cornerLift_eq_single ht hv).choose⟩
  choose! ι hι using fun x (hx : x ∈ t) => exists_cornerLift_eq_single ht hx
  exact ⟨ι, hι, fun x hx y hy e => injOn_cornerLift ht hx hy (by rw [hι x hx, hι y hy, e])⟩

open Classical in
/-- The coordinates on the copy of a face. -/
def copyIndices (hS : IsSpineComplex L) (t₀ t u : Finset E) :
    Finset (Fin (sheetCorners hS t₀).card) :=
  Finset.univ.filter fun i => (Pi.single i 1 : SheetSpace hS t₀) ∈ u.image (cornerLift hS t₀ t)

/-- The weighted middle of the copy of a face. -/
def sheetMark (hS : IsSpineComplex L) (t₀ : Finset E) (μ : Fin (sheetCorners hS t₀).card → ℝ)
    (t u : Finset E) : SheetSpace hS t₀ :=
  cellMark μ (copyIndices hS t₀ t u)

/-- Equal copies have equal middles. -/
theorem sheetMark_congr {μ : Fin (sheetCorners hS t₀).card → ℝ}
    (h : ∀ x ∈ u, cornerLift hS t₀ t x = cornerLift hS t₀ t' x) :
    sheetMark hS t₀ μ t u = sheetMark hS t₀ μ t' u := by
  rw [sheetMark, sheetMark, copyIndices, copyIndices, Finset.image_congr h]

/-- The coordinates of a listed face. -/
theorem copyIndices_eq (hu : u ⊆ t) {ι : E → Fin (sheetCorners hS t₀).card}
    (hι : ∀ x ∈ t, cornerLift hS t₀ t x = Pi.single (ι x) 1) :
    copyIndices hS t₀ t u = u.image ι := by
  ext i
  simp only [copyIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, single_injective ((hι x (hu hx)).symm.trans e)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hι x (hu hx)⟩

/-- A coordinate off the corners of a face is zero on it. -/
theorem apply_eq_zero_of_mem_hull {s : Finset (SheetSpace hS t₀)}
    (hs : s ∈ (sheetSurface hS t₀).faces) {i : Fin (sheetCorners hS t₀).card}
    (hi : (Pi.single i 1 : SheetSpace hS t₀) ∉ s)
    (hy : y ∈ convexHull ℝ (s : Set (SheetSpace hS t₀))) : y i = 0 := by
  refine convexHull_min (fun p hp => ?_)
    ((convex_singleton (0 : ℝ)).linear_preimage (LinearMap.proj i)) hy
  obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨j, hj⟩ := exists_cornerLift_eq_single ht (hu hx)
  show cornerLift hS t₀ t x i = 0
  rw [hj, Pi.single_eq_of_ne]
  rintro rfl
  exact hi (hj ▸ Finset.mem_image_of_mem _ hx)

/-- The coordinates are those of a combination. -/
theorem coords_spec (hy : y ∈ (sheetSurface hS t₀).space) : (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  refine convexHull_min (t := {y : SheetSpace hS t₀ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1})
    (fun p hp => ?_) ?_ hys
  · obtain ⟨t, ht, u, hu, -, rfl⟩ := mem_sheetSurface.1 hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj⟩ := exists_cornerLift_eq_single ht (hu hx)
    rw [hj]
    exact ⟨fun i => by by_cases h : i = j <;> simp [h], Finset.sum_pi_single' j 1 _ |>.trans
      (if_pos (Finset.mem_univ j))⟩
  · rintro p ⟨hp, hp1⟩ q ⟨hq, hq1⟩ a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · have := hp i
      have := hq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp1, hq1, mul_one, hab]

variable {ι : E → Fin (sheetCorners hS t₀).card}

/-- **The copy of a face in coordinates.** -/
theorem mem_copy_iff (ht : t ∈ sheet hS t₀) (hu : u ⊆ t) (hne : u.Nonempty)
    (hι : ∀ x ∈ t, cornerLift hS t₀ t x = Pi.single (ι x) 1) :
    y ∈ convexHull ℝ ((u.image (cornerLift hS t₀ t) : Finset (SheetSpace hS t₀)) : Set _) ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i ∉ u.image ι, y i = 0 := by
  constructor
  · intro hy
    have hs : u.image (cornerLift hS t₀ t) ∈ (sheetSurface hS t₀).faces :=
      mem_sheetSurface.2 ⟨t, ht, u, hu, hne, rfl⟩
    refine ⟨(coords_spec (mem_space_iff.2 ⟨_, hs, hy⟩)).1,
      (coords_spec (mem_space_iff.2 ⟨_, hs, hy⟩)).2, fun i hi =>
      apply_eq_zero_of_mem_hull hs (fun hm => hi ?_) hy⟩
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
    exact Finset.mem_image.2 ⟨x, hx, single_injective ((hι x (hu hx)).symm.trans e)⟩
  · rintro ⟨h0, h1, hsupp⟩
    have hy : ∑ i ∈ u.image ι, y i • (Pi.single i 1 : SheetSpace hS t₀) = y := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hsupp i hi, zero_smul]]
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hy]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi => ?_
    · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hsupp i hi, h1]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 (hι x (hu hx) ▸ Finset.mem_image_of_mem _ hx))

/-- **The middles are inside.** -/
theorem sheetMark_mem_openFace {μ : Fin (sheetCorners hS t₀).card → ℝ} (hμ : ∀ i, 0 < μ i)
    (hu : u ⊆ t) (hne : u.Nonempty)
    (hι : ∀ x ∈ t, cornerLift hS t₀ t x = Pi.single (ι x) 1) :
    sheetMark hS t₀ μ t u ∈ openFace (u.image (cornerLift hS t₀ t)) := by
  classical
  rw [sheetMark, copyIndices_eq hu hι]
  set I := u.image ι
  have hI : I.Nonempty := hne.image _
  have hinj : InjOn (fun i => (Pi.single i 1 : SheetSpace hS t₀)) I := single_injective.injOn
  have hset : u.image (cornerLift hS t₀ t) =
      I.image fun i => (Pi.single i 1 : SheetSpace hS t₀) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => hι x (hu hx)
  have hs : 0 < ∑ j ∈ I, μ j := Finset.sum_pos (fun j _ => hμ j) hI
  refine ⟨fun p => (∑ i, μ i * p i) / ∑ j ∈ I, μ j, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hset ▸ hp)
    have := hμ i
    simp [Pi.single_apply]
    positivity
  · rw [hset, Finset.sum_image hinj]
    simp [Pi.single_apply]
    rw [← Finset.sum_div, div_self hs.ne']
  · rw [hset, Finset.sum_image hinj]
    funext k
    simp [Finset.sum_apply, Pi.single_apply, cellMark]

end Canon.ShadowRow

end
