/-
Gluing continuous maps along the cells of one dimension of a CW complex.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# The skeleton of a CW complex is glued from the previous one and the cells

Let `C` be a CW complex relative to `D` in a Hausdorff space, in the sense of Mathlib's
`Topology.RelCWComplex`, and write `skeletonLT C n` for the union of `D` and the cells of
dimension less than `n`. The skeleton `skeletonLT C (n + 1)` has the topology of the space obtained
from `skeletonLT C n` by attaching the closed unit balls of the `n`-cells along their
characteristic maps:

* `isClosed_of_subset_skeletonLT_succ`: a subset of `skeletonLT C (n + 1)` is closed if its part
  in `skeletonLT C n` is closed and it meets every closed `n`-cell in a closed set;
* `exists_continuousMap_skeletonLT_succ`: a continuous map on `skeletonLT C n` and continuous
  maps on the closed balls of the `n`-cells that agree along the characteristic maps on the
  spheres glue to a continuous map on `skeletonLT C (n + 1)`;
* `exists_continuousMap_skeletonLT_succ_prod`: the same for a family of deformations of the
  closed balls, parametrised by a locally compact space and fixing the spheres;
* `exists_isOpen_inter_skeletonLT_succ_eq_openCell`: an open `n`-cell is open in
  `skeletonLT C (n + 1)`;
* `exists_isOpen_inter_skeletonLT_succ_eq_map_image`: a characteristic map carries the open
  subsets of the open unit ball to open subsets of `skeletonLT C (n + 1)`;
* `isClosed_iUnion_map_image_closedBall_half`: the union of the images of the closed balls of
  radius one half of all `n`-cells is closed;
* `exists_cellAttachment`: the same facts for `skeletonLT C (n + 1)` as a space of its own, with
  the characteristic maps as continuous maps into it.
-/

open Metric Set

namespace Topology.RelCWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- A point of an open `n`-cell does not lie in the skeleton of the cells of dimension less
than `n`. -/
theorem notMem_skeletonLT_of_mem_openCell {n : ℕ} {i : cell C n} {x : X}
    (hx : x ∈ openCell n i) : x ∉ (skeletonLT C n : Set X) := fun h =>
  (disjoint_skeletonLT_openCell (C := C) (n := n) (m := n) (j := i) le_rfl).le_bot ⟨h, hx⟩

/-- The characteristic map of an `n`-cell takes a point of the closed ball into the skeleton of
the cells of dimension less than `n` exactly when the point lies on the sphere. -/
theorem map_mem_skeletonLT_iff {n : ℕ} (i : cell C n) {x : Fin n → ℝ}
    (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    map n i x ∈ (skeletonLT C n : Set X) ↔ x ∈ sphere (0 : Fin n → ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => cellFrontier_subset_skeletonLT n i ⟨x, h, rfl⟩⟩
  by_contra hs
  have hb : x ∈ ball (0 : Fin n → ℝ) 1 := by
    rw [mem_closedBall] at hx
    rw [mem_sphere] at hs
    exact mem_ball.2 (lt_of_le_of_ne hx hs)
  exact notMem_skeletonLT_of_mem_openCell (mem_image_of_mem _ hb) h

omit [T2Space X] in
/-- Two points of open unit balls with the same image under characteristic maps of `n`-cells
belong to the same cell and are equal. -/
theorem eq_of_map_eq_map {n : ℕ} {i j : cell C n} {x y : Fin n → ℝ}
    (hx : x ∈ ball (0 : Fin n → ℝ) 1) (hy : y ∈ ball (0 : Fin n → ℝ) 1)
    (h : map n i x = map n j y) : i = j ∧ x = y := by
  have hij : i = j := by
    have := eq_of_not_disjoint_openCell (C := C) (n := n) (j := i) (m := n) (i := j)
      (not_disjoint_iff.2 ⟨map n i x, mem_image_of_mem _ hx, h ▸ mem_image_of_mem _ hy⟩)
    simpa using this
  subst hij
  refine ⟨rfl, (map n i).injOn ?_ ?_ h⟩
  · rw [source_eq n i]; exact hx
  · rw [source_eq n i]; exact hy

/-- A subset `A` of the skeleton of the cells of dimension at most `n` is closed as soon as its
part in the skeleton of the cells of dimension less than `n` is closed and it meets every closed
`n`-cell in a closed set. -/
theorem isClosed_of_subset_skeletonLT_succ {n : ℕ} {A : Set X}
    (hA : A ⊆ (skeletonLT C (n + 1) : Set X))
    (hB : IsClosed (A ∩ (skeletonLT C n : Set X)))
    (hcell : ∀ i : cell C n, IsClosed (A ∩ closedCell n i)) : IsClosed A := by
  have hD : D ⊆ (skeletonLT C n : Set X) := (skeletonLT C n).base_subset
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hA.trans (skeletonLT C _).subset_complex) ?_ fun m _ j => ?_
  · have : A ∩ D = A ∩ (skeletonLT C n : Set X) ∩ D := by
      rw [inter_assoc, inter_eq_right.2 hD]
    rw [this]
    exact hB.inter (isClosedBase C)
  · rcases lt_trichotomy m n with hmn | rfl | hmn
    · right
      have hsub : closedCell m j ⊆ (skeletonLT C n : Set X) :=
        (closedCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hmn))
      have : A ∩ closedCell m j = A ∩ (skeletonLT C n : Set X) ∩ closedCell m j := by
        rw [inter_assoc, inter_eq_right.2 hsub]
      rw [this]
      exact hB.inter isClosed_closedCell
    · exact Or.inr (hcell j)
    · left
      exact (disjoint_skeletonLT_openCell (C := C) (n := ((n + 1 : ℕ) : ℕ∞)) (m := m) (j := j)
        (by exact_mod_cast hmn)).mono_left hA

/-- The skeleton of the cells of dimension at most `n` is glued from the skeleton of the cells of
dimension less than `n` and the closed balls of the `n`-cells: a continuous map `gB` on the
smaller skeleton and continuous maps `g i` on the closed unit balls, one for each `n`-cell `i`,
such that `g i` agrees on the sphere with `gB` composed with the characteristic map, are the
restrictions of one continuous map `f` on the bigger skeleton. -/
theorem exists_continuousMap_skeletonLT_succ {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (gB : C(↥(skeletonLT C n : Set X), Z))
    (g : cell C n → C(closedBall (0 : Fin n → ℝ) 1, Z))
    (hg : ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1)
      (hx : (x : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1),
      g i x = gB ⟨map n i x, cellFrontier_subset_skeletonLT n i ⟨x, hx, rfl⟩⟩) :
    ∃ f : C(↥(skeletonLT C (n + 1) : Set X), Z),
      (∀ (b : X) (hb : b ∈ (skeletonLT C n : Set X)),
        f ⟨b, skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hb⟩ = gB ⟨b, hb⟩) ∧
      ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1),
        f ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ = g i x := by
  classical
  have hS : (skeletonLT C n : Set X) ⊆ skeletonLT C (n + 1) :=
    skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
  -- a point of the bigger skeleton outside the smaller one lies in a closed `n`-cell
  have hcover : ∀ b : ↥(skeletonLT C (n + 1) : Set X), (b : X) ∉ (skeletonLT C n : Set X) →
      ∃ p : cell C n × closedBall (0 : Fin n → ℝ) 1, map n p.1 p.2 = (b : X) := by
    intro b hb
    have hb' : (b : X) ∈ (skeletonLT C n : Set X) ∪ ⋃ j : cell C n, closedCell n j := by
      rw [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact b.2
    rcases hb' with h | h
    · exact absurd h hb
    · obtain ⟨i, x, hx, hxb⟩ := mem_iUnion.1 h
      exact ⟨(i, ⟨x, hx⟩), hxb⟩
  let F : ↥(skeletonLT C (n + 1) : Set X) → Z := fun b =>
    if h : (b : X) ∈ (skeletonLT C n : Set X) then gB ⟨b, h⟩
    else g (Classical.choose (hcover b h)).1 (Classical.choose (hcover b h)).2
  have hFB : ∀ (b : X) (hb : b ∈ (skeletonLT C n : Set X)), F ⟨b, hS hb⟩ = gB ⟨b, hb⟩ := by
    intro b hb
    simp only [F, dif_pos hb]
  have hFg : ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1),
      F ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ = g i x := by
    intro i x
    by_cases h : (map n i x : X) ∈ (skeletonLT C n : Set X)
    · rw [hFB _ h]
      exact (hg i x ((map_mem_skeletonLT_iff i x.2).1 h)).symm
    · have hx : (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
        have h1 := x.2
        rw [mem_closedBall] at h1
        exact mem_ball.2 (lt_of_le_of_ne h1 fun h2 =>
          h ((map_mem_skeletonLT_iff i x.2).2 (mem_sphere.2 h2)))
      simp only [F, dif_neg h]
      have hspec : map n (Classical.choose
            (hcover ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ h)).1
          (Classical.choose
            (hcover ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ h)).2 =
          map n i x := Classical.choose_spec
        (hcover ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ h)
      set p := Classical.choose
        (hcover ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩ h) with hp
      have hy : (p.2 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
        have h1 := p.2.2
        rw [mem_closedBall] at h1
        exact mem_ball.2 (lt_of_le_of_ne h1 fun h2 =>
          h (hspec ▸ (map_mem_skeletonLT_iff p.1 p.2.2).2 (mem_sphere.2 h2)))
      obtain ⟨h1, h2⟩ := eq_of_map_eq_map hy hx hspec
      have h3 : p.2 = x := Subtype.ext h2
      rw [h1, h3]
  have hcont : Continuous F := by
    rw [continuous_iff_isClosed]
    intro K hK
    have hAK : IsClosed (Subtype.val '' (F ⁻¹' K) : Set X) := by
      refine isClosed_of_subset_skeletonLT_succ (C := C) (n := n) ?_ ?_ fun i => ?_
      · rintro _ ⟨b, -, rfl⟩
        exact b.2
      · have : (Subtype.val '' (F ⁻¹' K) : Set X) ∩ (skeletonLT C n : Set X) =
            Subtype.val '' (gB ⁻¹' K) := by
          ext b
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, hb⟩
            refine ⟨⟨c, hb⟩, ?_, rfl⟩
            have := hFB c hb
            simp only [mem_preimage] at hc ⊢
            rwa [← this]
          · rintro ⟨c, hc, rfl⟩
            refine ⟨⟨⟨c, hS c.2⟩, ?_, rfl⟩, c.2⟩
            simp only [mem_preimage] at hc ⊢
            rwa [hFB c c.2]
        rw [this]
        exact (skeletonLT C n).closed.isClosedEmbedding_subtypeVal.isClosedMap _
          (hK.preimage gB.continuous)
      · have : (Subtype.val '' (F ⁻¹' K) : Set X) ∩ closedCell n i =
            (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) '' (g i ⁻¹' K) := by
          ext b
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, x, hx, hxc⟩
            refine ⟨⟨x, hx⟩, ?_, hxc⟩
            have := hFg i ⟨x, hx⟩
            simp only [mem_preimage] at hc ⊢
            rw [← this]
            convert hc using 2
            exact Subtype.ext hxc
          · rintro ⟨x, hx, rfl⟩
            refine ⟨⟨⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩, ?_, rfl⟩,
              x, x.2, rfl⟩
            simp only [mem_preimage] at hx ⊢
            rwa [hFg i x]
        rw [this]
        have hc : Continuous fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x :=
          (continuousOn n i).domRestrict
        exact ((hK.preimage (g i).continuous).isCompact.image hc).isClosed
    have h2 : F ⁻¹' K = Subtype.val ⁻¹' (Subtype.val '' (F ⁻¹' K)) :=
      (preimage_image_eq _ Subtype.val_injective).symm
    rw [h2]
    exact hAK.preimage continuous_subtype_val
  exact ⟨⟨F, hcont⟩, hFB, hFg⟩

/-- An open `n`-cell is open in the skeleton of the cells of dimension at most `n`: it is the
trace on that skeleton of an open set of the ambient space. -/
theorem exists_isOpen_inter_skeletonLT_succ_eq_openCell (n : ℕ) (i : cell C n) :
    ∃ O : Set X, IsOpen O ∧ O ∩ (skeletonLT C (n + 1) : Set X) = openCell n i := by
  classical
  set B : Set X := (skeletonLT C n : Set X) ∪ ⋃ j ∈ {j : cell C n | j ≠ i}, closedCell n j
    with hB
  have hS : (skeletonLT C n : Set X) ⊆ skeletonLT C (n + 1) :=
    skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
  -- a closed `n`-cell other than `i` does not meet the open cell `i`
  have hdisj : ∀ j : cell C n, j ≠ i → Disjoint (closedCell n j) (openCell n i) := by
    intro j hj
    rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
    refine ⟨?_, disjoint_openCell_of_ne (by simpa using hj)⟩
    exact (disjoint_skeletonLT_openCell (C := C) (n := (n : ℕ∞)) (m := n) (j := i)
      le_rfl).mono_left (cellFrontier_subset_skeletonLT n j)
  have hBi : Disjoint B (openCell n i) := by
    rw [hB, disjoint_union_left, disjoint_iUnion₂_left]
    exact ⟨disjoint_skeletonLT_openCell le_rfl, fun j hj => hdisj j hj⟩
  have hBS : B ⊆ (skeletonLT C (n + 1) : Set X) := by
    rw [hB]
    exact union_subset hS (iUnion₂_subset fun j _ => closedCell_subset_skeletonLT n j)
  have hBclosed : IsClosed B := by
    refine isClosed_of_subset_skeletonLT_succ (C := C) (n := n) hBS ?_ fun j => ?_
    · rw [inter_eq_right.2 (subset_union_left : (skeletonLT C n : Set X) ⊆ B)]
      exact (skeletonLT C n).closed
    · by_cases hj : j = i
      · subst hj
        have : B ∩ closedCell n j = cellFrontier n j := by
          rw [← cellFrontier_union_openCell_eq_closedCell, inter_union_distrib_left,
            hBi.inter_eq, union_empty, inter_eq_right]
          exact (cellFrontier_subset_skeletonLT n j).trans subset_union_left
        rw [this]
        exact isClosed_cellFrontier
      · have hjB : closedCell n j ⊆ ⋃ j ∈ {j : cell C n | j ≠ i}, closedCell n j :=
          subset_biUnion_of_mem (u := fun j => closedCell n j) (show j ∈ {j | j ≠ i} from hj)
        have : closedCell n j ⊆ B := hjB.trans subset_union_right
        rw [inter_eq_right.2 this]
        exact isClosed_closedCell
  refine ⟨Bᶜ, hBclosed.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hx⟩
    have hx' : x ∈ (skeletonLT C n : Set X) ∪ ⋃ j : cell C n, closedCell n j := by
      rw [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact hx
    rcases hx' with h | h
    · exact absurd (Or.inl h) hxB
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hji : j = i := by
        by_contra hji
        exact hxB (Or.inr (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj))
      subst hji
      rw [← cellFrontier_union_openCell_eq_closedCell] at hj
      rcases hj with hj | hj
      · exact absurd (Or.inl (cellFrontier_subset_skeletonLT n j hj)) hxB
      · exact hj
  · intro hx
    exact ⟨fun hxB => hBi.le_bot ⟨hxB, hx⟩, openCell_subset_skeletonLT n i hx⟩

/-- Deformations of the closed balls of the `n`-cells that fix the spheres glue to a deformation
of the skeleton: for a locally compact parameter space `Y` (the unit interval for a homotopy) and
continuous maps `γ i` from the closed unit ball times `Y` to the closed unit ball, one for each
`n`-cell `i`, with `γ i (x, s) = x` for `x` on the sphere, there is a continuous map `Γ` from the
skeleton of the cells of dimension at most `n` times `Y` to that skeleton which fixes every point
of the skeleton of the cells of dimension less than `n` and is carried to `γ i` by the
characteristic map of the cell `i`. -/
theorem exists_continuousMap_skeletonLT_succ_prod {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] (n : ℕ)
    (γ : cell C n → C(closedBall (0 : Fin n → ℝ) 1 × Y, closedBall (0 : Fin n → ℝ) 1))
    (hγ : ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1) (s : Y),
      (x : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 → γ i (x, s) = x) :
    ∃ Γ : C(↥(skeletonLT C (n + 1) : Set X) × Y, ↥(skeletonLT C (n + 1) : Set X)),
      (∀ (b : X) (hb : b ∈ (skeletonLT C n : Set X)) (s : Y),
        (Γ (⟨b, skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hb⟩, s) : X) = b) ∧
      ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1) (s : Y),
        (Γ (⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩, s) : X) =
          map n i (γ i (x, s)) := by
  have hS : (skeletonLT C n : Set X) ⊆ skeletonLT C (n + 1) :=
    skeletonLT_mono (by exact_mod_cast Nat.le_succ n)
  let gB : C(↥(skeletonLT C n : Set X), C(Y, ↥(skeletonLT C (n + 1) : Set X))) :=
    ContinuousMap.curry ⟨fun p : ↥(skeletonLT C n : Set X) × Y =>
      (⟨p.1, hS p.1.2⟩ : ↥(skeletonLT C (n + 1) : Set X)), by fun_prop⟩
  let g : cell C n →
      C(closedBall (0 : Fin n → ℝ) 1, C(Y, ↥(skeletonLT C (n + 1) : Set X))) := fun i =>
    ContinuousMap.curry ⟨fun p : closedBall (0 : Fin n → ℝ) 1 × Y =>
      (⟨map n i (γ i p), closedCell_subset_skeletonLT n i ⟨_, (γ i p).2, rfl⟩⟩ :
        ↥(skeletonLT C (n + 1) : Set X)),
      Continuous.subtype_mk ((continuousOn n i).comp_continuous
        (continuous_subtype_val.comp (γ i).continuous) fun p => (γ i p).2) _⟩
  obtain ⟨f, hfB, hfg⟩ := exists_continuousMap_skeletonLT_succ (C := C) n gB g (by
    intro i x hx
    ext s
    simp only [g, gB, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
    rw [hγ i x s hx])
  refine ⟨f.uncurry, fun b hb s => ?_, fun i x s => ?_⟩
  · simp only [ContinuousMap.uncurry_apply, Function.uncurry, hfB b hb]
    rfl
  · simp only [ContinuousMap.uncurry_apply, Function.uncurry, hfg i x]
    rfl

/-- A closed `n`-cell does not meet the open `n`-cell of another index. -/
theorem disjoint_closedCell_openCell_of_ne {n : ℕ} {i j : cell C n} (hj : j ≠ i) :
    Disjoint (closedCell n j) (openCell n i) := by
  rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
  refine ⟨?_, disjoint_openCell_of_ne (by simpa using hj)⟩
  exact (disjoint_skeletonLT_openCell (C := C) (n := (n : ℕ∞)) (m := n) (j := i)
    le_rfl).mono_left (cellFrontier_subset_skeletonLT n j)

/-- The image under the characteristic map of an `n`-cell of a set of points of norm less than
one, open in the closed unit ball, is open in the skeleton of the cells of dimension at most
`n`: it is the trace on that skeleton of an open set of the ambient space. -/
theorem exists_isOpen_inter_skeletonLT_succ_eq_map_image (n : ℕ) (i : cell C n)
    (U : Set (closedBall (0 : Fin n → ℝ) 1)) (hU : IsOpen U)
    (hU1 : ∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) :
    ∃ O : Set X, IsOpen O ∧ O ∩ (skeletonLT C (n + 1) : Set X) =
      (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) '' U := by
  classical
  set V : Set X := (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) '' U with hV
  have hc : Continuous fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x :=
    (continuousOn n i).domRestrict
  have hVo : V ⊆ openCell n i := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 (hU1 x hx))
  have hVS : V ⊆ (skeletonLT C (n + 1) : Set X) := hVo.trans (openCell_subset_skeletonLT n i)
  set A : Set X := (skeletonLT C (n + 1) : Set X) \ V with hA
  have hAclosed : IsClosed A := by
    refine isClosed_of_subset_skeletonLT_succ (C := C) (n := n) sdiff_subset ?_ fun j => ?_
    · have : A ∩ (skeletonLT C n : Set X) = (skeletonLT C n : Set X) := by
        refine inter_eq_right.2 fun x hx => ⟨skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hx,
          fun hxV => notMem_skeletonLT_of_mem_openCell (hVo hxV) hx⟩
      rw [this]
      exact (skeletonLT C n).closed
    · by_cases hj : j = i
      · subst hj
        have : A ∩ closedCell n j =
            (fun x : closedBall (0 : Fin n → ℝ) 1 => map n j x) '' Uᶜ := by
          ext b
          constructor
          · rintro ⟨⟨-, hbV⟩, x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, fun hxU => hbV ⟨⟨x, hx⟩, hxU, rfl⟩, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨⟨closedCell_subset_skeletonLT n j ⟨x, x.2, rfl⟩, ?_⟩, x, x.2, rfl⟩
            rintro ⟨u, hu, hux⟩
            change map n j (u : Fin n → ℝ) = map n j (x : Fin n → ℝ) at hux
            have hub : (u : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 :=
              mem_ball_zero_iff.2 (hU1 u hu)
            have hxb : (x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
              have h1 := x.2
              rw [mem_closedBall] at h1
              refine mem_ball.2 (lt_of_le_of_ne h1 fun h2 => ?_)
              have h3 : map n j (x : Fin n → ℝ) ∈ (skeletonLT C n : Set X) :=
                (map_mem_skeletonLT_iff j x.2).2 (mem_sphere.2 h2)
              rw [← hux] at h3
              exact notMem_skeletonLT_of_mem_openCell (mem_image_of_mem _ hub) h3
            exact hx ((Subtype.ext (eq_of_map_eq_map hub hxb hux).2 : u = x) ▸ hu)
        rw [this]
        exact (hU.isClosed_compl.isCompact.image hc).isClosed
      · have : A ∩ closedCell n j = closedCell n j := by
          refine inter_eq_right.2 fun x hx => ⟨closedCell_subset_skeletonLT n j hx, fun hxV => ?_⟩
          exact (disjoint_closedCell_openCell_of_ne hj).le_bot ⟨hx, hVo hxV⟩
        rw [this]
        exact isClosed_closedCell
  refine ⟨Aᶜ, hAclosed.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨hxA, hx⟩
    by_contra hxV
    exact hxA ⟨hx, hxV⟩
  · intro hx
    exact ⟨fun hxA => hxA.2 hx, hVS hx⟩

/-- The union over the `n`-cells of the images under the characteristic maps of the closed
balls of radius one half is closed. -/
theorem isClosed_iUnion_map_image_closedBall_half (n : ℕ) :
    IsClosed (⋃ i : cell C n, (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) ''
      {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) := by
  classical
  have hc : ∀ i : cell C n, Continuous fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x :=
    fun i => (continuousOn n i).domRestrict
  have hopen : ∀ i : cell C n, (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) ''
      {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹} ⊆ openCell n i := by
    rintro i _ ⟨x, hx, rfl⟩
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 (lt_of_le_of_lt hx ?_))
    norm_num
  refine isClosed_of_subset_skeletonLT_succ (C := C) (n := n) ?_ ?_ fun j => ?_
  · exact iUnion_subset fun i => (hopen i).trans (openCell_subset_skeletonLT n i)
  · have : (⋃ i : cell C n, (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) ''
        {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) ∩ (skeletonLT C n : Set X) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      exact notMem_skeletonLT_of_mem_openCell (hopen i hi) hx.2
    rw [this]
    exact isClosed_empty
  · have : (⋃ i : cell C n, (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) ''
        {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) ∩ closedCell n j =
        (fun x : closedBall (0 : Fin n → ℝ) 1 => map n j x) ''
          {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹} := by
      ext b
      constructor
      · rintro ⟨hb, hbj⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hb
        by_cases hij : i = j
        · subst hij
          exact hi
        · exact absurd ⟨hbj, hopen i hi⟩
            (fun h => (disjoint_closedCell_openCell_of_ne (Ne.symm hij)).le_bot h)
      · intro hb
        refine ⟨mem_iUnion.2 ⟨j, hb⟩, ?_⟩
        obtain ⟨x, -, rfl⟩ := hb
        exact ⟨x, x.2, rfl⟩
    rw [this]
    have hK : IsClosed {x : closedBall (0 : Fin n → ℝ) 1 | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹} :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    exact (hK.isCompact.image (hc j)).isClosed

/-- The skeleton of the cells of dimension at most `n`, as a space of its own, is obtained from
the skeleton of the cells of dimension less than `n` by attaching the closed unit balls of the
`n`-cells. The characteristic maps, taken with values in the bigger skeleton, form a family
`Ψ` of continuous maps such that: the smaller skeleton is closed; every point outside it lies
in the image of some `Ψ i`; each `Ψ i` carries the open subsets of the closed ball that consist
of points of norm less than one to open sets; the union of the images of the closed balls of
radius one half is closed; and every deformation `γ` of the closed ball that fixes the sphere
is carried by all the `Ψ i` at once to one deformation of the bigger skeleton that fixes the
smaller one. -/
theorem exists_cellAttachment (n : ℕ) :
    ∃ Ψ : cell C n → C(closedBall (0 : Fin n → ℝ) 1, ↥(skeletonLT C (n + 1) : Set X)),
      (∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1), (Ψ i x : X) = map n i x) ∧
      IsClosed {y : ↥(skeletonLT C (n + 1) : Set X) | (y : X) ∈ (skeletonLT C n : Set X)} ∧
      (∀ y : ↥(skeletonLT C (n + 1) : Set X), (y : X) ∉ (skeletonLT C n : Set X) →
        ∃ i x, Ψ i x = y) ∧
      (∀ (i : cell C n) (U : Set (closedBall (0 : Fin n → ℝ) 1)), IsOpen U →
        (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ i '' U)) ∧
      IsClosed (⋃ i, Ψ i '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) ∧
      ∀ γ : C(closedBall (0 : Fin n → ℝ) 1 × unitInterval, closedBall (0 : Fin n → ℝ) 1),
        (∀ (x : closedBall (0 : Fin n → ℝ) 1) (s : unitInterval),
          ‖(x : Fin n → ℝ)‖ = 1 → γ (x, s) = x) →
        ∃ Γ : C(↥(skeletonLT C (n + 1) : Set X) × unitInterval,
            ↥(skeletonLT C (n + 1) : Set X)),
          (∀ (y : ↥(skeletonLT C (n + 1) : Set X)) (s : unitInterval),
            (y : X) ∈ (skeletonLT C n : Set X) → Γ (y, s) = y) ∧
          ∀ (i : cell C n) (x : closedBall (0 : Fin n → ℝ) 1) (s : unitInterval),
            Γ (Ψ i x, s) = Ψ i (γ (x, s)) := by
  classical
  have hc : ∀ i : cell C n, Continuous fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x :=
    fun i => (continuousOn n i).domRestrict
  let Ψ : cell C n → C(closedBall (0 : Fin n → ℝ) 1, ↥(skeletonLT C (n + 1) : Set X)) :=
    fun i => ⟨fun x => ⟨map n i x, closedCell_subset_skeletonLT n i ⟨x, x.2, rfl⟩⟩,
      (hc i).subtype_mk _⟩
  have himage : ∀ (i : cell C n) (U : Set (closedBall (0 : Fin n → ℝ) 1)),
      Ψ i '' U = Subtype.val ⁻¹'
        ((fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) '' U) := by
    intro i U
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext hxy⟩
  refine ⟨Ψ, fun i x => rfl, ?_, fun y hy => ?_, fun i U hU hU1 => ?_, ?_, fun γ hγ => ?_⟩
  · exact (skeletonLT C n).closed.preimage continuous_subtype_val
  · have hy' : (y : X) ∈ (skeletonLT C n : Set X) ∪ ⋃ j : cell C n, closedCell n j := by
      rw [skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact y.2
    rcases hy' with h | h
    · exact absurd h hy
    · obtain ⟨i, x, hx, hxy⟩ := mem_iUnion.1 h
      exact ⟨i, ⟨x, hx⟩, Subtype.ext hxy⟩
  · obtain ⟨O, hO, hOV⟩ := exists_isOpen_inter_skeletonLT_succ_eq_map_image (C := C) n i U hU hU1
    have : Ψ i '' U = Subtype.val ⁻¹' O := by
      rw [himage, ← hOV]
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, y.2⟩⟩
    rw [this]
    exact hO.preimage continuous_subtype_val
  · have : (⋃ i, Ψ i '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) = Subtype.val ⁻¹'
        (⋃ i : cell C n, (fun x : closedBall (0 : Fin n → ℝ) 1 => map n i x) ''
          {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) := by
      rw [preimage_iUnion]
      exact iUnion_congr fun i => himage i _
    rw [this]
    exact (isClosed_iUnion_map_image_closedBall_half (C := C) n).preimage continuous_subtype_val
  · obtain ⟨Γ, hΓB, hΓg⟩ := exists_continuousMap_skeletonLT_succ_prod (C := C) (Y := unitInterval)
      n (fun _ => γ) fun _ x s hx => hγ x s (mem_sphere_zero_iff_norm.1 hx)
    exact ⟨Γ, fun y s hy => Subtype.ext (hΓB y hy s), fun i x s => Subtype.ext (hΓg i x s)⟩

end Topology.RelCWComplex
