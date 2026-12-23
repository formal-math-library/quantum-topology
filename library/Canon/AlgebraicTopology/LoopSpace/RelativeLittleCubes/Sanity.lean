import Canon.AlgebraicTopology.LoopSpace.RelativeLittleCubes
import Canon.AlgebraicTopology.Operad.LittleCubeMap
import Canon.Lemmas.AlgebraicTopology.RelativeLittleCubes
import Canon.Lemmas.FoundationalLemmas.RelLittleCubesMonad
import Canon.Lemmas.FoundationalLemmas.RelativeLittleCubes.Projection
import Canon.Lemmas.FoundationalLemmas.RelativeLittleCubes.RectilinearMap
import Canon.Lemmas.FoundationalLemmas.RelativeLittleCubes.RestrictedQuotient
import Canon.Lemmas.FoundationalLemmas.RelativeLittleCubes.Topology
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for the relative little cubes construction

* Little cubes: the coefficients of a little cube are described by inequalities; its map is
  injective and increasing in each coordinate; its image is the open box between the images of
  the corners of the unit cube and determines the cube; every such box in the unit cube occurs.
  The region to the right of a cube is an open box in the unit cube that contains the cube, and
  is the cube itself when the cube reaches the right face.  A cube avoids the region to the
  right of another cube when it lies on the left of its left face or the two are separated in
  another coordinate; among disjoint cubes the region could as well start at the right face.
* Tuples of little cubes: the cubes are distinct; in dimension `0` there are no two cubes; in
  every dimension `n ≥ 1` there are tuples of any length.
* The space `CₙX`: the two relations; a class is determined by its cubes with labels other
  than the base point, and labels are not permuted without their cubes; the base point and the
  stages of the filtration, the `k`-th being the classes with at most `k` labels other than the
  base point; `CₙX` of a point; the maps `Cₙf`, which compose and are continuous; the closed
  sets; continuous families of classes, through the base point of `CₙX` when a label passes
  through the base point of `X`; the base point is closed.
* The points of `Eₙ(X, A)`: membership is read off from any representative, although a class
  of `Eₙ(X, A)` may have representatives that are not admitted; it contains the classes of one
  cube, the classes with all labels in `A`, hence the image of `CₙA`, and it is all of `CₙX`
  for `A = X`; its stage `F₀` is the base point; it increases with `A`; a based map of pairs
  induces a map; it is closed for closed `A`; two cubes labelled outside `A` are separated in
  a coordinate other than the first, so that in dimension one at most one label lies outside
  `A`; for two cubes membership is decided by their positions.
* The space `Eₙ(X, A)`: its inclusion in `CₙX` is an embedding onto the set of the classes of
  the admitted pairs, a closed embedding for closed `A`, and a homeomorphism for `A = X`; a
  continuous based map of pairs induces a continuous map.
* Examples: the halves of the unit interval labelled in `(ℝ, {0, 1})`, where the class lies in
  `E₁` or not according to which half carries the label outside `A`; a continuous path in
  `E₁(ℝ, {0, 1})`; for `A = [0, 1)`, which is not closed, `E₁(ℝ, A)` is not closed; two squares
  in the plane, one above the other or side by side.
* The set `Eₙ(X, A)` is the quotient of the admitted pairs by the restricted relation; `CₙX` is
  the value of the monad of the little cubes operad, homeomorphically for Hausdorff `X`; for
  `A = {*}` forgetting the first coordinate maps `Eₙ₊₁(X, *)` onto `CₙX`.
* The topology: a cube slides continuously; with the compactly generated products the class of a
  cube need not depend continuously on a label in a space that is not compactly generated.
* The little cubes agree with those of `Operad.IsLittleCube`.
-/

namespace RelLittleCubes

variable {n : ℕ}

/-! ### Little cubes, their images and the regions to their right -/

/-- The coefficients `(a, b)` are those of a little cube exactly when `aᵢ > 0`, `bᵢ ≥ 0` and
`aᵢ + bᵢ ≤ 1` for all `i`. -/
theorem cube_iff (c : (Fin n → ℝ) × (Fin n → ℝ)) :
    ((∀ i, 0 < c.1 i) ∧ Set.MapsTo (affineMap c) (unitCube n) (unitCube n)) ↔
      ∀ i, 0 < c.1 i ∧ 0 ≤ c.2 i ∧ c.1 i + c.2 i ≤ 1 := by
  constructor
  · intro h i
    exact ⟨h.1 i, Cube.zero_le_shift ⟨c, h⟩ i, Cube.scale_add_shift_le_one ⟨c, h⟩ i⟩
  · intro h
    refine ⟨fun i => (h i).1, fun x hx => ?_⟩
    rw [mem_unitCube] at hx ⊢
    intro i
    have h1 := h i
    have h2 := hx i
    simp only [affineMap]
    constructor <;> nlinarith

/-- A value of the map `x ↦ a x + b`. -/
theorem affineMap_two_three_five :
    affineMap ((fun _ => 2, fun _ => 3) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (fun _ => 5) 0 = 13 := by
  norm_num [affineMap]

/-- The map of the little cube with the coefficients `(a, b)` is `x ↦ a x + b`. -/
theorem toFun_apply (c : Cube n) (x : Fin n → ℝ) (i : Fin n) :
    c.toFun x i = c.1.1 i * x i + c.1.2 i :=
  rfl

/-- The map of a little cube sends the open unit cube into itself. -/
theorem mapsTo_toFun (c : Cube n) : Set.MapsTo c.toFun (unitCube n) (unitCube n) :=
  c.2.2

/-- The map of a little cube increases in each coordinate. -/
theorem toFun_lt_toFun (c : Cube n) {x x' : Fin n → ℝ} {i : Fin n} (h : x i < x' i) :
    c.toFun x i < c.toFun x' i := by
  have h1 := c.2.1 i
  simp only [Cube.toFun, affineMap]
  nlinarith

/-- The map of a little cube is injective. -/
theorem toFun_injective (c : Cube n) : Function.Injective c.toFun := by
  intro x x' h
  funext i
  have h1 := congrFun h i
  simp only [Cube.toFun, affineMap, add_left_inj] at h1
  exact mul_left_cancel₀ (c.2.1 i).ne' h1

/-- The image of a little cube `c` is the open box between `c(0, …, 0)` and `c(1, …, 1)`. -/
theorem image_eq_pi (c : Cube n) :
    c.image = Set.univ.pi fun i => Set.Ioo (c.toFun 0 i) (c.toFun 1 i) := by
  rw [Cube.image_eq]
  simp only [Cube.toFun_zero_apply, Cube.toFun_one_apply]

/-- The image of a little cube lies in the open unit cube. -/
theorem image_subset_unitCube (c : Cube n) : c.image ⊆ unitCube n :=
  c.image_subset_unitCube

/-- Every open box with non-empty sides inside the unit cube is the image of a little cube. -/
theorem exists_image_eq_pi (lo hi : Fin n → ℝ) (h : ∀ i, 0 ≤ lo i ∧ lo i < hi i ∧ hi i ≤ 1) :
    ∃ c : Cube n, c.image = Set.univ.pi fun i => Set.Ioo (lo i) (hi i) :=
  ⟨Cube.ofCorners lo hi h, Cube.image_ofCorners lo hi h⟩

/-- A little cube is determined by its image. -/
theorem eq_of_image_eq {c d : Cube n} (h : c.image = d.image) : c = d := by
  have h1 : closure c.image = closure d.image := by rw [h]
  rw [Cube.image_eq, Cube.image_eq, closure_pi_set, closure_pi_set] at h1
  have hc : ∀ i, c.1.2 i < c.1.1 i + c.1.2 i := fun i => by have := c.2.1 i; linarith
  have hd : ∀ i, d.1.2 i < d.1.1 i + d.1.2 i := fun i => by have := d.2.1 i; linarith
  simp only [closure_Ioo (hc _).ne, closure_Ioo (hd _).ne] at h1
  have h2 : ∀ i, c.1.2 i = d.1.2 i ∧ c.1.1 i + c.1.2 i = d.1.1 i + d.1.2 i := fun i => by
    have h3 : c.1.2 ∈ Set.univ.pi fun i => Set.Icc (d.1.2 i) (d.1.1 i + d.1.2 i) :=
      h1 ▸ Set.mem_univ_pi.2 fun k => ⟨le_rfl, (hc k).le⟩
    have h4 : d.1.2 ∈ Set.univ.pi fun i => Set.Icc (c.1.2 i) (c.1.1 i + c.1.2 i) :=
      h1 ▸ Set.mem_univ_pi.2 fun k => ⟨le_rfl, (hd k).le⟩
    have h5 : (fun k => c.1.1 k + c.1.2 k) ∈
        Set.univ.pi fun i => Set.Icc (d.1.2 i) (d.1.1 i + d.1.2 i) :=
      h1 ▸ Set.mem_univ_pi.2 fun k => ⟨(hc k).le, le_rfl⟩
    have h6 : (fun k => d.1.1 k + d.1.2 k) ∈
        Set.univ.pi fun i => Set.Icc (c.1.2 i) (c.1.1 i + c.1.2 i) :=
      h1 ▸ Set.mem_univ_pi.2 fun k => ⟨(hd k).le, le_rfl⟩
    exact ⟨le_antisymm (Set.mem_univ_pi.1 h4 i).1 (Set.mem_univ_pi.1 h3 i).1,
      le_antisymm (Set.mem_univ_pi.1 h5 i).2 (Set.mem_univ_pi.1 h6 i).2⟩
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => (h2 i).1))
  have h3 := h2 i
  linarith

/-- The region to the right of a little cube `c` is the open box that starts at `c(0, …, 0)`,
reaches `1` in the first coordinate and ends with `c(1, …, 1)` in the other coordinates. -/
theorem shadow_eq_pi [NeZero n] (c : Cube n) :
    c.shadow = Set.univ.pi fun i =>
      Set.Ioo (c.toFun 0 i) (if i = 0 then 1 else c.toFun 1 i) := by
  rw [Cube.shadow_eq]
  simp only [Cube.toFun_zero_apply, Cube.toFun_one_apply]

/-- The region to the right of a little cube contains the image of the cube. -/
theorem image_subset_shadow [NeZero n] (c : Cube n) : c.image ⊆ c.shadow := by
  rw [Cube.shadow_eq, Cube.image_eq]
  refine Set.pi_mono fun i _ => Set.Ioo_subset_Ioo_right ?_
  split_ifs
  · exact c.scale_add_shift_le_one i
  · exact le_rfl

/-- The region to the right of a little cube lies in the open unit cube. -/
theorem shadow_subset_unitCube [NeZero n] (c : Cube n) : c.shadow ⊆ unitCube n := by
  rw [Cube.shadow_eq]
  refine Set.pi_mono fun i _ => Set.Ioo_subset_Ioo (c.zero_le_shift i) ?_
  split_ifs
  · exact le_rfl
  · exact c.scale_add_shift_le_one i

/-- For a little cube that reaches the right face of the unit cube, the region to its right is
its image. -/
theorem shadow_eq_image_of_right_face [NeZero n] (c : Cube n) (h : c.toFun 1 0 = 1) :
    c.shadow = c.image := by
  rw [Cube.shadow_eq, Cube.image_eq]
  congr 1
  funext i
  split_ifs with hi
  · subst hi
    rw [Cube.toFun_one_apply] at h
    rw [h]
  · rfl

/-- In dimension one, the region to the right of a little interval is the interval from its
left end to `1`. -/
theorem shadow_one (c : Cube 1) : c.shadow = {y | c.toFun 0 0 < y 0 ∧ y 0 < 1} := by
  rw [Cube.shadow_eq]
  ext y
  simp only [Set.mem_univ_pi, Set.mem_Ioo, Set.mem_ofPred_eq, Cube.toFun_zero_apply]
  constructor
  · intro h
    simpa using h 0
  · intro h i
    rw [Subsingleton.elim i 0]
    simpa using h

/-- The region to the right of the little cube `c` is disjoint from the image of the little
cube `d` exactly when `d` lies on the left of the left face of `c`, or the sides of `c` and `d`
are disjoint in a coordinate other than the first. -/
theorem disjoint_shadow_image_iff [NeZero n] (c d : Cube n) :
    Disjoint c.shadow d.image ↔ d.toFun 1 0 ≤ c.toFun 0 0 ∨
      ∃ i, i ≠ 0 ∧ (c.toFun 1 i ≤ d.toFun 0 i ∨ d.toFun 1 i ≤ c.toFun 0 i) := by
  rw [Cube.disjoint_shadow_image_iff]
  simp only [Cube.toFun_zero_apply, Cube.toFun_one_apply]

/-- Two little cubes have disjoint images exactly when their sides are disjoint in some
coordinate. -/
theorem disjoint_image_iff (c d : Cube n) :
    Disjoint c.image d.image ↔ ∃ i, c.toFun 1 i ≤ d.toFun 0 i ∨ d.toFun 1 i ≤ c.toFun 0 i := by
  rw [Cube.disjoint_image_iff]
  simp only [Cube.toFun_zero_apply, Cube.toFun_one_apply]

/-- A little cube whose image is disjoint from the image of a little cube `c` is disjoint from
the region to the right of `c` as soon as it is disjoint from the part of that region beyond the
right face of `c`: among disjoint cubes, the region could as well start at the right face. -/
theorem disjoint_shadow_of_disjoint_beyond [NeZero n] (c d : Cube n)
    (h : Disjoint c.image d.image)
    (h' : Disjoint {y | y 0 ∈ Set.Ioo (c.toFun 1 0) 1 ∧ ∃ z ∈ c.image, ∀ i, i ≠ 0 →
      y i = z i} d.image) :
    Disjoint c.shadow d.image := by
  have hc := c.2.1
  have hd := d.2.1
  have hd1 := d.scale_add_shift_le_one
  rw [Cube.disjoint_shadow_image_iff]
  rw [Cube.disjoint_image_iff] at h
  obtain ⟨i, hi⟩ := h
  by_cases h0 : i = 0
  · subst h0
    rcases hi with hi | hi
    · have hlt : c.1.1 0 + c.1.2 0 < 1 := by linarith [hd 0, hd1 0]
      have hbox : {y | y 0 ∈ Set.Ioo (c.toFun 1 0) 1 ∧ ∃ z ∈ c.image, ∀ i, i ≠ 0 →
          y i = z i} = Set.univ.pi fun i => Set.Ioo (if i = 0 then c.1.1 0 + c.1.2 0 else c.1.2 i)
            (if i = 0 then 1 else c.1.1 i + c.1.2 i) := by
        ext y
        simp only [Set.mem_ofPred_eq, Cube.toFun_one_apply, Cube.image_eq,
          Set.mem_univ_pi, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, z, hz, hyz⟩ k
          by_cases hk : k = 0
          · subst hk
            simp only [if_true]
            exact ⟨h1, h2⟩
          · rw [if_neg hk, if_neg hk, hyz k hk]
            exact hz k
        · intro hy
          refine ⟨by simpa using hy 0, Function.update y 0 (c.1.2 0 + c.1.1 0 / 2), fun k => ?_,
            fun k hk => by rw [Function.update_of_ne hk]⟩
          by_cases hk : k = 0
          · subst hk
            simp only [Function.update_self]
            constructor <;> linarith [hc 0]
          · simpa [Function.update_of_ne hk, hk] using hy k
      rw [hbox, Cube.image_eq, disjoint_pi_Ioo_iff (fun k => by
        split_ifs
        · exact hlt
        · linarith [hc k]) (fun k => by linarith [hd k])] at h'
      obtain ⟨k, hk⟩ := h'
      by_cases hk0 : k = 0
      · subst hk0
        simp only [if_true] at hk
        rcases hk with hk | hk <;> linarith [hd 0, hd1 0]
      · rw [if_neg hk0, if_neg hk0] at hk
        exact Or.inr ⟨k, hk0, hk⟩
    · exact Or.inl hi
  · exact Or.inr ⟨i, h0, hi⟩

/-! ### Tuples of little cubes -/

/-- The little cubes of a tuple are distinct. -/
theorem config_injective {j : ℕ} (c : Config n j) : Function.Injective c.1 :=
  c.injective

/-- In dimension `0` there is one little cube, so no tuple of two little cubes. -/
theorem isEmpty_config_zero_two : IsEmpty (Config 0 2) := by
  refine ⟨fun c => ?_⟩
  have h : c.1 0 = c.1 1 :=
    Subtype.ext (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0))
  exact absurd (c.injective h) (by decide)

/-- In every dimension `n ≥ 1` there are tuples of any number `j` of little cubes: the slices
of the unit cube by the first coordinate, with the sides `(r / j, (r + 1) / j)`. -/
theorem nonempty_config [NeZero n] (j : ℕ) : Nonempty (Config n j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨⟨Fin.elim0, fun r => r.elim0⟩⟩
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  refine ⟨Config.ofCorners (fun r i => if i = 0 then (r : ℝ) / j else 0)
    (fun r i => if i = 0 then ((r : ℝ) + 1) / j else 1) (fun r i => ?_) (fun r s hrs => ?_)⟩
  · split_ifs
    · have h1 : ((r : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast r.2
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_lt_div_iff_of_pos_right hj']
        linarith
      · rw [div_le_one hj']
        exact h1
    · norm_num
  · refine ⟨0, ?_⟩
    simp only [if_true]
    rcases lt_or_gt_of_ne (fun e => hrs (Fin.ext e) : (r : ℕ) ≠ s) with h | h
    · refine Or.inl ?_
      rw [div_le_div_iff_of_pos_right hj']
      exact_mod_cast h
    · refine Or.inr ?_
      rw [div_le_div_iff_of_pos_right hj']
      exact_mod_cast h

/-! ### The space `CₙX` -/

section FreeSpace

variable {X : Type*} {x₀ : X} {j : ℕ}

/-- Every point of `CₙX` is the class of a tuple of cubes with a tuple of labels. -/
theorem exists_mk_eq (z : FreeSpace n x₀) :
    ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), FreeSpace.mk x₀ c y = z :=
  FreeSpace.exists_mk z

/-- The first of the two relations of `CₙX`: a cube labelled by the base point may be
deleted. -/
theorem mk_comp_succAbove (c : Config n (j + 1)) (y : Fin (j + 1) → X) (i : Fin (j + 1))
    (hi : y i = x₀) :
    FreeSpace.mk x₀ (c.comp i.succAbove Fin.succAbove_right_injective) (y ∘ i.succAbove) =
      FreeSpace.mk x₀ c y :=
  FreeSpace.mk_comp_succAbove c y i hi

/-- The second of the two relations of `CₙX`: the cubes and the labels may be permuted in the
same way. -/
theorem mk_comp_perm (c : Config n j) (y : Fin j → X) (σ : Equiv.Perm (Fin j)) :
    FreeSpace.mk x₀ (c.comp σ σ.injective) (y ∘ σ) = FreeSpace.mk x₀ c y :=
  FreeSpace.mk_comp_perm c y σ

/-- Two pairs of cubes and labels have the same class in `CₙX` exactly when they have the same
cubes with labels other than the base point, with the same labels on them. -/
theorem mk_eq_mk_iff {j' : ℕ} {c : Config n j} {y : Fin j → X} {c' : Config n j'}
    {y' : Fin j' → X} :
    FreeSpace.mk x₀ c y = FreeSpace.mk x₀ c' y' ↔
      (∀ r, y r ≠ x₀ → ∃ s, c'.1 s = c.1 r ∧ y' s = y r) ∧
        ∀ s, y' s ≠ x₀ → ∃ r, c.1 r = c'.1 s ∧ y r = y' s :=
  FreeSpace.mk_eq_mk_iff

/-- On a fixed tuple of cubes, labels other than the base point are determined by the class:
the labels are not permuted without the cubes. -/
theorem eq_of_mk_eq_mk {c : Config n j} {y y' : Fin j → X} (hy : ∀ r, y r ≠ x₀)
    (h : FreeSpace.mk x₀ c y = FreeSpace.mk x₀ c y') : y = y' := by
  funext r
  obtain ⟨s, h1, h2⟩ := (FreeSpace.mk_eq_mk_iff.1 h).1 r (hy r)
  rw [← h2, c.injective h1]

/-- The class of a pair is the base point exactly when all its labels are the base point. -/
theorem mk_eq_base_iff {c : Config n j} {y : Fin j → X} :
    FreeSpace.mk x₀ c y = FreeSpace.base n x₀ ↔ ∀ r, y r = x₀ := by
  refine Iff.trans (FreeSpace.mk_eq_mk_iff (c' := (⟨Fin.elim0, fun r => r.elim0⟩ : Config n 0))
    (y' := Fin.elim0)) ?_
  constructor
  · intro h r
    by_contra hr
    obtain ⟨s, -⟩ := h.1 r hr
    exact s.elim0
  · intro h
    exact ⟨fun r hr => (hr (h r)).elim, fun s => s.elim0⟩

/-- The stage `F₀CₙX` of the filtration is the base point. -/
theorem filtration_zero : FreeSpace.filtration n x₀ 0 = {FreeSpace.base n x₀} := by
  ext z
  constructor
  · rintro ⟨j, c, y, hj, rfl⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact mk_eq_base_iff.2 fun r => r.elim0
  · rintro rfl
    exact ⟨0, _, _, le_rfl, rfl⟩

/-- The stages of the filtration of `CₙX` increase. -/
theorem filtration_mono {k k' : ℕ} (h : k ≤ k') :
    FreeSpace.filtration n x₀ k ⊆ FreeSpace.filtration n x₀ k' := by
  rintro z ⟨j, c, y, hj, rfl⟩
  exact ⟨j, c, y, hj.trans h, rfl⟩

/-- The stages of the filtration exhaust `CₙX`. -/
theorem iUnion_filtration : ⋃ k, FreeSpace.filtration n x₀ k = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  exact Set.mem_iUnion.2 ⟨j, j, c, y, le_rfl, rfl⟩

/-- The class of a pair lies in the stage `FₖCₙX` exactly when at most `k` of its labels are
not the base point. -/
theorem mk_mem_filtration_iff {c : Config n j} {y : Fin j → X} {k : ℕ} :
    FreeSpace.mk x₀ c y ∈ FreeSpace.filtration n x₀ k ↔ Nat.card {r // y r ≠ x₀} ≤ k := by
  constructor
  · rintro ⟨j', c', y', hj, h⟩
    rw [FreeSpace.mk_eq_mk_iff] at h
    choose e he using fun r : {r // y r ≠ x₀} => h.2 r.1 r.2
    have hinj : Function.Injective e := fun r r' hrr => by
      have h1 := (he r).1
      rw [hrr, (he r').1] at h1
      exact Subtype.ext (c.injective h1.symm)
    have h2 := Nat.card_le_card_of_injective e hinj
    rw [Nat.card_fin] at h2
    exact h2.trans hj
  · intro h
    obtain ⟨k', f, hf, h1, h2⟩ := FreeSpace.exists_reduced x₀ c y
    refine ⟨k', c.comp f hf, y ∘ f, ?_, h1⟩
    have hinj : Function.Injective fun r : Fin k' => (⟨f r, h2 r⟩ : {r // y r ≠ x₀}) :=
      fun r r' hrr => hf (congrArg Subtype.val hrr)
    have h3 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin] at h3
    exact h3.trans h

/-- For a space `X` that is one point, `CₙX` is one point. -/
theorem subsingleton_freeSpace [Subsingleton X] : Subsingleton (FreeSpace n x₀) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  obtain ⟨j', c', y', rfl⟩ := FreeSpace.exists_mk z'
  rw [mk_eq_base_iff.2 fun r => Subsingleton.elim _ _, mk_eq_base_iff.2 fun r =>
    Subsingleton.elim _ _]

/-- The map `Cₙf` applies `f` to the labels. -/
theorem map_mk {X' : Type*} {x₀' : X'} (f : X → X') (hf : f x₀ = x₀') (c : Config n j)
    (y : Fin j → X) : FreeSpace.map f hf (FreeSpace.mk x₀ c y) = FreeSpace.mk x₀' c (f ∘ y) :=
  rfl

/-- The map `Cₙ` of the identity is the identity. -/
theorem map_id (z : FreeSpace n x₀) : FreeSpace.map id rfl z = z := by
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  rfl

/-- The maps `Cₙf` compose. -/
theorem map_map {X' X'' : Type*} {x₀' : X'} {x₀'' : X''} (f : X → X') (hf : f x₀ = x₀')
    (g : X' → X'') (hg : g x₀' = x₀'') (z : FreeSpace n x₀) :
    FreeSpace.map g hg (FreeSpace.map f hf z) =
      FreeSpace.map (g ∘ f) (by rw [Function.comp_apply, hf, hg]) z := by
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  rfl

variable [TopologicalSpace X]

/-- The map `Cₙf` of a continuous based map is continuous. -/
theorem continuous_map {X' : Type*} [TopologicalSpace X'] {x₀' : X'} {f : X → X'}
    (hf : Continuous f) (h0 : f x₀ = x₀') : Continuous (FreeSpace.map (n := n) f h0) :=
  FreeSpace.continuous_map hf h0

/-- A subset of `CₙX` is closed exactly when its preimages in the products `𝒞ₙ(j) × Xʲ` are
closed for the compactly generated topologies of the products. -/
theorem isClosed_iff {S : Set (FreeSpace n x₀)} :
    IsClosed S ↔ ∀ j, IsClosed ((fun p : CompactCoherentification (Config n j × (Fin j → X)) =>
      FreeSpace.mk x₀ ((CompactCoherentification.mk _).symm p).1
        ((CompactCoherentification.mk _).symm p).2) ⁻¹' S) :=
  FreeSpace.isClosed_iff

/-- A family of classes whose cubes and labels depend continuously on a parameter in a
compactly coherent space, such as a real parameter, is continuous. -/
theorem continuous_mk {T : Type*} [TopologicalSpace T] [CompactlyCoherentSpace T]
    {c : T → Config n j} {y : T → Fin j → X} (hc : Continuous c) (hy : Continuous y) :
    Continuous fun t => FreeSpace.mk x₀ (c t) (y t) :=
  FreeSpace.continuous_mk_of_compactlyCoherent hc hy

/-- For a compactly coherent space `X`, the class of one cube with the label `x` depends
continuously on `x`; at the base point of `X` it is the base point of `CₙX`. -/
theorem continuous_mk_label [CompactlyCoherentSpace X] (c : Config n 1) :
    Continuous (fun x : X => FreeSpace.mk x₀ c fun _ => x) ∧
      FreeSpace.mk x₀ c (fun _ => x₀) = FreeSpace.base n x₀ :=
  ⟨FreeSpace.continuous_mk_of_compactlyCoherent continuous_const
    (continuous_pi fun _ => continuous_id), mk_eq_base_iff.2 fun _ => rfl⟩

/-- For a space `X` whose points are closed, the base point of `CₙX` is closed. -/
theorem isClosed_singleton_base [T1Space X] :
    IsClosed ({FreeSpace.base n x₀} : Set (FreeSpace n x₀)) := by
  refine FreeSpace.isClosed_of_isClosed_preimage fun j => ?_
  have hset : {p : Config n j × (Fin j → X) | FreeSpace.mk x₀ p.1 p.2 ∈
      ({FreeSpace.base n x₀} : Set (FreeSpace n x₀))} = ⋂ r, {p | p.2 r = x₀} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mk_eq_base_iff, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter fun r => isClosed_singleton.preimage
    ((continuous_apply r).comp continuous_snd)

end FreeSpace

/-! ### The points of `Eₙ(X, A)` -/

section Rel

variable [NeZero n] {X : Type*} {x₀ : X} {A : Set X} {j : ℕ}

/-- When the base point lies in `A`, membership of a class in `Eₙ(X, A)` is read off from any
of its representatives, with the cubes labelled by the base point left out. -/
theorem mk_mem_iff (hA : x₀ ∈ A) {c : Config n j} {y : Fin j → X} :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A ↔
      ∀ r s, s ≠ r → y r ∉ A → y s ≠ x₀ → Disjoint (c.1 r).shadow (c.1 s).image :=
  mk_mem_carrier_iff hA

/-- In a class of `Eₙ(X, A)`, with the base point in `A`, a cube whose label is not the base
point lies on the left of the left face of every other cube labelled outside `A`, unless the
sides of the two cubes are disjoint in a coordinate other than the first. -/
theorem left_or_separated_of_mem (hA : x₀ ∈ A) {c : Config n j} {y : Fin j → X}
    (h : FreeSpace.mk x₀ c y ∈ carrier n x₀ A) {r s : Fin j} (hsr : s ≠ r) (hr : y r ∉ A)
    (hs : y s ≠ x₀) :
    (c.1 s).toFun 1 0 ≤ (c.1 r).toFun 0 0 ∨
      ∃ i, i ≠ 0 ∧ ((c.1 r).toFun 1 i ≤ (c.1 s).toFun 0 i ∨
        (c.1 s).toFun 1 i ≤ (c.1 r).toFun 0 i) :=
  (disjoint_shadow_image_iff _ _).1 ((mk_mem_carrier_iff hA).1 h r s hsr hr hs)

/-- A pair in which every cube lies on the left of the left faces of the other cubes labelled
outside `A` has its class in `Eₙ(X, A)`. -/
theorem mk_mem_of_left {c : Config n j} {y : Fin j → X}
    (h : ∀ r s, s ≠ r → y r ∉ A → (c.1 s).toFun 1 0 ≤ (c.1 r).toFun 0 0) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A :=
  mk_mem_carrier c y fun r s hsr hr =>
    (disjoint_shadow_image_iff _ _).2 (Or.inl (h r s hsr hr))

/-- The class of one cube with any label lies in `Eₙ(X, A)`. -/
theorem mk_mem_of_one (c : Config n 1) (y : Fin 1 → X) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A :=
  mk_mem_carrier c y fun r s hsr => (hsr (Subsingleton.elim s r)).elim

/-- The stage `F₁CₙX` of the filtration lies in `Eₙ(X, A)`. -/
theorem filtration_one_subset : FreeSpace.filtration n x₀ 1 ⊆ carrier n x₀ A := by
  rintro z ⟨j, c, y, hj, rfl⟩
  refine mk_mem_carrier c y fun r s hsr => (hsr ?_).elim
  have : Subsingleton (Fin j) := Fin.subsingleton_iff_le_one.2 hj
  exact Subsingleton.elim s r

/-- The base point of `CₙX` lies in `Eₙ(X, A)`. -/
theorem base_mem : FreeSpace.base n x₀ ∈ carrier n x₀ A :=
  mk_mem_carrier _ _ fun r => r.elim0

/-- The stage `F₀Eₙ(X, A) = Eₙ(X, A) ∩ F₀CₙX` of the filtration of `Eₙ(X, A)` is the base
point. -/
theorem inter_filtration_zero :
    carrier n x₀ A ∩ FreeSpace.filtration n x₀ 0 = {FreeSpace.base n x₀} := by
  rw [filtration_zero]
  exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 base_mem)

/-- A class all of whose labels lie in `A` lies in `Eₙ(X, A)`. -/
theorem mk_mem_of_forall_mem {c : Config n j} {y : Fin j → X} (h : ∀ r, y r ∈ A) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A :=
  mk_mem_carrier c y fun r _ _ hr => (hr (h r)).elim

/-- `Eₙ(X, A)` contains `CₙA`: the image of the map `CₙA → CₙX` of the inclusion of `A`. -/
theorem range_map_subset (a₀ : A) :
    Set.range (FreeSpace.map (n := n) (x₀ := a₀) (fun a : A => (a : X)) rfl) ⊆
      carrier n (a₀ : X) A := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  exact mk_mem_of_forall_mem fun r => (y r).2

/-- `Eₙ(X, X)` is all of `CₙX`. -/
theorem eq_univ : carrier n x₀ (Set.univ : Set X) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨j, c, y, rfl⟩ := FreeSpace.exists_mk z
  exact mk_mem_of_forall_mem fun r => Set.mem_univ _

/-- `Eₙ(X, A)` increases with `A`. -/
theorem mono {B : Set X} (h : A ⊆ B) : carrier n x₀ A ⊆ carrier n x₀ B := by
  rintro _ ⟨j, c, y, rfl, hE⟩
  exact mk_mem_carrier c y fun r s hsr hr => hE r s hsr fun ha => hr (h ha)

/-- A based map `f : X → X'` that sends `A` into `A'` induces a map from `Eₙ(X, A)` to
`Eₙ(X', A')`, the restriction of `Cₙf`. -/
theorem mapsTo_map {X' : Type*} {x₀' : X'} {A' : Set X'} (f : X → X') (hf : f x₀ = x₀')
    (hA : Set.MapsTo f A A') :
    Set.MapsTo (FreeSpace.map (n := n) f hf) (carrier n x₀ A) (carrier n x₀' A') := by
  rintro _ ⟨j, c, y, rfl, hE⟩
  exact mk_mem_carrier c (f ∘ y) fun r s hsr hr => hE r s hsr fun ha => hr (hA ha)

/-- For a closed subset `A` that contains the base point of a space `X` whose points are
closed, `Eₙ(X, A)` is a closed subspace of `CₙX`. -/
theorem isClosed [TopologicalSpace X] [T1Space X] (hA : IsClosed A) (h0 : x₀ ∈ A) :
    IsClosed (carrier n x₀ A) :=
  isClosed_carrier hA h0

/-- In a class of `Eₙ(X, A)`, with the base point in `A`, two cubes labelled outside `A` have
disjoint sides in a coordinate other than the first: the maps `c''` of their other coordinates
have disjoint images. -/
theorem separated_of_mem (hA : x₀ ∈ A) {c : Config n j} {y : Fin j → X}
    (h : FreeSpace.mk x₀ c y ∈ carrier n x₀ A) {r s : Fin j} (hsr : s ≠ r) (hr : y r ∉ A)
    (hs : y s ∉ A) :
    ∃ i, i ≠ 0 ∧ ((c.1 r).toFun 1 i ≤ (c.1 s).toFun 0 i ∨
      (c.1 s).toFun 1 i ≤ (c.1 r).toFun 0 i) := by
  have hr0 : y r ≠ x₀ := fun e => hr (e ▸ hA)
  have hs0 : y s ≠ x₀ := fun e => hs (e ▸ hA)
  rcases left_or_separated_of_mem hA h hsr hr hs0 with h1 | h1
  · rcases left_or_separated_of_mem hA h (Ne.symm hsr) hs hr0 with h2 | ⟨i, hi, h2⟩
    · have h3 : (c.1 r).toFun 0 0 < (c.1 r).toFun 1 0 := toFun_lt_toFun _ (by simp)
      have h4 : (c.1 s).toFun 0 0 < (c.1 s).toFun 1 0 := toFun_lt_toFun _ (by simp)
      linarith
    · exact ⟨i, hi, h2.symm⟩
  · exact h1

end Rel

/-- In dimension one, with the base point in `A`, a class of `E₁(X, A)` has at most one label
outside `A`. -/
theorem mem_or_mem_of_mem_one {X : Type*} {x₀ : X} {A : Set X} {j : ℕ} (hA : x₀ ∈ A)
    {c : Config 1 j} {y : Fin j → X} (h : FreeSpace.mk x₀ c y ∈ carrier 1 x₀ A)
    {r s : Fin j} (hsr : s ≠ r) : y r ∈ A ∨ y s ∈ A := by
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, -⟩ := separated_of_mem hA h hsr hne.1 hne.2
  exact hi (Subsingleton.elim i 0)

/-! ### Two cubes -/

section Two

variable [NeZero n] {X : Type*} {x₀ : X} {A : Set X}

/-- Two cubes, the first labelled outside `A` and the second labelled in `A` by a point other
than the base point: the class lies in `Eₙ(X, A)` exactly when the second cube lies on the left
of the left face of the first, or the sides of the two cubes are disjoint in a coordinate other
than the first. -/
theorem mk_mem_iff_of_two (hA : x₀ ∈ A) {c : Config n 2} {y : Fin 2 → X} (h0 : y 0 ∉ A)
    (h1 : y 1 ∈ A) (h1' : y 1 ≠ x₀) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A ↔
      (c.1 1).toFun 1 0 ≤ (c.1 0).toFun 0 0 ∨
        ∃ i, i ≠ 0 ∧ ((c.1 0).toFun 1 i ≤ (c.1 1).toFun 0 i ∨
          (c.1 1).toFun 1 i ≤ (c.1 0).toFun 0 i) := by
  constructor
  · intro h
    exact left_or_separated_of_mem hA h (by decide) h0 h1'
  · intro h
    refine mk_mem_carrier c y fun r s hsr hr => ?_
    have hr0 : r = 0 := by
      by_contra hne
      have : r = 1 := by omega
      exact hr (this ▸ h1)
    have hs1 : s = 1 := by omega
    subst hr0 hs1
    exact (disjoint_shadow_image_iff _ _).2 h

/-- Two cubes, both labelled outside `A`: the class lies in `Eₙ(X, A)` exactly when the sides
of the two cubes are disjoint in a coordinate other than the first. -/
theorem mk_mem_iff_of_two_outside (hA : x₀ ∈ A) {c : Config n 2} {y : Fin 2 → X} (h0 : y 0 ∉ A)
    (h1 : y 1 ∉ A) :
    FreeSpace.mk x₀ c y ∈ carrier n x₀ A ↔
      ∃ i, i ≠ 0 ∧ ((c.1 0).toFun 1 i ≤ (c.1 1).toFun 0 i ∨
        (c.1 1).toFun 1 i ≤ (c.1 0).toFun 0 i) := by
  constructor
  · intro h
    exact separated_of_mem hA h (by decide) h0 h1
  · rintro ⟨i, hi, h⟩
    refine mk_mem_carrier c y fun r s hsr hr => ?_
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have hs1 : s = 1 := by omega
      subst hs1
      exact (disjoint_shadow_image_iff _ _).2 (Or.inr ⟨i, hi, h⟩)
    · have hs0 : s = 0 := by omega
      subst hs0
      exact (disjoint_shadow_image_iff _ _).2 (Or.inr ⟨i, hi, h.symm⟩)

end Two

/-! ### The space `Eₙ(X, A)` -/

section Space

variable [NeZero n] {X : Type*} [TopologicalSpace X] {x₀ : X} {A : Set X}

/-- The points of the space `Eₙ(X, A)` are the classes in `CₙX` of the admitted pairs. -/
theorem range_val :
    Set.range (fun z : RelLittleCubes n x₀ A => (z.1 : FreeSpace n x₀)) = carrier n x₀ A :=
  Subtype.range_val

/-- The space `Eₙ(X, A)` carries the subspace topology of `CₙX`: its inclusion in `CₙX` is an
embedding. -/
theorem isEmbedding_val :
    Topology.IsEmbedding fun z : RelLittleCubes n x₀ A => (z.1 : FreeSpace n x₀) :=
  Topology.IsEmbedding.subtypeVal

/-- For a closed subset `A` that contains the base point of a space `X` whose points are
closed, the inclusion of `Eₙ(X, A)` in `CₙX` is a closed embedding. -/
theorem isClosedEmbedding_val [T1Space X] (hA : IsClosed A) (h0 : x₀ ∈ A) :
    Topology.IsClosedEmbedding fun z : RelLittleCubes n x₀ A => (z.1 : FreeSpace n x₀) :=
  (isClosed_carrier hA h0).isClosedEmbedding_subtypeVal

/-- The inclusion of `Eₙ(X, X)` in `CₙX` is a homeomorphism. -/
theorem exists_homeomorph_univ :
    ∃ e : RelLittleCubes n x₀ (Set.univ : Set X) ≃ₜ FreeSpace n x₀, ∀ z, e z = z.1 :=
  ⟨(Homeomorph.setCongr eq_univ).trans (Homeomorph.Set.univ _), fun _ => rfl⟩

/-- A continuous based map `f : X → X'` that sends `A` into `A'` induces a continuous map `Eₙf`
from `Eₙ(X, A)` to `Eₙ(X', A')`, the restriction of `Cₙf`. -/
theorem exists_continuousMap {X' : Type*} [TopologicalSpace X'] {x₀' : X'} {A' : Set X'}
    {f : X → X'} (hf : Continuous f) (h0 : f x₀ = x₀') (hA : Set.MapsTo f A A') :
    ∃ g : C(RelLittleCubes n x₀ A, RelLittleCubes n x₀' A'),
      ∀ z, (g z).1 = FreeSpace.map f h0 z.1 :=
  ⟨⟨(mapsTo_map f h0 hA).restrict,
    ((FreeSpace.continuous_map hf h0).comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩

end Space

/-! ### Examples in the pair `(ℝ, {0, 1})` with the base point `0`, and in the plane -/

/-- The two halves `(1 / 2, 1)` and `(0, 1 / 2)` of the unit interval form a pair of little
intervals: the first starts at `1 / 2`, where the second ends. -/
theorem exists_halves : ∃ c : Config 1 2,
    (c.1 0).toFun 0 0 = 1 / 2 ∧ (c.1 0).toFun 1 0 = 1 ∧ (c.1 1).toFun 0 0 = 0 ∧
      (c.1 1).toFun 1 0 = 1 / 2 := by
  refine ⟨Config.ofCorners (fun r _ => ![1 / 2, 0] r) (fun r _ => ![1, 1 / 2] r)
    (fun r i => ?_) (fun r s hrs => ⟨0, ?_⟩), ?_, ?_, ?_, ?_⟩
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl <;> norm_num
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨s, rfl⟩ with rfl | rfl <;>
      first | exact absurd rfl hrs | norm_num
  all_goals norm_num [Cube.toFun, affineMap, Config.ofCorners, Cube.ofCorners]

/-- In the pair `(ℝ, {0, 1})` with the base point `0`: a little interval that starts at `1 / 2`,
labelled by `1 / 2`, which is outside `A`, and a little interval that ends at `1 / 2`, labelled
by `1`, form a class of `E₁(ℝ, {0, 1})`, as the second interval is on the left of the first. -/
theorem mk_halves_mem (c : Config 1 2) (h0 : (c.1 0).toFun 0 0 = 1 / 2)
    (h1 : (c.1 1).toFun 1 0 = 1 / 2) :
    FreeSpace.mk (0 : ℝ) c ![1 / 2, 1] ∈ carrier 1 (0 : ℝ) {0, 1} := by
  rw [mk_mem_iff_of_two (by simp) (by norm_num) (by simp) (by simp)]
  left
  rw [h0, h1]

/-- In the pair `(ℝ, {0, 1})` with the base point `0`: a little interval that starts at `1 / 2`,
labelled by `1`, and a little interval that ends at `1 / 2`, labelled by `1 / 2`, which is
outside `A`, do not form a class of `E₁(ℝ, {0, 1})`, as the first interval is on the right of
the second. -/
theorem mk_halves_not_mem (c : Config 1 2) (h0 : (c.1 0).toFun 0 0 = 1 / 2)
    (h1 : (c.1 1).toFun 1 0 = 1 / 2) :
    FreeSpace.mk (0 : ℝ) c ![1, 1 / 2] ∉ carrier 1 (0 : ℝ) {0, 1} := by
  intro h
  rcases left_or_separated_of_mem (by simp) h (r := 1) (s := 0) (by decide) (by norm_num)
    (by norm_num) with h2 | ⟨i, hi, -⟩
  · have h3 : (c.1 0).toFun 0 0 < (c.1 0).toFun 1 0 := toFun_lt_toFun _ (by simp)
    have h4 : (c.1 1).toFun 0 0 < (c.1 1).toFun 1 0 := toFun_lt_toFun _ (by simp)
    linarith
  · exact hi (Subsingleton.elim i 0)

/-- In the pair `(ℝ, {0, 1})` with the base point `0`: one little interval labelled by `1 / 2`,
which is outside `A`, forms a class of `E₁(ℝ, {0, 1})`. -/
theorem mk_one_half_mem (c : Config 1 1) :
    FreeSpace.mk (0 : ℝ) c ![1 / 2] ∈ carrier 1 (0 : ℝ) {0, 1} :=
  mk_mem_of_one c _

/-- The class of one little interval labelled by `1 / 2` is not the base point of `C₁ℝ`, for
the base point `0` of `ℝ`. -/
theorem mk_one_half_ne_base (c : Config 1 1) :
    FreeSpace.mk (0 : ℝ) c ![1 / 2] ≠ FreeSpace.base 1 (0 : ℝ) := by
  rw [Ne, mk_eq_base_iff]
  intro h
  have h0 := h 0
  norm_num at h0

/-- Exchanging the labels `1 / 2` and `1` of two little intervals changes the class in `C₁ℝ`,
for the base point `0` of `ℝ`. -/
theorem mk_ne_mk_swap (c : Config 1 2) :
    FreeSpace.mk (0 : ℝ) c ![1 / 2, 1] ≠ FreeSpace.mk (0 : ℝ) c ![1, 1 / 2] := by
  intro h
  have h1 := eq_of_mk_eq_mk (fun r => by
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl <;> norm_num) h
  have h2 := congrFun h1 0
  norm_num at h2

/-- The class in `C₁ℝ` of one little interval labelled by a real number `x` depends continuously
on `x`: a path through the base point, which it meets at `x = 0`. -/
theorem continuous_mk_real (c : Config 1 1) :
    Continuous fun x : ℝ => FreeSpace.mk (0 : ℝ) c fun _ => x :=
  (continuous_mk_label c).1

/-- A continuous path in the space `E₁(ℝ, {0, 1})`: one little interval whose label runs over
the real line. -/
theorem exists_path (c : Config 1 1) :
    ∃ γ : C(ℝ, RelLittleCubes 1 (0 : ℝ) {0, 1}),
      ∀ x, (γ x).1 = FreeSpace.mk (0 : ℝ) c fun _ => x :=
  ⟨⟨fun x => ⟨FreeSpace.mk (0 : ℝ) c fun _ => x, mk_mem_of_one c _⟩,
    (continuous_mk_real c).subtype_mk _⟩, fun _ => rfl⟩

/-- For a subset `A` that is not closed, `Eₙ(X, A)` need not be closed in `CₙX`.  In `C₁ℝ` with
the base point `0` and `A = [0, 1)`, the class of the right half of the unit interval labelled
by `1 / 2` and the left half labelled by `t` lies in `E₁(ℝ, A)` for `0 ≤ t < 1`, and not for
`t = 1`. -/
theorem not_isClosed_Ico : ¬ IsClosed (carrier 1 (0 : ℝ) (Set.Ico 0 1)) := by
  obtain ⟨c, h0, -, -, h1⟩ := exists_halves
  intro hcl
  have hcont : Continuous fun t : ℝ => FreeSpace.mk (0 : ℝ) c ![1 / 2, t] :=
    FreeSpace.continuous_mk_of_compactlyCoherent continuous_const (by fun_prop)
  have hmem : Set.Ico (0 : ℝ) 1 ⊆
      (fun t : ℝ => FreeSpace.mk (0 : ℝ) c ![1 / 2, t]) ⁻¹' carrier 1 (0 : ℝ) (Set.Ico 0 1) :=
    fun t ht => mk_mem_of_forall_mem fun r => by
      rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
      · norm_num
      · simpa using ht
  have h1mem : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [closure_Ico (by norm_num)]
    norm_num
  have hone := (hcl.preimage hcont).closure_subset_iff.2 hmem h1mem
  rcases left_or_separated_of_mem (by norm_num) hone (r := 1) (s := 0) (by decide) (by norm_num)
    (by norm_num) with h2 | ⟨i, hi, -⟩
  · have h3 : (c.1 0).toFun 0 0 < (c.1 0).toFun 1 0 := toFun_lt_toFun _ (by simp)
    have h4 : (c.1 1).toFun 0 0 < (c.1 1).toFun 1 0 := toFun_lt_toFun _ (by simp)
    linarith
  · exact hi (Subsingleton.elim i 0)

/-- So `E₁(ℝ, {0, 1})` is neither all of `C₁ℝ` nor only the classes with all labels in
`{0, 1}`. -/
theorem exists_mem_and_not_mem :
    (∃ z : FreeSpace 1 (0 : ℝ), z ∉ carrier 1 (0 : ℝ) {0, 1}) ∧
      ∃ (c : Config 1 2) (y : Fin 2 → ℝ),
        FreeSpace.mk (0 : ℝ) c y ∈ carrier 1 (0 : ℝ) {0, 1} ∧ y 0 ∉ ({0, 1} : Set ℝ) ∧
          y 0 ≠ 0 := by
  obtain ⟨c, h0, -, -, h1⟩ := exists_halves
  exact ⟨⟨_, mk_halves_not_mem c h0 h1⟩, c, ![1 / 2, 1], mk_halves_mem c h0 h1, by norm_num,
    by norm_num⟩

/-- A class of `Eₙ(X, A)` may have representatives that are not admitted: in `E₁(ℝ, {0, 1})`,
take the interval `(1 / 4, 1 / 2)` labelled by `1 / 2`, the interval `(0, 1 / 4)` labelled by
`1` and the interval `(1 / 2, 1)` labelled by the base point `0`.  The third interval meets the
region to the right of the first, and the class is that of the first two intervals. -/
theorem exists_mem_not_admitted : ∃ (c : Config 1 3) (y : Fin 3 → ℝ),
    FreeSpace.mk (0 : ℝ) c y ∈ carrier 1 (0 : ℝ) {0, 1} ∧
      ¬ ∀ r s, s ≠ r → y r ∉ ({0, 1} : Set ℝ) → Disjoint (c.1 r).shadow (c.1 s).image := by
  have hc : ∀ (r : Fin 3) (i : Fin 1), 0 ≤ ![(1 : ℝ) / 4, 0, 1 / 2] r ∧
      ![(1 : ℝ) / 4, 0, 1 / 2] r < ![(1 : ℝ) / 2, 1 / 4, 1] r ∧
        ![(1 : ℝ) / 2, 1 / 4, 1] r ≤ 1 := fun r i => by
    fin_cases r <;> norm_num
  have hd : Pairwise fun r s : Fin 3 => ∃ i : Fin 1,
      ![(1 : ℝ) / 2, 1 / 4, 1] r ≤ ![(1 : ℝ) / 4, 0, 1 / 2] s ∨
        ![(1 : ℝ) / 2, 1 / 4, 1] s ≤ ![(1 : ℝ) / 4, 0, 1 / 2] r := fun r s hrs => by
    refine ⟨0, ?_⟩
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | norm_num
  refine ⟨Config.ofCorners (fun r _ => ![1 / 4, 0, 1 / 2] r) (fun r _ => ![1 / 2, 1 / 4, 1] r)
    hc hd, ![1 / 2, 1, 0], ?_, fun h => ?_⟩
  · rw [mk_mem_iff (by simp)]
    intro r s hsr hr hs
    rw [Cube.disjoint_shadow_image_iff]
    left
    simp only [Config.ofCorners, Cube.ofCorners, sub_add_cancel]
    fin_cases r
    · fin_cases s
      · exact absurd rfl hsr
      · norm_num
      · exact absurd (by simp) hs
    · exact absurd (by simp) hr
    · exact absurd (by simp) hr
  · have h1 := h 0 2 (by decide) (by norm_num)
    rw [Cube.disjoint_shadow_image_iff] at h1
    rcases h1 with h1 | ⟨i, hi, -⟩
    · simp [Config.ofCorners, Cube.ofCorners] at h1
      norm_num at h1
    · exact hi (Subsingleton.elim i 0)

/-- In the plane, with `A` the base point `0` of `ℝ`: two squares labelled outside `A`, one
above the other, form a class of `E₂(ℝ, {0})`; side by side they do not. -/
theorem exists_two_squares :
    (∃ c : Config 2 2, FreeSpace.mk (0 : ℝ) c ![1 / 2, 1 / 3] ∈ carrier 2 (0 : ℝ) {0}) ∧
      ∃ c : Config 2 2, FreeSpace.mk (0 : ℝ) c ![1 / 2, 1 / 3] ∉ carrier 2 (0 : ℝ) {0} := by
  have key : ∀ (lo hi : Fin 2 → Fin 2 → ℝ) (h : ∀ r i, 0 ≤ lo r i ∧ lo r i < hi r i ∧ hi r i ≤ 1)
      (hd : Pairwise fun r s => ∃ i, hi r i ≤ lo s i ∨ hi s i ≤ lo r i),
      FreeSpace.mk (0 : ℝ) (Config.ofCorners lo hi h hd) ![1 / 2, 1 / 3] ∈
        carrier 2 (0 : ℝ) {0} ↔ (hi 0 1 ≤ lo 1 1 ∨ hi 1 1 ≤ lo 0 1) := by
    intro lo hi h hd
    rw [mk_mem_iff_of_two_outside (by simp) (by norm_num) (by norm_num)]
    simp only [Config.ofCorners, Cube.ofCorners, Cube.toFun, affineMap, Pi.zero_apply,
      Pi.one_apply, mul_zero, mul_one, zero_add, sub_add_cancel]
    constructor
    · rintro ⟨i, hi0, h1⟩
      have : i = 1 := by omega
      subst this
      exact h1
    · intro h1
      exact ⟨1, by decide, h1⟩
  constructor
  · refine ⟨Config.ofCorners (fun r i => ![![0, 0], ![0, 1 / 2]] r i)
      (fun r i => ![![1 / 2, 1 / 2], ![1 / 2, 1]] r i) (fun r i => ?_)
      (fun r s hrs => ⟨1, ?_⟩), (key _ _ _ _).2 (Or.inl (by norm_num))⟩
    · fin_cases r <;> fin_cases i <;> norm_num
    · fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | norm_num
  · refine ⟨Config.ofCorners (fun r i => ![![0, 0], ![1 / 2, 0]] r i)
      (fun r i => ![![1 / 2, 1], ![1, 1]] r i) (fun r i => ?_)
      (fun r s hrs => ⟨0, ?_⟩), fun hmem => ?_⟩
    · fin_cases r <;> fin_cases i <;> norm_num
    · fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | norm_num
    · have h1 := (key _ _ _ _).1 hmem
      norm_num at h1

/-! ### The quotient of the admitted pairs, the monad, and the projection for `A = {x₀}` -/

/-- `Eₙ(X, A)` is the quotient of the admitted pairs by the restriction of the relation of `CₙX`
to them: two admitted pairs have the same class exactly when a chain of deletions, insertions
and permutations joins them through admitted pairs alone, and every point of `Eₙ(X, A)` is the
class of an admitted pair. -/
theorem eq_quotient_admitted [NeZero n] {X : Type*} {x₀ : X} {A : Set X} :
    (∀ p q : {p : Σ j, Config n j × (Fin j → X) //
        ∀ r s, s ≠ r → p.2.2 r ∉ A → Disjoint (p.2.1.1 r).shadow (p.2.1.1 s).image},
      FreeSpace.mk x₀ p.1.2.1 p.1.2.2 = FreeSpace.mk x₀ q.1.2.1 q.1.2.2 ↔
        Relation.EqvGen (fun p q => FreeSpace.Rel n x₀ p.1 q.1) p q) ∧
      ∀ z ∈ carrier n x₀ A, ∃ p : {p : Σ j, Config n j × (Fin j → X) //
          ∀ r s, s ≠ r → p.2.2 r ∉ A → Disjoint (p.2.1.1 r).shadow (p.2.1.1 s).image},
        FreeSpace.mk x₀ p.1.2.1 p.1.2.2 = z :=
  ⟨fun p q => FoundationalLemmas.RelativeLittleCubes.mk_eq_mk_iff_eqvGen p q,
    fun _ ⟨j, c, y, hz, hE⟩ => ⟨⟨⟨j, c, y⟩, hE⟩, hz⟩⟩

/-- For a Hausdorff space `X`, the space `CₙX` is homeomorphic to the value at `X` of the monad
associated to the little cubes operad `Operad.littleCubes n`: a class of cubes and labels goes
to the class of the operation with the same boxes and of the same labels. -/
theorem exists_homeomorph_monad {X : Type} [TopologicalSpace X] [T2Space X] (x₀ : X) :
    ∃ e : FreeSpace n x₀ ≃ₜ Operad.monad.Space (Operad.littleCubes n) x₀,
      ∀ (j : ℕ) (c : Config n j) (y : Fin j → X),
        ∃ d : (Operad.littleCubes n).ops j, e (FreeSpace.mk x₀ c y) = Operad.monad.mk x₀ d y ∧
          ∀ r, (d.1 r).openBox = (c.1 r).image :=
  let ⟨e, he⟩ := FoundationalLemmas.RelLittleCubesMonad.exists_freeSpaceHomeomorph (n := n) x₀
  ⟨e, fun j c y => ⟨_, he j c y, fun r =>
    FoundationalLemmas.RelLittleCubesMonad.openBox_toCorners (c.1 r)⟩⟩

/-- The transport of the monad commutes with the maps that based maps induce. -/
theorem map_monad {X X' : Type} {x₀ : X} {x₀' : X'} (f : X → X') (hf : f x₀ = x₀')
    (z : FreeSpace n x₀) :
    FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv x₀' (FreeSpace.map f hf z) =
      Operad.monad.map (Operad.littleCubes n) f hf
        (FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv x₀ z) :=
  FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv_map x₀ f hf z

/-- The transport sends the base point to the base point, the whole cube labelled `x` to the unit
`η x` of the monad, and a class to the class of the operation whose boxes have the same maps and
of the same labels. -/
theorem monad_unit {X : Type} (x₀ x : X) :
    FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv x₀ (FreeSpace.base n x₀) =
        Operad.monad.base (Operad.littleCubes n) x₀ ∧
      FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv x₀
          (FreeSpace.mk x₀ (FoundationalLemmas.RelLittleCubesMonad.ofOp (Operad.littleCubes n).one)
            fun _ => x) =
        Operad.monad.unit (Operad.littleCubes n) x₀ x ∧
      ∀ (j : ℕ) (c : Config n j) (y : Fin j → X),
        ∃ d : (Operad.littleCubes n).ops j,
          FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv x₀ (FreeSpace.mk x₀ c y) =
              Operad.monad.mk x₀ d y ∧
            ∀ r, (d.1 r).toFun = (c.1 r).toFun :=
  ⟨FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv_base x₀,
    FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv_unit x₀ x,
    fun _ c y => ⟨_, FoundationalLemmas.RelLittleCubesMonad.freeSpaceEquiv_mk x₀ c y,
      fun r => FoundationalLemmas.RelLittleCubesMonad.toFun_toCorners (c.1 r)⟩⟩

/-- For `A = {x₀}` forgetting the first coordinate of every cube maps `Eₙ₊₁(X, {x₀})` onto `CₙX`
and the base point to the base point: the cubes with labels other than the base point stay
disjoint without that coordinate. -/
theorem exists_projection {X : Type*} (n : ℕ) (x₀ : X) :
    ∃ ν : carrier (n + 1) x₀ {x₀} → FreeSpace n x₀,
      Function.Surjective ν ∧
      (∀ z, z.1 = FreeSpace.base (n + 1) x₀ → ν z = FreeSpace.base n x₀) ∧
      ∀ (j : ℕ) (c : Config (n + 1) j) (y : Fin j → X)
        (h : FreeSpace.mk x₀ c y ∈ carrier (n + 1) x₀ {x₀}), (∀ r, y r ≠ x₀) →
          ∃ c' : Config n j, ν ⟨_, h⟩ = FreeSpace.mk x₀ c' y ∧
            ∀ r i, (c'.1 r).1.1 i = (c.1 r).1.1 i.succ ∧ (c'.1 r).1.2 i = (c.1 r).1.2 i.succ :=
  let ⟨ν, h1, h2, h3⟩ := FoundationalLemmas.RelativeLittleCubes.exists_projection n x₀
  ⟨ν, h1, h2, fun j c y h hy => ⟨_, h3 j c y h hy, fun r i => by
    simp only [FoundationalLemmas.RelativeLittleCubes.tail_val, and_self]⟩⟩

/-- The two halves of the unit cube in the first coordinate, both labelled by a point other than
the base point, are outside `Eₙ(X, {x₀})`. -/
theorem exists_not_mem_singleton {X : Type*} {x₀ x : X} (n : ℕ) (hx : x ≠ x₀) :
    ∃ c : Config (n + 1) 2, FreeSpace.mk x₀ c (fun _ => x) ∉ carrier (n + 1) x₀ {x₀} :=
  FoundationalLemmas.RelativeLittleCubes.exists_not_mem_carrier_singleton n hx

/-! ### The topology: moving cubes, and labels in spaces that are not compactly generated -/

/-- A little interval of length `1 / 2` slides continuously from the left end of the unit interval
to the right end, through distinct positions, and its class with the label `1` in `C₁ℝ` moves
continuously. -/
theorem exists_slide :
    ∃ γ : Set.Icc (0 : ℝ) (1 / 2) → Config 1 1, Continuous γ ∧ Function.Injective γ ∧
      (∀ t, ((γ t).1 0).image = Set.univ.pi fun _ => Set.Ioo (t : ℝ) ((t : ℝ) + 1 / 2)) ∧
      Continuous fun t => FreeSpace.mk (0 : ℝ) (γ t) ![1] :=
  FoundationalLemmas.RelativeLittleCubes.exists_slide

/-- For some space `X`, one that is not compactly generated, the class of one cube does not
depend continuously on its label: the products that define the topology of `CₙX` carry the
compactly generated topology and not the product topology. -/
theorem exists_not_continuous_mk_label (n : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (x₀ : X), ∀ c : Config n 1,
      ¬ Continuous fun x : X => FreeSpace.mk x₀ c fun _ => x :=
  ⟨_, CocountableSetNat.topology, Set.univ,
    FoundationalLemmas.RelativeLittleCubes.not_continuous_mk_label⟩

/-- The cubes labelled by the base point do not matter for membership in `Eₙ(X, A)`, whether or
not the base point lies in `A`. -/
theorem carrier_eq_setOf_reduced [NeZero n] {X : Type*} (x₀ : X) (A : Set X) :
    carrier n x₀ A = {z | ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), FreeSpace.mk x₀ c y = z ∧
      ∀ r s, s ≠ r → y r ∉ A → y r ≠ x₀ → y s ≠ x₀ →
        Disjoint (c.1 r).shadow (c.1 s).image} :=
  FoundationalLemmas.RelativeLittleCubes.carrier_eq_setOf_reduced x₀ A

/-! ### Other little cubes of the library -/

/-- The map with coefficients `(a, b)` is the map of the rectilinear embedding with the same
coefficients; the two models differ in the cube that is mapped into itself, `(0, 1)ⁿ` or
`(-1, 1)ⁿ`. -/
theorem affineMap_eq_rectilinearMap (c : (Fin n → ℝ) × (Fin n → ℝ)) :
    affineMap c = Operad.rectilinearMap c :=
  FoundationalLemmas.RelativeLittleCubes.affineMap_eq_rectilinearMap c

/-- The map of a little cube, from the open unit cube to the closed unit cube, is a little cube
in the sense of `Operad.IsLittleCube`. -/
theorem exists_isLittleCube (c : Cube n) :
    ∃ f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
        (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      Operad.IsLittleCube f ∧ ∀ t, (f t).1 = c.toFun t.1 := by
  have hmaps : ∀ t : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1),
      c.toFun t.1 ∈ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun t =>
    Set.mem_univ_pi.2 fun i => Set.Ioo_subset_Icc_self (Set.mem_univ_pi.1 (c.2.2 t.2) i)
  refine ⟨fun t => ⟨c.toFun t.1, hmaps t⟩, ⟨c.1.2, fun i => c.1.1 i + c.1.2 i, fun i =>
    ⟨c.zero_le_shift i, by have := c.2.1 i; linarith, c.scale_add_shift_le_one i⟩, fun t i => ?_⟩,
    fun t => rfl⟩
  simp only [Cube.toFun, affineMap, add_sub_cancel_right]

/-- Every little cube in the sense of `Operad.IsLittleCube` is the map of exactly one little
cube. -/
theorem existsUnique_of_isLittleCube
    {f : (Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1) →
      (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1)} (hf : Operad.IsLittleCube f) :
    ∃! c : Cube n, ∀ t, (f t).1 = c.toFun t.1 := by
  obtain ⟨x, y, hxy, hf⟩ := hf
  refine ⟨Cube.ofCorners x y hxy, fun t => funext fun i => ?_, fun c hc => ?_⟩
  · rw [hf t i]
    simp only [Cube.ofCorners, Cube.toFun, affineMap]
  · have h2 : (fun _ : Fin n => (1 : ℝ) / 2) ∈ Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1 :=
      Set.mem_univ_pi.2 fun _ => by norm_num
    have h4 : (fun _ : Fin n => (1 : ℝ) / 4) ∈ Set.univ.pi fun _ : Fin n => Set.Ioo (0 : ℝ) 1 :=
      Set.mem_univ_pi.2 fun _ => by norm_num
    have key : ∀ i, c.1.1 i = y i - x i ∧ c.1.2 i = x i := fun i => by
      have e2 := congrFun (hc ⟨_, h2⟩) i
      have e4 := congrFun (hc ⟨_, h4⟩) i
      rw [hf ⟨_, h2⟩ i] at e2
      rw [hf ⟨_, h4⟩ i] at e4
      simp only [Cube.toFun, affineMap] at e2 e4
      constructor <;> linarith
    exact Subtype.ext (Prod.ext (funext fun i => (key i).1) (funext fun i => (key i).2))

end RelLittleCubes
