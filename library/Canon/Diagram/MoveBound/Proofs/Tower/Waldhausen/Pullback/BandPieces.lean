/-
The triangles of placed flat discs meet in common faces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.DiscSplit
import Canon.Lemmas.LowDimensionalTopology.Tower.PlacedOrder

/-!
# The triangles of placed discs

The discs of labelled numbers, cut into triangles at their corners, are placed among the weights
on the labels.  A segment of the surface between points of one tetrahedron lies in one of its
discs, so a point of the surface has one system of weights on the triangles, whatever tetrahedron
it is seen from, and a segment in a face is a side of one triangle in each tetrahedron at it.

## Main definitions

* `LowDimensionalTopology.Tower.placedCorner`, `LowDimensionalTopology.Tower.bandTriangles`: the placed triangles.

## Main results

* `LowDimensionalTopology.Tower.exists_disc_of_segment`: **a segment lies in one disc**.
* `LowDimensionalTopology.Tower.hasUniqueWeights_bandTriangles`: **the weights are unique**.
* `LowDimensionalTopology.Tower.card_bandTriangles_side`: **one triangle at a side in a tetrahedron**.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ}

/-- A corner of a disc among the weights on the labels. -/
def placedCorner (V : Fin n → Fin 4 → Fin N) (x : Fin n × Fin 10 → ℕ) (t : Fin n) (k : Fin 7)
    (j : ℕ) (e : Fin 4 × Fin 4) : Fin N → ℝ :=
  placeMap V t (discCorner x t k j e)

/-- The triangles of all discs, placed among the weights on the labels. -/
def bandTriangles (V : Fin n → Fin 4 → Fin N) (x : Fin n × Fin 10 → ℕ) :
    Finset (Finset (Fin N → ℝ)) :=
  Finset.univ.biUnion fun t => Finset.univ.biUnion fun k : Fin 7 =>
    (Finset.range (x (t, k.castLE (by norm_num)))).biUnion fun j =>
      (discPieces k).image fun p => p.image (placedCorner V x t k j)

/-- A placed triangle is a piece of a disc. -/
theorem mem_bandTriangles {s : Finset (Fin N → ℝ)} : s ∈ bandTriangles V x ↔
    ∃ t k j, j < x (t, k.castLE (by norm_num)) ∧ ∃ p ∈ discPieces k,
      p.image (placedCorner V x t k j) = s := by
  simp [bandTriangles]

/-- The triangles are two at most to a disc. -/
theorem card_bandTriangles_le {w : ℕ} (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w) :
    (bandTriangles V x).card ≤ 2 * (n * w) := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * w) fun t _ => ?_).trans (le_of_eq (by
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm]))
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k : Fin 7, _ ≤ ∑ k : Fin 7, 2 * x (t, k.castLE (by norm_num)) :=
        Finset.sum_le_sum fun k _ => Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ 2 fun j _ =>
            Finset.card_image_le.trans (discPieces_spec k).1).trans
              (le_of_eq (by rw [Finset.card_range, smul_eq_mul, mul_comm])))
    _ = 2 * ∑ k : Fin 7, x (t, k.castLE (by norm_num)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * w := Nat.mul_le_mul_left 2 (le_trans (by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp [Fin.castLE]) (hw t))

/-- Where a combination with non-negative weights of non-negative points is not zero. -/
theorem sum_apply_ne_zero_iff {ι κ : Type*} {s : Finset ι} {u : ι → ℝ} {q : ι → κ → ℝ}
    (hu : ∀ e ∈ s, 0 ≤ u e) (hq : ∀ e ∈ s, ∀ i, 0 ≤ q e i) (i : κ) :
    (∑ e ∈ s, u e • q e) i ≠ 0 ↔ ∃ e ∈ s, u e ≠ 0 ∧ q e i ≠ 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun e he => mul_nonneg (hu e he) (hq e he i)]
  simp [not_or]

variable (h : IsLabelledNumbers V x)
include h

variable {t u : Fin n} {k k' : Fin 7} {j j' : ℕ}

/-- A point lies on one disc of a tetrahedron at most. -/
theorem eq_of_discLevel_eq (hj : j < x (t, k.castLE (by norm_num)))
    (hj' : j' < x (t, k'.castLE (by norm_num))) {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4))
    (hl : discLevel x t k y = (j : ℝ) + 1) (hl' : discLevel x t k' y = (j' : ℝ) + 1) :
    k = k' ∧ j = j' :=
  h.numbers.eq_of_near hj hj' (y := ⟨y, hy⟩)
    (show |discLevel x t k y - _| < _ by rw [hl, sub_self, abs_zero]; norm_num)
    (show |discLevel x t k' y - _| < _ by rw [hl', sub_self, abs_zero]; norm_num)

/-- The labels at a placed corner. -/
theorem placedCorner_ne_zero_iff (hj : j < x (t, k.castLE (by norm_num))) {e : Fin 4 × Fin 4}
    (he : e ∈ crossingPairs k) (i : Fin N) :
    placedCorner V x t k j e i ≠ 0 ↔ i = V t e.1 ∨ i = V t e.2 := by
  by_cases hi : ∃ b, V t b = i
  · obtain ⟨b, rfl⟩ := hi
    rw [placedCorner, placeMap_apply_label h.label_injective,
      discCorner_ne_zero_iff h.numbers hj he]
    simp [(h.label_injective t).eq_iff]
  · push Not at hi
    rw [placedCorner, placeMap_apply_of_notMem t _ hi]
    simp [Ne.symm (hi e.1), Ne.symm (hi e.2)]

/-- The corners of one disc are different. -/
theorem placedCorner_injOn (hj : j < x (t, k.castLE (by norm_num))) :
    InjOn (placedCorner V x t k j) (crossingPairs k) :=
  (placeMap_injective h.label_injective t).comp_injOn (discCorner_injOn h.numbers hj)

omit h in
/-- A placed point of a disc is a point of the surface. -/
theorem placeMap_mem_placedBand (hj : j < x (t, k.castLE (by norm_num))) {y : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) (hl : discLevel x t k y = (j : ℝ) + 1) :
    placeMap V t y ∈ placedBand V x {0} :=
  mem_iUnion.2 ⟨t, ⟨y, hy⟩, ⟨k, j, hj, mem_singleton_iff.2 (sub_eq_zero.2 hl)⟩, rfl⟩

omit h in
/-- The points of a disc form a convex set. -/
theorem convex_disc (x : Fin n × Fin 10 → ℕ) (t : Fin n) (k : Fin 7) (c : ℝ) :
    Convex ℝ {y : Fin 4 → ℝ | y ∈ stdSimplex ℝ (Fin 4) ∧ discLevel x t k y = c} := by
  intro y hy z hz a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hy.1 hz.1 ha hb hab, ?_⟩
  have h₁ := hy.2
  have h₂ := hz.2
  simp only [discLevel_eq_sum] at h₁ h₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
  rw [← add_mul, hab, one_mul]

omit h in
/-- A segment between two points of a disc lies on the surface. -/
theorem segment_subset_placedBand (hj : j < x (t, k.castLE (by norm_num))) {y y' : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) (hl : discLevel x t k y = (j : ℝ) + 1)
    (hy' : y' ∈ stdSimplex ℝ (Fin 4)) (hl' : discLevel x t k y' = (j : ℝ) + 1) :
    segment ℝ (placeMap V t y) (placeMap V t y') ⊆ placedBand V x {0} := by
  have e : ⇑(placeMap V t) '' segment ℝ y y' = segment ℝ (placeMap V t y) (placeMap V t y') :=
    image_segment ℝ (placeMap V t).toAffineMap y y'
  rw [← e]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz₁, hz₂⟩ := (convex_disc x t k _).segment_subset ⟨hy, hl⟩ ⟨hy', hl'⟩ hz
  exact placeMap_mem_placedBand hj hz₁ hz₂

/-- A point of the surface with its weight in a tetrahedron is on a disc of it. -/
theorem exists_disc_of_mem_placedBand {z : Fin N → ℝ} (hz : z ∈ placedBand V x {0})
    (hsupp : ∀ i, z i ≠ 0 → i ∈ range (V t)) :
    ∃ y ∈ stdSimplex ℝ (Fin 4), placeMap V t y = z ∧ ∃ k j,
      j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k y = (j : ℝ) + 1 := by
  obtain ⟨u, ⟨y', hy'⟩, hband, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨y, hy, he⟩ := exists_placeMap_eq h.label_injective
    (placeMap_mem_stdSimplex u hy') hsupp
  obtain ⟨k, j, hj, hl⟩ := (h.mem_flatBand_iff (R := {0}) (by simp) (by simp)
    (t := t) (u := u) (y := ⟨y, hy⟩) (y' := ⟨y', hy'⟩) he).1 hband
  exact ⟨y, hy, he, k, j, hj, sub_eq_zero.1 (mem_singleton_iff.1 hl)⟩

/-- **A segment of the surface between points of a tetrahedron lies in one disc of it.** -/
theorem exists_disc_of_segment {z z' : Fin N → ℝ} (hseg : segment ℝ z z' ⊆ placedBand V x {0})
    (hsupp : ∀ i, z i ≠ 0 → i ∈ range (V t)) (hsupp' : ∀ i, z' i ≠ 0 → i ∈ range (V t)) :
    ∃ k j, j < x (t, k.castLE (by norm_num)) ∧
      (∃ y ∈ stdSimplex ℝ (Fin 4), placeMap V t y = z ∧ discLevel x t k y = (j : ℝ) + 1) ∧
      ∃ y' ∈ stdSimplex ℝ (Fin 4), placeMap V t y' = z' ∧
        discLevel x t k y' = (j : ℝ) + 1 := by
  obtain ⟨y, hy, he, -⟩ :=
    exists_disc_of_mem_placedBand h (hseg (left_mem_segment ℝ z z')) hsupp
  obtain ⟨y', hy', he', -⟩ :=
    exists_disc_of_mem_placedBand h (hseg (right_mem_segment ℝ z z')) hsupp'
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  have hdisc : ∀ r : Icc (0 : ℝ) 1, ∃ D : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))),
      discLevel x t D.1 ((1 - r.1) • y + r.1 • y') = ((D.2 : ℕ) : ℝ) + 1 := by
    intro r
    have hr₀ : 0 ≤ 1 - r.1 := sub_nonneg.2 r.2.2
    have hmem := convex_stdSimplex ℝ (Fin 4) hy hy' hr₀ r.2.1 (sub_add_cancel ..)
    obtain ⟨w, hw, hwe, k, j, hj, hl⟩ := exists_disc_of_mem_placedBand h (t := t)
      (hseg (show placeMap V t ((1 - r.1) • y + r.1 • y') ∈ segment ℝ z z' by
        rw [map_add, map_smul, map_smul, he, he']
        exact ⟨1 - r.1, r.1, hr₀, r.2.1, sub_add_cancel .., rfl⟩))
      fun i hi => by_contra fun g => hi (placeMap_apply_of_notMem t _ fun b hb => g ⟨b, hb⟩)
    exact ⟨⟨k, j, hj⟩, placeMap_injective h.label_injective t hwe ▸ hl⟩
  choose D hD using hdisc
  obtain ⟨r, r', hne, hrr⟩ := Finite.exists_ne_map_eq_of_infinite D
  have h₁ := hD r
  have h₂ := hD r'
  rw [← hrr] at h₂
  generalize D r = Dr at h₁ h₂
  obtain ⟨k, j, hj⟩ := Dr
  simp only [discLevel_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h₁ h₂
  set A := ∑ b, y b * discWeight x t k b with hA
  set B := ∑ b, y' b * discWeight x t k b with hB
  have hne' : r.1 - r'.1 ≠ 0 := sub_ne_zero.2 fun g => hne (Subtype.ext g)
  have hAB : A = B := by
    refine mul_left_cancel₀ hne' ?_
    linear_combination h₂ - h₁
  have hAj : A = (j : ℝ) + 1 := by rw [← hAB] at h₁; linear_combination h₁
  exact ⟨k, j, hj, ⟨y, hy, he, by rw [discLevel_eq_sum, ← hA, hAj]⟩,
    ⟨y', hy', he', by rw [discLevel_eq_sum, ← hB, ← hAB, hAj]⟩⟩

/-- A point of a disc with its weight on two labels is a corner. -/
theorem exists_eq_placedCorner (hj : j < x (t, k.castLE (by norm_num))) {y : Fin 4 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) (hl : discLevel x t k y = (j : ℝ) + 1)
    (htwo : ∃ A B, ∀ i, placeMap V t y i ≠ 0 → i = A ∨ i = B) :
    ∃ e ∈ crossingPairs k, placedCorner V x t k j e = placeMap V t y := by
  obtain ⟨A, B, htwo⟩ := htwo
  obtain ⟨p, hp, u, hu₀, hu, hsum⟩ := exists_discWeights h.numbers hj hy hl
  have hpc := ((discPieces_spec k).2 p hp).1
  have hone := sum_discWeights h.numbers hj hy hpc hsum
  obtain ⟨e, he, hue⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
  have hy0 : ∀ b, b = e.1 ∨ b = e.2 → V t b = A ∨ V t b = B := fun b hb => htwo _ (by
    rw [placeMap_apply_label h.label_injective, ← hsum, sum_apply_ne_zero_iff
      (fun i _ => hu₀ i) fun i hi => (discCorner_mem h.numbers hj (hpc hi)).1.1]
    exact ⟨e, he, hue, (discCorner_ne_zero_iff h.numbers hj (hpc he) b).2 hb⟩)
  have hinj := h.label_injective t
  have hne : V t e.1 ≠ V t e.2 := fun q => fst_ne_snd_of_mem (hpc he) (hinj q)
  refine ⟨e, hpc he, ?_⟩
  rw [placedCorner, discCorner_eq_discSpot x t j (hpc he), eq_discSpot h.numbers hj
    ⟨e, mem_crossingPairs.1 (hpc he)⟩ hy.2 (fun b hb₁ hb₂ => by_contra fun hb => ?_)
    ((discLevel_eq_sum k y).symm.trans hl)]
  have hb' := htwo (V t b) (by rwa [placeMap_apply_label h.label_injective])
  rcases hy0 e.1 (Or.inl rfl) with a₁ | a₁ <;> rcases hy0 e.2 (Or.inr rfl) with a₂ | a₂ <;>
    rcases hb' with a₃ | a₃ <;>
    first
      | exact hne (a₁.trans a₂.symm)
      | exact hb₁ (hinj (a₃.trans a₁.symm))
      | exact hb₂ (hinj (a₃.trans a₂.symm))

/-- The labels of a triangle are those of its tetrahedron. -/
theorem mem_range_iff_exists_ne_zero (hj : j < x (t, k.castLE (by norm_num)))
    {p : Finset (Fin 4 × Fin 4)} (hp : p ∈ discPieces k) (i : Fin N) :
    i ∈ range (V t) ↔ ∃ z ∈ p.image (placedCorner V x t k j), z i ≠ 0 := by
  obtain ⟨hpc, -, hall⟩ := (discPieces_spec k).2 p hp
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨e, he, hb⟩ := hall b
    exact ⟨_, Finset.mem_image_of_mem _ he,
      (placedCorner_ne_zero_iff h hj (hpc he) _).2 (hb.imp (congrArg _) (congrArg _))⟩
  · rintro ⟨z, hz, hi⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
    rcases (placedCorner_ne_zero_iff h hj (hpc he) i).1 hi with g | g <;> exact ⟨_, g.symm⟩

/-- Triangles have three corners. -/
theorem card_eq_three_of_mem_bandTriangles {s : Finset (Fin N → ℝ)} (hs : s ∈ bandTriangles V x) :
    s.card = 3 := by
  obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
  obtain ⟨hpc, h3, -⟩ := (discPieces_spec k).2 p hp
  rw [Finset.card_image_of_injOn ((placedCorner_injOn h hj).mono (Finset.coe_subset.2 hpc)), h3]

/-- The hull of a triangle is in its disc. -/
theorem convexHull_piece_subset (hj : j < x (t, k.castLE (by norm_num)))
    {p : Finset (Fin 4 × Fin 4)} (hp : p ⊆ crossingPairs k) :
    convexHull ℝ (p.image (placedCorner V x t k j) : Set (Fin N → ℝ)) ⊆
      placeMap V t '' {y | y ∈ stdSimplex ℝ (Fin 4) ∧ discLevel x t k y = (j : ℝ) + 1} := by
  refine convexHull_min ?_ ((convex_disc x t k _).linear_image _)
  rw [Finset.coe_image]
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, discCorner_mem h.numbers hj (hp he), rfl⟩

/-- **The triangles fill the surface.** -/
theorem iUnion_convexHull_bandTriangles :
    (⋃ s ∈ bandTriangles V x, convexHull ℝ (s : Set (Fin N → ℝ))) = placedBand V x {0} := by
  refine subset_antisymm (iUnion₂_subset fun s hs => ?_) fun z hz => ?_
  · obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
    refine (convexHull_piece_subset h hj ((discPieces_spec k).2 p hp).1).trans ?_
    rintro _ ⟨y, ⟨hy, hl⟩, rfl⟩
    exact placeMap_mem_placedBand hj hy hl
  · obtain ⟨t, ⟨y, hy⟩, ⟨k, j, hj, hl⟩, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨p, hp, u, hu₀, -, hsum⟩ := exists_discWeights h.numbers hj hy
      (sub_eq_zero.1 (mem_singleton_iff.1 hl))
    refine mem_iUnion₂.2 ⟨_, mem_bandTriangles.2 ⟨t, k, j, hj, p, hp, rfl⟩, ?_⟩
    show placeMap V t y ∈ _
    rw [← hsum, map_sum]
    simp only [map_smul]
    exact (convex_convexHull ℝ _).sum_mem (fun e _ => hu₀ e)
      (sum_discWeights h.numbers hj hy ((discPieces_spec k).2 p hp).1 hsum)
      fun e he => subset_convexHull ℝ _ (Finset.mem_image_of_mem _ he)

/-- **The corners are the points of the surface on two labels.** -/
theorem mem_vertices_bandTriangles {z : Fin N → ℝ} : z ∈ vertices (bandTriangles V x) ↔
    z ∈ placedBand V x {0} ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b := by
  constructor
  · intro hz
    obtain ⟨s, hs, hzs⟩ := Canon.TriangleSurface.mem_vertices.1 hz
    obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hzs
    have hec := ((discPieces_spec k).2 p hp).1 he
    obtain ⟨hy, hl⟩ := discCorner_mem h.numbers hj hec
    exact ⟨placeMap_mem_placedBand hj hy hl, _, _,
      fun i hi => (placedCorner_ne_zero_iff h hj hec i).1 hi⟩
  · rintro ⟨hz, htwo⟩
    obtain ⟨t, ⟨y, hy⟩, ⟨k, j, hj, hl⟩, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨e, he, hze⟩ :=
      exists_eq_placedCorner h hj hy (sub_eq_zero.1 (mem_singleton_iff.1 hl)) htwo
    obtain ⟨p, hp, hep⟩ := exists_discPiece_mem k e he
    exact Canon.TriangleSurface.mem_vertices.2 ⟨_, mem_bandTriangles.2 ⟨t, k, j, hj, p, hp, rfl⟩,
      Finset.mem_image.2 ⟨e, hep, hze⟩⟩

/-- Two systems of weights on triangles of one disc with one sum are one. -/
theorem eq_of_placedWeights (hj : j < x (t, k.castLE (by norm_num)))
    {p q : Finset (Fin 4 × Fin 4)} (hp : p ∈ discPieces k) (hq : q ∈ discPieces k)
    {f g : (Fin N → ℝ) → ℝ} (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (hf : ∀ z ∉ p.image (placedCorner V x t k j), f z = 0)
    (hg : ∀ z ∉ q.image (placedCorner V x t k j), g z = 0)
    (he : ∑ z ∈ p.image (placedCorner V x t k j), f z • z =
      ∑ z ∈ q.image (placedCorner V x t k j), g z • z) : f = g := by
  classical
  set c := placedCorner V x t k j
  have hinj := placedCorner_injOn h hj
  have hpc := ((discPieces_spec k).2 p hp).1
  have hqc := ((discPieces_spec k).2 q hq).1
  have key := eq_of_discWeights h.numbers hj hp hq
    (u := fun e => if e ∈ p then f (c e) else 0) (v := fun e => if e ∈ q then g (c e) else 0)
    (fun e => by split_ifs <;> [exact hf₀ _; rfl])
    (fun e => by split_ifs <;> [exact hg₀ _; rfl])
    (fun e he' => if_neg he') (fun e he' => if_neg he') (placeMap_injective h.label_injective t (by
      rw [Finset.sum_image (hinj.mono (Finset.coe_subset.2 hpc)),
        Finset.sum_image (hinj.mono (Finset.coe_subset.2 hqc))] at he
      simp only [map_sum, map_smul]
      refine (Finset.sum_congr rfl fun e hep => ?_).trans
        (he.trans (Finset.sum_congr rfl fun e heq => ?_))
      · rw [if_pos hep]
        rfl
      · rw [if_pos heq]
        rfl))
  funext z
  by_cases hz : z ∈ (crossingPairs k).image c
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 hz
    have hfe : (if e ∈ p then f (c e) else 0) = f (c e) := by
      split_ifs with hep
      · rfl
      · refine (hf _ fun g => hep ?_).symm
        obtain ⟨e', he'', hee⟩ := Finset.mem_image.1 g
        rwa [hinj (hpc he'') he' hee] at he''
    have hge : (if e ∈ q then g (c e) else 0) = g (c e) := by
      split_ifs with heq
      · rfl
      · refine (hg _ fun g' => heq ?_).symm
        obtain ⟨e', he'', hee⟩ := Finset.mem_image.1 g'
        rwa [hinj (hqc he'') he' hee] at he''
    rw [← hfe, ← hge]
    exact congrFun key e
  · rw [hf z fun g => hz (Finset.image_subset_image hpc g),
      hg z fun g' => hz (Finset.image_subset_image hqc g')]

omit h in
/-- Of two tetrahedra with different label sets the second has a label that is not in the first. -/
theorem exists_label_notMem (hinj : ∀ t, Injective (V t))
    (hne : ∀ t u, range (V t) = range (V u) → t = u) (htu : t ≠ u) :
    ∃ c, V u c ∉ range (V t) := by
  by_contra! hall
  refine htu (hne t u (Set.eq_of_subset_of_ncard_le (range_subset_iff.2 hall) ?_).symm)
  rw [Set.ncard_range_of_injective (hinj t), Set.ncard_range_of_injective (hinj u)]

/-- **A point has one system of weights on the triangles.** -/
theorem hasUniqueWeights_bandTriangles : HasUniqueWeights (bandTriangles V x) := by
  classical
  intro s hs s' hs' f g hf hg he
  obtain ⟨t, k, j, hj, p, hp, rfl⟩ := mem_bandTriangles.1 hs
  obtain ⟨t', k', j', hj', p', hp', rfl⟩ := mem_bandTriangles.1 hs'
  have hpc := ((discPieces_spec k).2 p hp).1
  have hpc' := ((discPieces_spec k').2 p' hp').1
  obtain ⟨y, ⟨hy, hl⟩, hyz⟩ :=
    convexHull_piece_subset h hj hpc (mem_convexHull_iff_exists_weight.2 ⟨f, hf, rfl⟩)
  obtain ⟨y', ⟨hy', hl'⟩, hyz'⟩ :=
    convexHull_piece_subset h hj' hpc' (mem_convexHull_iff_exists_weight.2 ⟨g, hg, rfl⟩)
  set z := ∑ a ∈ p.image (placedCorner V x t k j), f a • a with hz
  rcases eq_or_ne t t' with rfl | htt
  · obtain rfl : y = y' := placeMap_injective h.label_injective t
      (hyz.trans (he.trans hyz'.symm))
    obtain ⟨rfl, rfl⟩ := eq_of_discLevel_eq h hj hj' hy hl hl'
    exact eq_of_placedWeights h hj hp hp' hf.nonneg hg.nonneg hf.support hg.support he
  -- a label of the second tetrahedron that is not in the first
  obtain ⟨c, hc⟩ := exists_label_notMem h.label_injective h.eq_of_range_eq htt
  have hzsupp : ∀ i, z i ≠ 0 → i ∈ range (V t') := fun i hi => by_contra fun hn => hi (by
    rw [he, ← hyz']
    exact placeMap_apply_of_notMem t' y' fun b hb => hn ⟨b, hb⟩)
  -- every corner with weight is a corner of the second disc off that label
  have hcorner : ∀ a, f a ≠ 0 → ∃ e ∈ crossingPairs k', c ≠ e.1 ∧ c ≠ e.2 ∧
      placedCorner V x t' k' j' e = a := by
    intro a ha
    have has : a ∈ p.image (placedCorner V x t k j) := by_contra fun hn => ha (hf.support a hn)
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 has
    obtain ⟨hy₀, hl₀⟩ := discCorner_mem h.numbers hj (hpc he₀)
    have hsub : ∀ i, placedCorner V x t k j e₀ i ≠ 0 → i ∈ range (V t') := fun i hi =>
      hzsupp i ((sum_apply_ne_zero_iff (fun b _ => hf.nonneg b) (fun b hb i => by
        obtain ⟨e, hep, rfl⟩ := Finset.mem_image.1 hb
        exact (placeMap_mem_stdSimplex t (discCorner_mem h.numbers hj (hpc hep)).1).1 i) i).2
          ⟨_, has, ha, hi⟩)
    obtain ⟨k'', j'', hj'', ⟨w, hw, hwe, hwl⟩, w', hw', hwe', hwl'⟩ :=
      exists_disc_of_segment h (hyz ▸ segment_subset_placedBand hj hy₀ hl₀ hy hl) hsub hzsupp
    rw [show w' = y' from placeMap_injective h.label_injective t'
      (hwe'.trans (he.trans hyz'.symm))] at hwl'
    obtain ⟨rfl, rfl⟩ := eq_of_discLevel_eq h hj'' hj' hy' hwl' hl'
    have htwo : ∃ A B, ∀ i, placeMap V t' w i ≠ 0 → i = A ∨ i = B :=
      ⟨_, _, fun i hi => (placedCorner_ne_zero_iff h hj (hpc he₀) i).1 (hwe ▸ hi)⟩
    obtain ⟨e, hec, hea⟩ := exists_eq_placedCorner h hj'' hw hwl htwo
    have hin : ∀ b, b = e.1 ∨ b = e.2 → V t' b ∈ range (V t) := fun b hb => by
      have hne : placedCorner V x t' k'' j'' e (V t' b) ≠ 0 :=
        (placedCorner_ne_zero_iff h hj'' hec _).2 (hb.imp (congrArg _) (congrArg _))
      rw [hea, hwe] at hne
      exact (mem_range_iff_exists_ne_zero h hj hp _).2 ⟨_, has, hne⟩
    exact ⟨e, hec, fun q => hc (hin c (Or.inl q)), fun q => hc (hin c (Or.inr q)),
      hea.trans hwe⟩
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hf.sum.trans_ne one_ne_zero)
  obtain ⟨e₁, he₁, hc₁, hc₁', -⟩ := hcorner a₀ ha₀
  obtain ⟨e₂, -, -, -, -, honly, hone⟩ := exists_sideInFace k' e₁ he₁ c hc₁ hc₁'
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
  obtain ⟨hq, hqe⟩ := Finset.mem_filter.1 hq
  have hfq : ∀ a ∉ q.image (placedCorner V x t' k' j'), f a = 0 := fun a ha =>
    by_contra fun g' => by
      obtain ⟨e, hec, h₁, h₂, rfl⟩ := hcorner a g'
      refine ha (Finset.mem_image_of_mem _ (hqe ?_))
      rcases honly e hec h₁ h₂ with rfl | rfl <;> simp
  refine eq_of_placedWeights h hj' hq hp' hf.nonneg hg.nonneg hfq hg.support ?_
  rw [← he, hz, Finset.sum_subset (s₁ := q.image _) (s₂ := q.image _ ∪ p.image _)
    Finset.subset_union_left fun a _ ha => by rw [hfq a ha, zero_smul]]
  exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
    rw [hf.support a ha, zero_smul]).symm

/-- **A side in a face is in one triangle of each tetrahedron at the face.** -/
theorem card_bandTriangles_side {a b : Fin N → ℝ} (ha : a ∈ vertices (bandTriangles V x))
    (hb : b ∈ vertices (bandTriangles V x)) (hab : a ≠ b)
    (hseg : segment ℝ a b ⊆ placedBand V x {0}) (hua : ∀ i, a i ≠ 0 → i ∈ range (V u))
    (hub : ∀ i, b i ≠ 0 → i ∈ range (V u)) {c : Fin 4} (hac : a (V u c) = 0)
    (hbc : b (V u c) = 0) :
    ((bandTriangles V x).filter fun s =>
      {a, b} ⊆ s ∧ ∀ z ∈ s, ∀ i, z i ≠ 0 → i ∈ range (V u)).card = 1 := by
  classical
  obtain ⟨k, j, hj, ⟨y, hy, hya, hl⟩, y', hy', hyb, hl'⟩ :=
    exists_disc_of_segment h hseg hua hub
  obtain ⟨e, he, hea⟩ := exists_eq_placedCorner h hj hy hl
    (hya ▸ ((mem_vertices_bandTriangles h).1 ha).2)
  obtain ⟨e', he', heb⟩ := exists_eq_placedCorner h hj hy' hl'
    (hyb ▸ ((mem_vertices_bandTriangles h).1 hb).2)
  rw [hya] at hea
  rw [hyb] at heb
  subst hea heb
  have hoff : ∀ {d}, d ∈ crossingPairs k → placedCorner V x u k j d (V u c) = 0 →
      c ≠ d.1 ∧ c ≠ d.2 := fun hd h0 =>
    ⟨fun q => (placedCorner_ne_zero_iff h hj hd _).2 (Or.inl (congrArg _ q)) h0,
      fun q => (placedCorner_ne_zero_iff h hj hd _).2 (Or.inr (congrArg _ q)) h0⟩
  obtain ⟨e₂, -, -, -, -, honly, hone⟩ := exists_sideInFace k e he c (hoff he hac).1 (hoff he hac).2
  have he₂ : e' = e₂ := (honly e' he' (hoff he' hbc).1 (hoff he' hbc).2).resolve_left
    fun q => hab (congrArg _ q.symm)
  subst he₂
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.1 hone
  obtain ⟨hp₀', hee⟩ := Finset.mem_filter.1 (hp₀.symm ▸ Finset.mem_singleton_self p₀)
  refine Finset.card_eq_one.2 ⟨p₀.image (placedCorner V x u k j),
    Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨mem_bandTriangles.2 ⟨u, k, j, hj, p₀, hp₀', rfl⟩, ?_, ?_⟩,
      fun s hs => ?_⟩⟩
  · have h₁ : e ∈ p₀ := hee (by simp)
    have h₂ : e' ∈ p₀ := hee (by simp)
    simp [Finset.insert_subset_iff, Finset.mem_image_of_mem _ h₁, Finset.mem_image_of_mem _ h₂]
  · exact fun z hz i hi => (mem_range_iff_exists_ne_zero h hj hp₀' i).2 ⟨z, hz, hi⟩
  obtain ⟨hs, habs, hlab⟩ := Finset.mem_filter.1 hs
  obtain ⟨t, k₁, j₁, hj₁, p, hp, rfl⟩ := mem_bandTriangles.1 hs
  obtain rfl : t = u := by_contra fun htu => by
    obtain ⟨c', hc'⟩ := exists_label_notMem h.label_injective h.eq_of_range_eq (Ne.symm htu)
    obtain ⟨z, hz, hzi⟩ := (mem_range_iff_exists_ne_zero h hj₁ hp _).1 ⟨c', rfl⟩
    exact hc' (hlab z hz _ hzi)
  have hpc := ((discPieces_spec k₁).2 p hp).1
  obtain ⟨d, hd, hde⟩ := Finset.mem_image.1 (habs (Finset.mem_insert_self _ _))
  obtain ⟨hyd, hld⟩ := discCorner_mem h.numbers hj₁ (hpc hd)
  obtain ⟨hye, hle⟩ := discCorner_mem h.numbers hj he
  rw [placeMap_injective h.label_injective t hde] at hld
  obtain ⟨rfl, rfl⟩ := eq_of_discLevel_eq h hj₁ hj hye hld hle
  have hmem : ∀ {d}, d ∈ crossingPairs k₁ →
      placedCorner V x t k₁ j₁ d ∈ p.image (placedCorner V x t k₁ j₁) → d ∈ p := fun hd hm => by
    obtain ⟨d', hd', hdd⟩ := Finset.mem_image.1 hm
    exact placedCorner_injOn h hj (hpc hd') hd hdd ▸ hd'
  rw [Finset.eq_singleton_iff_unique_mem] at hp₀
  rw [hp₀.2 p (Finset.mem_filter.2 ⟨hp, Finset.insert_subset (hmem he (habs (by simp)))
    (Finset.singleton_subset_iff.2 (hmem he' (habs (by simp))))⟩)]

end LowDimensionalTopology.Tower
