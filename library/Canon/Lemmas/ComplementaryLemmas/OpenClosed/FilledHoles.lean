/-
Two round holes filled with discs with round holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.RoundHoles
import Canon.Lemmas.OpenClosedTFT.SumSurface

/-!
# Filling two round holes

When each of the two holes of the disc `D` is filled with a disc with holes, reduced to its size,
the result is a disc with holes again.  In terms of surfaces, `D` is sewn onto the disjoint union
of the two discs.

## Main definitions and results

* `ComplementaryLemmas.DiscHoles.fill D E F`: the positions of the holes after the filling.
* `ComplementaryLemmas.DiscHoles.isSewing_fill`: the sewing.
-/

open Set Module Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.DiscHoles

/-! ### Affine maps -/

section Affine

variable {m n : ℕ} {D : DiscHoles m} {E : DiscHoles n}

/-- A map between discs with holes which is covered by an affine map `z ↦ a + r z` with `r > 0`
preserves the orientation. -/
theorem preservesAt_of_affine {a : ℂ} {r : ℝ} (hr : 0 < r) {j : D.region → E.region}
    (hj : ∀ z, (j z : ℂ) = a + r * z) (z : D.region) :
    D.orientation.PreservesAt E.orientation j z := by
  have hj' : ∀ z, (j z : ℂ) = a + r • (z : ℂ) := fun z => by rw [hj, Complex.real_smul]
  have hF : HasFDerivAt (fun w : ℂ => a + r • w) (r • ContinuousLinearMap.id ℝ ℂ) (z : ℂ) :=
    ((hasFDerivAt_id _).const_smul r).const_add a
  have hjs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j :=
    D.isSmoothDomain_val.contMDiff_of_ambient E.isSmoothDomain_val
      (contDiff_const.add (contDiff_id.const_smul r)) hj'
  refine IsSmoothDomain.preservesAt_of_ambient PlanarDomain.complexOrientation
    (ιA := Subtype.val) (ιX := Subtype.val) (F := fun w => a + r • w) hj' (D.preserves_val z)
    (E.preserves_val (j z)) ?_ hF.differentiableAt
    ((D.isSmoothDomain_val.contMDiff z).mdifferentiableAt (by simp))
    ((E.isSmoothDomain_val.contMDiff _).mdifferentiableAt (by simp))
    ((hjs z).mdifferentiableAt (by simp))
  rw [hF.fderiv]
  change 0 < LinearMap.det (r • LinearMap.id (R := ℝ) (M := ℂ))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hr _

end Affine

variable {p q : ℕ} (D : DiscHoles 2) (E : DiscHoles p) (F : DiscHoles q)

/-- The affine map of the unit disc onto the hole `i`. -/
def place {m : ℕ} (D : DiscHoles m) (i : Fin m) (z : ℂ) : ℂ := D.centre i + D.radius i * z

section Place

variable {m : ℕ} (D : DiscHoles m)

/-- The affine map onto a hole scales the distances by the radius. -/
theorem norm_place_sub_place (i : Fin m) (z w : ℂ) :
    ‖D.place i z - D.place i w‖ = D.radius i * ‖z - w‖ := by
  rw [place, place, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (D.radius_pos i).le]

/-- The distance of a placed point from the centre of the hole. -/
theorem norm_place_sub_centre (i : Fin m) (z : ℂ) :
    ‖D.place i z - D.centre i‖ = D.radius i * ‖z‖ := by
  have h := D.norm_place_sub_place i z 0
  rwa [sub_zero, place, place, mul_zero, add_zero] at h

/-- The size of a placed point. -/
theorem norm_place_le (i : Fin m) (z : ℂ) : ‖D.place i z‖ ≤ ‖D.centre i‖ + D.radius i * ‖z‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos i).le]

/-- A disc inside one hole stays away from the points of another hole. -/
theorem lt_norm_place_sub_place {i j : Fin m} (hij : i ≠ j) {z w : ℂ} {s t : ℝ}
    (hz : ‖z‖ + s ≤ 1) (hw : ‖w‖ + t ≤ 1) :
    D.radius i * s + D.radius j * t < ‖D.place i z - D.place j w‖ := by
  have h1 := D.add_lt_norm_sub i j hij
  have h2 := norm_sub_le_norm_sub_add_norm_sub (D.centre i) (D.place i z) (D.centre j)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (D.place i z) (D.place j w) (D.centre j)
  rw [norm_sub_rev (D.centre i) (D.place i z), norm_place_sub_centre] at h2
  rw [norm_place_sub_centre] at h3
  have h4 := mul_le_mul_of_nonneg_left hz (D.radius_pos i).le
  have h5 := mul_le_mul_of_nonneg_left hw (D.radius_pos j).le
  linarith

end Place

/-- The holes of the disc `D` after its first hole is filled with `E` and its second one with
`F`. -/
def fill : DiscHoles (p + q) where
  centre := Fin.append (fun i => D.place 0 (E.centre i)) fun i => D.place 1 (F.centre i)
  radius := Fin.append (fun i => D.radius 0 * E.radius i) fun i => D.radius 1 * F.radius i
  radius_pos k := by
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact mul_pos (D.radius_pos 0) (E.radius_pos i)
    | right i => rw [Fin.append_right]; exact mul_pos (D.radius_pos 1) (F.radius_pos i)
  norm_add_lt k := by
    have key : ∀ (i : Fin 2) (z : ℂ) (t : ℝ), ‖z‖ + t < 1 →
        ‖D.place i z‖ + D.radius i * t < 1 := fun i z t h => by
      have h1 := D.norm_place_le i z
      have h2 := mul_lt_mul_of_pos_left h (D.radius_pos i)
      have h3 := D.norm_add_lt i
      linarith
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact key 0 _ _ (E.norm_add_lt i)
    | right i => rw [Fin.append_right, Fin.append_right]; exact key 1 _ _ (F.norm_add_lt i)
  add_lt_norm_sub k l hkl := by
    induction k using Fin.addCases with
    | left i =>
      induction l using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        rw [D.norm_place_sub_place, ← mul_add]
        exact mul_lt_mul_of_pos_left (E.add_lt_norm_sub i j fun h => hkl (h ▸ rfl))
          (D.radius_pos 0)
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact D.lt_norm_place_sub_place (by decide) (E.norm_add_lt i).le (F.norm_add_lt j).le
    | right i =>
      induction l using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        exact D.lt_norm_place_sub_place (by decide) (F.norm_add_lt i).le (E.norm_add_lt j).le
      | right j =>
        simp only [Fin.append_right]
        rw [D.norm_place_sub_place, ← mul_add]
        exact mul_lt_mul_of_pos_left (F.add_lt_norm_sub i j fun h => hkl (h ▸ rfl))
          (D.radius_pos 1)

/-- Membership in the filled disc. -/
theorem mem_region_fill {z : ℂ} : z ∈ (D.fill E F).region ↔ ‖z‖ ≤ 1 ∧
    (∀ i, D.radius 0 * E.radius i ≤ ‖z - D.place 0 (E.centre i)‖) ∧
      ∀ i, D.radius 1 * F.radius i ≤ ‖z - D.place 1 (F.centre i)‖ := by
  rw [mem_region]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h k => ?_⟩
  · simpa only [fill, Fin.append_left] using h (Fin.castAdd q i)
  · simpa only [fill, Fin.append_right] using h (Fin.natAdd p i)
  · induction k using Fin.addCases with
    | left i => simpa only [fill, Fin.append_left] using h.1 i
    | right i => simpa only [fill, Fin.append_right] using h.2 i

/-! ### The sewing -/

/-- The first disc in the filled disc. -/
def fstMap (z : E.region) : (D.fill E F).region :=
  ⟨D.place 0 z, by
    obtain ⟨h1, h2⟩ := E.mem_region.1 z.2
    have h3 := D.norm_place_le 0 (z : ℂ)
    have h4 := mul_le_mul_of_nonneg_left h1 (D.radius_pos 0).le
    have h5 := D.norm_add_lt 0
    refine (D.mem_region_fill E F).2 ⟨by linarith, fun i => ?_, fun i => ?_⟩
    · rw [D.norm_place_sub_place]
      exact mul_le_mul_of_nonneg_left (h2 i) (D.radius_pos 0).le
    · have h := D.lt_norm_place_sub_place (i := 0) (j := 1) (by decide) (z := z) (s := 0)
        (by simpa using h1) (F.norm_add_lt i).le
      linarith⟩

/-- The second disc in the filled disc. -/
def sndMap (z : F.region) : (D.fill E F).region :=
  ⟨D.place 1 z, by
    obtain ⟨h1, h2⟩ := F.mem_region.1 z.2
    have h3 := D.norm_place_le 1 (z : ℂ)
    have h4 := mul_le_mul_of_nonneg_left h1 (D.radius_pos 1).le
    have h5 := D.norm_add_lt 1
    refine (D.mem_region_fill E F).2 ⟨by linarith, fun i => ?_, fun i => ?_⟩
    · have h := D.lt_norm_place_sub_place (i := 1) (j := 0) (by decide) (z := z) (s := 0)
        (by simpa using h1) (E.norm_add_lt i).le
      linarith
    · rw [D.norm_place_sub_place]
      exact mul_le_mul_of_nonneg_left (h2 i) (D.radius_pos 1).le⟩

/-- The disc with two holes in the filled disc. -/
def baseMap (z : D.region) : (D.fill E F).region :=
  ⟨z, by
    obtain ⟨h1, h2⟩ := D.mem_region.1 z.2
    have key : ∀ (i : Fin 2) (w : ℂ) (t : ℝ), ‖w‖ + t < 1 →
        D.radius i * t ≤ ‖(z : ℂ) - D.place i w‖ := fun i w t h => by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (z : ℂ) (D.place i w) (D.centre i)
      rw [D.norm_place_sub_centre] at h3
      have h4 := mul_lt_mul_of_pos_left h (D.radius_pos i)
      linarith [h2 i]
    exact (D.mem_region_fill E F).2
      ⟨h1, fun i => key 0 _ _ (E.norm_add_lt i), fun i => key 1 _ _ (F.norm_add_lt i)⟩⟩

/-- A point in a closed hole is the image of a point of the unit disc. -/
theorem exists_place_eq {m : ℕ} (D : DiscHoles m) {i : Fin m} {z : ℂ}
    (hz : ‖z - D.centre i‖ ≤ D.radius i) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ D.place i w = z := by
  have hr := D.radius_pos i
  refine ⟨(z - D.centre i) / D.radius i, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
    exact hz
  · have : (D.radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [place, mul_div_cancel₀ _ this, add_sub_cancel]

variable {D E F}

/-- The points of the filled disc in the first hole belong to the first disc. -/
theorem exists_fstMap_eq {x : (D.fill E F).region} (hx : ‖(x : ℂ) - D.centre 0‖ ≤ D.radius 0) :
    ∃ w, D.fstMap E F w = x := by
  obtain ⟨w, hw, h⟩ := D.exists_place_eq hx
  refine ⟨⟨w, hw, fun i => ?_⟩, Subtype.ext h⟩
  have h1 := ((D.mem_region_fill E F).1 x.2).2.1 i
  rw [← h, D.norm_place_sub_place] at h1
  exact le_of_mul_le_mul_left h1 (D.radius_pos 0)

/-- The points of the filled disc in the second hole belong to the second disc. -/
theorem exists_sndMap_eq {x : (D.fill E F).region} (hx : ‖(x : ℂ) - D.centre 1‖ ≤ D.radius 1) :
    ∃ w, D.sndMap E F w = x := by
  obtain ⟨w, hw, h⟩ := D.exists_place_eq hx
  refine ⟨⟨w, hw, fun i => ?_⟩, Subtype.ext h⟩
  have h1 := ((D.mem_region_fill E F).1 x.2).2.2 i
  rw [← h, D.norm_place_sub_place] at h1
  exact le_of_mul_le_mul_left h1 (D.radius_pos 1)

/-- A circle about a hole of the first disc is one of the filled disc. -/
theorem circle_fill_left (i : Fin p) :
    (D.fill E F).circle (Fin.castAdd q i).succ = D.fstMap E F '' E.circle i.succ := by
  ext x
  have hx : x ∈ (D.fill E F).circle (Fin.castAdd q i).succ ↔
      ‖(x : ℂ) - D.place 0 (E.centre i)‖ = D.radius 0 * E.radius i := by
    simp only [circle, Fin.cons_succ, fill, Fin.append_left]
    exact Iff.rfl
  rw [hx]
  constructor
  · intro h
    have h1 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) (D.place 0 (E.centre i)) (D.centre 0)
    rw [h, D.norm_place_sub_centre] at h1
    have h2 := mul_lt_mul_of_pos_left (E.norm_add_lt i) (D.radius_pos 0)
    obtain ⟨w, rfl⟩ := exists_fstMap_eq (x := x) (by linarith)
    refine ⟨w, ?_, rfl⟩
    change ‖D.place 0 w - _‖ = _ at h
    rw [D.norm_place_sub_place] at h
    exact mul_left_cancel₀ (D.radius_pos 0).ne' h
  · rintro ⟨w, hw, rfl⟩
    change ‖D.place 0 w - _‖ = _
    rw [D.norm_place_sub_place]
    exact congrArg _ hw

/-- A circle about a hole of the second disc is one of the filled disc. -/
theorem circle_fill_right (i : Fin q) :
    (D.fill E F).circle (Fin.natAdd p i).succ = D.sndMap E F '' F.circle i.succ := by
  ext x
  have hx : x ∈ (D.fill E F).circle (Fin.natAdd p i).succ ↔
      ‖(x : ℂ) - D.place 1 (F.centre i)‖ = D.radius 1 * F.radius i := by
    simp only [circle, Fin.cons_succ, fill, Fin.append_right]
    exact Iff.rfl
  rw [hx]
  constructor
  · intro h
    have h1 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) (D.place 1 (F.centre i)) (D.centre 1)
    rw [h, D.norm_place_sub_centre] at h1
    have h2 := mul_lt_mul_of_pos_left (F.norm_add_lt i) (D.radius_pos 1)
    obtain ⟨w, rfl⟩ := exists_sndMap_eq (x := x) (by linarith)
    refine ⟨w, ?_, rfl⟩
    change ‖D.place 1 w - _‖ = _ at h
    rw [D.norm_place_sub_place] at h
    exact mul_left_cancel₀ (D.radius_pos 1).ne' h
  · rintro ⟨w, hw, rfl⟩
    change ‖D.place 1 w - _‖ = _
    rw [D.norm_place_sub_place]
    exact congrArg _ hw

/-- The unit circle of the filled disc is that of the disc with two holes. -/
theorem circle_fill_zero : (D.fill E F).circle 0 = D.baseMap E F '' D.circle 0 := by
  ext x
  constructor
  · intro h
    have h' : ‖(x : ℂ)‖ = 1 := h
    exact ⟨⟨x, h'.le, fun i => (D.radius_lt_of_norm_eq h' i).le⟩, h, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw

/-- The unit circle of the first disc is sewn to the circle about the first hole. -/
theorem image_fstMap_circle_zero : D.fstMap E F '' E.circle 0 = D.baseMap E F '' D.circle 1 := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have h : ‖D.place 0 w - D.centre 0‖ = D.radius 0 := by
      rw [D.norm_place_sub_centre, hw', mul_one]
    refine ⟨⟨D.place 0 w, (D.norm_lt_of_norm_sub_eq h).le, fun i => ?_⟩, h, rfl⟩
    rcases eq_or_ne 0 i with rfl | hi
    · exact h.ge
    · exact (D.radius_lt_of_norm_sub_eq h hi).le
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ) - D.centre 0‖ = D.radius 0 := hw
    obtain ⟨v, hv⟩ := exists_fstMap_eq (E := E) (F := F) (x := D.baseMap E F w) hw'.le
    refine ⟨v, ?_, hv⟩
    have h1 : D.place 0 v = w := congrArg Subtype.val hv
    rw [← h1, D.norm_place_sub_centre] at hw'
    exact mul_left_cancel₀ (D.radius_pos 0).ne' (hw'.trans (mul_one _).symm)

/-- The unit circle of the second disc is sewn to the circle about the second hole. -/
theorem image_sndMap_circle_zero : D.sndMap E F '' F.circle 0 = D.baseMap E F '' D.circle 2 := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ)‖ = 1 := hw
    have h : ‖D.place 1 w - D.centre 1‖ = D.radius 1 := by
      rw [D.norm_place_sub_centre, hw', mul_one]
    refine ⟨⟨D.place 1 w, (D.norm_lt_of_norm_sub_eq h).le, fun i => ?_⟩, h, rfl⟩
    rcases eq_or_ne 1 i with rfl | hi
    · exact h.ge
    · exact (D.radius_lt_of_norm_sub_eq h hi).le
  · rintro ⟨w, hw, rfl⟩
    have hw' : ‖(w : ℂ) - D.centre 1‖ = D.radius 1 := hw
    obtain ⟨v, hv⟩ := exists_sndMap_eq (E := E) (F := F) (x := D.baseMap E F w) hw'.le
    refine ⟨v, ?_, hv⟩
    have h1 : D.place 1 v = w := congrArg Subtype.val hv
    rw [← h1, D.norm_place_sub_centre] at hw'
    exact mul_left_cancel₀ (D.radius_pos 1).ne' (hw'.trans (mul_one _).symm)

variable (D E F)

/-- The two discs and the disc with two holes cover the filled disc. -/
theorem range_union_range :
    range (Sum.elim (D.fstMap E F) (D.sndMap E F)) ∪ range (D.baseMap E F) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h0 : ‖(x : ℂ) - D.centre 0‖ ≤ D.radius 0
  · obtain ⟨w, h⟩ := exists_fstMap_eq h0
    exact Or.inl ⟨Sum.inl w, h⟩
  by_cases h1 : ‖(x : ℂ) - D.centre 1‖ ≤ D.radius 1
  · obtain ⟨w, h⟩ := exists_sndMap_eq h1
    exact Or.inl ⟨Sum.inr w, h⟩
  exact Or.inr ⟨⟨x, x.2.1, Fin.forall_fin_two.2 ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩⟩, rfl⟩

/-- The two discs meet the disc with two holes in the circles about its holes. -/
theorem range_inter_range : range (Sum.elim (D.fstMap E F) (D.sndMap E F)) ∩
    range (D.baseMap E F) = ⋃ k : Fin 2, D.baseMap E F '' D.circle k.succ := by
  refine Subset.antisymm ?_ (iUnion_subset fun k => subset_inter ?_ (image_subset_range _ _))
  · rintro _ ⟨⟨z, hz⟩, w, rfl⟩
    have key : ∀ (i : Fin 2) (v : ℂ), ‖v‖ ≤ 1 → D.place i v = w → w ∈ D.circle i.succ :=
      fun i v hv h => by
        have h1 := D.norm_place_sub_centre i v
        rw [h] at h1
        have h2 := mul_le_mul_of_nonneg_left hv (D.radius_pos i).le
        exact le_antisymm (by linarith) (w.2.2 i)
    rcases z with z | z
    · exact mem_iUnion.2 ⟨0, mem_image_of_mem _ (key 0 z z.2.1 (congrArg Subtype.val hz))⟩
    · exact mem_iUnion.2 ⟨1, mem_image_of_mem _ (key 1 z z.2.1 (congrArg Subtype.val hz))⟩
  · rw [Sum.elim_range]
    revert k
    exact Fin.forall_fin_two.2
      ⟨image_fstMap_circle_zero.symm.subset.trans
        ((image_subset_range _ _).trans subset_union_left),
        image_sndMap_circle_zero.symm.subset.trans
          ((image_subset_range _ _).trans subset_union_right)⟩

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

universe w

/-- The listed pieces of a disjoint union under a map given on the two summands. -/
theorem map_piece_unionList {L : Type w} {S₁ S₂ : OpenClosedBorderedSurface.{0} L} {m₁ m₂ : ℕ}
    {W : Type} (f : S₁.W → W) (g : S₂.W → W) (l₁ : Fin m₁ → Fin S₁.n) (l₂ : Fin m₂ → Fin S₂.n)
    (k : Fin (m₁ + m₂)) :
    Piece.map (Sum.elim f g) ((disjointUnion S₁ S₂).piece (unionList l₁ l₂ k)) =
      Fin.append (fun i => (S₁.piece (l₁ i)).map f) (fun i => (S₂.piece (l₂ i)).map g) k := by
  have hmap : ∀ {A B : Type} (u : A → B) (v : B → W) (p : Piece A),
      (p.map u).map v = p.map (v ∘ u) := fun u v p => by
    rcases p with ⟨P, ε | ⟨x, y⟩⟩
    · exact Prod.ext (image_image v u P) rfl
    · exact Prod.ext (image_image v u P) rfl
  rw [piece_unionList]
  induction k using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact hmap Sum.inl (Sum.elim f g) (S₁.piece (l₁ i))
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact hmap Sum.inr (Sum.elim f g) (S₂.piece (l₂ i))

/-- **The disc with two holes is sewn onto the union of two discs with holes.** -/
theorem isSewing_fill (L : Type w) :
    IsSewing (disjointUnion (E.surface L) (F.surface L)) (D.surface L) ((D.fill E F).surface L)
      (unionList (E.inc L) (F.inc L)) (unionList (E.out L) (F.out L)) (D.inc L) (D.out L)
      ((D.fill E F).inc L) ((D.fill E F).out L) := by
  have hinj : ∀ (i : Fin 2) (z w : ℂ), D.place i z = D.place i w → z = w := fun i z w h => by
    have h1 := D.norm_place_sub_place i z w
    rw [h, sub_self, norm_zero, zero_eq_mul, or_iff_right (D.radius_pos i).ne', norm_eq_zero,
      sub_eq_zero] at h1
    exact h1
  have hne : ∀ (z : E.region) (w : F.region), D.place 0 z ≠ D.place 1 w := fun z w h => by
    have h1 := D.lt_norm_place_sub_place (i := 0) (j := 1) (by decide) (z := z) (w := w) (s := 0)
      (t := 0) (by simpa using z.2.1) (by simpa using w.2.1)
    simp [h] at h1
  have hout : ∀ k : Fin (1 + 1), Sum.elim (D.fstMap E F) (D.sndMap E F) ''
      ((disjointUnion (E.surface L) (F.surface L)).piece
        (unionList (E.out L) (F.out L) k)).carrier =
        D.baseMap E F '' D.circle (Fin.succ k) := fun k => by
    refine (carrier_map' _ _).symm.trans ((congrArg Piece.carrier (map_piece_unionList
      (S₁ := E.surface L) (S₂ := F.surface L) _ _ _ _ k)).trans ?_)
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Subsingleton.elim i 0]
      exact image_fstMap_circle_zero
    | right i =>
      rw [Fin.append_right, Subsingleton.elim i 0]
      exact image_sndMap_circle_zero
  have hcirc : ∀ (k : Fin (1 + 1)) (P : Set (E.region ⊕ F.region)) (x y : E.region ⊕ F.region),
      (disjointUnion (E.surface L) (F.surface L)).piece (unionList (E.out L) (F.out L) k) ≠
        (P, Sum.inr (x, y)) := fun k P x y h => by
    have h1 := (piece_unionList (S₁ := E.surface L) (S₂ := F.surface L) _ _ k).symm.trans h
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left] at h1; exact Sum.inl_ne_inr (congrArg Prod.snd h1)
    | right i => rw [Fin.append_right] at h1; exact Sum.inl_ne_inr (congrArg Prod.snd h1)
  have hlab : ∀ (k : Fin (p + 1 + (q + 1))) (c : L),
      Fin.append (fun _ : Fin (p + 1) => (none : Option L)) (fun _ : Fin (q + 1) => none) k ≠
        some c := fun k c => by
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (Option.some_ne_none c).symm
    | right i => rw [Fin.append_right]; exact (Option.some_ne_none c).symm
  refine ⟨Sum.elim (D.fstMap E F) (D.sndMap E F), D.baseMap E F,
    Continuous.sumElim ?_ ?_, Function.Injective.sumElim (fun z w h => ?_) (fun z w h => ?_)
      (fun z w h => ?_), ?_, fun z w h => ?_, ?_, ?_, D.range_union_range E F,
      (D.range_inter_range E F).trans (iUnion_congr fun k => (hout k).symm),
      fun k => ⟨hout k, fun _ _ _ _ _ _ h => (hcirc k _ _ _ h).elim⟩, ?_,
      fun _ => Prod.ext circle_fill_zero rfl, fun k c h => (hlab k c h).elim,
      fun _ _ h => absurd h (Option.some_ne_none _).symm⟩
  · exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  · exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  · exact Subtype.ext (hinj 0 _ _ (congrArg Subtype.val h))
  · exact Subtype.ext (hinj 1 _ _ (congrArg Subtype.val h))
  · exact hne z w (congrArg Subtype.val h)
  · exact continuous_subtype_val.subtype_mk _
  · exact Subtype.ext (congrArg (fun x : (D.fill E F).region => (x : ℂ)) h)
  · rintro (z | z) -
    · exact (Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1
        (preservesAt_of_affine (D.radius_pos 0) (j := D.fstMap E F) (fun _ => rfl) z)
    · exact (Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1
        (preservesAt_of_affine (D.radius_pos 1) (j := D.sndMap E F) (fun _ => rfl) z)
  · intro z _
    exact preservesAt_of_affine one_pos (a := 0) (j := D.baseMap E F)
      (fun w => by rw [Complex.ofReal_one, one_mul, zero_add]; rfl) z
  · intro i
    refine Eq.trans ?_
      (map_piece_unionList (S₁ := E.surface L) (S₂ := F.surface L) _ _ _ _ i).symm
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact Prod.ext (circle_fill_left i) rfl
    | right i =>
      rw [Fin.append_right]
      exact Prod.ext (circle_fill_right i) rfl

end ComplementaryLemmas.DiscHoles

end
