/-
Caps over cells, and bijections extended over cells attached to a set.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.ArcCell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CapComplex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Tent
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CellFamily

/-!
# Caps over cells

The cap over a cell is a cell, its boundary the cell at height zero with the cap over the rim.  A
bijection extends over finitely many cells attached to a closed set when the boundaries
correspond.

## Main results

* `Canon.Ends.exists_capMap`: a bijection extends linearly to the caps.
* `Canon.Ends.IsPLCell.capCone`: the cap over a cell.
* `Canon.Ends.exists_extend_cells`: the extension over attached cells.
-/

noncomputable section

open Set Topology

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} {S T : Set E}

/-- The apex lies on every cap. -/
theorem apex_mem_capCone (hS : S.Nonempty) : ((0 : E), (1 : ℝ)) ∈ capCone S := by
  obtain ⟨y, hy⟩ := hS
  exact mem_capCone_iff.2 ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp⟩

/-- A set at height zero lies in its cap. -/
theorem image_flatten_subset_capCone : flatten '' S ⊆ capCone S := by
  rintro _ ⟨y, hy, rfl⟩
  exact mem_capCone_iff.2 ⟨0, ⟨le_rfl, zero_le_one⟩, y, hy, by simp [flatten_apply]⟩

/-- Caps are monotone. -/
theorem capCone_mono (h : S ⊆ T) : capCone S ⊆ capCone T :=
  image_mono (prod_mono (image_mono h) subset_rfl)

/-- Below the apex two caps meet over the common part of their bases. -/
theorem capCone_inter_subset :
    capCone S ∩ capCone T ⊆ insert ((0 : E), (1 : ℝ)) (capCone (S ∩ T)) := by
  rintro p ⟨hp, hq⟩
  obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hp
  obtain ⟨h', -, z, hz, he⟩ := mem_capCone_iff.1 hq
  obtain rfl : h = h' := congrArg Prod.snd he
  rcases hh.2.eq_or_lt with rfl | hlt
  · exact .inl (by simp)
  obtain rfl : y = z :=
    smul_right_injective E (sub_ne_zero.2 hlt.ne') (congrArg Prod.fst he)
  exact .inr (mem_capCone_iff.2 ⟨h, hh, y, ⟨hy, hz⟩, rfl⟩)

/-- The cap over a union is the union of the caps. -/
theorem capCone_biUnion {ι : Type*} (s : Set ι) (U : ι → Set E) :
    capCone (⋃ i ∈ s, U i) = ⋃ i ∈ s, capCone (U i) := by
  ext p
  simp only [mem_capCone_iff, mem_iUnion₂, exists_prop]
  exact ⟨fun ⟨h, hh, y, ⟨i, hi, hy⟩, he⟩ ↦ ⟨i, hi, h, hh, y, hy, he⟩,
    fun ⟨i, hi, h, hh, y, hy, he⟩ ↦ ⟨h, hh, y, ⟨i, hi, hy⟩, he⟩⟩

/-- The cap over one point is a segment. -/
theorem capCone_singleton (c : E) :
    capCone ({c} : Set E) = segment ℝ ((0 : E), (1 : ℝ)) (flatten c) := by
  rw [segment_eq_image', capCone, coneOver, image_singleton, singleton_prod, image_image]

/-- A cap meets height zero in its base. -/
theorem capCone_inter_flatten : capCone S ∩ flatten '' T = flatten '' (S ∩ T) := by
  refine Subset.antisymm ?_ fun p ⟨y, hy, he⟩ ↦
    ⟨image_flatten_subset_capCone ⟨y, hy.1, he⟩, y, hy.2, he⟩
  rintro _ ⟨hp, y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := mem_image_of_mem_capCone hp rfl
  obtain rfl : z = y := flatten_injective he
  exact ⟨z, ⟨hz, hy⟩, rfl⟩

/-- A cap is a cone cell over its base. -/
theorem isConeCell_capCone (hS : S.Nonempty) :
    GluingSpines.IsConeCell ((0 : E), (1 : ℝ)) (flatten '' S) (capCone S) :=
  ⟨(insert_eq_of_mem (apex_mem_capCone hS)).symm, ⟨{ContinuousAffineMap.const ℝ (E × ℝ) 1 -
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap}, finite_singleton _, fun y hy ↦ by
      obtain ⟨z, -, rfl⟩ := hy
      exact ⟨_, rfl, by simp, by simp [flatten_apply]⟩⟩,
    fun _ hy _ hz _ hs _ _ he ↦ capCone_ray_unique hy hz hs he⟩

/-- A bijection of compact sets extends to their caps, linearly along the segments. -/
theorem exists_capMap {S' : Set F} (hS : IsCompact S) (hne : S.Nonempty) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ S S') :
    ∃ Φ : E × ℝ → F × ℝ, IsPiecewiseAffineBijOn Φ (capCone S) (capCone S') ∧
      (∀ y ∈ S, Φ (flatten y) = flatten (φ y)) ∧
      ∀ T ⊆ S, Φ '' capCone T = capCone (φ '' T) := by
  have hbase : IsPiecewiseAffineBijOn (fun p : E × ℝ ↦ flatten (φ p.1)) (flatten '' S)
      (flatten '' S') := by
    have h1 : IsPiecewiseAffineBijOn
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap (flatten '' S) S :=
      .of_affine _ ⟨by rintro _ ⟨y, hy, rfl⟩; exact hy,
        by rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ h; exact congrArg flatten h,
        fun y hy ↦ ⟨flatten y, mem_image_of_mem _ hy, rfl⟩⟩
    exact ((IsPiecewiseAffineBijOn.of_affine flatten flatten_injective.injOn.bijOn_image).comp
      hφ).comp h1
  obtain ⟨Φ, hΦ, hΦB, -, hlin⟩ := (isConeCell_capCone hne).exists_extend
    (isConeCell_capCone (hφ.bijOn.image_eq ▸ hne.image φ)) (hS.image flatten.continuous) hbase
  refine ⟨Φ, hΦ, fun y hy ↦ hΦB (mem_image_of_mem _ hy), fun T hT ↦ ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩, rfl⟩
    simp only
    rw [hlin _ (mem_image_of_mem _ (hT hy)) t ht]
    exact add_smul_mem_coneOver (mem_image_of_mem _ (mem_image_of_mem φ hy)) ht
  · rintro _ ⟨⟨_, t⟩, ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, ht⟩, rfl⟩
    refine ⟨_, add_smul_mem_coneOver (mem_image_of_mem flatten hy) ht, ?_⟩
    rw [hlin _ (mem_image_of_mem _ (hT hy)) t ht]
    rfl

/-- The cap over the cube is a cell. -/
theorem isPLCell_capCone_plBall (n : ℕ) :
    IsPLCell (n + 1) (capCone (plBall (n + 1)))
      (flatten '' plBall (n + 1) ∪ capCone (plSphere n)) := by
  have hid : IsPiecewiseAffineBijOn (ContinuousAffineMap.id ℝ (Fin (n + 1) → ℝ)) (plSphere n)
      (plSphere n) := .of_affine _ (bijOn_id _)
  have hball : IsPLCell n (flatten '' plBall (n + 1)) (flatten '' plSphere n) :=
    ⟨flatten, .of_affine _ flatten_injective.injOn.bijOn_image, rfl⟩
  obtain ⟨ψ, hψ⟩ := hball.exists_bijOn_plSphere_union (isPLCell_capCone hid)
    (by rintro _ ⟨⟨y, -, rfl⟩, hp⟩; exact mem_image_of_mem_capCone hp rfl)
  obtain ⟨hb, hbody, hbd⟩ := isBody_tent (d := n + 1) one_pos
  have hcap : capCone (plBall (n + 1)) = body (tentFunctionals (n + 1) 1) := by
    rw [hbody]
    ext ⟨u, h⟩
    rw [mem_capCone_iff, mem_ofPred_eq, one_mul]
    constructor
    · rintro ⟨k, hk, y, hy, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hy
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hk.2)]
      exact ⟨hk.1, by nlinarith [hk.2]⟩
    · rintro ⟨h0 : 0 ≤ h, h1 : h ≤ 1 - ‖u‖⟩
      refine ⟨h, ⟨h0, by linarith [norm_nonneg u]⟩, ?_⟩
      rcases (show h ≤ 1 by linarith [norm_nonneg u]).eq_or_lt with rfl | hlt
      · exact ⟨0, by simp [plBall],
          Prod.ext (by rw [smul_zero]; exact norm_le_zero_iff.1 (by linarith)) rfl⟩
      · refine ⟨(1 - h)⁻¹ • u, ?_, by simp [smul_smul, mul_inv_cancel₀ (sub_pos.2 hlt).ne']⟩
        rw [plBall_eq_closedBall, mem_closedBall_zero_iff, norm_smul, norm_inv,
          Real.norm_of_nonneg (sub_pos.2 hlt).le, inv_mul_le_iff₀ (sub_pos.2 hlt), mul_one]
        linarith
  have hrim : flatten '' plBall (n + 1) ∪ capCone (plSphere n) =
      bodyBoundary (tentFunctionals (n + 1) 1) := by
    have h2 : ∀ y ∈ plSphere n, ‖y‖ = 1 := fun y hy ↦
      mem_sphere_zero_iff_norm.1 (plSphere_eq_sphere n ▸ hy)
    rw [hbd]
    ext ⟨u, h⟩
    rw [mem_union, mem_ofPred_eq, one_mul]
    constructor
    · rintro (⟨y, hy, he⟩ | hp)
      · rw [flatten_apply] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hy
        exact ⟨le_rfl, show (0 : ℝ) ≤ 1 - ‖y‖ by linarith, .inl rfl⟩
      · obtain ⟨k, hk, y, hy, he⟩ := mem_capCone_iff.1 hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hn : 1 - ‖(1 - h) • y‖ = h := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hk.2), h2 y hy, mul_one, sub_sub_cancel]
        exact ⟨hk.1, hn.ge, .inr hn.symm⟩
    · rintro ⟨h0 : 0 ≤ h, h1 : h ≤ 1 - ‖u‖, (rfl : h = 0) | (he : h = 1 - ‖u‖)⟩
      · refine .inl ⟨u, ?_, rfl⟩
        rw [plBall_eq_closedBall, mem_closedBall_zero_iff]
        linarith
      · refine .inr (mem_capCone_iff.2 ⟨h, ⟨h0, by linarith [norm_nonneg u]⟩, ?_⟩)
        rcases eq_or_ne u 0 with rfl | hu
        · refine ⟨fun _ ↦ 1, ?_, by simp [he]⟩
          simp [plSphere, plBall]
        · refine ⟨‖u‖⁻¹ • u, plSphere_eq_sphere n ▸
            mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu), ?_⟩
          rw [he, sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hu)]
  rw [hrim] at hψ
  rw [hrim, hcap, ← hb.coneOver_boundary]
  exact isPLCell_coneOver hψ _ fun y hy z hz s hs t ht ↦ hb.ray_eq hy hz hs ht

/-- The cap over a cell is a cell, with the cell at height zero and the cap over its rim as
boundary. -/
theorem IsPLCell.capCone [FiniteDimensional ℝ E] {D R : Set E} (h : IsPLCell n D R) :
    IsPLCell (n + 1) (Ends.capCone D) (flatten '' D ∪ Ends.capCone R) := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨h0, -⟩ := zero_mem_plBall_sdiff n
  obtain ⟨Φ, hΦ, hΦb, hΦc⟩ := exists_capMap (isCompact_plBall _) ⟨0, h0⟩ hj
  have := (isPLCell_capCone_plBall n).image hΦ
  rwa [image_union, hΦc _ (plSphere_subset_plBall n), image_image,
    image_congr (g := fun y ↦ flatten (j y)) fun y hy ↦ hΦb y hy, ← image_image flatten j,
    hj.bijOn.image_eq] at this

/-- **A bijection extends over cells attached along their boundaries.** -/
theorem exists_extend_cells [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {ι : Type*} [Finite ι]
    {A : Set E} {A' : Set F} {g : E → F} (hA : IsClosed A) (hg : IsPiecewiseAffineBijOn g A A')
    {B R : ι → Set E} {B' R' : ι → Set F} (hB : ∀ i, IsPLCell n (B i) (R i))
    (hB' : ∀ i, IsPLCell n (B' i) (R' i)) (himg : ∀ i, g '' R i = R' i)
    (hBA : ∀ i, B i ∩ A = R i) (hBA' : ∀ i, B' i ∩ A' = R' i)
    (hBB : ∀ i j, i ≠ j → B i ∩ B j ⊆ A) (hBB' : ∀ i j, i ≠ j → B' i ∩ B' j ⊆ A') :
    ∃ G, IsPiecewiseAffineBijOn G (A ∪ ⋃ i, B i) (A' ∪ ⋃ i, B' i) ∧ EqOn G g A ∧
      ∀ i, G '' B i = B' i := by
  classical
  have hRA : ∀ i, R i ⊆ A := fun i x hx ↦ ((hBA i).superset hx).2
  have hext : ∀ i, ∃ f, IsPiecewiseAffineBijOn f (B i) (B' i) ∧ EqOn f g (R i) := fun i ↦ by
    have hφ : IsPiecewiseAffineBijOn g (R i) (R' i) :=
      ⟨hg.isPiecewiseAffineOn.mono (hRA i), himg i ▸ (hg.bijOn.injOn.mono (hRA i)).bijOn_image⟩
    obtain ⟨j, hj, hjR⟩ := hB i
    obtain ⟨j', hj', hjR'⟩ := hB' i
    obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff n
    obtain ⟨f, hf, hfg, -⟩ := IsPLCell.exists_extend ⟨j, hj, hjR⟩ ⟨j', hj', hjR'⟩ hφ
      (hj.bijOn.mapsTo h0) (fun h ↦ by
        obtain ⟨z, hz, he⟩ := hjR.superset h
        exact h0' (hj.bijOn.injOn (plSphere_subset_plBall n hz) h0 he ▸ hz))
      (hj'.bijOn.mapsTo h0) (fun h ↦ by
        obtain ⟨z, hz, he⟩ := hjR'.superset h
        exact h0' (hj'.bijOn.injOn (plSphere_subset_plBall n hz) h0 he ▸ hz))
    exact ⟨f, hf, hfg⟩
  choose f hf hfg using hext
  let G : E → F := fun x ↦ if hx : ∃ i, x ∈ B i \ A then f hx.choose x else g x
  have hGA : EqOn G g A := fun x hx ↦ dif_neg fun ⟨i, hi⟩ ↦ hi.2 hx
  have hGB : ∀ i, EqOn G (f i) (B i) := fun i x hx ↦ by
    by_cases hxA : x ∈ A
    · rw [hGA hxA, hfg i ((hBA i).subset ⟨hx, hxA⟩)]
    · have hex : ∃ i, x ∈ B i \ A := ⟨i, hx, hxA⟩
      obtain ⟨hc, hcA⟩ := hex.choose_spec
      obtain rfl : hex.choose = i := by_contra fun hne ↦ hcA (hBB _ _ hne ⟨hc, hx⟩)
      exact dif_pos hex
  have hout : ∀ i x, x ∈ B i → x ∉ A → G x ∈ B' i \ A' := fun i x hx hxA ↦ by
    rw [hGB i hx]
    refine ⟨(hf i).bijOn.mapsTo hx, fun h ↦ hxA ?_⟩
    obtain ⟨r, hr, he⟩ := (himg i).superset ((hBA' i).subset ⟨(hf i).bijOn.mapsTo hx, h⟩)
    obtain rfl : r = x := (hf i).bijOn.injOn ((hBA i).superset hr).1 hx ((hfg i hr).trans he)
    exact hRA i hr
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, hGA, fun i ↦ (hGB i).image_eq.trans (hf i).bijOn.image_eq⟩
  · refine isPiecewiseAffineOn_of_finite_cover (ι := Option ι) (s := fun o ↦ o.elim A B)
      (fun o ↦ o.rec hA fun i ↦ (hB i).isCompact.isClosed) ?_ fun o ↦ ?_
    · rintro x (hx | hx)
      exacts [mem_iUnion.2 ⟨none, hx⟩, (mem_iUnion.1 hx).elim fun i hi ↦ mem_iUnion.2 ⟨some i, hi⟩]
    · cases o with
      | none => exact (hg.isPiecewiseAffineOn.congr hGA).mono inter_subset_right
      | some i => exact ((hf i).isPiecewiseAffineOn.congr (hGB i)).mono inter_subset_right
  · rintro x (hx | hx)
    · exact .inl (hGA hx ▸ hg.bijOn.mapsTo hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨i, hGB i hi ▸ (hf i).bijOn.mapsTo hi⟩)
  · have hcase : ∀ x ∈ A ∪ ⋃ i, B i, x ∈ A ∨ ∃ i, x ∈ B i ∧ x ∉ A := by
      rintro x (hx | hx)
      · exact .inl hx
      · by_cases hxA : x ∈ A
        exacts [.inl hxA, (mem_iUnion.1 hx).elim fun i hi ↦ .inr ⟨i, hi, hxA⟩]
    intro x hx y hy he
    rcases hcase x hx with hxA | ⟨i, hi, hxA⟩ <;> rcases hcase y hy with hyA | ⟨k, hk, hyA⟩
    · exact hg.bijOn.injOn hxA hyA (by rwa [← hGA hxA, ← hGA hyA])
    · exact ((hout k y hk hyA).2 (he ▸ hGA hxA ▸ hg.bijOn.mapsTo hxA)).elim
    · exact ((hout i x hi hxA).2 (he.symm ▸ hGA hyA ▸ hg.bijOn.mapsTo hyA)).elim
    · have h1 := hout i x hi hxA
      have h2 := hout k y hk hyA
      rw [← he] at h2
      obtain rfl : i = k := by_contra fun hne ↦ h1.2 (hBB' i k hne ⟨h1.1, h2.1⟩)
      exact (hf i).bijOn.injOn hi hk (by rwa [← hGB i hi, ← hGB i hk])
  · rintro z (hz | hz)
    · obtain ⟨x, hx, rfl⟩ := hg.bijOn.surjOn hz
      exact ⟨x, .inl hx, hGA hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, rfl⟩ := (hf i).bijOn.surjOn hi
      exact ⟨x, .inr (mem_iUnion.2 ⟨i, hx⟩), hGB i hx⟩

end Canon.Ends
