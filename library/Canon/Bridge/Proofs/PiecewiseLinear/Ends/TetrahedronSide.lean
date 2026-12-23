import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Absorb
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CapComplex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DiscSphere
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Projective
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SideCells
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexCell
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexChart
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SphereSide
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere

/-!
# A side of a disc level in a tetrahedron

When a level meets a tetrahedron in a disc with rim in the boundary, dividing the boundary into two
discs, each side is a ball.  For the capped tetrahedron is a sphere, the values extend to the apex
with the level continued by a copy of one of the boundary discs, and the side of the apex less the
cone at the apex is the side in the tetrahedron.

* `Canon.Ends.exists_complex_plSphere`: the surface of a cube as a complex.
* `Canon.Ends.isPLCell_nonposSet_tetrahedron`: the ball.
-/

noncomputable section

open Set Topology Geometry

namespace Canon.Ends

/-- The surface of a cube is the space of a finite complex. -/
theorem exists_complex_plSphere (n : ℕ) :
    ∃ Q : SimplicialComplex ℝ (Fin (n + 1) → ℝ), Q.faces.Finite ∧ Q.space = plSphere n := by
  classical
  let coord : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ := fun i b ↦
    ContinuousAffineMap.const ℝ _ 1 -
      (b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).toContinuousAffineMap
  let L : Finset ((Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ) :=
    (Finset.univ ×ˢ ({1, -1} : Finset ℝ)).image fun p ↦ coord p.1 p.2
  have hval : ∀ i b y, coord i b y = 1 - b * y i := fun i b y ↦ by simp [coord]
  have hmem : ∀ i b, b = (1 : ℝ) ∨ b = -1 → coord i b ∈ L := fun i b hb ↦
    Finset.mem_image.2 ⟨(i, b), Finset.mem_product.2 ⟨Finset.mem_univ i, by simpa using hb⟩, rfl⟩
  have hclosed : IsSignClosed L (plSphere n) := by
    intro y hy z hz
    have hle : ∀ i b, b = (1 : ℝ) ∨ b = -1 → (0 ≤ coord i b z) ∧
        (coord i b y = 0 → coord i b z = 0) := fun i b hb ↦ by
      have hy0 : 0 ≤ coord i b y := by
        rw [hval]
        have := abs_le.1 (hy.1 i)
        rcases hb with rfl | rfl <;> linarith
      rcases hz ⟨_, hmem i b hb⟩ with h | h <;> simp only [signVector] at h
      · rw [sign_eq_zero_iff] at h
        exact ⟨h.ge, fun _ ↦ h⟩
      · refine ⟨?_, fun h0 ↦ ?_⟩
        · rcases hy0.eq_or_lt with h0 | h0
          · rw [← h0, sign_zero, sign_eq_zero_iff] at h
            exact h.ge
          · rw [sign_pos h0, sign_eq_one_iff] at h
            exact h.le
        · rw [h0, sign_zero, sign_eq_zero_iff] at h
          exact h
    refine ⟨fun i ↦ abs_le.2 ?_, ?_⟩
    · have h1 := (hle i 1 (.inl rfl)).1
      have h2 := (hle i (-1) (.inr rfl)).1
      rw [hval] at h1 h2
      constructor <;> linarith
    · obtain ⟨i, hi⟩ := hy.2
      rcases eq_or_eq_neg_of_abs_eq hi with h | h
      · have := (hle i 1 (.inl rfl)).2 (by rw [hval, h]; ring)
        rw [hval] at this
        exact ⟨i, by rw [show z i = 1 by linarith, abs_one]⟩
      · have := (hle i (-1) (.inr rfl)).2 (by rw [hval, h]; ring)
        rw [hval] at this
        exact ⟨i, by rw [show z i = -1 by linarith, abs_neg, abs_one]⟩
  exact ⟨_, finite_faces_signComplex L (plSphere n),
    hclosed.space_signComplex (isCompact_plSphere n).isBounded⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {P : E → ℝ} {q : Finset E} {R : Set E}

omit [FiniteDimensional ℝ E] in
/-- Height zero keeps the boundary of a three-dimensional set. -/
theorem flatten_mem_plBoundary {X : Set E} {x : E} (hx : x ∈ plBoundary 3 X) :
    flatten x ∈ plBoundary 3 (flatten '' X) := by
  obtain ⟨hxX, U, T, hT, hxU, h0⟩ := hx
  let p : E × ℝ →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  obtain ⟨U', hU', hU'eq⟩ := hT.transfer (X := flatten '' X) (g := p) (h := flatten)
    (W := univ) (W' := univ) isOpen_univ isOpen_univ
    (by rw [inter_univ]; exact isPiecewiseAffineOn_continuousAffineMap p _)
    (by rw [inter_univ]; exact flatten.continuous.continuousOn)
    (by rw [inter_univ, inter_univ]; rintro _ ⟨y, hy, rfl⟩; exact hy)
    (by rw [inter_univ, inter_univ]; exact mapsTo_image _ _)
    (by rw [inter_univ]; rintro _ ⟨y, hy, rfl⟩; rfl)
    (by rw [inter_univ]; intro y hy; rfl)
  exact ⟨mem_image_of_mem _ hxX, U', _, hU',
    (hU'eq.symm.subset ⟨⟨mem_image_of_mem _ hxX, trivial⟩, hxU⟩).2, h0⟩

/-- **A side of a disc level in a tetrahedron is a ball.** -/
theorem isPLCell_nonposSet_tetrahedron (hK : K.faces.Finite)
    (hq : AffineIndependent ℝ ((↑) : q → E)) (hc : q.card = 4)
    (hs : K.space = convexHull ℝ (q : Set E)) (hP : ∀ s ∈ K.faces, ∀ w ∈ s, P w ≠ 0)
    (hD : IsPLCell 1 (levelSet K P) R) (hR : levelSet K P ∩ plBoundary 3 K.space ⊆ R)
    (hZ : IsPLCell 1 (nonposSet K P ∩ plBoundary 3 K.space) R)
    (hZ' : IsPLCell 1 (nonnegSet K P ∩ plBoundary 3 K.space) R) :
    IsPLCell 2 (nonposSet K P) (levelSet K P ∪ (nonposSet K P ∩ plBoundary 3 K.space)) := by
  classical
  set S := plBoundary 3 K.space
  set f := vertexMap K P
  set W := nonposSet K P
  set D := levelSet K P
  set Z := nonposSet K P ∩ S
  set Z' := nonnegSet K P ∩ S
  set o : E × ℝ := ((0 : E), (1 : ℝ)) with ho
  have hX : IsPLManifoldSet 3 K.space := hs ▸ isPLManifoldSet_convexHull hq hc
  have hRS : ∀ r ∈ R, r ∈ D ∧ r ∈ Z ∧ r ∈ Z' := fun r hr ↦
    ⟨hD.subset hr, hZ.subset hr, hZ'.subset hr⟩
  -- the tetrahedron is a cell and its cap a sphere
  obtain ⟨S', hΔ, -⟩ := exists_isPLCell_convexHull hq hc
  rw [← hs] at hΔ
  obtain rfl : S' = S := hΔ.plBoundary_eq.symm
  obtain ⟨j, -, hj, -, -, hjs, -⟩ := hΔ.exists_chart
  obtain ⟨Q, hQ, hQs, hcap, hvert, hQval⟩ := exists_capComplex hK (isCellUnion_plBoundary hK hX)
  set G := capValues P (-1)
  obtain ⟨hbase, hcone⟩ := hQval P (-1)
  have hG : ∀ w ∈ Q.faces, ∀ p ∈ w, G p ≠ 0 := fun w hw p hp ↦ by
    rcases hvert w hw p hp with rfl | ⟨s, hsK, a, ha, rfl⟩
    · simp [G, capValues_apex]
    · simpa [G, capValues_flatten] using hP s hsK a ha
  obtain ⟨eQ⟩ := nonempty_homeomorph_capped (X := K.space) (L := S) (f := j)
    (plBall_eq_closedBall 3 ▸ hj.isPiecewiseAffineOn.1) (plBall_eq_closedBall 3 ▸ hj.bijOn)
    (plSphere_eq_sphere 2 ▸ hjs.bijOn.image_eq) hjs
  obtain ⟨M₀, hM₀, hM₀s⟩ := exists_complex_plSphere 3
  obtain ⟨φ, hφ⟩ := exists_bijOn_of_homeomorph_sphere hM₀ hQ
    ((Homeomorph.setCongr hM₀s).trans (plSphereHomeomorph 3))
    ((Homeomorph.setCongr hQs).trans eQ)
  rw [hM₀s] at hφ
  -- the height at which the extended level stands over a boundary point
  let η : E → ℝ := fun y ↦ max (f y) 0 / (1 + max (f y) 0)
  have hη : ∀ y, η y ∈ Ico (0 : ℝ) 1 := fun y ↦ by
    have := le_max_right (f y) 0
    exact ⟨div_nonneg this (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hη0 : ∀ y, f y ≤ 0 → η y = 0 := fun y hy ↦ by simp [η, max_eq_right hy]
  have hηf : ∀ y, 0 ≤ f y → (1 - η y) * f y + η y * -1 = 0 := fun y hy ↦ by
    simp only [η, max_eq_left hy]
    field_simp
    ring
  let lift : E → E × ℝ := fun y ↦ ((1 - η y) • y, η y)
  have hlift0 : ∀ y, f y ≤ 0 → lift y = flatten y := fun y hy ↦ by
    simp [lift, hη0 y hy, flatten_apply]
  set C := levelSet Q G ∩ capCone S
  have hC : C = lift '' Z' := by
    ext p
    constructor
    · rintro ⟨⟨-, h0⟩, hp⟩
      obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hp
      rw [hcone y hy h hh] at h0
      have hlt : h < 1 := lt_of_le_of_ne hh.2 fun h1 ↦ by
        rw [h1] at h0
        norm_num at h0
      have hfy : 0 ≤ f y := by
        by_contra! hneg
        nlinarith [hh.1, mul_neg_of_pos_of_neg (sub_pos.2 hlt) hneg]
      refine ⟨y, ⟨⟨hy.1, hfy⟩, hy⟩, ?_⟩
      have he : η y = h := by
        simp only [η, max_eq_left hfy]
        rw [div_eq_iff (by linarith)]
        change (1 - h) * f y + h * -1 = 0 at h0
        linarith
      simp [lift, he]
    · rintro ⟨y, ⟨⟨hyK, hfy⟩, hy⟩, rfl⟩
      have hp : lift y ∈ capCone S :=
        mem_capCone_iff.2 ⟨η y, Ico_subset_Icc_self (hη y), y, hy, rfl⟩
      exact ⟨⟨hQs.symm.subset (.inr hp),
        (hcone y hy _ (Ico_subset_Icc_self (hη y))).trans (hηf y hfy)⟩, hp⟩
  -- the copy of the boundary disc
  obtain ⟨Q', hQ', hsub, -, -, hlev⟩ := exists_subdivision_sides hQ G
  have hCcell : IsCellUnion Q' C := hlev.inter (hcap.of_isSubdivision hsub)
  obtain ⟨M, hM, hMs, -⟩ := exists_subcomplex_space hQ' hCcell.subset hCcell.convexHull_subset
  let π : E × ℝ → E := fun p ↦ (1 - p.2)⁻¹ • p.1
  have hπ : ∀ y, π (lift y) = y := fun y ↦ by
    simp [π, lift, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (hη y).2.ne')]
  have hMmem : ∀ p ∈ M.space, ∃ y ∈ Z', p = lift y := fun p hp ↦ by
    obtain ⟨y, hy, rfl⟩ := hC.subset (hMs ▸ hp)
    exact ⟨y, hy, rfl⟩
  have hproj := isPiecewiseAffineBijOn_projective hM (q := π)
    (ContinuousAffineMap.const ℝ (E × ℝ) 1 -
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
    (fun p hp ↦ by
      obtain ⟨y, -, rfl⟩ := hMmem p hp
      simpa [lift] using (hη y).2)
    (fun p _ ↦ by simp [π])
    (fun p hp p' hp' he ↦ by
      obtain ⟨y, -, rfl⟩ := hMmem p hp
      obtain ⟨y', -, rfl⟩ := hMmem p' hp'
      rw [hπ, hπ] at he
      rw [he])
  have himg : π '' M.space = Z' := by
    rw [hMs, hC, image_image]
    simp [hπ]
  rw [himg] at hproj
  obtain ⟨g, hg, hinv⟩ := exists_symm_space hM hproj
  have hCR : IsPLCell 1 C (flatten '' R) := by
    have h1 := hZ'.image hg
    rw [hMs] at h1
    convert h1 using 1
    refine image_congr fun r hr ↦ ?_
    obtain ⟨hrD, -, hrZ'⟩ := hRS r hr
    have hmem : flatten r ∈ M.space := hMs ▸ hC.symm.subset ⟨r, hrZ', hlift0 r hrD.2.le⟩
    have hval : vertexMap M π (flatten r) = r := by
      obtain ⟨s, hsM, hrs⟩ := exists_face_mem_openFace M hmem
      obtain ⟨-, -, hsum, heq⟩ := bary_spec hsM (openFace_subset_convexHull s hrs)
      have hz : ∀ w ∈ s, w.2 = 0 := by
        have h2 := congrArg Prod.snd heq
        rw [Prod.snd_sum] at h2
        simp only [Prod.smul_snd, smul_eq_mul, flatten_apply] at h2
        intro w hw
        have hnn : ∀ u ∈ s, 0 ≤ bary M u (flatten r) * u.2 := fun u hu ↦ by
          obtain ⟨y, -, rfl⟩ := hMmem u (M.convexHull_subset_space hsM (subset_convexHull ℝ _ hu))
          exact mul_nonneg ((bary_pos_iff hsM hrs _).2 hu).le (hη y).1
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h2 w hw)).resolve_left
          ((bary_pos_iff hsM hrs w).2 hw).ne'
      rw [vertexMap_eq_sum hsM (openFace_subset_convexHull s hrs)]
      have h1 := congrArg Prod.fst heq
      rw [Prod.fst_sum] at h1
      refine Eq.trans (Finset.sum_congr rfl fun w hw ↦ ?_) h1
      simp [π, hz w hw]
    conv_rhs => rw [← hval]
    exact (hinv.1 hmem).symm
  -- the extended level
  have hflat : ∀ {A B : Set E}, IsPLCell 1 A B → IsPLCell 1 (flatten '' A) (flatten '' B) :=
    fun hA ↦ hA.image (.of_affine _ flatten_injective.injOn.bijOn_image)
  have hmeetC : ∀ {A : Set E}, A ⊆ K.space → ∀ p ∈ flatten '' A, p ∈ C →
      ∃ y ∈ A, p = flatten y ∧ f y = 0 ∧ y ∈ S := by
    rintro A hA _ ⟨y, hy, rfl⟩ hp
    obtain ⟨z, ⟨hz, hzS⟩, he⟩ := hC.subset hp
    have h0 : η z = 0 := congrArg Prod.snd he
    obtain rfl : z = y := by simpa [lift, h0, flatten_apply] using congrArg Prod.fst he
    refine ⟨z, hy, rfl, le_antisymm ?_ hz.2, hzS⟩
    have := hηf z hz.2
    rw [h0] at this
    linarith
  obtain ⟨ψ, hψ⟩ := exists_bijOn_plSphere_two (hflat hD) hCR fun p hp ↦ by
    obtain ⟨y, hy, rfl, h0, hyS⟩ := hmeetC (A := D) (fun _ h ↦ h.1) p hp.1 hp.2
    exact mem_image_of_mem _ (hR ⟨hy, hyS⟩)
  have hlevQ : levelSet Q G = flatten '' D ∪ C := by
    ext p
    constructor
    · rintro ⟨hp, h0⟩
      rcases hQs.subset hp with ⟨y, hy, rfl⟩ | hpc
      · exact .inl ⟨y, ⟨hy, (hbase y hy).symm.trans h0⟩, rfl⟩
      · exact .inr ⟨⟨hp, h0⟩, hpc⟩
    · rintro (⟨y, hy, rfl⟩ | hp)
      · exact ⟨hQs.symm.subset (.inl (mem_image_of_mem _ hy.1)), (hbase y hy.1).trans hy.2⟩
      · exact hp.1
  obtain ⟨hnL, hnX⟩ : levelSet Q (fun p ↦ -G p) = levelSet Q G ∧
      nonnegSet Q (fun p ↦ -G p) = nonposSet Q G := by
    constructor <;> ext p <;> simp [levelSet, nonnegSet, nonposSet, vertexMap_neg]
  have hball := isPLCell_nonnegSet_of_plSphere (P := fun p ↦ -G p) hQ
    (fun w hw p hp ↦ neg_ne_zero.2 (hG w hw p hp)) hφ (by rw [hnL, hlevQ]; exact hψ)
  rw [hnX, hnL, hlevQ] at hball
  -- the cone at the apex
  set B₀ := flatten '' Z ∪ C
  have hB₀ : B₀ = lift '' S := by
    refine subset_antisymm (union_subset ?_ (hC.subset.trans (image_mono inter_subset_right))) ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy.2, hlift0 y hy.1.2⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases le_total (f y) 0 with h | h
      · exact .inl ⟨y, ⟨⟨hy.1, h⟩, hy⟩, (hlift0 y h).symm⟩
      · exact .inr (hC.symm.subset ⟨y, ⟨⟨hy.1, h⟩, hy⟩, rfl⟩)
  obtain ⟨ψ₂, hψ₂⟩ := exists_bijOn_plSphere_two (hflat hZ) hCR fun p hp ↦ by
    obtain ⟨y, hy, rfl, h0, hyS⟩ := hmeetC (A := Z) (fun _ h ↦ h.1.1) p hp.1 hp.2
    exact mem_image_of_mem _ (hR ⟨⟨hy.1.1, h0⟩, hyS⟩)
  have hray : ∀ y s, o + s • (lift y - o) = ((s * (1 - η y)) • y, 1 - s * (1 - η y)) := fun y s ↦ by
    ext <;> simp [o, lift, smul_smul]
    ring
  have hH : IsPLCell 2 (coneOver o B₀) B₀ := by
    refine isPLCell_coneOver hψ₂ o fun p hp p' hp' s hs' t ht he ↦ ?_
    obtain ⟨y, -, rfl⟩ := hB₀.subset hp
    obtain ⟨y', -, rfl⟩ := hB₀.subset hp'
    rw [hray, hray, Prod.mk.injEq, sub_right_inj] at he
    obtain ⟨he1, he2⟩ := he
    rw [← he2] at he1
    obtain rfl := smul_right_injective E
      (mul_pos hs'.1 (sub_pos.2 (hη y).2)).ne' he1
    exact ⟨rfl, mul_right_cancel₀ (sub_ne_zero.2 (hη y).2.ne') he2⟩
  have hnonpos : nonposSet Q G = flatten '' W ∪ coneOver o B₀ := by
    ext p
    constructor
    · rintro ⟨hp, h0⟩
      rcases hQs.subset hp with ⟨y, hy, rfl⟩ | hpc
      · exact .inl ⟨y, ⟨hy, (hbase y hy).symm.trans_le h0⟩, rfl⟩
      obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hpc
      rw [hcone y hy h hh] at h0
      change (1 - h) * f y + h * -1 ≤ 0 at h0
      have hle : η y ≤ h := by
        rcases le_total (f y) 0 with hf | hf
        · rw [hη0 y hf]; exact hh.1
        · simp only [η, max_eq_left hf]
          rw [div_le_iff₀ (by linarith)]
          linarith
      have h1 : 0 < 1 - η y := sub_pos.2 (hη y).2
      refine .inr ⟨(lift y, (1 - h) / (1 - η y)), ⟨hB₀.symm.subset (mem_image_of_mem _ hy),
        div_nonneg (by linarith [hh.2]) h1.le, (div_le_one h1).2 (by linarith)⟩, ?_⟩
      show o + ((1 - h) / (1 - η y)) • (lift y - o) = _
      rw [hray, div_mul_cancel₀ _ h1.ne', sub_sub_cancel]
    · rintro (⟨y, hy, rfl⟩ | ⟨⟨p', s⟩, ⟨hp', hs'⟩, rfl⟩)
      · exact ⟨hQs.symm.subset (.inl (mem_image_of_mem _ hy.1)), (hbase y hy.1).trans_le hy.2⟩
      obtain ⟨y, hy, rfl⟩ := hB₀.subset hp'
      show o + s • (lift y - o) ∈ nonposSet Q G
      have h1 : 0 < 1 - η y := sub_pos.2 (hη y).2
      have hm : s * (1 - η y) ≤ 1 - η y := mul_le_of_le_one_left h1.le hs'.2
      have hm0 : 0 ≤ s * (1 - η y) := mul_nonneg hs'.1 h1.le
      have hh : 1 - s * (1 - η y) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(hη y).1], by linarith⟩
      have hval := hcone y hy _ hh
      rw [sub_sub_cancel] at hval
      rw [hray]
      refine ⟨hQs.symm.subset (.inr (mem_capCone_iff.2 ⟨_, hh, y, hy, by rw [sub_sub_cancel]⟩)), ?_⟩
      rw [hval]
      change s * (1 - η y) * f y + (1 - s * (1 - η y)) * -1 ≤ 0
      rcases le_total (f y) 0 with hf | hf
      · nlinarith [hh.1, mul_nonpos_iff.2 (.inl ⟨hm0, hf⟩)]
      · nlinarith [hηf y hf, mul_le_mul_of_nonneg_right hm hf]
  rw [hnonpos] at hball
  -- taking the cone away
  have hneg := isPLManifoldSet_superlevel (n := 3) (P := fun w ↦ -P w) (c := 0) hK
    (fun s hs' w hw ↦ neg_ne_zero.2 (hP s hs' w hw)) fun x hx _ ↦ hX x hx
  obtain ⟨Kw, hKw, hKws, -⟩ :=
    exists_triangulation_superlevel hK (fun w ↦ -P w) 0 (S := ∅) finite_empty
  have hWeq : {y ∈ K.space | (0 : ℝ) ≤ vertexMap K (fun w ↦ -P w) y} = W := by
    ext y
    simp [W, nonposSet, vertexMap_neg]
  rw [hWeq] at hKws hneg
  obtain ⟨Kf, hKf, hKfs⟩ := exists_complex_image hKw flatten
  rw [hKws] at hKfs
  have hbd : ∀ y ∈ D ∪ Z, flatten y ∈ plBoundary 3 Kf.space := fun y hy ↦ by
    rw [hKfs]
    refine flatten_mem_plBoundary ?_
    rw [hneg.2]
    rcases hy with hy | ⟨hy, hyS⟩
    · exact .inl ⟨hy.1, by rw [vertexMap_neg, hy.2, neg_zero]⟩
    · exact .inr ⟨hyS, show (0 : ℝ) ≤ _ by rw [vertexMap_neg]; linarith [hy.2]⟩
  have hinter : flatten '' Z ∩ C = flatten '' R := by
    refine subset_antisymm (fun p hp ↦ ?_) ?_
    · obtain ⟨y, hy, rfl, h0, hyS⟩ := hmeetC (A := Z) (fun _ h ↦ h.1.1) p hp.1 hp.2
      exact mem_image_of_mem _ (hR ⟨⟨hy.1.1, h0⟩, hyS⟩)
    · exact subset_inter (image_mono hZ.subset) hCR.subset
  have hWH : Kf.space ∩ coneOver o B₀ = flatten '' Z := by
    rw [hKfs]
    refine subset_antisymm ?_ (subset_inter (image_mono fun y hy ↦ hy.1)
      (subset_union_left.trans hH.subset))
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨p', s⟩, ⟨hp', hs'⟩, he⟩
    obtain ⟨z, hz, rfl⟩ := hB₀.subset hp'
    change o + s • (lift z - o) = flatten y at he
    rw [hray, flatten_apply, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    rw [show s * (1 - η z) = 1 by linarith, one_smul] at he1
    exact ⟨y, ⟨hy, he1 ▸ hz⟩, rfl⟩
  have hBA : flatten '' (D ∪ Z) \ flatten '' Z ∪ C = flatten '' D ∪ C := by
    rw [image_union, union_sdiff_right]
    refine subset_antisymm (union_subset_union_left _ sdiff_subset) (union_subset ?_ subset_union_right)
    intro p hp
    by_cases hpZ : p ∈ flatten '' Z
    · obtain ⟨y, hy, rfl⟩ := hp
      obtain ⟨y', hy', he⟩ := hpZ
      obtain rfl := flatten_injective he
      exact .inr (hCR.subset (mem_image_of_mem _ (hR ⟨hy, hy'.2⟩)))
    · exact .inl ⟨hp, hpZ⟩
  have hres : IsPLCell 2 Kf.space (flatten '' (D ∪ Z)) :=
    IsPLCell.of_union_absorb (A' := C) (R := flatten '' R) hKf hH (hflat hZ) hCR hinter hWH
      (image_subset_iff.2 hbd) (image_mono subset_union_right)
      (by rw [hBA, hKfs]; exact hball)
  rw [hKfs] at hres
  have hback : IsPiecewiseAffineBijOn (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
      (flatten '' W) W := by
    refine .of_affine _ ⟨?_, ?_, fun y hy ↦ ⟨_, mem_image_of_mem _ hy, rfl⟩⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hy
    · rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ he
      exact congrArg flatten he
  have := hres.image hback
  rwa [show (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap '' (flatten '' (D ∪ Z)) =
    D ∪ Z by rw [image_image]; exact image_id' _] at this

end Canon.Ends
