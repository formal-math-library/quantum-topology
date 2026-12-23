/-
Spheres in the open star of an interior simplex bound balls.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Surgery
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo
import Canon.Lemmas.Manifold3.Transport

/-!
# Spheres in open stars

The open star of a simplex is shrunk towards the barycentre of the simplex by a homeomorphism of
the polyhedron which moves every point inside its tetrahedra.  So a compact part of the star is
moved into any neighbourhood of the barycentre, and a bicollared sphere of the star of a simplex
with a chart at its barycentre bounds a ball by Alexander's theorem in the chart.

## Main results

* `EquivariantSphere.exists_homeomorph_shrink`
* `EquivariantSphere.boundsBall_of_subset_star`
-/

open Set Metric Topology Manifold3

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {V : Type*} {T : Set (Finset V)} {F : Finset V}

/-- A homeomorphism of a Hausdorff space from a continuous bijection which moves no point off a
compact set. -/
def homeomorphOfEqOffCompact {X : Type*} [TopologicalSpace X] [T2Space X] (h : X → X)
    (hc : Continuous h) (hb : Function.Bijective h) {K : Set X} (hK : IsCompact K)
    (hid : ∀ x ∉ K, h x = x) : X ≃ₜ X :=
  (Equiv.ofBijective h hb).toHomeomorphOfContinuousClosed hc fun C hC => by
    have he : EqOn h id (closure Kᶜ) := EqOn.closure (fun x hx => hid x hx) hc continuous_id
    have himg : h '' C = h '' (C ∩ K) ∪ C ∩ closure Kᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
        · exact Or.inr (by rw [hid x hxK]; exact ⟨hx, subset_closure hxK⟩)
      · rintro y (⟨x, hx, rfl⟩ | ⟨hy, hy'⟩)
        · exact mem_image_of_mem h hx.1
        · exact ⟨y, hy, he hy'⟩
    show IsClosed (h '' C)
    rw [himg]
    exact ((hK.inter_left hC).image hc).isClosed.union (hC.inter isClosed_closure)

/-- On the polyhedron a radius lies between zero and one. -/
theorem radius_mem_Icc (hne : F.Nonempty) {s : Finset V} {w : V → ℝ} (hw : w ∈ cell s) :
    radius F w ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have h : ∑ v ∈ F, (1 - (F.card : ℝ) * w v) < 0 :=
      Finset.sum_neg (fun v hv => (le_radius hv).trans_lt hneg) hne
    have hle : ∑ v ∈ F, w v ≤ 1 := by
      calc ∑ v ∈ F, w v ≤ ∑ v ∈ F ∪ s, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => hw.2.1 v
        _ = ∑ v ∈ s, w v :=
            (Finset.sum_subset Finset.subset_union_right fun v _ hv => hw.1 v hv).symm
        _ = 1 := hw.2.2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
  · obtain ⟨v, -, he⟩ := exists_eq_radius (w := w) hne
    nlinarith [hw.2.1 v, Nat.cast_nonneg (α := ℝ) F.card]

/-- A point seen with a radius less than one lies in a simplex with the whole face. -/
theorem subset_of_radius_lt_one {s : Finset V} {w : V → ℝ} (hw : w ∈ cell s)
    (h : radius F w < 1) : F ⊆ s := fun v hv => by_contra fun hvs => by
  have := le_radius (w := w) hv
  rw [hw.1 v hvs, mul_zero, sub_zero] at this
  linarith

/-- A point of a simplex moved on its ray from the barycentre of a face stays in it as long as its
radius there is at most one. -/
theorem radial_mem_cell_of_subset (hne : F.Nonempty) {s : Finset V} {w : V → ℝ} (hw : w ∈ cell s)
    (hFs : F ⊆ s) {t : ℝ} (ht : 0 ≤ t) (ht' : t * radius F w ≤ 1) : radial F t w ∈ cell s := by
  have hn : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hc := cell_mono hFs (centre_mem_cell hne)
  refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
  · simp [radial, hw.1 v hv, centre_of_notMem (fun h => hv (hFs h))]
  · simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ F
    · rw [centre_of_mem hv]
      have h1 := mul_le_mul_of_nonneg_left (le_radius (w := w) hv) ht
      have h2 : 0 ≤ (F.card : ℝ) * (t * w v + (1 - t) * (F.card : ℝ)⁻¹) := by
        field_simp
        nlinarith
      exact (mul_nonneg_iff_of_pos_left hn).1 h2
    · simp [centre_of_notMem hv, mul_nonneg ht (hw.2.1 v)]
  · simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2.2, hc.2.2]
    ring

/-- **Shrinking a star**: a compact part of the open star of a simplex is moved into any
neighbourhood of its barycentre by a homeomorphism of the polyhedron. -/
theorem exists_homeomorph_shrink (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite) (hne : F.Nonempty)
    {b : polyhedron T} (hb : (b : V → ℝ) = centre F) {K : Set (polyhedron T)} (hK : IsCompact K)
    (hKF : ∀ x ∈ K, ∀ v ∈ F, 0 < (x : V → ℝ) v) {O : Set (polyhedron T)} (hO : O ∈ 𝓝 b) :
    ∃ h : polyhedron T ≃ₜ polyhedron T, h '' K ⊆ O := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Homeomorph.refl _, by simp⟩
  have hn : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  set ρ : polyhedron T → ℝ := fun x => radius F x with hρ
  have hρc : Continuous ρ := (continuous_radius F).comp continuous_subtype_val
  have hρI : ∀ x : polyhedron T, ρ x ∈ Icc (0 : ℝ) 1 := fun x => by
    obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 x.2
    exact radius_mem_Icc hne hs
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hρc.continuousOn
  have hlt : ρ x₀ < 1 := by
    obtain ⟨v, hv, he⟩ := exists_eq_radius (w := (x₀ : V → ℝ)) hne
    have := mul_pos hn (hKF x₀ hx₀ v hv)
    simp only [hρ]
    linarith
  -- points of the compact part are close to the barycentre after shrinking
  obtain ⟨O', hO', hsub⟩ := mem_nhds_subtype _ b O |>.1 hO
  obtain ⟨U, W, hUo, -, h0U, hKW, hUW⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    hK (IsOpen.preimage (f := fun q : ℝ × polyhedron T => radial F q.1 (q.2 : V → ℝ))
      (by unfold radial; fun_prop) (isOpen_interior (s := O'))) (by
      rintro ⟨t, x⟩ ⟨rfl : t = 0, -⟩
      rw [mem_preimage, show radial F 0 (x : V → ℝ) = centre F by simp [radial]]
      exact mem_interior_iff_mem_nhds.2 (hb ▸ hO'))
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hUo 0 (h0U rfl)
  set ε := min (η / 2) 1
  have hε : 0 < ε := lt_min (half_pos hη) one_pos
  -- the factor and the map
  set B := (1 - ρ x₀)⁻¹
  have hB : 0 < B := inv_pos.2 (sub_pos.2 hlt)
  let κ : ℝ → ℝ := fun r => max ε (1 - B * (1 - r))
  have hκc : Continuous κ := by fun_prop
  have hκp : ∀ r, 0 < κ r := fun r => hε.trans_le (le_max_left _ _)
  have hκ1 : ∀ r ≤ 1, κ r ≤ 1 := fun r hr =>
    max_le (min_le_right _ _) (by nlinarith [mul_nonneg hB.le (sub_nonneg.2 hr)])
  have hκone : κ 1 = 1 := by simp [κ, min_le_right (η / 2) 1, ε]
  have hmono : StrictMonoOn (fun r => κ r * r) (Icc 0 1) := fun r hr r' hr' h => by
    have h1 : κ r ≤ κ r' := max_le_max le_rfl (by nlinarith)
    have h2 := mul_lt_mul_of_pos_left h (hκp r)
    have h3 := mul_le_mul_of_nonneg_right h1 hr'.1
    simp only
    linarith
  have hmap : ∀ x : polyhedron T, radial F (κ (ρ x)) (x : V → ℝ) ∈ polyhedron T := fun x => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    rcases (hρI x).2.lt_or_eq with h | h
    · exact radial_mem_cell_of_subset hne hxs (subset_of_radius_lt_one hxs h) (hκp _).le
        (mul_le_one₀ (hκ1 _ (hρI x).2) (hρI x).1 (hρI x).2)
    · rw [h, hκone]
      simpa [radial] using hxs
  let f : polyhedron T → polyhedron T := fun x => ⟨_, hmap x⟩
  have hρf : ∀ x, ρ (f x) = κ (ρ x) * ρ x := fun x => radius_radial hne (hκp _).le
  have hfc : Continuous f := Continuous.subtype_mk (by unfold radial; fun_prop) _
  have hinj : Function.Injective f := fun x y hxy => by
    have h : ρ x = ρ y := hmono.injOn (hρI x) (hρI y)
      (((hρf x).symm.trans (congrArg ρ hxy)).trans (hρf y))
    have hv : radial F (κ (ρ x)) (x : V → ℝ) = radial F (κ (ρ y)) (y : V → ℝ) :=
      congrArg Subtype.val hxy
    rw [← h, radial_eq, radial_eq, add_right_inj] at hv
    exact Subtype.ext (sub_left_inj.1 (smul_right_injective _ (hκp _).ne' hv))
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨r, hr, hry⟩ : ρ y ∈ (fun r => κ r * r) '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one (hκc.mul continuous_id).continuousOn
        (show ρ y ∈ Icc (κ 0 * 0) (κ 1 * 1) by rw [mul_zero, hκone, one_mul]; exact hρI y)
    simp only at hry
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hmem : radial F (κ r)⁻¹ (y : V → ℝ) ∈ cell s := by
      rcases (hρI y).2.lt_or_eq with h | h
      · refine radial_mem_cell_of_subset hne hys (subset_of_radius_lt_one hys h)
          (inv_nonneg.2 (hκp r).le) ?_
        show (κ r)⁻¹ * ρ y ≤ 1
        rw [← hry, inv_mul_cancel_left₀ (hκp r).ne']
        exact hr.2
      · obtain rfl : r = 1 := hmono.injOn hr ⟨zero_le_one, le_rfl⟩
          (by simp only [hκone, one_mul]; exact hry.trans h)
        simpa [hκone, radial] using hys
    refine ⟨⟨_, mem_iUnion₂.2 ⟨s, hs, hmem⟩⟩, Subtype.ext ?_⟩
    have hrad : ρ ⟨_, mem_iUnion₂.2 ⟨s, hs, hmem⟩⟩ = r := by
      show radius F (radial F (κ r)⁻¹ (y : V → ℝ)) = r
      rw [radius_radial hne (inv_nonneg.2 (hκp r).le), show radius F (y : V → ℝ) = ρ y from rfl,
        ← hry, inv_mul_cancel_left₀ (hκp r).ne']
    simp only [f, hrad]
    rw [radial_eq, radial_eq, add_sub_cancel_left, smul_inv_smul₀ (hκp r).ne', add_sub_cancel]
  -- the closed star is compact and nothing moves outside
  obtain ⟨v₀, hv₀⟩ := id hne
  have hstar : {s ∈ T | F ⊆ s}.Finite := (hfin v₀).subset fun s hs => ⟨hs.1, hs.2 hv₀⟩
  have hKc : IsCompact ((Subtype.val : polyhedron T → V → ℝ) ⁻¹' ⋃ s ∈ {s ∈ T | F ⊆ s}, cell s) :=
    IsInducing.subtypeVal.isCompact_preimage' (hstar.isCompact_biUnion fun s _ => isCompact_cell s)
      (by simp only [Subtype.range_coe]; exact iUnion₂_subset fun s hs => subset_biUnion_of_mem hs.1)
  have hid : ∀ x : polyhedron T,
      x ∉ (Subtype.val : polyhedron T → V → ℝ) ⁻¹' ⋃ s ∈ {s ∈ T | F ⊆ s}, cell s → f x = x := by
    intro x hx
    have h1 : ρ x = 1 := (hρI x).2.antisymm (not_lt.1 fun h => hx (by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
      exact mem_biUnion (show s ∈ {s ∈ T | F ⊆ s} from ⟨hs, subset_of_radius_lt_one hxs h⟩) hxs))
    exact Subtype.ext (by simp [f, h1, hκone, radial])
  refine ⟨homeomorphOfEqOffCompact f hfc ⟨hinj, hsurj⟩ hKc hid, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hκx : κ (ρ x) = ε := by
    refine max_eq_left (le_trans ?_ hε.le)
    have h2 : B * (1 - ρ x₀) ≤ B * (1 - ρ x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hmax hx) _) hB.le
    rw [inv_mul_cancel₀ (sub_pos.2 hlt).ne'] at h2
    linarith
  refine hsub ?_
  have hεU : ε ∈ U := hηU (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hε.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hη))
  show radial F (κ (ρ x)) (x : V → ℝ) ∈ O'
  rw [hκx]
  refine interior_subset ?_
  exact hUW (mk_mem_prod hεU (hKW hx))

/-- **A sphere in the open star of an interior simplex bounds a ball.** -/
theorem boundsBall_of_subset_star (hT : IsManifoldComplex T) (hne : F.Nonempty)
    (hFs : ∃ s ∈ T, F ⊆ s) (hint : centre F ∈ interiorPart T) {c : S2 × ℝ → polyhedron T}
    (hc : IsOpenEmbedding c) (hS : ∀ x, ∀ v ∈ F, 0 < (c (x, 0) : V → ℝ) v) :
    BoundsBall (range fun x => c (x, 0)) := by
  obtain ⟨s, hs, hFs⟩ := hFs
  obtain ⟨e, he, hbe⟩ := hT.exists_chart ⟨centre F, hint.1⟩ hint
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨h, hh⟩ := exists_homeomorph_shrink hT.finite_star hne (b := ⟨centre F, hint.1⟩) rfl
    (isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun x => c (x, 0)))
    (by rintro _ ⟨x, rfl⟩; exact hS x) (he.isOpen_range.mem_nhds hbe)
  have hb : BoundsBall (range fun x => (h ∘ c) (x, 0)) :=
    boundsBall_of_subset_range he (h.isOpenEmbedding.comp hc) (by
      rintro _ ⟨x, rfl⟩
      exact hh (mem_image_of_mem h (mem_range_self x)))
  rw [← Transport.boundsBall_image_iff h, ← range_comp h]
  exact hb

end EquivariantSphere

end
