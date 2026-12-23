/-
Parametrisations of the models of pieces of a surface of genus zero.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Parametrisations
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PushWalks
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TreePieces

/-!
# Parametrisations of models

Let a part of the disc with holes be homeomorphic to the disc with fewer holes, lower half to lower
half.  Then the models of the corresponding piece of a parametrised surface of genus zero have a
parametrisation over this homeomorphism, and markings of bracketings come from markings of
bracketings in it, up to isotopy.

## Main definitions

* `AdditionalLemmas.Lego.IsModelChart k m Ω e`: the homeomorphism `e` of the plane.

## Main results

* `AdditionalLemmas.Lego.IsModelChart.exists_isParam`
* `AdditionalLemmas.Lego.IsModelChart.exists_lift`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {k m : ℕ} {Ω : Set ℂ} {e : ℂ ≃ₜ ℂ}

/-- The homeomorphism `e` of the plane carries the model with `m` holes onto the part `Ω` of the model
with `k` holes, and nothing from above the real axis below it. -/
structure IsModelChart (k m : ℕ) (Ω : Set ℂ) (e : ℂ ≃ₜ ℂ) : Prop where
  /-- It is a part of the model. -/
  subset : Ω ⊆ modelRegion k
  /-- The map preserves orientation. -/
  orientation : ∀ z, IsOrientationPreservingAt e z
  /-- The interior goes onto the part. -/
  mem_iff : ∀ z, e z ∈ Ω ↔ z ∈ modelRegion m
  /-- Points below the real axis come from there. -/
  im_nonpos : ∀ z, (e z).im ≤ 0 → z.im ≤ 0

/-- The model is the closure of its interior. -/
theorem modelDisc_subset_closure (hk : 2 ≤ k) : modelDisc k ⊆ closure (modelRegion k) := by
  have key {s t : Set ℂ} {z : ℂ} (hs : z ∈ closure s) (ht : IsOpen t) (hz : z ∈ t)
      (h : ∀ w ∈ t, w ∈ s → w ∈ modelRegion k) : z ∈ closure (modelRegion k) :=
    closure_mono (fun w hw => h w hw.1 hw.2) (ht.inter_closure ⟨hz, hs⟩)
  have hopen (s : Set ℕ) : IsOpen {w : ℂ | ∀ j ∈ s ∩ Iio k, 1 / 2 < ‖w - GenusZero.holeCentre k j‖} := by
    simp only [Set.ofPred_forall]
    exact ((finite_Iio k).subset inter_subset_right).isOpen_biInter fun j _ =>
      isOpen_lt continuous_const (by fun_prop)
  intro z hz
  obtain ⟨h1, h2⟩ := mem_modelDisc.1 hz
  by_cases h : ∃ i < k, ‖z - GenusZero.holeCentre k i‖ = 1 / 2
  · obtain ⟨i, hi, h⟩ := h
    have hs : z ∈ closure (closedBall (GenusZero.holeCentre k i) (1 / 2))ᶜ := by
      rw [closure_compl, interior_closedBall _ (by norm_num)]
      exact fun h' => (mem_ball_iff_norm.1 h').ne h
    refine key hs ((isOpen_ball (x := 0) (ε := nodeRadius k)).inter (hopen {i}ᶜ))
      ⟨mem_ball_zero_iff.2 ?_, fun j hj => ?_⟩
      fun w hw hw' => mem_modelRegion.2 ⟨mem_ball_zero_iff.1 hw.1, fun j hj => ?_⟩
    · have := norm_holeCentre_add_lt hk hi
      have := norm_le_norm_add_norm_sub' z (GenusZero.holeCentre k i)
      linarith
    · have := two_le_norm_holeCentre_sub (k := k) hj.1
      have := norm_sub_le_norm_sub_add_norm_sub (GenusZero.holeCentre k j) z (GenusZero.holeCentre k i)
      rw [norm_sub_rev _ z] at this
      linarith
    · rcases eq_or_ne j i with rfl | hne
      · exact not_le.1 fun h => hw' (mem_closedBall_iff_norm.2 h)
      · exact hw.2 j ⟨hne, hj⟩
  · have hs : z ∈ closure (ball 0 (nodeRadius k)) := by
      rw [closure_ball _ (nodeRadius_pos (by omega)).ne']
      exact mem_closedBall_zero_iff.2 h1
    exact key hs (hopen univ) (fun j hj => (h2 j hj.2).lt_of_ne' fun e => h ⟨j, hj.2, e⟩)
      fun w hw hw' => mem_modelRegion.2 ⟨mem_ball_zero_iff.1 hw', fun j hj => hw j ⟨trivial, hj⟩⟩
/-- The boundary goes into the model, too. -/
theorem IsModelChart.mapsTo (he : IsModelChart k m Ω e) (hm : 2 ≤ m) :
    MapsTo e (modelDisc m) (modelDisc k) := fun z hz => by
  refine closure_minimal modelRegion_subset_modelDisc isCompact_modelDisc.isClosed (closure_mono ?_
    (image_closure_subset_closure_image e.continuous
      (mem_image_of_mem e (modelDisc_subset_closure hm hz))))
  rintro _ ⟨w, hw, rfl⟩
  exact he.subset ((he.mem_iff w).2 hw)

/-- The lowest points of the circles lie on them. -/
theorem modelVertices_subset (hm : 1 ≤ m) : modelVertices m ⊆ ⋃₀ modelCircles m := by
  rintro z (rfl | ⟨a, ha, rfl⟩)
  · refine ⟨_, .inl rfl, mem_sphere_zero_iff_norm.2 ?_⟩
    simp [abs_of_pos (nodeRadius_pos hm)]
  · exact ⟨_, .inr ⟨a, ha, rfl⟩, mem_sphere_iff_norm.2 (by simp)⟩

/-- **Blocks of holes.** -/
theorem isModelChart_add {s : ℕ} (hm : 1 ≤ m) (hs : s + m ≤ k) :
    IsModelChart k m (blockRegion k s m) (Homeomorph.addLeft (nodeCentre k s m)) := by
  have him : (nodeCentre k s m).im = 0 := Complex.ofReal_im _
  refine ⟨inter_subset_right, fun z => isOrientationPreservingAt_add_left _ z, fun z => ?_,
    fun z h => by simpa [him] using h⟩
  have key (i : ℕ) : nodeCentre k s m + z ∉ closedBall (nodeCentre k (s + i) 1) (nodeRadius 1) ↔
      1 / 2 < ‖z - GenusZero.holeCentre m i‖ := by
    rw [mem_closedBall, not_le, nodeRadius_one, dist_eq_norm]
    refine iff_of_eq (congrArg _ (congrArg _ ?_))
    simp only [nodeCentre, GenusZero.holeCentre]
    push_cast
    ring
  rw [mem_blockRegion hm hs, mem_modelRegion]
  refine and_congr (by simp) ⟨fun h i hi => (key i).1 (h _ (by omega) (by omega)), fun h i h1 h2 => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact (key i).2 (h i (by omega))

/-- The lowest points of the model with three holes, in another form. -/
theorem modelVertices_three : modelVertices 3 ⊆ fourPoints 3 0 1 1 1 := by
  rintro z (rfl | ⟨a, ha, rfl⟩)
  · refine .inl ?_
    rw [nodeCentre_self, zero_sub, neg_mul]
  · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 ha
    have h : GenusZero.holeCentre 3 i - Complex.I / 2 = nodeCentre 3 i 1 - nodeRadius 1 * Complex.I := by
      rw [← holeCentre_eq_nodeCentre, nodeRadius_one]
      push_cast
      ring
    interval_cases i
    exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]

/-- There are four of them. -/
theorem ncard_vertices_four : (Planar.vertices 4 Planar.fourHoles).ncard = 4 := by
  have h : Planar.vertices 4 Planar.fourHoles =
      {-(4 : ℝ) * Complex.I, -2 - Complex.I / 2, 0 - Complex.I / 2, 2 - Complex.I / 2} := by
    simp [Planar.vertices, Planar.fourHoles, image_insert_eq]
  rw [h, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  all_goals simp [Complex.ext_iff]
  all_goals norm_num

/-- **Spheres with four holes.** -/
theorem exists_isModelChart_four {s p q r : ℕ} {G G' : ℂ ≃ₜ ℂ} (hG : IsFusionPair k s p q r G G')
    (h : fourRegion k s p q r ⊆ modelRegion k) :
    ∃ e, IsModelChart k 3 (fourRegion k s p q r) e ∧
      MapsTo e (modelVertices 3) (G '' Planar.vertices 4 Planar.fourHoles) := by
  obtain ⟨G₀, G₀', hG₀⟩ := exists_isFusionPair 3 0 le_rfl le_rfl le_rfl
  refine ⟨G₀.symm.trans G, ⟨h, fun z => (hG.orientation _).comp
    (isOrientationPreservingAt_symm hG₀.orientation z), fun z => ?_, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := G₀.surjective z
    have h3 : modelRegion 3 = fourRegion 3 0 1 1 1 := by
      rw [fourRegion_eq_blockRegion (by norm_num), blockRegion, nodeCentre_self]
      exact (inter_eq_right.2 fun z hz => mem_ball_zero_iff.2 (mem_modelRegion.1 hz).1).symm
    rw [Homeomorph.trans_apply, G₀.symm_apply_apply, hG.mem_fourRegion, h3, hG₀.mem_fourRegion]
  · by_contra! h
    exact not_lt.2 hz (hG.im_pos _ ((symm_conj_im_pos hG₀.map_conj hG₀.im_pos).2 z h))
  · have hf : (fourPoints 3 0 1 1 1).Finite := by simp [fourPoints]
    have h4 {a b c d : ℂ} : ({a, b, c, d} : Set ℂ).ncard ≤ 4 := by
      have h1 := ncard_insert_le a {b, c, d}
      have h2 := ncard_insert_le b {c, d}
      have h3 := ncard_insert_le c {d}
      rw [ncard_singleton] at h3
      omega
    intro v hv
    obtain ⟨w, hw, rfl⟩ := (eq_of_subset_of_ncard_le hG₀.mapsTo_vertices.image_subset (by
      rw [ncard_image_of_injective _ G₀.injective, ncard_vertices_four]
      exact h4) hf).symm.subset (modelVertices_three hv)
    exact ⟨w, hw, congrArg G (G₀.symm_apply_apply w).symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {Ψ : ℂ → S} {Φ : ℂ → Y}
  {M : Marking X} {U : Set S}

/-- **Parametrisations of models.** -/
theorem IsModelChart.exists_isParam (he : IsModelChart k m Ω e) (hΨ : IsParam X k Ψ)
    (hπ : IsInnerModel Z M (Ψ '' Ω) π) (hY : IsOfType Y 0 (m + 1) 0) (hm : 2 ≤ m)
    (hv : ∀ v ∈ modelVertices m, Ψ (e v) ∈ M.points ∪ X.markedPoints) :
    ∃ Φ : ℂ → Y, IsParam Z m Φ ∧ ∀ z ∈ modelDisc m, π (Φ z) = Ψ (e z) := by
  have hkd := modelRegion_subset_modelDisc (k := k)
  have hem := he.mapsTo hm
  obtain ⟨Φ₀, hΦ₀⟩ := GenusZero.exists_isParam Z hY (by omega)
  rw [Nat.add_sub_cancel] at hΦ₀
  obtain ⟨f, hf⟩ := hΦ₀.exists_homeomorph
  have hrd := modelRegion_subset_modelDisc (k := m)
  have hbd (z : modelDisc m) : f z ∈ (𝓡∂ 2).boundary Y ↔ (z : ℂ) ∉ modelRegion m :=
    hf z ▸ hΦ₀.apply_mem_boundary_iff hm z.2
  -- the lift of the chart
  obtain ⟨G, hG, hGψ⟩ := exists_lift_of_dense hπ (T := Y) (ψ := fun y => Ψ (e (f.symm y)))
    (hΨ.continuousOn.comp_continuous (by fun_prop) fun y => hem (f.symm y).2)
    (T₀ := ((𝓡∂ 2).boundary Y)ᶜ) (by
      rw [ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Y))
    (fun p O hO => by
      obtain ⟨B, hB, hpB, hBO, hpre⟩ :=
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p hO
      exact ⟨B, hB.mem_nhds hpB, hBO, by rwa [ModelWithCorners.compl_boundary]⟩)
    fun y hy => mem_image_of_mem Ψ ((he.mem_iff _).2 (not_not.1 fun h => hy <| by
      rw [← f.apply_symm_apply y]
      exact (hbd _).2 h))
  have hΦ (z) (hz : z ∈ modelDisc m) : π (G (Φ₀ z)) = Ψ (e z) := by
    rw [hGψ, ← hf ⟨z, hz⟩, f.symm_apply_apply]
  have hcont : ContinuousOn (G ∘ Φ₀) (modelDisc m) := hG.comp_continuousOn hΦ₀.continuousOn
  have hinj : InjOn (G ∘ Φ₀) (modelDisc m) := fun a ha b hb h => e.injective
    (hΨ.injOn (hem ha) (hem hb) (by rw [← hΦ a ha, ← hΦ b hb]; exact congrArg π h))
  have hint (z) (hz : z ∈ modelDisc m) : G (Φ₀ z) ∈ (𝓡∂ 2).boundary Y ↔ z ∉ modelRegion m := by
    rw [← not_iff_not, not_not]
    have h1 : G (Φ₀ z) ∉ (𝓡∂ 2).boundary Y ↔ π (G (Φ₀ z)) ∈ Ψ '' Ω := by
      rw [← mem_compl_iff, ← hπ.preimage_eq]
      rfl
    rw [h1, hΦ z hz, ← he.mem_iff]
    exact ⟨fun ⟨w, hw, h⟩ => hΨ.injOn (hkd (he.subset hw)) (hem hz) h ▸ hw, mem_image_of_mem Ψ⟩
  have himg : (G ∘ Φ₀) '' modelDisc m = univ := by
    refine eq_univ_of_univ_subset ?_
    have hcl : IsClosed ((G ∘ Φ₀) '' modelDisc m) :=
      (isCompact_modelDisc.image_of_continuousOn hcont).isClosed
    rw [← (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Y)).closure_eq,
      ← ModelWithCorners.compl_boundary]
    refine hcl.closure_subset_iff.2 fun y hy => ?_
    obtain ⟨w, hw, h⟩ := hπ.mapsTo_interior hy
    obtain ⟨z, rfl⟩ := e.surjective w
    have hz := hrd ((he.mem_iff z).1 hw)
    exact ⟨z, hz, (hπ.eq_of_apply_eq hy (h.symm.trans (hΦ z hz).symm)).symm⟩
  have hdisc := modelDisc_eq m hm
  refine ⟨G ∘ Φ₀, ⟨hcont, hinj, himg, fun z hz => ?_, ?_, fun v hv' => ?_⟩, hΦ⟩
  · refine (hπ.model.preserves_comp_iff isOpen_modelRegion (hcont.mono hrd) (hinj.mono hrd) hz
      fun h => (hint z (hrd hz)).1 h hz).1 ?_
    exact ((hΨ.preserves _ (he.subset ((he.mem_iff z).2 hz))).comp_right (he.orientation z)).congr
      (eventuallyEq_of_mem (isOpen_modelRegion.mem_nhds hz) fun w hw => (hΦ w (hrd hw)).symm)
  · ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := himg.symm.subset (mem_univ y)
      exact ⟨z, (hdisc.1.subset hz).resolve_left ((hint z hz).1 hy), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hint z (hdisc.1.symm.subset (.inr hz))).2 (disjoint_right.1 hdisc.2 hz)
  · have hv₁ := modelVertices_subset (by omega) hv'
    have hv₂ := hdisc.1.symm.subset (.inr hv₁)
    refine hπ.mem_markedPoints_of_apply (agreeOutside_refl hπ.isAdapted)
      ((hint v hv₂).2 (disjoint_right.1 hdisc.2 hv₁)) ?_
    rw [Function.comp_apply, hΦ v hv₂]
    exact hv v hv'

/-- **Markings of bracketings** come from markings of bracketings of the model, up to isotopy. -/
theorem IsModelChart.exists_lift [T2Space S] (he : IsModelChart k m Ω e) (hm : 2 ≤ m)
    (hΨ : IsParam X k Ψ) (hΦ : IsParam Z m Φ) (h : ∀ z ∈ modelDisc m, π (Φ z) = Ψ (e z))
    {M : StandardMarking X} (hπ : IsInnerModel Z M.1 U π) (hk : 2 ≤ k) {t : Bracketing Unit}
    (ht : size t = k) (hag : Marking.AgreeOutside U M.1 (treeStd hΨ hk ht).1) :
    ∃ (R : StandardMarking Z) (u : Bracketing Unit) (hu : size u = m),
      pushStd hπ M.2 R = treeStd hΨ hk ht ∧ cls R = cls (treeStd hΦ hm hu) := by
  obtain ⟨R, hR, e'⟩ := hπ.exists_push_eq hag (treeStd hΨ hk ht).2
  have hT := isTreeMarking_treeStd hΨ hk ht
  rw [← e'] at hT
  obtain ⟨u, hu, hN⟩ := exists_bracketing_of_lower hΦ hm hR fun A hA y hy => by
    obtain ⟨z, hz, rfl⟩ := hΦ.image_eq.symm.subset (mem_univ y)
    obtain ⟨B, hB, hBA⟩ := hT.seams_eq.subset (.inr ⟨A, hA, rfl⟩)
    obtain ⟨b, hb, hbz⟩ := hBA.symm.subset (mem_image_of_mem π hy)
    have hb' := treeSeam_subset_lowerHalf ht hB hb
    rw [h z hz] at hbz
    exact ⟨z, ⟨hz, he.im_nonpos z (hΨ.injOn hb'.1 (he.mapsTo hm hz) hbz ▸ hb'.2)⟩, rfl⟩
  exact ⟨⟨R, hR⟩, u, hu, Subtype.ext e', Subtype.ext (hN _ (isTreeMarking_treeStd hΦ hm hu)).symm⟩

end AdditionalLemmas.Lego
