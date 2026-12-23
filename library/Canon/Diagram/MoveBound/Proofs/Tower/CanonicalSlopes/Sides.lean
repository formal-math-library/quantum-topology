/-
The bounded and the unbounded side of a polyhedral torus in space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Triangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.CycleParity
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The two sides

The inner side of a compact set in space is the set with the bounded components of its complement,
the outer side the set with the others.  They are carried along by the homeomorphisms of space.
For a polyhedral torus the inner side is larger than the torus: each edge is in two triangles, so
a parity changes across a triangle and vanishes far away.

## Main definitions and results

* `LowDimensionalTopology.Tower.innerSide`, `LowDimensionalTopology.Tower.outerSide`.
* `LowDimensionalTopology.Tower.image_innerSide`, `LowDimensionalTopology.Tower.image_outerSide`.
* `LowDimensionalTopology.Tower.IsPolyhedronWith.nonempty_innerSide_sdiff`.
-/

open Set Metric Filter Bornology
open scoped Topology
open Port.TriangleSurface (edges degree)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A set of space with the bounded components of its complement. -/
def innerSide (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  T ∪ {x | x ∉ T ∧ IsBounded (connectedComponentIn Tᶜ x)}

/-- A set of space with the unbounded components of its complement. -/
def outerSide (T : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  T ∪ {x | x ∉ T ∧ ¬ IsBounded (connectedComponentIn Tᶜ x)}

variable {T : Set (EuclideanSpace ℝ (Fin 3))}

/-- A property of the components off a closed set holds on an open set. -/
theorem isOpen_components (hT : IsClosed T) (P : Set (EuclideanSpace ℝ (Fin 3)) → Prop) :
    IsOpen {x | x ∉ T ∧ P (connectedComponentIn Tᶜ x)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset
    (hT.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1)) fun y hy => ?_
  exact ⟨connectedComponentIn_subset _ _ hy, connectedComponentIn_eq hy ▸ hx.2⟩

/-- The two sides cover space. -/
theorem innerSide_union_outerSide (T : Set (EuclideanSpace ℝ (Fin 3))) :
    innerSide T ∪ outerSide T = univ :=
  eq_univ_of_forall fun x => by
    by_cases hx : x ∈ T
    · exact Or.inl (Or.inl hx)
    · exact (em (IsBounded (connectedComponentIn Tᶜ x))).imp (fun h => Or.inr ⟨hx, h⟩)
        fun h => Or.inr ⟨hx, h⟩

/-- The two sides meet in the set. -/
theorem innerSide_inter_outerSide (T : Set (EuclideanSpace ℝ (Fin 3))) :
    innerSide T ∩ outerSide T = T :=
  Subset.antisymm (fun _ hx => hx.1.elim id fun h => hx.2.resolve_right fun h' => h'.2 h.2)
    fun _ hx => ⟨Or.inl hx, Or.inl hx⟩

/-- The inner side of a closed set is closed. -/
theorem isClosed_innerSide (hT : IsClosed T) : IsClosed (innerSide T) := by
  refine ⟨?_⟩
  convert isOpen_components hT fun C => ¬ IsBounded C using 1
  ext x
  simp [innerSide]
  tauto

/-- The outer side of a closed set is closed. -/
theorem isClosed_outerSide (hT : IsClosed T) : IsClosed (outerSide T) := by
  refine ⟨?_⟩
  convert isOpen_components hT IsBounded using 1
  ext x
  simp [outerSide]
  tauto

/-- The inner side of a compact set is compact. -/
theorem isCompact_innerSide (hT : IsCompact T) : IsCompact (innerSide T) := by
  obtain ⟨R₀, hR₀⟩ := hT.isBounded.subset_ball 0
  refine isCompact_of_isClosed_isBounded (isClosed_innerSide hT.isClosed)
    ((isBounded_closedBall (x := 0) (r := max R₀ 1)).subset fun x hx => ?_)
  rcases hx with hx | ⟨hxT, hb⟩
  · exact closedBall_subset_closedBall (le_max_left _ _) (ball_subset_closedBall (hR₀ hx))
  by_contra hR
  rw [mem_closedBall_zero_iff, not_le, max_lt_iff] at hR
  have hx0 : 0 < ‖x‖ := one_pos.trans hR.2
  have hray : ∀ s : ℝ, 0 ≤ s → ‖(1 + s) • x‖ = (1 + s) * ‖x‖ := fun s hs => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hsub : (fun s : ℝ => (1 + s) • x) '' Ici 0 ⊆ connectedComponentIn Tᶜ x := by
    refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨0, self_mem_Ici, by simp⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ h
    have h1 := mem_ball_zero_iff.1 (hR₀ h)
    rw [hray s hs] at h1
    nlinarith [mul_nonneg (mem_Ici.1 hs) hx0.le]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have h1 := hM _ ⟨|M|, abs_nonneg M, rfl⟩
  rw [hray _ (abs_nonneg M)] at h1
  nlinarith [le_abs_self M, abs_nonneg M]

/-- The frontier of the inner side lies in the set. -/
theorem frontier_innerSide_subset (hT : IsClosed T) : frontier (innerSide T) ⊆ T := by
  intro x hx
  rw [(isClosed_innerSide hT).frontier_eq] at hx
  refine hx.1.resolve_right fun h => hx.2 ?_
  exact interior_maximal subset_union_right (isOpen_components hT IsBounded) h

/-- The frontier of the outer side lies in the set. -/
theorem frontier_outerSide_subset (hT : IsClosed T) : frontier (outerSide T) ⊆ T := by
  intro x hx
  rw [(isClosed_outerSide hT).frontier_eq] at hx
  refine hx.1.resolve_right fun h => hx.2 ?_
  exact interior_maximal subset_union_right (isOpen_components hT fun C => ¬ IsBounded C) h

/-- A homeomorphism of space keeps boundedness of components. -/
theorem isBounded_component_image (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ T) :
    IsBounded (connectedComponentIn (H '' T)ᶜ (H x)) ↔ IsBounded (connectedComponentIn Tᶜ x) := by
  have key : ∀ (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 3))), IsBounded C → IsBounded (f '' C) := fun f C hC =>
    (hC.isCompact_closure.image f.continuous).isBounded.subset (image_mono subset_closure)
  rw [← image_compl_eq H.bijective, ← H.image_connectedComponentIn hx]
  exact ⟨fun h => by simpa [image_image] using key H.symm _ h, key H _⟩

/-- **The inner side is carried along.** -/
theorem image_innerSide (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (T : Set (EuclideanSpace ℝ (Fin 3))) : H '' innerSide T = innerSide (H '' T) := by
  ext y
  obtain ⟨x, rfl⟩ := H.surjective y
  rw [H.injective.mem_set_image]
  by_cases hx : x ∈ T
  · simp [innerSide, hx]
  · simp only [innerSide, mem_union, mem_ofPred_eq, H.injective.mem_set_image,
      isBounded_component_image H hx]

/-- **The outer side is carried along.** -/
theorem image_outerSide (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (T : Set (EuclideanSpace ℝ (Fin 3))) : H '' outerSide T = outerSide (H '' T) := by
  ext y
  obtain ⟨x, rfl⟩ := H.surjective y
  rw [H.injective.mem_set_image]
  by_cases hx : x ∈ T
  · simp [outerSide, hx]
  · simp only [outerSide, mem_union, mem_ofPred_eq, H.injective.mem_set_image,
      isBounded_component_image H hx]

open Classical in
/-- **The inner side of a polyhedral torus is larger than the torus.** -/
theorem IsPolyhedronWith.nonempty_innerSide_sdiff {t : ℕ} (hT : IsPolyhedronWith t T)
    (hom : Nonempty (T ≃ₜ Circle × Circle)) : (innerSide T \ T).Nonempty := by
  obtain ⟨F, -, hsimp, hmeet, hun, -⟩ := hT.exists_complex_affine (W := ℝ) (f := fun _ => 0)
    ((hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) T).congr
      fun _ _ => rfl) continuousOn_const
  have hF : IsTorusComplex F T := ⟨fun u hu =>
    ⟨(hsimp u hu).1, (hsimp u hu).2.1, (hsimp u hu).2.2.1, (hsimp u hu).2.2.2.1⟩,
    hmeet, hun, hom⟩
  have h3 : ∀ u ∈ hF.triangles, u.card = 3 := fun u hu => (hF.mem_triangles.1 hu).2
  have hind : ∀ u ∈ hF.triangles, AffineIndependent ℝ ((↑) : u → EuclideanSpace ℝ (Fin 3)) :=
    fun u hu => (hF.simplex u (hF.mem_triangles.1 hu).1).2.2.1
  -- open edges are disjoint
  have hsub : ∀ e ∈ F, ∀ e' ∈ F, e.card = 2 →
      (Canon.openFace e ∩ Canon.openFace e').Nonempty → e ⊆ e' := by
    rintro e he e' he' h2 ⟨x, hx, hx'⟩ v hv
    have hxe := Canon.openFace_subset_convexHull e hx
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨w, hw, hw1, hwx⟩ := hx
    rw [Finset.sum_pair hab] at hw1 hwx
    obtain ⟨ℓ, hℓ⟩ := exists_weight (hF.simplex _ he).2.2.1 {v}
    simp only [Finset.mem_singleton] at hℓ
    refine hF.mem_of_weight_ne_zero he he' hℓ hxe
      (Canon.openFace_subset_convexHull e' hx') ?_
    have hline : x = AffineMap.lineMap a b (w b) := by
      rw [AffineMap.lineMap_apply_module, ← hwx, ← eq_sub_of_add_eq hw1]
    rw [hline, AffineMap.apply_lineMap, hℓ a (by simp), hℓ b (by simp)]
    have ha : 0 < w a := hw a (by simp)
    have hb : 0 < w b := hw b (by simp)
    rcases Finset.mem_insert.1 hv with rfl | hv
    · simp [AffineMap.lineMap_apply_module, hab.symm]
      linarith
    · obtain rfl := Finset.mem_singleton.1 hv
      simp [AffineMap.lineMap_apply_module, hab, hb.ne']
  have hmemF : ∀ u ∈ hF.triangles, ∀ e ⊆ u, e.card = 2 → e ∈ F := fun u hu e heu he =>
    (hF.simplex u (hF.mem_triangles.1 hu).1).2.2.2 e heu (Finset.card_pos.1 (by omega))
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := Canon.exists_parity_of_even_degree
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) h3 hind
    (fun u hu u' hu' e heu e' heu' he he' h => Finset.eq_of_subset_of_card_le
      (hsub e (hmemF u hu e heu he) e' (hmemF u' hu' e' heu' he') he h) (by omega))
    (fun e he => by
      by_cases hed : e ∈ edges hF.triangles
      · have := hF.degree_eq hed
        rw [degree] at this
        rw [this]
        exact even_two
      · rw [Finset.filter_eq_empty_iff.2 fun u hu heu => hed ?_]
        · simp
        · simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard]
          exact ⟨u, hu, heu, he⟩)
  -- a point with parity one just off a triangle
  have hc0 : T.Nonempty := by
    obtain ⟨φ⟩ := hom
    exact ⟨_, (φ.symm 1).2⟩
  obtain ⟨x₀, hx₀⟩ := hc0
  obtain ⟨u₀, hu₀, -⟩ : ∃ u ∈ hF.triangles, True := by
    rw [← hF.iUnion_triangles] at hx₀
    simp only [mem_iUnion] at hx₀
    obtain ⟨u, hu, -⟩ := hx₀
    exact ⟨u, hu, trivial⟩
  have hu₀F := (hF.mem_triangles.1 hu₀).1
  set p := vertexCentre u₀
  have hp : p ∈ Canon.openFace u₀ :=
    ⟨fun _ => (u₀.card : ℝ)⁻¹, fun _ _ => by simp [h3 u₀ hu₀], by simp [h3 u₀ hu₀], rfl⟩
  have hpU : ∀ u ∈ hF.triangles, u ≠ u₀ →
      p ∉ convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 3))) := fun u hu hne h =>
    hne (Finset.eq_of_subset_of_card_le
      (hF.subset_of_centre_mem_hull hu₀F (hF.mem_triangles.1 hu).1 h)
      (by rw [h3 u hu, h3 u₀ hu₀])).symm
  set W := vectorSpan ℝ (u₀ : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨w, hw⟩ : ∃ w, w ∉ W := by
    by_contra! h
    have h2 : Module.finrank ℝ W = 2 := by
      have := (hind u₀ hu₀).finrank_vectorSpan (n := 2) (by simp [h3 u₀ hu₀])
      exact (congrArg (fun S => Module.finrank ℝ ↥(vectorSpan ℝ S))
        (Subtype.range_coe (s := (u₀ : Set (EuclideanSpace ℝ (Fin 3)))))).symm.trans this
    rw [Submodule.eq_top_iff'.2 h, finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  have hpA : p ∈ affineSpan ℝ (u₀ : Set (EuclideanSpace ℝ (Fin 3))) :=
    convexHull_subset_affineSpan _ (hF.centre_mem_hull hu₀F)
  have hoff : ∀ w' ∉ W, ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • w' ∉ T := fun w' hw' => by
    have hU : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ u ∈ hF.triangles, u ≠ u₀ → p + ε • w' ∉ convexHull ℝ (u : Set _) := by
      refine nhdsWithin_le_nhds ((eventually_all_finset _).2 fun u hu => ?_)
      by_cases hne : u = u₀
      · exact Eventually.of_forall fun _ h => absurd hne h
      have hlim : Tendsto (fun ε : ℝ => p + ε • w') (𝓝 0) (𝓝 p) := by
        simpa using ((continuous_id.smul continuous_const).const_add p).tendsto (0 : ℝ)
      exact (hlim.eventually ((u.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds
        (hpU u hu hne))).mono fun ε h _ => h
    filter_upwards [hU, self_mem_nhdsWithin] with ε hε hpos hmem
    rw [← hF.iUnion_triangles] at hmem
    simp only [mem_iUnion] at hmem
    obtain ⟨u, hu, hm⟩ := hmem
    rcases eq_or_ne u u₀ with rfl | hne
    · have h := AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hm) hpA
      rw [direction_affineSpan, vsub_eq_sub, add_sub_cancel_left] at h
      exact hw' ((W.smul_mem_iff (mem_Ioi.1 hpos).ne').1 h)
    · exact hε u hu hne hm
  obtain ⟨ε, hsum, hplus, hminus⟩ :=
    ((hσ2 u₀ hu₀ p hp hpU w hw).and ((hoff w hw).and (hoff (-w) (mt W.neg_mem_iff.1 hw)))).exists
  rw [smul_neg, ← sub_eq_add_neg] at hminus
  obtain ⟨q, hqT, hq1⟩ : ∃ q, q ∉ T ∧ σ q ≠ 0 := by
    by_contra! h
    rw [h _ hplus, h _ hminus] at hsum
    simp at hsum
  refine ⟨q, Or.inr ⟨hqT, ?_⟩, hqT⟩
  -- far away the parity vanishes
  obtain ⟨R, hR⟩ := (hF.eq_iUnion ▸ F.finite_toSet.isCompact_biUnion fun u _ =>
    u.finite_toSet.isCompact_convexHull ℝ : IsCompact T).isBounded.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => ?_⟩
  by_contra! hyR
  refine hq1 ?_
  have hCT : ∀ u ∈ hF.triangles,
      Disjoint (connectedComponentIn Tᶜ q) (convexHull ℝ (u : Set _)) := fun u hu =>
    disjoint_left.2 fun z hz hzu => connectedComponentIn_subset _ _ hz
      (hF.hull_subset (hF.mem_triangles.1 hu).1 hzu)
  rw [hσ1 _ isPreconnected_connectedComponentIn hCT q (mem_connectedComponentIn hqT) y hy]
  have hT0 : 0 ≤ R := (norm_nonneg _).trans (mem_closedBall_zero_iff.1
    (hR (hF.hull_subset hu₀F (hF.centre_mem_hull hu₀F))))
  refine hσ3 y y (norm_pos_iff.1 (hT0.trans_lt hyR)) fun u hu δ hδ hmem => ?_
  have h1 := mem_closedBall_zero_iff.1 (hR (hF.hull_subset (hF.mem_triangles.1 hu).1 hmem))
  rw [show y + δ • y = (1 + δ) • y by rw [add_smul, one_smul], norm_smul,
    Real.norm_of_nonneg (by linarith)] at h1
  nlinarith [mul_nonneg hδ (norm_nonneg y)]

end LowDimensionalTopology.Tower
