/-
A bounded disc for a circle of marked faces that is null in the boundary.
-/
import Canon.Diagram.MoveBound
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CoordinateCells
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.FaceDisc
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.FrontierCircles
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Main
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RimDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance

/-!
# A circle of marked faces that is null in the boundary

When marked faces are bordered by circles and one of their circles is null in the boundary but not
in them, one border circle cuts off a disc of the boundary. That disc is a union of closed faces,
so, pushed in, it is a bounded proper disc with rim in the open part of the marked faces.

## Main results

* `LowDimensionalTopology.Tower.isSignClosed_of_off_edges`: the disc is a union of closed faces.
* `LowDimensionalTopology.Tower.exists_disc_of_boundary_null`: the pushed disc.

This file contains auxiliary lemmas only.
-/

open Set Filter Function Topology Metric Canon Manifold3 Diagram
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Haken
open Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}

/-- The points of a listed space are weights. -/
theorem tetrahedraSpace_subset_stdSimplex :
    tetrahedraSpace d ⊆ stdSimplex ℝ (Fin (d.1 + 1)) := fun y hy => by
  obtain ⟨l, -, h, -⟩ := mem_iUnion₂.1 hy
  exact h

/-- A listed space is closed for the cells of the coordinates. -/
theorem isSignClosed_coordinateForms_space :
    Canon.IsSignClosed (coordinateForms (d.1 + 1)) (tetrahedraSpace d) :=
  isSignClosed_coordinateForms tetrahedraSpace_subset_stdSimplex fun y hy z hz h => by
    obtain ⟨l, hl, -, hy0⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨l, hl, hz, fun i hi => not_not.1 fun h' => h i h' (hy0 i hi)⟩

open scoped Classical in
/-- A closed part of the boundary that is, off a set in the edges, everything reachable off that
set is a union of closed faces. -/
theorem isSignClosed_of_off_edges
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    {C D : Set (Fin (d.1 + 1) → ℝ)}
    (hC : ∀ p ∈ C, (Finset.univ.filter fun i => p i ≠ 0).card ≤ 2) (hD : IsClosed D)
    (hDX : D ⊆ plBoundary 3 (tetrahedraSpace d)) (hcl : D ⊆ closure (D \ C))
    (hP : ∀ P : Set (Fin (d.1 + 1) → ℝ), IsPreconnected P →
      P ⊆ plBoundary 3 (tetrahedraSpace d) \ C → (P ∩ D).Nonempty → P ⊆ D) :
    Canon.IsSignClosed (coordinateForms (d.1 + 1)) D := by
  let f : Finset (Fin (d.1 + 1)) → Set (Fin (d.1 + 1) → ℝ) := fun S =>
    stdSimplex ℝ (Fin (d.1 + 1)) ∩ ⋂ i ∈ Sᶜ, {v | v i = 0}
  have hf : ∀ {S v}, v ∈ f S ↔
      v ∈ stdSimplex ℝ (Fin (d.1 + 1)) ∧ ∀ i, v i ≠ 0 → i ∈ S := fun {S v} => by
    simp only [f, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_ofPred_eq, and_congr_right_iff]
    exact fun _ => forall_congr' fun i => not_imp_comm
  set F := Finset.univ.filter fun S : Finset (Fin (d.1 + 1)) => f S ⊆ D
  have hclosed : IsClosed (⋃ S ∈ F, f S) := isClosed_biUnion_finset fun S _ =>
    (isClosed_stdSimplex ℝ (Fin (d.1 + 1))).inter (isClosed_biInter fun i _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  have hsub : D \ C ⊆ ⋃ S ∈ F, f S := by
    rintro q ⟨hqD, hqC⟩
    obtain ⟨q', hq', rfl⟩ := (plBoundary_tetrahedraSpace hM).subset (hDX hqD)
    obtain ⟨S, hS3, hqS, hS⟩ := exists_face_of_mem_boundary hM hq'
    have hq1 := tetrahedraSpace_subset_stdSimplex q'.2
    refine mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) (hf.2 ⟨hq1, hqS⟩)
    have hX : f S ⊆ plBoundary 3 (tetrahedraSpace d) := fun v hv => by
      obtain ⟨r, hr, hrv⟩ := hS v (hf.1 hv).1 (hf.1 hv).2
      exact (plBoundary_tetrahedraSpace hM).superset ⟨r, hr, hrv⟩
    -- the points using all of the triangle
    have hopen : ∀ w ∈ f S, (∀ i ∈ S, w i ≠ 0) → w ∈ D := fun w hw hpos => by
      refine hP (segment ℝ q'.1 w) (convex_segment _ _).isPreconnected ?_
        ⟨q'.1, left_mem_segment ℝ _ _, hqD⟩ (right_mem_segment ℝ _ _)
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hmem : a • q'.1 + b • w ∈ f S :=
        hf.2 ⟨(convex_stdSimplex ℝ _) hq1 (hf.1 hw).1 ha hb hab, fun i hi => by_contra fun hiS =>
          hi (by simp [not_not.1 (mt (hqS i) hiS), not_not.1 (mt ((hf.1 hw).2 i) hiS)])⟩
      refine ⟨hX hmem, fun hmC => ?_⟩
      rcases hb.eq_or_lt with rfl | hb
      · rw [add_zero] at hab
        exact hqC (by simpa [hab] using hmC)
      · refine Nat.not_succ_le_self 2 ((hS3.ge.trans (Finset.card_le_card fun i hi => ?_)).trans
          (hC _ hmC))
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ne_of_gt ?_⟩
        have hwi : 0 < w i := lt_of_le_of_ne ((hf.1 hw).1.1 i) (hpos i hi).symm
        have := mul_nonneg ha (hq1.1 i)
        have := mul_pos hb hwi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    intro z hz
    have hsum : ∑ i ∈ S, (1 / 3 : ℝ) = 1 := by simp [hS3]
    let b : Fin (d.1 + 1) → ℝ := fun i => if i ∈ S then 1 / 3 else 0
    have hb : b ∈ stdSimplex ℝ (Fin (d.1 + 1)) :=
      ⟨fun i => by simp only [b]; split_ifs <;> norm_num,
        by simpa [b, Finset.sum_ite_mem] using hsum⟩
    let v : ℝ → Fin (d.1 + 1) → ℝ := fun t => (1 - t) • z + t • b
    have hlim : Tendsto v (𝓝[>] 0) (𝓝 z) := by
      have h : Continuous v := by fun_prop
      simpa [v] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hD.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine hopen _ (hf.2 ⟨(convex_stdSimplex ℝ _) (hf.1 hz).1 hb (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t), fun i hi => by_contra fun hiS => hi ?_⟩) fun i hi => ne_of_gt ?_
    · simp [v, b, hiS, not_not.1 (mt ((hf.1 hz).2 i) hiS)]
    · have := mul_nonneg (sub_nonneg.2 ht.2.le) ((hf.1 hz).1.1 i)
      have : 0 < t * (1 / 3 : ℝ) := mul_pos ht.1 (by norm_num)
      simp only [v, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos hi]
      linarith
  refine isSignClosed_coordinateForms
    (fun y hy => tetrahedraSpace_subset_stdSimplex (hDX hy).1) fun y hy z hz h => ?_
  obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.1 (closure_minimal hsub hclosed (hcl hy))
  exact (Finset.mem_filter.1 hS).2 (hf.2 ⟨hz, fun i hi => (hf.1 hyS).2 i (h i hi)⟩)

open scoped Classical in
/-- A point of the marked faces off their open part is on an edge. -/
theorem card_support_le_two
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    (hG : ∀ f ∈ G, f.card ≤ 3) {p : Fin (d.1 + 1) → ℝ}
    (hp : p ∈ Subtype.val '' scarSet d G \ faceInterior d G) :
    (Finset.univ.filter fun i => p i ≠ 0).card ≤ 2 := by
  obtain ⟨⟨q, hq, rfl⟩, hout⟩ := hp
  by_contra hlt
  obtain ⟨s, hs, hqs⟩ := hq
  have hall : ∀ i ∈ s, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 := fun i hi => by
    rw [← Finset.eq_of_subset_of_card_le
      (fun j hj => hqs j (Finset.mem_filter.1 hj).2) ((hG s hs).trans (not_le.1 hlt))] at hi
    exact (Finset.mem_filter.1 hi).2
  refine hout ⟨q, ⟨⟨s, hs, hqs⟩, ?_⟩, rfl⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun i => eventually_imp_distrib_left.2
      fun hi : i ∈ s => ((continuous_apply i).comp
        continuous_subtype_val).continuousAt.eventually_ne (hall i hi)), self_mem_nhdsWithin]
    with r hr hrb
  obtain ⟨S, hS3, hrS, -⟩ := exists_face_of_mem_boundary hM hrb
  have hs3 : 3 ≤ s.card :=
    (not_le.1 hlt : 2 < _).trans_le
      (Finset.card_le_card fun j hj => hqs j (Finset.mem_filter.1 hj).2)
  exact ⟨s, hs, fun i hi =>
    (Finset.eq_of_subset_of_card_le (fun j hj => hrS j (hr j hj)) (hS3.le.trans hs3)).symm ▸
      hrS i hi⟩

/-- The numeral of the disc. -/
theorem hull_count_le (t n : ℕ) :
    2 ^ 2 ^ (n + 1) * 200 ^ 12 ≤ iteratedExp 2 (t + n + 10) := by
  have h1 : 2 ^ (n + 1) + 96 ≤ 2 ^ (t + n + 10) := by
    have h10 : 2 ^ (n + 10) = 512 * 2 ^ (n + 1) := by
      rw [show n + 10 = 9 + (n + 1) by omega, pow_add]
      norm_num
    have := Nat.one_le_two_pow (n := n + 1)
    have := Nat.pow_le_pow_right two_pos (show n + 10 ≤ t + n + 10 by omega)
    omega
  have h96 : (200 : ℕ) ^ 12 ≤ 2 ^ 96 := by norm_num
  simp only [iteratedExp, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  calc 2 ^ 2 ^ (n + 1) * 200 ^ 12 ≤ 2 ^ 2 ^ (n + 1) * 2 ^ 96 := Nat.mul_le_mul_left _ h96
    _ = 2 ^ (2 ^ (n + 1) + 96) := (pow_add _ _ _).symm
    _ ≤ 2 ^ 2 ^ (t + n + 10) := Nat.pow_le_pow_right two_pos h1

open scoped Classical in
/-- **A bounded disc for a circle null in the boundary.** -/
theorem exists_disc_of_boundary_null
    (hM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d))
    (hG : ∀ f ∈ G, f.card ≤ 3)
    (hbd : scarSet d G ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    (hclosure : Subtype.val '' scarSet d G ⊆ closure (faceInterior d G))
    (hcircle : ∃ (k : ℕ) (r : Fin k → C(Circle, Fin (d.1 + 1) → ℝ)),
      (∀ i, IsEmbedding (r i)) ∧ Pairwise (fun i j => Disjoint (range (r i)) (range (r j))) ∧
      Subtype.val '' scarSet d G \ faceInterior d G = ⋃ i, range (r i))
    (c : C(Circle, faceInterior d G)) (hc : IsEmbedding c)
    (hess : ¬ ((⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
      C(faceInterior d G, Subtype.val '' scarSet d G)).comp c).Nullhomotopic)
    (c' : C(Circle, manifoldBoundary 3 (tetrahedraSpace d)))
    (hc' : ∀ t, ((c' t).1 : Fin (d.1 + 1) → ℝ) = c t) (hnull : c'.Nullhomotopic) :
    ∃ (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
      (Q : Fin m → Fin 4 → Fin (d.1 + 1) → ℝ),
      IsPLDiscIn (tetrahedraSpace d) (faceInterior d G) j ∧
      IsEssential (faceInterior d G)
        (⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
          C(faceInterior d G, Subtype.val '' scarSet d G)) (j '' plSphere 1) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i)) ∧
      m ≤ iteratedExp 2 ((tetraList d).length + d.1 + 10) := by
  set K₀ := spanComplex (memberSets d)
  have hK₀ : K₀.faces.Finite := finite_faces_spanComplex
  have hsp : K₀.space = tetrahedraSpace d := space_spanComplex_members
  have hKX : IsPLManifoldSet 3 K₀.space := hsp ▸ isPLManifoldSet_tetrahedraSpace hM
  set X := plBoundary 3 K₀.space with hXdef
  have hXT : X = plBoundary 3 (tetrahedraSpace d) := by rw [hXdef, hsp]
  have hXb : X = Subtype.val '' manifoldBoundary 3 (tetrahedraSpace d) :=
    hXT.trans (plBoundary_tetrahedraSpace hM)
  have hXp := (isTopologicalManifold_plBoundary hKX).2
  -- the marked faces are a surface
  set S := Subtype.val '' scarSet d G with hSdef
  have hIS : faceInterior d G ⊆ S := faceInterior_subset
  have hSX : S ⊆ X := hXb ▸ image_mono hbd
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hSc : IsCompact S := by
    refine (IsClosed.isCompact ?_).image continuous_subtype_val
    have e : scarSet d G =
        ⋃ s ∈ G, ⋂ i ∈ sᶜ, {p : tetrahedraSpace d | (p : Fin (d.1 + 1) → ℝ) i = 0} := by
      ext p
      simp only [scarSet, mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_compl, exists_prop]
      exact exists_congr fun s => and_congr_right fun _ => forall_congr' fun i => not_imp_comm
    exact e ▸ isClosed_biUnion_finset fun s _ => isClosed_biInter fun i _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hIo : IsOpen (Subtype.val ⁻¹' (faceInterior d G) : Set X) := by
    obtain ⟨U, hU, hIU⟩ := exists_isOpen_faceInterior hbd
    convert hU.preimage (continuous_subtype_val (p := (· ∈ X))) using 1
    ext y
    simp [hIU, ← hXb]
  have hmax : ∀ y ∈ S, (∀ᶠ z in 𝓝[X] y, z ∈ S) → y ∈ faceInterior d G := by
    rintro _ ⟨p, hp, rfl⟩ h
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    have ht : Tendsto (Subtype.val : tetrahedraSpace d → _)
        (𝓝[manifoldBoundary 3 (tetrahedraSpace d)] p) (𝓝[X] p.1) :=
      continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
        (hXb ▸ mapsTo_image _ _)
    filter_upwards [ht.eventually h] with q hq
    exact Subtype.val_injective.mem_set_image.1 hq
  obtain ⟨k, r, hr, hrdisj, hfr⟩ := hcircle
  obtain ⟨hSm, hSbd⟩ := isTopologicalManifoldWithBoundary_of_frontier_circles hXp hSX
    hSc.isClosed hIS hIo hmax hclosure hr hrdisj hfr
  -- the component of the circle
  set x := (c 1 : Fin (d.1 + 1) → ℝ)
  have hxS : x ∈ S := hIS (c 1).2
  set A := connectedComponentIn S x
  have hAS : A ⊆ S := connectedComponentIn_subset S x
  have hAn : IsConnected A := isConnected_connectedComponentIn_iff.2 hxS
  have hAc : IsCompact A :=
    hSc.of_isClosed_subset (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hSc.isClosed x)
      hAS
  have hAm : IsTopologicalManifoldWithBoundary 2 A := hSm.connectedComponentIn hxS
  have hcA : ∀ z, (c z : Fin (d.1 + 1) → ℝ) ∈ A := fun z =>
    (isPreconnected_range (continuous_subtype_val.comp c.continuous)).subset_connectedComponentIn
      ⟨1, rfl⟩ (range_subset_iff.2 fun z => hIS (c z).2) ⟨z, rfl⟩
  set C := Subtype.val '' manifoldBoundary 2 A with hCdef
  have hCS : C ⊆ S \ faceInterior d G := by
    rintro _ ⟨q, hq, rfl⟩
    exact hSbd ⟨_, (mem_manifoldBoundary_iff_of_isOpenEmbedding
      (hSm.isOpenEmbedding_inclusion_component hxS) q).2 hq, rfl⟩
  have hC2 : ∀ p ∈ C, (Finset.univ.filter fun i => p i ≠ 0).card ≤ 2 := fun p hp =>
    card_support_le_two hM hG (hCS hp)
  have hedge : C ⊆ ⋃ e ∈ {e ∈ K₀.faces | e.card ≤ 2}, convexHull ℝ (e : Set _) := fun p hp => by
    set u := Finset.univ.filter fun i => p i ≠ 0
    have hpT : p ∈ tetrahedraSpace d := hsp ▸ (hSX (hAS (image_val_subset hp))).1
    obtain ⟨l, hl, hp1, hp0⟩ := mem_iUnion₂.1 hpT
    have hpu : p ∈ openFace (u.map unitVertex) :=
      mem_openFace_unitVertex_iff.2 ⟨hp1, fun i => by simp [u]⟩
    refine mem_biUnion (x := u.map unitVertex)
      ⟨map_mem_faces_spanComplex.2 ⟨?_, _, ⟨l, hl, rfl⟩, fun i hi => ?_⟩, ?_⟩
      (openFace_subset_convexHull _ hpu)
    · by_contra h
      have h1 := hp1.2
      rw [Finset.sum_eq_zero fun i _ => not_not.1 fun hi =>
        h ⟨i, by simp [u, hi]⟩] at h1
      exact zero_ne_one h1
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        not_not.1 fun h => (Finset.mem_filter.1 hi).2 (hp0 i fun h' => h (by simpa using h'))⟩
    · rw [Finset.card_map]
      exact hC2 p hp
  -- the circle is not null through anything contractible
  have hno : ∀ {P : Type} [TopologicalSpace P] [ContractibleSpace P] (a : C(Circle, P))
      (b : C(P, S)), (∀ z, (b (a z) : Fin (d.1 + 1) → ℝ) = c z) → False := fun {P} _ _ a b h => by
    refine hess ?_
    convert ((id_nullhomotopic P).comp_right b).comp_left a using 1
    exact ContinuousMap.ext fun z => Subtype.ext (h z).symm
  have hnc : ¬ ContractibleSpace A := fun _ =>
    hno ⟨fun z => (⟨_, hcA z⟩ : A), by fun_prop⟩ ⟨inclusion hAS, continuous_inclusion _⟩
      fun _ => rfl
  -- the disc of the circle in the boundary
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hFX : ∀ q, ((F q).1 : Fin (d.1 + 1) → ℝ) ∈ X := fun q =>
    hXb ▸ mem_image_of_mem _ (F q).2
  let F₁ : ℂ → X := fun z =>
    if hz : e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then ⟨_, hFX ⟨e z, hz⟩⟩
    else ⟨x, hSX hxS⟩
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff]
  have hF₁ : ContinuousOn F₁ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : closedBall (0 : ℂ) 1 =>
      (⟨_, hFX ⟨e z, hmem z z.2⟩⟩ : X)) (by fun_prop) fun z => ?_
    simp only [domRestrict_apply, F₁, dif_pos (hmem z z.2)]
  have hF₁c : ∀ z : Circle, (F₁ z : Fin (d.1 + 1) → ℝ) = c z := fun z => by
    simp only [F₁, dif_pos (hmem _ (mem_closedBall_zero_iff.2 z.norm_coe.le))]
    exact (congrArg (fun q => (q.1 : Fin (d.1 + 1) → ℝ)) (hF z _)).trans (hc' z)
  obtain ⟨g₁, hg₁, hg₁r⟩ := exists_isDiscMap_of_injOn_sphere hXp hF₁ fun z hz w hw h => by
    have := congrArg Subtype.val h
    rw [hF₁c ⟨z, hz⟩, hF₁c ⟨w, hw⟩] at this
    exact congrArg Subtype.val (hc.injective (Subtype.ext this))
  set g : ℂ → Fin (d.1 + 1) → ℝ := Subtype.val ∘ g₁
  have hg : IsDiscMap g := ⟨continuous_subtype_val.comp_continuousOn hg₁.continuousOn,
    fun a ha b hb h => hg₁.injOn ha hb (Subtype.ext h)⟩
  have hgX : MapsTo g (closedBall 0 1) X := fun z _ => (g₁ z).2
  have hgr : g '' sphere 0 1 = range fun z => (c z : Fin (d.1 + 1) → ℝ) := by
    rw [image_comp, hg₁r, ← image_comp]
    ext y
    exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, (hF₁c ⟨z, hz⟩).symm.trans h⟩,
      fun ⟨z, h⟩ => ⟨z, z.2, (hF₁c z).trans h⟩⟩
  have hball : IsPreconnected (g '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g (hg.continuousOn.mono ball_subset_closedBall)
  have hdense : g '' closedBall 0 1 ⊆ closure (g '' ball 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact ContinuousOn.image_closure (by rw [closure_ball _ one_ne_zero]; exact hg.continuousOn)
  -- it meets the edge of the component
  obtain ⟨W₁, hW₁, hW₁e⟩ := exists_isOpen_inter_eq_interior hXp (hAS.trans hSX)
  obtain ⟨p, hpg, hpC⟩ : ∃ p ∈ g '' ball 0 1, p ∈ C := by
    by_contra hoff
    have hxc : x ∈ closure (g '' ball 0 1) :=
      hdense (image_mono sphere_subset_closedBall (hgr.superset ⟨1, rfl⟩))
    have hxW : x ∈ W₁ := by
      refine (hW₁e.superset ⟨⟨x, hcA 1⟩, not_not.1 fun h => ?_, rfl⟩).2
      exact (hCS ⟨_, h, rfl⟩).2 (c 1).2
    obtain ⟨v, hvW, hv⟩ := mem_closure_iff.1 hxc W₁ hW₁ hxW
    by_cases hsubA : g '' ball 0 1 ⊆ A
    · have hallA : g '' closedBall 0 1 ⊆ A :=
        hdense.trans (closure_minimal hsubA hAc.isClosed)
      have hcB : ∀ z, (c z : Fin (d.1 + 1) → ℝ) ∈ g '' closedBall 0 1 := fun z =>
        image_mono sphere_subset_closedBall (hgr.superset ⟨z, rfl⟩)
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
      exact hno (P := closedBall (0 : ℂ) 1)
        ⟨fun z => ⟨invFunOn g (closedBall 0 1) (c z), invFunOn_mem (hcB z)⟩,
          ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn
            ).comp_continuous (continuous_subtype_val.comp c.continuous) hcB).subtype_mk _⟩
        ⟨fun z => ⟨g z, hAS (hallA (mem_image_of_mem g z.2))⟩,
          (hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _⟩
        fun z => invFunOn_eq (hcB z)
    obtain ⟨w, hw, hwA⟩ := not_subset.1 hsubA
    obtain ⟨u, hu, huW, huA⟩ := hball W₁ Aᶜ hW₁ hAc.isClosed.isOpen_compl
      (fun u hu => (em (u ∈ A)).imp (fun huA => (hW₁e.superset ⟨⟨u, huA⟩,
        not_not.1 fun h => hoff ⟨u, hu, ⟨_, h, rfl⟩⟩, rfl⟩).2) id)
      ⟨v, hv, hvW⟩ ⟨w, hw, hwA⟩
    obtain ⟨q, -, hq⟩ := hW₁e.subset ⟨(image_mono ball_subset_closedBall).trans
      hgX.image_subset hu, huW⟩
    exact huA (hq ▸ q.2)
  -- its border circle is null in the boundary
  obtain ⟨i, hpi⟩ := mem_iUnion.1 (hfr.subset (hCS hpC))
  have hrS : range (r i) ⊆ S \ faceInterior d G :=
    hfr.symm ▸ subset_iUnion (fun i => range (r i)) i
  have hrA : range (r i) ⊆ A := by
    have h := (isPreconnected_range (r i).continuous).subset_connectedComponentIn hpi
      (hrS.trans sdiff_subset)
    rwa [← connectedComponentIn_eq (image_val_subset hpC)] at h
  have hrC : range (r i) ⊆ C := fun q hq => by
    refine ⟨⟨q, hrA hq⟩, fun hint => (hrS hq).2 (hmax q (hAS (hrA hq)) ?_), rfl⟩
    filter_upwards [inter_mem_nhdsWithin X
      (hW₁.mem_nhds (hW₁e.superset ⟨_, hint, rfl⟩).2)] with z hz
    obtain ⟨o, -, rfl⟩ := hW₁e.subset hz
    exact hAS o.2
  have hrball : range (r i) ⊆ g '' ball 0 1 :=
    (hg.subset_or_disjoint_of_disjoint_rim hXp hgX (isPreconnected_range (r i).continuous)
      ((hrS.trans sdiff_subset).trans hSX) (disjoint_left.2 fun q hq hqs => by
        obtain ⟨z, rfl⟩ := hgr.subset hqs
        exact (hrS hq).2 (c z).2)).resolve_right fun h =>
      disjoint_left.1 h hpi (image_mono ball_subset_closedBall hpg)
  let γ : C(Circle, X) := ⟨fun z => ⟨r i z, hSX (hrS (mem_range_self z)).1⟩,
    (r i).continuous.subtype_mk _⟩
  have hγ : γ.Nullhomotopic := by
    have hrB : ∀ z, r i z ∈ g '' closedBall 0 1 := fun z =>
      image_mono ball_subset_closedBall (hrball (mem_range_self z))
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let a : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => ⟨invFunOn g (closedBall 0 1) (r i z), invFunOn_mem (hrB z)⟩,
        ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn
          ).comp_continuous (r i).continuous hrB).subtype_mk _⟩
    let b : C(closedBall (0 : ℂ) 1, X) := ⟨fun z => g₁ z,
      hg₁.continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩
    convert ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right b).comp_left a using 1
    exact ContinuousMap.ext fun z => Subtype.ext (invFunOn_eq (hrB z)).symm
  -- the disc of the boundary
  obtain ⟨j, W, ρ, hjpl, hjinj, hjX, hW, hoff, hρess, hDcl, hDP⟩ :=
    exists_rim_disc hK₀ hKX (hAS.trans hSX) hAc hAn hAm hnc hedge γ
      (fun a b h => (hr i).injective (congrArg Subtype.val h))
      (fun z => hrC (mem_range_self z)) hγ
  have hDs : Canon.IsSignClosed (coordinateForms (d.1 + 1)) (j '' plBall 2) :=
    isSignClosed_of_off_edges hM hC2
      ((isCompact_plBall 2).image_of_continuousOn hjpl.1).isClosed (hXT ▸ hjX) hDcl (hXT ▸ hDP)
  -- pushed in
  have hUb : Bornology.IsBounded (tetrahedraSpace d) :=
    (isCompact_iff_compactSpace.2 inferInstance).isBounded
  set K := signComplex (coordinateForms (d.1 + 1)) (tetrahedraSpace d)
  have hspK : K.space = tetrahedraSpace d :=
    isSignClosed_coordinateForms_space.space_signComplex hUb
  have hKm : IsPLManifoldSet 3 K.space := hspK.symm ▸ isPLManifoldSet_tetrahedraSpace hM
  have hXK : X = plBoundary 3 K.space := by rw [hXT, hspK]
  obtain ⟨h, j', -, hj', hess', P, hoffD⟩ := exists_pushed_piece hKm
    (R := X ∩ W) ⟨W, hW, by rw [hXK]⟩
    (Or.inr ⟨hjpl, hjinj, hXK ▸ hjX⟩) hDs ρ hρess
  have hrim : ∀ y ∈ j' '' plSphere 1, ∃ hy : y ∈ X ∩ W,
      y ∈ faceInterior d G ∧ (ρ ⟨y, hy⟩ : Fin (d.1 + 1) → ℝ) = y := fun y hy => by
    obtain ⟨s, hs, hys⟩ := P.exists_mem_faces (image_mono (plSphere_subset_plBall 1) hy)
    obtain ⟨hsK, hsc, -⟩ := P.mem_faces.1 hs
    obtain ⟨⟨hyA, hyn⟩, hρy⟩ := hoff ⟨y, hj'.rim_subset hy⟩
      fun h => disjoint_left.1 (hoffD s hsK hsc).2 hys h
    refine ⟨hj'.rim_subset hy, hmax y (hAS hyA) ?_, hρy⟩
    filter_upwards [inter_mem_nhdsWithin X
      (isClosed_closure.isOpen_compl.mem_nhds hyn)] with z hz
    exact hAS (by_contra fun h => hz.2 (subset_closure ⟨hz.1, h⟩))
  have hrimI : j' '' plSphere 1 ⊆ faceInterior d G := fun y hy => (hrim y hy).2.1
  have hess₁ : IsEssential (faceInterior d G)
      (⟨inclusion hIS, continuous_inclusion _⟩ : C(faceInterior d G, S)) (j' '' plSphere 1) := by
    refine ⟨hrimI, fun ⟨y, ⟨H⟩⟩ => ?_⟩
    obtain ⟨hsub, hρn⟩ := hess'
    have hconn := isConnected_image_plSphere hj'.isPiecewiseAffineOn
    have : PreconnectedSpace (j' '' plSphere 1) := Subtype.preconnectedSpace hconn.2
    obtain ⟨q₀, hq₀⟩ := hconn.1
    have hAeq : A = connectedComponentIn S q₀ := connectedComponentIn_eq (by
      obtain ⟨hy, -, hρy⟩ := hrim q₀ hq₀
      exact hρy ▸ (ρ ⟨q₀, hy⟩).2)
    have hHA : ∀ q, (H q : Fin (d.1 + 1) → ℝ) ∈ A := fun q => hAeq ▸
      (isPreconnected_range (f := fun q => (H q : Fin (d.1 + 1) → ℝ))
        (by fun_prop)).subset_connectedComponentIn ⟨(0, ⟨q₀, hq₀⟩), by simp⟩
          (range_subset_iff.2 fun q => (H q).2) ⟨q, rfl⟩
    exact hρn ⟨⟨y, by simpa using hHA (1, ⟨q₀, hq₀⟩)⟩, ⟨{
      toFun := fun q => ⟨H q, hHA q⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun q => Subtype.ext (by
        simp only [ContinuousMap.Homotopy.apply_zero]
        exact ((hrim q q.2).2.2).symm)
      map_one_left := fun q => Subtype.ext (by simp) }⟩⟩
  -- few hulls
  have h4 : ∀ s ∈ K.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨U, f, hf, hyU⟩ := hKm y (openFace_subset_space hs hy)
    exact card_le P.finite hf hy hyU hs subset_rfl
  obtain ⟨m, hm, Q, hQ⟩ := exists_hulls_of_isZeroPiece P h4
    (card_faces_coordinateForms_le tetrahedraSpace_subset_stdSimplex P.finite)
  refine ⟨j', m, Q, ⟨hj'.isPiecewiseAffineOn, hj'.injOn, hspK ▸ hj'.mapsTo,
    hspK ▸ hj'.inter_plBoundary, hrimI⟩, hess₁, hQ, hm.trans (hull_count_le _ _)⟩

end LowDimensionalTopology.Tower
