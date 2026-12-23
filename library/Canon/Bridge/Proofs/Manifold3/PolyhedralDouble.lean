/-
Doubles of smoothly triangulated polyhedral three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Secant
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Straight
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Doubles of smoothly triangulated polyhedra

A polyhedral three-manifold has a smooth structure in which a subdivision is smoothly immersed.
Diffeomorphisms keep the regularity of a complex in the charts of a manifold with boundary.  A
complex onto such a manifold, in which the boundary is a polyhedron, gives a complex onto a double
of the manifold: two graphs, over the polyhedron, of a height which vanishes on the boundary.

## Main results

* `Manifold3.exists_smoothStructure_complex`: the smooth structure.
* `Manifold3.exists_strictWithin_diffeomorph`: regularity after a diffeomorphism.
* `Manifold3.exists_doubledComplex`: the complex onto the double.
-/

open Set Function Filter Topology Geometry Geometry.SimplicialComplex Canon
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The chain rule for strict differentials within sets. -/
theorem strictWithin_comp_within {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → F}
    {g : F → G} {A : E →L[ℝ] F} {B : F →L[ℝ] G} {S : Set E} {T : Set F} {x : E}
    (hu : StrictWithin u A S x) (hg : StrictWithin g B T (u x)) (hx : x ∈ S) (hm : MapsTo u S T) :
    StrictWithin (fun y => g (u y)) (B.comp A) S x := by
  have hc : Tendsto u (𝓝[S] x) (𝓝[T] u x) := (hu.continuousWithinAt hx).tendsto_nhdsWithin hm
  exact HasFDerivAtFilter.comp hg hu (hc.prodMap hc)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact polyhedral three-manifold has a smooth structure in which a subdivision is mapped
to it regularly on every face. -/
theorem exists_smoothStructure_complex {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hne : K.space.Nonempty) (hM : TopManifold.IsTopologicalManifold 3 K.space) :
    ∃ (cs : ChartedSpace (EuclideanHalfSpace 3) K.space) (R : SimplicialComplex ℝ E)
      (f : E → K.space),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ K.space ∧ R.faces.Finite ∧ R.space = K.space ∧
        (∀ x : K.space, f x = x) ∧
        ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set E),
          ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin 3),
            StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A (convexHull ℝ (s : Set E)) x ∧
              ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0 := by
  classical
  have : Nonempty K.space := hne.to_subtype
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 (hK.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have := hM.toOther.locallyCompactSpace
  let f : E → K.space := fun y => if hy : y ∈ K.space then ⟨y, hy⟩ else Classical.arbitrary _
  have hf : ∀ x : K.space, f x = x := fun x => dif_pos x.2
  have hbij : BijOn f K.space univ := ⟨mapsTo_univ _ _, fun a ha b hb h => by
      rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at h
      exact congrArg Subtype.val h, fun p _ => ⟨p, p.2, hf p⟩⟩
  have hcont : ContinuousOn f K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_id.congr fun y => (hf y).symm
  obtain ⟨R, W, P, side, hR, hWf, hWw, hP, hside, hb⟩ := exists_vertexMaps hbij
    (fun s hs => hcont.mono (K.convexHull_subset_space hs))
    (fun C _ => hK.subset fun s hs => hs.1) hM.toOther.exists_chart
  have hRfin : R.faces.Finite := (hK.biUnion fun t ht => hR.2.2 t ht).subset fun σ hσ => by
    obtain ⟨t, ht, hσt⟩ := hR.2.1 σ hσ
    exact mem_iUnion₂.2 ⟨t, ht, hσ, hσt⟩
  have hcontR : ContinuousOn f R.space := hR.1.symm ▸ hcont
  obtain ⟨cs, hcs, himm⟩ := P.exists_smoothStructure_halfSpace_immersion hM
    (fun σ hσ => hcontR.mono (R.convexHull_subset_space hσ)) hWf hWw hP hside hb
  let := cs
  refine ⟨cs, R, f, hcs, hRfin, hR.1, hf, fun s hs x hx => ?_⟩
  obtain ⟨g, U, hU, hg, hge, hinj⟩ := himm s hs ⟨x, R.convexHull_subset_space hs hx⟩ hx
  refine ⟨fderiv ℝ g x, ?_, hinj⟩
  refine StrictWithin.congr_of_eqOn (u := g) (HasFDerivAtFilter.mono
    ((hg.contDiffAt hU).hasStrictFDerivAt (by simp)) ?_) (inter_mem_nhdsWithin _ hU)
    fun y hy => ((hge ⟨y, R.convexHull_subset_space hs hy.1⟩ ⟨hy.2, hy.1⟩).2).symm
  exact (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans nhds_prod_eq.ge

section Diffeomorph

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- A diffeomorphism keeps strict differentiability in the charts of manifolds with boundary and
kills no direction. -/
theorem exists_strictWithin_diffeomorph (G : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) {f : E → M} {S : Set E} {x : E}
    (hx : x ∈ S) (hc : ContinuousWithinAt f S x) {A : E →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A S x) :
    ∃ B : E →L[ℝ] EuclideanSpace ℝ (Fin 3),
      StrictWithin (fun y => extChartAt (𝓡∂ 3) (G (f x)) (G (f y))) B S x ∧
        ∀ w, B w = 0 → A w = 0 := by
  set p := f x
  set y₀ := extChartAt (𝓡∂ 3) p p
  set T := extChartAt (𝓡∂ 3) (G p) ∘ G ∘ (extChartAt (𝓡∂ 3) p).symm with hTdef
  set T' := extChartAt (𝓡∂ 3) p ∘ G.symm ∘ (extChartAt (𝓡∂ 3) (G p)).symm with hT'def
  have hy₀ : y₀ ∈ range (𝓡∂ 3) := mem_range_self _
  have hTy : T y₀ = extChartAt (𝓡∂ 3) (G p) (G p) := by
    simp only [T, comp_apply, y₀, extChartAt_to_inv]
  have hTm : MapsTo T (range (𝓡∂ 3)) (range (𝓡∂ 3)) := fun y _ => mem_range_self _
  have hT : ContDiffWithinAt ℝ ∞ T (range (𝓡∂ 3)) y₀ := (contMDiffAt_iff.1 (G.contMDiff p)).2
  have hT' : ContDiffWithinAt ℝ ∞ T' (range (𝓡∂ 3)) (T y₀) := by
    have h := (contMDiffAt_iff.1 (G.symm.contMDiff (G p))).2
    rw [G.symm_apply_apply] at h
    rwa [hTy]
  obtain ⟨B, hB, hBd⟩ := StrictWithin.of_contDiffWithinAt (ModelWithCorners.convex_range _) hy₀
    (hT.of_le (by simp))
  obtain ⟨B', -, hB'd⟩ := StrictWithin.of_contDiffWithinAt (ModelWithCorners.convex_range _)
    (hTm hy₀) (hT'.of_le (by simp))
  have hinv : ∀ᶠ y in 𝓝[range (𝓡∂ 3)] y₀, T' (T y) = y := by
    have h₁ : Tendsto (extChartAt (𝓡∂ 3) p).symm (𝓝[range (𝓡∂ 3)] y₀) (𝓝 p) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 3) p).tendsto
      rw [extChartAt_to_inv] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) p,
      (G.continuous.continuousAt.tendsto.comp h₁).eventually
        (extChartAt_source_mem_nhds (I := 𝓡∂ 3) (G p))] with y hy hy'
    have hy'' : G ((extChartAt (𝓡∂ 3) p).symm y) ∈ (extChartAt (𝓡∂ 3) (G p)).source := hy'
    simp only [T, T', comp_apply, (extChartAt (𝓡∂ 3) (G p)).left_inv hy'', G.symm_apply_apply,
      (extChartAt (𝓡∂ 3) p).right_inv hy]
  have hid : B'.comp B = ContinuousLinearMap.id ℝ _ :=
    ((𝓡∂ 3).uniqueDiffOn y₀ hy₀).eq
      ((hB'd.comp y₀ hBd hTm).congr_of_eventuallyEq (hinv.mono fun y hy => hy.symm)
        (mem_of_mem_nhdsWithin hy₀ hinv).symm) (hasFDerivWithinAt_id y₀ _)
  refine ⟨B.comp A, StrictWithin.congr_of_eqOn
    (strictWithin_comp_within hA hB hx fun y _ => mem_range_self _)
    (hc.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := 𝓡∂ 3) p)) fun y hy => ?_,
    fun w hw => ?_⟩
  · simp only [T, comp_apply, (extChartAt (𝓡∂ 3) p).left_inv hy]
  · have h := congrArg (fun L : _ →L[ℝ] _ => L (A w)) hid
    simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq] at h
    rw [← h, show B (A w) = 0 from hw, map_zero]

end Diffeomorph

variable [FiniteDimensional ℝ E] {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {D : Type} [TopologicalSpace D] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝔄 : Set (OpenPartialHomeomorph D F)}

/-- **The complex onto the double.** A regular complex onto a manifold with boundary, in which the
preimage of the boundary is a polyhedron, gives a complex of class `C¹` onto a double, whose first
projection is that of the given complex and over which the polyhedron lifts piecewise affinely to
the first copy. -/
theorem exists_doubledComplex {R : SimplicialComplex ℝ E} (hR : R.faces.Finite) {f : E → N}
    (hinj : InjOn f R.space) (hcont : ContinuousOn f R.space) (himg : f '' R.space = univ)
    (hreg : ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin 3),
        StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A (convexHull ℝ (s : Set E)) x ∧
          ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0)
    {Q : Set E} (hQ : IsCompactPolyhedron Q) (hQR : Q ⊆ R.space)
    (hQb : ∀ x ∈ R.space, x ∈ Q ↔ f x ∈ (𝓡∂ 3).boundary N) {i j : N → D} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hun : range i ∪ range j = univ)
    (hmeet : range i ∩ range j = i '' (𝓡∂ 3).boundary N)
    (heq : ∀ x ∈ (𝓡∂ 3).boundary N, i x = j x)
    (hsheets : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      (K : SimplicialComplex ℝ E') (f : E' → N), K.faces.Finite → InjOn f K.space →
      ContinuousOn f K.space →
      (∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E'), ∃ A : E' →L[ℝ] EuclideanSpace ℝ (Fin 3),
        StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A (convexHull ℝ (s : Set E')) x ∧
          ∀ w ∈ vectorSpan ℝ (s : Set E'), A w = 0 → w = 0) →
      IsC1Complex 𝔄 K (i ∘ f) ∧ IsC1Complex 𝔄 K (j ∘ f)) :
    ∃ (K : SimplicialComplex ℝ (E × ℝ)) (h : E × ℝ → D) (ρ : E → ℝ),
      IsC1Complex 𝔄 K h ∧ h '' K.space = univ ∧
        IsCellUnion K ((fun x => (x, (0 : ℝ))) '' Q) ∧
        h '' ((fun x => (x, (0 : ℝ))) '' Q) = i '' (𝓡∂ 3).boundary N ∧
        IsPiecewiseAffineOn (fun x => (x, ρ x)) R.space ∧
        (∀ x ∈ R.space, (x, ρ x) ∈ K.space ∧ h (x, ρ x) = i (f x)) ∧
        ∀ p ∈ K.space, p.1 ∈ R.space ∧ (h p ∈ range i → p = (p.1, ρ p.1)) := by
  classical
  -- a height which vanishes exactly on the polyhedron
  obtain ⟨R₁, hR₁, hR₁R, hfull₁⟩ := CommonTriangulation.exists_triangulation
    ⟨R, hR, rfl⟩ (B := fun _ : Unit => Q) (fun _ => hQ) fun _ => hQR
  set ρ : E → ℝ := vertexMap R₁ fun v => if v ∈ Q then 0 else 1 with hρdef
  let lift : Bool → E → E × ℝ := fun b x => (x, bif b then ρ x else -ρ x)
  have hρ0 : ∀ x ∈ R.space, 0 ≤ ρ x ∧ (ρ x = 0 ↔ x ∈ Q) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace R₁ (hR₁R.symm ▸ hx)
    have hxh := openFace_subset_convexHull s hxs
    rw [hρdef, vertexMap_eq_sum hs hxh]
    have hnn : ∀ v ∈ s, 0 ≤ bary R₁ v x • (if v ∈ Q then (0 : ℝ) else 1) := fun v _ =>
      smul_nonneg ((bary_spec hs hxh).1 v) (by split_ifs <;> norm_num)
    refine ⟨Finset.sum_nonneg hnn, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h
      refine (hfull₁ ()).subset (mem_biUnion (x := s) ⟨hs, fun v hv => ?_⟩ hxh)
      by_contra hvQ
      have := h v hv
      rw [if_neg hvQ, smul_eq_mul, mul_one] at this
      exact (bary_pos_iff hs hxs v).2 hv |>.ne' this
    · intro hxQ v hv
      obtain ⟨t, ⟨ht, htQ⟩, hxt⟩ := mem_iUnion₂.1 ((hfull₁ ()).symm.subset hxQ)
      rw [if_pos (htQ (face_subset_of_mem hs ht hxs hxt hv)), smul_zero]
  have hlift : ∀ b, IsPiecewiseAffineOn (lift b) R.space := by
    intro b
    rw [← hR₁R]
    refine (isPiecewiseAffineOn_vertexMap hR₁ fun v =>
      (v, bif b then (if v ∈ Q then (0 : ℝ) else 1) else -(if v ∈ Q then (0 : ℝ) else 1))).congr
      fun x hx => ?_
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    show lift b x = _
    rw [vertexMap_eq_sum ht hxt]
    simp only [lift, hρdef, vertexMap_eq_sum ht hxt]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact (bary_spec ht hxt).2.2.2.symm
    · rw [Prod.snd_sum]
      cases b <;> simp [Finset.sum_neg_distrib]
  -- the triangulation of the two graphs
  let B : Option (Bool × R.faces) → Set (E × ℝ) := fun o =>
    o.elim ((fun x => (x, (0 : ℝ))) '' Q) fun q => lift q.1 '' convexHull ℝ ((q.2 : Finset E) : Set E)
  have hseam : ∀ x ∈ Q, lift true x = (x, 0) := fun x hx => by
    simp [lift, (hρ0 x (hQR hx)).2.2 hx]
  have hB : ∀ o, IsCompactPolyhedron (B o) := by
    rintro (_ | ⟨b, t⟩)
    · show IsCompactPolyhedron ((fun x => (x, (0 : ℝ))) '' Q)
      rw [← image_congr hseam]
      exact GluingSpines.isCompactPolyhedron_image hQ ((hlift true).mono hQR)
    · exact GluingSpines.isCompactPolyhedron_image
        (GluingSpines.isCompactPolyhedron_convexHull t.1.finite_toSet)
        ((hlift b).mono (R.convexHull_subset_space t.2))
  have := hR.to_subtype
  obtain ⟨K, hK, hKsp, hfull⟩ := CommonTriangulation.exists_triangulation
    (GluingSpines.isCompactPolyhedron_iUnion hB) hB fun o => subset_iUnion B o
  have hcell : ∀ o, IsCellUnion K (B o) := fun o => by
    refine ⟨hKsp.symm ▸ subset_iUnion B o, fun s hs ⟨y, hy, hyB⟩ => ?_⟩
    obtain ⟨t, ⟨ht, htB⟩, hyt⟩ := mem_iUnion₂.1 ((hfull o).symm.subset hyB)
    exact (convexHull_mono (Finset.coe_subset.2 (face_subset_of_mem hs ht hy hyt))).trans
      fun z hz => (hfull o).subset (mem_biUnion (x := t) ⟨ht, htB⟩ hz)
  have hmem : ∀ b, ∀ x ∈ R.space, lift b x ∈ K.space := fun b x hx => by
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hKsp.symm ▸ mem_iUnion.2 ⟨some (b, ⟨t, ht⟩), x, hxt, rfl⟩
  have hpoint : ∀ p ∈ K.space, ∃ b, ∃ t ∈ R.faces, p ∈ lift b '' convexHull ℝ (t : Set E) := by
    intro p hp
    obtain ⟨o, hpo⟩ := mem_iUnion.1 (hKsp ▸ hp)
    rcases o with _ | ⟨b, t⟩
    · obtain ⟨x, hx, rfl⟩ := hpo
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hQR hx)
      exact ⟨true, t, ht, x, hxt, hseam x hx⟩
    · exact ⟨b, t, t.2, hpo⟩
  -- the map
  let h : E × ℝ → D := fun p => if 0 ≤ p.2 then i (f p.1) else j (f p.1)
  have hsheet : ∀ b, ∀ x ∈ R.space, h (lift b x) = (bif b then i else j) (f x) := by
    intro b x hx
    obtain ⟨h0, h1⟩ := hρ0 x hx
    cases b
    · show (if 0 ≤ -ρ x then i (f x) else j (f x)) = j (f x)
      split_ifs with hle
      · exact heq _ ((hQb x hx).1 (h1.1 (by linarith)))
      · rfl
    · exact if_pos h0
  have hproj : ∀ p ∈ K.space, p.1 ∈ R.space := fun p hp => by
    obtain ⟨b, t, ht, x, hx, rfl⟩ := hpoint p hp
    exact R.convexHull_subset_space ht hx
  have hfirst : ∀ p ∈ K.space, h p ∈ range i → p = (p.1, ρ p.1) := by
    intro p hp hpi
    obtain ⟨b, t, ht, x, hx, rfl⟩ := hpoint p hp
    cases b
    · have hxR := R.convexHull_subset_space ht hx
      rw [hsheet false x hxR] at hpi
      obtain ⟨z, hz, hze⟩ := hmeet.subset ⟨hpi, mem_range_self _⟩
      have hzx : z = f x := hj.injective ((heq z hz).symm.trans hze)
      simp [lift, (hρ0 x hxR).2.2 ((hQb x hxR).2 (hzx ▸ hz))]
    · rfl
  have hinjK : InjOn h K.space := by
    intro p hp q hq hpq
    by_cases hpi : h p ∈ range i
    · have hp' := hfirst p hp hpi
      have hq' := hfirst q hq (hpq ▸ hpi)
      rw [hp', hq'] at hpq ⊢
      rw [show h (p.1, ρ p.1) = _ from hsheet true _ (hproj p hp),
        show h (q.1, ρ q.1) = _ from hsheet true _ (hproj q hq)] at hpq
      rw [hinj (hproj p hp) (hproj q hq) (hi.injective hpq)]
    · have hneg : ∀ r ∈ K.space, h r ∉ range i → r = lift false r.1 ∧ h r = j (f r.1) := by
        intro r hr hri
        obtain ⟨b, t, ht, x, hx, rfl⟩ := hpoint r hr
        have hxR := R.convexHull_subset_space ht hx
        cases b
        · exact ⟨rfl, hsheet false x hxR⟩
        · exact absurd ⟨f x, (hsheet true x hxR).symm⟩ hri
      obtain ⟨hp', hpe⟩ := hneg p hp hpi
      obtain ⟨hq', hqe⟩ := hneg q hq (hpq ▸ hpi)
      rw [hp', hq', hinj (hproj p hp) (hproj q hq) (hj.injective (hpe.symm.trans (hpq.trans hqe)))]
  -- regularity on a face inside a graph
  have hface : ∀ s ∈ K.faces, ∃ b, ∃ t ∈ R.faces,
      convexHull ℝ (s : Set (E × ℝ)) ⊆ lift b '' convexHull ℝ (t : Set E) := by
    intro s hs
    obtain ⟨c, hc⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨b, t, ht, hct⟩ := hpoint c (openFace_subset_space hs hc)
    exact ⟨b, t, ht, (hcell (some (b, ⟨t, ht⟩))).convexHull_subset s hs ⟨c, hc, hct⟩⟩
  have hlocal : ∀ s ∈ K.faces, ∃ u : E × ℝ → D, EqOn h u (convexHull ℝ (s : Set (E × ℝ))) ∧
      ContinuousOn u (convexHull ℝ (s : Set (E × ℝ))) ∧
      ∃ K₁ : SimplicialComplex ℝ (E × ℝ), s ∈ K₁.faces ∧ IsC1Complex 𝔄 K₁ u := by
    intro s hs
    obtain ⟨b, t, ht, hst⟩ := hface s hs
    obtain ⟨K₁, hK₁, hK₁sp, hK₁mem⟩ := exists_subcomplex_subset hK (convexHull ℝ (s : Set (E × ℝ)))
    have hπ : ∀ p ∈ convexHull ℝ (s : Set (E × ℝ)),
        p.1 ∈ convexHull ℝ (t : Set E) ∧ p = lift b p.1 := fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hst hp
      exact ⟨hx, rfl⟩
    have htR := R.convexHull_subset_space ht
    have hu₁ : InjOn (f ∘ Prod.fst) K₁.space := fun p hp q hq hpq => by
      obtain ⟨hp1, hp2⟩ := hπ p (hK₁sp hp).2
      obtain ⟨hq1, hq2⟩ := hπ q (hK₁sp hq).2
      rw [hp2, hq2, hinj (htR hp1) (htR hq1) hpq]
    have hu₂ : ∀ S ⊆ convexHull ℝ (s : Set (E × ℝ)), ContinuousOn (f ∘ Prod.fst) S := fun S hS =>
      hcont.comp continuous_fst.continuousOn fun p hp => htR (hπ p (hS hp)).1
    have hreg₁ : ∀ v ∈ K₁.faces, ∀ p ∈ convexHull ℝ (v : Set (E × ℝ)),
        ∃ A : E × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
          StrictWithin (fun y => extChartAt (𝓡∂ 3) (f p.1) (f y.1)) A
            (convexHull ℝ (v : Set (E × ℝ))) p ∧
          ∀ w ∈ vectorSpan ℝ (v : Set (E × ℝ)), A w = 0 → w = 0 := by
      intro v hv p hp
      have hvs : convexHull ℝ (v : Set (E × ℝ)) ⊆ convexHull ℝ (s : Set (E × ℝ)) := fun y hy =>
        (hK₁sp (K₁.convexHull_subset_space hv hy)).2
      obtain ⟨A, hA, hAinj⟩ := hreg t ht p.1 (hπ p (hvs hp)).1
      refine ⟨A.comp (ContinuousLinearMap.fst ℝ E ℝ), strictWithin_comp_within
        (u := fun y : E × ℝ => y.1)
        (StrictWithin.of_affine (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _ p) hA hp
        fun y hy => (hπ y (hvs hy)).1, fun w hw h0 => ?_⟩
      obtain ⟨c, a, a', ha, ha', rfl⟩ :=
        exists_smul_sub_of_mem_vectorSpan (K₁.nonempty_of_mem_faces hv) hw
      have hw₁ : c • (a.1 - a'.1) ∈ vectorSpan ℝ (t : Set E) := Submodule.smul_mem _ _ (by
        rw [← vectorSpan_convexHull]
        exact vsub_mem_vectorSpan ℝ (hπ a (hvs ha)).1 (hπ a' (hvs ha')).1)
      rcases smul_eq_zero.1 (hAinj _ hw₁ h0) with rfl | he
      · rw [zero_smul]
      · rw [(hπ a (hvs ha)).2, (hπ a' (hvs ha')).2, sub_eq_zero.1 he, sub_self, smul_zero]
    obtain ⟨hCi, hCj⟩ := hsheets K₁ (f ∘ Prod.fst) hK₁ hu₁ (hu₂ _ fun p hp => (hK₁sp hp).2) hreg₁
    refine ⟨(bif b then i else j) ∘ f ∘ Prod.fst, fun p hp => ?_, ?_, K₁,
      hK₁mem s hs subset_rfl, ?_⟩
    · obtain ⟨hp1, hp2⟩ := hπ p hp
      rw [hp2, hsheet b p.1 (htR hp1)]
      rfl
    · cases b
      exacts [hj.continuous.comp_continuousOn (hu₂ _ subset_rfl),
        hi.continuous.comp_continuousOn (hu₂ _ subset_rfl)]
    · cases b
      exacts [hCj, hCi]
  have hcontK : ContinuousOn h K.space := by
    have := hK.to_subtype
    refine ((locallyFinite_of_finite fun s : K.faces => convexHull ℝ ((s : Finset (E × ℝ)) :
      Set (E × ℝ))).continuousOn_iUnion (fun s => s.1.finite_toSet.isClosed_convexHull ℝ)
      fun s => ?_).mono fun p hp => ?_
    · obtain ⟨u, hu, huc, -⟩ := hlocal s s.2
      exact huc.congr hu
    · obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hps⟩
  refine ⟨K, h, ρ, ⟨hK, hinjK, hcontK, fun φ hφ s hs x hx hxφ => ?_⟩, ?_, hcell none, ?_,
    hlift true, fun x hx => ⟨hmem true x hx, hsheet true x hx⟩,
    fun p hp => ⟨hproj p hp, hfirst p hp⟩⟩
  · obtain ⟨u, hu, -, K₁, hs₁, hC⟩ := hlocal s hs
    rw [hu hx] at hxφ
    obtain ⟨A, hA, hAinj⟩ := hC.strict φ hφ s hs₁ x hx hxφ
    exact ⟨A, hA.congr_of_eqOn self_mem_nhdsWithin fun y hy => congrArg φ (hu hy), hAinj⟩
  · refine eq_univ_of_forall fun q => ?_
    rcases hun.superset (mem_univ q) with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      obtain ⟨x, hx, rfl⟩ := himg.superset (mem_univ z)
    exacts [⟨lift true x, hmem true x hx, hsheet true x hx⟩,
      ⟨lift false x, hmem false x hx, hsheet false x hx⟩]
  · rw [image_image]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, (hQb x (hQR hx)).1 hx,
        ((congrArg h (hseam x hx)).symm.trans (hsheet true x (hQR hx))).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := himg.superset (mem_univ z)
      exact ⟨x, (hQb x hx).2 hz,
        (congrArg h (hseam x ((hQb x hx).2 hz))).symm.trans (hsheet true x hx)⟩

end Manifold3
