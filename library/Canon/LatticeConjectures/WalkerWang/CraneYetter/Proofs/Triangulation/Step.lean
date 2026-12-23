import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Merge
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Triangulation.Perturb
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Step

/-!
# Extending a complex of class `C¹` over a chart

The complex is moved to be affine in the next chart where the two overlap, and then merged with a
cube of the chart. The merge uses as coordinates the cube coordinates of finitely many cubes of the
complex and of the cube of the chart, each faded out to zero.

This generalises `Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Step`, which is smooth and over
three-space, to one derivative and any model with corners: the arguments are the same.

## Main results

* `LatticeConjectures.IsC1ComplexIn.exists_affine_near`: the complex, moved, is piecewise affine
  in the chart near the cube of radius two.
* `LatticeConjectures.IsC1ComplexIn.exists_extend_of_affine`: such a complex merges with the cube
  of the chart.
* `LatticeConjectures.IsC1ComplexIn.exists_extend`
-/

open Set Filter Geometry Metric
open scoped Manifold ContDiff Topology

namespace LatticeConjectures

open Canon

/-- A cube coordinate of a chart, faded out inside the domain and extended by zero, is
continuous. -/
theorem continuous_indicator_cubeChart {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    {U S : Set X} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) {ψ : X → Fin k → ℝ}
    (hψ : ContinuousOn ψ U) (hout : ∀ z ∈ U, z ∉ S → 2 ≤ ‖ψ z‖) (o : Option (Fin k)) :
    Continuous (U.indicator fun z ↦ cubeChart o (ψ z)) :=
  continuous_indicator_of_isCompact hU hS hSU
    ((isPiecewiseAffineOn_cubeChart o univ).1.comp hψ (mapsTo_univ _ _))
    fun z hz hzS ↦ cubeChart_of_two_le o (hout z hz hzS)

/-- A point with the faded cube coordinates of a point of the unit cube lies in the domain and has
that value there. -/
theorem mem_and_eq_of_indicator_cubeChart_eq {X : Type*} {k : ℕ} {U : Set X}
    {ψ : X → Fin k → ℝ} {z : X} {x : Fin k → ℝ} (hx : ‖x‖ ≤ 1)
    (h : ∀ o, U.indicator (fun w ↦ cubeChart o (ψ w)) z = cubeChart o x) :
    z ∈ U ∧ ψ z = x := by
  have hz : z ∈ U := by
    by_contra hz
    have h0 := h none
    rw [indicator_of_notMem hz, cubeChart_none hx] at h0
    exact zero_ne_one h0
  have h' : ∀ o, cubeChart o (ψ z) = cubeChart o x := fun o ↦
    (indicator_of_mem hz fun w ↦ cubeChart o (ψ w)).symm.trans (h o)
  have hn : ‖ψ z‖ ≤ 1 := norm_le_one_of_cubeChart_none ((h' none).trans (cubeChart_none hx))
  exact ⟨hz, funext fun j ↦ by rw [← cubeChart_some j hn, h', cubeChart_some j hx]⟩

/-- A function is piecewise affine if it is so on a closed set and vanishes off it. -/
theorem isPiecewiseAffineOn_of_eq_zero_or_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S W : Set E} {f : E → ℝ} (hS : IsClosed (S ∩ f ⁻¹' {0})) (hW : IsClosed W)
    (hcover : ∀ x ∈ S, f x ≠ 0 → x ∈ W) (hf : IsPiecewiseAffineOn f (S ∩ W)) :
    IsPiecewiseAffineOn f S := by
  refine isPiecewiseAffineOn_of_finite_cover
    (s := fun b : Bool ↦ bif b then W else S ∩ f ⁻¹' {0}) ?_ (fun x hx ↦ ?_) ?_
  · exact Bool.forall_bool.2 ⟨hS, hW⟩
  · by_cases h0 : f x = 0
    · exact mem_iUnion.2 ⟨false, hx, h0⟩
    · exact mem_iUnion.2 ⟨true, hcover x hx h0⟩
  · exact Bool.forall_bool.2 ⟨(isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ E (0 : ℝ)) _).congr fun x hx ↦ hx.2.2, hf⟩

/-- A compact set in an open set of a normed space has a `C¹` cut-off supported in the open set and
equal to one on a neighbourhood. -/
theorem exists_contDiff_cutoff {k : ℕ} {S Q : Set (Fin k → ℝ)} (hS : IsCompact S) (hQ : IsOpen Q)
    (hSQ : S ⊆ Q) :
    ∃ (β : (Fin k → ℝ) → ℝ) (V : Set (Fin k → ℝ)), ContDiff ℝ 1 β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Q ∧ IsOpen V ∧ S ⊆ V ∧ ∀ q ∈ V, β q = 1 := by
  obtain ⟨L, hL, hSL, hLQ⟩ := exists_compact_between hS hQ hSQ
  obtain ⟨β, hβ1, hβ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, Fin k → ℝ) (n := ⊤) hS.isClosed hSL
  have hβL : tsupport β ⊆ L :=
    closure_minimal (fun _ hq ↦ by_contra fun h ↦ hq (hβ0 _ h)) hL.isClosed
  obtain ⟨V, hV, hSV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hβ1
  exact ⟨β, V, β.contMDiff.contDiff.of_le (by simp),
    hL.of_isClosed_subset (isClosed_tsupport _) hβL, hβL.trans hLQ, hV, hSV, hV1⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] {d : ℕ}
  {φ : OpenPartialHomeomorph M (Fin d → ℝ)}

omit [ChartedSpace H M] in
/-- The image of a given open neighbourhood of a compact set covers that set, for every
homeomorphism which is the identity off a compact part of a chart and moves the points of the chart
little. -/
theorem exists_pos_forall_subset_image {A : Set (Fin d → ℝ)} (hA : IsCompact A)
    (hAt : A ⊆ φ.target) {C D : Set M} (hC : IsCompact C) (hD : IsOpen D) (hCD : C ⊆ D) :
    ∃ δ > 0, ∀ Ψ : M ≃ₜ M, (∀ p ∉ φ.symm '' A, Ψ p = p) →
      (∀ p ∈ φ.source, ‖φ (Ψ p) - φ p‖ ≤ δ) → C ⊆ Ψ '' D := by
  have hsrc : φ.symm '' A ⊆ φ.source := image_subset_iff.2 fun q hq ↦ φ.map_target (hAt hq)
  have hCs : IsCompact (φ '' (C ∩ φ.symm '' A)) :=
    (hC.inter_right (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed)
      |>.image_of_continuousOn (φ.continuousOn.mono fun p hp ↦ hsrc hp.2)
  obtain ⟨δ, hδ, hδD⟩ := hCs.exists_cthickening_subset_open
    (φ.isOpen_image_of_subset_source (φ.open_source.inter hD) inter_subset_left)
    (image_mono fun p hp ↦ ⟨hsrc hp.2, hCD hp.1⟩)
  refine ⟨δ, hδ, fun Ψ hid hd z hz ↦ ⟨Ψ.symm z, ?_, Ψ.apply_symm_apply z⟩⟩
  by_cases hzA : z ∈ φ.symm '' A
  · have hps : Ψ.symm z ∈ φ.source := by
      by_contra hps
      have := hid _ fun h ↦ hps (hsrc h)
      rw [Ψ.apply_symm_apply] at this
      exact hps (this ▸ hsrc hzA)
    have hdist := hd _ hps
    rw [Ψ.apply_symm_apply] at hdist
    obtain ⟨p, hp, hpe⟩ := hδD (mem_cthickening_of_dist_le (φ (Ψ.symm z)) (φ z) δ _
      ⟨z, ⟨hz, hzA⟩, rfl⟩ (by rwa [dist_eq_norm, norm_sub_rev]))
    exact φ.injOn hp.1 hps hpe ▸ hp.2
  · have : Ψ.symm z = z := by
      conv_lhs => rw [← hid z hzA]
      exact Ψ.symm_apply_apply z
    exact this.symm ▸ hCD hz

omit [ChartedSpace H M] in
/-- The faded cube coordinates of a chart are continuous on the manifold. -/
theorem continuous_chart_cubeChart (hball : closedBall 0 2 ⊆ φ.target) (o : Option (Fin d)) :
    Continuous (φ.source.indicator fun z ↦ cubeChart o (φ z)) :=
  continuous_indicator_cubeChart φ.open_source
    ((isCompact_closedBall (0 : Fin d → ℝ) 2).image_of_continuousOn
      (φ.continuousOn_symm.mono hball))
    (image_subset_iff.2 fun _ hq ↦ φ.map_target (hball hq)) φ.continuousOn
    (fun z hz hzS ↦ le_of_not_ge fun hlt ↦
      hzS ⟨φ z, mem_closedBall_zero_iff.2 hlt, φ.left_inv hz⟩) o

omit [T2Space M] in
/-- The unit cube of a `C¹` chart is a complex of class `C¹`. -/
theorem exists_isC1ComplexIn_cube (hφ : ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) 1 φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I 1 φ.symm φ.target)
    (hball : closedBall 0 1 ⊆ φ.target) :
    ∃ K : SimplicialComplex ℝ (Fin d → ℝ),
      IsC1ComplexIn I K φ.symm ∧ K.space = closedBall 0 1 := by
  obtain ⟨Q, hQ⟩ := exists_halfSpaceInter_eq_closedBall (0 : Fin d → ℝ) zero_le_one
  have hU : IsSignClosed Q (closedBall (0 : Fin d → ℝ) 1) :=
    hQ ▸ isSignClosed_halfSpaceInter subset_rfl
  have hsp := hU.space_signComplex isBounded_closedBall
  refine ⟨signComplex Q (closedBall 0 1), ⟨finite_faces_signComplex _ _, ?_, fun s hs ↦
    ⟨φ.symm, φ.target, φ.open_target, fun x hx ↦ hball (hsp.subset
      ((signComplex Q _).convexHull_subset_space hs hx)), hφ', fun _ _ ↦ rfl,
      fun x hx w _ h0 ↦ ?_⟩⟩, hsp⟩
  · rw [hsp]
    exact φ.symm.injOn.mono hball
  · have hφd : φ.MDifferentiable I 𝓘(ℝ, Fin d → ℝ) :=
      ⟨hφ.mdifferentiableOn (by simp), hφ'.mdifferentiableOn (by simp)⟩
    exact hφd.symm.mfderiv_injective
      (hball (hsp.subset ((signComplex Q _).convexHull_subset_space hs hx)))
      (h0.trans (map_zero (mfderiv 𝓘(ℝ, Fin d → ℝ) I φ.symm x)).symm)

/-- A complex of class `C¹`, moved, is piecewise affine in a chart where it meets the cube of radius
two there: it has finitely many cubes covering a given compact set, whose doubles lie in the
interior, and a part on which it reads in the chart as a piecewise affine map, which contains the
points of the doubles lying over the cube of radius two. -/
theorem IsC1ComplexIn.exists_affine_near [FiniteDimensional ℝ E'] {m : ℕ}
    {K : SimplicialComplex ℝ (Fin m → ℝ)} {h : (Fin m → ℝ) → M} (hh : IsC1ComplexIn I K h)
    {C : Set M} (hC : IsCompact C) (hCK : C ⊆ interior (h '' K.space))
    (hφ : ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) 1 φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I 1 φ.symm φ.target)
    (hball : closedBall 0 3 ⊆ φ.target) :
    ∃ (K₀ K₂ : SimplicialComplex ℝ (Fin m → ℝ)) (h₀ : (Fin m → ℝ) → M)
      (su : (Fin m → ℝ) → Fin d → ℝ) (r : ℝ) (t : Finset (Fin m → ℝ)),
      IsC1ComplexIn I K₀ h₀ ∧ 0 < r ∧
        C ⊆ interior (h₀ '' (K₀.space ∩ ⋃ a ∈ t, closedBall a r)) ∧
        (∀ x ∈ K₀.space, ∀ a ∈ t, x ∈ closedBall a (2 * r) →
          h₀ x ∈ interior (h₀ '' K₀.space)) ∧
        IsPiecewiseAffineOn su K₀.space ∧ K₂.faces.Finite ∧ K₂.space ⊆ K₀.space ∧
        (∀ x ∈ K₂.space, h₀ x ∈ φ.source ∧ φ (h₀ x) = su x) ∧
        ∀ x ∈ K₀.space, ∀ a ∈ t, x ∈ closedBall a (2 * r) → h₀ x ∈ φ.source →
          ‖φ (h₀ x)‖ ≤ 2 → x ∈ K₂.space := by
  classical
  have := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨D, hD, hCD, hDΩ⟩ := exists_compact_between hC isOpen_interior hCK
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hh.continuousOn _
    (isOpen_interior (s := h '' K.space))
  have hclosed : ∀ {S : Set M}, IsClosed S → IsClosed (K.space ∩ h ⁻¹' S) := fun hS ↦
    hh.continuousOn.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed hS
  obtain ⟨r, hr, t, htU, hXt⟩ := exists_finset_closedBall
    (hh.isCompact_space.of_isClosed_subset (hclosed hD.isClosed) inter_subset_left) hU
    fun x hx ↦ (hUeq.subset ⟨hDΩ hx.2, hx.1⟩).1
  have hdouble : ∀ x ∈ K.space, ∀ a ∈ t, x ∈ closedBall a (2 * r) →
      h x ∈ interior (h '' K.space) := fun x hx a ha hxa ↦ (hUeq.superset ⟨htU a ha hxa, hx⟩).1
  -- the part of the complex which must be affine in the chart
  have hball' : closedBall (0 : Fin d → ℝ) (5 / 2) ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  set T₀ := (K.space ∩ h ⁻¹' (φ.symm '' closedBall 0 (5 / 2))) ∩ ⋃ a ∈ t, closedBall a (2 * r)
  have hT₀ : IsCompact T₀ := hh.isCompact_space.of_isClosed_subset
    ((hclosed ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono hball')).isClosed).inter
      (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall))
    (inter_subset_left.trans inter_subset_left)
  have hT₀s : ∀ x ∈ T₀, h x ∈ φ.source ∩ interior (h '' K.space) := fun x hx ↦ by
    obtain ⟨⟨hxK, q, hq, hqx⟩, hxt⟩ := hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxt
    exact ⟨hqx ▸ φ.map_target (hball' hq), hdouble x hxK a ha hxa⟩
  obtain ⟨β, V, hβd, hβc, hβQ, hV, hSTV, hV1⟩ := exists_contDiff_cutoff
    ((hT₀.image_of_continuousOn (hh.continuousOn.mono fun x hx ↦ hx.1.1)).image_of_continuousOn
      (φ.continuousOn.mono (image_subset_iff.2 fun x hx ↦ (hT₀s x hx).1)))
    (φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left)
    (image_mono (image_subset_iff.2 hT₀s))
  obtain ⟨U₂, hU₂, hU₂eq⟩ := continuousOn_iff'.1 hh.continuousOn
    (φ.source ∩ φ ⁻¹' V ∩ interior (h '' K.space))
    ((φ.continuousOn.isOpen_inter_preimage φ.open_source hV).inter isOpen_interior)
  obtain ⟨r₂, hr₂, t₂, ht₂U, hTt₂⟩ := exists_finset_closedBall hT₀ hU₂ fun x hx ↦
    (hU₂eq.subset ⟨⟨⟨(hT₀s x hx).1, hSTV ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩, (hT₀s x hx).2⟩, hx.1.1⟩).1
  have hsuppT : tsupport β ⊆ φ.target := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := hβQ hq
    exact φ.map_source hp.1
  -- the perturbation
  obtain ⟨δ₀, hδ₀, hδ₀C⟩ :=
    exists_pos_forall_subset_image hβc hsuppT hC (isOpen_interior (s := D)) hCD
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hh.finite
  obtain ⟨n, Ψ, hΨid, hΨ, hΨK⟩ := (hh.eventually_exists_perturbation hφ hφ' he hβd hβc
    hβQ (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hsu := isPiecewiseAffineOn_secantMap (n := n) he hh.finite (φ ∘ h)
  obtain ⟨K₀, hK₀, hsub, haff⟩ := exists_isSubdivision_eqOn_vertexMap hh.finite hsu
  choose P hP using fun a : t₂ ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr₂.le
  obtain ⟨K₂, hK₂, hK₂s, -⟩ := exists_complex_inter hh.finite P
  simp only [hP, iUnion_subtype] at hK₂s
  refine ⟨K₀, K₂, Ψ ∘ h, secantMap K e n (φ ∘ h), r, t, hΨK K₀ hK₀ hsub haff, hr, ?_⟩
  rw [hsub.space_eq, image_comp Ψ h K.space, ← Ψ.image_interior, hK₂s]
  refine ⟨?_, fun x hx a ha hxa ↦ mem_image_of_mem Ψ (hdouble x hx a ha hxa), hsu, hK₂,
    inter_subset_left, fun x hx ↦ ?_, fun x hx a ha hxa hxs hx2 ↦ ⟨hx, hTt₂ ?_⟩⟩
  · refine (hδ₀C Ψ hΨid fun p hp ↦ (hΨ p hp).2.2.trans (min_le_left _ _)).trans
      (interior_maximal ?_ (Ψ.isOpenMap _ isOpen_interior))
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset (hDΩ (interior_subset hp))
    exact ⟨x, ⟨hx, hXt ⟨hx, (interior_subset hp : h x ∈ D)⟩⟩, rfl⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx.2
    have hx' := (hU₂eq.superset
      ⟨ht₂U a ha (closedBall_subset_closedBall (by linarith) hxa), hx.1⟩).1
    refine ⟨(hΨ _ hx'.1.1).1, ?_⟩
    rw [Function.comp_apply, (hΨ _ hx'.1.1).2.1, hV1 _ hx'.1.2,
      hh.injOn.leftInvOn_invFunOn hx.1, one_smul, add_sub_cancel]
  · have hps : h x ∈ φ.source := by
      by_contra hps
      rw [Function.comp_apply, hΨid (h x) fun ⟨q, hq, hqp⟩ ↦
        hps (hqp ▸ φ.map_target (hsuppT hq))] at hxs
      exact hps hxs
    refine ⟨⟨hx, φ (h x), ?_, φ.left_inv hps⟩, mem_iUnion₂.2 ⟨a, ha, hxa⟩⟩
    rw [mem_closedBall_zero_iff]
    have hd := ((hΨ _ hps).2.2).trans (min_le_right _ _)
    rw [norm_sub_rev] at hd
    rw [Function.comp_apply] at hx2
    linarith [norm_le_norm_add_norm_sub' (φ (h x)) (φ (Ψ (h x)))]

omit [ChartedSpace H M] in
/-- The faded cube coordinates of a chart are piecewise affine on a complex where the chart reads
piecewise affine over the cube of radius two. -/
theorem isPiecewiseAffineOn_chart_cubeChart {m : ℕ} {S W : Set (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : ContinuousOn h S) (hS : IsClosed S) (hW : IsClosed W)
    (hball : closedBall 0 2 ⊆ φ.target) {su : (Fin m → ℝ) → Fin d → ℝ}
    (hsu : IsPiecewiseAffineOn su (S ∩ W)) (hWsu : ∀ x ∈ W, h x ∈ φ.source ∧ φ (h x) = su x)
    (hcover : ∀ x ∈ S, h x ∈ φ.source → ‖φ (h x)‖ ≤ 2 → x ∈ W) (o : Option (Fin d)) :
    IsPiecewiseAffineOn ((φ.source.indicator fun z ↦ cubeChart o (φ z)) ∘ h) S := by
  refine isPiecewiseAffineOn_of_eq_zero_or_mem
    (((continuous_chart_cubeChart hball o).comp_continuousOn hh).preimage_isClosed_of_isClosed
      hS isClosed_singleton)
    hW (fun x hx h0 ↦ ?_)
    (((isPiecewiseAffineOn_cubeChart o univ).comp hsu (mapsTo_univ _ _)).congr fun x hx ↦ ?_)
  · rw [Function.comp_apply] at h0
    have hxs : h x ∈ φ.source := mem_of_indicator_ne_zero h0
    exact hcover x hx hxs (le_of_not_ge fun hlt ↦
      h0 ((indicator_of_mem hxs _).trans (cubeChart_of_two_le o hlt)))
  · simp only [Function.comp_apply, indicator_of_mem (hWsu x hx.2).1, (hWsu x hx.2).2]

/-- A cube meeting a complex has coordinates: functions on the manifold, piecewise affine on the
complex and zero off the double of the cube, which separate each point over the cube from all
others. -/
theorem IsC1ComplexIn.exists_cube_coordinates {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : IsC1ComplexIn I K h) {r : ℝ} (hr : 0 < r) (a : Fin m → ℝ)
    (hdouble : ∀ x ∈ K.space, x ∈ closedBall a (2 * r) → h x ∈ interior (h '' K.space)) :
    ∃ f : Option (Fin m) → M → ℝ, (∀ o, Continuous (f o)) ∧
      (∀ o, IsPiecewiseAffineOn (f o ∘ h) K.space) ∧
      (∀ o z, f o z ≠ 0 → z ∈ h '' (K.space ∩ closedBall a (2 * r))) ∧
      ∀ x ∈ K.space, x ∈ closedBall a r → ∀ z, (∀ o, f o z = f o (h x)) → z = h x := by
  classical
  let σ : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
    r⁻¹ • (ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ a)
  have hσ : ∀ x, ‖σ x‖ = r⁻¹ * dist x a := fun x ↦ by
    simp [σ, norm_smul, dist_eq_norm, abs_of_pos hr]
  have hσ2 : ∀ x, x ∉ closedBall a (2 * r) → 2 ≤ ‖σ x‖ := fun x hx ↦ by
    rw [mem_closedBall, not_le] at hx
    rw [hσ, le_inv_mul_iff₀ hr]
    linarith
  set Ω := interior (h '' K.space)
  have hmem : ∀ z ∈ Ω, Function.invFunOn h K.space z ∈ K.space ∧
      h (Function.invFunOn h K.space z) = z := fun z hz ↦
    have hz' : z ∈ h '' K.space := interior_subset hz
    ⟨Function.invFunOn_mem hz', Function.invFunOn_eq hz'⟩
  let f : Option (Fin m) → M → ℝ := fun o ↦
    Ω.indicator fun z ↦ cubeChart o (σ (Function.invFunOn h K.space z))
  have hf : ∀ o, ∀ x ∈ K.space, f o (h x) = cubeChart o (σ x) := fun o x hx ↦ by
    by_cases hxΩ : h x ∈ Ω
    · simp only [f, indicator_of_mem hxΩ, hh.injOn.leftInvOn_invFunOn hx]
    · simp only [f, indicator_of_notMem hxΩ]
      exact (cubeChart_of_two_le o (hσ2 x fun hxa ↦ hxΩ (hdouble x hx hxa))).symm
  refine ⟨f, fun o ↦ ?_, fun o ↦ ?_, fun o z hfz ↦ ?_, fun x hx hxa z hz ↦ ?_⟩
  · exact continuous_indicator_cubeChart isOpen_interior
      ((hh.isCompact_space.inter_right (isClosed_closedBall (x := a) (ε := 2 * r)))
        |>.image_of_continuousOn (hh.continuousOn.mono inter_subset_left))
      (image_subset_iff.2 fun x hx ↦ hdouble x hx.1 hx.2)
      (σ.continuous.comp_continuousOn ((continuousOn_invFunOn hh.isCompact_space
        hh.continuousOn hh.injOn).mono interior_subset))
      (fun z hz hzS ↦ hσ2 _ fun hxa ↦ hzS ⟨_, ⟨(hmem z hz).1, hxa⟩, (hmem z hz).2⟩) o
  · exact ((isPiecewiseAffineOn_cubeChart o univ).comp
      (isPiecewiseAffineOn_continuousAffineMap σ K.space) (mapsTo_univ _ _)).congr
      fun x hx ↦ hf o x hx
  · have hzΩ : z ∈ Ω := mem_of_indicator_ne_zero hfz
    refine ⟨_, ⟨(hmem z hzΩ).1, ?_⟩, (hmem z hzΩ).2⟩
    by_contra hxa
    exact hfz ((indicator_of_mem hzΩ _).trans (cubeChart_of_two_le o (hσ2 _ hxa)))
  · obtain ⟨hzΩ, hσz⟩ := mem_and_eq_of_indicator_cubeChart_eq (x := σ x)
      (by rw [hσ, inv_mul_le_iff₀ hr, mul_one]; exact mem_closedBall.1 hxa)
      fun o ↦ (hz o).trans (hf o x hx)
    have hzx : Function.invFunOn h K.space z = x := by
      simpa [σ, smul_right_injective _ (inv_ne_zero hr.ne') |>.eq_iff] using hσz
    rw [← (hmem z hzΩ).2, hzx]

/-- A complex of class `C¹` which is piecewise affine in a chart over the cube of radius two merges
with the unit cube of the chart. -/
theorem IsC1ComplexIn.exists_extend_of_affine {m : ℕ} {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : IsC1ComplexIn I K h)
    (hφ : ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) 1 φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I 1 φ.symm φ.target)
    (hball : closedBall 0 2 ⊆ φ.target) {r : ℝ} (hr : 0 < r) (t : Finset (Fin m → ℝ))
    (hdouble : ∀ x ∈ K.space, ∀ a ∈ t, x ∈ closedBall a (2 * r) → h x ∈ interior (h '' K.space))
    {su : (Fin m → ℝ) → Fin d → ℝ} (hsu : IsPiecewiseAffineOn su K.space)
    {K₂ : SimplicialComplex ℝ (Fin m → ℝ)} (hK₂ : K₂.faces.Finite) (hK₂K : K₂.space ⊆ K.space)
    (hW : ∀ x ∈ K₂.space, h x ∈ φ.source ∧ φ (h x) = su x)
    (hTW : ∀ x ∈ K.space, ∀ a ∈ t, x ∈ closedBall a (2 * r) → h x ∈ φ.source →
      ‖φ (h x)‖ ≤ 2 → x ∈ K₂.space) :
    ∃ (m' : ℕ) (K' : SimplicialComplex ℝ (Fin m' → ℝ)) (h' : (Fin m' → ℝ) → M),
      IsC1ComplexIn I K' h' ∧ interior (h '' (K.space ∩ ⋃ a ∈ t, closedBall a r)) ∪
        φ.symm '' closedBall 0 (1 / 2) ⊆ interior (h' '' K'.space) := by
  classical
  have : Nonempty M := ⟨φ.symm 0⟩
  -- the complexes
  choose P hP using fun a : t ↦ exists_halfSpaceInter_eq_closedBall (a : Fin m → ℝ) hr.le
  obtain ⟨K₁, hK₁, hK₁s, hK₁f⟩ := exists_complex_inter hh.finite P
  simp only [hP, iUnion_subtype] at hK₁s
  have hh₁ := hh.of_exists_face hK₁ hK₁f
  have hK₂c : IsCompact K₂.space :=
    hK₂.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨B, hB, hBs⟩ := exists_isC1ComplexIn_cube hφ hφ'
    ((closedBall_subset_closedBall one_le_two).trans hball)
  have hBt : ∀ q ∈ B.space, q ∈ φ.target ∧ ‖q‖ ≤ 1 := fun q hq ↦ by
    rw [hBs] at hq
    exact ⟨hball (closedBall_subset_closedBall one_le_two hq), mem_closedBall_zero_iff.1 hq⟩
  obtain ⟨-, g, -, -, hg, hginv⟩ := exists_inverse_of_injOn hK₂ (hsu.mono hK₂K)
    fun x hx y hy hxy ↦ hh.injOn (hK₂K hx) (hK₂K hy) (φ.injOn (hW x hx).1 (hW y hy).1
      (by rw [(hW x hx).2, (hW y hy).2, hxy]))
  -- the coordinates
  choose fA hfAc hfAh hfA0 hfAsep using fun a : t ↦
    hh.exists_cube_coordinates hr (a : Fin m → ℝ) fun x hx ↦ hdouble x hx a a.2
  let fB : Option (Fin d) → M → ℝ := fun o ↦ φ.source.indicator fun z ↦ cubeChart o (φ z)
  have hfB : ∀ o, ∀ q ∈ B.space, fB o (φ.symm q) = cubeChart o q := fun o q hq ↦ by
    simp only [fB, indicator_of_mem (φ.map_target (hBt q hq).1), φ.right_inv (hBt q hq).1]
  have hA₁ : ∀ o, IsPiecewiseAffineOn (fB o ∘ h) K₁.space :=
    isPiecewiseAffineOn_chart_cubeChart hh₁.continuousOn hh₁.isCompact_space.isClosed
      hK₂c.isClosed hball (hsu.mono (inter_subset_right.trans hK₂K)) hW fun x hx hxs hx2 ↦ by
        obtain ⟨hxK, hxb⟩ := hK₁s.subset hx
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxb
        exact hTW x hxK a ha (closedBall_subset_closedBall (by linarith) hxa) hxs hx2
  have hA₂ : ∀ (a : t) o, IsPiecewiseAffineOn (fA a o ∘ φ.symm) B.space := fun a o ↦ by
    refine isPiecewiseAffineOn_of_eq_zero_or_mem
      (((hfAc a o).comp_continuousOn (φ.continuousOn_symm.mono fun q hq ↦ (hBt q hq).1))
        |>.preimage_isClosed_of_isClosed hB.isCompact_space.isClosed isClosed_singleton)
      (hK₂c.image_of_continuousOn (hsu.1.mono hK₂K)).isClosed (fun q hq h0 ↦ ?_)
      ((((hfAh a o).comp hg ?_).mono inter_subset_right).congr ?_)
    · obtain ⟨x, ⟨hx, hxa⟩, hxq⟩ := hfA0 a o _ h0
      have hxs : h x ∈ φ.source := hxq ▸ φ.map_target (hBt q hq).1
      have hval : φ (h x) = q := by rw [hxq, φ.right_inv (hBt q hq).1]
      have hxW := hTW x hx a a.2 hxa hxs (hval.symm ▸ (hBt q hq).2.trans one_le_two)
      exact ⟨x, hxW, (hW x hxW).2.symm.trans hval⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hginv hx).symm ▸ hK₂K hx
    · rintro _ ⟨-, x, hx, rfl⟩
      have hval : φ.symm (su x) = h x := by rw [← (hW x hx).2, φ.left_inv (hW x hx).1]
      simp only [Function.comp_apply, hval, hginv hx]
  -- the merge
  let ν := (Fintype.equivFin ((t × Option (Fin m)) ⊕ Option (Fin d))).symm
  let F : (t × Option (Fin m)) ⊕ Option (Fin d) → M → ℝ :=
    Sum.elim (fun i : t × Option (Fin m) ↦ fA i.1 i.2) fB
  let Φ : M → Fin (Fintype.card ((t × Option (Fin m)) ⊕ Option (Fin d))) → ℝ :=
    fun z i ↦ F (ν i) z
  have hinjΦ : InjOn Φ (h '' K₁.space ∪ φ.symm '' B.space) := by
    intro z hz z' _ hzz
    have hF : ∀ i, F i z' = F i z := fun i ↦ by
      simpa [Φ] using congrFun hzz.symm (ν.symm i)
    rcases hz with ⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨hxK, hxb⟩ := hK₁s.subset hx
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxb
      exact (hfAsep ⟨a, ha⟩ x hxK hxa z' fun o ↦ hF (.inl (⟨a, ha⟩, o))).symm
    · obtain ⟨hz', hzq⟩ := mem_and_eq_of_indicator_cubeChart_eq (x := q) (hBt q hq).2
        fun o ↦ (hF (.inr o)).trans (hfB o q hq)
      rw [← hzq, φ.left_inv hz']
  obtain ⟨K₃, h₃, hh₃, himg⟩ := hh₁.exists_merge hB (Φ := Φ)
    (isPiecewiseAffineOn_pi fun i ↦ by
      rcases hi : ν i with ⟨a, o⟩ | o <;> simp only [Φ, F, Function.comp_apply, hi, Sum.elim_inl,
        Sum.elim_inr]
      exacts [(hfAh a o).mono (hK₁s.trans_subset inter_subset_left), hA₁ o])
    (isPiecewiseAffineOn_pi fun i ↦ by
      rcases hi : ν i with ⟨a, o⟩ | o <;> simp only [Φ, F, Function.comp_apply, hi, Sum.elim_inl,
        Sum.elim_inr]
      exacts [hA₂ a o, (isPiecewiseAffineOn_cubeChart o B.space).congr fun q hq ↦ hfB o q hq])
    hinjΦ
  refine ⟨_, K₃, h₃, hh₃, ?_⟩
  rw [himg, hK₁s]
  refine union_subset (interior_mono subset_union_left) ?_
  refine interior_maximal (subset_union_right.trans' (image_mono (hBs ▸ ball_subset_closedBall)))
    (φ.symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall one_le_two)).trans hball)) |>.trans' ?_
  exact image_mono (closedBall_subset_ball (by norm_num))

/-- A compact set covered by the interior of a complex of class `C¹`, together with a cube of a `C¹`
chart, is covered by the interior of one. -/
theorem IsC1ComplexIn.exists_extend [FiniteDimensional ℝ E'] {m : ℕ}
    {K : SimplicialComplex ℝ (Fin m → ℝ)}
    {h : (Fin m → ℝ) → M} (hh : IsC1ComplexIn I K h) {C : Set M} (hC : IsCompact C)
    (hCK : C ⊆ interior (h '' K.space))
    (hφ : ContMDiffOn I 𝓘(ℝ, Fin d → ℝ) 1 φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I 1 φ.symm φ.target)
    (hball : closedBall 0 3 ⊆ φ.target) :
    ∃ (m' : ℕ) (K' : SimplicialComplex ℝ (Fin m' → ℝ)) (h' : (Fin m' → ℝ) → M),
      IsC1ComplexIn I K' h' ∧
        C ∪ φ.symm '' closedBall 0 (1 / 2) ⊆ interior (h' '' K'.space) := by
  obtain ⟨K₀, K₂, h₀, su, r, t, hh₀, hr, hC₀, hdouble, hsu, hK₂, hK₂K, hW, hTW⟩ :=
    hh.exists_affine_near hC hCK hφ hφ' hball
  obtain ⟨m', K', h', hh', hcov⟩ := hh₀.exists_extend_of_affine hφ hφ'
    ((closedBall_subset_closedBall (by norm_num)).trans hball) hr t hdouble hsu hK₂ hK₂K hW hTW
  exact ⟨m', K', h', hh', (union_subset_union hC₀ subset_rfl).trans hcov⟩

end LatticeConjectures
