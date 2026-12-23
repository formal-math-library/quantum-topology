/-
A height across a collar in a covering space, piecewise affine on the lifted simplices.
-/
import Canon.Bridge.Proofs.EquivariantSphere.CollarChart
import Canon.Bridge.Proofs.EquivariantSphere.LevelFunction
import Canon.Bridge.Proofs.EquivariantSphere.LiftedComplex
import Canon.Bridge.Proofs.EquivariantSphere.ModelComplex
import Canon.Bridge.Proofs.EquivariantSphere.Refinement
import Canon.Bridge.Proofs.EquivariantSphere.SmoothReading
import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold

/-!
# Piecewise affine heights

Let a smooth triangulation of a compact three-manifold be lifted to a simply connected covering.
An open copy of the sphere times the line there has coordinates in punctured space in which the
finitely many lifted tetrahedra near its middle are piecewise affine.  The cut height in these
coordinates extends to the covering and is piecewise affine on every lifted tetrahedron.

## Main results

* `EquivariantSphere.exists_liftedLevel`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The supremum norm is the absolute value of one of the coordinates. -/
theorem exists_supNorm_eq (x : E3) : ∃ i, supNorm x = |x i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty fun i => ‖x i‖₊
  refine ⟨i, ?_⟩
  rw [supNorm, Pi.norm_def, hi]
  rfl

/-- The cut height is piecewise affine. -/
theorem isPiecewiseAffineOn_cutHeight : IsPiecewiseAffineOn cutHeight (univ : Set E3) := by
  classical
  refine ⟨continuous_cutHeight.continuousOn, fun _ _ => ?_⟩
  let co : Fin 3 → E3 →ᴬ[ℝ] ℝ := fun i => (EuclideanSpace.proj i).toContinuousAffineMap
  let one : E3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ E3 1
  let half : E3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ E3 (1 / 2)
  refine ⟨univ, univ_mem, {half, -half} ∪ range (fun i => co i - one) ∪
    range (fun i => -co i - one), ((finite_singleton _).insert _).union (finite_range _) |>.union
      (finite_range _), fun y _ => ?_⟩
  obtain ⟨i, hi⟩ := exists_supNorm_eq y
  rw [cutHeight]
  rcases max_choice (-(1 / 2) : ℝ) (min (1 / 2) (supNorm y - 1)) with h | h
  · exact ⟨-half, Or.inl (Or.inl (by simp)), h.trans (by simp [half])⟩
  rcases min_choice (1 / 2 : ℝ) (supNorm y - 1) with h' | h'
  · exact ⟨half, Or.inl (Or.inl (by simp)), (h.trans h').trans (by simp [half])⟩
  rcases abs_choice (y i) with hy | hy
  · exact ⟨co i - one, Or.inl (Or.inr ⟨i, rfl⟩), (h.trans h').trans (by simp [hi, hy, co, one])⟩
  · exact ⟨-co i - one, Or.inr ⟨i, rfl⟩, (h.trans h').trans (by simp [hi, hy, co, one])⟩

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine map takes a combination with total weight one to the combination of the values. -/
theorem affineMap_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E →ᴬ[ℝ] F)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) (x : ι → E) :
    g (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i • g (x i) := by
  have h : ∀ y, g y = g.contLinear y + g 0 := fun y => congrFun g.decomp y
  conv_rhs => enter [2, i]; rw [h, smul_add]
  rw [h, map_sum, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]
  simp only [map_smul]

/-- The combination of the images of the vertices of a simplex by the weights of a point. -/
theorem mem_hull_image [DecidableEq E] {π : V → E} {s : Finset V} {w : V → ℝ} (hw : w ∈ cell s) :
    ∑ v ∈ s, w v • π v ∈ convexHull ℝ (s.image π : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun u _ => hw.2.1 u) hw.2.2 fun _ hv =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem π hv))

/-- A point of the hull of the images has weights on the vertices. -/
theorem exists_weights_of_mem_hull [DecidableEq E] {π : V → E} {s : Finset V}
    (hinj : InjOn π (s : Set V)) {y : E} (hy : y ∈ convexHull ℝ (s.image π : Set E)) :
    ∃ w ∈ cell s, ∑ v ∈ s, w v • π v = y := by
  classical
  obtain ⟨a, ha, ha1, rfl⟩ := Finset.mem_convexHull'.1 hy
  rw [Finset.sum_image hinj] at ha1 ⊢
  refine ⟨(s : Set V).indicator (a ∘ π), ⟨fun v hv => indicator_of_notMem (by simpa using hv) _,
    fun v => ?_, ?_⟩, ?_⟩
  · by_cases hv : v ∈ s
    · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
      exact ha _ (Finset.mem_image_of_mem π hv)
    · rw [indicator_of_notMem (by simpa using hv)]
  · rw [← ha1]
    exact Finset.sum_congr rfl fun v hv => indicator_of_mem (Finset.mem_coe.2 hv) _
  · exact Finset.sum_congr rfl fun v hv => by
      rw [indicator_of_mem (Finset.mem_coe.2 hv)]
      rfl

variable [FiniteDimensional ℝ E] {M X : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace X]
  [SimplyConnectedSpace X] [LinearOrder V] [DecidableEq E]

/-- **A height across a collar which is piecewise affine on the lifted simplices.** -/
theorem exists_liftedLevel {p : X → M} (hp : IsCoveringMap p) {K : SimplicialComplex ℝ E}
    {f : E → M}
    (himm : K.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun y : K.space => f y) {φ : K.Polyhedron ≃ₜ M}
    (hφ : ∀ y, φ y = f y.1) (L : LiftedComplex K φ p V)
    {c : Metric.sphere (0 : E3) 1 × ℝ → X} (hc : IsOpenEmbedding c) :
    ∃ (ψ : range c ≃ₜ {x : E3 // x ≠ 0}) (g : X → ℝ) (T₀ : Set (Finset V)),
      T₀.Finite ∧ T₀ ⊆ L.tets ∧ Continuous g ∧ (∀ w : range c, g w = cutHeight (ψ w)) ∧
      (∀ x, x ∉ Subtype.val '' {w : range c | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)} →
        ∃ n : ℤ, g x = n + 1 / 2) ∧
      (∀ s ∈ L.tets, s ∉ T₀ → ∀ w : polyhedron L.tets, (w : V → ℝ) ∈ cell s →
        L.homeo w ∉ Subtype.val '' {w : range c | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)}) ∧
      ∀ s ∈ T₀, ∃ γ : E → ℝ,
        IsPiecewiseAffineOn γ (convexHull ℝ (s.image L.vertexMap : Set E)) ∧
        ∀ w : polyhedron L.tets, (w : V → ℝ) ∈ cell s →
          γ (∑ v ∈ s, w.1 v • L.vertexMap v) = g (L.homeo w) := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := hp.locallyPathConnectedSpace
  have := hp.t2Space
  let := hp.isLocalHomeomorph.pullbackChartedSpace_o (H := EuclideanHalfSpace 3)
  have := hp.isLocalHomeomorph.isManifold_pullback (I := 𝓡∂ 3) (n := ∞)
  have hpd := hp.isLocalHomeomorph.isLocalDiffeomorph_pullback (I := 𝓡∂ 3) (n := ∞)
  obtain ⟨Φ, F, G, hFΦ, hsm⟩ := exists_collarChart hc
  set T := L.tets
  set π := L.vertexMap
  -- the tetrahedra near the middle of the collar
  set A := Subtype.val '' {w : range c | supNorm (Φ w : E3) ∈ Icc (1 / 8 : ℝ) 8} with hA
  have hAc : IsCompact A := isCompact_shell Φ (by norm_num)
  set T₀ := {s ∈ T | ∃ w : polyhedron T, (w : V → ℝ) ∈ cell s ∧ L.homeo w ∈ A} with hT₀
  have hT₀fin : T₀.Finite := by
    refine (((locallyFinite_cell L.isManifoldComplex.finite_star).finite_nonempty_inter_compact
      (hAc.image L.homeo.symm.continuous)).image Subtype.val).subset ?_
    rintro s ⟨hs, w, hws, hwA⟩
    exact ⟨⟨s, hs⟩, ⟨w, hws, L.homeo w, hwA, L.homeo.symm_apply_apply w⟩, rfl⟩
  obtain ⟨N, e, Km, hKmfin, hface, hcov⟩ := exists_modelComplex hT₀fin
  let ext : (Fin N → ℝ) → V → ℝ := fun w => extend e w 0
  have hextc : Continuous ext := continuous_pi fun v => by
    by_cases h : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := h
      simp only [ext, e.injective.extend_apply]
      exact continuous_apply i
    · simp only [ext, extend_apply' _ _ _ h, Pi.zero_apply]
      exact continuous_const
  have hextmem : ∀ y ∈ Km.space, ∃ s ∈ T₀, ext y ∈ cell s := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact (hface t ht).imp fun s h => ⟨h.1, h.2 y hyt⟩
  have hextT : ∀ y ∈ Km.space, ext y ∈ polyhedron T := fun y hy => by
    obtain ⟨s, hs, h⟩ := hextmem y hy
    exact mem_iUnion₂.2 ⟨s, hs.1, h⟩
  -- the piece read in the base and in the covering
  let Am : (Fin N → ℝ) →L[ℝ] E :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).smulRight (π (e i))
  have hAm : ∀ y (s : Finset V), (∀ v ∉ s, ext y v = 0) → Am y = ∑ v ∈ s, ext y v • π v := by
    intro y s hs
    have h1 : Am y = ∑ v ∈ Finset.univ.map e, ext y v • π v := by
      simp [Am, ext, Finset.sum_map, e.injective.extend_apply]
    rw [h1, Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun v _ hv => by
      rw [show ext y v = 0 from extend_apply' _ _ _ fun ⟨i, hi⟩ => hv (by simp [← hi]), zero_smul],
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.univ.map e)) fun v _ hv => by
      rw [hs v hv, zero_smul]]
  let x₀ : X := c (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  let h₂ : (Fin N → ℝ) → X := fun y =>
    if hy : ext y ∈ polyhedron T then L.homeo ⟨ext y, hy⟩ else x₀
  have hh₂ : ∀ y (hy : y ∈ Km.space), h₂ y = L.homeo ⟨ext y, hextT y hy⟩ := fun y hy =>
    dif_pos (hextT y hy)
  have hh₂c : ContinuousOn h₂ Km.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (L.homeo.continuous.comp
      ((hextc.comp continuous_subtype_val).subtype_mk fun y => hextT y.1 y.2)).congr
        fun y => (hh₂ y.1 y.2).symm
  have hh₂inj : InjOn h₂ Km.space := fun a ha b hb h => funext fun i => by
    rw [hh₂ a ha, hh₂ b hb] at h
    have := congrFun (congrArg Subtype.val (L.homeo.injective h)) (e i)
    simpa [ext, e.injective.extend_apply] using this
  have hlift : ∀ s ∈ T₀, ∀ y, ext y ∈ cell s → y ∈ Km.space → p (h₂ y) = f (Am y) := by
    intro s hs y hys hy
    obtain ⟨_, h⟩ := L.map_homeo s hs.1 ⟨ext y, hextT y hy⟩ hys
    rw [hh₂ y hy]
    exact h.trans ((hφ _).trans (congrArg f (hAm y s hys.1).symm))
  -- the piece is fine and its part in the collar covers the middle
  have hKmc : IsCompact Km.space := by
    rw [SimplicialComplex.space]
    exact hKmfin.isCompact_biUnion fun t _ => t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  set Q := {y ∈ Km.space | h₂ y ∈ A} with hQ
  have hQc : IsCompact Q :=
    hKmc.of_isClosed_subset (hh₂c.preimage_isClosed_of_isClosed hKmc.isClosed hAc.isClosed)
      fun _ h => h.1
  obtain ⟨u, hu, hueq⟩ := continuousOn_iff'.1 hh₂c _ hc.isOpen_range
  obtain ⟨δ, hδ, hδu⟩ := hQc.exists_cthickening_subset_open hu fun y hy => by
    obtain ⟨w, -, hw⟩ := hy.2
    exact (hueq.subset ⟨show h₂ y ∈ range c from hw ▸ w.2, hy.1⟩).1
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hKmfin
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace (isBounded_space hKmfin) (half_pos hδ)
  have hLc : ∀ t ∈ Km.faces, IsSignClosed (L₀ ∪ L₁) (convexHull ℝ (t : Set (Fin N → ℝ))) :=
    fun t ht => (hL₀ t ht).mono Finset.subset_union_left
  set Ks := signComplex (L₀ ∪ L₁) Km.space with hKs
  have hsub : IsSubdivision Ks Km := isSubdivision_signComplex hLc (isBounded_space hKmfin)
  let K₂ : SimplicialComplex ℝ (Fin N → ℝ) :=
    { faces := {t | t ∈ Ks.faces ∧ ∀ y ∈ convexHull ℝ (t : Set (Fin N → ℝ)), h₂ y ∈ range c}
      indep := fun h => Ks.indep h.1
      isRelLowerSet_faces := fun t ht => ⟨Ks.nonempty_of_mem_faces ht.1, fun t' htt' ht' =>
        ⟨Ks.down_closed ht.1 htt' ht',
          fun y hy => ht.2 y (convexHull_mono (Finset.coe_subset.2 htt') hy)⟩⟩
      inter_subset_convexHull := fun h h' => Ks.inter_subset_convexHull h.1 h'.1 }
  have hK₂sub : K₂.space ⊆ Km.space := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact hsub.space_eq.le (Ks.convexHull_subset_space ht.1 hyt)
  have hQK₂ : Q ⊆ K₂.space := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 (hsub.space_eq.ge hy.1)
    refine SimplicialComplex.mem_space_iff.2 ⟨t, ⟨ht, fun z hz => ?_⟩, hyt⟩
    have hzu : z ∈ u := hδu (Metric.mem_cthickening_of_dist_le z y δ Q hy (by
      have := dist_le_of_mem_signComplex (fun a ha b hb =>
        hL₁ a ha b (hb.anti Finset.subset_union_right)) ht hz hyt
      linarith))
    exact (hueq.superset ⟨hzu, hsub.space_eq.le (Ks.convexHull_subset_space ht hz)⟩).1
  -- the piece in space
  have hKsfin : Ks.faces.Finite := finite_faces_signComplex _ _
  have hW₂ : ∀ y ∈ K₂.space, h₂ y ∈ range c := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact ht.2 y hyt
  have hFc : ∀ x ∈ range c, ContinuousAt F x := fun x hx => (hsm x hx).2.1.continuousAt
  have hC1 : IsC1Complex {OpenPartialHomeomorph.refl E3} K₂ (F ∘ h₂) := by
    refine ⟨hKsfin.subset fun t ht => ht.1, fun a ha b hb h => ?_,
      fun y hy => ((hFc _ (hW₂ y hy)).comp_continuousWithinAt ((hh₂c y (hK₂sub hy)).mono hK₂sub)),
      fun χ hχ t ht x hx _ => ?_⟩
    · refine hh₂inj (hK₂sub ha) (hK₂sub hb) (congrArg Subtype.val (Φ.injective
        (Subtype.ext ?_) : (⟨h₂ a, hW₂ a ha⟩ : range c) = ⟨h₂ b, hW₂ b hb⟩))
      rw [← hFΦ, ← hFΦ]
      exact h
    rw [mem_singleton_iff] at hχ
    subst hχ
    obtain ⟨t', ht', htt'⟩ := hsub.exists_face t ht.1
    have hhull : convexHull ℝ (t : Set (Fin N → ℝ)) ⊆ convexHull ℝ (t' : Set (Fin N → ℝ)) :=
      convexHull_min htt' (convex_convexHull ℝ _)
    obtain ⟨s, hs, hts⟩ := hface t' ht'
    have hin : ∀ y ∈ convexHull ℝ (t : Set (Fin N → ℝ)), y ∈ Km.space := fun y hy =>
      Km.convexHull_subset_space ht' (hhull hy)
    obtain ⟨q, hq, hqs⟩ := L.exists_mem_faces s hs.1
    have hqi : s.image π = q := Finset.coe_injective (by rw [Finset.coe_image]; exact hqs)
    obtain ⟨hxi, hFs, hGs, hGF⟩ := hsm _ (ht.2 x hx)
    have hA' : ∀ y ∈ convexHull ℝ (t : Set (Fin N → ℝ)), Am y ∈ convexHull ℝ (q : Set E) :=
      fun y hy => by
        rw [hAm y s (hts y (hhull hy)).1, ← hqi]
        exact mem_hull_image (hts y (hhull hy))
    refine exists_strictWithin_reading (hpd (h₂ x)) hxi hFs hGs hGF himm hq hA' (fun w hw h0 => ?_)
      hx ((hh₂c x (hin x hx)).mono hin) rfl
      fun y hy => hlift s hs y (hts y (hhull hy)) (hin y hy)
    have hwext : ext w ∈ vectorSpan ℝ (ext '' convexHull ℝ (t : Set (Fin N → ℝ))) := by
      have hle : (vectorSpan ℝ (t : Set (Fin N → ℝ))).map (ExtendByZero.linearMap ℝ e) ≤
          vectorSpan ℝ (ext '' convexHull ℝ (t : Set (Fin N → ℝ))) := by
        rw [vectorSpan_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        simp only [vsub_eq_sub, map_sub, SetLike.mem_coe]
        exact vsub_mem_vectorSpan ℝ (mem_image_of_mem ext (subset_convexHull ℝ _ ha))
          (mem_image_of_mem ext (subset_convexHull ℝ _ hb))
      exact hle (Submodule.mem_map_of_mem hw)
    obtain ⟨hoff, hsum⟩ := support_of_mem_vectorSpan
      (image_subset_iff.2 fun y hy => hts y (hhull hy)) hwext
    have hind := (K.indep hq).comp_embedding (⟨fun v : s => ⟨π v, hqi ▸ Finset.mem_image_of_mem π v.2⟩,
      fun v v' h => Subtype.ext (L.injOn_vertexMap s hs.1 v.2 v'.2 (congrArg Subtype.val h))⟩ :
        s ↪ q)
    have hz := affineIndependent_iff.1 hind Finset.univ (fun v : s => ext w v)
      (by rwa [Finset.sum_coe_sort s (ext w)])
      (by
        show ∑ v : s, ext w v • π v = 0
        rw [Finset.sum_coe_sort s fun v => ext w v • π v, ← hAm w s hoff, h0])
    refine funext fun i => ?_
    have : ext w (e i) = 0 := by
      by_cases hi : e i ∈ s
      · exact hz ⟨e i, hi⟩ (Finset.mem_univ _)
      · exact hoff _ hi
    simpa [ext, e.injective.extend_apply] using this
  -- the middle is covered, and becomes piecewise affine after a homeomorphism of space
  set O := {x : E3 | supNorm x ∈ Ioo (1 / 4 : ℝ) 4} with hO
  set C := F '' (Subtype.val '' {w : range c | supNorm (Φ w : E3) ∈ Icc (1 / 2 : ℝ) 2}) with hC
  have hO0 : (0 : E3) ∉ O := fun h => by
    have := h.1
    simp [supNorm] at this
    linarith
  have hOA : ∀ x : range c, F x ∈ O → (x : X) ∈ A := fun x hx =>
    ⟨x, by rw [mem_ofPred_eq, ← hFΦ]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
  have hOf : O ⊆ (F ∘ h₂) '' K₂.space := fun x hx => by
    set x' := Φ.symm ⟨x, fun h => hO0 (h ▸ hx)⟩ with hx'
    have hFx : F x' = x := by rw [hFΦ, hx', Φ.apply_symm_apply]
    have hx'A : (x' : X) ∈ A := hOA x' (hFx.symm ▸ hx)
    set w := L.homeo.symm x' with hw
    obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 w.2
    have hwA : L.homeo w ∈ A := by rwa [hw, L.homeo.apply_symm_apply]
    obtain ⟨y, hy, hyw⟩ := hcov s ⟨hs, w, hws, hwA⟩ w hws
    have hyx : h₂ y = x' := by
      rw [hh₂ y hy, ← L.homeo.apply_symm_apply (x' : X)]
      exact congrArg L.homeo (Subtype.ext hyw)
    exact ⟨y, hQK₂ ⟨hy, hyx ▸ hx'A⟩, (congrArg F hyx).trans hFx⟩
  have hCc : IsCompact C := (isCompact_shell Φ (by norm_num)).image_of_continuousOn
    (fun x hx => (hFc x (by obtain ⟨w, -, rfl⟩ := hx; exact w.2)).continuousWithinAt)
  have hCO : C ⊆ O := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hFΦ]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨Γ, Vs, hΓ, hVs, hCV, hPA⟩ :=
    hC1.exists_piecewiseAffine_correction (isOpen_Ioo.preimage continuous_supNorm) hOf hCc hCO
  have hΓ0 : Γ 0 = 0 := hΓ 0 hO0
  set ψ : range c ≃ₜ {x : E3 // x ≠ 0} := Φ.trans (Γ.subtype fun x =>
    ⟨fun hx h => hx (Γ.injective (h.trans hΓ0.symm)), fun hx h => hx (h ▸ hΓ0)⟩) with hψ
  have hψv : ∀ w : range c, (ψ w : E3) = Γ (F w) := fun w => by rw [hFΦ]; rfl
  obtain ⟨g, hgc, hgψ, hgout⟩ := exists_levelFunction hc.isOpen_range ψ
  set S := Subtype.val '' {w : range c | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)} with hS
  have hSO : ∀ w : range c, supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2) → F w ∈ O := by
    intro w hw
    by_contra h
    rw [hψv, hΓ _ h] at hw
    exact h ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hSA : S ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    exact hOA w (hSO w hw)
  -- the height on the piece
  have hg₂ : IsPiecewiseAffineOn (g ∘ h₂) Km.space := by
    refine isPiecewiseAffineOn_of_locally fun y hy => ?_
    by_cases hyS : h₂ y ∈ S
    · obtain ⟨w, hw, hwy⟩ := hyS
      set Ω := range c ∩ F ⁻¹' (O ∩ Γ ⁻¹' Vs) with hΩ
      have hΩo : IsOpen Ω := ContinuousOn.isOpen_inter_preimage
        (fun x hx => (hFc x hx).continuousWithinAt) hc.isOpen_range
        ((isOpen_Ioo.preimage continuous_supNorm).inter (hVs.preimage Γ.continuous))
      obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hh₂c Ω hΩo
      have hΓV : Γ (F w) ∈ Vs := by
        refine hCV ?_
        have hx : Γ (F w) ≠ 0 := hψv w ▸ (ψ w).2
        refine ⟨_, ⟨Φ.symm ⟨Γ (F w), hx⟩, ?_, rfl⟩, by rw [hFΦ, Φ.apply_symm_apply]⟩
        rw [mem_ofPred_eq, Φ.apply_symm_apply]
        rw [mem_ofPred_eq, hψv] at hw
        exact ⟨hw.1, hw.2.trans (by norm_num)⟩
      refine ⟨v, hv, (hveq.subset ⟨show h₂ y ∈ Ω from hwy ▸ ⟨w.2, hSO w hw, hΓV⟩, hy⟩).1, ?_⟩
      have hmaps : ∀ z ∈ Km.space ∩ v,
          z ∈ K₂.space ∩ (Γ ∘ (F ∘ h₂)) ⁻¹' Vs := fun z hz => by
        obtain ⟨⟨hzW, hzO, hzV⟩, -⟩ := hveq.superset ⟨hz.2, hz.1⟩
        exact ⟨hQK₂ ⟨hz.1, hOA ⟨h₂ z, hzW⟩ hzO⟩, hzV⟩
      refine ((isPiecewiseAffineOn_cutHeight.comp hPA (mapsTo_univ _ _)).mono hmaps).congr
        fun z hz => ?_
      obtain ⟨⟨hzW, -⟩, -⟩ := hveq.superset ⟨hz.2, hz.1⟩
      exact (hgψ ⟨h₂ z, hzW⟩).trans (congrArg cutHeight (hψv ⟨h₂ z, hzW⟩))
    · have hSc : IsClosed S := (isCompact_shell ψ (by norm_num)).isClosed
      obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hh₂c (Sᶜ ∩ g ⁻¹' Metric.ball (g (h₂ y)) 1)
        (hSc.isOpen_compl.inter (Metric.isOpen_ball.preimage hgc))
      refine ⟨v, hv, (hveq.subset ⟨⟨hyS, Metric.mem_ball_self one_pos⟩, hy⟩).1, ?_⟩
      refine (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ (Fin N → ℝ) (g (h₂ y))) _).congr fun z hz => ?_
      obtain ⟨⟨hzS, hzb⟩, -⟩ := hveq.superset ⟨hz.2, hz.1⟩
      obtain ⟨m, hm⟩ := hgout _ hzS
      obtain ⟨m', hm'⟩ := hgout _ hyS
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq, hm, hm', add_sub_add_right_eq_sub,
        ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff,
        sub_eq_zero] at hzb
      show g (h₂ z) = g (h₂ y)
      rw [hm, hm', hzb]
  refine ⟨ψ, g, T₀, hT₀fin, fun s hs => hs.1, hgc, hgψ, hgout,
    fun s hs hs' w hws hwS => hs' ⟨hs, w, hws, hSA hwS⟩, fun s hs => ?_⟩
  obtain ⟨q, hq, hqs⟩ := L.exists_mem_faces s hs.1
  have hqi : s.image π = q := Finset.coe_injective (by rw [Finset.coe_image]; exact hqs)
  let b : E → Fin N → ℝ := fun z i =>
    if h : z ∈ s.image π then (if e i = (Finset.mem_image.1 h).choose then 1 else 0) else 0
  obtain ⟨Bs, hBs⟩ := exists_affineMap_eq (hqi ▸ K.indep hq : AffineIndependent ℝ
    ((↑) : s.image π → E)) b
  have hBw : ∀ w ∈ cell s, Bs (∑ v ∈ s, w v • π v) = w ∘ e := fun w hw => funext fun i => by
    rw [affineMap_sum Bs s w hw.2.2 π, Finset.sum_apply]
    have hbv : ∀ v ∈ s, Bs (π v) i = if e i = v then 1 else 0 := fun v hv => by
      have hm := Finset.mem_image_of_mem π hv
      rw [hBs _ hm]
      simp only [b, dif_pos hm]
      rw [L.injOn_vertexMap s hs.1 (Finset.mem_image.1 hm).choose_spec.1 hv
        (Finset.mem_image.1 hm).choose_spec.2]
    rw [Finset.sum_congr rfl fun v hv => by rw [Pi.smul_apply, smul_eq_mul, hbv v hv, mul_ite,
      mul_one, mul_zero], Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hw.1 _ h).symm
  have hBm : ∀ w ∈ cell s, w ∘ e ∈ Km.space ∧ ext (w ∘ e) = w := fun w hw => by
    obtain ⟨y, hy, hyw⟩ := hcov s hs w hw
    have : w ∘ e = y := funext fun i => by
      rw [Function.comp_apply, ← hyw, e.injective.extend_apply]
    exact this ▸ ⟨hy, hyw⟩
  refine ⟨(g ∘ h₂) ∘ Bs, hg₂.comp (isPiecewiseAffineOn_continuousAffineMap Bs _) fun y hy => ?_,
    fun w hw => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := exists_weights_of_mem_hull (L.injOn_vertexMap s hs.1) hy
    rw [hBw w hw]
    exact (hBm w hw).1
  · show g (h₂ (Bs _)) = _
    rw [hBw w hw, hh₂ _ (hBm w hw).1]
    exact congrArg (g ∘ L.homeo) (Subtype.ext (hBm w hw).2)

end EquivariantSphere
