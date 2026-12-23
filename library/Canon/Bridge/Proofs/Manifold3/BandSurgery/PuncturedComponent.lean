/-
Components of a surface compressed along a rim that is essential for a map to the circle.
-/
import Canon.Bridge.Proofs.Surface.ChiMinusDiscs
import Canon.Bridge.Proofs.Surface.CompressedComponent

/-!
# No sphere and no disc beside an essential compression

Let a map of a surface be null on the boundary circles that are null in the manifold and not on
the rim of a compression. Then a component of the compressed surface other than the whole has
Euler characteristic at most zero: in a sphere or a disc the rim would be null after the map.

## Main results

* `Canon.IsCompressionChart.eulerChar_nonpos_of_rim`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- In a punctured disc a map is null on every loop if it is null on the rim. -/
private theorem nullhomotopic_comp_puncturedDisc {Y : Type*} [TopologicalSpace Y] {p₀ : E2}
    (hp₀ : ‖p₀‖ < 1) (ψ : C({q : E2 // ‖q‖ ≤ 1 ∧ q ≠ p₀}, Y))
    (r : C(sphere (0 : E2) 1, {q : E2 // ‖q‖ ≤ 1 ∧ q ≠ p₀})) (hr : ∀ z, (r z : E2) = z)
    (hrim : (ψ.comp r).Nullhomotopic) (ℓ : C(sphere (0 : E2) 1, {q : E2 // ‖q‖ ≤ 1 ∧ q ≠ p₀})) :
    (ψ.comp ℓ).Nullhomotopic := by
  have hne : ∀ z, (ℓ z : E2) - p₀ ≠ 0 := fun z => sub_ne_zero.2 (ℓ z).2.2
  let u : C(sphere (0 : E2) 1, sphere (0 : E2) 1) :=
    ⟨fun z => ⟨‖(ℓ z : E2) - p₀‖⁻¹ • ((ℓ z : E2) - p₀),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne z))⟩,
      ((((continuous_subtype_val.comp ℓ.continuous).sub continuous_const).norm.inv₀ fun z =>
        norm_ne_zero_iff.2 (hne z)).smul ((continuous_subtype_val.comp ℓ.continuous).sub
          continuous_const)).subtype_mk _⟩
  have hmem : ∀ (s : unitInterval) z,
      ‖(1 - (s : ℝ)) • (ℓ z : E2) + (s : ℝ) • (u z : E2)‖ ≤ 1 ∧
        (1 - (s : ℝ)) • (ℓ z : E2) + (s : ℝ) • (u z : E2) ≠ p₀ := by
    intro s z
    have hu : ‖(u z : E2)‖ = 1 := mem_sphere_zero_iff_norm.1 (u z).2
    refine ⟨?_, fun h => ?_⟩
    · simpa using (convex_closedBall (0 : E2) 1) (mem_closedBall_zero_iff.2 (ℓ z).2.1)
        (mem_closedBall_zero_iff.2 hu.le) (by linarith [s.2.2]) s.2.1 (by ring)
    have hd : (ℓ z : E2) - p₀ = ‖(ℓ z : E2) - p₀‖ • (u z : E2) := by
      show _ = _ • (_ • _)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne z)), one_smul]
    have h1 : ((1 - (s : ℝ)) * ‖(ℓ z : E2) - p₀‖ + s) • (u z : E2) = (s : ℝ) • p₀ := by
      rw [add_smul, mul_smul, ← hd]
      linear_combination (norm := module) h
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg s.2.1, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith [s.2.2])
        (norm_nonneg _)) s.2.1)] at h2
    have h3 : 0 < ‖(ℓ z : E2) - p₀‖ := norm_pos_iff.2 (hne z)
    rcases s.2.1.lt_or_eq with hs | hs
    · nlinarith [mul_lt_mul_of_pos_left hp₀ hs, mul_nonneg (sub_nonneg.2 s.2.2) h3.le]
    · rw [← hs] at h2
      nlinarith
  obtain ⟨y, hy⟩ := hrim.comp_left u
  refine ⟨y, ContinuousMap.Homotopic.trans ⟨?_⟩ hy⟩
  exact
    { toFun := fun w => ψ ⟨_, hmem w.1 w.2⟩
      continuous_toFun := ψ.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (ℓ.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (u.continuous.comp continuous_snd)))) _)
      map_zero_left := fun z => congrArg ψ (Subtype.ext (by simp))
      map_one_left := fun z => congrArg ψ (Subtype.ext (by simp [hr])) }

/-- A sphere without a point has only null loops. -/
private theorem nullhomotopic_punctured_sphere {D : Type*} [TopologicalSpace D]
    (h : D ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : D)
    (ℓ : C(sphere (0 : E2) 1, ({c}ᶜ : Set D))) : ℓ.Nullhomotopic := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let φ := stereographic' 2 (h c)
  have hc : ∀ x : ({c}ᶜ : Set D), h x.1 ∈ φ.source := fun x => by
    rw [stereographic'_source]
    exact fun e => x.2 (h.injective e)
  let toPlane : C(({c}ᶜ : Set D), E2) := ⟨fun x => φ (h x.1),
    φ.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val) hc⟩
  let back : C(E2, ({c}ᶜ : Set D)) := ⟨fun q => ⟨h.symm (φ.symm q), fun e => by
      have hq : φ.symm q ∈ φ.source := φ.map_target (by rw [stereographic'_target]; trivial)
      rw [stereographic'_source] at hq
      exact hq (by rw [← show h.symm (φ.symm q) = c from e]; simp)⟩,
    (h.symm.continuous.comp (φ.continuousOn_symm.comp_continuous continuous_id fun q => by
      rw [stereographic'_target]; trivial)).subtype_mk _⟩
  have hback : back.comp toPlane = ContinuousMap.id _ := ContinuousMap.ext fun x => Subtype.ext (by
    show h.symm (φ.symm (φ (h x.1))) = x.1
    rw [φ.left_inv (hc x), h.symm_apply_apply])
  rw [show ℓ = back.comp (toPlane.comp ℓ) by
    rw [← ContinuousMap.comp_assoc, hback, ContinuousMap.id_comp]]
  exact ((id_nullhomotopic E2).comp_left (toPlane.comp ℓ)).comp_right back

namespace IsCompressionChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- Every component of a compressed connected surface has one of the centres. -/
theorem exists_centre_mem_component (he : IsCompressionChart S e) (hc : IsConnected S)
    (hS' : IsSmoothTwoSidedSurface (compressed S e)) {y : M} (hy : y ∈ compressed S e) :
    ∃ t : ℝ, |t| = centreHeight ∧ e (0, t) ∈ connectedComponentIn (compressed S e) y := by
  set Z := connectedComponentIn (compressed S e) y
  by_contra! h
  have hsub : Z ⊆ compressed S e \ compressionCentres e := fun z hz =>
    ⟨connectedComponentIn_subset _ _ hz, by
      rintro (rfl | rfl)
      · exact h centreHeight (abs_of_pos centreHeight.pos) hz
      · exact h (-centreHeight) (by rw [abs_neg, abs_of_pos centreHeight.pos]) hz⟩
  have hrimc : IsClosed (compressionRim e) :=
    (((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
      (e.continuousOn.mono fun p hp => he.mem_source
        (by rw [mem_sphere_zero_iff_norm.1 hp.1]; exact one_lt_two)
        (by simp [mem_singleton_iff.1 hp.2]))).isClosed
  let H := he.cutHomeomorph
  let A : Set S := {x | ∃ hx : (x : M) ∉ compressionRim e, (H ⟨x, x.2, hx⟩ : M) ∈ Z}
  have hAo : IsOpen A := by
    let O : Set M := (compressed S e \ Z)ᶜ
    have hO : IsOpen O := (hS'.isClosed_component y).2.isOpen_compl
    let R : Set S := Subtype.val ⁻¹' (compressionRim e)ᶜ
    have hR : IsOpen R := hrimc.isOpen_compl.preimage continuous_subtype_val
    let j : R → M := fun x => (H ⟨x.1.1, x.1.2, x.2⟩ : M)
    have hj : Continuous j := by fun_prop
    have hA : A = Subtype.val '' (j ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨hx, hxZ⟩
        exact ⟨⟨x, hx⟩, fun h => h.2 hxZ, rfl⟩
      · rintro ⟨⟨z, hz⟩, hzO, rfl⟩
        exact ⟨hz, not_not.1 fun h => hzO ⟨(H _).2.1, h⟩⟩
    rw [hA]
    exact hR.isOpenMap_subtype_val _ (hO.preimage hj)
  have hAc : IsClosed A := by
    have : CompactSpace Z := isCompact_iff_compactSpace.1 (hS'.isClosed_component y).1.isCompact
    let k : Z → S := fun z => ⟨(H.symm ⟨z.1, hsub z.2⟩ : M), (H.symm _).2.1⟩
    have hk : Continuous k := by fun_prop
    have hA : A = range k := by
      ext x
      constructor
      · rintro ⟨hx, hxZ⟩
        exact ⟨⟨_, hxZ⟩, Subtype.ext
          (congrArg Subtype.val (H.symm_apply_apply ⟨x.1, x.2, hx⟩) :)⟩
      · rintro ⟨z, rfl⟩
        refine ⟨(H.symm ⟨z.1, hsub z.2⟩).2.2, ?_⟩
        show (H (H.symm ⟨z.1, hsub z.2⟩) : M) ∈ Z
        rw [H.apply_symm_apply]
        exact z.2
    rw [hA]
    exact (isCompact_range hk).isClosed
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hc
  have hAne : A.Nonempty := by
    refine ⟨⟨_, (H.symm ⟨y, hsub (mem_connectedComponentIn hy)⟩).2.1⟩,
      (H.symm ⟨y, hsub (mem_connectedComponentIn hy)⟩).2.2, ?_⟩
    show (H (H.symm ⟨y, _⟩) : M) ∈ Z
    rw [H.apply_symm_apply]
    exact mem_connectedComponentIn hy
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E2) (x := 0) (r := 1)).2 zero_le_one
  have hvs : (v, (0 : ℝ)) ∈ e.source :=
    he.mem_source (by rw [mem_sphere_zero_iff_norm.1 hv]; exact one_lt_two) (by simp)
  have hvS : e (v, 0) ∈ S := (he.mem_iff _ hvs).2 (mem_sphere_zero_iff_norm.1 hv)
  obtain ⟨hv', -⟩ : (⟨e (v, 0), hvS⟩ : S) ∈ A :=
    (IsClopen.eq_univ ⟨hAc, hAo⟩ hAne).ge (mem_univ _)
  exact hv' ⟨(v, 0), ⟨hv, rfl⟩, rfl⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The rim, as a loop in the surface. -/
theorem exists_rimLoop (he : IsCompressionChart S e) :
    ∃ r : C(sphere (0 : E2) 1, S), ∀ z : sphere (0 : E2) 1, (r z : M) = e ((z : E2), 0) := by
  have hs : ∀ z : sphere (0 : E2) 1, ((z : E2), (0 : ℝ)) ∈ e.source := fun z =>
    he.mem_source (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_lt_two) (by simp)
  exact ⟨⟨fun z => ⟨e ((z : E2), 0), (he.mem_iff _ (hs z)).2 (mem_sphere_zero_iff_norm.1 z.2)⟩,
    (e.continuousOn.comp_continuous (by fun_prop) hs).subtype_mk _⟩, fun z => rfl⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The part of the band on one side of the rim goes to the component of the centre there. -/
private theorem bandToDisc_mem_component (he : IsCompressionChart S e) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (hst : s * t = centreHeight) {v : E2} (hv : ‖v‖ = 1) {b : ℝ}
    (hb : 0 < b) (hb1 : b < 1) :
    e (bandToDisc (v, s * b)) ∈ connectedComponentIn (compressed S e) (e (0, t)) := by
  obtain ⟨hs1, rfl⟩ : |s| = 1 ∧ t = s * centreHeight := by
    rcases hs with rfl | rfl <;> exact ⟨by norm_num, by linarith⟩
  have hlow : ∀ a ∈ Ioc 0 b, s * a ≠ 0 ∧ |s * a| < 1 := fun a ha => by
    rw [abs_mul, hs1, one_mul, abs_of_pos ha.1]
    exact ⟨mul_ne_zero (by rintro rfl; simp at hs1) ha.1.ne', ha.2.trans_lt hb1⟩
  have hsrc : ∀ a ∈ Ioc 0 b, bandToDisc (v, s * a) ∈ e.source ∧
      e (bandToDisc (v, s * a)) ∈ compressed S e := fun a ha => by
    obtain ⟨h1, -, hle, hlt⟩ := bandToDisc_mem (p := (v, s * a)) hv (hlow a ha).1 (hlow a ha).2
    have h := he.mem_source (hle.trans_lt one_lt_two) hlt
    exact ⟨h, (mem_compressed_iff h).2 h1⟩
  have hc := he.centre_mem_source (c := s * centreHeight) (by
    rw [abs_mul, hs1, one_mul, abs_of_pos centreHeight.pos])
  have hpre : IsPreconnected ((fun a => e (bandToDisc (v, s * a))) '' Ioc 0 b) :=
    isPreconnected_Ioc.image _ fun a ha => (((e.continuousAt (hsrc a ha).1).comp
      (continuousAt_bandToDisc (p := (v, s * a)) (hlow a ha).1)).comp
        (f := fun a => (v, s * a)) (by fun_prop)).continuousWithinAt
  have hlim : Tendsto (fun a => e (bandToDisc (v, s * a))) (𝓝[>] 0)
      (𝓝 (e (0, s * centreHeight))) := by
    refine (e.continuousAt hc).tendsto.comp ?_
    have h0 : Tendsto (fun a => s * a) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul s).tendsto' 0 0 (mul_zero s)).mono_left nhdsWithin_le_nhds
    obtain ⟨h1, h2⟩ := tendsto_bandToDisc (v := fun _ => v) (.of_forall fun _ => hv) h0
    rcases hs with rfl | rfl
    · simpa using h1 (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => by linarith)
    · simpa using h2 (eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => by linarith)
  refine (hpre.subset_closure (subset_insert (e (0, s * centreHeight)) _) (insert_subset
    (mem_closure_of_tendsto hlim ?_) subset_closure)).subset_connectedComponentIn
      (mem_insert _ _) (insert_subset ?_ ?_) (mem_insert_of_mem _ ⟨b, ⟨hb, le_rfl⟩, rfl⟩)
  · filter_upwards [Ioc_mem_nhdsGT hb] with a ha using mem_image_of_mem _ ha
  · rw [mem_compressed_iff hc, norm_zero, ← compressionProfile.apply_abs, abs_mul, hs1, one_mul,
      compressionProfile.apply_abs, centreHeight.compressionProfile_eq]
    simp
  · rintro _ ⟨a, ha, rfl⟩
    exact (hsrc a ha).2

/-- **No sphere and no disc beside an essential compression.** If a map of a connected surface to
a space is null on the embedded loops in the boundary that are null in the manifold and not null on the rim
of a compression, a component of the compressed surface that is not all of it has Euler
characteristic at most zero. -/
theorem eulerChar_nonpos_of_rim (he : IsCompressionChart S e)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hc : IsConnected S)
    (hS' : IsSmoothTwoSidedSurface (compressed S e)) {Y : Type*} [TopologicalSpace Y]
    (ρ : C(S, Y))
    (hρ : ∀ γ : C(sphere (0 : E2) 1, S), Injective γ →
      (∀ z, (γ z : M) ∈ manifoldBoundary 3 M) →
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp γ).Nullhomotopic →
        (ρ.comp γ).Nullhomotopic)
    (r : C(sphere (0 : E2) 1, S)) (hr : ∀ z : sphere (0 : E2) 1, (r z : M) = e ((z : E2), 0))
    (hrn : ¬ (ρ.comp r).Nullhomotopic) {y : M} (hy : y ∈ compressed S e)
    (hne : connectedComponentIn (compressed S e) y ≠ compressed S e) {d : ℤ}
    (hd : HasEulerChar (connectedComponentIn (compressed S e) y) d) : d ≤ 0 := by
  set T := compressed S e
  set D := connectedComponentIn T y
  obtain ⟨t, ht, htD⟩ := he.exists_centre_mem_component hc hS' hy
  -- the other centre is outside
  have hother : e (0, -t) ∉ D := fun h => hne (Subset.antisymm (connectedComponentIn_subset _ _)
    fun z hz => by
      obtain ⟨u, hu, huz⟩ := he.exists_centre_mem_component hc hS' hz
      have huD : e (0, u) ∈ D := by
        rcases abs_eq_abs.1 (hu.trans ht.symm) with rfl | rfl
        exacts [htD, h]
      have : D = connectedComponentIn T z :=
        (connectedComponentIn_eq huD).trans (connectedComponentIn_eq huz).symm
      exact this ▸ mem_connectedComponentIn hz)
  set c := e ((0 : E2), t)
  have hDc : ∀ x ∈ D, x ≠ c → x ∈ T \ compressionCentres e := fun x hx hxc =>
    ⟨connectedComponentIn_subset _ _ hx, fun hmem => by
      rcases abs_eq_abs.1 (ht.trans (abs_of_pos centreHeight.pos).symm) with h | h <;>
        rcases hmem with h' | h'
      · exact hxc (h'.trans (by rw [← h]))
      · exact hother (by rw [h, ← show x = _ from h']; exact hx)
      · exact hother (by rw [h, neg_neg, ← h']; exact hx)
      · exact hxc ((show x = _ from h').trans (by rw [← h]))⟩
  let X := {x : M // x ∈ D ∧ x ≠ c}
  let back : C(X, S) := ⟨fun x => ⟨ofCompressed e x.1,
      (he.mapsTo_ofCompressed (hDc x x.2.1 x.2.2)).1⟩,
    (he.continuousOn_ofCompressed.comp_continuous continuous_subtype_val
      fun x => hDc x x.2.1 x.2.2).subtype_mk _⟩
  -- the band at half height on the side of the centre
  obtain ⟨s, hs, hst⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * t = centreHeight := by
    rcases abs_eq_abs.1 (ht.trans (abs_of_pos centreHeight.pos).symm) with h | h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  have hsabs : |s * (1 / 2)| < 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s * (1 / 2) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hband : ∀ z : sphere (0 : E2) 1,
      e (bandToDisc ((z : E2), s * (1 / 2))) ∈ D ∧
        e (bandToDisc ((z : E2), s * (1 / 2))) ≠ c := fun z => by
    have hz := mem_sphere_zero_iff_norm.1 z.2
    obtain ⟨-, h2, hle, hlt⟩ := bandToDisc_mem (p := ((z : E2), s * (1 / 2))) hz hs0 hsabs
    refine ⟨?_, fun h => h2 (congrArg Prod.fst (e.injOn
      (he.mem_source (hle.trans_lt one_lt_two) hlt) (he.centre_mem_source ht) h))⟩
    rw [show D = connectedComponentIn T c from connectedComponentIn_eq htD]
    exact he.bandToDisc_mem_component hs hst hz (by norm_num) (by norm_num)
  let ℓ : C(sphere (0 : E2) 1, X) := ⟨fun z => ⟨_, hband z⟩, by
    refine Continuous.subtype_mk (e.continuousOn.comp_continuous ?_ fun z => ?_) _
    · simp only [bandToDisc]
      fun_prop
    · obtain ⟨-, -, hle, hlt⟩ :=
        bandToDisc_mem (p := ((z : E2), s * (1 / 2))) (mem_sphere_zero_iff_norm.1 z.2) hs0 hsabs
      exact he.mem_source (hle.trans_lt one_lt_two) hlt⟩
  -- after the map it is the rim
  have hℓ : ¬ ((ρ.comp back).comp ℓ).Nullhomotopic := by
    have hsrc : ∀ (a : unitInterval) (z : sphere (0 : E2) 1),
        ((z : E2), (a : ℝ) * (s * (1 / 2))) ∈ e.source := fun a z =>
      he.mem_source (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_lt_two) (by
        rw [abs_mul, abs_of_nonneg a.2.1]
        nlinarith [a.2.2, abs_nonneg (s * (1 / 2)), hsabs, a.2.1])
    rintro ⟨w, hw⟩
    refine hrn ⟨w, ContinuousMap.Homotopic.trans ⟨?_⟩ hw⟩
    exact
      { toFun := fun q => ρ ⟨e ((q.2 : E2), (q.1 : ℝ) * (s * (1 / 2))),
          (he.mem_iff _ (hsrc q.1 q.2)).2 (mem_sphere_zero_iff_norm.1 q.2.2)⟩
        continuous_toFun := ρ.continuous.comp ((e.continuousOn.comp_continuous
          (f := fun q : unitInterval × sphere (0 : E2) 1 => ((q.2 : E2), (q.1 : ℝ) * (s * (1 / 2))))
          (by fun_prop) fun q => hsrc q.1 q.2).subtype_mk _)
        map_zero_left := fun z => congrArg ρ (Subtype.ext (by simp [hr]))
        map_one_left := fun z => congrArg ρ (Subtype.ext (by
          show e ((z : E2), ((1 : unitInterval) : ℝ) * (s * (1 / 2))) =
            ofCompressed e (e (bandToDisc ((z : E2), s * (1 / 2))))
          have hz : ‖(z : E2)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
          obtain ⟨-, -, hle, hlt⟩ := bandToDisc_mem (p := ((z : E2), s * (1 / 2))) hz hs0 hsabs
          have hp := he.mem_source (hle.trans_lt one_lt_two) hlt
          rw [ofCompressed, if_pos (e.map_source hp), e.left_inv hp,
            discToBand_bandToDisc hz hs0 hsabs, Set.Icc.coe_one, one_mul])) }
  by_contra! hd0
  have hDs : IsSmoothTwoSidedSurface D := hS'.component y
  obtain ⟨g, n, htype⟩ := hDs.exists_isOfType o (isConnected_connectedComponentIn_iff.2 hy)
  have hgn := hd.unique htype.hasEulerChar
  obtain rfl : g = 0 := by omega
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · -- a sphere
    obtain ⟨h⟩ := htype.nonempty_homeomorph_of_zero.2 rfl
    let into : C(X, ({⟨c, htD⟩}ᶜ : Set D)) :=
      ⟨fun x => ⟨⟨x.1, x.2.1⟩, fun e => x.2.2 (congrArg Subtype.val e)⟩, by fun_prop⟩
    let out : C(({⟨c, htD⟩}ᶜ : Set D), X) :=
      ⟨fun x => ⟨x.1.1, x.1.2, fun e => x.2 (Subtype.ext e)⟩, by fun_prop⟩
    refine hℓ ?_
    rw [show (ρ.comp back).comp ℓ = ((ρ.comp back).comp out).comp (into.comp ℓ) from rfl]
    exact (nullhomotopic_punctured_sphere h _ (into.comp ℓ)).comp_right _
  · -- a disc
    obtain ⟨h⟩ := htype.nonempty_homeomorph_closedBall
    let p₀ : closedBall (0 : E2) 1 := h ⟨c, htD⟩
    have hcint : c ∉ manifoldBoundary 3 M := by
      rw [manifoldBoundary_eq_boundary]
      exact fun hb => disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
        (he.target_subset (e.map_source (he.centre_mem_source ht))) hb
    have hbd : ∀ p : closedBall (0 : E2) 1,
        ‖(p : E2)‖ = 1 ↔ (h.symm p : M) ∈ manifoldBoundary 3 M := fun p => by
      rw [← mem_manifoldBoundary_closedBall_iff, ← hDs.mem_boundary_iff (h.symm p),
        ← image_manifoldBoundary h]
      exact ⟨fun ⟨q, hq, e⟩ => by rwa [← e, h.symm_apply_apply],
        fun hq => ⟨_, hq, h.apply_symm_apply p⟩⟩
    have hp₀ : ‖(p₀ : E2)‖ < 1 := (mem_closedBall_zero_iff.1 p₀.2).lt_of_ne fun e =>
      hcint (by simpa [p₀] using (hbd p₀).1 e)
    let Q := {q : E2 // ‖q‖ ≤ 1 ∧ q ≠ p₀}
    let out : C(Q, X) := ⟨fun q => ⟨(h.symm ⟨q.1, mem_closedBall_zero_iff.2 q.2.1⟩ : M),
      (h.symm _).2, fun e => q.2.2 (by
        rw [show (q.1 : E2) = (⟨q.1, mem_closedBall_zero_iff.2 q.2.1⟩ : closedBall (0 : E2) 1).1
          from rfl, ← h.apply_symm_apply ⟨q.1, mem_closedBall_zero_iff.2 q.2.1⟩,
          show h.symm _ = (⟨c, htD⟩ : D) from Subtype.ext e])⟩, by fun_prop⟩
    let into : C(X, Q) := ⟨fun x => ⟨(h ⟨x.1, x.2.1⟩ : E2), mem_closedBall_zero_iff.1 (h _).2,
      fun e => x.2.2 (congrArg Subtype.val (h.injective (Subtype.ext e)))⟩, by fun_prop⟩
    let rr : C(sphere (0 : E2) 1, Q) := ⟨fun z => ⟨z.1, (mem_sphere_zero_iff_norm.1 z.2).le,
      fun e => hp₀.ne (e ▸ mem_sphere_zero_iff_norm.1 z.2)⟩, by fun_prop⟩
    have hio : (out.comp (into.comp ℓ)) = ℓ := ContinuousMap.ext fun z => Subtype.ext (by
      show ((h.symm ⟨(h ⟨(ℓ z).1, (ℓ z).2.1⟩ : E2), _⟩ : D) : M) = (ℓ z : M)
      simp)
    refine hℓ ?_
    rw [← hio]
    refine nullhomotopic_comp_puncturedDisc hp₀ ((ρ.comp back).comp out) rr (fun z => rfl) ?_
      (into.comp ℓ)
    let γ : C(sphere (0 : E2) 1, S) := back.comp (out.comp rr)
    have hbdy : ∀ z, (γ z : M) = (out (rr z) : M) ∧ (γ z : M) ∈ manifoldBoundary 3 M := fun z => by
      have hb := (hbd ⟨z.1, sphere_subset_closedBall z.2⟩).1 (mem_sphere_zero_iff_norm.1 z.2)
      have hnt : (out (rr z) : M) ∉ e.target := fun ht' => by
        rw [manifoldBoundary_eq_boundary] at hb
        exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset ht') hb
      have : (γ z : M) = out (rr z) := if_neg hnt
      exact ⟨this, this ▸ hb⟩
    refine hρ γ (fun z w hzw => ?_) (fun z => (hbdy z).2) ?_
    · have h1 : (out (rr z) : M) = out (rr w) := by
        rw [← (hbdy z).1, ← (hbdy w).1, hzw]
      exact Subtype.ext (congrArg Subtype.val (h.symm.injective (Subtype.ext h1)) :)
    let d : C(closedBall (0 : E2) 1, M) := ⟨fun p => (h.symm p : M), by fun_prop⟩
    let i : C(sphere (0 : E2) 1, closedBall (0 : E2) 1) :=
      ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp γ = d.comp i from
      ContinuousMap.ext fun z => (hbdy z).1]
    have : ContractibleSpace (closedBall (0 : E2) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    exact ((id_nullhomotopic _).comp_left i).comp_right d

end IsCompressionChart

end Canon

end
