/-
Smooth open parts of the interior of a cobordism as oriented pieces.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.SignDet

/-!
# Smooth open parts as oriented pieces

A smooth structure on an open part of the interior of an oriented topological 3-manifold has one
orientation which makes the inclusion an oriented piece.  A local diffeomorphism between two
oriented pieces over the same map preserves the orientations.

## Main results

* `FiniteTypeFoundations.carries_spaceClass_of_hasFDerivAt`: the sign of the differential.
* `FiniteTypeFoundations.IsOrientedPiece.preservesAt`: transition maps preserve orientation.
* `FiniteTypeFoundations.exists_isOrientedPiece_subtype`: the piece of a smooth open part.
-/

open AlgebraicTopology Set Filter Topology TopManifold TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- The reindexing of the orientation of space to its dimension. -/
theorem reindex_eq_spaceOrientation_or (w : Orientation ℝ Space (Fin (finrank ℝ Space))) :
    Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w = spaceOrientation ∨
      Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w = -spaceOrientation :=
  Orientation.eq_or_eq_neg _ _ (by simp)

/-- A differentiable map of space carries the standard classes to themselves when its differential
has positive determinant, and to their negatives when it has negative determinant. -/
theorem carries_spaceClass_of_hasFDerivAt {F : Space → Space} {U : Set Space} {q : Space}
    {L : Space →L[ℝ] Space} (hU : IsOpen U) (hq : q ∈ U) (hc : ContinuousOn F U) (hi : InjOn F U)
    (hF : HasFDerivAt F L q) :
    (0 < L.det → Carries spaceClass spaceClass F q) ∧
      (L.det < 0 → Carries spaceClass (-spaceClass) F q) := by
  have hev : ∀ {G : Space → Space}, ContinuousOn G U → ∀ᶠ y in 𝓝 q, ContinuousAt G y :=
    fun hG => Filter.eventually_of_mem (hU.mem_nhds hq)
      fun y hy => hG.continuousAt (hU.mem_nhds hy)
  refine ⟨fun hL => carries_spaceClass_of_isOrientationPreservingAt hU hc hi hq
    (isOrientationPreservingAt_of_hasFDerivAt hF (hev hc) hL), fun hL => ?_⟩
  obtain ⟨R, hR, hdet⟩ := exists_reflection_three
  let R' : Space →L[ℝ] Space := R.toContinuousLinearEquiv
  have hRc : ContinuousOn (⇑R' ∘ F) U := R'.continuous.comp_continuousOn hc
  have hRi : InjOn (⇑R' ∘ F) U := fun a ha b hb e => hi ha hb (R.injective e)
  have hd : 0 < (R'.comp L).det := by
    have h : LinearMap.det (R' : Space →ₗ[ℝ] Space) = -1 := hdet
    show 0 < LinearMap.det ((R' : Space →ₗ[ℝ] Space) ∘ₗ (L : Space →ₗ[ℝ] Space))
    rw [LinearMap.det_comp, h]
    have : LinearMap.det (L : Space →ₗ[ℝ] Space) < 0 := hL
    linarith
  have h1 := (carries_spaceClass_of_isOrientationPreservingAt hU hRc hRi hq
    (isOrientationPreservingAt_of_hasFDerivAt (R'.hasFDerivAt.comp q hF) (hev hRc) hd)).comp
    (carries_spaceClass_reflect _)
  refine h1.congr (Eventually.of_forall fun v => ?_)
  show DoubleModels.reflect 3 (R (F v)) = F v
  rw [hR, DoubleModels.reflect_reflect]

section

variable {W : Type} [TopologicalSpace W] [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
  {oW : Manifold.Orientation (𝓡 3) W} {M : Type} [TopologicalSpace M]
  {o : TopManifold.Orientation 3 M} {j : W → M}

/-- An oriented piece read in a chart carries the standard classes to the classes of the
manifold, or to their negatives, by the sign of its orientation. -/
theorem IsOrientedPiece.carries [T2Space M] (h : IsOrientedPiece oW o j) (w : W) :
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun w) =
        spaceOrientation →
      Carries spaceClass (localClass o) (j ∘ (extChartAt (𝓡 3) w).symm) (extChartAt (𝓡 3) w w)) ∧
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun w) =
        -spaceOrientation →
      Carries spaceClass (-localClass o) (j ∘ (extChartAt (𝓡 3) w).symm)
        (extChartAt (𝓡 3) w w)) := by
  obtain ⟨hg, hint, hcl⟩ := h.2 w
  set e := extChartAt (𝓡 3) w
  have hopen : IsOpen e.target := isOpen_extChartAt_target w
  have hi : InjOn (j ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, h.1.injective hab]
  have hq : e w ∈ e.target := e.map_source (mem_extChartAt_source _)
  have hx : (j ∘ e.symm) (e w) = j w := congrArg j (e.left_inv (mem_extChartAt_source _))
  rw [localClass_eq o ⟨j w, hint⟩] at hcl
  refine ⟨fun hω => ?_, fun hω => ?_⟩
  · rw [hω] at hcl
    refine (hasSimplexClass_iff_carries hg hi hopen Subset.rfl hq (localClass o)).1 ?_
    rw [hx]
    exact hcl
  · rw [hω] at hcl
    have h1 := hcl.neg finrank_euclideanSpace_fin (by norm_num) hopen hi
    rw [show -(-spaceOrientation) = spaceOrientation from
      neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))] at h1
    refine (hasSimplexClass_iff_carries hg hi hopen Subset.rfl hq (-localClass o)).1 ?_
    rw [hx]
    exact h1

variable {W' : Type} [TopologicalSpace W'] [ChartedSpace Space W'] [IsManifold (𝓡 3) ∞ W']
  {oW' : Manifold.Orientation (𝓡 3) W'} {j' : W' → M}

/-- **A transition between oriented pieces preserves their orientations.** -/
theorem IsOrientedPiece.preservesAt [IsManifold (𝓡 3) 1 W] [IsManifold (𝓡 3) 1 W']
    (hM : IsTopologicalManifold 3 M) (h : IsOrientedPiece oW o j)
    (h' : IsOrientedPiece oW' o j') {g : W' → W} {x : W'}
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) (hjg : j ∘ g =ᶠ[𝓝 x] j') :
    oW'.PreservesAt oW g x := by
  have := hM.t2Space
  obtain ⟨Φ, hxΦ, hΦ⟩ := hg
  set e := extChartAt (𝓡 3) x with he_def
  set e' := extChartAt (𝓡 3) (g x) with he'_def
  set F : Space → Space := e' ∘ g ∘ e.symm with hF_def
  set q := e x
  have hx : e.symm q = x := e.left_inv (mem_extChartAt_source _)
  have hgd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := ⟨Φ, hxΦ, hΦ⟩
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) g x := hgd.mdifferentiableAt (by simp)
  let L : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) g x
  have hFd : HasFDerivAt F L q := by
    have h0 := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ] at h0
    exact hasFDerivWithinAt_univ.1 h0
  -- an open set around `q` where everything is read
  set O : Set W' := Φ.source ∩ g ⁻¹' e'.source ∩ {y | j (g y) = j' y}
  have hO : O ∈ 𝓝 x := inter_mem (inter_mem (Φ.open_source.mem_nhds hxΦ)
    (hgd.contMDiffAt.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) (g x)))) hjg
  obtain ⟨O', hO'sub, hO'open, hxO'⟩ := mem_nhds_iff.1 hO
  set U : Set Space := e.target ∩ e.symm ⁻¹' O'
  have hU : IsOpen U := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hO'open
  have hqU : q ∈ U := ⟨e.map_source (mem_extChartAt_source _), by rwa [mem_preimage, hx]⟩
  have hmaps : ∀ p ∈ U, e.symm p ∈ Φ.source ∧ g (e.symm p) ∈ e'.source ∧
      j (g (e.symm p)) = j' (e.symm p) := fun p hp =>
    ⟨(hO'sub hp.2).1.1, (hO'sub hp.2).1.2, (hO'sub hp.2).2⟩
  have hFc : ContinuousOn F U := by
    refine (continuousOn_extChartAt (g x)).comp ?_ fun p hp => (hmaps p hp).2.1
    refine ContinuousOn.comp (t := Φ.source) ?_ ((continuousOn_extChartAt_symm x).mono
      fun p hp => hp.1) fun p hp => (hmaps p hp).1
    exact Φ.contMDiffOn_toFun.continuousOn.congr hΦ
  have hFi : InjOn F U := fun a ha b hb hab => by
    have h1 : g (e.symm a) = g (e.symm b) :=
      e'.injOn (hmaps a ha).2.1 (hmaps b hb).2.1 hab
    rw [hΦ (hmaps a ha).1, hΦ (hmaps b hb).1] at h1
    have h2 := Φ.toPartialEquiv.injOn (hmaps a ha).1 (hmaps b hb).1 h1
    rw [← e.right_inv ha.1, ← e.right_inv hb.1, h2]
  have hFq : F q = e' (g x) := by rw [hF_def, Function.comp_apply, Function.comp_apply, hx]
  have hev : (j ∘ e'.symm) ∘ F =ᶠ[𝓝 q] j' ∘ e.symm := by
    filter_upwards [hU.mem_nhds hqU] with p hp
    show j (e'.symm (e' (g (e.symm p)))) = j' (e.symm p)
    rw [e'.left_inv (hmaps p hp).2.1, (hmaps p hp).2.2]
  obtain ⟨A, hA⟩ : ∃ A : Space ≃ₗ[ℝ] Space, (A : Space →ₗ[ℝ] Space) = L :=
    ⟨(hgd.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, LinearMap.ext fun v => rfl⟩
  have hdet : L.det ≠ 0 := by
    show LinearMap.det (L : Space →ₗ[ℝ] Space) ≠ 0
    rw [← hA]
    exact (LinearEquiv.isUnit_det' A).ne_zero
  -- the signs
  obtain ⟨hp, hn⟩ := carries_spaceClass_of_hasFDerivAt hU hqU hFc hFi hFd
  obtain ⟨k₁, k₂⟩ := h.carries (g x)
  obtain ⟨k₁', k₂'⟩ := h'.carries x
  have hne : localClass o ((j' ∘ e.symm) q) ≠ -localClass o ((j' ∘ e.symm) q) := by
    rw [Function.comp_apply, hx]
    exact (isFamilyOn_localClass o hM).ne_neg (h'.2 x).2.1
  have excl : ∀ {ν : ClassFamily 3 M}, Carries spaceClass ν (j' ∘ e.symm) q →
      Carries spaceClass (-ν) (j' ∘ e.symm) q →
      ν ((j' ∘ e.symm) q) = -ν ((j' ∘ e.symm) q) := fun h1 h2 => h1.unique h2
  let std : Orientation ℝ Space (Fin (finrank ℝ Space)) :=
    Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm) spaceOrientation
  have hstd : ∀ w : Orientation ℝ Space (Fin (finrank ℝ Space)),
      (w = std ↔ Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w =
        spaceOrientation) ∧
      (w = -std ↔ Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) w =
        -spaceOrientation) := fun w => by
    have e : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) std =
        spaceOrientation := reindex_reindex_finCongr _ _
    refine ⟨?_, ?_⟩
    · rw [← e]
      exact (Equiv.apply_eq_iff_eq _).symm
    · rw [← e, ← Orientation.reindex_neg]
      exact (Equiv.apply_eq_iff_eq _).symm
  refine ⟨A, fun v => (LinearMap.congr_fun hA v).trans rfl, ?_⟩
  show Orientation.reindex ℝ Space (finCongr A.finrank_eq)
    (Orientation.map (Fin (finrank ℝ Space)) A (oW'.toFun x)) = oW.toFun (g x)
  rcases lt_or_gt_of_ne hdet with hL | hL
  · have hAd : LinearMap.det (A : Space →ₗ[ℝ] Space) < 0 := hA ▸ hL
    rcases reindex_eq_spaceOrientation_or (oW'.toFun x) with hω' | hω' <;>
      rcases reindex_eq_spaceOrientation_or (oW.toFun (g x)) with hω | hω
    · have h1 := (hn hL).comp ((hFq.symm ▸ k₁ hω :).neg)
      exact absurd (excl (k₁' hω') (h1.congr hev)) hne
    · rw [((hstd _).1).2 hω', ((hstd _).2).2 hω]
      exact (Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq std).2 hAd
    · rw [((hstd _).2).2 hω', ((hstd _).1).2 hω]
      exact (Manifold.Orientation.PreservesAt.reindex_map_neg_eq_iff A A.finrank_eq std std).2
        ((Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff A A.finrank_eq std).2 hAd)
    · have h1 := (hn hL).comp ((hFq.symm ▸ k₂ hω :).neg)
      rw [neg_neg] at h1
      exact absurd (excl (h1.congr hev) (k₂' hω')) hne
  · have hAd : 0 < LinearMap.det (A : Space →ₗ[ℝ] Space) := hA ▸ hL
    rcases reindex_eq_spaceOrientation_or (oW'.toFun x) with hω' | hω' <;>
      rcases reindex_eq_spaceOrientation_or (oW.toFun (g x)) with hω | hω
    · rw [((hstd _).1).2 hω', ((hstd _).1).2 hω]
      exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq std).2 hAd
    · have h1 := (hp hL).comp (hFq.symm ▸ k₂ hω :)
      exact absurd (excl (k₁' hω') (h1.congr hev)) hne
    · have h1 := (hp hL).comp (hFq.symm ▸ k₁ hω :)
      exact absurd (excl (h1.congr hev) (k₂' hω')) hne
    · rw [((hstd _).2).2 hω', ((hstd _).2).2 hω]
      exact (Manifold.Orientation.PreservesAt.reindex_map_neg_eq_neg_iff A A.finrank_eq std std).2
        ((Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq std).2 hAd)

omit [IsManifold (𝓡 3) ∞ W] in
/-- An orientation of a smooth manifold with given classes, in any name of the dimension. -/
theorem exists_orientation_hasSimplexClass {n : ℕ} (hn : n ≠ 0) (e : finrank ℝ Space = n)
    [T2Space W] [IsManifold (𝓡 3) 1 W] (μ : ∀ w : W, homologyAlong ℤ ({w} : Set W) n)
    (hgen : ∀ w, Submodule.span ℤ {μ w} = ⊤) (hμ : IsLocallyConsistent ℤ n μ) :
    ∃ o : Manifold.Orientation (𝓡 3) W, ∀ w,
      HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := 𝓡 3) w) w
        (Orientation.reindex ℝ Space (finCongr e) (o.toFun w)) (μ w) := by
  subst e
  obtain ⟨o, ho⟩ := Manifold.exists_orientation_of_isLocallyConsistent (I := 𝓡 3) hn μ hgen hμ
  refine ⟨o, fun w => ?_⟩
  simp only [finCongr_refl, Orientation.reindex_refl]
  exact ho w

end

/-- **A smooth open part of the interior is an oriented piece** for one orientation. -/
theorem exists_isOrientedPiece_subtype {M : Type} [TopologicalSpace M]
    {o : TopManifold.Orientation 3 M} (hM : IsTopologicalManifold 3 M) (W : Opens M)
    [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W]
    (hW : (W : Set M) ⊆ manifoldInterior 3 M) :
    ∃ oW : Manifold.Orientation (𝓡 3) W, IsOrientedPiece oW o (Subtype.val : W → M) := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have : IsManifold (𝓡 3) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hv : IsOpenEmbedding (Subtype.val : W → M) := W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨-, -, ν, hνc, hνgen, hν⟩ := isFamilyOn_localClass o hM
  have hv' : IsOpenEmbedding fun w : W => (⟨w, hW w.2⟩ : manifoldInterior 3 M) :=
    IsOpenEmbedding.of_comp _ (LocalDegree.isOpen_manifoldInterior hM).isOpenEmbedding_subtypeVal
      hv
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hv' ν
  have hloc := hνc.of_map_eq _ hv' hμ
  have hgen : ∀ w, Submodule.span ℤ {μ w} = ⊤ := fun w =>
    (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hv' w 3) _).1
      (by rw [hμ]; exact hνgen _)
  have hval : ∀ w : W, (homologyAlong.map ℤ (Subtype.val : W → M) hv.continuous hv.injective w
      3).hom (μ w) = localClass o w := by
    intro w
    rw [← hν ⟨w, hW w.2⟩, ← hμ w]
    exact (homologyAlong.map_map ℤ _ hv'.continuous hv'.injective _ continuous_subtype_val
      Subtype.val_injective w 3 (μ w)).symm
  obtain ⟨oW, hoW⟩ := exists_orientation_hasSimplexClass (by norm_num) finrank_euclideanSpace_fin μ
    hgen hloc
  refine ⟨oW, hv, fun w => ?_⟩
  set e := extChartAt (𝓡 3) w
  have hint : (w : M) ∈ manifoldInterior 3 M := hW w.2
  have hg : ContinuousOn (Subtype.val ∘ e.symm) e.target :=
    continuous_subtype_val.comp_continuousOn (continuousOn_extChartAt_symm w)
  refine ⟨hg, hint, ?_⟩
  rw [localClass_eq o ⟨(w : M), hint⟩]
  have hopen : IsOpen e.target := isOpen_extChartAt_target w
  have hii : InjOn e.symm (interior e.target) := Manifold.injOn_extChartAt_symm_interior w
  have hi : InjOn (Subtype.val ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, Subtype.val_injective hab]
  have hq : e w ∈ interior e.target := by
    rw [hopen.interior_eq]; exact e.map_source (mem_extChartAt_source _)
  have hx : e.symm (e w) = w := e.left_inv (mem_extChartAt_source _)
  have hc : Carries μ (localClass o) (Subtype.val : W → M) w :=
    Carries.intro IsOpenEmbedding.id w hv.continuous hv.injective (μ w)
      (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) μ w) (hval w)
  have hcl := hoW w
  rcases reindex_eq_spaceOrientation_or (oW.toFun w) with hω' | hω' <;> rw [hω'] at hcl ⊢
  · have h1 := (hasSimplexClass_iff_carries _ hii isOpen_interior Subset.rfl hq μ).1
      (by rw [hx]; exact hcl)
    have h2 := h1.comp (hx.symm ▸ hc :)
    have h3 := (hasSimplexClass_iff_carries hg hi hopen Subset.rfl
      (interior_subset hq) (localClass o)).2 h2
    rwa [show (Subtype.val ∘ e.symm) (e w) = (w : M) from congrArg Subtype.val hx] at h3
  · have h0 := hcl.neg finrank_euclideanSpace_fin (by norm_num) isOpen_interior hii
    rw [show -(-spaceOrientation) = spaceOrientation from
      neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))] at h0
    have h1 := (hasSimplexClass_iff_carries _ hii isOpen_interior Subset.rfl hq (-μ)).1
      (by rw [hx]; exact h0)
    have h2 := h1.comp (hx.symm ▸ hc.neg :)
    have h3 := ((hasSimplexClass_iff_carries hg hi hopen Subset.rfl
      (interior_subset hq) (-localClass o)).2 h2).neg finrank_euclideanSpace_fin (by norm_num)
        hopen hi
    rw [show (Subtype.val ∘ e.symm) (e w) = (w : M) from congrArg Subtype.val hx,
      Pi.neg_apply, neg_neg] at h3
    exact h3

end FiniteTypeFoundations

end
