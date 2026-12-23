/-
Disorientations of one-manifolds from a choice of directions.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Directions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Disorientations from directions

A disorientation of a one-manifold prefers a direction at every point: that of the orientation, or
at a mark that of the fringe.  Conversely a choice of directions is a disorientation if it looks
right along curves.

## Main result

* `ClarkMorrisonWalker.exists_disorientation`.
-/

open Set Function Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  [IsManifold (𝓡 1) ∞ M]

/-- The velocity of a curve in a one-manifold. -/
abbrev lineVelocity (γ : ℝ → M) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)

omit [IsManifold (𝓡 1) ∞ M] in
theorem mem_source_of_mem_target {γ : ℝ → M} {a : ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ a) {t : ℝ} (ht : t ∈ h.localInverse.target) :
    γ t ∈ h.localInverse.source := by
  have h1 := h.localInverse.toPartialEquiv.map_target ht
  have h2 := h.localInverse_right_inv h1
  rw [h.localInverse.toPartialEquiv.right_inv ht] at h2
  rwa [h2]

omit [IsManifold (𝓡 1) ∞ M] in
/-- The inverse of a curve has the inverse differential. -/
theorem mfderiv_localInverse_lineVelocity {γ : ℝ → M} {a : ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ a) {t : ℝ} (ht : t ∈ h.localInverse.target)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ t) :
    @Eq ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) h.localInverse (γ t) (lineVelocity γ t)) 1 := by
  have hs := mem_source_of_mem_target h ht
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h.localInverse ∘ γ) t =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t :=
    EventuallyEq.mfderiv_eq (eventuallyEq_of_mem (h.localInverse.open_target.mem_nhds ht)
      fun _ hs => h.localInverse_left_inv hs)
  rw [mfderiv_comp t (h.localInverse.mdifferentiableAt (by simp) hs) hγ, mfderiv_id] at h1
  exact DFunLike.congr_fun h1 (1 : ℝ)

/-- The velocity of a curve is a continuous vector field along its image. -/
theorem exists_lineVelocity_field {γ : ℝ → M} {a : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ a) :
    ∃ v : M → TangentBundle (𝓡 1) M, ContinuousOn v hl.localInverse.source ∧
      ∀ t ∈ hl.localInverse.target, v (γ t) = ⟨γ t, lineVelocity γ t⟩ := by
  have hline : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  exact ⟨fun x => tangentMap 𝓘(ℝ, ℝ) (𝓡 1) γ ⟨hl.localInverse x, (1 : ℝ)⟩,
    ((hγ.continuous_tangentMap (by simp)).comp hline).comp_continuousOn
      hl.localInverse.contMDiffOn_toFun.continuousOn, fun t ht => congrArg
        (fun s : ℝ => tangentMap 𝓘(ℝ, ℝ) (𝓡 1) γ ⟨s, (1 : ℝ)⟩) (hl.localInverse_left_inv ht)⟩

omit [IsManifold (𝓡 1) ∞ M] in
/-- The time of a curve, from the time `a` on, is a coordinate of the manifold. -/
theorem exists_lineCoordinate {γ : ℝ → M} {a : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ)
    (hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ a) :
    ∃ φ : M → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ hl.localInverse.source ∧
      ∀ t ∈ hl.localInverse.target, φ (γ t) = t - a ∧
        @Eq ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ t) (lineVelocity γ t)) 1 := by
  refine ⟨fun x => hl.localInverse x - a,
    (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn hl.localInverse.contMDiffOn_toFun,
    fun t ht => ⟨congrArg (· - a) (hl.localInverse_left_inv ht), ?_⟩⟩
  have hs := mem_source_of_mem_target hl ht
  have h1 := (((hl.localInverse.mdifferentiableAt (by simp) hs).hasMFDerivAt).sub
    (hasMFDerivAt_const a (γ t))).mfderiv
  refine (DFunLike.congr_fun h1 (lineVelocity γ t)).trans ?_
  exact (sub_zero _).trans
    (mfderiv_localInverse_lineVelocity hl ht (hγ.mdifferentiableAt (by simp)))

/-- At the time `t` the curve `γ` runs in the direction `w` if `s` is true, and against it if
not. -/
def RunsAlong (w : M → EuclideanSpace ℝ (Fin 1)) (γ : ℝ → M) (s : Bool) (t : ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ (0 < r ↔ s = true) ∧ lineVelocity γ t = r • w (γ t)

omit [IsManifold (𝓡 1) ∞ M] in
theorem RunsAlong.ne_zero {w : M → EuclideanSpace ℝ (Fin 1)} {γ : ℝ → M} {s : Bool} {t : ℝ}
    (h : RunsAlong w γ s t) (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) : w (γ t) ≠ 0 := by
  obtain ⟨r, -, -, hr⟩ := h
  intro h0
  have h2 := mfderiv_localInverse_lineVelocity (hγ t) (hγ t).localInverse_mem_target
    (hγ.contMDiff.mdifferentiable (by simp) t)
  rw [hr, h0, smul_zero] at h2
  exact (zero_ne_one : (0 : ℝ) ≠ 1) ((ContinuousLinearMap.map_zero _).symm.trans h2)

/-- **A choice of directions is a disorientation** with the marks `Z` if every point lies on a curve
which does the following.  If the point is no mark, close to it there are no marks, and the curve
keeps running in the chosen direction or against it.  If the point is a mark, the curve runs in the
chosen direction at this point; close to it there are no other marks, and the curve runs in the
chosen direction on exactly one side. -/
theorem exists_disorientation (Z : Set M) (w : M → EuclideanSpace ℝ (Fin 1))
    (h : ∀ x, ∃ (γ : ℝ → M) (a : ℝ), γ a = x ∧ IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧
      (x ∉ Z → ∃ s, ∀ᶠ t in 𝓝 a, γ t ∉ Z ∧ RunsAlong w γ s t) ∧
      (x ∈ Z → RunsAlong w γ true a ∧
        ∃ s, ∀ᶠ t in 𝓝[≠] a, γ t ∉ Z ∧ RunsAlong w γ (decide (a < t) == s) t)) :
    ∃ d : Khovanov.DisorientedManifold (𝓡 1) M, d.seam = Z ∧
      (∀ x hx, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
        b.orientation = d.orient x hx ∧ ∀ i, b i = w x) ∧
      ∀ x hx, d.fringe x hx = {v | ∃ c : ℝ, 0 < c ∧ v = c • w x} := by
  have hw : ∀ x, w x ≠ 0 := by
    intro x
    obtain ⟨γ, a, rfl, hγ, h1, h2⟩ := h x
    by_cases hx : γ a ∈ Z
    · exact (h2 hx).1.ne_zero hγ
    · obtain ⟨s, hs⟩ := h1 hx
      exact hs.self_of_nhds.2.ne_zero hγ
  let B (x : M) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x) :=
    lineBasis finrank_line finrank_line (w x) (hw x)
  have hB : ∀ x i, B x i = w x := fun x => lineBasis_apply _ _ _ _
  -- the frame along a curve
  have frame : ∀ {γ : ℝ → M} {a : ℝ} (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ),
      ∃ v : M → TangentBundle (𝓡 1) M, ContinuousOn v (hγ a).localInverse.source ∧
        ∀ t ∈ (hγ a).localInverse.target, ∀ s, RunsAlong w γ s t →
          ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) (γ t)),
            (∀ i, (v (γ t)).proj = γ t ∧ b i = (v (γ t)).2) ∧
              (b.orientation = (B (γ t)).orientation ↔ s = true) := by
    intro γ a hγ
    obtain ⟨v, hvc, hv⟩ := exists_lineVelocity_field hγ.contMDiff (hγ a)
    refine ⟨v, hvc, fun t ht s => ?_⟩
    rintro ⟨r, hr, hrs, hr'⟩
    have hne : r • w (γ t) ≠ 0 := smul_ne_zero hr (hw _)
    have hb := lineBasis_apply finrank_line finrank_line (r • w (γ t)) hne
    rw [hv t ht]
    refine ⟨lineBasis finrank_line finrank_line (r • w (γ t)) hne,
      fun i => ⟨rfl, (hb i).trans hr'.symm⟩, ?_⟩
    refine (eq_comm.trans (orientation_eq_iff_exists_smul finrank_line (hB _) hb)).trans
      (Iff.trans ⟨?_, fun h => ⟨r, h, rfl⟩⟩ hrs)
    rintro ⟨c, hc, h⟩
    rwa [smul_left_injective ℝ (hw (γ t)) h]
  have nhds : ∀ {γ : ℝ → M} {a : ℝ} (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) {W : Set ℝ},
      IsOpen W → a ∈ W → (hγ a).localInverse.source ∩ (hγ a).localInverse ⁻¹' W ∈ 𝓝 (γ a) ∧
        ∀ y ∈ (hγ a).localInverse.source ∩ (hγ a).localInverse ⁻¹' W,
          ∃ t ∈ (hγ a).localInverse.target, t ∈ W ∧ γ t = y := by
    intro γ a hγ W hWo haW
    refine ⟨((hγ a).localInverse.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      (hγ a).localInverse.open_source hWo).mem_nhds ⟨(hγ a).localInverse_mem_source, ?_⟩,
      fun y hy => ⟨_, (hγ a).localInverse.toPartialEquiv.map_source hy.1, hy.2,
        (hγ a).localInverse_right_inv hy.1⟩⟩
    rwa [mem_preimage, (hγ a).localInverse_left_inv (hγ a).localInverse_mem_target]
  refine ⟨⟨Z, fun x _ => (B x).orientation, fun x _ => {v | ∃ c : ℝ, 0 < c ∧ v = c • w x}, ?_, ?_⟩,
    rfl, fun x _ => ⟨B x, rfl, hB x⟩, fun _ _ => rfl⟩
  · intro x hx
    obtain ⟨γ, a, rfl, hγ, h1, -⟩ := h x
    obtain ⟨s, hs⟩ := h1 hx
    obtain ⟨v, hv, hb⟩ := frame (a := a) hγ
    obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 hs
    obtain ⟨hU, hsrc⟩ := nhds hγ hWo haW
    refine ⟨_, hU, ?_, fun _ => v, fun _ => hv.mono inter_subset_left, s, ?_⟩
    · intro y hy
      obtain ⟨t, -, htW, rfl⟩ := hsrc y hy
      exact (hW t htW).1
    · intro y hy
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      exact hb t ht s (hW t htW).2
  · intro x hx
    obtain ⟨γ, a, rfl, hγ, -, h1⟩ := h x
    obtain ⟨h0, s, hs⟩ := h1 hx
    obtain ⟨v, hv, hb⟩ := frame (a := a) hγ
    obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hs)
    obtain ⟨hU, hsrc⟩ := nhds hγ hWo haW
    obtain ⟨φ, hφ, hφt⟩ := exists_lineCoordinate hγ.contMDiff (hγ a)
    have hZ : ∀ t ∈ W, γ t ∈ Z ↔ t = a := fun t htW => by
      refine ⟨fun h => ?_, fun h => h ▸ hx⟩
      by_contra hta
      exact (hW t htW hta).1 h
    refine ⟨_, hU, φ, hφ.mono inter_subset_left, ?_, ?_, ?_, ⟨fun _ => v,
      fun _ => hv.mono inter_subset_left, s, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      rw [(hφt t ht).1, sub_eq_zero, hZ t htW]
    · intro y hy hyZ h
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      have h1 := (hφt t ht).2
      rw [h] at h1
      exact (zero_ne_one : (0 : ℝ) ≠ 1) h1
    · intro y hy hyZ
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      obtain rfl := (hZ t htW).1 hyZ
      obtain ⟨r, hr, hr', h0⟩ := h0
      have hr0 : 0 < r := hr'.2 rfl
      let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ (γ t)
      have h1 : r * D (w (γ t)) = 1 :=
        (map_smul D r (w (γ t))).symm.trans ((congrArg D h0).symm.trans (hφt t ht).2)
      have h2 : 0 < D (w (γ t)) := pos_of_mul_pos_right (h1 ▸ one_pos) hr0.le
      refine Set.ext fun u => ⟨?_, fun hu => ?_⟩
      · rintro ⟨c, hc, rfl⟩
        exact (mul_pos hc h2).trans_eq (map_smul D c (w (γ t))).symm
      · obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_line (hw (γ t)) u
        have h3 : 0 < c * D (w (γ t)) := hu.trans_eq (map_smul D c (w (γ t)))
        exact ⟨c, pos_of_mul_pos_left h3 h2.le, rfl⟩
    · intro y hy
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      rcases eq_or_ne t a with rfl | hta
      · obtain ⟨b, hb1, -⟩ := hb t ht true h0
        exact ⟨b, hb1, fun h => absurd hx h⟩
      · obtain ⟨b, hb1, hb2⟩ := hb t ht _ (hW t htW hta).2
        refine ⟨b, hb1, fun _ => hb2.trans ?_⟩
        rw [(hφt t ht).1, sub_pos, beq_iff_eq]
        by_cases h : a < t <;> cases s <;> simp [h]
    · intro y hy hyZ
      obtain ⟨t, ht, htW, rfl⟩ := hsrc y hy
      obtain rfl := (hZ t htW).1 hyZ
      have key : ∀ A : Set ℝ, (∃ᶠ u in 𝓝 t, u - t ∈ A) →
          γ t ∈ closure {y | y ∈ (hγ t).localInverse.source ∩ (hγ t).localInverse ⁻¹' W ∧
            φ y ∈ A} := by
        intro A hA
        refine mem_closure_iff_frequently.2 ((hγ.contMDiff.continuous.tendsto t).frequently ?_)
        refine (hA.and_eventually (((hγ.contMDiff.continuous.tendsto t).eventually hU).and
          ((hγ t).localInverse.open_target.mem_nhds (hγ t).localInverse_mem_target))).mono ?_
        rintro u ⟨h1, h2, h3⟩
        exact ⟨h2, by rwa [(hφt u h3).1]⟩
      refine ⟨key (Ioi 0) ?_, key (Iio 0) ?_⟩
      · refine Frequently.filter_mono (f := 𝓝[>] t) (Eventually.frequently ?_) nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 (mem_Ioi.1 hu)
      · refine Frequently.filter_mono (f := 𝓝[<] t) (Eventually.frequently ?_) nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin] with u hu using sub_neg.2 (mem_Iio.1 hu)

end ClarkMorrisonWalker
