/-
Frames of the sequence space deformed to frames of finitely many coordinates.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus
import Canon.Lemmas.ChernSimons.Universal.PullbackFrame
import Canon.Lemmas.Geometry.Manifold.CollapseHomotopy
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Truncation of frames

A frame of `ℓ²` whose first `N` coordinates still form a frame is joined to the normalised frame
of these coordinates by an equivariant path of frames: the segment to the truncation, combined
with the segment to the polar normalisation.  Every compact set of frames has this property for
large `N`.

## Main definitions and results

* `ChernSimons.Universal.coordIncl`: the inclusion of the first `N` coordinates.
* `ChernSimons.Universal.truncatable`: the frames whose first `N` coordinates are a frame.
* `ChernSimons.Universal.exists_subset_truncatable`: compact sets of frames are truncatable.
* `ChernSimons.Universal.exists_truncation`: the retraction and the deformation.
-/

open ContinuousLinearMap MulOpposite Set Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace ChernSimons.Universal

/-- The inclusion of the first `N` coordinates into `ℓ²`. -/
def coordIncl (N : ℕ) : EuclideanSpace ℂ (Fin N) →L[ℂ] EllTwo :=
  ∑ i : Fin N, (EuclideanSpace.proj i).smulRight (lp.single 2 (i : ℕ) (1 : ℂ))

/-- The inclusion of coordinates as a sum. -/
theorem coordIncl_apply (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) :
    coordIncl N x = ∑ i : Fin N, x i • (lp.single 2 (i : ℕ) (1 : ℂ) : EllTwo) := by
  simp only [coordIncl, sum_apply, smulRight_apply]
  rfl

/-- The adjoint of the inclusion reads off the coordinates. -/
theorem adjoint_coordIncl_apply (N : ℕ) (x : EllTwo) (i : Fin N) :
    adjoint (coordIncl N) x i = x i := by
  classical
  have h : ⟪EuclideanSpace.single i (1 : ℂ), adjoint (coordIncl N) x⟫_ℂ =
      ⟪coordIncl N (EuclideanSpace.single i (1 : ℂ)), x⟫_ℂ := adjoint_inner_right _ _ _
  rw [EuclideanSpace.inner_single_left, coordIncl_apply] at h
  simpa [Pi.single_apply, lp.inner_single_left] using h

/-- The inclusion is an isometry. -/
theorem adjoint_coordIncl_comp (N : ℕ) : adjoint (coordIncl N) ∘L coordIncl N = 1 := by
  ext x i
  rw [ContinuousLinearMap.comp_apply, adjoint_coordIncl_apply, coordIncl_apply]
  erw [lp.coeFn_sum, Finset.sum_apply]
  simp [lp.single_apply, Pi.single_apply, Fin.val_inj]

section Frames

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An injective map is a frame. -/
theorem mem_frames_of_injective {F : V →L[ℂ] K} (hF : Function.Injective F) :
    F ∈ frames V K := by
  have hg : Function.Injective (gram F) := (injective_iff_map_eq_zero _).2 fun v hv => by
    refine hF ?_
    rw [map_zero]
    refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
    rw [← adjoint_inner_left]
    exact (congrArg (⟪·, v⟫_ℂ) hv).trans (inner_zero_left v)
  let e := LinearEquiv.ofInjectiveEndo (gram F).toLinearMap hg
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℂ V |>.symm e.toContinuousLinearEquiv, rfl⟩

/-- A frame is injective as a map. -/
theorem injective_of_mem_frames {F : V →L[ℂ] K} (hF : F ∈ frames V K) : Function.Injective F := by
  obtain ⟨u, hu⟩ := hF
  intro v w h
  have h' : gram F v = gram F w := congrArg (adjoint F) h
  rw [← hu] at h'
  have h'' : (u⁻¹.val * u.val) v = (u⁻¹.val * u.val) w := congrArg (u⁻¹.val) h'
  rwa [Units.inv_mul, one_apply_eq_self, one_apply_eq_self] at h''

/-- The segment from a frame to its normalisation consists of frames. -/
theorem segment_normalise_mem_frames {F : V →L[ℂ] K} (hF : F ∈ frames V K) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : (1 - θ) • F + θ • normalise F ∈ frames V K := by
  have hS : IsStrictlyPositive (Ring.inverse (CFC.sqrt (gram F))) := by
    have hu := (isStrictlyPositive_gram hF).sqrt.isUnit
    exact IsUnit.isStrictlyPositive hu.ringInverse
      ((CFC.ringInverse_nonneg_iff_nonneg_of_isUnit hu).2 (CFC.sqrt_nonneg _))
  have hU : IsUnit ((1 - θ) • (1 : V →L[ℂ] V) + θ • Ring.inverse (CFC.sqrt (gram F))) := by
    rcases eq_or_lt_of_le hθ.2 with rfl | h
    · simpa using hS.isUnit
    · exact ((isStrictlyPositive_one.smul (sub_pos.2 h)).add_nonneg
        (smul_nonneg hθ.1 hS.nonneg)).isUnit
  convert comp_mem_frames hF hU using 1
  ext v
  simp [normalise]

end Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (R : FrameRep I G)

/-- The frames whose first `N` coordinates form a frame. -/
def truncatable (N : ℕ) : Set (FrameSpace R EllTwo) :=
  {F | adjoint (coordIncl N) ∘L F.val ∈
    frames (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin N))}

/-- The truncatable frames form an open set. -/
theorem isOpen_truncatable (N : ℕ) : IsOpen (truncatable R N) :=
  (frames _ _).isOpen.preimage (continuous_const.clm_comp FrameSpace.continuous_coe)

/-- Truncatability is invariant under the group. -/
theorem smul_mem_truncatable {N : ℕ} {F : FrameSpace R EllTwo} (hF : F ∈ truncatable R N) (g : G) :
    op g • F ∈ truncatable R N := by
  show adjoint (coordIncl N) ∘L (F.val ∘L R.rep g) ∈
    frames (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin N))
  rw [← ContinuousLinearMap.comp_assoc]
  exact comp_mem_frames (F := adjoint (coordIncl N) ∘L F.val) hF (R.isUnit_rep g)

/-- More coordinates keep the frames truncatable. -/
theorem truncatable_mono : Monotone (truncatable R) := fun N M hNM F hF => by
  refine mem_frames_of_injective fun v w h => injective_of_mem_frames hF ?_
  ext i
  have := congrArg (fun x : EuclideanSpace ℂ (Fin M) => x (Fin.castLE hNM i)) h
  simpa [adjoint_coordIncl_apply] using this

/-- Every frame is truncatable for a large number of coordinates. -/
theorem iUnion_truncatable : ⋃ N, truncatable R N = univ := by
  refine eq_univ_of_forall fun F => ?_
  let S : ℕ → Set (EuclideanSpace ℂ (Fin R.n)) := fun N =>
    {v | adjoint (coordIncl N) (F.val v) ≠ 0}
  have hcov : Metric.sphere 0 1 ⊆ ⋃ N, S N := fun v hv => by
    have hFv : F.val v ≠ 0 := fun h => by
      have h0 : v = 0 := F.injective_coe (h.trans (map_zero F.val).symm)
      simp [h0] at hv
    obtain ⟨m, hm⟩ := not_forall.1 fun h => hFv (lp.ext (funext h))
    refine mem_iUnion.2 ⟨m + 1, fun h => hm ?_⟩
    have h' := congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1)) => x ⟨m, by omega⟩) h
    simpa [adjoint_coordIncl_apply] using h'
  have hmono : Monotone S := fun N M hNM v hv h => hv <| by
    ext i
    have := congrArg (fun x : EuclideanSpace ℂ (Fin M) => x (Fin.castLE hNM i)) h
    simpa [adjoint_coordIncl_apply] using this
  obtain ⟨N, hN⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin R.n)) 1).elim_directed_cover S
    (fun N => isOpen_ne.preimage ((adjoint (coordIncl N)).comp F.val).continuous) hcov
    hmono.directed_le
  refine mem_iUnion.2 ⟨N, mem_frames_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)⟩
  by_contra hne
  refine hN (show (‖v‖⁻¹ : ℂ) • v ∈ Metric.sphere 0 1 by simp [norm_smul, hne]) ?_
  rw [map_smul, map_smul]
  exact (congrArg _ hv).trans (smul_zero _)

/-- **Compact sets of frames are truncatable.** -/
theorem exists_subset_truncatable {C : Set (FrameSpace R EllTwo)} (hC : IsCompact C) :
    ∃ N, C ⊆ truncatable R N :=
  hC.elim_directed_cover _ (isOpen_truncatable R) (iUnion_truncatable R ▸ subset_univ C)
    (truncatable_mono R).directed_le

/-- **Truncation.** Frames with truncatable coordinates are carried smoothly and equivariantly to
isometric frames of these coordinates, and deformed to them through frames. -/
theorem exists_truncation {N : ℕ} (hN : (truncatable R N).Nonempty) :
    ∃ (r : FrameSpace R EllTwo → FrameSpace R (EuclideanSpace ℂ (Fin N)))
      (K : ℝ × FrameSpace R EllTwo → FrameSpace R EllTwo),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) ∞ r (truncatable R N) ∧
      (∀ (g : G), ∀ F ∈ truncatable R N, r (op g • F) = op g • r F) ∧
      (∀ F ∈ truncatable R N, gram (r F).val = 1) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ K (univ ×ˢ truncatable R N) ∧
      (∀ (g : G) t, ∀ F ∈ truncatable R N, K (t, op g • F) = op g • K (t, F)) ∧
      (∀ F ∈ truncatable R N, K (0, F) = F) ∧
      ∀ F ∈ truncatable R N, (K (1, F)).val = coordIncl N ∘L (r F).val := by
  classical
  obtain ⟨F₀, hF₀⟩ := hN
  let P : EllTwo →L[ℂ] EllTwo := coordIncl N ∘L adjoint (coordIncl N)
  let T : ℝ × FrameSpace R EllTwo → (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) := fun x =>
    (1 - homotopyTime x.1) • x.2.val + homotopyTime x.1 • (P ∘L x.2.val)
  let k : ℝ × FrameSpace R EllTwo → (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) := fun x =>
    (1 - homotopyTime x.1) • T x + homotopyTime x.1 • normalise (T x)
  have hT : ∀ t, ∀ F ∈ truncatable R N,
      T (t, F) ∈ frames (EuclideanSpace ℂ (Fin R.n)) EllTwo := fun t F hF => by
    refine mem_frames_of_injective fun v w h => injective_of_mem_frames hF ?_
    have h' := congrArg (adjoint (coordIncl N)) h
    simpa [T, P, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc,
      adjoint_coordIncl_comp, ← add_smul, ContinuousLinearMap.one_def] using h'
  have hk : ∀ t, ∀ F ∈ truncatable R N,
      k (t, F) ∈ frames (EuclideanSpace ℂ (Fin R.n)) EllTwo := fun t F hF =>
    segment_normalise_mem_frames (hT t F hF) (homotopyTime_mem t)
  let r : FrameSpace R EllTwo → FrameSpace R (EuclideanSpace ℂ (Fin N)) := fun F =>
    if h : F ∈ truncatable R N then ⟨normalise (adjoint (coordIncl N) ∘L F.val),
      normalise_mem_frames h⟩ else ⟨normalise (adjoint (coordIncl N) ∘L F₀.val),
      normalise_mem_frames hF₀⟩
  let K : ℝ × FrameSpace R EllTwo → FrameSpace R EllTwo := fun x =>
    if h : x.2 ∈ truncatable R N then ⟨k x, hk x.1 x.2 h⟩ else x.2
  have hr : ∀ F ∈ truncatable R N, (r F).val = normalise (adjoint (coordIncl N) ∘L F.val) :=
    fun F hF => congrArg Subtype.val (dif_pos hF)
  have hKk : ∀ t, ∀ F ∈ truncatable R N, (K (t, F)).val = k (t, F) :=
    fun t F hF => congrArg Subtype.val (dif_pos (c := (t, F).2 ∈ truncatable R N) hF)
  have hu : ∀ g : G, R.rep g ∈
      unitary (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) := R.rep_mem_unitary
  refine ⟨r, K, fun F hF => ?_, fun g F hF => FrameSpace.ext ?_, fun F hF => ?_,
    fun x hx => ?_, fun g t F hF => FrameSpace.ext ?_, fun F hF => FrameSpace.ext ?_,
    fun F hF => ?_⟩
  · refine FrameSpace.contMDiffWithinAt_iff.2 (ContMDiffWithinAt.congr ?_ hr (hr F hF))
    let L := (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) EllTwo
      (EuclideanSpace ℂ (Fin N)) (adjoint (coordIncl N))).restrictScalars ℝ
    have h₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) ∞
        fun F : FrameSpace R EllTwo => L F.val := L.contMDiff.comp FrameSpace.contMDiff_coe
    exact (ContMDiffAt.comp (f := fun F : FrameSpace R EllTwo => L F.val) F
      (contDiffAt_normalise hF).contMDiffAt h₁.contMDiffAt).contMDiffWithinAt
  · rw [hr _ (smul_mem_truncatable R hF g), FrameSpace.coe_smul, FrameSpace.coe_smul, hr F hF,
      unop_op, ← ContinuousLinearMap.comp_assoc, normalise_comp_unitary _ hF (hu g)]
  · rw [hr F hF, gram_normalise hF]
  · obtain ⟨t, F⟩ := x
    refine FrameSpace.contMDiffWithinAt_iff.2
      (ContMDiffWithinAt.congr ?_ (fun y hy => hKk y.1 y.2 hy.2) (hKk t F hx.2))
    have hθ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) 𝓘(ℝ, ℝ) ∞
        fun y : ℝ × FrameSpace R EllTwo => homotopyTime y.1 :=
      contDiff_homotopyTime.comp_contMDiff contMDiff_fst
    have hone : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) 𝓘(ℝ, ℝ) ∞
        fun y : ℝ × FrameSpace R EllTwo => 1 - homotopyTime y.1 :=
      (contDiff_const.sub contDiff_id).comp_contMDiff hθ
    have hsm : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) => p.1 • p.2 :=
      contDiff_smul
    have hsT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ T :=
      (hsm.comp_contMDiff
        (hone.prodMk_space (FrameSpace.contMDiff_coe.comp contMDiff_snd))).add
        (hsm.comp_contMDiff (hθ.prodMk_space
          (((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) EllTwo EllTwo
            P).restrictScalars ℝ).contMDiff.comp (FrameSpace.contMDiff_coe.comp contMDiff_snd))))
    have hnT : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ (fun y => normalise (T y)) (t, F) :=
      ContMDiffAt.comp (f := T) (t, F) (contDiffAt_normalise (hT t F hx.2)).contMDiffAt
        hsT.contMDiffAt
    exact ((hsm.contDiffAt.comp_contMDiffAt
      (hone.contMDiffAt.prodMk_space hsT.contMDiffAt)).add
      (hsm.contDiffAt.comp_contMDiffAt
        (hθ.contMDiffAt.prodMk_space hnT))).contMDiffWithinAt
  · have hTg : T (t, op g • F) = T (t, F) ∘L R.rep g := by
      simp [T, add_comp, smul_comp, ContinuousLinearMap.comp_assoc]
    rw [hKk _ _ (smul_mem_truncatable R hF g), FrameSpace.coe_smul, hKk t F hF, unop_op]
    show (1 - homotopyTime t) • T (t, op g • F) + homotopyTime t • normalise (T (t, op g • F)) = _
    rw [hTg, normalise_comp_unitary _ (hT t F hF) (hu g)]
    simp [k, add_comp, smul_comp]
  · rw [hKk 0 F hF]
    simp [k, T, homotopyTime_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  · rw [hKk 1 F hF, hr F hF, ← normalise_isometry_comp _ (adjoint_coordIncl_comp N)]
    simp [k, T, P, homotopyTime_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num),
      ContinuousLinearMap.comp_assoc]

end ChernSimons.Universal
