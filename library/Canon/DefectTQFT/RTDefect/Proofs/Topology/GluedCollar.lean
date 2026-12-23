/-
Collars of surfaces glued from pieces.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Collars of glued surfaces

A surface receives pieces with collars.  The parts of the collars over the closed parts of their
boundaries that stay boundary have open neighbourhoods which go diffeomorphically into the
surface.  Then these parts make up a collar of the surface, with the depths and the projections of
the pieces.

## Main results

* `FieldTheoryResults.RTDefect.exists_isCollar_glued`: the collar.
-/

open Set Function Filter Topology DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y] {ι : Type} [Finite ι]
  {P : ι → Type} [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)]
  [∀ i, T2Space (P i)] [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)]
  [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]

/-- The collar over a part of the boundary. -/
def collarOver {X : Type} (d : X → ℝ) (π : X → X) (H : Set X) : Set X :=
  {x | d x ≤ 1 ∧ π x ∈ H}

omit [IsManifold (𝓡∂ 2) ∞ Y] in
/-- The collar over a closed part of the boundary is closed. -/
theorem isClosed_collarOver {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {d : X → ℝ} {π : X → X} (hc : IsCollar d π)
    {H : Set X} (hH : IsClosed H) : IsClosed (collarOver d π H) := by
  have hd : IsClosed {x | d x ≤ 1} := isClosed_le hc.1.contMDiff.continuous continuous_const
  have hπ : ContinuousOn π {x | d x ≤ 1} := fun x hx =>
    (hc.2.1 x hx).continuousAt.continuousWithinAt
  exact hπ.preimage_isClosed_of_isClosed hd hH

omit [∀ i, T2Space (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)] in
/-- **The collar of a glued surface.** -/
theorem exists_isCollar_glued (d : ∀ i, P i → ℝ) (π : ∀ i, P i → P i)
    (hc : ∀ i, IsCollar (d i) (π i)) (φ : ∀ i, P i → Y) (U : ∀ i, Set (P i))
    (hU : ∀ i, IsOpen (U i)) (hloc : ∀ i, ∀ x ∈ U i, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ i) x)
    (hinj : InjOn (fun p : Σ i, P i => φ p.1 p.2) {p | p.2 ∈ U p.1})
    (H : ∀ i, Set (P i)) (hH : ∀ i, IsClosed (H i))
    (hHb : ∀ i, H i ⊆ (𝓡∂ 2).boundary (P i))
    (hzone : ∀ i x, x ∈ collarOver (d i) (π i) (H i) ↔ x ∈ U i ∧ d i x ≤ 1)
    (hbd : (𝓡∂ 2).boundary Y ⊆ ⋃ i, φ i '' H i) :
    ∃ (D : Y → ℝ) (Pr : Y → Y), IsCollar D Pr ∧
      (∀ y, D y ≤ 1 ↔ ∃ i, ∃ x ∈ collarOver (d i) (π i) (H i), φ i x = y) ∧
      ∀ i, ∀ x ∈ collarOver (d i) (π i) (H i), D (φ i x) = d i x ∧ Pr (φ i x) = φ i (π i x) := by
  classical
  set W := ⋃ i, φ i '' U i
  have hWo : IsOpen W := isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc i x hx
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((hU i).inter Φ.open_source) inter_subset_right).mem_nhds
      ⟨x, ⟨hx, hxΦ⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨z, ⟨hzU, hzs⟩, rfl⟩
    exact ⟨z, hzU, hΦ hzs⟩
  set Z := ⋃ i, φ i '' collarOver (d i) (π i) (H i)
  have hZU : ∀ i, collarOver (d i) (π i) (H i) ⊆ U i := fun i x hx => ((hzone i x).1 hx).1
  have hZW : Z ⊆ W := iUnion_mono fun i => image_mono (hZU i)
  have hZ : IsClosed Z := (isCompact_iUnion fun i =>
    (isClosed_collarOver (hc i) (hH i)).isCompact.image_of_continuousOn fun x hx =>
      ((hloc i x (hZU i hx)).contMDiffAt.continuousAt).continuousWithinAt).isClosed
  obtain ⟨μ, hμ0, hμ1, hμI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2)
    (n := (⊤ : ℕ∞)) hWo.isClosed_compl hZ (disjoint_compl_left_iff_subset.2 hZW)
  let f : Y → ℝ := fun y =>
    if h : ∃ p : Σ i, P i, p.2 ∈ U p.1 ∧ φ p.1 p.2 = y then d h.choose.1 h.choose.2 else 2
  let g : Y → Y := fun y =>
    if h : ∃ p : Σ i, P i, p.2 ∈ U p.1 ∧ φ p.1 p.2 = y then φ h.choose.1 (π h.choose.1 h.choose.2)
    else y
  have hval : ∀ i, ∀ x ∈ U i, f (φ i x) = d i x ∧ g (φ i x) = φ i (π i x) := fun i x hx => by
    have h : ∃ p : Σ i, P i, p.2 ∈ U p.1 ∧ φ p.1 p.2 = φ i x := ⟨⟨i, x⟩, hx, rfl⟩
    have e : h.choose = ⟨i, x⟩ := hinj h.choose_spec.1 hx h.choose_spec.2
    simp only [f, g, dif_pos h]
    rw [e]
    exact ⟨rfl, rfl⟩
  have hdatum : ∀ i, ∀ x ∈ U i, ∃ e : Y → P i, e (φ i x) = x ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e (φ i x) ∧
      ∀ᶠ y in 𝓝 (φ i x), e y ∈ U i ∧ f y = d i (e y) ∧ g y = φ i (π i (e y)) := by
    intro i x hx
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc i x hx
    have he : Φ.symm (φ i x) = x := by rw [hΦ hxΦ]; exact Φ.left_inv hxΦ
    have hxt : φ i x ∈ Φ.target := hΦ hxΦ ▸ Φ.map_source hxΦ
    refine ⟨Φ.symm, he, ⟨Φ.symm, hxt, eqOn_refl _ _⟩, ?_⟩
    have h1 : ∀ᶠ y in 𝓝 (φ i x), Φ.symm y ∈ U i :=
      ((Φ.symm.contMDiffOn.continuousOn).continuousAt (Φ.open_target.mem_nhds hxt))
        |>.preimage_mem_nhds ((hU i).mem_nhds (he.symm ▸ hx))
    filter_upwards [h1, Φ.open_target.mem_nhds hxt] with y hy hyt
    have e : φ i (Φ.symm y) = y := (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)
    have h2 := hval i _ hy
    rw [e] at h2
    exact ⟨hy, h2⟩
  have hbdry : ∀ i, ∀ x ∈ U i, φ i x ∈ (𝓡∂ 2).boundary Y ↔ x ∈ (𝓡∂ 2).boundary (P i) :=
    fun i x hx => ((hloc i x hx).isBoundaryPoint_iff (by simp)).symm
  set D : Y → ℝ := fun y => 2 + μ y * (f y - 2)
  have hDW : ∀ y ∉ W, D y = 2 := fun y hy => by
    simp [D, (hμ0.self_of_nhdsSet y hy)]
  have hfm : ∀ y ∈ W, 0 ≤ f y := by
    rintro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact (hval i x hx).1 ▸ (hc i).1.nonneg x
  have hDZ : ∀ i, ∀ x ∈ collarOver (d i) (π i) (H i), D (φ i x) = d i x := fun i x hx => by
    have h1 := hμ1.self_of_nhdsSet _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩)
    simp [D, h1, (hval i x (hZU i hx)).1]
  have hle : ∀ y, D y ≤ 1 → y ∈ Z := fun y hy => by
    by_cases hyW : y ∈ W
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hyW
      refine mem_iUnion.2 ⟨i, mem_image_of_mem _ ((hzone i x).2 ⟨hx, ?_⟩)⟩
      simp only [D, (hval i x hx).1] at hy
      by_contra hd
      rcases (hμI (φ i x)).1.eq_or_lt with h0 | h0
      · rw [← h0] at hy; linarith
      · nlinarith [(hμI (φ i x)).2, mul_pos h0 (sub_pos.2 (not_le.1 hd))]
    · linarith [hDW y hyW]
  have hnear : ∀ i, ∀ x ∈ collarOver (d i) (π i) (H i), ∃ e : Y → P i, e (φ i x) = x ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ e (φ i x) ∧
      ∀ᶠ y in 𝓝 (φ i x), D y = d i (e y) ∧ g y = φ i (π i (e y)) := fun i x hx => by
    obtain ⟨e, he, hed, hev⟩ := hdatum i x (hZU i hx)
    refine ⟨e, he, hed, ?_⟩
    filter_upwards [hev, (hμ1.filter_mono (nhds_le_nhdsSet
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩) : 𝓝 (φ i x) ≤ 𝓝ˢ Z))] with y hy hy1
    exact ⟨by simp [D, hy1, hy.2.1], hy.2.2⟩
  have hzero : ∀ y, D y = 0 ↔ y ∈ (𝓡∂ 2).boundary Y := fun y => by
    constructor
    · intro h
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y (by linarith))
      rw [hDZ i x hx, (hc i).1.eq_zero_iff] at h
      exact (hbdry i x (hZU i hx)).2 h
    · intro h
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hbd h)
      have h0 := ((hc i).1.eq_zero_iff x).2 (hHb i hx)
      have hxZ : x ∈ collarOver (d i) (π i) (H i) :=
        ⟨by linarith, ((hc i).2.2.1 x (hHb i hx)).symm ▸ hx⟩
      rw [hDZ i x hxZ, h0]
  have hzonem : ∀ i, ∀ p ∈ H i, p ∈ collarOver (d i) (π i) (H i) := fun i p hp =>
    ⟨by linarith [((hc i).1.eq_zero_iff p).2 (hHb i hp)],
      ((hc i).2.2.1 p (hHb i hp)).symm ▸ hp⟩
  refine ⟨D, g, ⟨⟨?_, ?_, hzero, ?_⟩, ?_, ?_, ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩, fun i x hx =>
    ⟨hDZ i x hx, (hval i x (hZU i hx)).2⟩⟩
  · intro y
    by_cases hy : y ∈ W
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨e, he, hed, hev⟩ := hdatum i x hx
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => 2 + μ y * (d i (e y) - 2)) (φ i x) :=
        contMDiffAt_const.add (μ.contMDiff.contMDiffAt.mul
          (((hc i).1.contMDiff.contMDiffAt.comp _ hed.contMDiffAt).sub contMDiffAt_const))
      refine h2.congr_of_eventuallyEq ?_
      exact hev.mono fun y hy => by simp [D, hy.2.1]
    · refine (contMDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
      exact (hμ0.filter_mono (nhds_le_nhdsSet hy)).mono fun y hy' => by simp [D, hy']
  · intro y
    by_cases hy : y ∈ W
    · have := hfm y hy
      show 0 ≤ 2 + μ y * (f y - 2)
      nlinarith [(hμI y).1, (hμI y).2]
    · rw [hDW y hy]; norm_num
  · intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hbd hy)
    obtain ⟨e, he, hed, hev⟩ := hnear i x (hzonem i x hx)
    have hev' : D =ᶠ[𝓝 (φ i x)] fun y => d i (e y) := hev.mono fun y hy => hy.1
    intro h0
    refine (hc i).1.mfderiv_ne_zero x (hHb i hx) (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, hw⟩ := (hed.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have key : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) D (φ i x) w =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (d i) x (mfderiv (𝓡∂ 2) (𝓡∂ 2) e (φ i x) w) := by
      rw [hev'.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))]
      refine (mfderiv_comp_apply _ ((hc i).1.contMDiff.mdifferentiableAt (by simp))
        (hed.mdifferentiableAt (by simp)) w).trans ?_
      rw [he]
    rw [h0] at key
    exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (d i) x) hw.symm).trans key.symm
  · intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y hy)
    obtain ⟨e, he, hed, hev⟩ := hnear i x hx
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun y hy => hy.2)
    refine ((hloc i (π i x) (hZU i (hzonem i _ hx.2))).contMDiffAt).comp_of_eq
      (((hc i).2.1 x hx.1).comp_of_eq hed.contMDiffAt he) ?_
    exact congrArg (π i) he
  · intro y hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hbd hy)
    rw [(hval i p (hZU i (hzonem i p hp))).2, (hc i).2.2.1 p (hHb i hp)]
  · intro y hy v h1 h2
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y hy)
    obtain ⟨e, he, hed, hev⟩ := hnear i x hx
    have hπ := (hc i).2.1 x hx.1
    have hd1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) D (φ i x) v =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (d i) x (mfderiv (𝓡∂ 2) (𝓡∂ 2) e (φ i x) v) := by
      have hev' : D =ᶠ[𝓝 (φ i x)] fun y => d i (e y) := hev.mono fun y hy => hy.1
      rw [hev'.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))]
      refine (mfderiv_comp_apply _ ((hc i).1.contMDiff.mdifferentiableAt (by simp))
        (hed.mdifferentiableAt (by simp)) v).trans ?_
      rw [he]
    have hg1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) g (φ i x) v = mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ i) (π i x)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (π i) x (mfderiv (𝓡∂ 2) (𝓡∂ 2) e (φ i x) v)) := by
      have hev' : g =ᶠ[𝓝 (φ i x)] fun y => φ i (π i (e y)) := hev.mono fun y hy => hy.2
      rw [hev'.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2)]
      have hφ := ((hloc i (π i x) (hZU i (hzonem i _ hx.2))).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      have hπ' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (π i) (e (φ i x)) := by
        rw [he]; exact hπ.mdifferentiableAt (by simp)
      refine (mfderiv_comp_apply (I' := 𝓡∂ 2) (g := φ i) (f := π i ∘ e) _ ?_ ?_ v).trans ?_
      · rw [Function.comp_apply, he]; exact hφ
      · exact hπ'.comp _ (hed.mdifferentiableAt (by simp))
      rw [Function.comp_apply, he, mfderiv_comp_apply _ hπ' (hed.mdifferentiableAt (by simp)), he]
      rw [show (π i ∘ e) (φ i x) = π i x from congrArg (π i) he]
    rw [hd1] at h1
    rw [hg1] at h2
    have h3 := ((hloc i (π i x) (hZU i (hzonem i _ hx.2))).mfderivToContinuousLinearEquiv
      (by simp)).injective (h2.trans (map_zero _).symm)
    have h4 := (hc i).2.2.2.1 x hx.1 _ h1 h3
    exact (hed.mfderivToContinuousLinearEquiv (by simp)).injective (h4.trans (map_zero _).symm)
  · refine ⟨fun y hy => ?_, fun y hy y' hy' heq => ?_, fun p hp => ?_⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y hy)
      simp only [mem_prod]
      rw [(hval i x (hZU i hx)).2, hDZ i x hx]
      exact ⟨(hbdry i _ (hZU i (hzonem i _ hx.2))).2 (hHb i hx.2),
        ((hc i).2.2.2.2.mapsTo hx.1).2⟩
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y hy)
      obtain ⟨j, x', hx', rfl⟩ := mem_iUnion.1 (hle y' hy')
      simp only [Prod.mk.injEq, (hval i x (hZU i hx)).2, (hval j x' (hZU j hx')).2,
        hDZ i x hx, hDZ j x' hx'] at heq
      obtain ⟨e1, e2⟩ := heq
      have := hinj (x₁ := ⟨i, π i x⟩) (x₂ := ⟨j, π j x'⟩) (hZU i (hzonem i _ hx.2))
        (hZU j (hzonem j _ hx'.2)) e1
      obtain ⟨rfl, h5⟩ := Sigma.mk.inj this
      rw [(hc i).2.2.2.2.injOn hx.1 hx'.1 (Prod.ext (eq_of_heq h5) e2)]
    · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 (hbd hp.1)
      obtain ⟨x, hx1, hx2⟩ := (hc i).2.2.2.2.surjOn (show (q, p.2) ∈ _ ×ˢ _ from ⟨hHb i hq, hp.2⟩)
      obtain ⟨hxπ, hxd⟩ := Prod.mk.inj hx2
      have hx : x ∈ collarOver (d i) (π i) (H i) := ⟨hx1, hxπ.symm ▸ hq⟩
      refine ⟨φ i x, ?_, Prod.ext ?_ ?_⟩
      · rw [mem_ofPred_eq, hDZ i x hx]; exact hx1
      · exact ((hval i x (hZU i hx)).2.trans (congrArg (φ i) hxπ)).trans hqp
      · exact (hDZ i x hx).trans hxd
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hle y h)
    exact ⟨i, x, hx, rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    rw [hDZ i x hx]
    exact hx.1

end FieldTheoryResults.RTDefect
