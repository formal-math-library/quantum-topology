/-
Smooth functions that read the places of a collar.
-/
import Canon.Geometry.Manifold.Bordism.NormalSide.Injective
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc

/-!
# Places along a collar

The projection of a collar is only known to be smooth up to depth `1`.  Read by a coordinate of
the boundary it extends over the line of depth `1` to a smooth function of the surface, and this
function and the depth are coordinates in the collar.

## Main results

* `DefectTQFT.FRS.exists_collarPlace`: the function.
* `DefectTQFT.FRS.injective_mfderiv_depth_place`: depth and place have injective differential.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- **The place along a collar as a smooth function.** -/
theorem exists_collarPlace [T2Space X] [SigmaCompactSpace X] {d : X → ℝ} {π : X → X}
    (hc : IsCollar d π) {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {S : Set X} (hS : IsClosed S)
    (hSφ : S ⊆ φ.source) :
    ∃ G : X → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G ∧
      ∀ x, d x ≤ 1 → π x ∈ S → G x = φ.extend (𝓡∂ 2) (π x) 1 := by
  set f : X → ℝ := fun x => φ.extend (𝓡∂ 2) (π x) 1 with hf
  set C : Set X := (d ⁻¹' Iic 1) ∩ π ⁻¹' S with hC
  have hdc := hc.1.contMDiff.continuous
  have hCc : IsClosed C := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_Iic.preimage hdc) hS
    exact fun x hx => (hc.2.1 x hx).continuousAt.continuousWithinAt
  have hfs : ∀ x, d x ≤ 1 → π x ∈ φ.source → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f x := fun x h1 h2 =>
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp x
      ((φ.contMDiffAt_extend hφ h2).comp x (hc.2.1 x h1))
  obtain ⟨G, hG, hGf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡∂ 2) hCc (f := f)
      fun x ⟨hx1, hxS⟩ => by
    obtain ⟨O₁, hO₁o, hxO₁, hO₁⟩ : ∃ O₁, IsOpen O₁ ∧ x ∈ O₁ ∧
        ∀ y ∈ O₁, d y ≤ 1 → π y ∈ φ.source := by
      have h := (hc.2.1 x hx1).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (hSφ hxS))
      obtain ⟨O₁, hsub, ho, hx⟩ := mem_nhds_iff.1 h
      exact ⟨O₁, ho, hx, fun y hy _ => hsub hy⟩
    replace hx1 : d x ≤ 1 := hx1
    rcases hx1.lt_or_eq with hlt | heq
    · refine ⟨O₁ ∩ d ⁻¹' Iio 1, inter_mem (hO₁o.mem_nhds hxO₁)
        ((isOpen_Iio.preimage hdc).mem_nhds hlt), f, fun y hy => ?_, fun _ _ => rfl⟩
      exact (hfs y (le_of_lt hy.2) (hO₁ y hy.1 (le_of_lt hy.2))).contMDiffWithinAt
    -- at depth `1`, extend in a chart across the level set
    have hxi : x ∈ (𝓡∂ 2).interior X := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => one_ne_zero (heq.symm.trans ((hc.1.eq_zero_iff x).2 hb))
    set e := extChartAt (𝓡∂ 2) x with he
    have hnhd : range (𝓡∂ 2) ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.1 hxi
    have htar : e.target ∈ 𝓝 (e x) := by
      have h1 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x
      rwa [nhdsWithin_eq_nhds.2 hnhd] at h1
    obtain ⟨W₀, hW₀t, hW₀o, hxW₀⟩ := mem_nhds_iff.1 htar
    have hes : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ e.symm W₀ :=
      (contMDiffOn_extChartAt_symm x).mono hW₀t
    have hρ : ContDiffOn ℝ ∞ (fun w => 1 - d (e.symm w)) W₀ :=
      contDiffOn_const.sub (contMDiffOn_iff_contDiffOn.1 (hc.1.contMDiff.comp_contMDiffOn hes))
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun w => 1 - d (e.symm w)) (e x) v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hc.mfderiv_ne_zero hx1 ?_
      rw [(hc.1.contMDiff.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds hnhd]
      refine ContinuousLinearMap.ext fun w => ?_
      have h1 := hcon w
      rw [fderiv_const_sub, neg_apply, neg_eq_zero] at h1
      exact h1
    have hU : e.symm ⁻¹' O₁ ∩ W₀ ∈ 𝓝 (e x) := inter_mem
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (hO₁o.mem_nhds (by rwa [e.left_inv (mem_extChartAt_source x)]))) (hW₀o.mem_nhds hxW₀)
    obtain ⟨g, O, hOo, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
      hW₀o hxW₀ hρ hv (f := fun w => f (e.symm w)) hU fun w hw => by
        have h2 : 0 ≤ 1 - d (e.symm w) := hw.2
        have hd : d (e.symm w) ≤ 1 := by linarith
        refine (contMDiffWithinAt_iff_contDiffWithinAt.1 ?_).mono
          (inter_subset_left.trans inter_subset_right)
        exact (hfs _ hd (hO₁ _ hw.1.1 hd)).comp_contMDiffWithinAt w (hes w hw.1.2)
    refine ⟨e.source ∩ e ⁻¹' O, inter_mem ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x)) ((continuousAt_extChartAt x).preimage_mem_nhds
        (hOo.mem_nhds hxO)), g ∘ e, ?_, ?_⟩
    · refine hg.contMDiffOn.comp ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x)).mono
        fun y hy => ?_) fun y hy => hy.2
      rw [← extChartAt_source (𝓡∂ 2)]
      exact hy.1
    · intro y hy
      show g (e y) = f y
      rw [hgf _ hy.1.2 (by rw [e.left_inv hy.1.1]; linarith [(show d y ≤ 1 from hy.2.1)]), e.left_inv hy.1.1]
  exact ⟨G, hG, fun x h2 h3 => hGf ⟨h2, h3⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **Depth and place have injective differential in the collar.** -/
theorem injective_mfderiv_depth_place {d : X → ℝ} {π : X → X} (hc : IsCollar d π)
    {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {x : X} (hx : d x ≤ 1) (hx0 : 0 < d x)
    (hπ : π x ∈ φ.source) {G : X → ℝ}
    (heq : G =ᶠ[𝓝 x] fun y => φ.extend (𝓡∂ 2) (π y) 1) :
    Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (d y - 1, G y)) x) := by
  have hxi : x ∈ (𝓡∂ 2).interior X := by
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hx0.ne' ((hc.1.eq_zero_iff x).2 hb)
  have hπd := ((hc.2.1 x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have hEd := ((φ.contMDiffAt_extend hφ hπ).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)).hasMFDerivAt
  set L : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) (φ.extend (𝓡∂ 2)) (π x) with hL
  set Lπ : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡∂ 2) π x with hLπ
  have hK := hEd.comp x hπd
  have hcomp : ∀ i : Fin 2,
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => φ.extend (𝓡∂ 2) (π y) i) x
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (L.comp Lπ)) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.hasMFDerivAt.comp x hK
  -- the first coordinate of the projection vanishes
  have h0 : ∀ v, L (Lπ v) 0 = 0 := by
    intro v
    have hnhd : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) x x) := mem_interior_iff_mem_nhds.1 hxi
    have hzero : ∀ᶠ y in 𝓝 x, d y ≤ 1 → φ.extend (𝓡∂ 2) (π y) 0 = 0 := by
      filter_upwards [(hc.2.1 x hx).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hπ)]
        with y hy hy1
      exact (Net.isBoundaryPoint_iff_zero φ hy).1 (hc.2.2.2.2.mapsTo hy1).1
    have hmin : IsLocalMin (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x
        fun y => φ.extend (𝓡∂ 2) (π y) 0) (extChartAt (𝓡∂ 2) x x) := by
      filter_upwards [(continuousAt_extChartAt_symm x).preimage_mem_nhds
        (((extChartAt (𝓡∂ 2) x).left_inv (mem_extChartAt_source x)).symm ▸
          (hc.2.1 x hx).continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hπ))] with z hz
      show φ.extend (𝓡∂ 2) (π ((extChartAt (𝓡∂ 2) x).symm (extChartAt (𝓡∂ 2) x x))) 0 ≤
        φ.extend (𝓡∂ 2) (π ((extChartAt (𝓡∂ 2) x).symm z)) 0
      rw [(extChartAt (𝓡∂ 2) x).left_inv (mem_extChartAt_source x),
        hzero.self_of_nhds hx]
      exact (φ (π ((extChartAt (𝓡∂ 2) x).symm z))).2
    exact congrArg (fun M : Plane →L[ℝ] ℝ => M v)
      (hmin.hasFDerivAt_eq_zero ((hcomp 0).2.hasFDerivAt hnhd))
  have hd := (hc.1.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hd' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => d y - 1) x (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (d x)).sub_const 1).hasMFDerivAt.comp x hd
  have hG' := (hcomp 1).congr_of_eventuallyEq heq
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hp : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun y => (d y - 1, G y)) x _ :=
    ⟨hd'.1.prodMk hG'.1, hd'.2.prodMk hG'.2⟩
  rw [hp.mfderiv] at hv
  have hv1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = 0 := congrArg Prod.fst hv
  have hv2 : L (Lπ v) 1 = 0 := congrArg Prod.snd hv
  refine hc.2.2.2.1 x hx v hv1 ?_
  have hLv : L (Lπ v) = 0 := by
    ext i
    fin_cases i
    · exact h0 v
    · exact hv2
  have hinj : Function.Injective L :=
    NormalSide.mfderiv_extend_injective hφ hπ
  exact hinj (hLv.trans (map_zero L).symm)

end DefectTQFT.FRS

end
