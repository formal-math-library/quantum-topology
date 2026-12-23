/-
A band with both ends on one side of the triangle given by the twice punctured half-plane.
-/
import Canon.Lemmas.Export.Skein.HalfPlaneTriangle

/-!
# A short band in the twice punctured half-plane

The semicircular band of scale `1/4` joins the points `(0, -1/4)` and `(0, 1/4)`, which lie
between the two punctures, so on one side of the ideal triangle.

## Main definitions

* `Export.HalfPlaneTriangle.shortBand`, `Export.HalfPlaneTriangle.shortMarks`,
  `Export.HalfPlaneTriangle.shortLink`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.HalfPlaneTriangle

open Skein Skein.HalfPlaneBand

/-- The points under the short band avoid the two punctures. -/
theorem short_mem {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    pt (arcX 4⁻¹ p) (arcY 4⁻¹ p) ∈ surface := by
  rw [mem_surface_iff, pt_val_one]
  rintro ⟨-, hy⟩
  have hc := Real.abs_cos_le_one (Real.pi * p.1)
  have hr : 0 < rho p.2 := rho_pos (bandRect_snd hp).1
  have hr' : rho p.2 ≤ 9 / 8 := by unfold rho; linarith [(bandRect_snd hp).2]
  rw [arcY, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hr] at hy
  norm_num at hy
  nlinarith [abs_nonneg (Real.cos (Real.pi * p.1))]

open Classical in
/-- The point under a parameter of the short band. -/
def shortPoint (p : ℝ × ℝ) : surface :=
  if h : p ∈ bandRect then ⟨pt (arcX 4⁻¹ p) (arcY 4⁻¹ p), short_mem h⟩ else ⟨pt 0 0, centre_mem⟩

/-- The coordinates of the point under a parameter of the short band. -/
theorem shortPoint_coe {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (shortPoint p).1 = pt (arcX 4⁻¹ p) (arcY 4⁻¹ p) := by
  rw [shortPoint, dif_pos hp]

/-- The short band, at height `0`. -/
def shortBand (p : ℝ × ℝ) : surface × ℝ := (shortPoint p, 0)

/-- The middles of the two ends of the short band. -/
def shortMarks : Set surface := {shortPoint (0, 1 / 2), shortPoint (1, 1 / 2)}

/-- The projection of the short band is smooth. -/
theorem contMDiffOn_shortPoint : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ shortPoint bandRect := by
  intro p hp
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine ((contMDiffOn_pt (T := bandRect) (fun q hq => (contDiff_arcX _).contDiffWithinAt)
    (fun q hq => (contDiff_arcY _).contDiffWithinAt)
    fun q hq => arcX_nonneg_of_mem (by norm_num) hq) p hp).congr (fun q hq => shortPoint_coe hq)
      (shortPoint_coe hp)

/-- The projection of the short band is an immersion. -/
theorem injective_mfderivWithin_shortPoint {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) shortPoint bandRect p) := by
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ shortPoint) bandRect p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (shortPoint p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) shortPoint bandRect p) :=
    mfderiv_comp_mfderivWithin p ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
      ((contMDiffOn_shortPoint p hp).mdifferentiableWithinAt (by simp))
      (uniqueMDiffOn_bandRect p hp)
  have hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Subtype.val ∘ shortPoint) bandRect p) := by
    rw [mfderivWithin_congr (f := fun q => pt (arcX 4⁻¹ q) (arcY 4⁻¹ q))
      (f₁ := Subtype.val ∘ shortPoint) (fun q hq => shortPoint_coe hq) (shortPoint_coe hp)]
    exact injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_arcX _ p).hasFDerivWithinAt (hasFDerivAt_arcY _ p).hasFDerivWithinAt
      (fun _ hq => arcX_nonneg_of_mem (by norm_num) hq)
      fun v h1 h2 => arc_deriv_injective (by norm_num) (rho_pos (bandRect_snd hp).1).ne' v h1 h2
  intro v w hvw
  refine hinj ?_
  rw [hc]
  exact congrArg
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : surface → EuclideanHalfSpace 2) (shortPoint p)) hvw

/-- The short band is a system of one band with its ends on the edge line. -/
theorem isBandSystem_shortBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => shortBand) := by
  have hpos : (0 : ℝ) < 4⁻¹ := by norm_num
  refine isBandSystem_single (contMDiffOn_shortPoint.prodMk contMDiffOn_const) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun p hp => ?_
  · have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) shortPoint bandRect p :=
      (contMDiffOn_shortPoint p hp).mdifferentiableWithinAt (by simp)
    have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) shortBand bandRect p = _ :=
      (h1.hasMFDerivWithinAt.prodMk
        (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) bandRect
          p)).mfderivWithin (uniqueMDiffOn_bandRect p hp)
    rw [h2]
    exact fun v w hvw => injective_mfderivWithin_shortPoint hp (congrArg Prod.fst hvw)
  · have h' := congrArg (fun z : surface × ℝ => z.1.1) h
    simp only [shortBand, shortPoint_coe hp, shortPoint_coe hq, pt_eq_iff,
      max_eq_left (arcX_nonneg_of_mem hpos hp), max_eq_left (arcX_nonneg_of_mem hpos hq)] at h'
    exact arc_injective hpos.ne' (bandRect_fst hp) (bandRect_snd hp).1 (bandRect_fst hq)
      (bandRect_snd hq).1 h'.1 h'.2
  · rw [ModelWithCorners.boundary_of_boundaryless_right]
    show (shortPoint p ∈ (𝓡∂ 2).boundary surface ∧ (shortBand p).2 ∈ univ) ↔ _
    have hb : shortPoint p ∈ (𝓡∂ 2).boundary surface ↔
        (shortPoint p).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by rfl
    rw [and_iff_left (mem_univ _), hb, shortPoint_coe hp, pt_mem_boundary_iff,
      ← arcX_eq_zero_iff hpos.ne' (bandRect_fst hp) (bandRect_snd hp).1]
    exact ⟨fun h => le_antisymm h (arcX_nonneg_of_mem hpos hp), fun h => h.le⟩

/-- The short band parametrises a link with ends at the middles of its two ends. -/
theorem isMarkedLinkParam_shortBand :
    IsMarkedLinkParam (𝓡∂ 2) shortMarks (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ)
      (fun _ : Fin 1 => shortBand) := by
  refine ⟨isBandSystem_shortBand, fun _ _ _ _ _ _ _ => rfl, fun _ t ht => ?_, fun _ => ?_⟩
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    refine ⟨(t, 1 / 2), ⟨mk_half_mem_bandRect htI, rfl, ?_⟩, ?_⟩
    · rcases ht with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    rintro ⟨t', s⟩ ⟨hp, rfl, hB⟩
    have hs := bandRect_snd hp
    have hrho : rho s = 1 := by
      rcases hB with hB | hB <;> replace hB := congrArg (fun x : surface => x.1.val 1) hB <;>
        simp only [shortBand, shortPoint_coe hp,
          shortPoint_coe (mk_half_mem_bandRect (t := 0) (by simp)),
          shortPoint_coe (mk_half_mem_bandRect (t := 1) (by simp)), pt_val_one, arcY, rho] at hB <;>
        rcases ht with rfl | rfl <;> simp at hB <;> unfold rho <;> linarith [hs.1, hs.2]
    exact Prod.ext rfl (show s = 1 / 2 by unfold rho at hrho; linarith)
  · refine ⟨fun _ _ => shortBand, isSmoothBandDeformation_const (fun i => i.elim0)
      (fun _ => isBandSystem_shortBand.2.1 0), fun _ _ => isBandSystem_shortBand,
      fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun p hp => ?_⟩
    exact injective_mfderivWithin_shortPoint hp

/-- The marked link of the short band. -/
def shortLink : MarkedLink (𝓡∂ 2) shortMarks :=
  ⟨shortBand '' bandRect, 0, 1, _, _, isMarkedLinkParam_shortBand,
    (bandSystemSet_single shortBand).symm⟩

/-- The middle of the segment between the punctures is on the side `0`. -/
theorem shortMarks_subset : shortMarks ⊆ triangulation.edgeSet 0 := by
  rintro x (rfl | rfl) <;> rw [mem_edgeSet_iff, shortPoint_coe (mk_half_mem_bandRect (by simp))] <;>
    simp [baryFun, scale, pt_val_zero, pt_val_one, arcX, arcY, rho] <;> norm_num

/-- The short band reaches the edge line. -/
theorem exists_mem_shortLink_boundary : ∃ z ∈ shortLink.1, z.1.1.val 0 = 0 := by
  refine ⟨shortBand (0, 1 / 2), mem_image_of_mem _ (mk_half_mem_bandRect (by simp)), ?_⟩
  show (shortPoint (0, 1 / 2)).1.val 0 = 0
  rw [shortPoint_coe (mk_half_mem_bandRect (by simp)), pt_val_zero]
  simp [arcX]

end Export.HalfPlaneTriangle

end
