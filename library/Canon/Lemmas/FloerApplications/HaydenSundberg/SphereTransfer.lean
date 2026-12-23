/-
Functions and maps of space transferred to the directions of four-space.
-/
import Canon.Lemmas.Knot.ComplementCircleMap

/-!
# From space to the sphere of directions

A function of space that is constant near infinity, and a map of space that is the identity there,
give a smooth function and a smooth map of the directions of four-space, through the stereographic
projection.  Regular points of the function stay regular.

## Main definitions and results

* `FarFloer.HaydenSundberg.sphereFun`, `FarFloer.HaydenSundberg.sphereMap`.
* `FarFloer.HaydenSundberg.contDiffAt_sphereFun`.
-/

open Set Function Filter Metric Knot
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, of whose directions functions are built. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The function of the direction given by a function of space and its value at infinity. -/
def sphereFun (c : ℝ) (G : E3 → ℝ) (u : E4) : ℝ :=
  if (‖u‖⁻¹ • u) 3 = 1 then c else G (stereoProj (‖u‖⁻¹ • u))

/-- The map of the directions given by a map of space, fixing the point at infinity. -/
def sphereMap (Φ : E3 → E3) (u : E4) : E4 :=
  if (‖u‖⁻¹ • u) 3 = 1 then ‖u‖⁻¹ • u else stereoInv (Φ (stereoProj (‖u‖⁻¹ • u)))

variable {c : ℝ} {G : E3 → ℝ} {Φ Φ' : E3 → E3} {u : E4} {x : E3} {K : Set E3}

/-- A point of space, seen as a unit vector, has norm one. -/
theorem norm_coe_stereoInv (x : E3) : ‖(stereoInv x : E4)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (stereoInv x).2

/-- A direction is the point at infinity or a point of space. -/
theorem eq_pole_or_stereoInv (hu : ‖u‖ = 1) : u 3 = 1 ∨ ∃ x : E3, u = stereoInv x :=
  (em (u 3 = 1)).imp_right fun h => ⟨stereoProj u, (stereoInv_stereoProj hu h).symm⟩

/-- The function at a point of space. -/
@[simp] theorem sphereFun_stereoInv : sphereFun c G (stereoInv x) = G x := by
  rw [sphereFun, norm_coe_stereoInv, inv_one, one_smul,
    if_neg (stereoInv_apply_three_ne_one x), stereoProj_stereoInv]

/-- The function at infinity. -/
theorem sphereFun_of_pole (hu : ‖u‖ = 1) (h : u 3 = 1) : sphereFun c G u = c := by
  rw [sphereFun, hu, inv_one, one_smul, if_pos h]

/-- The map at a point of space. -/
@[simp] theorem sphereMap_stereoInv : sphereMap Φ (stereoInv x) = stereoInv (Φ x) := by
  rw [sphereMap, norm_coe_stereoInv, inv_one, one_smul,
    if_neg (stereoInv_apply_three_ne_one x), stereoProj_stereoInv]

/-- The map at infinity. -/
theorem sphereMap_of_pole (hu : ‖u‖ = 1) (h : u 3 = 1) : sphereMap Φ u = u := by
  rw [sphereMap, hu, inv_one, one_smul, if_pos h]

/-- The values of the function at unit vectors. -/
theorem sphereFun_mem {s : Set ℝ} (hc : c ∈ s) (hG : ∀ x, G x ∈ s) : sphereFun c G u ∈ s := by
  rw [sphereFun]
  split_ifs
  exacts [hc, hG _]

/-- Below the value at infinity only points of space occur. -/
theorem exists_of_sphereFun_lt (hu : ‖u‖ = 1) {a : ℝ} (ha : a ≤ c) (h : sphereFun c G u < a) :
    ∃ x, u = stereoInv x ∧ G x < a := by
  rcases eq_pole_or_stereoInv hu with h3 | ⟨x, rfl⟩
  · rw [sphereFun_of_pole hu h3] at h
    exact absurd h (not_lt.2 ha)
  · exact ⟨x, rfl, by rwa [sphereFun_stereoInv] at h⟩

/-- The map keeps the unit sphere. -/
theorem norm_sphereMap (hu : ‖u‖ = 1) : ‖sphereMap Φ u‖ = 1 := by
  rcases eq_pole_or_stereoInv hu with h | ⟨x, rfl⟩
  · rw [sphereMap_of_pole hu h, hu]
  · rw [sphereMap_stereoInv, norm_coe_stereoInv]

/-- The function does not change along a ray. -/
theorem sphereFun_comp_normalize :
    (sphereFun c G ∘ fun y : E4 => ‖y‖⁻¹ • y) = sphereFun c G := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h1 : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    simp only [sphereFun, comp_apply, h1, inv_one, one_smul]

/-- Directions are smooth away from the origin. -/
theorem contDiffAt_normalize (hu : u ≠ 0) : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖⁻¹ • y) u :=
  ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul contDiffAt_id

/-- Near the point at infinity no direction comes from a compact set of space. -/
theorem eventually_notMem_image (hK : IsCompact K) (hu : u ≠ 0) (h : (‖u‖⁻¹ • u) 3 = 1) :
    ∀ᶠ y in 𝓝 u, (‖y‖⁻¹ • y) 3 = 1 ∨ stereoProj (‖y‖⁻¹ • y) ∉ K := by
  have hcl : IsClosed ((fun x : E3 => (stereoInv x : E4)) '' K) :=
    (hK.image contDiff_coe_stereoInv.continuous).isClosed
  have hmem : ‖u‖⁻¹ • u ∈ ((fun x : E3 => (stereoInv x : E4)) '' K)ᶜ := by
    rintro ⟨x, -, he⟩
    rw [← he] at h
    exact stereoInv_apply_three_ne_one x h
  filter_upwards [(contDiffAt_normalize hu).continuousAt.preimage_mem_nhds
    (hcl.isOpen_compl.mem_nhds hmem), eventually_ne_nhds hu] with y hy hy0
  refine or_iff_not_imp_left.2 fun h3 hK' => hy ⟨_, hK', stereoInv_stereoProj ?_ h3⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]

/-- Near the image of a point of space the projection of the direction is smooth. -/
theorem contDiffAt_proj_normalize (x : E3) :
    ContDiffAt ℝ ∞ (fun y : E4 => stereoProj (‖y‖⁻¹ • y)) (stereoInv x : E4) ∧
      ∀ᶠ y : E4 in 𝓝 (stereoInv x : E4), (‖y‖⁻¹ • y) 3 ≠ 1 := by
  have h0 : (stereoInv x : E4) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_coe_stereoInv]; norm_num)
  have hv : (‖(stereoInv x : E4)‖⁻¹ • (stereoInv x : E4)) 3 ≠ 1 := by
    rw [norm_coe_stereoInv, inv_one, one_smul]
    exact stereoInv_apply_three_ne_one x
  have h3 : ContinuousAt (fun y : E4 => (‖y‖⁻¹ • y) 3) (stereoInv x : E4) :=
    (contDiffAt_euclidean.1 (contDiffAt_normalize h0) 3).continuousAt
  exact ⟨ContDiffAt.comp (g := stereoProj) (f := fun y : E4 => ‖y‖⁻¹ • y) _
      (contDiffAt_stereoProj hv) (contDiffAt_normalize h0),
    h3.eventually_ne hv⟩

/-- The function is smooth at the image of a point where the function of space is smooth. -/
theorem contDiffAt_sphereFun_stereoInv (hG : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (sphereFun c G) (stereoInv x : E4) := by
  obtain ⟨hp, hev⟩ := contDiffAt_proj_normalize x
  refine (ContDiffAt.comp _ ?_ hp).congr_of_eventuallyEq (hev.mono fun y hy => if_neg hy)
  rwa [norm_coe_stereoInv, inv_one, one_smul, stereoProj_stereoInv]

/-- The map is smooth at the image of a point where the map of space is smooth. -/
theorem contDiffAt_sphereMap_stereoInv (hΦ : ContDiffAt ℝ ∞ Φ x) :
    ContDiffAt ℝ ∞ (sphereMap Φ) (stereoInv x : E4) := by
  obtain ⟨hp, hev⟩ := contDiffAt_proj_normalize x
  refine (contDiff_coe_stereoInv.contDiffAt.comp _ (ContDiffAt.comp _ ?_ hp)).congr_of_eventuallyEq
    (hev.mono fun y hy => if_neg hy)
  rwa [norm_coe_stereoInv, inv_one, one_smul, stereoProj_stereoInv]

/-- **A function of space that is constant outside a compact set gives a smooth function of the
directions.** -/
theorem contDiffAt_sphereFun (hG : ContDiff ℝ ∞ G) (hK : IsCompact K) (hc : ∀ x ∉ K, G x = c)
    (hu : ‖u‖ = 1) : ContDiffAt ℝ ∞ (sphereFun c G) u := by
  rcases eq_pole_or_stereoInv hu with h | ⟨x, rfl⟩
  · have hev : sphereFun c G =ᶠ[𝓝 u] fun _ => c := by
      filter_upwards [eventually_notMem_image hK (norm_ne_zero_iff.1 (by rw [hu]; norm_num))
        (by rwa [hu, inv_one, one_smul])] with y hy
      rw [sphereFun]
      split_ifs with h3
      exacts [rfl, hc _ (hy.resolve_left h3)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiffAt_sphereFun_stereoInv hG.contDiffAt

/-- **A regular point of the function of space is a regular direction.** -/
theorem fderiv_sphereFun_ne_zero (hG : ContDiffAt ℝ ∞ G x) (h : fderiv ℝ G x ≠ 0) :
    fderiv ℝ (sphereFun c G) (stereoInv x : E4) ≠ 0 := fun h0 => h <| by
  have hd := ((contDiffAt_sphereFun_stereoInv (c := c) hG).differentiableAt (by simp)).hasFDerivAt
  have hc := hd.comp x (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  rw [show (sphereFun c G ∘ fun x : E3 => (stereoInv x : E4)) = G from
    funext fun y => sphereFun_stereoInv, h0, ContinuousLinearMap.zero_comp] at hc
  exact hc.fderiv

/-- Regular values below the value at infinity are regular values on the directions. -/
theorem fderiv_sphereFun_comp_ne_zero (hG : ContDiff ℝ ∞ G) {a : ℝ} (ha : a ≠ c)
    (hreg : ∀ x, G x = a → fderiv ℝ G x ≠ 0) (hu : ‖u‖ = 1) (hua : sphereFun c G u = a) :
    fderiv ℝ (sphereFun c G ∘ fun y : E4 => ‖y‖⁻¹ • y) u ≠ 0 := by
  rcases eq_pole_or_stereoInv hu with h | ⟨x, rfl⟩
  · exact absurd (hua.symm.trans (sphereFun_of_pole hu h)) ha
  · rw [sphereFun_comp_normalize]
    exact fderiv_sphereFun_ne_zero hG.contDiffAt (hreg x (by rwa [sphereFun_stereoInv] at hua))

end FarFloer.HaydenSundberg

end
