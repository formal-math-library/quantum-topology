/-
Functions and fields of compact support carried into a manifold by a parametrisation.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic

/-!
# Carrying functions and fields into a manifold

A function or a field of compact support in the source of a parametrisation of the manifold is
read on its image and extended by zero.

## Main definitions

* `Canon.Sutured.carryFun`, `Canon.Sutured.carryField`

## Main results

* `Canon.Sutured.contMDiff_carryFun`, `Canon.Sutured.contMDiff_carryField`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Classical in
/-- A function of the parameters, read on the image and zero elsewhere. -/
def carryFun (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : N) : ℝ :=
  if x ∈ Φ.target then f (Φ.symm x) else 0

open Classical in
/-- A field of the parameters, pushed to the image and zero elsewhere. -/
def carryField (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N)
    (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : N) :
    EuclideanSpace ℝ (Fin 3) :=
  if x ∈ Φ.target then
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm x)) (V (Φ.symm x))
  else 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- On the image the carried function is the function. -/
theorem carryFun_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Φ.source) : carryFun Φ f (Φ p) = f p := by
  rw [carryFun, if_pos (Φ.map_source hp), Φ.left_inv hp]

/-- On the image the carried field is the differential applied to the field. -/
theorem carryField_apply (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Φ.source) :
    carryField Φ V (Φ p) = mfderiv (𝓡 3) (𝓡 3) Φ p (V p) := by
  rw [carryField, if_pos (Φ.map_source hp), Φ.left_inv hp]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Off the image of the support the carried function is zero. -/
theorem carryFun_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : ∀ p ∉ K, f p = 0) {x : N} (hx : x ∉ Φ '' K) : carryFun Φ f x = 0 := by
  by_cases h : x ∈ Φ.target
  · rw [carryFun, if_pos h]
    exact hf _ fun hK => hx ⟨_, hK, Φ.right_inv h⟩
  · rw [carryFun, if_neg h]

/-- Off the image of the support the carried field is zero. -/
theorem carryField_eq_zero {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hV : ∀ p ∉ K, V p = 0) {x : N} (hx : x ∉ Φ '' K) :
    carryField Φ V x = 0 := by
  by_cases h : x ∈ Φ.target
  · rw [carryField, if_pos h, hV _ fun hK => hx ⟨_, hK, Φ.right_inv h⟩]
    exact map_zero _
  · rw [carryField, if_neg h]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The image of a compact part of the source is closed. -/
theorem isClosed_image_of_isCompact {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKs : K ⊆ Φ.source) : IsClosed (Φ '' K) :=
  (hK.image_of_continuousOn (Φ.continuousOn.mono hKs)).isClosed

omit [IsManifold (𝓡 3) ∞ N] in
/-- A carried smooth function of compact support is smooth. -/
theorem contMDiff_carryFun (hΦ : Φ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKs : K ⊆ Φ.source) (hf : ContDiffOn ℝ ∞ f Φ.source) (hf0 : ∀ p ∉ K, f p = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (carryFun Φ f) := by
  intro x
  by_cases hx : x ∈ Φ '' K
  · obtain ⟨p, hp, rfl⟩ := hx
    have ht := Φ.map_source (hKs hp)
    refine (((contMDiffOn_iff_contDiffOn.2 hf).comp (contMDiffOn_of_mem_maximalAtlas hΦ)
      fun y hy => Φ.map_target hy).contMDiffAt (Φ.open_target.mem_nhds ht)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds ht] with y hy
    simp [carryFun, hy]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_image_of_isCompact hK hKs).isOpen_compl.mem_nhds hx] with y hy
      using carryFun_eq_zero hf0 hy

/-- A carried smooth field of compact support is smooth. -/
theorem contMDiff_carryField (hΦ : Φ.symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKs : K ⊆ Φ.source)
    (hV : ContDiffOn ℝ ∞ V Φ.source) (hV0 : ∀ p ∉ K, V p = 0) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, carryField Φ V x⟩ : TangentBundle (𝓡 3) N) := by
  have hsrc : IsOpen Φ.source := Φ.open_source
  have hsec : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle (𝓡 3) E3)) Φ.source := fun p hp => by
    refine (Bundle.contMDiffWithinAt_totalSpace.2 ⟨contMDiffWithinAt_id, ?_⟩)
    simpa using (contMDiffOn_iff_contDiffOn.2 hV) p hp
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source := by
    simpa using contMDiffOn_symm_of_mem_maximalAtlas hΦ
  intro x
  by_cases hx : x ∈ Φ '' K
  · obtain ⟨p, hp, rfl⟩ := hx
    have ht := Φ.map_source (hKs hp)
    have h1 := ((hsm.contMDiffOn_tangentMapWithin le_rfl hsrc.uniqueMDiffOn).comp hsec
      fun q hq => hq).comp (contMDiffOn_of_mem_maximalAtlas hΦ) fun y hy => Φ.map_target hy
    refine (h1.contMDiffAt (Φ.open_target.mem_nhds ht)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds ht] with y hy
    have hy' : Φ.symm y ∈ Φ.source := Φ.map_target hy
    simp only [Function.comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hsrc hy',
      carryField, if_pos hy]
    exact congrArg (fun w : N => (⟨w, (show E3 →L[ℝ] E3 from mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y))
      (V (Φ.symm y))⟩ : TangentBundle (𝓡 3) N)) (Φ.right_inv hy).symm
  · refine
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := N)) x).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_image_of_isCompact hK hKs).isOpen_compl.mem_nhds hx] with y hy
    show (⟨y, _⟩ : TangentBundle (𝓡 3) N) = _
    rw [carryField_eq_zero hV0 hy]
    rfl

end Canon.Sutured
