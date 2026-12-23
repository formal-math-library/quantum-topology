import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Push
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Spray
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sprays along a curve on a surface

## Main results

* `AdditionalLemmas.NormalDiscs.exists_isSpray_spans`: a spray whose velocities span the normal planes of
  a surface at the points of a compact subset of the interior.
* `AdditionalLemmas.NormalDiscs.exists_isSpray_velocity`: a spray with one parameter whose velocity on a
  closed subset is a given vector field.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The inclusion of the plane of the last two coordinates. -/
def normalPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] E₄ :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1)

/-- Their coordinates. -/
theorem normalPlane_apply (c : EuclideanSpace ℝ (Fin 2)) (i : Fin (3 + 1)) :
    normalPlane c i = ![0, 0, c 0, c 1] i := by
  fin_cases i <;> simp [normalPlane]

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W] [T2Space W] [CompactSpace W]

/-- Near an interior point of a surface there is a spray that spans its normal planes. -/
theorem exists_isSpray_spans_nhds {S : Set W} {x₀ : W} (hi : (𝓡∂ (3 + 1)).IsInteriorPoint x₀)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W) (hx₀ : x₀ ∈ φ.source)
    (hS : ∀ y ∈ φ.source, y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) :
    ∃ F : W × EuclideanSpace ℝ (Fin 2) → W, IsSpray F ∧ ∀ᶠ x in 𝓝 x₀, x ∈ S → Spans S F x := by
  obtain ⟨t, ht, htc, htφ⟩ := exists_mem_nhds_isClosed_subset (φ.open_source.mem_nhds hx₀)
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ (3 + 1)) (n := ⊤)
    (isClosed_singleton (x := x₀)) (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 ht))
  rw [nhdsSet_singleton] at hρ1
  have hρt : tsupport ρ ⊆ φ.source := (closure_minimal (fun x hx => by
    by_contra hxt
    exact hx (hρ0 x hxt)) htc).trans htφ
  obtain ⟨F, hF, hF0, -, hFφ⟩ := exists_push hφ ρ.contMDiff hρt (L := normalPlane) fun c => by
    rw [normalPlane_apply]; rfl
  have hFs : IsSpray F := ⟨hF, hF0⟩
  refine ⟨F, hFs, ?_⟩
  let Φ := Manifold.interiorFlatChart φ hφ
  have hΦs : Φ.source = φ.source ∩ (𝓡∂ (3 + 1)).interior W := Manifold.interiorFlatChart_source hφ
  filter_upwards [Φ.open_source.mem_nhds (hΦs.symm.subset ⟨hx₀, hi⟩), hρ1] with x hx hxρ hxS
  refine (spans_iff (fun y hy => hS y (hΦs.subset hy).1) (hFs.mdifferentiableAt x) (hF0 x) hx
    hxS).2 fun w => ⟨WithLp.toLp 2 ![w 2, w 3], ?_⟩
  have h : HasFDerivAt (fun c => Φ (F (x, c))) normalPlane 0 := by
    refine (normalPlane.hasFDerivAt.const_add (Φ x)).congr_of_eventuallyEq ?_
    filter_upwards [hFφ] with c hc
    have := (hc x (hΦs.subset hx).1).2
    rwa [hxρ, one_smul] at this
  rw [h.fderiv, normalPlane_apply, normalPlane_apply]
  exact ⟨rfl, rfl⟩

/-- The coordinates with indices in the range of `f`. -/
def restrict {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : ι' → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => WithLp.toLp 2 fun i => c (f i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **Sprays that span the normal planes along a curve.** -/
theorem exists_isSpray_spans {S C : Set W} (hC : IsCompact C) (hCS : C ⊆ S)
    (hi : ∀ x ∈ C, (𝓡∂ (3 + 1)).IsInteriorPoint x)
    (hS : ∀ x ∈ C, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (F : W × EuclideanSpace ℝ ι → W), IsSpray F ∧
      ∀ x ∈ C, Spans S F x := by
  refine hC.induction_on (p := fun s => ∃ (ι : Type) (_ : Fintype ι)
    (F : W × EuclideanSpace ℝ ι → W), IsSpray F ∧ ∀ x ∈ s, Spans S F x) ?_ ?_ ?_ ?_
  · exact ⟨Empty, inferInstance, Prod.fst, ⟨contMDiff_fst, fun _ => rfl⟩, by simp⟩
  · rintro s t hst ⟨ι, hι, F, hF, h⟩
    exact ⟨ι, hι, F, hF, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨ι₁, hι₁, F₁, hF₁, h₁⟩ ⟨ι₂, hι₂, F₂, hF₂, h₂⟩
    refine ⟨ι₁ ⊕ ι₂, inferInstance, _, hF₁.comp hF₂ (restrict Sum.inl) (restrict Sum.inr), ?_⟩
    rintro x (hx | hx) v
    · obtain ⟨c, hc⟩ := h₁ x hx v
      refine ⟨WithLp.toLp 2 (Sum.elim c 0), ?_⟩
      rw [hF₁.velocity_comp hF₂]
      have h1 : restrict Sum.inl (WithLp.toLp 2 (Sum.elim c (0 : ι₂ → ℝ))) = c := rfl
      have h2 : restrict Sum.inr (WithLp.toLp 2 (Sum.elim c (0 : ι₂ → ℝ))) = 0 := rfl
      rwa [h1, h2, velocity_zero, add_zero]
    · obtain ⟨c, hc⟩ := h₂ x hx v
      refine ⟨WithLp.toLp 2 (Sum.elim 0 c), ?_⟩
      rw [hF₁.velocity_comp hF₂]
      have h1 : restrict Sum.inl (WithLp.toLp 2 (Sum.elim (0 : ι₁ → ℝ) c)) = 0 := rfl
      have h2 : restrict Sum.inr (WithLp.toLp 2 (Sum.elim (0 : ι₁ → ℝ) c)) = c := rfl
      rwa [h1, h2, velocity_zero, zero_add]
  · intro x hx
    obtain ⟨φ, hφ, hxφ, hφS⟩ := hS x hx
    obtain ⟨F, hF, h⟩ := exists_isSpray_spans_nhds (hi x hx) hφ hxφ hφS
    exact ⟨{y | y ∈ S → Spans S F y} ∩ C,
      inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin, Fin 2, inferInstance, F, hF,
      fun y hy => hy.1 (hCS hy.2)⟩

/-- A vector field along a closed subset of the interior is the velocity of a spray. -/
theorem exists_isSpray_velocity {C U : Set W} (hC : IsClosed C)
    (hi : ∀ x ∈ C, (𝓡∂ (3 + 1)).IsInteriorPoint x) (hU : IsOpen U) (hCU : C ⊆ U)
    {V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x}
    (hV : ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) U) :
    ∃ F : W × EuclideanSpace ℝ Unit → W, IsSpray F ∧
      ∀ x ∈ C, velocity F x (EuclideanSpace.single () 1) = V x := by
  obtain ⟨v, hv, hCv, hvU⟩ := normal_exists_closure_subset hC
    (hU.inter (ModelWithCorners.isOpen_interior (I := 𝓡∂ (3 + 1)) (n := ∞) (by simp)))
    (subset_inter hCU hi)
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ (3 + 1)) (n := ⊤)
    hC (hCv.trans (hv.subset_interior_iff.2 subset_closure))
  have hρt : tsupport ρ ⊆ closure v := closure_minimal (fun x hx => by
    by_contra hxt
    exact hx (hρ0 x hxt)) isClosed_closure
  have hX : ContMDiff (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun x => (⟨x, ρ x • V x⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) :=
    ContMDiffOn.smul_section_of_tsupport ρ.contMDiff.contMDiffOn hU
      (hρt.trans (hvU.trans inter_subset_left)) hV
  obtain ⟨Θ, hΘ, hΘ0, hΘX, -⟩ := Manifold.exists_contMDiff_flow hX
    (isClosed_closure (s := v)).isCompact (fun x hx => (hvU hx).2)
    fun x hx => by rw [hρ0 x hx, zero_smul]
  let π : EuclideanSpace ℝ Unit →L[ℝ] ℝ := EuclideanSpace.proj ()
  refine ⟨fun p => Θ (π p.2) p.1, ⟨hΘ.comp ((π.contDiff.contMDiff.comp contMDiff_snd).prodMk
    contMDiff_fst), fun x => by rw [map_zero, hΘ0]⟩, fun x hx => ?_⟩
  have k : ∀ t, t = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (3 + 1)) (fun t => Θ t x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (show E₄ from ρ (Θ 0 x) • V (Θ 0 x))) := by
    rintro _ rfl
    exact hΘX x 0
  have h : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ Unit) (𝓡∂ (3 + 1)) (fun c => Θ (π c) x) 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (show E₄ from ρ (Θ 0 x) • V (Θ 0 x))).comp π) :=
    (k _ (map_zero π)).comp (0 : EuclideanSpace ℝ Unit) π.hasMFDerivAt
  have hx1 : (ρ (Θ 0 x) • V (Θ 0 x) : E₄) = V x := by
    rw [hΘ0, hρ1.self_of_nhdsSet x hx]
    exact one_smul ℝ (V x : E₄)
  have h1 : π (EuclideanSpace.single () 1) = 1 := by simp [π]
  show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ Unit) (𝓡∂ (3 + 1)) (fun c => Θ (π c) x) 0
    (EuclideanSpace.single () 1) : E₄) = V x
  rw [h.mfderiv]
  show π (EuclideanSpace.single () 1) • (ρ (Θ 0 x) • V (Θ 0 x) : E₄) = V x
  rw [h1, hx1]
  exact one_smul ℝ (V x : E₄)

end AdditionalLemmas.NormalDiscs
