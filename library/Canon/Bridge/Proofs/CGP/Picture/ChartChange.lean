import Canon.Bridge.Proofs.CGP.PresentationCarried
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Order.CompletePartialOrder

/-!
# The graph in the slab is the graph in space

The affine chart of the cube onto the slab between the heights `-1` and `1` is joined to the
coordinates of space by affine embeddings, so the graphs of a diagram in the two are isotopic.

## Main results

* `RibbonGraphB.Diagram.Realisation.isIsotopic_slabChart`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (slabChart slabLinear)

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram.Realisation

open Canon (EmbeddedRibbonGraph ClosedEmbeddedRibbonGraph TangleEnd)

/-- The linear part of the path of charts. -/
def chartLinear (σ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (1 - σ) • Skein.ofCoords3 + σ • (slabLinear (-1) 1).toContinuousLinearMap

/-- The path of affine charts from the coordinates of space to the slab. -/
def chartPath (σ : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  chartLinear σ p + σ • !₂[-1, -1, -1]

/-- The value of the linear part. -/
theorem chartLinear_apply (σ : ℝ) (v : ℝ × ℝ × ℝ) :
    chartLinear σ v = !₂[(1 - σ) * v.1 + 2 * σ * v.2.1, (1 - σ) * v.2.1 + 2 * σ * v.2.2,
      (1 - σ) * v.2.2 + 2 * σ * v.1] := by
  ext i
  fin_cases i <;> simp [chartLinear, Skein.ofCoords3_apply] <;> ring

/-- The linear parts are injective. -/
theorem injective_chartLinear {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Function.Injective (chartLinear σ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [chartLinear_apply] at hv
  have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hv
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hv
  have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv
  simp at e0 e1 e2
  set a := 1 - σ with ha
  set b := 2 * σ with hb
  have hd : 0 < a ^ 3 + b ^ 3 := by
    rcases lt_or_eq_of_le h1 with h | rfl
    · have : 0 < a := by linarith
      positivity
    · norm_num [ha, hb]
  have hx : (a ^ 3 + b ^ 3) * v.1 = 0 := by
    linear_combination a ^ 2 * e0 - a * b * e1 + b ^ 2 * e2
  have hy : (a ^ 3 + b ^ 3) * v.2.1 = 0 := by
    linear_combination a ^ 2 * e1 - a * b * e2 + b ^ 2 * e0
  have hz : (a ^ 3 + b ^ 3) * v.2.2 = 0 := by
    linear_combination a ^ 2 * e2 - a * b * e0 + b ^ 2 * e1
  exact Prod.ext ((mul_eq_zero.1 hx).resolve_left hd.ne')
    (Prod.ext ((mul_eq_zero.1 hy).resolve_left hd.ne') ((mul_eq_zero.1 hz).resolve_left hd.ne'))

/-- The differential of a chart of the path. -/
theorem fderiv_chartPath (σ : ℝ) (p : ℝ × ℝ × ℝ) : fderiv ℝ (chartPath σ) p = chartLinear σ :=
  ((chartLinear σ).hasFDerivAt.add_const _).fderiv

/-- The charts of the path embed space. -/
theorem isEmbeddingOn_chartPath {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    IsEmbeddingOn (𝓡 3) (chartPath σ) univ where
  isOpen := isOpen_univ
  smooth := (contMDiff_iff_contDiff.2
    ((chartLinear σ).contDiff.add contDiff_const)).contMDiffOn
  injOn := ((add_left_injective _).comp (injective_chartLinear h0 h1)).injOn
  immersed p _ := by
    rw [mfderiv_eq_fderiv, fderiv_chartPath]
    exact injective_chartLinear h0 h1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- The chart of the slab embeds space. -/
theorem isEmbeddingOn_slabChart : IsEmbeddingOn (𝓡 3) (slabChart (-1) 1) univ := by
  have e : chartPath 1 = slabChart (-1) 1 := by
    funext p
    rw [RibbonSkein.OtherBridge.slabChart_eq]
    simp [chartPath, chartLinear]
  exact e ▸ isEmbeddingOn_chartPath zero_le_one le_rfl

/-- **The graphs of a diagram in space and in the slab are isotopic.** -/
theorem isIsotopic_slabChart (R : D.Realisation) (Λ : D.graph.Labelling κ Coupon) :
    (R.embedded Λ isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty).IsIsotopic
      (R.embedded Λ isEmbeddingOn_slabChart (subset_univ _) D.not_isFree_empty) := by
  let f : ℝ → ℝ := Real.smoothTransition
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  have hψ : ∀ s, IsEmbeddingOn (𝓡 3) (chartPath (f s)) univ := fun s =>
    isEmbeddingOn_chartPath (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  let G := fun s => R.embedded Λ (hψ s) (subset_univ _) D.not_isFree_empty
  have hband : ∀ (r : Fin D.graph.ribbons),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞
        fun q : ℝ × ℝ => R.band (𝓡 3) (chartPath (f q.1)) r q.2 := by
    intro r
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        chartPath (f q.1) (D.strand r (dirParam (D.graph.dir r) q.2)) := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => D.strand r (dirParam (D.graph.dir r) q.2) :=
        ((D.strand_contDiff r).comp (contDiff_dirParam _)).comp contDiff_snd
      simp only [chartPath, chartLinear, add_apply,
        smul_apply]
      fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        chartLinear (f q.1) (R.side r (dirParam (D.graph.dir r) q.2)) := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => R.side r (dirParam (D.graph.dir r) q.2) :=
        ((R.side_contDiff r).comp (contDiff_dirParam _)).comp contDiff_snd
      simp only [chartLinear, add_apply, smul_apply]
      fun_prop
    have h3 := h1.contMDiff.prodMk h2.contMDiff
    rw [chartedSpaceSelf_prod] at h3
    refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3).congr fun q => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (chartPath (f q.1)) _ _ = _
    rw [mfderiv_eq_fderiv, fderiv_chartPath]
    rfl
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℝ =>
      chartPath (f q.1) (D.plaque c (shear (R.g c) q.2)) := by
    intro c
    refine contMDiff_iff_contDiff.2 ?_
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => D.plaque c (shear (R.g c) q.2) :=
      ((D.plaque_contDiff c).comp (contDiff_shear (R.isSquareShear.contDiff c))).comp contDiff_snd
    simp only [chartPath, chartLinear, add_apply,
      smul_apply]
    fun_prop
  have hsqR : ∀ s c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, R.coupon (hψ s) (subset_univ _) c q =
      chartPath (f s) (D.plaque c (shear (R.g c) q)) := fun s c q hq =>
    R.coupon_eq (hψ s) _ c ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq)
  have hstep : ClosedEmbeddedRibbonGraph.IsotopyStep (G 0) (G 1) := by
    refine ⟨fun i q => R.band (𝓡 3) (chartPath (f q.1)) (Realisation.loopIndex D i).1 q.2,
      fun i q => R.band (𝓡 3) (chartPath (f q.1)) (Realisation.edgeIndex D i).1 q.2,
      fun c q => chartPath (f q.1) (D.plaque c (shear (R.g c) q.2)), fun i => hband _,
      fun i => (hband _).contMDiffOn, hsq, fun s => ?_, fun i t => rfl, fun i t _ => rfl,
      fun c q hq => (hsqR 0 c q hq).symm, ?_⟩
    · exact ⟨G s, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun i t => rfl, fun i t _ => rfl, hsqR s⟩
    · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun i t => rfl, fun i t _ => rfl, hsqR 1⟩
  have e0 : chartPath (f 0) = Skein.ofCoords3 := by
    funext p
    simp [f, chartPath, chartLinear, Real.smoothTransition.zero]
  have e1 : chartPath (f 1) = slabChart (-1) 1 := by
    funext p
    rw [RibbonSkein.OtherBridge.slabChart_eq]
    simp [f, chartPath, chartLinear, Real.smoothTransition.one]
  have hG : ∀ {ψ ψ' : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : ψ = ψ')
      (hψ : IsEmbeddingOn (𝓡 3) ψ univ) (hψ' : IsEmbeddingOn (𝓡 3) ψ' univ),
      R.embedded Λ hψ (subset_univ _) D.not_isFree_empty =
        R.embedded Λ hψ' (subset_univ _) D.not_isFree_empty := by
    rintro ψ ψ' rfl _ _
    rfl
  rw [← hG e0 (hψ 0) isEmbeddingOn_ofCoords3, ← hG e1 (hψ 1) isEmbeddingOn_slabChart]
  exact Relation.EqvGen.rel _ _ hstep

end RibbonGraphB.Diagram.Realisation

end
