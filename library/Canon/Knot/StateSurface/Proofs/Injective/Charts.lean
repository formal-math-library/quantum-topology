import Canon.Knot.StateSurface.Proofs.Injective.Edges
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Charts round the arcs over the boxes

Over a box the two arcs of the link are graphs over the axes, so shearing along the height gives
charts of space in which one arc is the axis, with few of the points under it.

## Main results

* `SkeinStructure.StateSurface.Drawing.isOpenEmbedding_boxLift`
* `SkeinStructure.StateSurface.Drawing.isOpenEmbedding_arcChart`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface

/-- An odd homeomorphism of the line onto a quarter of the unit interval about `0`. -/
def quarterLine (t : ℝ) : ℝ := (orderIsoIooNegOneOne ℝ t : ℝ) / 4

/-- The map takes values in the quarter interval. -/
theorem quarterLine_mem (t : ℝ) : quarterLine t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  obtain ⟨h1, h2⟩ := (orderIsoIooNegOneOne ℝ t).2
  constructor <;> rw [quarterLine] <;> linarith

/-- The map to the quarter interval is strictly increasing. -/
theorem strictMono_quarterLine : StrictMono quarterLine := fun a b hab => by
  have := (orderIsoIooNegOneOne ℝ).strictMono hab
  rw [← Subtype.coe_lt_coe] at this
  simp only [quarterLine]
  linarith

/-- The map to the quarter interval fixes `0`. -/
@[simp] theorem quarterLine_zero : quarterLine 0 = 0 := by
  simp [quarterLine, orderIsoIooNegOneOne, Set.codRestrict]

/-- The map to the quarter interval vanishes only at `0`. -/
theorem quarterLine_eq_zero {t : ℝ} : quarterLine t = 0 ↔ t = 0 :=
  ⟨fun h => strictMono_quarterLine.injective (h.trans quarterLine_zero.symm),
    fun h => h ▸ quarterLine_zero⟩

/-- The map to the quarter interval keeps signs. -/
theorem quarterLine_pos {t : ℝ} : 0 < quarterLine t ↔ 0 < t := by
  conv_lhs => rw [← quarterLine_zero]
  exact strictMono_quarterLine.lt_iff_lt

/-- The map to the quarter interval is an open embedding. -/
theorem isOpenEmbedding_quarterLine : IsOpenEmbedding quarterLine :=
  (Homeomorph.mulRight₀ (4 : ℝ)⁻¹ (by norm_num)).isOpenEmbedding.comp
    ((isOpen_Ioo.isOpenEmbedding_subtypeVal).comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)

namespace Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}

/-- Space over an open box is an open part of space. -/
theorem isOpenEmbedding_boxLift (d : Drawing L F V) (c : Fin C.numCrossings) :
    IsOpenEmbedding fun p : openSquare × ℝ => planeHeightHomeomorph (d.box c p.1, p.2) := by
  have hemb : IsEmbedding fun u : openSquare => d.box c u := by
    have hc : IsClosedEmbedding fun u : square => d.box c u := by
      have : CompactSpace square :=
        isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
      exact Continuous.isClosedEmbedding ((d.continuous_box c).comp continuous_subtype_val)
        (d.injOn_box c).injective
    exact hc.isEmbedding.comp (IsEmbedding.inclusion openSquare_subset)
  have hopen : IsOpenEmbedding fun u : openSquare => d.box c u := by
    refine ⟨hemb, ?_⟩
    rw [show range (fun u : openSquare => d.box c u) = d.box c '' openSquare from
      (image_eq_range _ _).symm]
    exact d.isOpen_image_box c
  exact planeHeightHomeomorph.isOpenEmbedding.comp (hopen.prodMap IsOpenEmbedding.id)

/-- The coordinates in a box and the offset over a graph, as functions on `ℂ × ℝ`. -/
def arcChart (d : Drawing L F V) (c : Fin C.numCrossings) (κ : ℝ × ℝ ≃ₜ ℝ × ℝ) (h : C(ℝ × ℝ, ℝ))
    (β : ℝ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box c (κ (quarterLine p.1.re, quarterLine p.2)),
    h (κ (quarterLine p.1.re, quarterLine p.2)) + β * quarterLine p.1.im)

/-- A sheared box is a chart. -/
theorem isOpenEmbedding_arcChart (d : Drawing L F V) (c : Fin C.numCrossings)
    {κ : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : C(ℝ × ℝ, ℝ)) {β : ℝ} (hβ : β ≠ 0)
    (hκ : ∀ v w, v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → w ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      κ (v, w) ∈ openSquare) :
    IsOpenEmbedding (d.arcChart c κ h β) := by
  let shear : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun q => (κ q.1, h (κ q.1) + β * q.2)
      invFun := fun q => (κ.symm q.1, β⁻¹ * (q.2 - h q.1))
      left_inv := fun q => by simp [hβ]
      right_inv := fun q => by simp [hβ]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let χ : ℂ × ℝ → (ℝ × ℝ) × ℝ := fun p =>
    (κ (quarterLine p.1.re, quarterLine p.2),
      h (κ (quarterLine p.1.re, quarterLine p.2)) + β * quarterLine p.1.im)
  have hχ : IsOpenEmbedding χ :=
    shear.isOpenEmbedding.comp (swap.isOpenEmbedding.comp
      (((isOpenEmbedding_quarterLine.prodMap isOpenEmbedding_quarterLine).prodMap
        isOpenEmbedding_quarterLine).comp
          (Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
  have hmem : ∀ p, (χ p).1 ∈ openSquare := fun p => hκ _ _ (quarterLine_mem _) (quarterLine_mem _)
  have hψ : IsOpenEmbedding fun p => ((⟨(χ p).1, hmem p⟩ : openSquare), (χ p).2) :=
    IsOpenEmbedding.of_comp _
      (((isOpen_Ioo.prod isOpen_Ioo).isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id) hχ
  exact (d.isOpenEmbedding_boxLift c).comp hψ

variable {d : Drawing L F V} {c : Fin C.numCrossings} {κ : ℝ × ℝ ≃ₜ ℝ × ℝ} {h : C(ℝ × ℝ, ℝ)}
  {β : ℝ}

/-- The box coordinates and the height of a point of an arc chart. -/
theorem arcChart_mem (hκ : ∀ v w, v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      w ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → κ (v, w) ∈ openSquare) (p : ℂ × ℝ) :
    d.arcChart c κ h β p ∈ d.aboveBox c ∧
      d.coord c (d.arcChart c κ h β p) = κ (quarterLine p.1.re, quarterLine p.2) ∧
      d.arcChart c κ h β p 2 =
        h (κ (quarterLine p.1.re, quarterLine p.2)) + β * quarterLine p.1.im := by
  have hu := hκ _ _ (quarterLine_mem p.1.re) (quarterLine_mem p.2)
  have hg : groundPoint (d.arcChart c κ h β p) =
      d.box c (κ (quarterLine p.1.re, quarterLine p.2)) :=
    (groundPoint_planeHeightHomeomorph _).1
  exact ⟨⟨_, hu, hg.symm⟩, coord_eq (openSquare_subset hu) hg,
    (groundPoint_planeHeightHomeomorph _).2⟩

end Drawing

end SkeinStructure.StateSurface
