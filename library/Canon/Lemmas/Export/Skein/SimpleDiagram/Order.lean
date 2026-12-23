/-
Tangles over a simple multicurve with the ends in the clockwise order.
-/
import Canon.Lemmas.Export.Skein.ClockwiseOrder
import Canon.Lemmas.Export.Skein.SimpleDiagram.EndGap

/-!
# The order of the ends of a tangle over a simple multicurve

Over a simple multicurve in general position there is a tangle of vertical bands in which, at every
marked point, of two ends the one clockwise from the other is the lower one.  Two tangles over the
curves with the same order of the ends at every marked point are isotopic; so this tangle is unique
up to isotopy.

## Main results

* `Export.IsDiagramCurves.exists_tangle`: the tangle with the clockwise order.
* `Export.isotopicB_of_order`: the order of the ends determines the tangle.
* `Export.isotopicB_of_clockwise`: the clockwise order determines the tangle.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves _root_.Skein.MulticurveLink

/-- A finite set of points is totally disconnected. -/
theorem isTotallyDisconnected_of_finite {X : Type*} [TopologicalSpace X] [T1Space X] {s : Set X}
    (hs : s.Finite) : IsTotallyDisconnected s := fun _ ht hpre =>
  not_nontrivial_iff.1 fun h => hpre.infinite_of_nontrivial h (hs.subset ht)

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {M : Set S} {n : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S M}

/-- **The tangle with the clockwise order of its ends** over a simple multicurve in general
position: of two ends at a marked point the one clockwise from the other is the lower one. -/
theorem IsDiagramCurves.exists_tangle (hc : IsDiagramCurves c) (o : Manifold.Orientation (𝓡∂ 2) S)
    (hfin : M.Finite) (hb : M ⊆ (𝓡∂ 2).boundary S) :
    ∃ (T : MarkedTangle (𝓡∂ 2) M) (η : Fin n → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (η i) ∧ ((c i).loop = true → Function.Periodic (η i) 1)) ∧
      (∃ r > 0, T.1.1 = verticalBands (fun i => (c i).loop) (fun i => (c i).toFun) η r) ∧
      ∀ i j, (c i).loop = false → (c j).loop = false → ∀ b b',
        (c i).toFun (endParam b) = (c j).toFun (endParam b') →
        IsClockwiseFrom o ((c i).toFun (endParam b)) ((c i).outward (endParam b))
          ((c j).outward (endParam b')) → η i (endParam b) < η j (endParam b') := by
  choose σ hσ0 hσ using fun p : M => exists_isClockwiseFrom_iff o (hb p.2)
  let g : Fin n → Bool → ℝ := fun i b => if h : (c i).loop = false then
    σ ⟨_, apply_endParam_mem (c i) h b⟩ *
      (((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 1 /
        ((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 0) else 0
  have hg : ∀ i j b b', ∀ hi : (c i).loop = false, (c j).loop = false →
      (c i).toFun (endParam b) = (c j).toFun (endParam b') →
      g j b' = σ ⟨_, apply_endParam_mem (c i) hi b⟩ *
        (((c j).outward (endParam b') : EuclideanSpace ℝ (Fin 2)) 1 /
          ((c j).outward (endParam b') : EuclideanSpace ℝ (Fin 2)) 0) := fun i j b b' hi hj e => by
    simp only [g, dif_pos hj]
    congr 2
    exact Subtype.ext e.symm
  obtain ⟨r, hr⟩ := hc.exists_isVerticalSystem_endHeights (g := g) fun i j b b' hi hj hne e h => by
    rw [hg i i b b hi hi rfl, hg i j b b' hi hj e] at h
    exact hc.slope_ne hb hi hj e hne (mul_left_cancel₀ (hσ0 _) h)
  refine ⟨hr.tangle hb (isTotallyDisconnected_of_finite hfin), _,
    fun i => ⟨contDiff_endHeights, hr.periodic_height i⟩, ⟨r, hr.width_pos, hr.tangle_bands hb _⟩,
    fun i j hi hj b b' e h => ?_⟩
  rw [endHeights_endParam hi, endHeights_endParam hj, hg i i b b hi hi rfl, hg i j b b' hi hj e]
  exact (hσ ⟨_, apply_endParam_mem (c i) hi b⟩ _ _ (hc.outward_pos hb hi b)
    (hc.outward_pos hb hj b')).1 h

variable {T T' : MarkedTangle (𝓡∂ 2) M} {η η' : Fin n → ℝ → ℝ} {r r' : ℝ}

/-- **The order of the ends at the marked points determines a tangle** of vertical bands over a
simple multicurve up to isotopy. -/
theorem isotopicB_of_order (hfin : M.Finite) (hb : M ⊆ (𝓡∂ 2).boundary S) (hc : IsDiagramCurves c)
    (h : IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun) η r)
    (hT : T.1.1 = verticalBands (fun i => (c i).loop) (fun i => (c i).toFun) η r)
    (h' : IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun) η' r')
    (hT' : T'.1.1 = verticalBands (fun i => (c i).loop) (fun i => (c i).toFun) η' r')
    (hord : ∀ i j, (c i).loop = false → (c j).loop = false → ∀ b b',
      (c i).toFun (endParam b) = (c j).toFun (endParam b') →
      η i (endParam b) < η j (endParam b') → η' i (endParam b) < η' j (endParam b')) :
    T.IsotopicB T' := by
  have hM := isTotallyDisconnected_of_finite hfin
  rw [StatedTangle.ext_of_fst_eq (hT.trans (h.tangle_bands hb hM).symm),
    StatedTangle.ext_of_fst_eq (hT'.trans (h'.tangle_bands hb hM).symm)]
  refine h.isotopicB_of_order hb hM h' fun i j s hs t ht e hlt => ?_
  rcases hc.eq_or_ends hs ht e with ⟨rfl, rfl | ⟨hl, k, rfl⟩⟩ | ⟨hi, hj, b, b', rfl, rfl⟩
  · exact absurd hlt (lt_irrefl _)
  · have := (h.periodic_height i hl).int_mul k s
    rw [mul_one] at this
    exact absurd (this ▸ hlt) (lt_irrefl _)
  · exact hord i j hi hj b b' e hlt

/-- **The clockwise order determines a tangle** over a simple multicurve: two tangles in which, of
two ends at one marked point, the one clockwise from the other is the lower one are isotopic. -/
theorem isotopicB_of_clockwise (o : Manifold.Orientation (𝓡∂ 2) S) (hfin : M.Finite)
    (hb : M ⊆ (𝓡∂ 2).boundary S) (hc : IsDiagramCurves c)
    (h : IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun) η r)
    (hT : T.1.1 = verticalBands (fun i => (c i).loop) (fun i => (c i).toFun) η r)
    (h' : IsVerticalSystem (𝓡∂ 2) M (fun i => (c i).loop) (fun i => (c i).toFun) η' r')
    (hT' : T'.1.1 = verticalBands (fun i => (c i).loop) (fun i => (c i).toFun) η' r')
    (ho : ∀ ζ ∈ ({η, η'} : Set (Fin n → ℝ → ℝ)), ∀ i j, (c i).loop = false → (c j).loop = false →
      ∀ b b', (c i).toFun (endParam b) = (c j).toFun (endParam b') →
        IsClockwiseFrom o ((c i).toFun (endParam b)) ((c i).outward (endParam b))
          ((c j).outward (endParam b')) → ζ i (endParam b) < ζ j (endParam b')) :
    T.IsotopicB T' := by
  refine isotopicB_of_order hfin hb hc h hT h' hT' fun i j hi hj b b' e hlt => ?_
  obtain ⟨σ, hσ0, hσ⟩ := exists_isClockwiseFrom_iff o (hb (apply_endParam_mem (c i) hi b))
  have hne : (i, b) ≠ (j, b') := fun hij => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    exact lt_irrefl _ hlt
  have hi0 := hc.outward_pos hb hi b
  have hj0 := hc.outward_pos hb hj b'
  rcases (mul_right_injective₀ hσ0).ne (hc.slope_ne hb hi hj e hne) |>.lt_or_gt with h1 | h1
  · exact ho η' (by simp) i j hi hj b b' e ((hσ _ _ hi0 hj0).2 h1)
  · refine absurd (ho η (by simp) j i hj hi b' b e.symm ?_) hlt.not_gt
    rw [← e]
    exact (hσ _ _ hj0 hi0).2 h1

end Export
