/-
Maps of doubles over maps of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetLift

/-!
# The sheet-keeping map over a map of sheets

A map of world sheets gives a map of their doubles which keeps the sheets.  It keeps the signs of
`t` where the map keeps the boundary, and it is continuous where the map is.

## Main definitions

* `DefectTQFT.FRS.Double.liftMap D E ξ`: the map.

## Main results

* `DefectTQFT.FRS.Double.continuousWithinAt_liftMap`: continuity.
* `DefectTQFT.FRS.Double.eventually_over_liftMap`: over a local diffeomorphism it keeps the signs.
-/

open CategoryTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A} (D : Double X) (E : Double Y)
  (ξ : Y.carrier → X.carrier)

theorem snd_eq_zero_iff_mem_boundary (s : D.surface.surface.carrier) :
    (D.incl s).2 = 0 ↔ (D.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier := by
  have h : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
    (D.range_incl ▸ mem_range_self s : D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1})
  rw [← D.isBoundaryDefining.eq_zero_iff, ← h, sq_eq_zero_iff]

theorem height_eq_zero_of_boundary {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier) :
    D.height x = 0 :=
  (D.isBoundaryDefining.eq_zero_iff x).2 hx

/-- The map over `ξ` which keeps the sheets. -/
def liftMap (s : E.surface.surface.carrier) : D.surface.surface.carrier :=
  D.sheetLift (decide (0 ≤ (E.incl s).2)) (ξ (E.incl s).1)

theorem incl_liftMap_fst (s : E.surface.surface.carrier) :
    (D.incl (D.liftMap E ξ s)).1 = ξ (E.incl s).1 := by
  simp [liftMap]

/-- Where `ξ` keeps the boundary the signs are kept. -/
theorem sign_liftMap {s : E.surface.surface.carrier}
    (h : ξ (E.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier ↔
      (E.incl s).1 ∈ (𝓡∂ 2).boundary Y.carrier) :
    SignType.sign (D.incl (D.liftMap E ξ s)).2 = SignType.sign (E.incl s).2 := by
  by_cases hb : ξ (E.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier
  · rw [(E.snd_eq_zero_iff_mem_boundary s).2 (h.1 hb)]
    simp [liftMap, D.height_eq_zero_of_boundary hb]
  · have hint : ξ (E.incl s).1 ∈ (𝓡∂ 2).interior X.carrier := by
      rwa [← ModelWithCorners.compl_boundary, mem_compl_iff]
    have hroot := Real.sqrt_pos.2 (D.height_pos hint)
    have hne : (E.incl s).2 ≠ 0 := fun e => hb (h.2 ((E.snd_eq_zero_iff_mem_boundary s).1 e))
    rw [liftMap, D.incl_sheetLift]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [decide_eq_false hneg.not_ge, sign_neg hneg, sign_neg]
      simpa [side] using hroot
    · rw [decide_eq_true hpos.le, sign_pos hpos, sign_pos]
      simpa [side] using hroot

/-- Over an interior point the map carries the lift to the lift to the same sheet. -/
theorem liftMap_sheetLift (b : Bool) {y : Y.carrier} (hy : y ∈ (𝓡∂ 2).interior Y.carrier) :
    D.liftMap E ξ (E.sheetLift b y) = D.sheetLift b (ξ y) := by
  rw [liftMap]
  have hroot := Real.sqrt_pos.2 (E.height_pos hy)
  congr 1
  · cases b <;> simp [side, hroot, hroot.le]
  · simp

/-- The map is continuous where `ξ` is, if it carries the boundary to the boundary there. -/
theorem continuousWithinAt_liftMap {W : Set Y.carrier} {s : E.surface.surface.carrier}
    (hc : ContinuousWithinAt ξ W (E.incl s).1)
    (hb : (E.incl s).1 ∈ (𝓡∂ 2).boundary Y.carrier →
      ξ (E.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier) :
    ContinuousWithinAt (D.liftMap E ξ) ((fun y => (E.incl y).1) ⁻¹' W) s := by
  have hemb := (D.incl.continuous.isClosedEmbedding D.injective_incl).isEmbedding
  rw [hemb.isInducing.continuousWithinAt_iff]
  have hπ : Continuous fun y => (E.incl y).1 := continuous_fst.comp E.incl.continuous
  have h1 : ContinuousWithinAt (fun y => ξ (E.incl y).1) ((fun y => (E.incl y).1) ⁻¹' W) s :=
    ContinuousWithinAt.comp (f := fun y => (E.incl y).1) hc hπ.continuousWithinAt fun _ hy => hy
  have hroot : ContinuousWithinAt (fun y => Real.sqrt (D.height (ξ (E.incl y).1)))
      ((fun y => (E.incl y).1) ⁻¹' W) s :=
    (D.isBoundaryDefining.contMDiff.continuous.continuousAt.comp_continuousWithinAt h1).sqrt
  have hval : D.incl ∘ D.liftMap E ξ = fun y => (ξ (E.incl y).1,
      side (decide (0 ≤ (E.incl y).2)) * Real.sqrt (D.height (ξ (E.incl y).1))) :=
    funext fun y => D.incl_sheetLift _ _
  rw [hval]
  refine h1.prodMk ?_
  rcases eq_or_ne (E.incl s).2 0 with h0 | h0
  · have hz : Real.sqrt (D.height (ξ (E.incl s).1)) = 0 := by
      rw [D.height_eq_zero_of_boundary (hb ((E.snd_eq_zero_iff_mem_boundary s).1 h0)),
        Real.sqrt_zero]
    rw [ContinuousWithinAt, hz, mul_zero]
    refine squeeze_zero_norm (fun y => ?_) (hz ▸ hroot.tendsto)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    cases decide (0 ≤ (E.incl y).2) <;> simp [side]
  · refine ContinuousWithinAt.mul ?_ hroot
    refine (continuousWithinAt_const (b := side (decide (0 ≤ (E.incl s).2)))).congr_of_eventuallyEq
      ?_ rfl
    have hcs : ContinuousAt (fun y => (E.incl y).2) s :=
      (continuous_snd.comp E.incl.continuous).continuousAt
    refine mem_nhdsWithin_of_mem_nhds ?_
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · filter_upwards [hcs.eventually (gt_mem_nhds hneg)] with y hy
      simp [hy.not_ge, hneg.not_ge]
    · filter_upwards [hcs.eventually (lt_mem_nhds hpos)] with y hy
      simp [hy.le, hpos.le]

/-- Near a point over which `ξ` is a local diffeomorphism the map lies over it and keeps the
signs. -/
theorem eventually_over_liftMap {s : E.surface.surface.carrier}
    (hξ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ξ (E.incl s).1) :
    ∀ᶠ y in 𝓝 s, (D.incl (D.liftMap E ξ y)).1 = ξ (E.incl y).1 ∧
      SignType.sign (D.incl (D.liftMap E ξ y)).2 = SignType.sign (E.incl y).2 := by
  obtain ⟨Φ, hsΦ, hΦ⟩ := hξ
  have hπ : ContinuousAt (fun y => (E.incl y).1) s :=
    (continuous_fst.comp E.incl.continuous).continuousAt
  filter_upwards [hπ.eventually (Φ.open_source.mem_nhds hsΦ)] with y hy
  exact ⟨D.incl_liftMap_fst E ξ y, D.sign_liftMap E ξ
    ((show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ξ (E.incl y).1 from
      ⟨Φ, hy, hΦ⟩).isBoundaryPoint_iff (by simp)).symm⟩

end DefectTQFT.FRS.Double

end
