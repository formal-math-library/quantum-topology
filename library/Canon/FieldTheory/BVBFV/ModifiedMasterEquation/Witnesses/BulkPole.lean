/-
Two bulk vertices meeting at the boundary of the half line with a pole.
-/
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation

/-!
# A boundary face of two bulk vertices without a limit

The propagator `(x + x')⁻¹` between two bulk points of the half line vanishes on boundary points, so
the faces of one bulk vertex have limits, while those of two vertices joined by three edges grow
like the inverse square of the scale.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.BulkPoleExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- The half line with a propagator that has a pole where two bulk points reach the boundary
together and vanishes when one of them is on it. -/
@[reducible] def bulkPoleData : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := ∅
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if 0 < p.1.1 0 ∧ 0 < p.2.1 0 then (p.1.1 0 + p.2.1 0)⁻¹ else 0)

/-- A collapsing bulk point is at `t` times its relative position. -/
theorem collapseBulk_bulkPole (y : Dot) {t : ℝ} (ht : 0 < t) (r : EuclideanSpace ℝ (Fin (0 + 1)))
    (hr : 0 < r 0) : (collapseBulk bulkPoleData y t 0 r).1 0 = t * r 0 := by
  have h : collapseBulk bulkPoleData y t 0 r = (𝓡∂ (0 + 1)).symm (t • r) := by
    simp only [collapseBulk, extChartAt, chartAt_self_eq, mfld_simps]
    congr 1
    rw [show horizontalPart r = 0 from Subsingleton.elim _ _]
    erw [map_zero]
    ext i
    fin_cases i
    show ((0 : Ray).1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 +
      t * (r 0 * (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 + 0) = t * r 0
    simp
    rfl
  rw [h, symm_apply_zero (le_of_lt (by simpa using mul_pos ht hr))]
  simp

set_option maxHeartbeats 800000 in
-- the factors of the face are unfolded
/-- Two bulk vertices are needed: the faces of the two monomials joined along their three edges
have no limit where they reach the boundary together. -/
theorem not_boundaryFacesAreSmooth (oN : Manifold.Orientation (𝓡 0) Dot) :
    ¬ BoundaryFacesAreSmooth pairInteraction bulkPoleData oN := by
  intro h
  let τ : Fin (1 + 1) → pairInteraction.Monomial := ![false, true]
  let P : HalfEdge pairInteraction bulkPoleData τ [] →
      Option (HalfEdge pairInteraction bulkPoleData τ []) := fun g =>
    (insertionList pairInteraction bulkPoleData τ []).find? fun g' => g'.field = g.field.swap
  have hfacts : (∀ g g', P g = some g' → P g' = some g ∧ g'.field = g.field.swap ∧
      g.elim Sigma.fst (fun e => (Fin.elim0 (show Fin 0 from e.1) : Fin (1 + 1))) ≠
        g'.elim Sigma.fst (fun e => (Fin.elim0 (show Fin 0 from e.1) : Fin (1 + 1)))) ∧
      ∀ g, P g = none → g.field = Sum.inl 3 :=
    ⟨by decide +kernel, by decide +kernel⟩
  have hP : IsCollapsedGraph pairInteraction bulkPoleData τ [] false P := by
    refine ⟨fun g g' e => ?_, fun g e => ⟨3, hfacts.2 g e⟩⟩
    obtain ⟨h1, h2, h3⟩ := hfacts.1 g g' e
    refine ⟨h1, ?_, fun a a' ha ha' => by subst ha ha'; exact h3⟩
    cases hf : g.field with
    | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
    | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩
  have hlim := ((h false 1 τ [] P (fun x hx => by simp at hx) hP).1 0 0 ![]).1
  have hne : (volume.restrict (relativeDomain (n := 0) (k' := 1) 0)) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    intro h0
    have hopen : IsOpen {w : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)) | 1 < w 0 0} :=
      isOpen_lt continuous_const (by fun_prop)
    have hpos : 0 < (volume : Measure (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))))
        {w | 1 < w 0 0} := by
      rw [volume_pi]
      exact hopen.measure_pos _ ⟨fun _ => EuclideanSpace.single 0 2, by simp⟩
    have hbig : (volume : Measure (ConfigurationVector 0 1 0))
        {u : ConfigurationVector 0 1 0 | 1 < u.1 0 0} ≠ 0 := by
      rw [show {u : ConfigurationVector 0 1 0 | 1 < u.1 0 0} =
          {w : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)) | 1 < w 0 0} ×ˢ
            (Set.univ : Set (Fin 0 → Dot)) from by ext; simp,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp [volume_pi] at hpos ⊢
      exact hpos.ne'
    refine hbig (measure_mono_null (fun u hu => (?_ : u ∈ relativeDomain (n := 0) (k' := 1) 0)) h0)
    refine ⟨fun v => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim v 0]; exact lt_trans one_pos hu
    · intro a b hab
      have e := congrArg (fun e : EuclideanSpace ℝ (Fin (0 + 1)) => e 0) hab
      have hu' : (1 : ℝ) < u.1 0 0 := hu
      fin_cases a <;> fin_cases b <;> simp [boundaryRelative] at e ⊢ <;> linarith
    · exact Function.injective_of_subsingleton _
  have hr := ae_restrict_mem (μ := (volume : Measure (ConfigurationVector 0 1 0)))
    (s := relativeDomain (n := 0) (k' := 1) 0) (by
      have : relativeDomain (n := 0) (k' := 1) 0 =
          {u | 0 < u.1 0 0} ∩ {u | u.1 0 0 ≠ 1} := by
        ext u
        simp [relativeDomain, boundaryRelative, Fin.forall_fin_one,
          Function.Injective, Fin.forall_fin_two]
        intro _
        constructor
        · intro hi e
          exact hi.1 (PiLp.ext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; simp [e])
        · intro hne
          exact ⟨fun e => hne (by simp [← e]), fun e => hne (by simp [e])⟩
      rw [this]
      exact ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_ne_fun (by fun_prop) continuous_const)).measurableSet)
  have : (ae (volume.restrict (relativeDomain (n := 0) (k' := 1)
      (boundaryCount bulkPoleData ([] : List (bulkPoleData.variables (Fin 4)).Point))))).NeBot :=
    ae_neBot.2 hne
  obtain ⟨u, ⟨c, hc⟩, hu⟩ := (hlim.and hr).exists
  have hu0 : 0 < u.1 0 0 := hu.1 0
  refine not_tendsto_atTop_of_tendsto_nhds hc.neg ?_
  have hgrow : Filter.Tendsto (fun t : ℝ => ((1 + u.1 0 0) ^ 3)⁻¹ * (t⁻¹ * t⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (tendsto_inv_nhdsGT_zero.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero).const_mul_atTop (by positivity)
  refine hgrow.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  show _ = -(boundaryFaceIntegrand pairInteraction bulkPoleData [] τ P (0 : Dot) ![] t u)
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero,
    wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
  have e0 := collapseBulk_bulkPole (0 : Dot) ht (EuclideanSpace.single 0 1) (by simp)
  have e1 := collapseBulk_bulkPole (0 : Dot) ht (u.1 0) hu0
  show _ = -((1 : ℝ) * (((show (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
      EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
          (collapsePoints (rayData Set.univ) (0 : Dot) t z).1 1)
        ((0 : EuclideanSpace ℝ (Fin 0)), (show ConfigurationVector 0 1 0 from u)))
      ((0 : EuclideanSpace ℝ (Fin 0)),
        ((Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin (0 + 1)) (-1 : ℝ)) :
          Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))), (0 : Fin 0 → EuclideanSpace ℝ (Fin 0))))) 0 *
    ((if 0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0 ∧
        0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0 then
      ((collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0 +
        (collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0)⁻¹ else 0) *
    ((if 0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0 ∧
        0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0 then
      ((collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0 +
        (collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0)⁻¹ else 0) *
    ((if 0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0 ∧
        0 < (collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0 then
      ((collapseBulk bulkPoleData (0 : Dot) t 0 (u.1 0)).1 0 +
        (collapseBulk bulkPoleData (0 : Dot) t 0 (EuclideanSpace.single 0 1)).1 0)⁻¹ else 0) * 1)))))
  rw [mfderiv_collapseBulk_second t ht _ u hu0, e0, e1]
  have ht' : (0 : ℝ) < t := ht
  simp [ht', hu0]
  field_simp
  ring

end BVBFV.BulkPoleExample

end
