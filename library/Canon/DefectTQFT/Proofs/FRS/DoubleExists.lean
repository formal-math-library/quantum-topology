/-
Every oriented world sheet has a double.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.DefectTQFT.Proofs.FRS.DoubleExists.Surface
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift

/-!
# Doubles of world sheets exist

The surface is the level `t² = η` of an equation of the boundary.  The classes which extend to the
region `t² ≤ η` form a Lagrangian subspace, because the region is a bordism from the empty
surface.  Over a bulk insertion the framings are the lifts of `± u` for a vector `u` which
completes the germ to a positive basis, over a boundary insertion the framing is vertical.

## Main results

* `DefectTQFT.FRS.Double.nonempty`: every world sheet has a double.
* `DefectTQFT.FRS.IsDoubling.isLagrangianB_regionClasses`: the Lagrangian subspace.
-/

open CategoryTheory MonoidalCategory Set Function Filter Manifold AlgebraicTopology
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace IsDoubling

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 2) X} {η : X → ℝ}
  {S : BordismB.ClosedOrientedManifold 2} {ι : C(S.carrier, X × ℝ)}

/-- The classes of a double which extend to the region below it are a Lagrangian subspace. -/
theorem isLagrangianB_regionClasses (D : IsDoubling oX η S ι) :
    S.IsLagrangianB (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨fun s => ⟨ι s, (D.incl_level s).le⟩, ι.continuous.subtype_mk _⟩ :
        C(S.carrier, {p : X × ℝ // p.2 ^ 2 ≤ η p.1})))) := by
  obtain ⟨W, e, he, hinj, -, hrange, hout⟩ := D.exists_regionBordism
  set j : C(S.carrier, {p : X × ℝ // p.2 ^ 2 ≤ η p.1}) :=
    ⟨fun s => ⟨ι s, (D.incl_level s).le⟩, ι.continuous.subtype_mk _⟩
  let e' : W.carrier → {p : X × ℝ // p.2 ^ 2 ≤ η p.1} :=
    fun z => ⟨e z, hrange.subset (mem_range_self z)⟩
  have he' : Bijective e' := ⟨fun a b h => hinj (congrArg Subtype.val h), fun p => by
    obtain ⟨z, hz⟩ := hrange.superset p.2
    exact ⟨z, Subtype.ext hz⟩⟩
  let Φ : W.carrier ≃ₜ {p : X × ℝ // p.2 ^ 2 ≤ η p.1} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e' he')
      (he.continuous.subtype_mk fun z => hrange.subset (mem_range_self z))
  have hj : LinearMap.range (singularCohomologyB.map ℝ ℝ 1 j) =
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd) := by
    have h := singularCohomologyB.map_range_eq_of_homeomorph (K := ℝ) (ContinuousMap.id S.carrier)
      W.outEnd j Φ (ContinuousMap.ext fun s => Subtype.ext (hout s).symm) ℝ 1
    rwa [singularCohomologyB.map_id, Submodule.map_id] at h
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier :=
    BordismB.ExtendedSurface.isEmpty_surface_empty
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
    (X := (BordismB.ClosedOrientedManifold.empty 2).carrier) 1
  obtain ⟨β, hβ, hL⟩ := BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty
    (BordismB.ClosedOrientedManifold.empty 2) ⊥
  have hpush : W.pushLagrangian ⊥ = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 j) := by
    rw [BordismB.pushLagrangian, hj, ← Submodule.map_top]
    exact congrArg _ (Submodule.eq_top_iff'.2 fun x => Subsingleton.elim _ _)
  refine ⟨S.otherCupForm, S.isIntersectionForm_otherCupForm, ?_⟩
  rw [← hpush]
  exact BordismB.isLagrangianB_pushLagrangian W hβ S.isIntersectionForm_otherCupForm hL

omit [T2Space X] [CompactSpace X] in
/-- At the seam some tangent vector of the double is vertical and points upwards. -/
theorem exists_vertical (D : IsDoubling oX η S ι) {s : S.carrier} (hs : (ι s).2 = 0) :
    ∃ w : TangentSpace (𝓡 2) s, mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) s w = 0 ∧
      rateAlong (fun z => (ι z).2) s w = 1 := by
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) s
  let τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (ι z).2) s
  have hb : (ι s).1 ∈ (𝓡∂ 2).boundary X := (D.isBoundaryDefining.eq_zero_iff _).1 (by
    rw [← D.incl_level s, hs]
    exact zero_pow two_ne_zero)
  have hP : ¬ Surjective P := fun h => D.isBoundaryDefining.mfderiv_ne_zero _ hb
    (ContinuousLinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := h v
      exact (mfderiv_height_eq D.isBoundaryDefining.contMDiff D.contMDiff_incl D.incl_level s
        w).trans (by rw [hs, mul_zero, zero_mul]; rfl))
  have hP' : ¬ Function.Injective P := fun h =>
    hP ((LinearMap.injective_iff_surjective (f := P.toLinearMap)).1 h)
  obtain ⟨w, hw, hw0⟩ : ∃ w, P w = 0 ∧ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP' ((injective_iff_map_eq_zero P).2 h)
  have hτ : τ w ≠ 0 := fun h => hw0 (D.injective_mfderiv_incl s
    ((mfderiv_incl_apply D.contMDiff_incl s w).trans
      ((Prod.ext hw h : ((P w, τ w) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0).trans
        (map_zero _).symm)))
  refine ⟨(τ w)⁻¹ • w, ?_, ?_⟩
  · show P ((τ w)⁻¹ • w) = 0
    rw [map_smul, hw, smul_zero]
  · show τ ((τ w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hτ]

end IsDoubling

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- **Every oriented world sheet has a double.** -/
theorem Double.nonempty (X : WorldSheet k A) : Nonempty (Double X) := by
  classical
  obtain ⟨η, S, ι, D⟩ := exists_isDoubling X.orientation
  have hη := D.isBoundaryDefining
  have hbulk : ∀ b, 0 < η (X.bulkPt b) := fun b => (hη.nonneg _).lt_of_ne fun h =>
    (disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary) (X.bulkPt_interior b))
      ((hη.eq_zero_iff _).1 h.symm)
  choose u hu hu' using fun b => exists_isPositivePair X.orientation (X.bulkPt b)
    (X.bulkVec_ne_zero b)
  have hptB : ∀ i : X.Bulk × Bool, ∃ s, ι s =
      (X.bulkPt i.1, (if i.2 then 1 else -1) * Real.sqrt (η (X.bulkPt i.1))) := fun i =>
    D.range_incl.superset (show ((if i.2 then (1 : ℝ) else -1) *
        Real.sqrt (η (X.bulkPt i.1))) ^ 2 = η (X.bulkPt i.1) by
      rw [mul_pow, Real.sq_sqrt (hη.nonneg _)]
      rcases i.2 <;> simp)
  choose sB hsB using hptB
  have hptE : ∀ b, ∃ s, ι s = (X.bdryPt b, 0) := fun b => D.range_incl.superset
    (show (0 : ℝ) ^ 2 = η (X.bdryPt b) by
      rw [(hη.eq_zero_iff _).2 (X.bdryPt_boundary b), zero_pow two_ne_zero])
  choose sE hsE using hptE
  have hne : ∀ i, (ι (sB i)).2 ≠ 0 := fun i => by
    rw [hsB]
    exact mul_ne_zero (by split_ifs <;> norm_num) (Real.sqrt_pos.2 (hbulk _)).ne'
  have hvecB : ∀ i : X.Bulk × Bool, ∃ w : TangentSpace (𝓡 2) (sB i),
      tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) (sB i) w) =
        (if i.2 then (1 : ℝ) else -1) • tangentCoord (u i.1) := fun i =>
    (bijective_mfderiv_fst_of_ne_zero hη.contMDiff D.contMDiff_incl D.injective_mfderiv_incl
      D.incl_level (hne i)).2 _
  choose wB hwB using hvecB
  choose wE hwE hrE using fun b => D.exists_vertical (s := sE b) (by rw [hsE])
  let σ : X.Bdry → ℝ := fun b =>
    if IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) then 1 else -1
  have hu0 : ∀ b, u b ≠ 0 := fun b h => by
    obtain ⟨s, -, hs⟩ := exists_sign_isPositivePair X.orientation (X.bulkPt b)
    have := (hs _ _).1 (hu b)
    simp [h, area, tangentCoord_zero] at this
  have hB0 : ∀ i, wB i ≠ 0 := fun i h => hu0 i.1 (by
    have h1 := hwB i
    rw [h, map_zero, tangentCoord_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (by split_ifs <;> norm_num))
  have hE0 : ∀ b, σ b • wE b ≠ 0 := fun b => smul_ne_zero
    (by simp only [σ]; split_ifs <;> norm_num) fun h => by
      have h1 := hrE b
      rw [h, rateAlong, map_zero] at h1
      exact (zero_ne_one : (0 : ℝ) ≠ 1) h1
  have hσrate : ∀ b, rateAlong (fun z => (ι z).2) (sE b) (σ b • wE b) = σ b := fun b => by
    refine (map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (ι z).2) (sE b)) (σ b) (wE b)).trans ?_
    show σ b * rateAlong (fun z => (ι z).2) (sE b) (wE b) = σ b
    rw [hrE b, mul_one]
  let mark : (X.Bulk × Bool) ⊕ X.Bdry → DGGPR.MarkedPoint C S := fun
    | .inl i => ⟨sB i, false, wB i, hB0 i, if i.2 then X.bulkLeft i.1 else X.bulkRight i.1⟩
    | .inr b => ⟨sE b, false, σ b • wE b, hE0 b, X.bdryColour b⟩
  have hdisj : ∀ i b, (ι (sB i)).1 ≠ (ι (sE b)).1 := fun i b h => by
    rw [hsB, hsE] at h
    exact (disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary) (X.bulkPt_interior i.1))
      (show X.bulkPt i.1 ∈ _ from (show X.bulkPt i.1 = X.bdryPt b from h) ▸ X.bdryPt_boundary b)
  have hmark : Injective fun i => (mark i).pt := by
    rintro (⟨b, a⟩ | b) (⟨b', a'⟩ | b') (h : _ = _)
    · have h1 := (hsB (b, a)).symm.trans ((congrArg ι h).trans (hsB (b', a')))
      have hb : b = b' := X.bulkPt_injective (Prod.ext_iff.1 h1).1
      subst hb
      have h2 := mul_right_cancel₀ (Real.sqrt_pos.2 (hbulk b)).ne' (Prod.ext_iff.1 h1).2
      cases a <;> cases a' <;> first | rfl | norm_num at h2
    · exact absurd (congrArg (fun s => (ι s).1) h) (hdisj _ _)
    · exact absurd (congrArg (fun s => (ι s).1) h).symm (hdisj _ _)
    · rw [X.bdryPt_injective
        (Prod.ext_iff.1 ((hsE b).symm.trans ((congrArg ι h).trans (hsE b')))).1]
  refine ⟨{
    height := η
    isBoundaryDefining := hη
    surface :=
      { surface := S
        lagrangian := _
        isLagrangian := D.isLagrangianB_regionClasses
        marks := range mark
        finite_marks := finite_range mark
        injOn_pt := ?_ }
    incl := ι
    contMDiff_incl := D.contMDiff_incl
    injective_incl := D.injective_incl
    injective_mfderiv_incl := D.injective_mfderiv_incl
    range_incl := D.range_incl
    upper_orientation := D.upper_orientation
    lower_orientation := D.lower_orientation
    lagrangian_eq := rfl
    marks_bulk := ?_
    marks_bulk_opposite := ?_
    marks_bdry := ?_
    marks_over := ?_ }⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ h
    exact congrArg mark (hmark h)
  · intro b above
    refine ⟨mark (.inl (b, above)), ⟨.inl (b, above), rfl⟩, hsB (b, above), rfl, rfl, ?_⟩
    have hcoord := hwB (b, above)
    cases above <;>
      simp only [Bool.false_eq_true, if_false, if_true, neg_smul, one_smul] at hcoord ⊢
    · exact Eq.mpr (congrArg (fun z : EuclideanSpace ℝ (Fin 2) =>
        IsPositivePair X.orientation (X.bulkPt b) (X.bulkVec b) z) hcoord) (hu' b)
    · exact Eq.mpr (congrArg (fun z : EuclideanSpace ℝ (Fin 2) =>
        IsPositivePair X.orientation (X.bulkPt b) z (X.bulkVec b)) hcoord) (hu b)
  · rintro b _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ hi hi' hpos hneg
    rcases i with ⟨c, a⟩ | c
    rotate_left
    · exact absurd hpos (by rw [show ι (mark (.inr c)).pt = _ from hsE c]; exact lt_irrefl _)
    rcases i' with ⟨c', a'⟩ | c'
    rotate_left
    · exact absurd hneg (by rw [show ι (mark (.inr c')).pt = _ from hsE c']; exact lt_irrefl _)
    obtain rfl : c = b := X.bulkPt_injective ((congrArg Prod.fst (hsB (c, a))).symm.trans hi)
    obtain rfl : c' = c := X.bulkPt_injective ((congrArg Prod.fst (hsB (c', a'))).symm.trans hi')
    have hs := Real.sqrt_pos.2 (hbulk c')
    rw [show ι (mark (.inl (c', a))).pt = _ from hsB (c', a)] at hpos
    rw [show ι (mark (.inl (c', a'))).pt = _ from hsB (c', a')] at hneg
    cases a <;> cases a' <;>
      simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul] at hpos hneg <;>
      try linarith
    refine ⟨1, one_pos, ?_⟩
    show tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) _ (wB (c', false))) =
      -1 • tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) _ (wB (c', true)))
    rw [hwB, hwB]
    simp
  · intro b
    refine ⟨mark (.inr b), ⟨.inr b, rfl⟩, hsE b, rfl, rfl, ?_, fun h => ?_, fun h => ?_⟩
    · show mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) (sE b) (σ b • wE b) = 0
      rw [map_smul, hwE, smul_zero]
    · show 0 < rateAlong (fun z => (ι z).2) (sE b) (σ b • wE b)
      rw [hσrate, show σ b = 1 from if_pos h]
      exact one_pos
    · show rateAlong (fun z => (ι z).2) (sE b) (σ b • wE b) < 0
      rw [hσrate, show σ b = -1 from if_neg h]
      norm_num
  · rintro _ ⟨⟨c, a⟩ | c, rfl⟩
    · exact Or.inl ⟨c, (congrArg Prod.fst (hsB (c, a))).symm⟩
    · exact Or.inr ⟨c, (congrArg Prod.fst (hsE c)).symm⟩

end DefectTQFT.FRS

end
