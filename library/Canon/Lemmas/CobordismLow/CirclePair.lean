import Canon.Lemmas.CobordismLow.CircleTwist
import Canon.Lemmas.CobordismLow.Pieces
import Canon.Lemmas.CobordismLow.Sum
import Canon.Lemmas.CobordismLow.Companions.StructureRelabellings

/-!
# Pairs of framed circles

The cylinder on the framed circle is connected, so a diffeomorphism of a disjoint union of two
such cylinders that is the identity far up keeps each of them in its summand: where two unions of
cylinders on circles are equivalent, their first summands are.

## Main results

* `CobordismLow.TwistedCylinder.isEquivalent_of_disjUnion_circles`
-/

open Set

noncomputable section

namespace CobordismLow.TwistedCylinder

/-- The circle cylinder is connected. -/
theorem isPreconnected_cylinderSet : IsPreconnected cylinderSet := by
  let c : ℝ × ℝ → SurfaceSpace := fun v ↦ (v.1, (2 + Real.cos v.2, Real.sin v.2 • axis 0))
  have hc : range c = cylinderSet := by
    refine Subset.antisymm (range_subset_iff.2 fun v ↦ ⟨?_, by simp only [c, axisCoord_smul_axis]⟩)
      fun q hq ↦ ?_
    · simp only [c, axisCoord_smul_axis]
      linear_combination Real.sin_sq_add_cos_sq v.2
    · set z : ℂ := ⟨q.2.1 - 2, axisCoord 0 q.2.2⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [z, ← sq, hq.1, Real.sqrt_one]
      refine ⟨(q.1, Complex.arg z), Prod.ext rfl (Prod.ext ?_ ?_)⟩
      · have := Complex.norm_mul_cos_arg z
        simp only [hz, one_mul] at this
        simp [c, this, z]
      · have := Complex.norm_mul_sin_arg z
        simp only [hz, one_mul] at this
        simpa [c, this, z] using hq.2.symm
  rw [← hc]
  exact (isConnected_range (by fun_prop)).isPreconnected

/-- A connected part of a union lies in one summand. -/
theorem firstCoord_eq_of_isPreconnected {A B : FramedSurface} {C : Set SurfaceSpace}
    (hC : IsPreconnected C) (hCS : C ⊆ (A.disjUnion B).carrier) {p q : SurfaceSpace} (hp : p ∈ C)
    (hq : q ∈ C) : firstCoord p.2.2 = firstCoord q.2.2 := by
  have hval : ∀ r ∈ C, firstCoord r.2.2 = 0 ∨ firstCoord r.2.2 = 1 := fun r hr ↦ by
    rcases hCS hr with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> simp [surfaceTag, firstCoord_pointTag]
  have hno : ∀ a ∈ C, ∀ b ∈ C, firstCoord a.2.2 = 0 → firstCoord b.2.2 = 1 → False := by
    intro a ha b hb h₀ h₁
    obtain ⟨r, hr, hr'⟩ := hC.intermediate_value ha hb
      (f := fun x ↦ firstCoord x.2.2) (by fun_prop) (show (1 / 2 : ℝ) ∈ Icc _ _ by
        rw [h₀, h₁]
        norm_num)
    rcases hval r hr with h | h <;> norm_num [h] at hr'
  rcases hval p hp with h | h <;> rcases hval q hq with h' | h' <;> rw [h, h']
  · exact (hno p hp q hq h h').elim
  · exact (hno q hq p hp h' h).elim

/-- Where two unions of cylinders on circles are equivalent, the first of the two are. -/
theorem isEquivalent_of_disjUnion_circles {S S' T T' : FramedSurface}
    (hS : S.carrier = cylinderSet) (hT : T.carrier = cylinderSet)
    (h : (S.disjUnion T).IsEquivalent (S'.disjUnion T')) : S.IsEquivalent S' := by
  set U : Set SurfaceSpace := {q | firstCoord q.2.2 < 1 / 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hU0 : ∀ p, surfaceTag 0 p ∈ U := fun p ↦ by
    simp [U, surfaceTag, firstCoord_pointTag]
  set E : FramedSurface := (FramedBordism.id FramedPoints.empty).toSurface
  have hE : E.carrier = ∅ := by
    ext q
    simp [E, FramedPoints.sheet, FramedPoints.empty]
  have key : ∀ {A B : FramedSurface}, (A.disjUnion B).restrict hU = A.disjUnion E := by
    intro A B
    refine FramedSurface.restrict_eq_of_agreeOn hU (fun q hq ↦ ⟨?_, ?_⟩) ?_
    · exact (FramedSurface.mem_disjUnionCarrier_of_lt A E hq).trans
        (FramedSurface.mem_disjUnionCarrier_of_lt A B hq).symm
    · by_cases hq' : q ∈ (A.disjUnion E).carrier
      · obtain ⟨p, -, rfl⟩ := (FramedSurface.mem_disjUnionCarrier_of_lt A E hq).1 hq'
        rw [FramedSurface.frame_disjUnion_left, FramedSurface.frame_disjUnion_left]
      · rw [(A.disjUnion E).frame_eq_zero q hq', (A.disjUnion B).frame_eq_zero q fun h ↦ hq' <|
          (FramedSurface.mem_disjUnionCarrier_of_lt A E hq).2
            ((FramedSurface.mem_disjUnionCarrier_of_lt A B hq).1 h)]
    · rintro q (⟨p, -, rfl⟩ | ⟨p, hp, -⟩)
      · exact hU0 p
      · simp [hE] at hp
  obtain ⟨K, hK, f, g, hd⟩ := h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hfix : ∀ p ∈ (S.disjUnion T).carrier, R < |p.1| → f p = p := fun p hp hp' ↦
    hd.eq_of_notMem hp fun hm ↦ not_le_of_gt hp'
      ((norm_fst_le (heightTime p)).trans (mem_closedBall_zero_iff.1 (hR hm)))
  have hcomp : ∀ b : ℝ, surfaceTag b '' cylinderSet ⊆ (S.disjUnion T).carrier →
      ∀ x ∈ cylinderSet, f (surfaceTag b x) ∈ U ↔ surfaceTag b x ∈ U := by
    intro b hsub x hx
    have hx' := mem_image_of_mem (surfaceTag b) hx
    have ho := mem_image_of_mem (surfaceTag b) (line_mem (|R| + 1))
    have hC : IsPreconnected (surfaceTag b '' cylinderSet) :=
      isPreconnected_cylinderSet.image _ (by unfold surfaceTag pointTag; fun_prop)
    have hof : f (surfaceTag b (line (|R| + 1))) = surfaceTag b (line (|R| + 1)) :=
      hfix _ (hsub ho) <| by
        show R < |(|R| + 1)|
        rw [abs_of_nonneg (by positivity)]
        linarith [le_abs_self R]
    have h₁ := firstCoord_eq_of_isPreconnected (hC.image _ (hd.contDiffOn.continuousOn.mono hsub))
      (image_subset_iff.2 fun y hy ↦ hd.mapsTo (hsub hy)) (mem_image_of_mem f hx')
      (mem_image_of_mem f ho)
    have h₂ := firstCoord_eq_of_isPreconnected hC hsub hx' ho
    rw [hof] at h₁
    simp only [U, Set.mem_ofPred_eq, h₁, h₂]
  have hiff : ∀ p ∈ (S.disjUnion T).carrier, f p ∈ U ↔ p ∈ U := by
    rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hcomp 0 (fun _ h ↦ Or.inl (hS.symm ▸ h)) x (hS ▸ hx)
    · exact hcomp 1 (fun _ h ↦ Or.inr (hT.symm ▸ h)) x (hT ▸ hx)
  have h' := hd.restrict hU hU hiff
  rw [key, key] at h'
  let P : FramedSurface.PlaneMap (S.disjUnion E) S := .rightUnit hE
  let P' : FramedSurface.PlaneMap (S'.disjUnion E) S' := .rightUnit hE
  exact ⟨K, hK, _, _, h'.conjugate P.isFramedMap P.isFramedMap_inv ⟨P.left_inv, P.right_inv⟩
    P'.isFramedMap P'.isFramedMap_inv ⟨P'.left_inv, P'.right_inv⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl⟩

end CobordismLow.TwistedCylinder

end
