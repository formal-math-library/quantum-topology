/-
The complex tangencies of the slices of a cylinder.
-/
import Canon.Lemmas.EulerStructure.IntervalField
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.TangentPlanes

/-!
# The slices of a cylinder and almost complex structures

An almost complex structure of a cylinder `Y × [0, 1]`, defined off finitely many points, turns the
velocity of the cylinder into a vector with a non-zero component along the slice.  These components
are fields on the slices, normal to the complex tangencies, and join the field on the bottom to the
field on the top off finitely many points.

## Main definitions

* `FloerAnalysis.sliceField`: the fields.

## Main results

* `FloerAnalysis.homologous_sliceField`: the fields on the bottom and on the top are homologous.
* `FloerAnalysis.isOutwardPointing_sliceField_zero`,
  `FloerAnalysis.isOutwardPointing_sliceField_one`: on the bottom the structure turns the field
  outward, on the top its negative.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold SmoothEulerStructure

noncomputable section

namespace FloerAnalysis

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  (c : Y × unitInterval → X)
  (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)

/-- The velocity of a cylinder. -/
def cylinderVelocity (z : Y × unitInterval) : TangentSpace (𝓡∂ 4) (c z) :=
  mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
    ((0, 1) : TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2)

/-- The component along the slice of the image of the velocity by an almost complex structure. -/
def sliceField (z : Y × unitInterval) : TangentSpace (𝓡 3) z.1 :=
  ((mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z).inverse (J (c z) (cylinderVelocity c z)) :
    TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2).1

variable {c J}

/-- The structure turns the field back to the opposite of the velocity, up to a multiple of the
field. -/
theorem exists_apply_sliceField {z : Y × unitInterval}
    (hd : Function.Bijective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z))
    (hJ : ∀ v, J (c z) (J (c z) v) = -v) :
    ∃ a b : ℝ, 0 < b ∧
      J (c z) (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
        ((sliceField c J z, 0) : TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2)) =
      -(b • cylinderVelocity c z) - a • mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
        ((sliceField c J z, 0) : TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2) := by
  let D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
  let J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := J (c z)
  let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) z.2)
  have he : e ≠ 0 := unitInterval_one_ne_zero z.2
  let p := D.inverse (J₀ (D (0, e)))
  have hp : D p = J₀ (D (0, e)) := (isInvertible_mfderiv_of_bijective hd).self_apply_inverse _
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' e he).1 finrank_euclideanSpace_fin p.2
  have h1 : D (p.1, 0) = J₀ (D (0, e)) - a • D (0, e) := by
    rw [← hp, ← map_smul, ← map_sub]
    congr 1
    refine Prod.ext ?_ ?_
    · simp
    · simp [ha]
  have hJJ : J₀ (J₀ (D (0, e))) = -D (0, e) := hJ _
  have h2 : J₀ (D (p.1, 0)) = -((1 + a ^ 2) • D (0, e)) - a • D (p.1, 0) := by
    rw [h1, map_sub, map_smul, hJJ]
    module
  exact ⟨a, 1 + a ^ 2, by positivity, h2⟩

/-- A vector of a cylinder points outward when its component along the interval does. -/
theorem isOutwardPointing_cylinder {z : Y × unitInterval} (hz : z.2 = 0 ∨ z.2 = 1)
    {v : TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2} (hv : IsOutward (𝓡∂ 1) z.2 v.2) :
    IsOutwardPointing ((𝓡 3).prod (𝓡∂ 1)) z v := by
  have hb : (𝓡∂ 1).IsBoundaryPoint z.2 := by
    show z.2 ∈ (𝓡∂ 1).boundary unitInterval
    rw [boundary_Icc]
    exact hz
  have h2 : IsOutwardPointing (𝓡∂ 1) z.2 v.2 := (isOutwardPointing_iff_apply_zero_neg _ _).2
    ⟨hb, (isOutward_unitInterval_end_iff hz _).1 hv⟩
  refine ⟨?_, ?_⟩
  · show z ∈ ((𝓡 3).prod (𝓡∂ 1)).boundary (Y × unitInterval)
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    exact ⟨mem_univ _, hb⟩
  · obtain ⟨ε, hε, h⟩ := h2.2
    refine ⟨ε, hε, fun t h0 h1 => ?_⟩
    rw [ModelWithCorners.range_prod, interior_prod_eq, extChartAt_prod, modelWithCornersSelf_coe,
      range_id, interior_univ, mem_prod]
    exact ⟨mem_univ _, h t h0 h1⟩

section Ends

variable (hc : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c)
  (hd : ∀ z, Function.Bijective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z))

include hc in
/-- The differential of a slice. -/
theorem mfderiv_slice (z : Y × unitInterval) (w : TangentSpace (𝓡 3) z.1) :
    mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (y, z.2)) z.1 w = mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
      ((w, 0) : TangentSpace (𝓡 3) z.1 × TangentSpace (𝓡∂ 1) z.2) := by
  have h := mfderiv_comp_apply (f := fun y : Y => (y, z.2)) (g := c) z.1
    (hc.mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const) w
  refine h.trans ?_
  rw [mfderiv_prod_left]
  rfl

include hc hd

/-- At a boundary point of an end of a cylinder the coordinate of the image of the field that tells
outward vectors is a negative multiple of that of the velocity. -/
theorem exists_apply_sliceField_zero {z : Y × unitInterval} (hb : (𝓡∂ 4).IsBoundaryPoint (c z))
    (hJ : ∀ v, J (c z) (J (c z) v) = -v) :
    ∃ b : ℝ, 0 < b ∧ @id (EuclideanSpace ℝ (Fin 4)) (J (c z)
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (y, z.2)) z.1 (sliceField c J z))) 0 =
        -(b * @id (EuclideanSpace ℝ (Fin 4)) (cylinderVelocity c z) 0) := by
  obtain ⟨a, b, hb0, h⟩ := exists_apply_sliceField (hd z) hJ
  have h0 := mfderiv_apply_zero_eq_zero (j := fun y => c (y, z.2)) (x := z.1)
    ((hc.mdifferentiableAt (by simp)).comp z.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
    BoundarylessManifold.isInteriorPoint hb (sliceField c J z)
  refine ⟨b, hb0, ?_⟩
  rw [mfderiv_slice hc] at h0 ⊢
  rw [h]
  have h1 : ∀ u v : EuclideanSpace ℝ (Fin 4), v 0 = 0 → (-(b • u) - a • v) 0 = -(b * u 0) :=
    fun u v hv => by simp [hv]
  exact h1 _ _ h0

/-- On the bottom of a cylinder an almost complex structure turns the field outward. -/
theorem isOutwardPointing_sliceField_zero {y : Y} (hb : (𝓡∂ 4).IsBoundaryPoint (c (y, 0)))
    (hJ : ∀ v, J (c (y, 0)) (J (c (y, 0)) v) = -v) :
    IsOutwardPointing (𝓡∂ 4) (c (y, 0)) (J (c (y, 0))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (y, 0)) y (sliceField c J (y, 0)))) := by
  obtain ⟨b, hb0, h⟩ := exists_apply_sliceField_zero hc hd hb hJ
  have h1 := (isOutwardPointing_iff_apply_zero_neg _ _).1 (IsOutwardPointing.map_mfderiv
    (hc.mdifferentiableAt (by simp)) (hd (y, 0)) hb (isOutwardPointing_cylinder (z := (y, 0))
      (v := (0, -1)) (Or.inl rfl) isOutward_unitInterval_zero_neg))
  let D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c (y, 0)
  let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))
  have h2 : (D (0, -e)) 0 < 0 := h1.2
  have h3 : D (0, -e) = -D (0, e) := by rw [← map_neg, Prod.neg_mk, neg_zero]
  rw [h3, PiLp.neg_apply] at h2
  refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, lt_of_eq_of_lt h ?_⟩
  show -(b * (D (0, e)) 0) < 0
  nlinarith

/-- On the top of a cylinder an almost complex structure turns the field inward. -/
theorem isOutwardPointing_sliceField_one {y : Y} (hb : (𝓡∂ 4).IsBoundaryPoint (c (y, 1)))
    (hJ : ∀ v, J (c (y, 1)) (J (c (y, 1)) v) = -v) :
    IsOutwardPointing (𝓡∂ 4) (c (y, 1)) (J (c (y, 1))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (y, 1)) y (-sliceField c J (y, 1)))) := by
  obtain ⟨b, hb0, h⟩ := exists_apply_sliceField_zero hc hd hb hJ
  have h1 := (isOutwardPointing_iff_apply_zero_neg _ _).1 (IsOutwardPointing.map_mfderiv
    (hc.mdifferentiableAt (by simp)) (hd (y, 1)) hb (isOutwardPointing_cylinder (z := (y, 1))
      (v := (0, 1)) (Or.inr rfl) isOutward_unitInterval_one))
  let J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := J (c (y, 1))
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (y, 1)) y
  let w : EuclideanSpace ℝ (Fin 3) := sliceField c J (y, 1)
  have h2 : J₀ (D (-w)) = -J₀ (D w) := by rw [map_neg, map_neg]
  have h3 : (J₀ (D w)) 0 = -(b * @id (EuclideanSpace ℝ (Fin 4)) (cylinderVelocity c (y, 1)) 0) := h
  have h4 : @id (EuclideanSpace ℝ (Fin 4)) (cylinderVelocity c (y, 1)) 0 < 0 := h1.2
  refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
  show (J₀ (D (-w))) 0 < 0
  rw [h2, PiLp.neg_apply, h3, neg_neg]
  exact mul_neg_of_pos_of_neg hb0 h4

omit hc in
/-- The field on a slice has no zeros. -/
theorem sliceField_ne_zero {z : Y × unitInterval} (hJ : ∀ v, J (c z) (J (c z) v) = -v) :
    sliceField c J z ≠ 0 := fun h0 => by
  obtain ⟨a, b, hb, h⟩ := exists_apply_sliceField (hd z) hJ
  let D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) c z
  let J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := J (c z)
  let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) z.2)
  rw [h0] at h
  have h1 : J₀ (D (0, 0)) = -(b • D (0, e)) - a • D (0, 0) := h
  rw [Prod.mk_zero_zero, map_zero, map_zero, smul_zero, sub_zero, eq_comm, neg_eq_zero,
    smul_eq_zero, or_iff_right hb.ne'] at h1
  exact unitInterval_one_ne_zero z.2 (Prod.ext_iff.1 ((hd z).1 (h1.trans (map_zero D).symm))).2

variable [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The fields on the slices are continuous off the points where the structure is not defined. -/
theorem continuousOn_sliceField (S : AlmostComplexPair oX) :
    ContinuousOn (fun z => (⟨z.1, sliceField c S.J z⟩ : TangentBundle (𝓡 3) Y))
      (c ⁻¹' (S.punctures : Set X)ᶜ) := by
  have h1 : Continuous fun z : Y × unitInterval => ((⟨z.1, 0⟩ : TangentBundle (𝓡 3) Y),
      (⟨z.2, 1⟩ : TangentBundle (𝓡∂ 1) unitInterval)) :=
    ((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_fst).prodMk
      (continuous_unitInterval_one.comp continuous_snd)
  have h2 : Continuous fun z => (⟨c z, cylinderVelocity c z⟩ : TangentBundle (𝓡∂ 4) X) :=
    (hc.continuous_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp h1)
  have h3 : ContinuousOn (fun z => (⟨c z, S.J (c z) (cylinderVelocity c z)⟩ :
      TangentBundle (𝓡∂ 4) X)) (c ⁻¹' (S.punctures : Set X)ᶜ) :=
    S.isAlmostComplex.1.comp (continuous_const.prodMk h2).continuousOn
      fun z hz => ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have h4 := continuousOn_inverse_mfderiv (γ := fun z => z) (fun z _ => hc.contMDiffAt.of_le
    (by simp)) (fun z _ => isInvertible_mfderiv_of_bijective (hd z)) continuousOn_id h3
  refine (((contMDiff_fst (n := ∞)).continuous_tangentMap (by simp)).comp_continuousOn h4).congr
    fun z _ => ?_
  show _ = (⟨z.1, mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) Prod.fst z _⟩ : TangentBundle (𝓡 3) Y)
  rw [mfderiv_fst]
  rfl

/-- On a slice on which the structure is defined the field is continuous without zeros. -/
theorem isRelativeVectorField_sliceField (S : AlmostComplexPair oX) {t : unitInterval}
    (ht : ∀ y, c (y, t) ∉ S.punctures) :
    IsRelativeVectorField (𝓡 3) fun y => sliceField c S.J (y, t) := by
  refine ⟨?_, fun y => sliceField_ne_zero hd (S.J_J (ht y)), fun y hy => ?_⟩
  · exact (continuousOn_sliceField hc hd S).comp_continuous (continuous_id.prodMk continuous_const)
      ht
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

/-- **The fields on the bottom and on the top are homologous.** -/
theorem homologous_sliceField [T2Space Y] [CompactSpace Y] (hi : Function.Injective c)
    (S : AlmostComplexPair oX) (h0 : ∀ y, c (y, 0) ∉ S.punctures)
    (h1 : ∀ y, c (y, 1) ∉ S.punctures) :
    Homologous (𝓡 3) (fun y => sliceField c S.J (y, 0)) fun y => sliceField c S.J (y, 1) := by
  refine SpinClass.homologous_of_homotopy_off_finite (isRelativeVectorField_sliceField hc hd S h0)
    (isRelativeVectorField_sliceField hc hd S h1)
    ((S.punctures.finite_toSet.preimage hi.injOn).image Prod.fst)
    (H := fun t y => sliceField c S.J (y, projIcc 0 1 zero_le_one t)) ?_ (fun t _ y hy => ?_)
    fun y _ => ?_
  · refine (continuousOn_sliceField hc hd S).comp (continuous_snd.prodMk
      (continuous_projIcc.comp continuous_fst)).continuousOn fun p hp h => hp.2 ⟨_, h, rfl⟩
  · exact sliceField_ne_zero hd (S.J_J fun h => hy ⟨_, h, rfl⟩)
  · have h2 : ∀ {t t' : unitInterval}, t = t' →
        (sliceField c S.J (y, t) : EuclideanSpace ℝ (Fin 3)) = sliceField c S.J (y, t') :=
      fun h => by rw [h]
    exact ⟨h2 (projIcc_left _), h2 (projIcc_right _)⟩

end Ends

end FloerAnalysis
