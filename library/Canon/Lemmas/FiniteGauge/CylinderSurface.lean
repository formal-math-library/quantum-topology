/-
The cylinder as an oriented surface with parametrised boundary, and its two halves.
-/
import Canon.Lemmas.FiniteGauge.CylinderCircleCut
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.IntervalCircle
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# The cylinder as an oriented surface with parametrised boundary

The cylinder `[0, 1] × S¹` is oriented by the product of the orientation of the interval and the
counterclockwise orientation of the circle.  An outward vector at the circle `{1} × S¹`, followed
by the velocity of `t ↦ (1, exp (i t))`, is a positive basis; at the circle `{0} × S¹` it is a
negative basis.  So with the outward normal first the circle `z ↦ (1, z)` has the sign `+` and
the circle `z ↦ (0, z)` the sign `-`.

## Main definitions

* `FiniteGauge.cylinderOrientation`: the orientation of the cylinder.
* `FiniteGauge.cylinderSmoothHalf`: the halves of the cylinder as smooth maps.

## Main results

* `FiniteGauge.isOutwardPointing_cylinder_iff`: the outward vectors of the cylinder.
* `FiniteGauge.cylinder_sign_iff`: the signs of the parametrisations of the boundary circles.
* `FiniteGauge.exists_cylinder_outward_frame`: outward frames along the boundary exist.
* `FiniteGauge.contMDiff_cylinderHalf`, `FiniteGauge.preserves_cylinderHalf`: the halves of the
  cylinder are smooth and preserve orientation.
-/

open scoped Manifold ContDiff
open Module Set unitInterval

noncomputable section

namespace FiniteGauge

/-- The cylinder is a surface: its model vector space has dimension `2`. -/
theorem fact_finrank_cylinder :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] fact_finrank_cylinder

/-- The orientation of the cylinder `[0, 1] × S¹`: the interval, from `0` to `1`, first and the
counterclockwise circle second. -/
abbrev cylinderOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (I × Circle) :=
  (Manifold.Orientation.icc 0 1).prod Surface.circleOrientation

/-- A tangent vector of the cylinder points outward exactly when it is based at a boundary point
and its component along the interval has negative coordinate, in the preferred chart. -/
theorem isOutwardPointing_cylinder_iff (p : I × Circle)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    Manifold.IsOutwardPointing ((𝓡∂ 1).prod (𝓡 1)) p v ↔
      (𝓡∂ 1).IsBoundaryPoint p.1 ∧ v.1 0 < 0 := by
  have hb : ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint p ↔ (𝓡∂ 1).IsBoundaryPoint p.1 := by
    change p ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (I × Circle) ↔ p.1 ∈ (𝓡∂ 1).boundary I
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact and_iff_left (mem_univ _)
  rw [← Manifold.isOutwardPointing_iff_apply_zero_neg (m := 1) p.1 v.1]
  unfold Manifold.IsOutwardPointing
  rw [hb]
  refine and_congr_right fun _ => exists_congr fun ε => and_congr_right fun _ => ?_
  refine forall₃_congr fun t _ _ => ?_
  rw [ModelWithCorners.range_prod, interior_prod_eq, extChartAt_prod,
    modelWithCornersSelf_coe, range_id, interior_univ, mem_prod]
  exact and_iff_left (mem_univ _)

/-- The velocity of a boundary circle of the cylinder is the velocity of the circle. -/
theorem mfderiv_cylinderParam_exp (i : Fin 2) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) (fun s => cylinderParam i (Circle.exp s)) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      (0, Manifold.circleExpVelocity t) := by
  obtain ⟨a, ha⟩ : ∃ a : I, (fun s => cylinderParam i (Circle.exp s)) =
      fun s => (a, Circle.exp s) := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) (fun s => (a, Circle.exp s)) t _ :=
    (hasMFDerivAt_const a t).prodMk (Manifold.mdifferentiableAt_circleExp t).hasMFDerivAt
  rw [ha, h.mfderiv]
  rfl

/-- At a point of a boundary circle, a basis of an outward vector and the velocity of the circle
has the orientation of the product of the reversed line and the counterclockwise circle, read in
the preferred charts. -/
theorem cylinder_orientation_eq_of_outward {t : ℝ}
    (c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (h0 : (c 0).1 0 < 0) (h1 : c 1 = (0, Manifold.circleExpVelocity t)) :
    (c.reindex (finCongr (Fact.out :
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2).symm)).orientation =
      _root_.Orientation.prod (-Manifold.Orientation.line)
        (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from
          Surface.circleOrientation.toFun (Circle.exp t)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map (LinearEquiv.neg ℝ)
  let w : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := Surface.circleFrame (Circle.exp t)
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (e.prod w).reindex finSumFinEquiv
  have hB0 : B 0 = (e 0, 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_zero e w
  have hB1 : B 1 = (0, w 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_one e w
  have hl : (e.reindex (finCongr hE.symm)).orientation = -Manifold.Orientation.line := by
    rw [← Manifold.Orientation.map_neg_line, Manifold.Orientation.line, ← Basis.orientation_map]
    congr 1
  have hw : w 0 = Manifold.circleExpVelocity t :=
    (Surface.circleFrame_apply _ 0).trans ((Surface.circleTangent_exp t).trans (one_smul ℝ _))
  have hcB : c.orientation = B.orientation := by
    let ℓ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap ∘ₗ
        LinearMap.fst ℝ _ _
    refine c.orientation_eq_of_forall_ne B 0 ?_ ℓ ?_ h0 ?_
    · intro i hi
      obtain rfl : i = 1 := by omega
      rw [h1, hB1, hw]
    · intro i hi
      obtain rfl : i = 1 := by omega
      rw [hB1]
      simp [ℓ]
    · rw [hB0]
      simp [ℓ, e]
  rw [Basis.orientation_reindex, hcB, ← Basis.orientation_reindex,
    ← _root_.Orientation.prod_orientation_of_finrank_eq_one hE hE Fact.out e w B hB0 hB1, hl]
  rfl

/-- Along the boundary circles of the oriented cylinder, an outward vector followed by the
velocity is a positive basis exactly on the circle of sign `+`. -/
theorem cylinder_sign_iff (i : Fin 2) (t : ℝ)
    (c : Basis (Fin 2) ℝ
      (TangentSpace ((𝓡∂ 1).prod (𝓡 1)) (cylinderParam i (Circle.exp t))))
    (h0 : Manifold.IsOutwardPointing ((𝓡∂ 1).prod (𝓡 1)) (cylinderParam i (Circle.exp t)) (c 0))
    (h1 : c 1 = mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1))
      (fun s => cylinderParam i (Circle.exp s)) t (1 : ℝ)) :
    (c.reindex (finCongr (Fact.out :
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2).symm)).orientation =
        cylinderOrientation.toFun (cylinderParam i (Circle.exp t)) ↔
      cylinderSigns i = 1 := by
  have hc := cylinder_orientation_eq_of_outward (t := t) c
    ((isOutwardPointing_cylinder_iff _ _).1 h0).2 (h1.trans (mfderiv_cylinderParam_exp i t))
  refine Iff.trans (Eq.congr hc rfl) ?_
  rw [Manifold.Orientation.prod_toFun]
  fin_cases i
  · refine iff_of_false ?_ (by decide)
    rw [_root_.Orientation.prod_neg_left]
    intro h
    refine Module.Ray.ne_neg_self _ (h.trans ?_).symm
    exact congrArg₂ (_root_.Orientation.prod (R := ℝ))
      (Manifold.Orientation.icc_toFun_of_lt (z := (0 : I)) (by norm_num)) rfl
  · refine iff_of_true ?_ rfl
    exact (congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 1)))
      (Manifold.Orientation.icc_toFun_of_le (z := (1 : I)) (by norm_num)) rfl).symm

/-- At every point of a boundary circle of the cylinder there is a basis of an outward vector
and the velocity of the circle. -/
theorem exists_cylinder_outward_frame (i : Fin 2) (t : ℝ) :
    ∃ c : Basis (Fin 2) ℝ
      (TangentSpace ((𝓡∂ 1).prod (𝓡 1)) (cylinderParam i (Circle.exp t))),
      Manifold.IsOutwardPointing ((𝓡∂ 1).prod (𝓡 1)) (cylinderParam i (Circle.exp t)) (c 0) ∧
        c 1 = mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1))
          (fun s => cylinderParam i (Circle.exp s)) t (1 : ℝ) := by
  refine ⟨((((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map (LinearEquiv.neg ℝ)).prod
    (Surface.circleFrame (Circle.exp t) : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)))).reindex
      finSumFinEquiv), ?_, ?_⟩
  · refine (isOutwardPointing_cylinder_iff _ _).2 ⟨?_, ?_⟩
    · fin_cases i
      · exact Surface.bot_mem_boundary_Icc
      · exact Surface.top_mem_boundary_Icc
    · erw [_root_.Orientation.prod_reindex_finSumFinEquiv_zero]
      simp
  · refine (_root_.Orientation.prod_reindex_finSumFinEquiv_one _ _).trans ?_
    refine Eq.trans ?_ (mfderiv_cylinderParam_exp i t).symm
    exact Prod.ext rfl
      ((Surface.circleFrame_apply _ 0).trans ((Surface.circleTangent_exp t).trans (one_smul ℝ _)))

/-- The boundary circles of the cylinder are smoothly parametrised. -/
theorem contMDiff_cylinderParam (i : Fin 2) :
    ContMDiff (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) ∞ (cylinderParam i) := by
  fin_cases i <;> exact contMDiff_const.prodMk contMDiff_id

/-- The parametrisations of the boundary circles of the cylinder are immersions. -/
theorem injective_mfderiv_cylinderParam (i : Fin 2) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) (cylinderParam i) z) := by
  obtain ⟨a, ha⟩ : ∃ a : I, ⇑(cylinderParam i) = fun z => (a, z) := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h : HasMFDerivAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) (fun z : Circle => (a, z)) z _ :=
    (hasMFDerivAt_const a z).prodMk (hasMFDerivAt_id z)
  rw [ha, h.mfderiv]
  exact fun v w hvw => congrArg Prod.snd hvw

/-- The boundary circles of the cylinder are disjoint and embedded. -/
theorem injective_cylinderParam :
    Function.Injective fun q : Fin 2 × Circle => cylinderParam q.1 q.2 := by
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  have h2 : z = w := by
    fin_cases i <;> fin_cases j <;> exact congrArg (fun q : I × Circle => q.2) h
  have h1 : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg (fun q : I × Circle => (q.1 : ℝ)) h) (by simp [cylinderParam])
    · exact absurd (congrArg (fun q : I × Circle => (q.1 : ℝ)) h) (by simp [cylinderParam])
    · rfl
  exact Prod.ext h1 h2

/-- The boundary of the cylinder consists of its two boundary circles. -/
theorem iUnion_range_cylinderParam :
    (⋃ i, range (cylinderParam i)) = ((𝓡∂ 1).prod (𝓡 1)).boundary (I × Circle) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  ext ⟨a, z⟩
  simp only [mem_iUnion, mem_range, Fin.exists_fin_two, cylinderParam]
  constructor
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · exact ⟨Or.inl (congrArg Prod.fst hw).symm, mem_univ _⟩
    · exact ⟨Or.inr (congrArg Prod.fst hw).symm, mem_univ _⟩
  · rintro ⟨rfl | rfl, -⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩

/-- A half of the cylinder is smooth. -/
theorem contMDiff_cylinderHalf (s : Fin 2) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (cylinderHalf s) := by
  have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun r : I => (((s : ℕ) : ℝ) + (r : ℝ)) / 2) :=
    ((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp contMDiff_subtypeVal_Icc
  have h2 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun r : I => (cylinderHalf s (r, 1)).1) := by
    refine (contMDiffOn_projIcc.comp_contMDiff h1 fun r => (cylinderHalf s (r, 1)).1.2).congr ?_
    exact fun r => (projIcc_of_mem zero_le_one (cylinderHalf s (r, 1)).1.2).symm
  exact (h2.comp contMDiff_fst).prodMk contMDiff_snd

/-- A half of the cylinder as a smooth map of the cylinder into itself. -/
def cylinderSmoothHalf (s : Fin 2) :
    C^∞⟮(𝓡∂ 1).prod (𝓡 1), I × Circle; (𝓡∂ 1).prod (𝓡 1), I × Circle⟯ :=
  ⟨cylinderHalf s, contMDiff_cylinderHalf s⟩

/-- A half of the cylinder preserves orientation. -/
theorem preserves_cylinderHalf (s : Fin 2) :
    cylinderOrientation.Preserves cylinderOrientation (cylinderHalf s) := by
  let f : I → I := fun r => (cylinderHalf s (r, 1)).1
  have hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f :=
    contMDiff_fst.comp ((contMDiff_cylinderHalf s).comp (contMDiff_id.prodMk contMDiff_const))
  have hfo : (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) f := by
    intro z
    have hval : ∀ w : Icc (0 : ℝ) 1,
        MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) w := fun w =>
      (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
    have hder : HasDerivAt (fun r : ℝ => (((s : ℕ) : ℝ) + r) / 2) (1 / 2) (z : ℝ) :=
      ((hasDerivAt_id (z : ℝ)).const_add ((s : ℕ) : ℝ)).div_const 2
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (Manifold.Orientation.preserves_subtypeVal_Icc (f z)) ?_ (hval _)
      ((hf z).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hder (by norm_num) _).comp
      (Manifold.Orientation.preserves_subtypeVal_Icc z)
      hder.differentiableAt.mdifferentiableAt (hval z)
  exact Manifold.Orientation.Preserves.prodMap hfo
    (fun x => Manifold.Orientation.preservesAt_id _ x) (hf.mdifferentiable (by simp))
    mdifferentiable_id

end FiniteGauge
