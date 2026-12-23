/-
Twisted rotations of the normal planes of a curve.
-/
import Canon.Lemmas.BareCurves.Linear.PointTwist

/-!
# Twisted rotations

## Main definition

* `BareCurves.PointTwist.turned`: the twisted rotation.

## Main results

* `BareCurves.PointTwist.isBoundaryRotation_turned`: it keeps the boundary condition.
* `BareCurves.PointTwist.exists_turned_eq`: a section on which it is the complex structure.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves.PointTwist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} (T : PointTwist J u I) {p : S}

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
/-- The coefficients depend complex linearly on the vector. -/
theorem coeff_structureAt (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hp : p ∈ T.part) (v : E) : T.coeff p (structureAt J (u p) v) = Complex.I • T.coeff p v := by
  have h1 (v) : T.coeff p (I p (I p v)) = -T.coeff p v := by
    rw [T.coeff_turn, T.coeff_turn]
    funext k
    fin_cases k <;> simp [← mul_assoc]
  have h2 : T.coeff p (structureAt J (u p) v) =
      T.coeff p (structureAt J (u p) (-I p (I p v))) := by
    rw [map_neg, map_neg, ← (hI.2 p _).2.2, ← (hI.2 p _).2.2, h1, neg_neg]
  rw [h2, ← T.pairMap_coeff p hp, ← pairMap_I_smul hu.isAlmostComplexStructure,
    T.coeff_pairMap p hp]

/-- The coefficients of the vectors turned by the twisted rotation. -/
def turnCoeff (x : Fin 2 → ℂ) (p : S) : Fin 2 → ℂ :=
  ![Complex.I * ((1 - 2 * T.cut p ^ 2) * x 0 + 2 * T.inv p * T.cut p * (1 + T.cut p) * x 1),
    Complex.I * (2 * T.coord p * T.cut p * x 0 + (2 * T.cut p ^ 2 - 1) * x 1)]

/-- The twisted rotation. -/
def turned (p : S) : E →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun v => I p v +
      pairMap J u T.frame p (T.turnCoeff (T.coeff p v) p - T.coeff p (I p v))
    map_add' := fun v w => by
      have h : T.turnCoeff (T.coeff p (v + w)) p =
          T.turnCoeff (T.coeff p v) p + T.turnCoeff (T.coeff p w) p := by
        funext k
        fin_cases k <;> simp [turnCoeff] <;> ring
      rw [h, map_add, map_add, add_sub_add_comm, map_add]
      abel
    map_smul' := fun a v => by
      have h : T.turnCoeff (T.coeff p (a • v)) p = a • T.turnCoeff (T.coeff p v) p := by
        funext k
        fin_cases k <;> simp [turnCoeff] <;> ring
      rw [h, map_smul, map_smul, ← smul_sub, map_smul, ← smul_add]
      rfl }

omit [BorderedRiemannSurface S] in
theorem turned_of_notMem (hp : p ∉ tsupport T.cut) : T.turned p = I p := by
  ext v
  have h : T.turnCoeff (T.coeff p v) p = T.coeff p (I p v) := by
    rw [T.coeff_turn, turnCoeff, image_eq_zero_of_notMem_tsupport hp]
    simp
  change I p v + pairMap J u T.frame p (T.turnCoeff (T.coeff p v) p - T.coeff p (I p v)) = I p v
  rw [h, sub_self, map_zero, add_zero]

omit [BorderedRiemannSurface S] in
theorem turned_of_mem (hI : IsNormalRotation J u I) (hp : p ∈ T.part) (v : E) :
    T.turned p v = pairMap J u T.frame p (T.turnCoeff (T.coeff p v) p) := by
  change I p v + pairMap J u T.frame p (T.turnCoeff (T.coeff p v) p - T.coeff p (I p v)) = _
  rw [map_sub, T.pairMap_coeff p hp, (hI.2 p v).2.1, neg_neg, add_sub_cancel]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem turnCoeff_turnCoeff (x : Fin 2 → ℂ) (hp : p ∈ T.part) :
    T.turnCoeff (T.turnCoeff x p) p = -x := by
  have h := T.coord_mul_inv hp
  funext k
  fin_cases k
  · simp only [turnCoeff, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
    linear_combination ((1 - 2 * T.cut p ^ 2) * ((1 - 2 * T.cut p ^ 2) * x 0 +
      2 * T.inv p * T.cut p * (1 + T.cut p) * x 1) + 2 * T.inv p * T.cut p * (1 + T.cut p) *
        (2 * T.coord p * T.cut p * x 0 + (2 * T.cut p ^ 2 - 1) * x 1)) * Complex.I_mul_I -
          4 * T.cut p ^ 2 * (1 + T.cut p) * x 0 * h
  · simp only [turnCoeff, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply]
    linear_combination (2 * T.coord p * T.cut p * ((1 - 2 * T.cut p ^ 2) * x 0 +
      2 * T.inv p * T.cut p * (1 + T.cut p) * x 1) + (2 * T.cut p ^ 2 - 1) *
        (2 * T.coord p * T.cut p * x 0 + (2 * T.cut p ^ 2 - 1) * x 1)) * Complex.I_mul_I -
          4 * T.cut p ^ 2 * (1 + T.cut p) * x 1 * h

omit [BorderedRiemannSurface S] in
/-- The twisted rotation has the same square. -/
theorem turned_turned (hI : IsNormalRotation J u I) (p : S) (v : E) :
    T.turned p (T.turned p v) = I p (I p v) := by
  by_cases hp : p ∈ tsupport T.cut
  · have hp := T.tsupport_cut hp
    rw [T.turned_of_mem hI hp, T.turned_of_mem hI hp, T.coeff_pairMap p hp,
      T.turnCoeff_turnCoeff _ hp, map_neg, T.pairMap_coeff p hp, neg_neg]
  · rw [T.turned_of_notMem hp]

omit [FiniteDimensional ℝ E] [BorderedRiemannSurface S] in
theorem contMDiff_turnCoeff {x : S → Fin 2 → ℂ} (hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ x) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => T.turnCoeff (x p) p := by
  have hm {f f' : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
      (hf' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f') : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => f q * f' q :=
    fun p => Manifold.contMDiffAt_complex_mul (hf p) (hf' p)
  have hc (c : ℂ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun _ : S => c := contMDiff_const
  have hxk := contMDiff_pi_space.1 hx
  have hχ := T.contMDiff_cut_complex
  have hχ2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => (T.cut q : ℂ) ^ 2 := by simpa [sq] using hm hχ hχ
  have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun q => 2 * T.inv q * T.cut q := fun p =>
    (contMDiffAt_smul_of_tsupport (T.contMDiff_cut p) fun hp => contMDiffAt_complex_mul (hc 2 p)
      (T.contMDiffAt_inv (T.coord_eq_zero_iff p (T.tsupport_cut hp)).1)).congr_of_eventuallyEq
        (.of_forall fun q => (mul_comm _ _).trans Complex.real_smul.symm)
  refine contMDiff_pi_space.2 fun k => ?_
  fin_cases k
  · exact hm (hc _) ((hm ((hc 1).sub (hm (hc 2) hχ2)) (hxk 0)).add
      (hm (hm hi ((hc 1).add hχ)) (hxk 1)))
  · exact hm (hc _) ((hm (hm (hm (hc 2) T.contMDiff_coord) hχ) (hxk 0)).add
      (hm ((hm (hc 2) hχ2).sub (hc 1)) (hxk 1)))

omit [BorderedRiemannSurface S] in
/-- The twisted rotation is a rotation of the normal planes. -/
theorem isNormalRotation_turned (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) :
    IsNormalRotation J u T.turned := by
  have h2 := T.turned_turned hI
  have h3 (p v) (h : I p v = 0) : T.turned p v = 0 := by
    by_cases hp : p ∈ tsupport T.cut
    · have hp := T.tsupport_cut hp
      have h4 : T.coeff p v = 0 := by
        rw [← T.coeff_pairMap p hp (T.coeff p v), T.pairMap_coeff p hp, h, map_zero, neg_zero,
          map_zero]
      have h5 : T.turnCoeff 0 p = 0 := by
        funext k
        fin_cases k <;> simp [turnCoeff]
      rw [T.turned_of_mem hI hp, h4, h5, map_zero]
    · rw [T.turned_of_notMem hp, h]
  refine ⟨fun w hw => ?_, fun p v => ⟨?_, ?_, ?_⟩⟩
  · exact contMDiff_field_add (hI.1 w hw) (contMDiff_field_of_apply
      (isSmoothAlong_pairMap hu T.isSmoothAlong_frame) contMDiff_id
        ((T.contMDiff_turnCoeff (T.contMDiff_coeff w hw)).sub (T.contMDiff_coeff _ (hI.1 w hw))))
  · rw [← (hI.2 p v).1]
    refine ⟨fun h => ?_, h3 p v⟩
    have h4 : I p (I p v) = 0 := by rw [← h2, h, map_zero]
    rw [← neg_eq_zero, ← (hI.2 p v).2.1, h4, map_zero]
  · refine (congrArg _ (h2 p v)).trans (eq_neg_of_add_eq_zero_left ?_)
    rw [← map_add]
    exact h3 p _ (by rw [map_add, (hI.2 p v).2.1, neg_add_cancel])
  · by_cases hp : p ∈ tsupport T.cut
    · have hp := T.tsupport_cut hp
      have h5 (x : Fin 2 → ℂ) : T.turnCoeff (Complex.I • x) p = Complex.I • T.turnCoeff x p := by
        funext k
        fin_cases k <;> simp [turnCoeff] <;> ring
      rw [T.turned_of_mem hI hp, T.turned_of_mem hI hp, T.coeff_structureAt hu hI hp, h5,
        pairMap_I_smul hu.isAlmostComplexStructure]
    · rw [T.turned_of_notMem hp, (hI.2 p v).2.2]

omit [BorderedRiemannSurface S] in
/-- The twisted rotation keeps the boundary condition. -/
theorem isBoundaryRotation_turned (hu : IsBorderedCurve J i u) (hI : IsBoundaryRotation J i u I) :
    normalSections u i T.turned = normalSections u i I ∧ IsBoundaryRotation J i u T.turned := by
  have h1 : normalSections u i T.turned = normalSections u i I := by
    simp only [normalSections, T.turned_turned hI.1]
  have h2 := T.isNormalRotation_turned hu hI.1
  refine ⟨h1, h2, fun w hw => ⟨h2.1 w hw.1, fun p => (h2.2 p _).2.1, fun p hp => ?_⟩⟩
  rw [h1] at hw
  have h3 : p ∉ tsupport T.cut := fun h => ((𝓡∂ 2).disjoint_interior_boundary (M := S)).le_bot
    ⟨T.part_subset (T.tsupport_cut h), hp⟩
  beta_reduce
  rw [T.turned_of_notMem h3]
  exact (hI.2 w hw).2.2 p hp

omit [BorderedRiemannSurface S] in
/-- The section on which the twisted rotation is `J`, if `coord` has no zero but the point. -/
theorem exists_turned_eq (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (h0 : ∀ p, T.frame 0 p ≠ 0) (hz : ∀ p, T.coord p = 0 → p = T.point) :
    ∃ e : S → E, IsSmoothAlong u e ∧
      (∀ p, e p ≠ 0 ∧ T.turned p (e p) = structureAt J (u p) (e p)) ∧
        ∀ p ∉ tsupport T.cut, e p = (T.coord p)⁻¹.re • T.frame 0 p +
          (T.coord p)⁻¹.im • structureAt J (u p) (T.frame 0 p) := by
  have hinv (p) (hp : T.cut p = 0) : T.inv p = (T.coord p)⁻¹ := by
    rw [inv, hp, Complex.ofReal_zero, sub_zero, one_div]
  have hne (p) (hp : T.cut p = 0) : T.inv p ≠ 0 := by
    rw [hinv p hp]
    refine inv_ne_zero fun h => ?_
    rw [hz p h, T.cut_eq_one.self_of_nhds] at hp
    exact one_ne_zero hp
  have hoff (p) (hp : T.cut p = 0) : pairMap J u T.frame p ![T.inv p * (1 + T.cut p), T.cut p] =
      (T.coord p)⁻¹.re • T.frame 0 p +
        (T.coord p)⁻¹.im • structureAt J (u p) (T.frame 0 p) := by
    rw [pairMap_apply, ← hinv p hp, hp]
    simp
  refine ⟨fun p => pairMap J u T.frame p ![T.inv p * (1 + T.cut p), T.cut p], ?_,
    fun p => ⟨fun h => ?_, ?_⟩, fun p hp => hoff p (image_eq_zero_of_notMem_tsupport hp)⟩
  · refine contMDiff_field_of_apply (isSmoothAlong_pairMap hu T.isSmoothAlong_frame) contMDiff_id
      (contMDiff_pi_space.2 fun k p => ?_)
    fin_cases k
    · exact Manifold.contMDiffAt_complex_mul (T.contMDiffAt_inv (hz p))
        (contMDiffAt_const.add (T.contMDiff_cut_complex p))
    · exact T.contMDiff_cut_complex p
  · have hJ := structureAt_structureAt hu.isAlmostComplexStructure (x := u p)
    by_cases hp : p ∈ T.part
    · have h1 := (T.coeff_pairMap p hp _).symm.trans ((congrArg (T.coeff p) h).trans (map_zero _))
      have h2 : T.cut p = 0 := Complex.ofReal_eq_zero.1 (congrFun h1 1)
      refine hne p h2 ?_
      simpa [h2] using congrFun h1 0
    · have h2 : T.cut p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (T.tsupport_cut h)
      replace h := (hoff p h2).symm.trans h
      have h3 := congrArg (structureAt J (u p)) h
      simp only [map_add, map_smul, hJ, map_zero] at h3
      have h4 : Complex.normSq (T.coord p)⁻¹ • T.frame 0 p = 0 := by
        rw [Complex.normSq_apply]
        linear_combination (norm := module) (T.coord p)⁻¹.re • h - (T.coord p)⁻¹.im • h3
      refine (smul_ne_zero ?_ (h0 p)) h4
      rw [← hinv p h2]
      exact Complex.normSq_pos.2 (hne p h2) |>.ne'
  · by_cases hp : p ∈ tsupport T.cut
    · have hp := T.tsupport_cut hp
      rw [T.turned_of_mem hI hp, T.coeff_pairMap p hp, ← pairMap_I_smul hu.isAlmostComplexStructure]
      congr 1
      have h := T.coord_mul_inv hp
      funext k
      fin_cases k
      · simp [turnCoeff]
        ring
      · simp only [turnCoeff, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
          smul_eq_mul]
        linear_combination 2 * T.cut p * (1 + T.cut p) * Complex.I * h
    · beta_reduce
      rw [T.turned_of_notMem hp, hoff p (image_eq_zero_of_notMem_tsupport hp)]
      simp only [map_add, map_smul, (hI.2 p _).2.2, (T.turn_frame p).1]

end BareCurves.PointTwist
