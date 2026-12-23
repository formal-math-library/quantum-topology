import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open scoped Classical

/-- The meridian and the longitude meet in exactly one point, `(1, 1)`: the geometric count
behind `⟨μ, λ⟩ = 1`.
Catalogue: qt-def-meridian-and-longitude-of-a-torus. -/
theorem range_torusMeridian_inter_range_torusLongitude :
    Set.range torusMeridian ∩ Set.range torusLongitude = {(1, 1)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩
    simp only [torusMeridian, torusLongitude, ContinuousMap.coe_mk, Prod.mk.injEq] at hz hw
    exact ⟨hw.1.symm, hz.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩

/-- The meridian projects to the identity of the first factor: it winds once, positively, around
`S¹ × {1}`.
Catalogue: qt-def-meridian-and-longitude-of-a-torus. -/
theorem fst_comp_torusMeridian :
    (ContinuousMap.fst : C(Circle × Circle, Circle)).comp torusMeridian = ContinuousMap.id Circle :=
  ContinuousMap.ext fun _ => rfl

/-- The longitude projects to the identity of the second factor: it winds once, positively,
around `{1} × S¹`.
Catalogue: qt-def-meridian-and-longitude-of-a-torus. -/
theorem snd_comp_torusLongitude :
    (ContinuousMap.snd : C(Circle × Circle, Circle)).comp torusLongitude =
      ContinuousMap.id Circle :=
  ContinuousMap.ext fun _ => rfl

/-- The image of the meridian is the curve `S¹ × {1}`. -/
theorem range_torusMeridian : Set.range torusMeridian = {p | p.2 = 1} := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz⟩
    simp only [torusMeridian, ContinuousMap.coe_mk, Prod.mk.injEq] at hz
    exact hz.2.symm
  · rintro (rfl : b = 1)
    exact ⟨a, rfl⟩

/-- The image of the longitude is the curve `{1} × S¹`. -/
theorem range_torusLongitude : Set.range torusLongitude = {p | p.1 = 1} := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz⟩
    simp only [torusLongitude, ContinuousMap.coe_mk, Prod.mk.injEq] at hz
    exact hz.1.symm
  · rintro (rfl : a = 1)
    exact ⟨b, rfl⟩

/-- The meridian is a simple closed curve: it never passes twice through a point. -/
theorem torusMeridian_injective : Function.Injective torusMeridian := fun _ _ h =>
  congrArg Prod.fst h

/-- The longitude is a simple closed curve: it never passes twice through a point. -/
theorem torusLongitude_injective : Function.Injective torusLongitude := fun _ _ h =>
  congrArg Prod.snd h

/-- Both curves are based at the base point `(1, 1)` of the torus. -/
theorem torusMeridian_one_eq_torusLongitude_one :
    torusMeridian 1 = (1, 1) ∧ torusLongitude 1 = (1, 1) :=
  ⟨rfl, rfl⟩

/-- The meridian and the longitude are different curves: the point `(-1, 1)` lies on the first
and not on the second. -/
theorem torusMeridian_exp_pi_notMem_range_torusLongitude :
    torusMeridian (Circle.exp Real.pi) ∉ Set.range torusLongitude := by
  rintro ⟨w, hw⟩
  have h := congrArg (fun p : Circle × Circle => (p.1 : ℂ)) hw
  simp only [torusLongitude, torusMeridian, ContinuousMap.coe_mk, Circle.coe_one, Circle.coe_exp,
    Complex.exp_pi_mul_I] at h
  norm_num at h

/-- The sign of the single crossing: at `(1, 1)` the meridian run as `t ↦ μ(e^{it})` has velocity
`(i, 0)` and the longitude run as `t ↦ λ(e^{it})` has velocity `(0, i)`, so that in the order
`μ, λ` the two velocities form the positive frame of the product orientation of `S¹ × S¹`; this
is the local count behind `⟨μ, λ⟩ = 1`. -/
theorem hasDerivAt_torusMeridian_torusLongitude_at_crossing :
    HasDerivAt (fun t : ℝ =>
        (((torusMeridian (Circle.exp t)).1 : ℂ), ((torusMeridian (Circle.exp t)).2 : ℂ)))
      (Complex.I, 0) 0 ∧
    HasDerivAt (fun t : ℝ =>
        (((torusLongitude (Circle.exp t)).1 : ℂ), ((torusLongitude (Circle.exp t)).2 : ℂ)))
      (0, Complex.I) 0 := by
  have he : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simp only [Circle.coe_exp]
    refine h.congr_deriv ?_
    simp
  have hc : HasDerivAt (fun _ : ℝ => ((1 : Circle) : ℂ)) 0 0 := hasDerivAt_const _ _
  exact ⟨HasDerivAt.prodMk he hc, HasDerivAt.prodMk hc he⟩

end
