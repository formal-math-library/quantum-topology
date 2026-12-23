import Canon.Lemmas.Manifold3.SphereCircleComplement
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Topology.CirclePathTurn

/-!
# A knot and a great circle

The unit sphere of `ℂ²` is identified with the completed space so that the circle `z = 0` becomes
the unit circle of the plane.  A regular closed curve on the sphere off this circle and the pole
gives with it a link of two components; the angles of the components along loops are computed by
lifts.

## Main definitions and results

* `Canon.AxisLink.toThree`, `Canon.AxisLink.axisCurve`
* `Canon.AxisLink.exists_link`: the link.
* `Canon.AxisLink.isCyclic_sublink`: the group of the circle is cyclic.
* `Canon.AxisLink.exists_degree`: the angle of the circle is, up to sign, the winding of `z`.
-/

noncomputable section

open Set Metric Topology
open scoped ContDiff unitInterval

namespace Canon

namespace GaussIntegral

/-- A map of a simply connected space off a closed curve has a lift of the angle of the curve. -/
theorem exists_lift_sphereAngle_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ 1) {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] (F : C(P, SphereThree))
    (hF : ∀ q s, toSphereThree (γ s) ≠ F q) :
    ∃ θ : C(P, ℝ), ∀ q, ((θ q : ℝ) : AddCircle (1 : ℝ)) = sphereAngle γ (F q) := by
  obtain ⟨θ, hθc, hθ⟩ := exists_addCircle_lift (g := fun q => sphereAngle γ (F q))
    (continuous_iff_continuousAt.2 fun q =>
      (continuousAt_sphereAngle hγ hγp (hF q)).comp F.continuous.continuousAt)
  exact ⟨⟨θ, hθc⟩, hθ⟩

end GaussIntegral

/-- The turns of an angle along a loop at a point of the complement, from a lift. -/
theorem Link.toAdd_angleHom_fromPath (L : Link) {X : ↥(L.sphereImage)ᶜ} (r : Path X X)
    (i : Fin L.numComponents) (θ : C(ℝ, ℝ))
    (hθ : ∀ t : I, ((θ t : ℝ) : AddCircle (1 : ℝ)) =
      GaussIntegral.sphereAngle (L.curve i) (r t)) :
    (((L.angleHom X (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))).toAdd i : ℤ) : ℝ) =
      θ 1 - θ 0 := by
  let e := L.angleLift X i
  have hd : ((((e : ℝ) - θ 0 : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    have h0 := hθ 0
    rw [r.source] at h0
    rw [AddCircle.coe_sub, e.2, show ((θ 0 : ℝ) : AddCircle (1 : ℝ)) = _ from h0]
    exact sub_self _
  let Θ : C(I, ℝ) := ⟨fun t => θ t + ((e : ℝ) - θ 0), by fun_prop⟩
  have h := turns_eq e (r.map (L.componentAngle i).continuous) Θ (fun t => by
    show (((θ t : ℝ) + ((e : ℝ) - θ 0) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, hd, add_zero, hθ t]
    rfl) (by simp [Θ])
  refine Eq.trans ?_ (h.trans (by simp [Θ]; ring))
  rfl

namespace AxisLink

open Manifold3

/-- The coordinates `(w.re, w.im, z.im, z.re)` of a point `(z, w)` of `ℂ²`. -/
def toFour (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(x 1).re, (x 1).im, (x 0).im, (x 0).re]

theorem norm_toFour (x : EuclideanSpace ℂ (Fin 2)) : ‖toFour x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
  simp [toFour, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The point `(z, w)` with given coordinates `(w.re, w.im, z.im, z.re)`. -/
def ofFour (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(y 3 : ℂ) + y 2 * Complex.I, (y 0 : ℂ) + y 1 * Complex.I]

theorem toFour_ofFour (y : EuclideanSpace ℝ (Fin 4)) : toFour (ofFour y) = y := by
  ext i
  fin_cases i <;> simp [toFour, ofFour]

theorem ofFour_toFour (x : EuclideanSpace ℂ (Fin 2)) : ofFour (toFour x) = x := by
  ext i
  fin_cases i <;> simp [toFour, ofFour]

/-- The unit sphere of `ℂ²` as the completed space, `(1, 0)` going to the added point. -/
def toThree : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ SphereThree where
  toFun x := ⟨toFour x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_toFour]; exact mem_sphere_zero_iff_norm.1 x.2)⟩
  invFun y := ⟨ofFour y, mem_sphere_zero_iff_norm.2 (by
    rw [← norm_toFour, toFour_ofFour]; exact mem_sphere_zero_iff_norm.1 y.2)⟩
  left_inv x := Subtype.ext (ofFour_toFour x)
  right_inv y := Subtype.ext (toFour_ofFour y)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

/-- Stereographic projection from `(1, 0)`. -/
def stereo (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(x 1).re / (1 - (x 0).re), (x 1).im / (1 - (x 0).re), (x 0).im / (1 - (x 0).re)]

theorem ofSphereThree_toThree (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ofSphereThree (toThree x) = stereo x := by
  ext i
  fin_cases i <;> simp [ofSphereThree, toThree, toFour, stereo]

theorem toThree_eq_northPole_iff (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    toThree x = SphereThree.northPole ↔ ((x : EuclideanSpace ℂ (Fin 2)) 0).re = 1 := by
  rw [SphereThree.eq_northPole_iff]
  simp [toThree, toFour]

/-- The unit circle of the plane. -/
def axisCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]

theorem contDiff_axisCurve : ContDiff ℝ ∞ axisCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [axisCurve] <;> fun_prop

theorem periodic_axisCurve : Function.Periodic axisCurve 1 := fun t => by
  simp [axisCurve, mul_add]

/-- The point of parameter `t` of the circle `z = 0`. -/
def axisPoint (t : ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk 0 (Circle.exp (2 * Real.pi * t) : ℂ) (by
    rw [norm_zero, Circle.norm_coe]; norm_num)

theorem toSphereThree_axisCurve (t : ℝ) :
    toSphereThree (axisCurve t) = toThree (axisPoint t) := by
  have hs : sqLength (axisCurve t) = 1 := by simp [sqLength, axisCurve]
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [toSphereThree, SphereThree.mk', hs] <;>
    simp [toThree, toFour, axisPoint, axisCurve, Circle.coe_exp, Complex.exp_re, Complex.exp_im] <;> ring

theorem deriv_axisCurve_ne_zero (t : ℝ) : deriv axisCurve t ≠ 0 := by
  intro h
  have hd := (contDiff_axisCurve.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
  rw [h] at hd
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  rw [map_zero] at h0 h1
  have hlin : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have e0 := h0.unique ((hlin.cos).congr_of_eventuallyEq (.of_forall fun s => by simp [axisCurve]))
  have e1 := h1.unique ((hlin.sin).congr_of_eventuallyEq (.of_forall fun s => by simp [axisCurve]))
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp [Real.pi_ne_zero] at e0 e1
  simp [e0, e1] at this

theorem exists_axisPoint_eq (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hx : (x : EuclideanSpace ℂ (Fin 2)) 0 = 0) : ∃ t, axisPoint t = x := by
  have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 := by
    have h := ComplexSphere.norm_sq_add x
    rw [hx, norm_zero] at h
    nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]
  obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨s / (2 * Real.pi), ComplexSphere.ext (by simp [axisPoint, hx]) ?_⟩
  rw [axisPoint, ComplexSphere.mk_one, mul_div_cancel₀ _ (by positivity), hs]

theorem range_axisPoint : range axisPoint =
    {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} :=
  Subset.antisymm (range_subset_iff.2 fun _ => rfl) fun x hx => exists_axisPoint_eq x hx

/-- **The link.** A regular simple closed curve of the sphere off the circle `z = 0` and off
`(1, 0)` forms with this circle a link of two components. -/
theorem exists_link {γ : ℝ → EuclideanSpace ℂ (Fin 2)} (hn : ∀ t, ‖γ t‖ = 1)
    (hγ : ContDiff ℝ ∞ γ) (hγp : Function.Periodic γ 1) (hγd : ∀ t, deriv γ t ≠ 0)
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hγ0 : ∀ t, γ t 0 ≠ 0)
    (hγ1 : ∀ t, (γ t 0).re ≠ 1) :
    ∃ (L : Link) (K A : Fin L.numComponents), K ≠ A ∧ (∀ i, i = K ∨ i = A) ∧
      L.curve A = axisCurve ∧
      (∀ t, toSphereThree (L.curve K t) = toThree ⟨γ t, mem_sphere_zero_iff_norm.2 (hn t)⟩) ∧
      L.sphereImage = toThree '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 ∨
        (x : EuclideanSpace ℂ (Fin 2)) ∈ range γ} := by
  let pt : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun t =>
    ⟨γ t, mem_sphere_zero_iff_norm.2 (hn t)⟩
  have hpt : ∀ t, toSphereThree (stereo (γ t)) = toThree (pt t) := fun t => by
    rw [show stereo (γ t) = ofSphereThree (toThree (pt t)) from (ofSphereThree_toThree (pt t)).symm]
    exact toSphereThree_ofSphereThree fun h => hγ1 t ((toThree_eq_northPole_iff _).1 h)
  have hden : ∀ t, (1 : ℝ) - (γ t 0).re ≠ 0 := fun t => sub_ne_zero.2 (hγ1 t).symm
  have hco : ∀ i, ContDiff ℝ ∞ fun t => γ t i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp hγ
  have hre : ∀ i, ContDiff ℝ ∞ fun t => (γ t i).re := fun i => Complex.reCLM.contDiff.comp (hco i)
  have him : ∀ i, ContDiff ℝ ∞ fun t => (γ t i).im := fun i => Complex.imCLM.contDiff.comp (hco i)
  have hK : ContDiff ℝ ∞ fun t => stereo (γ t) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hre 1).div (contDiff_const.sub (hre 0)) hden
    · exact (him 1).div (contDiff_const.sub (hre 0)) hden
    · exact (him 0).div (contDiff_const.sub (hre 0)) hden
  -- the inverse of the projection
  let ι : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 2) := fun y =>
    ofFour (toSphereThree y).1
  have hι : Differentiable ℝ ι := by
    have hc : ∀ j : Fin 4, Differentiable ℝ fun y : EuclideanSpace ℝ (Fin 3) =>
        (toSphereThree y).1 j := by
      intro j
      have hs : Differentiable ℝ sqLength := by unfold sqLength; fun_prop
      fin_cases j <;> simp [toSphereThree, SphereThree.mk'] <;>
        simp only [div_eq_mul_inv] <;>
        exact Differentiable.fun_mul (by fun_prop)
          (Differentiable.fun_inv (by fun_prop) fun y => (sqLength_add_one_pos y).ne')
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.differentiable.comp
      (differentiable_pi.2 fun i => ?_)
    fin_cases i
    · exact (Complex.ofRealCLM.differentiable.comp (hc 3)).add
        ((Complex.ofRealCLM.differentiable.comp (hc 2)).mul_const Complex.I)
    · exact (Complex.ofRealCLM.differentiable.comp (hc 0)).add
        ((Complex.ofRealCLM.differentiable.comp (hc 1)).mul_const Complex.I)
  have hKd : ∀ t, deriv (fun t => stereo (γ t)) t ≠ 0 := fun t h => hγd t <| by
    have hd := (hK.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
    rw [h] at hd
    have h' := (hι _).hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero] at h'
    refine (h'.congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv
    show γ s = ofFour (toSphereThree (stereo (γ s))).1
    rw [hpt]
    exact (ofFour_toFour _).symm
  have hne : ∀ s t, stereo (γ s) ≠ axisCurve t := fun s t h => hγ0 s <| by
    have h' := congrArg toSphereThree h
    rw [hpt, toSphereThree_axisCurve] at h'
    exact congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      (x : EuclideanSpace ℂ (Fin 2)) 0) (toThree.injective h')
  let L : Link :=
    { numComponents := 2
      curve := ![fun t => stereo (γ t), axisCurve]
      smooth := by intro i; fin_cases i; exacts [hK, contDiff_axisCurve]
      periodic := by
        intro i; fin_cases i
        exacts [fun t => congrArg stereo (hγp t), periodic_axisCurve]
      deriv_ne_zero := by intro i; fin_cases i; exacts [hKd, deriv_axisCurve_ne_zero]
      eq_imp := by
        intro i j s t h
        fin_cases i <;> fin_cases j
        · refine ⟨rfl, hγi s t ?_⟩
          have h' := congrArg toSphereThree (show stereo (γ s) = stereo (γ t) from h)
          rw [hpt, hpt] at h'
          exact congrArg Subtype.val (toThree.injective h')
        · exact absurd h (hne s t)
        · exact absurd (Eq.symm h) (hne t s)
        · refine ⟨rfl, ?_⟩
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
          simp [axisCurve] at h0 h1
          obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
            (Real.Angle.cos_sin_inj h0 h1)
          refine ⟨-k, ?_⟩
          have hp : (2 * Real.pi) ≠ 0 := by positivity
          refine mul_left_cancel₀ hp ?_
          push_cast
          linarith }
  refine ⟨L, (0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one, fun i : Fin 2 => ?_, rfl, hpt, ?_⟩
  · fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      change Fin 2 at i
      fin_cases i
      · exact ⟨pt t, Or.inr ⟨t, rfl⟩, (hpt t).symm⟩
      · exact ⟨axisPoint t, Or.inl rfl, (toSphereThree_axisCurve t).symm⟩
    · rintro _ ⟨x, hx | ⟨t, ht⟩, rfl⟩
      · obtain ⟨t, rfl⟩ := exists_axisPoint_eq x hx
        exact ⟨axisCurve t, mem_iUnion.2 ⟨(1 : Fin 2), t, rfl⟩, toSphereThree_axisCurve t⟩
      · exact ⟨stereo (γ t), mem_iUnion.2 ⟨(0 : Fin 2), t, rfl⟩,
          (hpt t).trans (congrArg toThree (Subtype.ext ht))⟩

/-- The sublink of the circle alone is the circle `z = 0`. -/
theorem sphereImage_sublink {L : Link} {A : Fin L.numComponents} (hA : L.curve A = axisCurve) :
    (L.sublink {A}).sphereImage =
      toThree '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} := by
  have hidx : ∀ i, (L.sublink {A}).curve i = axisCurve := fun i => (congrArg L.curve
    (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem ({A} : Finset _) rfl i))).trans hA
  have himage : (L.sublink {A}).image = range axisCurve := by
    refine Subset.antisymm (iUnion_subset fun i => by rw [hidx]) ?_
    exact subset_iUnion_of_subset ⟨0, by simp [Link.sublink]⟩ (by rw [hidx])
  rw [Link.sphereImage, himage, ← range_axisPoint, ← range_comp, ← range_comp]
  exact congrArg range (funext toSphereThree_axisCurve)

/-- The group of the circle is cyclic. -/
theorem isCyclic_sublink {L : Link} {A : Fin L.numComponents} (hA : L.curve A = axisCurve)
    (x : ↥((L.sublink {A}).sphereImage)ᶜ) :
    IsCyclic (knotGroup (L.sublink {A}).sphereImage x) := by
  have hS := sphereImage_sublink hA
  let e : ↥((L.sublink {A}).sphereImage)ᶜ ≃ₜ Circle × ball (0 : ℂ) 1 :=
    ((Homeomorph.setCongr (by rw [hS, ← toThree.image_compl]; rfl)).trans
      ((toThree.image _).symm.trans ComplexSphere.complCircleHomeomorph)).trans
      (Homeomorph.prodComm _ _)
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  obtain ⟨g⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv
    (ball (0 : ℂ) 1) (e x)
  exact ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, Circle × ball (0 : ℂ) 1)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans g).isCyclic.2 inferInstance

/-- **The winding about the circle.** Along a loop off `z = 0` the angle of the circle gains a
fixed sign times the turns of the phase of `z`. -/
theorem exists_degree {L : Link} {A : Fin L.numComponents} (hA : L.curve A = axisCurve) :
    ∃ d : ℤ, IsUnit d ∧ ∀ (F : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)),
      F 1 = F 0 → ∀ (h0 : ∀ t, (F t : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) (α : C(ℝ, ℝ)),
      (∀ t, Circle.exp (2 * Real.pi * α t) = RevolutionTorus.direction _ (h0 t)) →
      ∃ θ : C(ℝ, ℝ), (∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) =
          GaussIntegral.sphereAngle (L.curve A) (toThree (F t))) ∧
        θ 1 - θ 0 = d * (α 1 - α 0) := by
  rw [hA]
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  have : SimplyConnectedSpace (ℝ × ball (0 : ℂ) 1) := SimplyConnectedSpace.prod
  let P : C(ℝ × ball (0 : ℂ) 1, SphereThree) := ⟨fun q => toThree
    (ComplexSphere.complCircleHomeomorph.symm (q.2, Circle.exp (2 * Real.pi * q.1))).1, by fun_prop⟩
  obtain ⟨θ₀, hθ₀⟩ := GaussIntegral.exists_lift_sphereAngle_comp
    (contDiff_axisCurve.of_le (by simp)) periodic_axisCurve P fun q s h => by
      rw [toSphereThree_axisCurve] at h
      exact (ComplexSphere.complCircleHomeomorph.symm _).2
        ((congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
          (x : EuclideanSpace ℂ (Fin 2)) 0) (toThree.injective h)).symm.trans rfl)
  have hP : ∀ (t : ℝ) (a : ball (0 : ℂ) 1), P (t + 1, a) = P (t, a) := fun t a => by
    simp [P, mul_add]
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ t a, θ₀ (t + 1, a) - θ₀ (t, a) = d := by
    let a₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
    obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (show
      ((θ₀ (0 + 1, a₀) - θ₀ (0, a₀) : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, hθ₀, hθ₀, hP, sub_self])
    refine ⟨d, fun t a => ?_⟩
    have h := lift_sub_eq (θ := fun q : ℝ × ball (0 : ℂ) 1 => θ₀ (q.1 + 1, q.2)) (η := θ₀)
      (by fun_prop) θ₀.continuous
      (fun q => by simp only [hθ₀, hP])
      (t, a) (0, a₀)
    rw [zsmul_eq_mul, mul_one] at hd
    linarith
  have hdn : ∀ (n : ℤ) t a, θ₀ (t + n, a) = θ₀ (t, a) + n * d := by
    intro n t a
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hd (t + (n : ℤ)) a
      push_cast at h ih ⊢
      rw [add_assoc] at h
      linarith
    | pred n ih =>
      have h := hd (t + ((-(n : ℤ) - 1 : ℤ) : ℝ)) a
      push_cast at h ih ⊢
      rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring] at h
      linarith
  have key : ∀ (F : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)), F 1 = F 0 →
      ∀ (h0 : ∀ t, (F t : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) (α : C(ℝ, ℝ)),
      (∀ t, Circle.exp (2 * Real.pi * α t) = RevolutionTorus.direction _ (h0 t)) →
      ∃ θ : C(ℝ, ℝ), (∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) =
          GaussIntegral.sphereAngle axisCurve (toThree (F t))) ∧
        θ 1 - θ 0 = d * (α 1 - α 0) := by
    intro F hF h0 α hα
    let w : C(ℝ, ball (0 : ℂ) 1) := ⟨fun t => ⟨(F t : EuclideanSpace ℂ (Fin 2)) 1,
      mem_ball_zero_iff.2 (ComplexSphere.norm_coord_one_lt_one (h0 t))⟩,
      ((ComplexSphere.continuous_coord 1).comp F.continuous).subtype_mk _⟩
    refine ⟨⟨fun t => θ₀ (α t, w t), by fun_prop⟩, fun t => ?_, ?_⟩
    · show ((θ₀ (α t, w t) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [hθ₀]
      refine congrArg (fun y => GaussIntegral.sphereAngle axisCurve (toThree y)) ?_
      refine congrArg Subtype.val
        (a₂ := (⟨F t, h0 t⟩ : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
          (x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0})) ?_
      rw [Homeomorph.symm_apply_eq]
      exact Prod.ext (Subtype.ext rfl) (hα t)
    · have hw : w 1 = w 0 := Subtype.ext (congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
        => (x : EuclideanSpace ℂ (Fin 2)) 1) hF)
      obtain ⟨n, hn⟩ : ∃ n : ℤ, α 1 = α 0 + n := by
        have h := (hα 1).trans ((Circle.ext (by
          rw [RevolutionTorus.coe_direction, RevolutionTorus.coe_direction, hF])).trans (hα 0).symm)
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
        exact ⟨n, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hn]; ring)⟩
      show θ₀ (α 1, w 1) - θ₀ (α 0, w 0) = _
      rw [hw, hn, hdn]
      ring
  refine ⟨d, ?_, key⟩
  -- a loop on which the angle turns once
  have hS := sphereImage_sublink hA
  obtain ⟨x, hx⟩ := ((L.sublink {A}).isPathConnected_complement).nonempty
  obtain ⟨g, hg⟩ := (L.sublink {A}).exists_angleHom_eq ⟨x, hx⟩ fun _ => 1
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let i₀ : Fin (L.sublink {A}).numComponents := ⟨0, by simp [Link.sublink]⟩
  let r' : Path ((L.sublink {A}).complementMap ⟨x, hx⟩) ((L.sublink {A}).complementMap ⟨x, hx⟩) :=
    r.map (L.sublink {A}).complementMap.continuous
  let F : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun t => toThree.symm (r'.extend t), toThree.symm.continuous.comp
      (continuous_subtype_val.comp r'.continuous_extend)⟩
  have h0 : ∀ t, (F t : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := fun t h => (r'.extend t).2
    (hS.symm.le ⟨F t, h, toThree.apply_symm_apply _⟩)
  let u : C(ℝ, Circle) := ⟨fun t => RevolutionTorus.direction _ (h0 t), by
    refine Continuous.subtype_mk (((ComplexSphere.continuous_coord 0).comp F.continuous).div
      (Complex.continuous_ofReal.comp ((ComplexSphere.continuous_coord 0).comp F.continuous).norm)
      fun t => ?_) _
    simpa using h0 t⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (u 0)
  obtain ⟨β, ⟨-, hβ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u 0 e₀ he₀
  obtain ⟨θ, hθ, hval⟩ := key F (by simp [F]) h0 ⟨fun t => β t / (2 * Real.pi), by fun_prop⟩
    fun t => by
      show Circle.exp (2 * Real.pi * (β t / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
      exact congrFun hβ t
  have hturn := (L.sublink {A}).toAdd_angleHom_fromPath r' i₀ θ fun t => by
    rw [hθ, show (L.sublink {A}).curve i₀ = axisCurve from (congrArg L.curve
      (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem ({A} : Finset _) rfl i₀))).trans hA]
    show _ = GaussIntegral.sphereAngle axisCurve (r' t).1
    simp [F]
  have hone : (((L.sublink {A}).angleHom _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk r'))).toAdd i₀ : ℤ) = 1 := congrFun hg i₀
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((congrFun hβ 1).trans
    (Eq.trans (show u 1 = u 0 from Circle.ext (by
      simp [u, F]))
      (congrFun hβ 0).symm))
  rw [hone, hval] at hturn
  refine IsUnit.of_mul_eq_one n ?_
  have : ((1 : ℤ) : ℝ) = ((d * n : ℤ) : ℝ) := by
    rw [hturn]
    push_cast
    simp only [ContinuousMap.coe_mk, hn]
    field_simp
    ring
  exact_mod_cast this.symm

end AxisLink

end Canon

end
