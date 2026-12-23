import Canon.Bridge.Proofs.Manifold3.LensKnot
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter

/-!
# The torus about the axis of a link of a knot and a great circle

On a thin torus about the circle `z = 0` of the sphere, off the knot, the circle around the axis
links the axis once and the knot not at all, and the circle along it links the knot as the axis
does and the axis not at all.

## Main results

* `Canon.AxisLink.angleHom_axisTorus`
-/

noncomputable section

open Set Metric Topology Manifold3
open scoped unitInterval

namespace Canon

/-- The angles along the image of a straight loop of a torus in the complement, from a lift. -/
theorem Link.toAdd_angleHom_torus (L : Link) (T : C(Torus, ↥(L.sphereImage)ᶜ)) (P Q : ℤ)
    (i : Fin L.numComponents) (θ : C(ℝ, ℝ))
    (hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle (L.curve i)
      (T (Circle.exp (2 * Real.pi * t) ^ Q, Circle.exp (2 * Real.pi * t) ^ P))) :
    (((L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass P Q))).toAdd i : ℤ) : ℝ) =
      θ 1 - θ 0 := by
  have h1 : (T.comp (torusCurve P Q)) 1 = T 1 := congrArg T (by simp [torusCurve, Prod.ext_iff])
  rw [torusBaseClass, mapOfEq_comp T (torusCurve P Q) _ rfl h1, FundamentalGroup.mapOfEq_apply]
  exact L.toAdd_angleHom_fromPath
    ((circlePath.map (T.comp (torusCurve P Q)).continuous).cast h1.symm h1.symm) i θ
    fun t => hθ t

namespace AxisLink

/-- The point `(r v, √(1 - r²) u)` of the sphere, `r` clamped to `[0, 1]`. -/
def axisTorus (r : ℝ) (P : Torus) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.mk ((projIcc 0 1 zero_le_one r : ℝ) * (P.2 : ℂ))
    ((√(1 - (projIcc 0 1 zero_le_one r : ℝ) ^ 2) : ℝ) * (P.1 : ℂ)) (by
      have h0 := (projIcc 0 1 zero_le_one r).2
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ h0.1 h0.2)), Real.norm_eq_abs, sq_abs,
        add_sub_cancel])

theorem continuous_axisTorus : Continuous fun P : ℝ × Torus => axisTorus P.1 P.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

theorem axisTorus_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Torus) :
    (axisTorus r P : EuclideanSpace ℂ (Fin 2)) 0 = (r : ℂ) * (P.2 : ℂ) ∧
      (axisTorus r P : EuclideanSpace ℂ (Fin 2)) 1 = ((√(1 - r ^ 2) : ℝ) : ℂ) * (P.1 : ℂ) := by
  simp [axisTorus, projIcc_of_mem _ hr]

theorem norm_axisTorus_zero {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (P : Torus) :
    ‖(axisTorus r P : EuclideanSpace ℂ (Fin 2)) 0‖ = r := by
  rw [(axisTorus_of_mem hr P).1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.1]

/-- **The linking numbers on the torus about the axis.** -/
theorem angleHom_axisTorus {L : Link} {K A : Fin L.numComponents} (hKA : K ≠ A)
    (hLA : L.curve A = axisCurve) {F : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (hLK : ∀ t, toSphereThree (L.curve K t) = toThree (F t))
    (hF0 : ∀ t, (F t : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0) {α : C(ℝ, ℝ)}
    (hα : ∀ t, Circle.exp (2 * Real.pi * α t) = RevolutionTorus.direction _ (hF0 t))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hεK : ∀ t, ε < ‖(F t : EuclideanSpace ℂ (Fin 2)) 0‖)
    {T : C(Torus, ↥(L.sphereImage)ᶜ)} (hT : ∀ P, (T P).1 = toThree (axisTorus ε P)) :
    ∃ d : ℤ, IsUnit d ∧ (L.linkingNumber hKA : ℝ) = d * (α 1 - α 0) ∧
      (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 1 0))).toAdd K = 0 ∧
      (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 0 1))).toAdd K =
        L.linkingNumber hKA ∧
      (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 1 0))).toAdd A = d ∧
      (L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass 0 1))).toAdd A = 0 := by
  obtain ⟨d, hd, hdeg⟩ := exists_degree hLA
  refine ⟨d, hd, ?_, ?_⟩
  · have hF1 : F 1 = F 0 := toThree.injective (by
      rw [← hLK, ← hLK]; exact congrArg toSphereThree (by simpa using L.periodic K 0))
    obtain ⟨θ, hθ, hθd⟩ := hdeg F hF1 hF0 α hα
    obtain ⟨θ', hθ', hθ'd⟩ :=
      GaussIntegral.exists_lift_sphereAngle (L.areDisjointLoops hKA.symm)
    have heq := lift_sub_eq (θ := fun t : I => θ t) (η := θ') (by fun_prop) θ'.continuous
      (fun t => by rw [hθ, hθ', hLK]) 1 0
    have e : L.linkingNumber hKA = Canon.linkingNumber (L.areDisjointLoops hKA.symm) :=
      Canon.linkingNumber_comm (L.areDisjointLoops hKA.symm)
    rw [e, ← hθ'd, ← heq]
    simpa using hθd
  -- lifts over the homotopies to the axis
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.le, hε1.le⟩
  have hhom : ∀ c : C(ℝ, Torus), c 1 = c 0 → ∃ θ : C(ℝ × ℝ, ℝ),
      (∀ q, ((θ q : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle (L.curve K)
        (toThree (axisTorus (projIcc 0 ε hε.le q.1) (c q.2)))) ∧
        θ (ε, 1) - θ (ε, 0) = θ (0, 1) - θ (0, 0) := by
    intro c hc
    have : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.prod
    have hG : Continuous fun q : ℝ × ℝ => toThree (axisTorus (projIcc 0 ε hε.le q.1) (c q.2)) :=
      toThree.continuous.comp (continuous_axisTorus.comp
        (((continuous_subtype_val.comp (continuous_projIcc (h := hε.le))).comp
          continuous_fst).prodMk (c.continuous.comp continuous_snd)))
    let G : C(ℝ × ℝ, SphereThree) := ⟨_, hG⟩
    obtain ⟨θ, hθ⟩ := GaussIntegral.exists_lift_sphereAngle_comp ((L.smooth K).of_le (by simp))
      (L.periodic K) G fun q s h => by
        rw [hLK] at h
        have h' := (projIcc 0 ε hε.le q.1).2
        have hn := norm_axisTorus_zero (r := (projIcc 0 ε hε.le q.1 : ℝ))
          ⟨h'.1, h'.2.trans hε1.le⟩ (c q.2)
        rw [← show F s = axisTorus _ _ from toThree.injective h] at hn
        linarith [hεK s, h'.2]
    have hθ' : ∀ q, ((θ q : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle (L.curve K)
        (toThree (axisTorus (projIcc 0 ε hε.le q.1) (c q.2))) := hθ
    refine ⟨θ, hθ', ?_⟩
    have := lift_sub_eq (θ := fun r : ℝ => θ (r, 1)) (η := fun r : ℝ => θ (r, 0))
      (by fun_prop) (by fun_prop) (fun r => by simp only [hθ', hc]) ε 0
    linarith
  let around : C(ℝ, Torus) := ⟨fun t => (1, Circle.exp (2 * Real.pi * t)), by fun_prop⟩
  let along : C(ℝ, Torus) := ⟨fun t => (Circle.exp (2 * Real.pi * t), 1), by fun_prop⟩
  have hK : ∀ (c : C(ℝ, Torus)) (P Q : ℤ) (θ : C(ℝ × ℝ, ℝ)),
      (∀ q, ((θ q : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle (L.curve K)
        (toThree (axisTorus (projIcc 0 ε hε.le q.1) (c q.2)))) →
      (∀ t, c t = (Circle.exp (2 * Real.pi * t) ^ Q, Circle.exp (2 * Real.pi * t) ^ P)) →
      (((L.angleHom (T 1) (FundamentalGroup.mapOfEq T rfl (torusBaseClass P Q))).toAdd K : ℤ) : ℝ) =
        θ (ε, 1) - θ (ε, 0) := by
    intro c P Q θ hθ hc
    refine L.toAdd_angleHom_torus T P Q K ⟨fun t => θ (ε, t), by fun_prop⟩ fun t => ?_
    rw [hT, ← hc]
    exact (hθ (ε, t)).trans (by rw [projIcc_right])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨θ, hθ, hθd⟩ := hhom around (by simp [around])
    have hconst := lift_sub_eq (θ := fun t : ℝ => θ (0, t)) (η := fun _ => θ (0, 0))
      (by fun_prop) continuous_const (fun t => by
        rw [hθ, hθ, projIcc_left]
        refine congrArg (fun x => GaussIntegral.sphereAngle (L.curve K) (toThree x)) ?_
        exact ComplexSphere.ext (by simp [(axisTorus_of_mem h0 _).1])
          (by simp [(axisTorus_of_mem h0 _).2, around])) 1 0
    have h := hK around 1 0 θ hθ (fun t => by simp [around])
    have : ((_ : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := h.trans (hθd.trans (by simpa using hconst))
    exact_mod_cast this
  · obtain ⟨θ, hθ, hθd⟩ := hhom along (by simp [along])
    obtain ⟨θ', hθ', hθ'd⟩ := GaussIntegral.exists_lift_sphereAngle (L.areDisjointLoops hKA)
    have hcore := lift_sub_eq (θ := fun t : I => θ (0, (t : ℝ))) (η := θ') (by fun_prop)
      θ'.continuous (fun t => by
        rw [hθ, hθ', hLA, toSphereThree_axisCurve, projIcc_left]
        refine congrArg (fun x => GaussIntegral.sphereAngle (L.curve K) (toThree x)) ?_
        exact ComplexSphere.ext (by simp [(axisTorus_of_mem h0 _).1, axisPoint])
          (by simp [(axisTorus_of_mem h0 _).2, axisPoint, along])) 1 0
    have h := hK along 0 1 θ hθ (fun t => by simp [along])
    have : ((_ : ℤ) : ℝ) = ((L.linkingNumber hKA : ℤ) : ℝ) :=
      h.trans (hθd.trans (hcore.trans hθ'd))
    exact_mod_cast this
  all_goals
    have hdir : ∀ P h, RevolutionTorus.direction ((axisTorus ε P : EuclideanSpace ℂ (Fin 2)) 0) h =
        P.2 := fun P h => by
      ext
      rw [RevolutionTorus.coe_direction, norm_axisTorus_zero hε', (axisTorus_of_mem hε' P).1,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hε.ne')]
    have hne : ∀ P, (axisTorus ε P : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := fun P =>
      norm_ne_zero_iff.1 (by rw [norm_axisTorus_zero hε']; exact hε.ne')
    have hcont : ∀ c : C(ℝ, Torus), Continuous fun t => axisTorus ε (c t) := fun c =>
      continuous_axisTorus.comp (continuous_const.prodMk c.continuous)
  · obtain ⟨θ, hθ, hθd⟩ := hdeg ⟨_, hcont around⟩ (by simp [around]) (fun t => hne _)
      (ContinuousMap.id ℝ) fun t => (hdir (around t) _).symm
    have h := L.toAdd_angleHom_torus T 1 0 A θ fun t => by simp [hθ, hT, around]
    rw [hθd] at h
    simpa using h
  · obtain ⟨θ, hθ, hθd⟩ := hdeg ⟨_, hcont along⟩ (by simp [along]) (fun t => hne _)
      (ContinuousMap.const ℝ 0) fun t => Eq.trans (by simp [along]) (hdir (along t) _).symm
    have h := L.toAdd_angleHom_torus T 0 1 A θ fun t => by simp [hθ, hT, along]
    rw [hθd] at h
    simpa using h

end AxisLink

end Canon

end
