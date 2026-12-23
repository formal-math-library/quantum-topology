/-
The flat tube has degenerate orbits.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.EmbeddedContact.SaddleStructure

/-!
# The axis of the flat tube

For the saddle form of speed zero the linearised flow along the axis is the identity, so in every
frame along the axis the potential of every cover is degenerate and has no canonical framing.  In
the frame of the tube the potential is zero along every trajectory, so that the operator of every
end is `∂ₛ + i ∂ₜ`.

## Main results

* `FarFloer.Taubes.FlatTube.not_isCanonicalFraming`.
* `FarFloer.Taubes.FlatTube.endOperator_flat`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact

noncomputable section

namespace FarFloer.Taubes.FlatTube

/-- Three-space. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The plane coordinates of a field over the point `c + τ t` of the axis. -/
def planeValue (ψ : (q : SolidTube) → TangentSpace (𝓡 3) q) (c τ t : ℝ) : ℂ :=
  ⟨(show Space3 from ψ (SaddleTube.axis (c + τ * t))) 0,
    (show Space3 from ψ (SaddleTube.axis (c + τ * t))) 1⟩

/-- A smooth field is smooth along the axis. -/
theorem differentiable_planeValue {ψ : (q : SolidTube) → TangentSpace (𝓡 3) q}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, ψ q⟩ : TangentBundle (𝓡 3) SolidTube))) (c τ : ℝ) :
    Differentiable ℝ (planeValue ψ c τ) := by
  have hax : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => SaddleTube.axis (c + τ * t) := by
    have h : (fun t : ℝ => SaddleTube.axis (c + τ * t)) =
        fun t => SolidTube.proj ((c + τ * t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      funext t
      simp [SaddleTube.axis, SolidTube.proj]
      rfl
    rw [h]
    exact (SolidTube.contMDiff_proj _).comp
      (((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const).contMDiff)
  have hs : ContDiff ℝ ∞ fun t : ℝ => (show Space3 from ψ (SaddleTube.axis (c + τ * t))) := by
    refine contMDiff_iff_contDiff.1 fun t₀ => ?_
    have h := (Bundle.contMDiffAt_totalSpace.1 ((hψ.comp hax) t₀)).2
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hax.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 3) (SaddleTube.axis (c + τ * t₀)))] with t ht
    show _ = tangentCoordChange (𝓡 3) (SaddleTube.axis (c + τ * t))
      (SaddleTube.axis (c + τ * t₀)) (SaddleTube.axis (c + τ * t)) _
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) ht]
    rfl
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.differentiable.comp
    (((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).differentiable.comp
      (hs.differentiable (by simp))).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).differentiable.comp
        (hs.differentiable (by simp))))

variable {ψ : (q : SolidTube) → TangentSpace (𝓡 3) q} {c τ : ℝ}

/-- In the frame of a field the linearised flow multiplies by a complex number. -/
theorem framedFlow_eq
    (hψ : ∀ a : ℝ, Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (SaddleTube.axis a)
      ![ψ (SaddleTube.axis a),
        SaddleStructure.structureMap 0 (SaddleTube.axis a) (ψ (SaddleTube.axis a))] = 1)
    (t : ℝ) :
    framedFlow (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0) ψ (SaddleTube.flow 0)
        (SaddleTube.axis c) (τ * t) =
      (starRingEnd ℂ (planeValue ψ c τ t) * planeValue ψ c τ 0) • ContinuousLinearMap.id ℝ ℂ := by
  have hy : SaddleTube.flow 0 (τ * t) (SaddleTube.axis c) = SaddleTube.axis (c + τ * t) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [SaddleTube.flow, SaddleTube.axis]
  have hD : ∀ (a : ℝ) (u v : Space3), Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0)
      (SaddleTube.axis a) ![u, v] = u 0 * v 1 - u 1 * v 0 := fun a u v => by
    erw [SaddleTube.extDeriv_saddleForm]
    simp [SaddleTube.axis]
  have hJ : ∀ (a : ℝ) (u : Space3),
      (show Space3 from SaddleStructure.structureMap 0 (SaddleTube.axis a) u) 0 = -(u 1) ∧
        (show Space3 from SaddleStructure.structureMap 0 (SaddleTube.axis a) u) 1 = u 0 := by
    intro a u
    have h := SaddleStructure.structureMap_apply 0 (SaddleTube.axis a) u
    constructor <;>
    · refine (congrArg (fun w : Space3 => w _) h).trans ?_
      simp [SaddleTube.axis]
  have hdiff : ∀ v : Space3, flowDifferential (SaddleTube.flow 0) (τ * t) (SaddleTube.axis c) v =
      v := fun v => by
    refine (SaddleTube.mfderiv_flow 0 (τ * t) (SaddleTube.axis c) v).trans ?_
    ext i
    fin_cases i <;> simp
  refine ContinuousLinearMap.ext fun z => ?_
  let y : SolidTube := SaddleTube.flow 0 (τ * t) (SaddleTube.axis c)
  let u : Space3 := ψ y
  let u₀ : Space3 := ψ (SaddleTube.axis c)
  let D : Space3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) y
  let b : Space3 := SaddleStructure.structureMap 0 y u
  let b₀ : Space3 := SaddleStructure.structureMap 0 (SaddleTube.axis c) u₀
  let w : Space3 := flowDifferential (SaddleTube.flow 0) (τ * t) (SaddleTube.axis c)
    (z.re • u₀ + z.im • b₀)
  have e1 : D.toContinuousLinearMap ![b, 0] 1 w = D ![b, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![u, 0] 1 w = D ![u, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0) ψ
      (SaddleTube.flow 0) (SaddleTube.axis c) (τ * t) z =
      (-(D ![u, b])⁻¹ * D.toContinuousLinearMap ![b, 0] 1 w) • (1 : ℂ) +
        ((D ![u, b])⁻¹ * D.toContinuousLinearMap ![u, 0] 1 w) • Complex.I := rfl
  have hw : w = z.re • u₀ + z.im • b₀ := hdiff _
  have hu : D ![u, b] = 1 := by
    have h1 := hψ (c + τ * t)
    rw [← hy] at h1
    exact h1
  have hD' : ∀ p q : Space3, D ![p, q] = p 0 * q 1 - p 1 * q 0 := fun p q => by
    show Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) y ![p, q] = _
    rw [show y = SaddleTube.axis (c + τ * t) from hy]
    exact hD _ p q
  have hb : b 0 = -(u 1) ∧ b 1 = u 0 := by
    show (show Space3 from SaddleStructure.structureMap 0 y u) 0 = _ ∧
      (show Space3 from SaddleStructure.structureMap 0 y u) 1 = _
    rw [show y = SaddleTube.axis (c + τ * t) from hy]
    exact hJ _ u
  have hu' : planeValue ψ c τ t = ⟨u 0, u 1⟩ := by
    show _ = (⟨(show Space3 from ψ y) 0, (show Space3 from ψ y) 1⟩ : ℂ)
    rw [show y = SaddleTube.axis (c + τ * t) from hy]
    rfl
  have hu₀ : planeValue ψ c τ 0 = ⟨u₀ 0, u₀ 1⟩ := by
    exact congrArg (fun a => (⟨(show Space3 from ψ (SaddleTube.axis a)) 0,
      (show Space3 from ψ (SaddleTube.axis a)) 1⟩ : ℂ)) (by simp : c + τ * 0 = c)
  rw [h, e1, e2, hu, inv_one, hw, hD', hD', hu', hu₀]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb.1, hb.2,
    show b₀ 0 = -(u₀ 1) from (hJ c u₀).1, show b₀ 1 = u₀ 0 from (hJ c u₀).2]
  apply Complex.ext <;> simp <;> ring

/-- Non-example: over the axis of the flat tube no border is a canonical framing, in any smooth
frame of area one. -/
theorem not_isCanonicalFraming
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, ψ q⟩ : TangentBundle (𝓡 3) SolidTube)))
    (hψ : ∀ a : ℝ, Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (SaddleTube.axis a)
      ![ψ (SaddleTube.axis a),
        SaddleStructure.structureMap 0 (SaddleTube.axis a) (ψ (SaddleTube.axis a))] = 1)
    (hper : SaddleTube.axis (c + τ) = SaddleTube.axis c)
    (b : SingularInstanton.Border CylinderField CylinderField) :
    ¬ IsCanonicalFraming (asymptoticPotential (SaddleTube.saddleForm 0)
      (SaddleStructure.structureMap 0) ψ (SaddleTube.flow 0) (SaddleTube.axis c) τ) b := by
  rintro ⟨P, ⟨hP, -, hr, -⟩, -⟩
  have hn := (hr 0 (left_mem_Icc.2 zero_le_one)).2.2.2
  rw [hP] at hn
  let g : ℝ → ℂ := fun t => starRingEnd ℂ (planeValue ψ c τ t) * planeValue ψ c τ 0
  have hg : Differentiable ℝ g := fun t =>
    ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp
      (differentiable_planeValue hs c τ)) t).mul_const _
  have hΦ : (fun t => framedFlow (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0) ψ
      (SaddleTube.flow 0) (SaddleTube.axis c) (τ * t)) =
      fun t => g t • ContinuousLinearMap.id ℝ ℂ := funext fun t => framedFlow_eq hψ t
  have hd : ∀ t, deriv (fun t' => g t' • ContinuousLinearMap.id ℝ ℂ) t =
      deriv g t • ContinuousLinearMap.id ℝ ℂ := fun t =>
    ((hg t).hasDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).deriv
  have hne : ∀ t, planeValue ψ c τ t ≠ 0 := fun t h0 => by
    have h := hψ (c + τ * t)
    erw [SaddleTube.extDeriv_saddleForm] at h
    rw [SaddleStructure.structureMap_apply 0 (SaddleTube.axis (c + τ * t))
      (ψ (SaddleTube.axis (c + τ * t)))] at h
    simp [SaddleTube.axis] at h
    have hre : (show Space3 from ψ (SaddleTube.axis (c + τ * t))) 0 = 0 := congrArg Complex.re h0
    have him : (show Space3 from ψ (SaddleTube.axis (c + τ * t))) 1 = 0 := congrArg Complex.im h0
    simp [SaddleTube.axis] at hre him
    rw [hre, him] at h
    simp at h
  have hg0 : ∀ t, g t ≠ 0 := fun t =>
    mul_ne_zero ((map_ne_zero _).2 (hne t)) (hne 0)
  have hinv : ∀ t, (g t • ContinuousLinearMap.id ℝ ℂ).inverse (g t) = 1 := fun t => by
    have h : ((g t • ContinuousLinearMap.id ℝ ℂ) : ℂ →L[ℝ] ℂ).IsInvertible :=
      ⟨ContinuousLinearEquiv.equivOfInverse (g t • ContinuousLinearMap.id ℝ ℂ)
        ((g t)⁻¹ • ContinuousLinearMap.id ℝ ℂ) (fun z => by simp [hg0 t])
        (fun z => by simp [hg0 t]), rfl⟩
    apply h.injective
    rw [h.self_apply_inverse]
    simp
  have hzero := hn g hg (fun t => ?_) fun t => ?_
  · exact hg0 0 (congrFun hzero 0)
  · show starRingEnd ℂ (planeValue ψ c τ (t + 1)) * _ = _
    congr 2
    have e : SaddleTube.axis (c + τ * (t + 1)) = SaddleTube.axis (c + τ * t) := by
      have h0 : ((c + τ : ℝ) : UnitAddCircle) = (c : UnitAddCircle) := congrArg Prod.snd hper
      refine Prod.ext rfl ?_
      show ((c + τ * (t + 1) : ℝ) : UnitAddCircle) = ((c + τ * t : ℝ) : UnitAddCircle)
      rw [show c + τ * (t + 1) = (c + τ * t) + ((c + τ) - c) by ring, AddCircle.coe_add,
        AddCircle.coe_sub, h0, sub_self, add_zero]
    exact congrArg (fun q : SolidTube =>
      (⟨(show Space3 from ψ q) 0, (show Space3 from ψ q) 1⟩ : ℂ)) e
  · rw [asymptoticPotential, congrFun hΦ t, hΦ, hd]
    simp [hinv, mulI]

/-- In the frame of the tube the linearised flow is the identity along every trajectory. -/
theorem framedFlow_flat (x : SolidTube) (t : ℝ) :
    framedFlow (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0) (SaddleStructure.field 0)
        (SaddleTube.flow 0) x t = ContinuousLinearMap.id ℝ ℂ := by
  refine ContinuousLinearMap.ext fun z => ?_
  let y : SolidTube := SaddleTube.flow 0 t x
  have hfield : ∀ q : SolidTube, (show Space3 from SaddleStructure.field 0 q) 0 = 1 ∧
      (show Space3 from SaddleStructure.field 0 q) 1 = 0 := fun q => by
    simp [SaddleStructure.field, SaddleStructure.fieldUpstairs]
  have hturn : ∀ (q : SolidTube) (u : Space3),
      (show Space3 from SaddleStructure.structureMap 0 q u) 0 = -(u 1) ∧
        (show Space3 from SaddleStructure.structureMap 0 q u) 1 = u 0 := by
    intro q u
    constructor <;>
    · refine (congrArg (fun w : Space3 => w _) (SaddleStructure.structureMap_apply 0 q u)).trans ?_
      simp
  let u : Space3 := SaddleStructure.field 0 y
  let u₀ : Space3 := SaddleStructure.field 0 x
  let b : Space3 := SaddleStructure.structureMap 0 y u
  let b₀ : Space3 := SaddleStructure.structureMap 0 x u₀
  let D : Space3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) y
  let w : Space3 := flowDifferential (SaddleTube.flow 0) t x (z.re • u₀ + z.im • b₀)
  have hw : w = z.re • u₀ + z.im • b₀ := by
    refine (SaddleTube.mfderiv_flow 0 t x _).trans ?_
    ext i
    fin_cases i <;> simp
  have e1 : D.toContinuousLinearMap ![b, 0] 1 w = D ![b, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![u, 0] 1 w = D ![u, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0)
      (SaddleStructure.field 0) (SaddleTube.flow 0) x t z =
      (-(D ![u, b])⁻¹ * D.toContinuousLinearMap ![b, 0] 1 w) • (1 : ℂ) +
        ((D ![u, b])⁻¹ * D.toContinuousLinearMap ![u, 0] 1 w) • Complex.I := rfl
  have hD : ∀ p q : Space3, D ![p, q] = p 0 * q 1 - p 1 * q 0 := fun p q => by
    refine (SaddleTube.extDeriv_saddleForm 0 y p q).trans ?_
    simp
  have hu : u 0 = 1 ∧ u 1 = 0 := hfield y
  have hu₀ : u₀ 0 = 1 ∧ u₀ 1 = 0 := hfield x
  have hb : b 0 = 0 ∧ b 1 = 1 := by
    refine ⟨(hturn y u).1.trans (by simp [hu.2]), (hturn y u).2.trans hu.1⟩
  have hb₀ : b₀ 0 = 0 ∧ b₀ 1 = 1 := by
    refine ⟨(hturn x u₀).1.trans (by simp [hu₀.2]), (hturn x u₀).2.trans hu₀.1⟩
  rw [h, e1, e2, hw, hD, hD, hD]
  simp [hu.1, hu.2, hu₀.1, hu₀.2, hb.1, hb.2, hb₀.1, hb₀.2]

/-- In the frame of the tube the operator of every end is `∂ₛ + i ∂ₜ`. -/
theorem endOperator_flat (x : SolidTube) (τ : ℝ) :
    endOperator (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0) (SaddleStructure.field 0)
        (SaddleTube.flow 0) x τ =
      cylinderOperator fun _ _ => ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  have hS : asymptoticPotential (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0)
      (SaddleStructure.field 0) (SaddleTube.flow 0) x τ = fun _ => 0 := funext fun t => by
    simp [asymptoticPotential, framedFlow_flat]
  simp only [endOperator, hS]
  congr 1
  funext s t
  simp only [switchedPotential, complexPart, Complex.ofReal_zero]
  ext z
  simp

end FarFloer.Taubes.FlatTube

end
