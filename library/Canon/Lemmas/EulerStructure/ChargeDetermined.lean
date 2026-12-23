/-
A charge field of the exterior of the great circle determines its charge.
-/
import Canon.Lemmas.EulerStructure.ExteriorDegree
import Canon.Lemmas.EulerStructure.TwistTurn
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Topology.WindingHom

/-!
# The charge of a field of the exterior of the unknot

If a field `u` of the exterior of the great circle has the pole degree `n` on the spanning disc
and represents `e_k`, then `k = 2 n - 1`: the pairing of the spinors of the opposite field and of
its twist along a knot vanishes on the knot alone, turns once around it and `2 n - 1` times along
the parallel of the great circle, which links the knot `k` times.

## Main results

* `Manifold3.ChargeDetermined.charge_eq`: a charge field determines the charge.
-/

open scoped Manifold ContDiff ComplexConjugate unitInterval
open Set Metric PoleDegree FundamentalGroup

noncomputable section

namespace Manifold3.ChargeDetermined

open Knot.SphereTube UnknotSurgery IsChargeStructure

section Tubes

variable {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The shrinking map is tangent to the identity on the core. -/
theorem hasFDerivAt_shrink :
    HasFDerivAt (fun p : ℝ × ℂ => (p.1, Knot.radialShrink 1 p.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => (Real.sqrt (1 + 1 * Complex.normSq w))⁻¹) 0 :=
    (((differentiableAt_const _).add ((differentiableAt_const _).mul
      (Knot.contDiff_normSq.differentiable (by simp) 0))).sqrt (by simp)).inv (by simp)
  have h2 := h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  have h3 : HasFDerivAt (Knot.radialShrink 1) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    refine h2.congr_fderiv ?_
    ext x
    simp
  exact ((hasFDerivAt_id (0 : ℝ)).prodMap ((0 : ℝ), (0 : ℂ)) h3).congr_fderiv
    (by ext x <;> simp)

/-- Two tubes with disjoint open solid tori, shrunk into them, are a tube of the two knots
together. -/
theorem exists_pairTube (T : Knot.Tube K) (T' : Knot.Tube K') (h0 : ∀ t, P 0 t = K 0 t)
    (h1 : ∀ t, P 1 t = K' 0 t) (hd : Disjoint T.openTube T'.openTube)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ TP : Knot.Tube P, TP.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ t w, TP 0 (t, w) = T 0 (t, Knot.radialShrink 1 w)) ∧
      ∀ t w, TP 1 (t, w) = T' 0 (t, Knot.radialShrink 1 w) := by
  set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Knot.radialShrink 1 p.2) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => zero_le_one)
  have hgi : ∀ p, Function.Injective (fderiv ℝ g p) :=
    fun p => Knot.fderiv_prod_radialShrink_injective zero_le_one p
  have hball : ∀ w, ‖Knot.radialShrink 1 w‖ < 1 := fun w => by
    have := Knot.mul_normSq_radialShrink_lt zero_le_one w
    rw [one_mul, Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (Knot.radialShrink 1 w)]
  set f : Fin 2 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i p => if i = 0 then T 0 (g p) else T' 0 (g p) with hf
  have hf0 : f 0 = T 0 ∘ g := funext fun p => if_pos rfl
  have hf1 : f 1 = T' 0 ∘ g := funext fun p => if_neg (by decide)
  have hgs' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ g := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hgs.contMDiff
  have hsm : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      (U : Knot.Tube L), ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (U 0 ∘ g) :=
    fun U => (U.contMDiff 0).comp hgs'
  have hinj : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      (U : Knot.Tube L) (p : ℝ × ℂ),
      Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (U 0 ∘ g) p) := by
    intro L U p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      mfderiv_comp p ((U.contMDiff_self 0).mdifferentiableAt (by simp))
        ((hgs.differentiable (by simp)) p).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (U.mfderiv_self_injective 0 _).comp (hgi p)
  have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨
    { toFun := f
      contMDiff' := fun i => ?_
      periodic' := fun i t w => ?_
      mfderiv_injective' := fun i p => ?_
      injective' := fun i j s t w w' h => ?_
      core' := fun i t => ?_ }, ?_, fun t w => congrFun hf0 (t, w),
        fun t w => congrFun hf1 (t, w)⟩
  · rcases hcases i with rfl | rfl
    · rw [hf0]; exact hsm T
    · rw [hf1]; exact hsm T'
  · rcases hcases i with rfl | rfl
    · rw [hf0]; exact T.periodic 0 t _
    · rw [hf1]; exact T'.periodic 0 t _
  · rcases hcases i with rfl | rfl
    · rw [hf0]; exact hinj T p
    · rw [hf1]; exact hinj T' p
  · have hin : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
        (U : Knot.Tube L) (a : ℝ) (z : ℂ), U 0 (a, Knot.radialShrink 1 z) ∈ U.openTube :=
      fun U a z => U.apply_mem_openTube_iff.2 (hball z)
    rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl <;>
      simp only [hf0, hf1, Function.comp_apply, hg] at h
    · obtain ⟨-, hw, hk⟩ := T.injective h
      exact ⟨rfl, Knot.radialShrink_injective zero_le_one hw, hk⟩
    · exact absurd (h ▸ hin T' t w') (hd.notMem_of_mem_left (hin T s w))
    · exact absurd (h ▸ hin T' s w) (hd.notMem_of_mem_left (hin T t w'))
    · obtain ⟨-, hw, hk⟩ := T'.injective h
      exact ⟨rfl, Knot.radialShrink_injective zero_le_one hw, hk⟩
  · rcases hcases i with rfl | rfl
    · rw [hf0, h0]
      simp [hg, T.core]
    · rw [hf1, h1]
      simp [hg, T'.core]
  · rw [Knot.Tube.preservesOrientation_sphere_iff_forall_exists]
    intro i
    refine ⟨(0, 0), ?_⟩
    have key : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
        (U : Knot.Tube L), U.PreservesOrientation (Manifold.sphereOrientation 3) →
        ∀ F : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F = U 0 ∘ g →
        0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
          (![(F (0, 0) : EuclideanSpace ℝ (Fin 4)),
            fderiv ℝ (fun y => (F y : EuclideanSpace ℝ (Fin 4))) (0, 0) (1, 0),
            fderiv ℝ (fun y => (F y : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, 1),
            fderiv ℝ (fun y => (F y : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, Complex.I)]
              a) b).det := by
      rintro L U hU F rfl
      have hg0 : g (0, 0) = (0, 0) := by simp [hg]
      have hfd : HasFDerivAt (fun y => ((U 0 ∘ g) y : EuclideanSpace ℝ (Fin 4)))
          ((fderiv ℝ (fun y => (U 0 y : EuclideanSpace ℝ (Fin 4))) (0, 0)).comp
            (ContinuousLinearMap.id ℝ (ℝ × ℂ))) (0, 0) := by
        have hd' := ((U.contDiff_coe 0).differentiable (by simp) (g (0, 0))).hasFDerivAt.comp
          (0, 0) hasFDerivAt_shrink
        rw [hg0] at hd'
        exact hd'
      rw [hfd.fderiv, ContinuousLinearMap.comp_id, Function.comp_apply, hg0]
      exact U.preservesOrientation_sphere_iff.1 hU 0 (0, 0)
    rcases hcases i with rfl | rfl
    · exact key T hT _ hf0
    · exact key T' hT' _ hf1

/-- Conjugating the tube does not change the twist along the knot. -/
theorem isTwistOn_conj {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {V : Knot.Tube K}
    {u v : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h : IsTwistOn R V u v) : IsTwistOn R V.conj u v := by
  have hcl : V.conj.closedTube = V.closedTube := by
    ext x
    constructor <;> intro hx <;> obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx <;>
      refine mem_iUnion.2 ⟨i, (t, conj w), ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa using hw
    · simp
    · simpa using hw
    · simp
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hcl ▸ h1, fun t w hw => ?_, fun x hx hn => h3 x hx (hcl ▸ hn)⟩
  have hd : ∀ a : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V.conj 0) (t, w) a =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, conj w) (a.1, conj a.2) := by
    intro a
    have h := congrArg (fun φ => φ a) (mfderiv_comp ((t, w) : ℝ × ℂ)
      (((V.contMDiff 0).mdifferentiable (by simp)) (Knot.Tube.discConj (t, w)))
      (((Knot.Tube.contMDiff_cle Knot.Tube.discConj).mdifferentiable (by simp)) (t, w)))
    refine h.trans ?_
    exact congrArg _ (Knot.Tube.mfderiv_cle Knot.Tube.discConj (t, w) a)
  obtain ⟨e1, e2⟩ := h2 t (conj w) (by rwa [Complex.norm_conj])
  rw [Complex.norm_conj] at e2
  refine ⟨e1.trans (Eq.trans (congrArg _ ?_) (hd (-1, 0)).symm),
    e2.trans (Eq.trans (congrArg _ ?_) (hd (_, _)).symm)⟩
  · exact Prod.ext rfl (map_zero _).symm
  · exact Prod.ext rfl (by rw [map_mul, Complex.conj_ofReal])

end Tubes

/-- The change of the logarithm along a loop that turns `n` times. -/
theorem logChange_of_winds {g : ℝ → ℂ} {n : ℤ} (h : Winds g n) :
    Complex.logChange (fun s : I => g (2 * Real.pi * s)) = n * (2 * Real.pi * Complex.I) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  rw [Complex.logChange_eq (ℓ := fun s : I => ℓ (2 * Real.pi * s))
    (hℓ.comp (by fun_prop)) fun s => he _]
  simpa using hn

/-- A loop without zeros turns some number of times. -/
theorem exists_winds {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ θ, g θ ≠ 0)
    (hp : g (2 * Real.pi) = g 0) : ∃ n, Winds g n := by
  obtain ⟨ℓ, hℓ, he⟩ := CircleLog.exists_continuous_log g hg h0
  have : Complex.exp (ℓ (2 * Real.pi) - ℓ 0) = 1 := by
    rw [Complex.exp_sub, he, he, hp, div_self (h0 0)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
  exact ⟨n, ℓ, hℓ, he, hn⟩

/-- The retraction to the disc of a point of modulus at least `1`. -/
theorem retract_real_mul {K : ℝ} (hK : 1 ≤ K) {z : ℂ} (hz : ‖z‖ = 1) :
    CircleLog.retract ((K : ℂ) * z) = z := by
  have hn : ‖(K : ℂ) * z‖ = K := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [CircleLog.retract, hn, max_eq_right hK, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (by linarith))]

/-- The nearest point of the exterior, in its coordinates. -/
def nearCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle × ℂ :=
  ((exteriorCoord x).1, CircleLog.retract (exteriorCoord x).2)

/-- A point of the exterior is its own nearest point. -/
theorem exteriorPoint_nearCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ (tube 0).exterior) : exteriorPoint (nearCoord x) = x := by
  conv_rhs => rw [← exteriorPoint_exteriorCoord hx]
  refine Subtype.ext ?_
  simp only [exteriorPoint, nearCoord, CircleLog.retract_of_mem (CircleLog.retract_mem _)]

/-- The nearest point of a point outside the exterior lies on the boundary torus. -/
theorem sndSq_nearCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ (tube 0).exterior) : sndSq (exteriorPoint (nearCoord x)) = 1 / 2 := by
  rw [mem_exterior_tube_iff, not_le] at hx
  have hn : ‖((Real.sqrt 2 : ℝ) : ℂ) * zCoord x‖ ^ 2 = 2 * (1 - sndSq x) := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt zero_le_two, norm_zCoord_sq]
  have h1 : 1 ≤ ‖((Real.sqrt 2 : ℝ) : ℂ) * zCoord x‖ := by
    nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) * zCoord x)]
  rw [sndSq_exteriorPoint, nearCoord, CircleLog.retract_of_mem (CircleLog.retract_mem _)]
  simp only [exteriorCoord, CircleLog.retract, norm_smul, max_eq_right h1, Real.norm_eq_abs,
    abs_inv, abs_norm]
  rw [inv_mul_cancel₀ (by linarith : ‖((Real.sqrt 2 : ℝ) : ℂ) * zCoord x‖ ≠ 0)]
  norm_num

/-- The nearest point is continuous off the great circle. -/
theorem continuousOn_nearCoord :
    ContinuousOn nearCoord {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | wCoord x ≠ 0} :=
  continuousOn_exteriorCoord.fst.prodMk
    (CircleLog.continuous_retract.comp_continuousOn continuousOn_exteriorCoord.snd)

/-- The coordinates of a point of the tube of the great circle shrunk to the radius `r ≤ 1`. -/
theorem nearCoord_tube {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (φ θ : ℝ) :
    nearCoord (tube 0 0 (φ, (r : ℂ) * rim θ)) = (Circle.exp θ, rim φ) ∧
      wCoord (tube 0 0 (φ, (r : ℂ) * rim θ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        ((r / Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) * rim θ := by
  have hn : ‖(r : ℂ) * rim θ‖ = r := by
    rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hR : rho (φ, (r : ℂ) * rim θ) = Real.sqrt (1 + r ^ 2) := by
    unfold rho
    rw [hn]
  have hw : wCoord (tubeFun 0 (φ, (r : ℂ) * rim θ)) =
      ((r / Real.sqrt (1 + r ^ 2) : ℝ) : ℂ) * rim θ := by
    rw [wCoord_tubeFun, hR]
    simp [twist]
    ring
  refine ⟨Prod.ext (Subtype.ext ?_) ?_, hw⟩
  · change (Circle.exp (Complex.arg (wCoord (tubeFun 0 _))) : ℂ) = (Circle.exp θ : ℂ)
    have hK : 0 < r / Real.sqrt (1 + r ^ 2) :=
      div_pos hr.1 (Real.sqrt_pos.2 (by positivity))
    rw [hw, circleExp_arg (mul_ne_zero (Complex.ofReal_ne_zero.2 hK.ne')
      (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero))), phase, norm_mul, norm_rim,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hK.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hK.ne'), Circle.coe_exp, rim]
  · change CircleLog.retract ((Real.sqrt 2 : ℝ) * zCoord (tubeFun 0 _)) = rim φ
    rw [zCoord_tubeFun, hR, ← mul_assoc, ← Complex.ofReal_mul]
    refine retract_real_mul ?_ (Complex.norm_exp_ofReal_mul_I φ)
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), one_mul]
    exact Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2])

variable {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

/-- **The degree on the spanning disc gives the charge.** -/
theorem charge_eq_degree {k : Fin 1 → ℤ} {n : ℤ} (h : IsChargeField (tube 0) k u)
    (hn : HasPoleDegree (exteriorDisc u) n) : k 0 = 2 * n - 1 := by
  obtain ⟨l, V₀, ⟨ū, ⟨u', hu', hop⟩, uo, tw, huo, htw₀, htwu⟩, hlink⟩ := h
  rw [range_collar_tube] at hu' hop huo htwu
  obtain ⟨V, hV, htw⟩ : ∃ V : Knot.Tube l, V.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsTwistOn (tube 0).exterior V uo tw := by
    rcases V₀.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
      Manifold3.stdOrientationRealComplex with h | h
    · exact ⟨V₀, fun i => by rw [Subsingleton.elim i 0]; exact h, htw₀⟩
    · refine ⟨V₀.conj, fun i => ?_, isTwistOn_conj htw₀⟩
      rw [Subsingleton.elim i 0]
      have := Knot.Tube.conj_preserves_neg h
      rwa [Manifold.Orientation.neg_neg] at this
  have huoR := huo.2.1
  have htwR := htwu.1
  -- the degrees of the two fields
  have hdo : HasPoleDegree (exteriorDisc uo) (1 - n) := exterior_degree_congr huo
    (exterior_degree_opposite hop hu'.2.1 huo.1 (exterior_degree_congr hu' hn))
  have hdt : HasPoleDegree (exteriorDisc tw) n := by
    obtain ⟨m, hm⟩ := exists_exterior_degree htwR
    have := hn.unique (fun ζ _ => exteriorCoeff_ne_zero htwu.2.1 _) (exterior_degree_congr htwu hm)
    rwa [this]
  -- the spinors
  have hret : ∀ (c : Circle) (ζ : ℂ),
      exteriorPoint (c, CircleLog.retract ζ) = exteriorPoint (c, ζ) := fun c ζ => Subtype.ext (by
    simp only [exteriorPoint, CircleLog.retract_of_mem (CircleLog.retract_mem ζ)])
  obtain ⟨So, hSo, hSox⟩ := exists_exterior_spinor _ (continuous_exteriorCoeff huoR)
    (exteriorCoeff_ne_zero huoR) fun c ζ => by rw [hret]
  obtain ⟨St, hSt, hStx⟩ := exists_exterior_spinor _ (continuous_exteriorCoeff htwR)
    (exteriorCoeff_ne_zero htwR) fun c ζ => by rw [hret]
  set hS : Circle × ℂ → ℂ := fun p => pairing (So p) (St p) with hhS
  have hhSc : Continuous hS := ((Complex.continuous_conj.comp hSo.fst).mul hSt.fst).add
    ((Complex.continuous_conj.comp hSo.snd).mul hSt.snd)
  have hsub : V.closedTube ⊆ (tube 0).closedTubeᶜ := by
    rw [← Knot.Tube.interior_exterior]
    exact htw.1
  -- the pairing vanishes on the knot alone
  have hne : ∀ p : Circle × ℂ, (∀ t, l 0 t ≠ exteriorPoint p) → hS p ≠ 0 := by
    intro p hp
    obtain ⟨hso, hso0⟩ := hSox p
    obtain ⟨hst, hst0⟩ := hStx p
    by_cases hmem : exteriorPoint p ∈ V.closedTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hx⟩ := mem_iUnion.1 hmem
      obtain rfl := Subsingleton.elim i 0
      rw [mem_closedBall_zero_iff] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hp t ((V.core 0 t).symm.trans hx)
      obtain ⟨e1, e2⟩ := htw.2.1 t w hw
      rw [← hx, e1, tubeCoord_eq] at hso
      rw [← hx, e2, tubeCoord_eq] at hst
      exact pairing_twist_ne_zero V hw hw0 hso hso0 hst hst0
    · rw [htw.2.2 _ (exteriorPoint_mem p) hmem] at hst
      have hfac := exists_factor (exteriorCoeff_ne_zero huoR p) hso hso0 hst
      set c := (conj (So p).1 * (St p).1 + conj (So p).2 * (St p).2) /
        ((So p).1 * conj (So p).1 + (So p).2 * conj (So p).2)
      have hc : c ≠ 0 := fun e => hst0 (by rw [hfac, e]; simp)
      have hval : hS p = c * pairing (So p) (So p) := by
        simp only [hhS]
        rw [hfac]
        unfold pairing
        ring
      rw [hval]
      exact mul_ne_zero hc (pairing_self_ne_zero hso0)
  -- the knot and the great circle as one link
  obtain ⟨P, hP0, hP1, hk⟩ := hlink 0
  have hdisj : Disjoint V.openTube (tube 0).openTube := by
    refine disjoint_left.2 fun x hx hx' => hsub (a := x) ?_ ?_
    · rw [Knot.Tube.closedTube_eq]; exact Or.inl hx
    · rw [Knot.Tube.closedTube_eq]; exact Or.inl hx'
  obtain ⟨TP, hTP, hTP0, hTP1⟩ := exists_pairTube (P := P) V (tube 0) hP0 hP1 hdisj hV
    (fun i => preserves_sphereOrientation 0 i)
  have hwne : ∀ x : P.complement,
      wCoord ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro x
    rw [← mem_complement_greatCircle, Knot.Link.mem_complement]
    intro i t e
    obtain rfl := Subsingleton.elim i 0
    exact (Knot.Link.mem_complement P _).1 x.2 1 t ((hP1 t).trans e)
  have hoff : ∀ x : P.complement, ∀ t,
      l 0 t ≠ exteriorPoint (nearCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    intro x t e
    by_cases hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (tube 0).exterior
    · rw [exteriorPoint_nearCoord hx] at e
      exact (Knot.Link.mem_complement P _).1 x.2 0 t ((hP0 t).trans e)
    · refine hsub (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, (V.core 0 t).trans e⟩) ?_
      rw [mem_closedTube_tube_iff]
      exact (sndSq_nearCoord hx).le
  -- the turns of the pairing along the meridian of the great circle
  obtain ⟨m, hm⟩ := exists_winds (g := fun θ => hS (Circle.exp θ, 1))
    (hhSc.comp (Circle.exp.continuous.prodMk continuous_const)) (fun θ => by
      refine hne _ fun t e => ?_
      refine hsub (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, (V.core 0 t).trans e⟩) ?_
      rw [mem_closedTube_tube_iff]
      change sndSq _ ≤ _
      rw [sndSq_exteriorPoint, CircleLog.retract_of_mem (by simp), norm_one]
      norm_num) (by simp)
  set H : P.complement → ℂ := fun x =>
    hS (nearCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) *
      wCoord ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ^ (-m)
    with hH
  have hwc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => wCoord x :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  have hHc : Continuous H := (hhSc.comp (continuousOn_nearCoord.comp_continuous
    continuous_subtype_val hwne)).mul
      ((hwc.comp continuous_subtype_val).zpow₀ _ fun x => Or.inl (hwne x))
  have hH0 : ∀ x, H x ≠ 0 := fun x => mul_ne_zero (hne _ (hoff x)) (zpow_ne_zero _ (hwne x))
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  have hshrink : ∀ θ, Knot.radialShrink 1 (rim θ) = (r : ℂ) * rim θ := fun θ => by
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, norm_rim, Complex.real_smul, hr]
    norm_num
  have hloop : ∀ i a b (s : I), ((TP.torusLoop i a b s : P.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        TP i ((b : ℝ) * (2 * Real.pi * s), rim ((a : ℝ) * (2 * Real.pi * s))) := fun i a b s => by
    rw [Knot.Tube.coe_torusLoop, rim]
    push_cast
    rfl
  -- around the knot
  have hmer0 : Complex.pathLogChange H (TP.torusLoop 0 1 0) = 2 * Real.pi * Complex.I := by
    have hmE : ∀ w ∈ closedBall (0 : ℂ) 1, V 0 (0, w) ∈ (tube 0).exterior := fun w hw =>
      interior_subset (htw.1 (mem_iUnion.2 ⟨0, (0, w), ⟨mem_univ _, hw⟩, rfl⟩))
    have hVc : Continuous fun w : ℂ => V 0 (0, w) :=
      (V.continuous 0).comp (continuous_const.prodMk continuous_id)
    have hco : ContinuousOn (fun w => nearCoord (V 0 (0, w))) (closedBall 0 1) :=
      continuousOn_nearCoord.comp hVc.continuousOn fun w hw => wCoord_ne_zero_of_mem (hmE w hw)
    have hb : ContinuousOn (fun w => fieldCoord (V 0 (0, w)) (tw (V 0 (0, w)))) (closedBall 0 1) :=
      continuousOn_fieldCoord_comp (F := fun _ => tw) hVc.continuousOn
        (htwR.1.comp hVc.continuousOn hmE)
    have hw := winds_pairing_twist V hV (hSo.comp_continuousOn hco) (hSt.comp_continuousOn hco) hb
      (fun w hw => by rw [(htw.2.1 0 w (mem_closedBall_zero_iff.1 hw)).2, tubeCoord_eq]; rfl)
      (fun w hw => by
        have h := hSox (nearCoord (V 0 (0, w)))
        rw [exteriorPoint_nearCoord (hmE w hw), (htw.2.1 0 w (mem_closedBall_zero_iff.1 hw)).1,
          tubeCoord_eq] at h
        exact h)
      (fun w hw => by
        have h := hStx (nearCoord (V 0 (0, w)))
        rw [exteriorPoint_nearCoord (hmE w hw)] at h
        exact h) hr01
    have hrm : ∀ ζ ∈ closedBall (0 : ℂ) 1, (r : ℂ) * ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ => by
      rw [mem_closedBall_zero_iff] at hζ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr01.1.le]
      exact mul_le_one₀ hr01.2.le (norm_nonneg _) hζ
    have hz := winds_of_ne_zero (g := fun ζ => wCoord (V 0 (0, (r : ℂ) * ζ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ^ (-m))
      (((hwc.comp (hVc.comp (continuous_const.mul continuous_id))).continuousOn).zpow₀ _
        fun ζ hζ => Or.inl (wCoord_ne_zero_of_mem (hmE _ (hrm ζ hζ))))
      fun ζ hζ => zpow_ne_zero _ (wCoord_ne_zero_of_mem (hmE _ (hrm ζ hζ)))
    have := logChange_of_winds (hw.mul hz)
    rw [add_zero, Int.cast_one, one_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    simp only [hH, hhS, hloop, hTP0, Int.cast_zero, zero_mul, Int.cast_one, one_mul, hshrink,
      Function.comp_apply]
  -- around the great circle
  have hmer1 : Complex.pathLogChange H (TP.torusLoop 1 1 0) = 0 := by
    set K : ℝ := r / Real.sqrt (1 + r ^ 2)
    have hK : (K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero hr01.1.ne' (Real.sqrt_pos.2 (by positivity)).ne')
    have hz : Winds (fun θ => ((K : ℂ) * rim θ) ^ (-m)) (-m) :=
      ⟨fun θ => ((-m : ℤ) : ℂ) * (Complex.log K + θ * Complex.I), by fun_prop, fun θ => by
        rw [Complex.exp_int_mul, Complex.exp_add, Complex.exp_log hK]
        rfl, by push_cast; ring⟩
    have := logChange_of_winds (hm.mul hz)
    rw [add_neg_cancel, Int.cast_zero, zero_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    obtain ⟨e1, e2⟩ := nearCoord_tube ⟨hr01.1, hr01.2.le⟩ 0 (2 * Real.pi * s)
    simp only [hH, hloop, hTP1, Int.cast_zero, zero_mul, Int.cast_one, one_mul, hshrink, e1, e2]
    simp [rim, K]
  -- along the great circle
  have hpar : Complex.pathLogChange H (TP.torusLoop 1 0 1) =
      ((2 * n - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hso' : ContinuousOn (fun ζ => So (1, ζ)) (closedBall 0 1) :=
      (hSo.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hst' : ContinuousOn (fun ζ => St (1, ζ)) (closedBall 0 1) :=
      (hSt.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hwo := hdo.winds_of_lift (fun ζ _ => exteriorCoeff_ne_zero huoR _) hso' fun ζ _ => hSox _
    have hwt := hdt.winds_of_lift (fun ζ _ => exteriorCoeff_ne_zero htwR _) hst' fun ζ _ => hStx _
    have hsum : ∀ φ, 0 < Complex.normSq (So (1, rim φ)).1 + Complex.normSq (So (1, rim φ)).2 :=
      fun φ => lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        fun e => sum_conj_ne_zero (hSox (1, rim φ)).2 (by
          rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← e,
            Complex.ofReal_zero])
    have hrim : Continuous fun φ => So (1, rim φ) :=
      hSo.comp (continuous_const.prodMk continuous_rim)
    have hwS := winds_of_pos
      (g := fun φ => Complex.normSq (So (1, rim φ)).1 + Complex.normSq (So (1, rim φ)).2)
      ((Complex.continuous_normSq.comp hrim.fst).add (Complex.continuous_normSq.comp hrim.snd))
      hsum (by rw [rim_two_pi])
    obtain ⟨ℓt, hℓt, het, hnt⟩ := hwt
    obtain ⟨ℓo, hℓo, heo, hno⟩ := hwo
    obtain ⟨ℓS, hℓS, heS, hnS⟩ := hwS
    have hw : Winds (fun φ => hS (1, rim φ)) (2 * n - 1) := by
      refine ⟨fun φ => ℓt φ + ℓS φ - ℓo φ, (hℓt.add hℓS).sub hℓo, fun φ => ?_, ?_⟩
      · have heq : tw (exteriorPoint (1, rim φ)) = uo (exteriorPoint (1, rim φ)) := by
          refine htw.2.2 _ (exteriorPoint_mem _) fun hmem => hsub hmem ?_
          rw [mem_closedTube_tube_iff]
          change sndSq _ ≤ _
          rw [sndSq_exteriorPoint, CircleLog.retract_of_mem (rim_mem φ), norm_rim]
          norm_num
        have hst := (hStx (1, rim φ)).1
        rw [heq] at hst
        have hfac := exists_factor (exteriorCoeff_ne_zero huoR _) (hSox (1, rim φ)).1
          (hSox (1, rim φ)).2 hst
        set c := (conj (So (1, rim φ)).1 * (St (1, rim φ)).1 +
          conj (So (1, rim φ)).2 * (St (1, rim φ)).2) /
          ((So (1, rim φ)).1 * conj (So (1, rim φ)).1 + (So (1, rim φ)).2 * conj (So (1, rim φ)).2)
        rw [Complex.exp_sub, Complex.exp_add, het, heS, heo,
          div_eq_iff (fun e => Complex.exp_ne_zero (ℓo φ) ((heo φ).trans e))]
        simp only [hhS]
        rw [hfac, Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
        unfold pairing
        ring
      · rw [show ℓt (2 * Real.pi) + ℓS (2 * Real.pi) - ℓo (2 * Real.pi) -
          (ℓt 0 + ℓS 0 - ℓo 0) = (ℓt (2 * Real.pi) - ℓt 0) + (ℓS (2 * Real.pi) - ℓS 0) -
            (ℓo (2 * Real.pi) - ℓo 0) by ring, hnt, hnS, hno]
        push_cast
        ring
    set K : ℝ := r / Real.sqrt (1 + r ^ 2)
    have hK : (K : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero hr01.1.ne' (Real.sqrt_pos.2 (by positivity)).ne')
    have := logChange_of_winds (hw.mul (winds_of_ne_zero (g := fun _ => (K : ℂ) ^ (-m))
      continuousOn_const fun _ _ => zpow_ne_zero _ hK))
    rw [add_zero] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    obtain ⟨e1, e2⟩ := nearCoord_tube ⟨hr01.1, hr01.2.le⟩ (2 * Real.pi * s) 0
    simp only [hH, hloop, hTP1, Int.cast_zero, zero_mul, Int.cast_one, one_mul, hshrink, e1, e2]
    simp [rim, K]
  -- the linking number
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube TP) :
    PathConnectedSpace P.complement)
  let Q : ∀ i, Path (TP.basePoint i) (TP.basePoint 1) := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := TP.exists_monoidHom_linkingMatrix hTP Q
    (![2 * Real.pi * Complex.I, 0] : Fin 2 → ℂ)
  let η : FundamentalGroup P.complement (TP.basePoint 1) →* Multiplicative ℂ :=
    MonoidHom.mk' (fun g => Complex.windingHom H hHc hH0 _ (MulOpposite.op g)) fun a b => by
      rw [MulOpposite.op_mul, map_mul, mul_comm]
  have hη : ∀ i (γ : Path (TP.basePoint i) (TP.basePoint i)),
      η (fundamentalGroupMulEquivOfPath (Q i) (fromPath (Path.Homotopic.Quotient.mk γ))) =
        Multiplicative.ofAdd (Complex.pathLogChange H γ) := fun i γ => by
    rw [fundamentalGroupMulEquivOfPath_mk]
    change Multiplicative.ofAdd (Complex.pathLogChange H ((Q i).symm.trans (γ.trans (Q i)))) = _
    rw [Complex.pathLogChange_trans hHc hH0, Complex.pathLogChange_trans hHc hH0,
      Complex.pathLogChange_symm hHc hH0]
    congr 1
    ring
  have hall : ∀ g, (η / ξ) g = 1 := TP.eq_one_of_forall_torusLoop _ Q fun i => by
    rw [MonoidHom.div_apply, hη, hξm, div_eq_one]
    fin_cases i
    · exact congrArg _ hmer0
    · exact congrArg _ hmer1
  have key := hall (fundamentalGroupMulEquivOfPath (Q 1)
    (fromPath (Path.Homotopic.Quotient.mk (TP.torusLoop 1 0 1))))
  rw [MonoidHom.div_apply, hη, hξp, div_eq_one, hpar] at key
  have key' := Multiplicative.ofAdd.injective key
  rw [Fin.sum_univ_two] at key'
  simp [Knot.Link.linkingMatrix] at key'
  rw [Knot.Link.sphereLinkingNumber_symm P 1 0, hk] at key'
  exact Int.cast_injective (α := ℂ) (by push_cast; exact key'.symm)

/-- **A field of the exterior of the unknot represents `e_k` for one `k` alone.** -/
theorem charge_eq {k k' : Fin 1 → ℤ} (h : IsChargeField (tube 0) k u)
    (h' : IsChargeField (tube 0) k' u) : k = k' := by
  obtain ⟨n, hn⟩ : ∃ n, HasPoleDegree (exteriorDisc u) n := by
    obtain ⟨l, V, ⟨ū, ⟨u', hu', -⟩, -⟩, -⟩ := h
    rw [range_collar_tube] at hu'
    exact exists_exterior_degree hu'.1
  funext i
  rw [Subsingleton.elim i 0, charge_eq_degree h hn, charge_eq_degree h' hn]

end Manifold3.ChargeDetermined
