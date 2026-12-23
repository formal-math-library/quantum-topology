/-
A field twisted in a thin slab by an isotopy of a hypersurface across it.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowSlab
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Conjugate
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Twists of a field in a slab

An isotopy with compact support of a hypersurface across a field changes the field in a thin slab
on one side of it, so that the orbit leaving a point of the hypersurface has, after crossing the
slab, the old orbit of the moved point.  In a family of isotopies the rates of a function along
the twisted fields are continuous.

## Main definitions

* `Canon.Sutured.IsEdgeIsotopy`, `Canon.Sutured.twistProfile`, `Canon.Sutured.twistMap`,
  `Canon.Sutured.twistField`

## Main results

* `Canon.Sutured.contMDiff_twistField`, `Canon.Sutured.twistField_eq`
* `Canon.Sutured.flow_twist`, `Canon.Sutured.continuous_rateAlong_twistField`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- An isotopy that keeps `h` and moves only points of `L`. -/
structure IsEdgeIsotopy (h : N → ℝ) (L : Set N) (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => Φ q.1 q.2
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => (Φ q.1).symm q.2
  zero : ∀ y, Φ 0 y = y
  height_eq : ∀ t y, h (Φ t y) = h y
  fix : ∀ t, ∀ y ∉ L, Φ t y = y

namespace IsEdgeIsotopy

variable {h : N → ℝ} {L : Set N} {Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΦ : IsEdgeIsotopy h L Φ)

include hΦ in
omit [IsManifold (𝓡 3) ∞ N] in
/-- The inverse stages fix what the stages fix. -/
theorem symm_fix (t : ℝ) {y : N} (hy : y ∉ L) : (Φ t).symm y = y := by
  conv_lhs => rw [← hΦ.fix t y hy]
  exact (Φ t).symm_apply_apply y

include hΦ in
omit [IsManifold (𝓡 3) ∞ N] in
/-- A stage carries the points of a set around `L` at height zero into it. -/
theorem apply_mem {W : Set N} (hW : L ∩ {y | h y = 0} ⊆ W) (t : ℝ) {y : N} (hy : y ∈ W)
    (hy0 : h y = 0) : Φ t y ∈ W := by
  by_cases h1 : Φ t y ∈ L
  · exact hW ⟨h1, (hΦ.height_eq t y).trans hy0⟩
  · have h2 : Φ t y = y := (Φ t).injective (hΦ.fix t _ h1)
    rwa [h2]

end IsEdgeIsotopy

/-- From zero before `ε / 4` to one after `ε / 2`. -/
def twistProfile (ε t : ℝ) : ℝ := Real.smoothTransition ((t - ε / 4) / (ε / 4))

/-- A time shift with derivative one at zero and at most `ε / 8` in size. -/
def twistShift (ε r : ℝ) : ℝ := ε / 8 * Real.sin (r / (ε / 8))

theorem contDiff_twistProfile (ε : ℝ) : ContDiff ℝ ∞ (twistProfile ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_twistShift (ε : ℝ) : ContDiff ℝ ∞ (twistShift ε) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _))

theorem twistProfile_of_le {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε / 4) : twistProfile ε t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem twistProfile_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : ε / 2 ≤ t) : twistProfile ε t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem abs_twistShift_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) : |twistShift ε r| ≤ ε / 8 := by
  rw [twistShift, abs_mul, abs_of_pos (by linarith : 0 < ε / 8)]
  exact mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)

theorem hasDerivAt_twistShift {ε : ℝ} (hε : 0 < ε) : HasDerivAt (twistShift ε) 1 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).div_const (ε / 8)).sin.const_mul (ε / 8)
  refine h.congr_deriv ?_
  simp
  field_simp

variable (ψ : ℝ → N → N) (time : N → ℝ) (S : Set N) (ε : ℝ) (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

open Classical in
/-- Short orbits of the twisted field: in the slab the old orbits moved by the isotopy. -/
def twistMap (r : ℝ) (x : N) : N :=
  if x ∈ S then ψ (time x + twistShift ε r) (Φ (twistProfile ε (time x + twistShift ε r))
    ((Φ (twistProfile ε (time x))).symm (slabFoot ψ time x)))
  else ψ (twistShift ε r) x

/-- The twisted field. -/
def twistField : N → EuclideanSpace ℝ (Fin 3) :=
  GraphSplitting.velocity (n := 3) (twistMap ψ time S ε Φ)

variable {ψ} {time} {S} {ε} {Φ} {Z : N → EuclideanSpace ℝ (Fin 3)} {h : N → ℝ} {W L : Set N}

/-- The short orbits start at their points. -/
theorem twistMap_zero (hψ : IsFlowOf ψ Z) (x : N) : twistMap ψ time S ε Φ 0 x = x := by
  by_cases hx : x ∈ S
  · rw [twistMap, if_pos hx]
    simp [twistShift, slabFoot, ← hψ.map_add, hψ.map_zero]
  · rw [twistMap, if_neg hx]
    simp [twistShift, hψ.map_zero]

/-- Off the moved part of the slab the short orbits are the old ones. -/
theorem twistMap_of_notMem (hψ : IsFlowOf ψ Z) (hB : IsFlowSlab ψ h W ε S time)
    (hΦ : IsEdgeIsotopy h L Φ) {x : N}
    (hx : x ∉ (fun q : ℝ × N => ψ q.1 q.2) '' (Icc (ε / 8) (5 * ε / 8) ×ˢ (L ∩ {y | h y = 0})))
    (r : ℝ) : twistMap ψ time S ε Φ r x = ψ (twistShift ε r) x := by
  by_cases hxS : x ∈ S
  swap
  · rw [twistMap, if_neg hxS]
  rw [twistMap, if_pos hxS]
  have hval : ψ (time x + twistShift ε r) (slabFoot ψ time x) = ψ (twistShift ε r) x := by
    rw [slabFoot, ← hψ.map_add, show time x + twistShift ε r + -time x = twistShift ε r by ring]
  by_cases hL : slabFoot ψ time x ∈ L
  swap
  · rw [hΦ.symm_fix _ hL, hΦ.fix _ _ hL, hval]
  have hout : time x ∉ Icc (ε / 8) (5 * ε / 8) := fun ht =>
    hx ⟨(time x, slabFoot ψ time x), ⟨ht, hL, (hB.foot_mem hxS).2⟩, IsFlowSlab.flow_foot hψ x⟩
  have habs := abs_le.1 (abs_twistShift_le hB.pos r)
  have hε := hB.pos
  rcases not_and_or.1 hout with h1 | h1 <;> have h2 := lt_of_not_ge h1
  · rw [twistProfile_of_le hε (by linarith), twistProfile_of_le hε (by linarith),
      (Φ 0).apply_symm_apply, hval]
  · rw [twistProfile_of_ge hε (by linarith), twistProfile_of_ge hε (by linarith),
      (Φ 1).apply_symm_apply, hval]

variable [T2Space N]

/-- The short orbits of a smooth family of isotopies are smooth in all three variables. -/
theorem contMDiff_twistMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hψ : IsFlowOf ψ Z) (hh : Continuous h) (hB : IsFlowSlab ψ h W ε S time) (hL : IsCompact L)
    (hLW : L ∩ {y | h y = 0} ⊆ W) {Φ : V → ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : ∀ v, IsEdgeIsotopy h L (Φ v))
    (hs : ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : (V × ℝ) × N => Φ q.1.1 q.1.2 q.2)
    (hs' : ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (V × ℝ) × N => (Φ q.1.1 q.1.2).symm q.2) :
    ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (V × ℝ) × N => twistMap ψ time S ε (Φ q.1.1) q.1.2 q.2 := by
  set M := (fun q : ℝ × N => ψ q.1 q.2) ''
    (Icc (ε / 8) (5 * ε / 8) ×ˢ (L ∩ {y | h y = 0})) with hM
  have hMc : IsClosed M := ((isCompact_Icc.prod
    (hL.inter_right (isClosed_eq hh continuous_const))).image hψ.continuous).isClosed
  have hMS : M ⊆ S := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    refine (hB.flow_mem z (hLW hz) hz.2 t ?_).1
    rw [abs_lt]
    constructor <;> linarith [hB.pos, ht.1, ht.2]
  intro q
  by_cases hq : q.2 ∈ S
  · have hmem : ∀ᶠ p : (V × ℝ) × N in 𝓝 q, p.2 ∈ S :=
      continuous_snd.continuousAt.eventually_mem (hB.isOpen.mem_nhds hq)
    have ht : ContMDiffAt (𝓘(ℝ, V × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (V × ℝ) × N => time p.2) q :=
      (hB.contMDiffOn.contMDiffAt (hB.isOpen.mem_nhds hq)).comp q contMDiffAt_snd
    have hf : ContMDiffAt (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : (V × ℝ) × N => slabFoot ψ time p.2) q :=
      ((hB.contMDiffOn_foot hψ).contMDiffAt (hB.isOpen.mem_nhds hq)).comp q contMDiffAt_snd
    have hv : ContMDiffAt (𝓘(ℝ, V × ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
        (fun p : (V × ℝ) × N => p.1.1) q :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt
    have hr : ContMDiffAt (𝓘(ℝ, V × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (V × ℝ) × N => twistShift ε p.1.2) q :=
      (((contDiff_twistShift ε).comp contDiff_snd).contMDiff.comp contMDiff_fst).contMDiffAt
    have hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (twistProfile ε) := (contDiff_twistProfile ε).contMDiff
    have h1 := hs'.contMDiffAt.comp q
      ((hv.prodMk_space (hβ.contMDiffAt.comp q ht)).prodMk hf)
    have h2 := hs.contMDiffAt.comp q
      ((hv.prodMk_space (hβ.contMDiffAt.comp q (ht.add hr))).prodMk h1)
    have h3 := hψ.contMDiff.contMDiffAt.comp q ((ht.add hr).prodMk h2)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with p hp
    simp only [twistMap, if_pos hp]
    rfl
  · have hmem : ∀ᶠ p : (V × ℝ) × N in 𝓝 q, p.2 ∉ M :=
      continuous_snd.continuousAt.eventually_mem
        (hMc.isOpen_compl.mem_nhds fun h => hq (hMS h))
    refine ((hψ.contMDiff.comp ((((contDiff_twistShift ε).comp contDiff_snd).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt (x := q)).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with p hp
    exact twistMap_of_notMem hψ hB (hΦ _) hp _

variable (hψ : IsFlowOf ψ Z) (hh : Continuous h) (hB : IsFlowSlab ψ h W ε S time)
  (hL : IsCompact L) (hLW : L ∩ {y | h y = 0} ⊆ W) (hΦ : IsEdgeIsotopy h L Φ)

include hψ hh hB hL hLW hΦ in
/-- The short orbits are smooth in time and point. -/
theorem contMDiff_twistMap_time :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × N => twistMap ψ time S ε Φ q.1 q.2 := by
  have hc : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun q : (ℝ × ℝ) × N => ((q.1.2, q.2) : ℝ × N) :=
    (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiff_twistMap (V := ℝ) hψ hh hB hL hLW (fun _ => hΦ) (hΦ.contMDiff.comp hc)
    (hΦ.contMDiff_symm.comp hc)).comp (((contMDiff_const (c := (0 : ℝ))).prodMk_space
      contMDiff_fst).prodMk contMDiff_snd)

include hψ hh hB hL hLW hΦ in
/-- The twisted field is smooth. -/
theorem contMDiff_twistField : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, twistField ψ time S ε Φ x⟩ : TangentBundle (𝓡 3) N) :=
  GraphSplitting.contMDiff_velocity (contMDiff_twistMap_time hψ hh hB hL hLW hΦ)
    (twistMap_zero hψ)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The velocity of a smooth family at a point is that of its curve there. -/
theorem velocity_eq_of_hasMFDerivAt {G : ℝ → N → N}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N => G q.1 q.2) {x : N}
    {D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => G r x) 0 D) :
    GraphSplitting.velocity (n := 3) G x = D 1 := by
  have h1 := (hG.mdifferentiable (by simp) ((0 : ℝ), x)).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const x (0 : ℝ)))
  exact (DFunLike.congr_fun (hasMFDerivAt_unique hD h1) (1 : ℝ)).symm

include hψ hh hB hL hLW hΦ in
/-- Off the moved part of the slab the twisted field is the old one. -/
theorem twistField_eq {x : N}
    (hx : x ∉ (fun q : ℝ × N => ψ q.1 q.2) '' (Icc (ε / 8) (5 * ε / 8) ×ˢ (L ∩ {y | h y = 0}))) :
    twistField ψ time S ε Φ x = Z x := by
  have h0 : twistShift ε 0 = 0 := by simp [twistShift]
  have hψ0 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => ψ t x) (twistShift ε 0)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z x)) := by
    have h1 := hψ.isIntegralCurve x 0
    simp only [hψ.map_zero] at h1
    rw [h0]
    exact h1
  have h1 := hψ0.comp (0 : ℝ) (hasDerivAt_twistShift hB.pos).hasFDerivAt.hasMFDerivAt
  rw [twistField, velocity_eq_of_hasMFDerivAt (contMDiff_twistMap_time hψ hh hB hL hLW hΦ)
    (h1.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      twistMap_of_notMem hψ hB hΦ hx r))]
  show ((1 : ℝ →L[ℝ] ℝ) ((1 : ℝ) • (1 : ℝ))) • Z x = Z x
  simp

include hψ hh hB hL hLW hΦ in
/-- The old orbits moved by the isotopy are orbits of the twisted field in the slab. -/
theorem isMIntegralCurveOn_twist {z : N} (hz : z ∈ W) (hz0 : h z = 0) :
    IsMIntegralCurveOn (I := 𝓡 3) (fun t => ψ t (Φ (twistProfile ε t) z))
      (fun y => twistField ψ time S ε Φ y) (Ioo (-ε) ε) := by
  intro t ht
  refine HasMFDerivAt.hasMFDerivWithinAt ?_
  set γ : ℝ → N := fun t => ψ t (Φ (twistProfile ε t) z) with hγ
  have hzw : Φ (twistProfile ε t) z ∈ W := hΦ.apply_mem hLW _ hz hz0
  obtain ⟨hS, htime⟩ := hB.flow_mem _ hzw ((hΦ.height_eq _ _).trans hz0) t (abs_lt.2 ht)
  have hfoot := hB.foot_flow hψ hzw ((hΦ.height_eq _ _).trans hz0) (abs_lt.2 ht)
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    hψ.contMDiff.comp (contMDiff_id.prodMk (hΦ.contMDiff.comp
      ((contDiff_twistProfile ε).contMDiff.prodMk contMDiff_const)))
  have hd := (hγs.mdifferentiable (by simp) t).hasMFDerivAt
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t with hDdef
  have hd' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ (t + twistShift ε 0) D := by
    rw [show t + twistShift ε 0 = t by simp [twistShift]]
    exact hd
  have h1 := hd'.comp (0 : ℝ) ((hasDerivAt_twistShift hB.pos).const_add t).hasFDerivAt.hasMFDerivAt
  have heq : (fun r => twistMap ψ time S ε Φ r (γ t)) = fun r => γ (t + twistShift ε r) := by
    funext r
    simp only [twistMap, γ, if_pos hS, htime, hfoot, (Φ _).symm_apply_apply]
  have hv : twistField ψ time S ε Φ (γ t) = D 1 := by
    rw [twistField, velocity_eq_of_hasMFDerivAt (contMDiff_twistMap_time hψ hh hB hL hLW hΦ)
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => congrFun heq r))]
    show D ((1 : ℝ) • (1 : ℝ)) = D 1
    rw [one_smul]
  refine hd.congr_mfderiv (ContinuousLinearMap.ext fun c : ℝ => ?_)
  show D c = c • twistField ψ time S ε Φ (γ t)
  rw [hv, ← D.map_smul, smul_eq_mul, mul_one]

include hψ hh hB hL hLW hΦ in
/-- An orbit of the twisted flow crosses the slab to the old orbit of the moved point and stays on
it while that avoids the moved part. -/
theorem flow_twist {χ : ℝ → N → N} (hχ : IsFlowOf χ (twistField ψ time S ε Φ)) {z : N}
    (hz : z ∈ W) (hz0 : h z = 0) :
    (∀ t ∈ Ioo (-ε) ε, χ t z = ψ t (Φ (twistProfile ε t) z)) ∧
      ∀ b : ℝ, (∀ t ∈ Ico ε b, ψ t (Φ 1 z) ∉ (fun q : ℝ × N => ψ q.1 q.2) ''
          (Icc (ε / 8) (5 * ε / 8) ×ˢ (L ∩ {y | h y = 0}))) →
        ∀ t ∈ Ioo (ε / 2) b, χ t z = ψ t (Φ 1 z) := by
  have hv : ContMDiff (𝓡 3) (𝓡 3).tangent 1
      fun x => (⟨x, twistField ψ time S ε Φ x⟩ : TangentBundle (𝓡 3) N) :=
    (contMDiff_twistField hψ hh hB hL hLW hΦ).of_le (by simp)
  have hε := hB.pos
  have h1 : EqOn (fun t => χ t z) (fun t => ψ t (Φ (twistProfile ε t) z)) (Ioo (-ε) ε) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨by linarith, hε⟩ hv
      ((hχ.isIntegralCurve z).isMIntegralCurveOn _)
      (isMIntegralCurveOn_twist hψ hh hB hL hLW hΦ hz hz0)
      (by simp [hχ.map_zero, twistProfile_of_le hε (by linarith : (0 : ℝ) ≤ ε / 4), hΦ.zero,
        hψ.map_zero])
  refine ⟨fun t ht => h1 ht, fun b hout t ht => ?_⟩
  have hb : ε / 2 < b := ht.1.trans ht.2
  have hc : IsMIntegralCurveOn (I := 𝓡 3) (fun t => ψ t (Φ 1 z))
      (fun y => twistField ψ time S ε Φ y) (Ioo (ε / 2) b) := by
    intro u hu
    by_cases huε : u < ε
    · have h3 := isMIntegralCurveOn_twist hψ hh hB hL hLW hΦ hz hz0 u ⟨by linarith [hu.1], huε⟩
      have h4 := h3.hasMFDerivAt (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], huε⟩)
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      have hev : (fun t => ψ t (Φ 1 z)) =ᶠ[𝓝 u] fun t => ψ t (Φ (twistProfile ε t) z) := by
        filter_upwards [Ioi_mem_nhds hu.1] with r hr
        rw [twistProfile_of_ge hε (le_of_lt hr)]
      have h5 := h4.congr_of_eventuallyEq hev
      show HasMFDerivAt _ _ _ _
        ((1 : ℝ →L[ℝ] ℝ).smulRight (twistField ψ time S ε Φ (ψ u (Φ 1 z))))
      rw [show ψ u (Φ 1 z) = ψ u (Φ (twistProfile ε u) z) from hev.self_of_nhds]
      exact h5
    · have hm := hout u ⟨not_lt.1 huε, hu.2⟩
      refine HasMFDerivAt.hasMFDerivWithinAt ?_
      simp only [twistField_eq hψ hh hB hL hLW hΦ hm]
      exact hψ.isIntegralCurve (Φ 1 z) u
  have hm : ε / 2 < min b ε := lt_min hb (by linarith)
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between hm
  have h2 := h1 (show t₀ ∈ Ioo (-ε) ε from ⟨by linarith, ht₀'.trans_le (min_le_right _ _)⟩)
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (t₀ := t₀) ⟨ht₀, ht₀'.trans_le (min_le_left _ _)⟩ hv
    ((hχ.isIntegralCurve z).isMIntegralCurveOn _) hc ?_ ht
  simp only [h2, twistProfile_of_ge hε ht₀.le]

omit hΦ in
include hψ hh hB hL hLW in
/-- In a family of isotopies the rate of a function along the twisted field is continuous in the
parameter and the point. -/
theorem continuous_rateAlong_twistField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : V → ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΦ : ∀ v, IsEdgeIsotopy h L (Φ v))
    (hs : ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : (V × ℝ) × N => Φ q.1.1 q.1.2 q.2)
    (hs' : ContMDiff (𝓘(ℝ, V × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (V × ℝ) × N => (Φ q.1.1 q.1.2).symm q.2)
    {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
    Continuous fun q : V × N => rateAlong (twistField ψ time S ε (Φ q.1)) u q.2 := by
  set f : V × ℝ × N → ℝ := fun q => u (twistMap ψ time S ε (Φ q.1) q.2.1 q.2.2) with hf
  have hfs : ContMDiff (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞ f :=
    hu.comp ((contMDiff_twistMap hψ hh hB hL hLW hΦ hs hs').comp
      ((contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)))
  have hsec : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod (𝓡 3))).tangent ∞
      fun q : V × N => (⟨(q.1, ((0 : ℝ), q.2)), ((0 : V), ((1 : ℝ), 0))⟩ :
        TangentBundle (𝓘(ℝ, V).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (V × ℝ × N)) := by
    have h1 : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) (𝓘(ℝ).tangent.prod (𝓡 3).tangent) ∞ fun q : V × N =>
        ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ), (⟨q.2, 0⟩ : TangentBundle (𝓡 3) N)) :=
      contMDiff_const.prodMk ((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_snd)
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, V)) (M := V)
      (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M' := ℝ × N) (n := ∞)).comp
        (((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst).prodMk
          ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓡 3) (M' := N)
            (n := ∞)).comp h1))
  have hc := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    ((hfs.contMDiff_tangentMap (m := ∞) le_rfl).comp hsec)).continuous
  refine hc.congr fun q => ?_
  have hG := contMDiff_twistMap_time hψ hh hB hL hLW (hΦ q.1)
  have hcurve := (hG.mdifferentiable (by simp) ((0 : ℝ), q.2)).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const q.2 (0 : ℝ)))
  have h1 := (hu.mdifferentiable (by simp) (twistMap ψ time S ε (Φ q.1) 0 q.2)).hasMFDerivAt.comp
    (0 : ℝ) hcurve
  have h2 := (hfs.mdifferentiable (by simp) (q.1, ((0 : ℝ), q.2))).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_const (I' := 𝓘(ℝ, V)) q.1 (0 : ℝ)).prodMk
      ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const q.2 (0 : ℝ))))
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
  rw [twistMap_zero hψ] at h3
  exact h3

end Canon.Sutured

end
