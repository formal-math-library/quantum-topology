import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.DefectTQFT.FRS.RoundSphere

/-!
# The polar caps of the round sphere

The two closed hemispheres, moved by one unit away from the origin along the axis and projected
back, become two disjoint caps around the poles of the round sphere.

## Main definitions

* `DefectTQFT.RoundSphere.polarCap b`: the map of a hemisphere onto the polar cap of that side.
* `DefectTQFT.RoundSphere.polarSphere pos c`: the round sphere with a marked point at each pole.
-/

open scoped Manifold ContDiff Topology
open BordismB DGGPR

noncomputable section

universe u

namespace DefectTQFT.RoundSphere

variable {C : Type u}

/-- `1` for the upper hemisphere and `-1` for the lower. -/
def heightSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The translation of a hemisphere by one unit away from the origin along the axis. -/
def shifted (b : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + (0, 0, heightSign b)

/-- The map of a hemisphere onto the polar cap of that side. -/
def polarCap (b : Bool) (p : ℝ × ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ofSpace (shifted b p)

/-- The closed hemisphere on the side `b`. -/
def InHemisphere (b : Bool) (p : ℝ × ℝ × ℝ) : Prop :=
  sqLength p = 1 ∧ 0 ≤ heightSign b * p.2.2

theorem inHemisphere_pole (b : Bool) : InHemisphere b (0, 0, heightSign b) := by
  cases b <;> simp [InHemisphere, sqLength, heightSign]

theorem one_le_shifted (b : Bool) {p : ℝ × ℝ × ℝ} (hp : InHemisphere b p) :
    1 ≤ heightSign b * (shifted b p).2.2 := by
  have h : 0 ≤ heightSign b * p.2.2 := hp.2
  cases b <;> simp [shifted, heightSign] at h ⊢ <;> linarith

theorem sqLength_shifted_pos (b : Bool) {p : ℝ × ℝ × ℝ} (hp : InHemisphere b p) :
    0 < sqLength (shifted b p) := by
  have h := one_le_shifted b hp
  simp only [sqLength]
  cases b <;> simp [heightSign] at h <;> nlinarith

theorem mfderiv_polarCap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength (shifted b p))
    (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (shifted b p) v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (shifted b) p
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) :=
    ((hasFDerivAt_id p).add_const _).hasMFDerivAt
  have h2 := (((contMDiffAt_ofSpace hp).mdifferentiableAt (by simp)).hasMFDerivAt).comp p h1
  rw [show polarCap b = ofSpace ∘ shifted b from rfl, h2.mfderiv]
  rfl

/-- The point of sign `pos` at a pole of the round sphere, framed by the image of `(0, 1, 0)`. -/
def poleMark (pos : Bool) (c : Bool → C) (b : Bool) : MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := polarCap b (0, 0, heightSign b)
  positive := pos
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) (0, 0, heightSign b) (0, 1, 0)
  vec_ne_zero := fun h => by
    have hp := sqLength_shifted_pos b (inHemisphere_pole b)
    have hz : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (shifted b (0, 0, heightSign b)) (0, 1, 0) = 0 :=
      (mfderiv_polarCap b hp (0, 1, 0)).symm.trans h
    have h' := spaceVector_mfderiv_ofSpace (v := (0, 1, 0)) hp
    rw [hz, map_zero] at h'
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
      (toE3_injective ((map_zero toE3).trans h'))
    have h4 : Real.sqrt 4 ≠ 0 := by positivity
    cases b <;> simp [shifted, sqLength, heightSign] at h2 <;> norm_num at h2 <;> exact h4 h2.symm
  colour := c b

theorem polarCap_injective {b b' : Bool} {p q : ℝ × ℝ × ℝ} (hp : InHemisphere b p)
    (hq : InHemisphere b' q) (h : polarCap b p = polarCap b' q) : b = b' ∧ p = q := by
  have hp' := sqLength_shifted_pos b hp
  have hq' := sqLength_shifted_pos b' hq
  have he := congrArg Subtype.val h
  rw [polarCap, polarCap, val_ofSpace hp', val_ofSpace hq', ← map_smul, ← map_smul] at he
  have he' := toE3_injective he
  set r := (Real.sqrt (sqLength (shifted b p)))⁻¹
  set r' := (Real.sqrt (sqLength (shifted b' q)))⁻¹
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hp')
  have hr' : 0 < r' := inv_pos.2 (Real.sqrt_pos.2 hq')
  obtain ⟨e1, e2, e3⟩ : r * p.1 = r' * q.1 ∧ r * p.2.1 = r' * q.2.1 ∧
      r * (p.2.2 + heightSign b) = r' * (q.2.2 + heightSign b') := by
    simpa [Prod.ext_iff, shifted, mul_add] using he'
  have h1 := one_le_shifted b hp
  have h2 := one_le_shifted b' hq
  have hb : b = b' := by
    cases b <;> cases b' <;> simp [shifted, heightSign] at h1 h2 e3 ⊢ <;> nlinarith
  subst hb
  have sp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
  have sq : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := hq.1
  have hs : heightSign b ^ 2 = 1 := by cases b <;> simp [heightSign]
  have key : (r - r') * (r * (p.2.2 + heightSign b) * heightSign b) = 0 := by
    linear_combination ((r * p.1 + r' * q.1) / 2) * e1 + ((r * p.2.1 + r' * q.2.1) / 2) * e2 +
      ((r * (p.2.2 + heightSign b) + r' * (q.2.2 + heightSign b)) / 2 -
        r' * heightSign b) * e3 - r ^ 2 / 2 * (sp - hs) + r' ^ 2 / 2 * (sq - hs)
  have hne : r * (p.2.2 + heightSign b) * heightSign b ≠ 0 := by
    have : 0 < heightSign b * (p.2.2 + heightSign b) := lt_of_lt_of_le one_pos h1
    rw [mul_assoc, mul_comm _ (heightSign b)]
    positivity
  have hrr : r = r' := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hne)
  rw [← hrr] at e1 e2 e3
  refine ⟨rfl, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ hr.ne' e1
  · exact mul_left_cancel₀ hr.ne' e2
  · linarith [mul_left_cancel₀ hr.ne' e3]

/-- The round sphere with a point of sign `pos` at each pole. -/
def polarSphere (pos : Bool) (c : Bool → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := Set.range (poleMark pos c)
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
    rw [(polarCap_injective (inHemisphere_pole b) (inHemisphere_pole b') h).1]

/-- The map onto a polar cap is smooth near its hemisphere. -/
theorem contMDiffOn_polarCap (b : Bool) :
    IsOpen {p | 0 < sqLength (shifted b p)} ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (polarCap b) {p | 0 < sqLength (shifted b p)} :=
  ⟨isOpen_sqLength_pos.preimage (by unfold shifted; fun_prop), fun p hp =>
    ((contMDiffAt_ofSpace hp).comp p
      ((contDiff_id.add contDiff_const).contMDiff p)).contMDiffWithinAt⟩

/-- The map onto a polar cap preserves orientation. -/
theorem positive_basis_polarCap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : InHemisphere b p)
    {v w : ℝ × ℝ × ℝ} (hv : p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0)
    (hw : p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0) (h : 0 < RibbonGraphB.det3 p v w) :
    ∃ (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)
      (β : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) (polarCap b p))),
      (∀ i, β i = ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) p v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (polarCap b) p w] (Fin.cast hn i)) ∧
      β.orientation = (ClosedOrientedManifold.sphere 2).orientation.toFun (polarCap b p) := by
  have hp' := sqLength_shifted_pos b hp
  have hs : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
  obtain ⟨hn, β, hβ, ho⟩ :=
    positive_basis_ofSpace (q := shifted b p) (v := v) (w := w) hp' (by
      have key : RibbonGraphB.det3 (shifted b p) v w =
          RibbonGraphB.det3 p v w * (1 + heightSign b * p.2.2) := by
        simp only [RibbonGraphB.det3, shifted, Prod.fst_add, Prod.snd_add]
        linear_combination (heightSign b * (v.2.1 * w.1 - v.1 * w.2.1)) * hs +
          heightSign b * (p.1 * w.2.1 - p.2.1 * w.1) * hv +
          heightSign b * (p.2.1 * v.1 - p.1 * v.2.1) * hw
      rw [key]
      exact mul_pos h (by linarith [hp.2]))
  exact ⟨hn, β, fun i => (hβ i).trans (congrArg (fun f => f (Fin.cast hn i))
    (congrArg₂ (fun x y => ![x, y]) (mfderiv_polarCap b hp' v).symm
      (mfderiv_polarCap b hp' w).symm)), ho⟩

end DefectTQFT.RoundSphere

end
