/-
Determinations and the sheets of the covering by the square of the eigenvalue.
-/
import Canon.Lemmas.FurtherNotions.DeterminationPotential

/-!
# Determinations and sheets

Borot and Eynard describe a determination by a component of the A-polynomial curve, a sheet of its
covering by `m²` and a determination of the logarithms.  `ColoredJones.Determination` takes a sheet
of the covering by `u = log m`.  Both descriptions give the same.

## Main results

* `ColoredJones.exists_determination_of_sheet`: a sheet of the covering by `m²` with branches of
  the two logarithms is a determination.
* `ColoredJones.Determination.isSheet_image`: the points of a determination over a part of the
  plane on which `exp (2 u)` is one to one form such a sheet.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace ColoredJones

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ}

/-- A continuous logarithm of `exp` differs from the identity by a constant near each point. -/
theorem eventually_sub_eq {f : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a)
    (he : ∀ᶠ w in 𝓝 a, Complex.exp (f w) = Complex.exp w) :
    ∀ᶠ w in 𝓝 a, f w - w = f a - a := by
  have h1 : ContinuousAt (fun w => |(f w - w - (f a - a)).im|) a :=
    (Complex.continuous_im.continuousAt.comp
      ((hf.sub continuousAt_id).sub continuousAt_const)).abs
  have h2 : ∀ᶠ w in 𝓝 a, |(f w - w - (f a - a)).im| < Real.pi :=
    h1.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [he, h2] with w hw hw'
  rw [abs_lt] at hw'
  rw [← sub_eq_zero, ← Complex.log_exp hw'.1 hw'.2.le, Complex.exp_sub, Complex.exp_sub, hw,
    Complex.exp_sub, he.self_of_nhds]
  simp [Complex.exp_ne_zero]

/-- **A sheet of the covering by `m²`, with logarithms, is a determination.**  Let `s` be open and
simply connected, and let `m²` be one to one and without critical points on it.  Continuous
branches `u` of `log m` and `v` of `log ℓ` on `s` give a determination, whose points over `u` are
the points of `s`. -/
theorem exists_determination_of_sheet {s : Set X} (hs : IsOpen s) (hsc : IsSimplyConnected s)
    (hreg : s ⊆ logRegularSet m) (hinj : InjOn (fun p => m p ^ 2) s) {u v : X → ℂ}
    (hu : ContinuousOn u s) (hum : ∀ p ∈ s, Complex.exp (u p) = m p)
    (hv : ContinuousOn v s) (hvℓ : ∀ p ∈ s, Complex.exp (v p) = ℓ p) :
    ∃ D : Determination m ℓ, D.sheet = s ∧ D.logL = v ∧ D.range = u '' s ∧
      ∀ p ∈ s, D.point (u p) = p := by
  have hinju : InjOn u s := fun p hp q hq h => hinj hp hq (by
    simp only [← hum p hp, ← hum q hq, h])
  have hσ : ∀ p ∈ s, ∃ σ : ℂ → X, ContinuousAt σ (u p) ∧
      ∀ᶠ w in 𝓝 (u p), σ w ∈ s ∧ u (σ w) = w := fun p hp => by
    obtain ⟨D, -, hD, hDu, hDp, -⟩ := FurtherNotions.DeterminationPotential.exists_determination
      (ℓ := fun _ => 1) (hreg hp) analyticAt_const one_ne_zero (hum p hp) Complex.exp_zero
      (hs.mem_nhds hp)
    have h1 : ContinuousAt D.point (u p) :=
      D.continuousOn_point.continuousAt (D.isOpen_range.mem_nhds hDu)
    have h2 : ContinuousAt u (D.point (u p)) := by
      rw [hDp]
      exact hu.continuousAt (hs.mem_nhds hp)
    have h3 : ∀ᶠ w in 𝓝 (u p), D.point w ∈ s ∧ Complex.exp (u (D.point w)) = Complex.exp w := by
      filter_upwards [D.isOpen_range.mem_nhds hDu] with w hw
      have h := D.point_mem w hw
      exact ⟨hD h.1, (hum _ (hD h.1)).trans h.2⟩
    refine ⟨D.point, h1, ?_⟩
    filter_upwards [h3, eventually_sub_eq (h2.comp h1) (h3.mono fun w hw => hw.2)] with w hw hw'
    refine ⟨hw.1, ?_⟩
    rwa [Function.comp_apply, Function.comp_apply, hDp, sub_self, sub_eq_zero] at hw'
  have : Nonempty X := ⟨(hsc.isPathConnected.nonempty).some⟩
  have hinv : ∀ p ∈ s, Function.invFunOn u s (u p) = p := fun p hp => hinju.leftInvOn_invFunOn hp
  exact ⟨{
    sheet := s
    isOpen_sheet := hs
    isSimplyConnected_sheet := hsc
    sheet_regular := hreg
    exists_log := ⟨u, hu, hinju, hum⟩
    logL := v
    continuousOn_logL := hv
    exp_logL := hvℓ
    range := u '' s
    isOpen_range := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨σ, -, h⟩ := hσ p hp
      exact h.mono fun w hw => ⟨_, hw.1, hw.2⟩)
    isConnected_range := hsc.isPathConnected.isConnected.image _ hu
    point := Function.invFunOn u s
    continuousOn_point := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨σ, hσc, h⟩ := hσ p hp
      refine (hσc.congr ?_).continuousWithinAt
      filter_upwards [h] with w hw
      rw [← hinv _ hw.1, hw.2]
    point_mem := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hinv p hp]
      exact ⟨hp, (hum p hp).symm⟩ }, rfl, rfl, rfl, hinv⟩

/-- **The points of a determination form sheets of the covering by `m²`.**  Over an open part `U` of
the plane on which `exp (2 u)` is one to one the points of a determination form an open set on which
`m²` is one to one and has no critical point, simply connected if `U` is, and `u` is a continuous
branch of `log m` on it. -/
theorem Determination.isSheet_image (D : Determination m ℓ) {U : Set ℂ} (hU : IsOpen U)
    (hUr : U ⊆ D.range) (hinj : InjOn (fun u => Complex.exp (2 * u)) U) :
    IsOpen (D.point '' U) ∧ D.point '' U ⊆ logRegularSet m ∧
      InjOn (fun p => m p ^ 2) (D.point '' U) ∧
      (IsSimplyConnected U → IsSimplyConnected (D.point '' U)) ∧
      ∃ u : X → ℂ, ContinuousOn u (D.point '' U) ∧
        (∀ p ∈ D.point '' U, Complex.exp (u p) = m p) ∧ ∀ w ∈ U, u (D.point w) = w := by
  obtain ⟨L, hL, hLi, hLm⟩ := D.exists_log
  have hpoint : ContinuousOn D.point U := D.continuousOn_point.mono hUr
  have hmem : ∀ w ∈ U, D.point w ∈ D.sheet := fun w hw => (D.point_mem w (hUr hw)).1
  have hexp : ∀ w ∈ U, m (D.point w) = Complex.exp w := fun w hw => (D.point_mem w (hUr hw)).2
  have hinjp : InjOn D.point U := fun w hw w' hw' h => hinj hw hw' (by
    simp only [two_mul, Complex.exp_add, ← hexp w hw, ← hexp w' hw', h])
  have hloc : ∀ w ∈ U, ∀ᶠ q in 𝓝 (D.point w),
      L q - (L (D.point w) - w) ∈ U ∧ D.point (L q - (L (D.point w) - w)) = q := fun w hw => by
    have h1 : ContinuousAt L (D.point w) := hL.continuousAt (D.isOpen_sheet.mem_nhds (hmem w hw))
    have h2 : ∀ᶠ w' in 𝓝 w, w' ∈ U ∧ L (D.point w') - w' = L (D.point w) - w :=
      Filter.Eventually.and (hU.mem_nhds hw) (eventually_sub_eq
        (ContinuousAt.comp h1 (hpoint.continuousAt (hU.mem_nhds hw))) (by
          filter_upwards [hU.mem_nhds hw] with w' hw'
          exact (hLm _ (hmem w' hw')).trans (hexp w' hw')))
    have h3 : Tendsto (fun q => L q - (L (D.point w) - w)) (𝓝 (D.point w)) (𝓝 w) := by
      simpa using h1.tendsto.sub_const (L (D.point w) - w)
    filter_upwards [h3.eventually h2, D.isOpen_sheet.mem_nhds (hmem w hw)] with q hq hqs
    exact ⟨hq.1, hLi (hmem _ hq.1) hqs (by linear_combination hq.2)⟩
  have hinv : ∀ w ∈ U, Function.invFunOn D.point U (D.point w) = w := fun w hw =>
    hinjp.leftInvOn_invFunOn hw
  have hcont : ContinuousOn (Function.invFunOn D.point U) (D.point '' U) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousAt (fun q => L q - (L (D.point w) - w)) (D.point w) :=
      (hL.continuousAt (D.isOpen_sheet.mem_nhds (hmem w hw))).sub continuousAt_const
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [hloc w hw] with q hq
    conv_rhs => rw [← hq.2]
    exact (hinv _ hq.1).symm
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_, ?_, fun h => ?_, Function.invFunOn D.point U, hcont, ?_,
    hinv⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hloc w hw).mono fun q hq => ⟨_, hq.1, hq.2⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact D.sheet_regular (hmem w hw)
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    rw [hinj hw hw' (by
      simpa only [hexp w hw, hexp w' hw', ← Complex.exp_nat_mul, Nat.cast_ofNat] using h)]
  · have hsc : SimplyConnectedSpace U := h
    have hmaps : ∀ q : D.point '' U, Function.invFunOn D.point U q ∈ U := by
      rintro ⟨_, w, hw, rfl⟩
      rwa [hinv w hw]
    let e : D.point '' U ≃ₜ U :=
      { toFun := fun q => ⟨Function.invFunOn D.point U q, hmaps q⟩
        invFun := fun w => ⟨D.point w, mem_image_of_mem _ w.2⟩
        left_inv := by
          rintro ⟨_, w, hw, rfl⟩
          exact Subtype.ext (congrArg D.point (hinv w hw))
        right_inv := fun w => Subtype.ext (hinv w w.2)
        continuous_toFun := hcont.domRestrict.subtype_mk hmaps
        continuous_invFun := hpoint.domRestrict.subtype_mk fun w => mem_image_of_mem D.point w.2 }
    exact e.toHomotopyEquiv.simplyConnectedSpace
  · rintro _ ⟨w, hw, rfl⟩
    rw [hinv w hw, hexp w hw]

end ColoredJones

end
