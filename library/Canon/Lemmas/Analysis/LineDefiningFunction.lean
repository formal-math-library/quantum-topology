/-
Complex defining functions from sections of line bundles.
-/
import Canon.Lemmas.Analysis.LineSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Complex defining functions of codimension two

Let a smooth map `s` from `Y × ℝ` to a complex inner product space vanish exactly on `S` and be,
near each point of `S`, a nowhere vanishing field times a complex function with non-zero
differential at the point.  Then the lines of `s` extend smoothly over `S`, as the complement of
`S` is dense, and form a line bundle.  If `s` is a unit vector `e` far away, this bundle has a
nowhere vanishing section `G` that is `e` there, and `⟪G, s⟫` is a smooth complex function on all
of `Y × ℝ` which vanishes exactly on `S`, equals `1` far away, and near `S` is the local
function times a nowhere vanishing factor.  Its argument is a circle-valued map on the
complement of `S` which winds once around `S`.

## Main results

* `LineProjector.exists_projector`: the smooth family of projectors on the lines of `s`.
* `exists_complexDefiningFunction`: the defining function.
-/

open Filter Set InnerProductSpace
open scoped ContDiff Topology ComplexInnerProductSpace

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

namespace LineProjector

/-- The orthogonal projector on the line of a vector, zero for the zero vector. -/
def proj (v : W) : W →L[ℂ] W := ((‖v‖ ^ 2)⁻¹ : ℝ) • rankOne ℂ v v

/-- The value of the projector. -/
theorem proj_apply (v w : W) : proj v w = ((‖v‖ ^ 2 : ℂ))⁻¹ • ⟪v, w⟫ • v := by
  rw [proj, smul_apply, rankOne_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ← Complex.coe_smul]
  push_cast
  rfl

/-- The projector fixes its vector. -/
theorem proj_self (v : W) : proj v v = v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp [proj_apply]
  · rw [proj_apply, inner_self_eq_norm_sq_to_K, smul_smul]
    have h2 : ((‖v‖ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [h])
    rw [show (RCLike.ofReal ‖v‖ : ℂ) = (‖v‖ : ℂ) from rfl, inv_mul_cancel₀ h2, one_smul]

/-- The projector is idempotent. -/
theorem proj_proj (v w : W) : proj v (proj v w) = proj v w := by
  conv_lhs => rw [proj_apply v w]
  rw [map_smul, map_smul, proj_self, ← proj_apply]

/-- The projector only depends on the line. -/
theorem proj_smul {c : ℂ} (hc : c ≠ 0) (v : W) : proj (c • v) = proj v := by
  ext w
  rw [proj_apply, proj_apply, norm_smul, inner_smul_left, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  rw [mul_pow, ← Complex.mul_conj' c]
  have h1 : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
  field_simp

/-- A vector fixed by the projector of a line is a multiple of the vector spanning it. -/
theorem exists_eq_smul {v w : W} (h : proj v w = w) : ∃ k : ℂ, w = k • v := by
  refine ⟨((‖v‖ ^ 2 : ℂ))⁻¹ * ⟪v, w⟫, ?_⟩
  rw [← smul_smul, ← proj_apply, h]

/-- The inner product of a fixed non-zero vector with the vector spanning the line is not zero. -/
theorem inner_ne_zero {v w : W} (h : proj v w = w) (hv : v ≠ 0) (hw : w ≠ 0) : ⟪w, v⟫ ≠ 0 := by
  obtain ⟨k, rfl⟩ := exists_eq_smul h
  rw [inner_smul_left]
  exact mul_ne_zero (by simpa using left_ne_zero_of_smul hw)
    (by simpa using hv)

/-- The rank-one operators are real bilinear in the two vectors. -/
theorem isBoundedBilinearMap_rankOne :
    IsBoundedBilinearMap ℝ fun p : W × W => rankOne ℂ p.1 p.2 where
  add_left x₁ x₂ y := by simp
  smul_left r x y := by
    rw [← Complex.coe_smul r x, map_smul, smul_apply, Complex.coe_smul]
  add_right x y₁ y₂ := by simp
  smul_right r x y := by
    rw [← Complex.coe_smul r y, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  bound := ⟨1, one_pos, fun x y => by simp⟩

/-- The projector depends smoothly on a non-zero vector. -/
theorem contDiffAt_proj {v : W} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (proj : W → W →L[ℂ] W) v := by
  have h1 : ContDiffAt ℝ ∞ (fun v : W => rankOne ℂ v v) v :=
    (ContDiff.comp (g := fun p : W × W => rankOne ℂ p.1 p.2) (f := fun v : W => (v, v))
      isBoundedBilinearMap_rankOne.contDiff (contDiff_id.prodMk contDiff_id)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun v : W => (‖v‖ ^ 2)⁻¹) v :=
    ((contDiff_norm_sq ℂ).contDiffAt.inv (by simpa using hv))
  exact h2.smul h1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Where a section is a nowhere vanishing field times a function, the points at which the
differential of the function is not zero are limits of points where the section is not zero. -/
theorem mem_closure_compl {s v : X → W} {a : X → ℂ} {V : Set X} (hV : IsOpen V)
    (hsv : ∀ x ∈ V, s x = a x • v x) (hv : ∀ x ∈ V, v x ≠ 0) {x : X} (hx : x ∈ V)
    (ha : fderiv ℝ a x ≠ 0) : x ∈ closure {y | s y ≠ 0} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  by_contra h
  apply ha
  have h0 : a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU, hV.mem_nhds hx] with y hyU hyV
    by_contra hy
    exact h ⟨y, hyU, show s y ≠ 0 by rw [hsv y hyV]; exact smul_ne_zero hy (hv y hyV)⟩
  rw [h0.fderiv_eq, fderiv_fun_const]
  rfl

/-- **The lines of a section with simple zeros.**  If `s` is smooth and is, near each of its
zeros, a nowhere vanishing field times a function with non-zero differential there, then there is
a smooth family of idempotents which is the projector on the line of `s` where `s ≠ 0`, and the
projector on the line of the field at the regular points of every such local datum; the complement
of the zeros is dense. -/
theorem exists_projector {s : X → W} (hs : ContDiff ℝ ∞ s)
    (hloc : ∀ p, s p = 0 → ∃ (V : Set X) (a : X → ℂ) (v : X → W), IsOpen V ∧ p ∈ V ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ x ∈ V, v x ≠ 0) ∧
      (∀ x ∈ V, s x = a x • v x) ∧ fderiv ℝ a p ≠ 0) :
    ∃ P : X → W →L[ℂ] W, ContDiff ℝ ∞ P ∧ (∀ x w, P x (P x w) = P x w) ∧
      (∀ x, s x ≠ 0 → P x = proj (s x)) ∧ Dense {x | s x ≠ 0} ∧
      ∀ (V : Set X) (a : X → ℂ) (v : X → W), IsOpen V → ContinuousOn v V →
        (∀ x ∈ V, v x ≠ 0) → (∀ x ∈ V, s x = a x • v x) →
        ∀ x ∈ V, fderiv ℝ a x ≠ 0 → P x = proj (v x) := by
  classical
  choose V a v hVo hpV has hvs hvne hsv hda using hloc
  obtain ⟨P, hP⟩ : ∃ P : X → W →L[ℂ] W, P = fun x =>
      if h : s x = 0 then proj (v x h x) else proj (s x) := ⟨_, rfl⟩
  have hne : ∀ x, s x ≠ 0 → P x = proj (s x) := fun x h => by simp [hP, h]
  have hdense : Dense {x | s x ≠ 0} := fun x => by
    by_cases h : s x = 0
    · exact mem_closure_compl (hVo x h) (hsv x h) (hvne x h) (hpV x h) (hda x h)
    · exact subset_closure h
  -- the projectors of two fields of one line agree on the closure of the non-zero set
  have hdata : ∀ (U : Set X) (b : X → ℂ) (w : X → W), IsOpen U → ContinuousOn w U →
      (∀ x ∈ U, w x ≠ 0) → (∀ x ∈ U, s x = b x • w x) → ∀ x ∈ U, fderiv ℝ b x ≠ 0 →
      P x = proj (w x) := by
    intro U b w hU hw hwne hsw x hx hbx
    have hoff : ∀ y ∈ U, s y ≠ 0 → P y = proj (w y) := fun y hy hsy => by
      rw [hne y hsy, hsw y hy, proj_smul]
      intro h0
      exact hsy (by rw [hsw y hy, h0, zero_smul])
    by_cases h : s x = 0
    · rw [hP]
      simp only [h, dite_true]
      have hnb : (𝓝[{y | s y ≠ 0}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense x)
      have t1 : Tendsto (fun y => proj (v x h y)) (𝓝[{y | s y ≠ 0}] x) (𝓝 (proj (v x h x))) :=
        ((contDiffAt_proj (hvne x h x (hpV x h))).continuousAt.comp
          ((hvs x h).continuousOn.continuousAt ((hVo x h).mem_nhds (hpV x h)))).continuousWithinAt
      have t2 : Tendsto (fun y => proj (w y)) (𝓝[{y | s y ≠ 0}] x) (𝓝 (proj (w x))) :=
        ((contDiffAt_proj (hwne x hx)).continuousAt.comp
          (hw.continuousAt (hU.mem_nhds hx))).continuousWithinAt
      refine tendsto_nhds_unique (t1.congr' ?_) t2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx),
        mem_nhdsWithin_of_mem_nhds ((hVo x h).mem_nhds (hpV x h))] with y hy hyU hyV
      rw [← hoff y hyU hy, hne y hy, hsv x h y hyV, proj_smul]
      intro h0
      exact hy (by rw [hsv x h y hyV, h0, zero_smul])
    · exact hoff x hx h
  refine ⟨P, contDiff_iff_contDiffAt.2 fun x => ?_, fun x w => ?_, hne, hdense, hdata⟩
  · by_cases h : s x = 0
    · have hd : ∀ᶠ y in 𝓝 x, fderiv ℝ (a x h) y ≠ 0 := by
        have hc : ContinuousOn (fderiv ℝ (a x h)) (V x h) :=
          (has x h).continuousOn_fderiv_of_isOpen (hVo x h) (by simp)
        exact (hc.continuousAt ((hVo x h).mem_nhds (hpV x h))).eventually_ne (hda x h)
      refine ((contDiffAt_proj (hvne x h x (hpV x h))).comp x
        ((hvs x h).contDiffAt ((hVo x h).mem_nhds (hpV x h)))).congr_of_eventuallyEq ?_
      filter_upwards [hd, (hVo x h).mem_nhds (hpV x h)] with y hy hyV
      exact hdata _ _ _ (hVo x h) (hvs x h).continuousOn (hvne x h) (hsv x h) y hyV hy
    · refine ((contDiffAt_proj h).comp x hs.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually_ne h] with y hy
      exact hne y hy
  · by_cases h : s x = 0
    · simp [hP, h, proj_proj]
    · rw [hne x h, proj_proj]

end LineProjector

open LineProjector

/-- **The complex defining function.**  Let `s` on `Y × ℝ` be smooth, with zero set `S` and
simple zeros, invariant under `ρ` in the first variable, where `ρ` has a relatively compact
image, and equal to the unit vector `e` over the preconnected set `A` and at the heights
`R ≤ |z|`.  Then a smooth complex function `u` vanishes exactly on the zeros of `s`, is `1` over
`A` and at great heights, is constant in `y` on preconnected sets where `ρ` is constant, and near
each zero is the local function of `s` times a nowhere vanishing smooth factor. -/
theorem exists_complexDefiningFunction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Y × ℝ → W} (hs : ContDiff ℝ ∞ s)
    (hloc : ∀ p, s p = 0 → ∃ (V : Set (Y × ℝ)) (a : Y × ℝ → ℂ) (v : Y × ℝ → W), IsOpen V ∧
      p ∈ V ∧ ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ x ∈ V, v x ≠ 0) ∧
      (∀ x ∈ V, s x = a x • v x) ∧ fderiv ℝ a p ≠ 0)
    {ρ : Y → Y} (hρ : Continuous ρ) {K : Set Y} (hK : IsCompact K) (hρK : ∀ y, ρ y ∈ K)
    (hsρ : ∀ y z, s (ρ y, z) = s (y, z))
    {e : W} (he : ‖e‖ = 1) {R : ℝ} {A : Set Y} (hA : IsPreconnected A) (hAne : A.Nonempty)
    (hfar : ∀ y z, y ∈ A ∨ R ≤ |z| → s (y, z) = e) :
    ∃ u : Y × ℝ → ℂ, ContDiff ℝ ∞ u ∧ (∀ x, u x = 0 ↔ s x = 0) ∧
      (∃ R', R ≤ R' ∧ ∀ y z, y ∈ A ∨ R' ≤ |z| → u (y, z) = 1) ∧
      (∀ B : Set Y, IsPreconnected B → (∀ y ∈ B, ∀ y' ∈ B, ρ y = ρ y') →
        ∀ y ∈ B, ∀ y' ∈ B, ∀ z, u (y, z) = u (y', z)) ∧
      ∀ (V : Set (Y × ℝ)) (a : Y × ℝ → ℂ) (v : Y × ℝ → W), IsOpen V → ContDiffOn ℝ ∞ v V →
        (∀ x ∈ V, v x ≠ 0) → (∀ x ∈ V, s x = a x • v x) →
        ∃ c : Y × ℝ → ℂ, ContDiffOn ℝ ∞ c V ∧ (∀ x ∈ V, fderiv ℝ a x ≠ 0 → c x ≠ 0) ∧
          ∀ x ∈ V, u x = a x * c x := by
  obtain ⟨P, hPs, hPi, hPne, hdense, hPv⟩ := exists_projector hs hloc
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hPρ : ∀ y z, P (ρ y, z) = P (y, z) := by
    have h := Continuous.ext_on hdense (hPs.continuous.comp
      ((hρ.comp continuous_fst).prodMk continuous_snd)) hPs.continuous fun x hx => by
        have hx' : s (ρ x.1, x.2) ≠ 0 := by rw [hsρ]; exact hx
        simp only [Function.comp_apply]
        rw [hPne _ hx', hPne x hx, hsρ]
    exact fun y z => congrFun h (y, z)
  have hPfar : ∀ y z, y ∈ A ∨ R ≤ |z| → P (y, z) = (innerSL ℂ e).smulRight e := fun y z h => by
    have hse := hfar y z h
    rw [hPne _ (hse ▸ he0), hse, proj, he, one_pow, inv_one, one_smul, rankOne_def]
  obtain ⟨G, hGs, hGP, hGne, ⟨R', hRR', hGe⟩, hGB⟩ := exists_section_of_projector hPs hPi
    (φ := innerSL ℂ e) (by simp [inner_self_eq_norm_sq_to_K, he]) hA hAne hPfar hK
    fun y => ⟨ρ y, hρK y, fun z => (hPρ y z).symm⟩
  refine ⟨fun x => ⟪G x, s x⟫, hGs.inner ℂ hs, fun x => ⟨fun h => ?_, fun h => by simp [h]⟩,
    ⟨R', hRR', fun y z h => ?_⟩, fun B hB hBρ y hy y' hy' z => ?_, fun V a v hV hv hvne hsv => ?_⟩
  · by_contra hx
    exact inner_ne_zero (by rw [← hPne x hx]; exact hGP x) hx (hGne x) h
  · simp [hGe y z h, hfar y z (h.imp_right hRR'.trans), inner_self_eq_norm_sq_to_K, he]
  · dsimp only
    rw [hGB B hB (fun y₁ h₁ y₂ h₂ z' => by rw [← hPρ y₁, ← hPρ y₂, hBρ y₁ h₁ y₂ h₂]) y hy y' hy',
      ← hsρ y z, ← hsρ y' z, hBρ y hy y' hy']
  · refine ⟨fun x => ⟪G x, v x⟫, hGs.contDiffOn.inner ℂ hv, fun x hx hax => ?_, fun x hx => ?_⟩
    · exact inner_ne_zero (by rw [← hPv V a v hV hv.continuousOn hvne hsv x hx hax]; exact hGP x)
        (hvne x hx) (hGne x)
    · dsimp only
      rw [hsv x hx, inner_smul_right]

end
