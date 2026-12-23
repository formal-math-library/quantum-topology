/-
Orientation-preserving diffeomorphisms of the circle are isotopic to the identity.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Category
import Canon.Bordism.Tensor
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Torus.Covering

/-!
# Diffeomorphisms of the circle and the cylinder

An orientation-preserving diffeomorphism `d` of the circle is isotopic to the identity.  In the
bordism category this says that the bordism attached to `d`, the cylinder `[0, 1] × S¹` whose
outgoing end is read through `d`, is equivalent to the cylinder itself: the morphism attached to
`d` is the identity of the circle.

The isotopy is the straight line between the identity and a lift of `d` to the real line.  A
lift `D` of `d` through `t ↦ exp (i t)` is smooth, commutes with the translations by the
multiples of `2π` and has positive derivative, so that `θ ↦ θ + ρ (D θ - θ)` is, for every
`ρ ∈ [0, 1]`, an increasing diffeomorphism of the line commuting with these translations; a
smooth step function `ρ(s)` makes the family constant near `s = 0` and near `s = 1`, and the
family of inverses is smooth by the inverse function theorem in the plane.

## Main results

* `Circle.contDiff_of_lift`: a continuous lift of a smooth self-map of the circle is smooth.
* `Circle.exists_lift_of_preserves`: the lift of an orientation-preserving diffeomorphism.
* `Circle.exists_contDiff_fibrewise_inverse`: a smooth family of increasing surjections of the
  line has a smooth family of inverses.
* `Circle.exists_diffeomorph_cylinder_of_preserves`: the isotopy, as a level-preserving
  diffeomorphism of `[0, 1] × S¹` which is the identity near the level `0` and acts by `d` near
  the level `1`.
* `BordismB.ofDiffeo_circle_equiv_cylinder`, `BordismB.mk_ofDiffeo_circle`: the bordism attached
  to `d` is equivalent to the cylinder, and its class is the identity of the circle.
* `BordismB.mk_ofDiffeo_eq_of_circle`, `BordismB.mk_ofDiffeo_eq_to_circle`: the morphism attached
  to a parametrisation by the circle does not depend on the parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Circle

/-! ### Lifts to the real line -/

/-- A continuous lift through `Circle.exp` of a smooth self-map of the circle is smooth. -/
theorem contDiff_of_lift {f : Circle → Circle} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) {F : ℝ → ℝ}
    (hF : Continuous F) (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) : ContDiff ℝ ∞ F := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  set z₀ : Circle := f (Circle.exp t₀) with hz₀
  set c : ℝ := Manifold.circleSection z₀ z₀ - F t₀ with hc
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t => Manifold.circleSection z₀ (f (Circle.exp t))) t₀ :=
    (Manifold.contMDiffAt_circleSection z₀).comp t₀ ((hf _).comp t₀ (contMDiff_circleExp t₀))
  have hsm' : ContDiffAt ℝ ∞ (fun t => Manifold.circleSection z₀ (f (Circle.exp t)) - c) t₀ :=
    (contMDiffAt_iff_contDiffAt.1 hsm).sub contDiffAt_const
  refine hsm'.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt
      (fun t => Manifold.circleSection z₀ (f (Circle.exp t)) - c - F t) t₀ :=
    hsm'.continuousAt.sub hF.continuousAt
  have h0 : Manifold.circleSection z₀ (f (Circle.exp t₀)) - c - F t₀ = 0 := by
    rw [hc, ← hz₀]
    ring
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hev : ∀ᶠ t in 𝓝 t₀,
      |Manifold.circleSection z₀ (f (Circle.exp t)) - c - F t| < 2 * Real.pi := by
    have := hcont.tendsto.abs
    rw [h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds hpi)
  have hexpc : Circle.exp c = 1 := by
    rw [hc, Circle.exp_sub, Manifold.circleExp_circleSection, h, ← hz₀, div_self']
  filter_upwards [hev] with t ht
  have hexp : Circle.exp (Manifold.circleSection z₀ (f (Circle.exp t)) - c) =
      Circle.exp (F t) := by
    rw [Circle.exp_sub, Manifold.circleExp_circleSection, hexpc, div_one, h]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hm0 : m = 0 := by
    have h1 : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      have : Manifold.circleSection z₀ (f (Circle.exp t)) - c - F t = m * (2 * Real.pi) := by
        linarith
      rwa [this] at ht
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : |(m : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      nlinarith
    have h3 : |m| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 h3
  rw [hm0] at hm
  simp at hm
  linarith

/-- An orientation-preserving diffeomorphism `d` of the circle is covered, through
`Circle.exp`, by a smooth map `D` of the real line which commutes with the translations by the
multiples of `2π` and has positive derivative everywhere. -/
theorem exists_lift_of_preserves (d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hd : Surface.circleOrientation.Preserves Surface.circleOrientation d) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ t, Circle.exp (D t) = d (Circle.exp t)) ∧
      (∀ (t : ℝ) (k : ℤ), D (t + k * (2 * Real.pi)) = D t + k * (2 * Real.pi)) ∧
      ∀ t, 0 < deriv D t := by
  obtain ⟨D, hD⟩ := Circle.exists_lift (d.toHomeomorph : C(Circle, Circle))
  obtain ⟨D', hD'⟩ := Circle.exists_lift (d.symm.toHomeomorph : C(Circle, Circle))
  have hDe : ∀ t, Circle.exp (D t) = d (Circle.exp t) := hD
  have hDe' : ∀ t, Circle.exp (D' t) = d.symm (Circle.exp t) := hD'
  have hDs : ContDiff ℝ ∞ D := contDiff_of_lift d.contMDiff D.continuous hDe
  have hDs' : ContDiff ℝ ∞ D' := contDiff_of_lift d.symm.contMDiff D'.continuous hDe'
  -- the lift of the inverse is an inverse up to a translation
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t => D' (D t)) (G := fun t => t)
    (D'.continuous.comp D.continuous) continuous_id fun t => by
      rw [hDe', hDe, d.symm_apply_apply]
  have hne : ∀ t, deriv D t ≠ 0 := by
    intro t h0
    have h1 : HasDerivAt (fun t => D' (D t)) (deriv D' (D t) * deriv D t) t :=
      ((hDs'.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
        ((hDs.differentiable (by simp)).differentiableAt.hasDerivAt)
    have h2 : HasDerivAt (fun t => D' (D t)) 1 t := by
      have h3 : (fun t => D' (D t)) = fun t => t + m * (2 * Real.pi) := funext hm
      rw [h3]
      exact (hasDerivAt_id t).add_const _
    have h4 := h1.unique h2
    rw [h0, mul_zero] at h4
    exact zero_ne_one h4
  -- a negative derivative would reverse the orientation
  have hpos : ∀ t, 0 < deriv D t := by
    intro t
    rcases lt_trichotomy (deriv D t) 0 with hlt | heq | hgt
    · exfalso
      have h1 := Surface.preservesAt_neg_circleOrientation_of_lift_neg (f := d) (g := D)
        (fun t => (hDe t).symm) hlt ((d.contMDiff.mdifferentiable (by simp)) _)
      exact (hd (Circle.exp t)).not_neg h1
    · exact absurd heq (hne t)
    · exact hgt
  have hmono : StrictMono D := strictMono_of_deriv_pos hpos
  have hdeg : Circle.degree (d.toHomeomorph : C(Circle, Circle)) = 1 := by
    rcases Circle.degree_homeomorph d.toHomeomorph with h | h
    · exact h
    · exfalso
      have h1 := Circle.lift_add_two_pi D.continuous hD 0
      rw [h] at h1
      have h2 : D 0 < D (0 + 2 * Real.pi) := hmono (by linarith [Real.pi_pos])
      have h3 : (0 : ℝ) < 2 * Real.pi := by positivity
      push_cast at h1
      linarith
  refine ⟨D, hDs, hDe, fun t k => ?_, hpos⟩
  have h1 := Circle.lift_add_int_mul D.continuous hD t k
  rw [hdeg] at h1
  simpa using h1

/-- A continuous self-map of the real line which commutes with the translations by the
multiples of `2π` is onto. -/
theorem surjective_of_add_int_mul {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ (t : ℝ) (k : ℤ), f (t + k * (2 * Real.pi)) = f t + k * (2 * Real.pi)) :
    Function.Surjective f := by
  intro u
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(u - f 0) / (2 * Real.pi)⌋ with hk
  have h1 : (k : ℝ) * (2 * Real.pi) ≤ u - f 0 := by
    have := Int.floor_le ((u - f 0) / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at this
    exact this
  have h2 : u - f 0 < ((k : ℝ) + 1) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one ((u - f 0) / (2 * Real.pi))
    rw [div_lt_iff₀ hpi] at this
    exact this
  have ha : f ((k : ℝ) * (2 * Real.pi)) = f 0 + k * (2 * Real.pi) := by
    have := h 0 k
    rwa [zero_add] at this
  have hb : f (((k : ℝ) + 1) * (2 * Real.pi)) = f 0 + ((k : ℝ) + 1) * (2 * Real.pi) := by
    have := h 0 (k + 1)
    rw [zero_add] at this
    push_cast at this
    exact this
  have hab : (k : ℝ) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by nlinarith
  have hu : u ∈ Icc (f ((k : ℝ) * (2 * Real.pi))) (f (((k : ℝ) + 1) * (2 * Real.pi))) := by
    rw [ha, hb]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hab hf.continuousOn hu
  exact ⟨θ, hθ⟩

/-! ### Smooth families of diffeomorphisms of the line -/

/-- A smooth family of increasing surjections of the real line has a smooth family of inverses:
if `K (s, θ)` is smooth in `(s, θ)`, with positive derivative in `θ`, and `θ ↦ K (s, θ)` is onto
for every `s`, then the function `E` with `K (s, E (s, u)) = u` is smooth in `(s, u)`. -/
theorem exists_contDiff_fibrewise_inverse {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ∞ K)
    (hpos : ∀ p, 0 < fderiv ℝ K p (0, 1))
    (hsurj : ∀ s, Function.Surjective fun θ => K (s, θ)) :
    ∃ E : ℝ × ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ s u, K (s, E (s, u)) = u) ∧
      ∀ s θ, E (s, K (s, θ)) = θ := by
  have hKd : ∀ p, HasFDerivAt K (fderiv ℝ K p) p := fun p =>
    (hK.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hderiv : ∀ s θ, HasDerivAt (fun θ => K (s, θ)) (fderiv ℝ K (s, θ) (0, 1)) θ := by
    intro s θ
    have h2 : HasDerivAt (fun θ : ℝ => (s, θ)) ((0 : ℝ), (1 : ℝ)) θ :=
      (hasDerivAt_const θ s).prodMk (hasDerivAt_id θ)
    exact (hKd (s, θ)).comp_hasDerivAt θ h2
  have hmono : ∀ s, StrictMono fun θ => K (s, θ) := fun s =>
    strictMono_of_deriv_pos fun θ => by
      rw [(hderiv s θ).deriv]
      exact hpos _
  let E : ℝ × ℝ → ℝ := fun p => (hsurj p.1 p.2).choose
  have hE1 : ∀ s u, K (s, E (s, u)) = u := fun s u => (hsurj s u).choose_spec
  have hE2 : ∀ s θ, E (s, K (s, θ)) = θ := fun s θ => (hmono s).injective (hE1 s (K (s, θ)))
  refine ⟨E, ?_, hE1, hE2⟩
  -- the map `G (s, θ) = (s, K (s, θ))` of the plane and its inverse
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, K p)
  let Ginv : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, E p)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hK
  have hGinvG : ∀ a, Ginv (G a) = a := fun a => Prod.ext rfl (hE2 a.1 a.2)
  have hGGinv : ∀ y, G (Ginv y) = y := fun y => Prod.ext rfl (hE1 y.1 y.2)
  have hGinv : ContDiff ℝ ∞ Ginv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set a : ℝ × ℝ := Ginv y with ha
    have hy : G a = y := hGGinv y
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ K a)
    have hL : HasFDerivAt G L a := hasFDerivAt_fst.prodMk (hKd a)
    have hinj : Function.Injective L.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ hv
      have h1 : x = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ K a (x, y) = 0 := congrArg Prod.snd hv
      subst h1
      have h3 : ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [h3, map_smul, smul_eq_mul] at h2
      have h4 : y = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · exact absurd h (hpos a).ne'
      rw [h4]
      rfl
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
    have he : HasFDerivAt G (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) a := by
      have h1 : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := by
        ext <;> rfl
      rw [h1]
      exact hL
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : ContDiffAt ℝ ∞ (hG.contDiffAt.localInverse he hn) (G a) :=
      hG.contDiffAt.to_localInverse he hn
    have h2 : ∀ᶠ z in 𝓝 (G a), Ginv z = hG.contDiffAt.localInverse he hn z :=
      (hG.contDiffAt.hasStrictFDerivAt' he hn).localInverse_unique
        (Filter.Eventually.of_forall hGinvG)
    rw [← hy]
    exact h1.congr_of_eventuallyEq h2
  exact contDiff_snd.comp hGinv

/-- The step function of the straight-line isotopy: a smooth function on the real line with
values in `[0, 1]`, equal to `0` on `(-∞, 1/3]` and to `1` on `[2/3, ∞)`. -/
def isotopyStep (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1)

/-- The step function is smooth. -/
theorem contDiff_isotopyStep : ContDiff ℝ ∞ isotopyStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step function vanishes on `(-∞, 1/3]`. -/
theorem isotopyStep_of_le {s : ℝ} (hs : s ≤ 1 / 3) : isotopyStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step function is `1` on `[2/3, ∞)`. -/
theorem isotopyStep_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : isotopyStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step function is nonnegative. -/
theorem isotopyStep_nonneg (s : ℝ) : 0 ≤ isotopyStep s := Real.smoothTransition.nonneg _

/-- The step function is at most `1`. -/
theorem isotopyStep_le_one (s : ℝ) : isotopyStep s ≤ 1 := Real.smoothTransition.le_one _

/-- The straight-line isotopy from the identity of the real line to a map `D`: at the time `s`
the point `θ` is sent to `θ + ρ(s) (D θ - θ)`, where `ρ` is the step function. -/
def straightLine (D : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.2 + isotopyStep p.1 * (D p.2 - p.2)

/-- The straight-line isotopy to a smooth map is smooth in time and position together. -/
theorem contDiff_straightLine {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (straightLine D) :=
  contDiff_snd.add ((contDiff_isotopyStep.comp contDiff_fst).mul
    ((hD.comp contDiff_snd).sub contDiff_snd))

/-- The straight-line isotopy to a map which commutes with the translations by the multiples of
`2π` commutes with them at every time. -/
theorem straightLine_add_int_mul {D : ℝ → ℝ}
    (hD : ∀ (t : ℝ) (k : ℤ), D (t + k * (2 * Real.pi)) = D t + k * (2 * Real.pi))
    (s θ : ℝ) (k : ℤ) :
    straightLine D (s, θ + k * (2 * Real.pi)) = straightLine D (s, θ) + k * (2 * Real.pi) := by
  simp only [straightLine, hD]
  ring

/-- The derivative in the position of the straight-line isotopy. -/
theorem hasDerivAt_straightLine {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (s θ : ℝ) :
    HasDerivAt (fun θ => straightLine D (s, θ)) (1 + isotopyStep s * (deriv D θ - 1)) θ := by
  have h1 : HasDerivAt D (deriv D θ) θ :=
    (hD.differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hasDerivAt_id θ).add ((h1.sub (hasDerivAt_id θ)).const_mul (isotopyStep s))

/-- The straight-line isotopy to a smooth map with positive derivative has positive derivative
in the position at every time. -/
theorem fderiv_straightLine_pos {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (hpos : ∀ t, 0 < deriv D t)
    (p : ℝ × ℝ) : 0 < fderiv ℝ (straightLine D) p (0, 1) := by
  obtain ⟨s, θ⟩ := p
  have h1 : HasFDerivAt (straightLine D) (fderiv ℝ (straightLine D) (s, θ)) (s, θ) :=
    ((contDiff_straightLine hD).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun θ : ℝ => (s, θ)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ s).prodMk (hasDerivAt_id θ)
  have h3 := (h1.comp_hasDerivAt θ h2).unique (hasDerivAt_straightLine hD s θ)
  rw [h3]
  have h4 := isotopyStep_nonneg s
  have h5 := isotopyStep_le_one s
  have h6 := hpos θ
  rcases h4.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · nlinarith [mul_pos h0 h6]

/-! ### Level-preserving maps of the cylinder -/

/-- The self-map of the cylinder `[0, 1] × S¹` covered by the map `(s, θ) ↦ (s, K (s, θ))` of
the strip `[0, 1] × ℝ`: the point `(s, x)` is sent to `(s, exp (i K (s, arg x)))`.  It is meant
for functions `K` with `K (s, θ + 2π) = K (s, θ) + 2π`. -/
def levelTwist (K : ℝ × ℝ → ℝ) (p : Icc (0 : ℝ) 1 × Circle) : Icc (0 : ℝ) 1 × Circle :=
  (p.1, Circle.exp (K ((p.1 : ℝ), Complex.arg (p.2 : ℂ))))

variable {K K' : ℝ × ℝ → ℝ}

/-- The self-map of the cylinder covered by `(s, θ) ↦ (s, K (s, θ))` sends `(s, exp (i θ))` to
`(s, exp (i K (s, θ)))`. -/
theorem levelTwist_exp
    (hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi))
    (s : Icc (0 : ℝ) 1) (θ : ℝ) :
    levelTwist K (s, Circle.exp θ) = (s, Circle.exp (K ((s : ℝ), θ))) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  refine Prod.ext rfl ?_
  show Circle.exp (K ((s : ℝ), Complex.arg (Circle.exp θ : ℂ))) = Circle.exp (K ((s : ℝ), θ))
  rw [hk, hK, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The self-map of the cylinder covered by a smooth map of the strip is smooth. -/
theorem contMDiff_levelTwist (hKs : ContDiff ℝ ∞ K)
    (hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi)) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (levelTwist K) := by
  have hπ : SmoothCover.HasSmoothSections ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) Circle.exp) :=
    SmoothCover.hasSmoothSections_id.prodMap SmoothCover.hasSmoothSections_circleExp
  have hπ' : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) Circle.exp) :=
    contMDiff_id.prodMap contMDiff_circleExp
  have hin : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : Icc (0 : ℝ) 1 × ℝ => ((q.1 : ℝ), q.2)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hG : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : Icc (0 : ℝ) 1 × ℝ => (q.1, K ((q.1 : ℝ), q.2))) :=
    contMDiff_fst.prodMk (hKs.contMDiff.comp hin)
  exact hπ.contMDiff_of_lift hπ' hG fun q => levelTwist_exp hK q.1 q.2

/-- Composition of the self-maps of the cylinder covered by maps of the strip. -/
theorem levelTwist_levelTwist
    (hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi))
    (p : Icc (0 : ℝ) 1 × Circle) :
    levelTwist K (levelTwist K' p) = levelTwist (fun q => K (q.1, K' q)) p :=
  levelTwist_exp hK p.1 _

/-- The self-map of the cylinder covered by the identity of the strip is the identity. -/
theorem levelTwist_snd (p : Icc (0 : ℝ) 1 × Circle) : levelTwist (fun q => q.2) p = p :=
  Prod.ext rfl (Circle.exp_arg p.2)

/-- The self-map of the cylinder covered by `(s, θ) ↦ (s, K (s, θ))` is the identity on the
levels `s` at which `K (s, θ) = θ`. -/
theorem levelTwist_of_eq_snd {p : Icc (0 : ℝ) 1 × Circle}
    (h : ∀ θ, K ((p.1 : ℝ), θ) = θ) : levelTwist K p = p :=
  Prod.ext rfl ((congrArg Circle.exp (h _)).trans (Circle.exp_arg p.2))

/-- The self-map of the cylinder covered by `(s, θ) ↦ (s, K (s, θ))` acts by `d` on the levels
`s` at which `K (s, ·)` covers `d`. -/
theorem levelTwist_of_eq_lift {p : Icc (0 : ℝ) 1 × Circle} {D : ℝ → ℝ} {d : Circle → Circle}
    (hD : ∀ t, Circle.exp (D t) = d (Circle.exp t))
    (h : ∀ θ, K ((p.1 : ℝ), θ) = D θ) : levelTwist K p = (p.1, d p.2) := by
  refine Prod.ext rfl ?_
  show Circle.exp (K ((p.1 : ℝ), Complex.arg (p.2 : ℂ))) = d p.2
  rw [h, hD, Circle.exp_arg]

/-- An orientation-preserving diffeomorphism `d` of the circle is isotopic to the identity, by
an isotopy which is constant near its two ends: there is a diffeomorphism of the cylinder
`[0, 1] × S¹` which preserves the levels, is the identity on the levels `s ≤ 1/3` and acts by
`d` on the levels `s ≥ 2/3`. -/
theorem exists_diffeomorph_cylinder_of_preserves (d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hd : Surface.circleOrientation.Preserves Surface.circleOrientation d) :
    ∃ Ψ : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
        (Icc (0 : ℝ) 1 × Circle),
      (∀ p, (Ψ p).1 = p.1) ∧ (∀ p : Icc (0 : ℝ) 1 × Circle, (p.1 : ℝ) ≤ 1 / 3 → Ψ p = p) ∧
      ∀ p : Icc (0 : ℝ) 1 × Circle, 2 / 3 ≤ (p.1 : ℝ) → Ψ p = (p.1, d p.2) := by
  obtain ⟨D, hDs, hDe, hDk, hDpos⟩ := exists_lift_of_preserves d hd
  have hKs := contDiff_straightLine hDs
  have hKk := straightLine_add_int_mul hDk
  obtain ⟨E, hEs, hKE, hEK⟩ := exists_contDiff_fibrewise_inverse hKs
    (fderiv_straightLine_pos hDs hDpos) fun s => surjective_of_add_int_mul
      (hKs.continuous.comp (Continuous.prodMk_right s)) fun t k => hKk s t k
  have hEk : ∀ (s θ : ℝ) (k : ℤ),
      E (s, θ + k * (2 * Real.pi)) = E (s, θ) + k * (2 * Real.pi) := by
    intro s θ k
    have h1 := hKk s (E (s, θ)) k
    rw [hKE] at h1
    rw [← h1, hEK]
  refine ⟨{ toFun := levelTwist (straightLine D)
            invFun := levelTwist E
            left_inv := fun p => ?_
            right_inv := fun p => ?_
            contMDiff_toFun := contMDiff_levelTwist hKs hKk
            contMDiff_invFun := contMDiff_levelTwist hEs hEk }, fun p => rfl,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [levelTwist_levelTwist hEk]
    have h1 : (fun q : ℝ × ℝ => E (q.1, straightLine D q)) = fun q => q.2 :=
      funext fun q => hEK q.1 q.2
    rw [h1]
    exact levelTwist_snd p
  · rw [levelTwist_levelTwist hKk]
    have h1 : (fun q : ℝ × ℝ => straightLine D (q.1, E q)) = fun q => q.2 :=
      funext fun q => hKE q.1 q.2
    rw [h1]
    exact levelTwist_snd p
  · exact levelTwist_of_eq_snd fun θ => by simp [straightLine, isotopyStep_of_le hp]
  · exact levelTwist_of_eq_lift hDe fun θ => by simp [straightLine, isotopyStep_of_ge hp]

end Circle

namespace BordismB

variable {m : ℕ}

/-! ### The bordism attached to a diffeomorphism of the circle -/

/-- The collar profile `t ↦ t / (1 + 2 t)` does not exceed the identity on `[0, ∞)`. -/
theorem collarProfile_le_self {t : ℝ} (ht : 0 ≤ t) : collarProfile t ≤ t := by
  unfold collarProfile
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- A diffeomorphism of the cylinder `[0, 1] × M` which is the identity near the end `{0} × M`
preserves the product orientation. -/
theorem preserves_prod_of_eq_self_near_zero (M : ClosedOrientedManifold m)
    (Ψ : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (Icc (0 : ℝ) 1 × M.carrier))
    {ε : ℝ} (hε : 0 < ε) (h : ∀ p : Icc (0 : ℝ) 1 × M.carrier, (p.1 : ℝ) < ε → Ψ p = p) :
    ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod M.orientation) Ψ := by
  intro w
  set x : M.carrier := w.2 with hx
  have h₀ : ((Manifold.Orientation.icc 0 1).prod M.orientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod M.orientation) Ψ (⟨0, by simp⟩, x) := by
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : Icc (0 : ℝ) 1 × M.carrier | (p.1 : ℝ) < ε} :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show ((0 : ℝ)) < ε from hε)] with p hp
    exact (h p hp).symm
  have hg : Continuous fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, x) : Icc (0 : ℝ) 1 × M.carrier) :=
    Continuous.prodMk continuous_projIcc continuous_const
  have hU : IsPreconnected ((fun t : ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one t, x) : Icc (0 : ℝ) 1 × M.carrier)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hg.continuousOn
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => Ψ.isLocalDiffeomorph y) ?_ ?_
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext (Subtype.ext (by simp)) rfl⟩
  · exact ⟨(w.1 : ℝ), w.1.2, Prod.ext (projIcc_val zero_le_one w.1) rfl⟩

/-- The bordism attached to an orientation-preserving diffeomorphism of the circle is
equivalent to the cylinder over the circle: such a diffeomorphism is isotopic to the
identity. -/
theorem ofDiffeo_circle_equiv_cylinder (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) :
    (ofDiffeo d hd).Equiv (cylinder circle) := by
  obtain ⟨Ψ, -, hΨ0, hΨ1⟩ := Circle.exists_diffeomorph_cylinder_of_preserves d hd
  have hΨo := preserves_prod_of_eq_self_near_zero circle Ψ (ε := 1 / 3) (by norm_num)
    fun p hp => hΨ0 p hp.le
  have hprof : ∀ q : EuclideanHalfSpace 1, q.1 0 < 1 / 3 →
      collarProfile (Manifold.halfLineCoord q) ≤ 1 / 3 := fun q hq =>
    (collarProfile_le_self (Manifold.halfLineCoord_nonneg q)).trans hq.le
  refine ⟨((cylinderDiffeomorph circle).trans Ψ).trans (cylinderDiffeomorph circle).symm, ?_,
    ⟨1 / 3, by norm_num, fun p hp => ?_⟩, ⟨1 / 3, by norm_num, fun p hp => ?_⟩⟩
  · exact ((preserves_cylinderDiffeomorph circle).diffeomorph_trans hΨo).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm circle)
  · have h1 : Ψ (cylinderInCollar circle.carrier p) = cylinderInCollar circle.carrier p :=
      hΨ0 _ ((cylinderInCollar_fst p).trans_le (hprof p.1 hp))
    exact congrArg (cylinderDiffeomorph circle).symm h1
  · have h2 : 2 / 3 ≤ ((cylinderOutCollar circle.carrier (p.1, d.symm p.2)).1 : ℝ) := by
      have h3 : ((cylinderOutCollar circle.carrier (p.1, d.symm p.2)).1 : ℝ) =
          1 - collarProfile (Manifold.halfLineCoord p.1) := cylinderOutCollar_fst _
      have h4 := hprof p.1 hp
      linarith
    have h1 : Ψ (cylinderOutCollar circle.carrier (p.1, d.symm p.2)) =
        cylinderOutCollar circle.carrier p :=
      (hΨ1 _ h2).trans (Prod.ext rfl (d.apply_symm_apply p.2))
    exact congrArg (cylinderDiffeomorph circle).symm h1

/-- In the bordism category, the morphism attached to an orientation-preserving diffeomorphism
of the circle is the identity of the circle. -/
theorem mk_ofDiffeo_circle (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) :
    (Hom.mk (ofDiffeo d hd) : circle ⟶ circle) = CategoryTheory.CategoryStruct.id circle :=
  Hom.mk_eq_mk (ofDiffeo_circle_equiv_cylinder d hd)

/-- The class of the bordism attached to an orientation-preserving diffeomorphism of the circle
is the class of the cylinder over the circle. -/
theorem Hom.ofDiffeo_circle (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) :
    Hom.ofDiffeo d hd = Hom.id circle :=
  Hom.mk_eq_mk (ofDiffeo_circle_equiv_cylinder d hd)

/-- The morphism attached to an orientation-preserving diffeomorphism from the circle onto a
closed oriented manifold `N` does not depend on the diffeomorphism: two parametrisations of `N`
by the circle give the same morphism of the bordism category. -/
theorem mk_ofDiffeo_eq_of_circle {N : ClosedOrientedManifold 1}
    (f g : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : circle.orientation.Preserves N.orientation f)
    (hg : circle.orientation.Preserves N.orientation g) :
    Hom.mk (ofDiffeo f hf) = Hom.mk (ofDiffeo g hg) := by
  have hd : circle.orientation.Preserves circle.orientation (f.trans g.symm) :=
    hf.diffeomorph_trans hg.diffeomorph_symm
  have hfg : (f.trans g.symm).trans g = f := by
    ext x
    simp
  have key : ∀ (e : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
      (he : circle.orientation.Preserves N.orientation e), e = f →
      Hom.mk (ofDiffeo e he) = Hom.mk (ofDiffeo f hf) := by
    rintro e he rfl
    rfl
  have h : circle.orientation.Preserves N.orientation ((f.trans g.symm).trans g) :=
    hd.diffeomorph_trans hg
  have h1 := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq (f.trans g.symm) hd g hg h
  rw [← key _ h hfg, ← h1]
  exact (congrArg (fun φ => Hom.comp φ (Hom.mk (ofDiffeo g hg)))
    (Hom.ofDiffeo_circle (f.trans g.symm) hd)).trans (Hom.id_comp _)

/-- The morphism attached to an orientation-preserving diffeomorphism from a closed oriented
manifold `N` onto the circle does not depend on the diffeomorphism. -/
theorem mk_ofDiffeo_eq_to_circle {N : ClosedOrientedManifold 1}
    (f g : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : N.orientation.Preserves circle.orientation f)
    (hg : N.orientation.Preserves circle.orientation g) :
    Hom.mk (ofDiffeo f hf) = Hom.mk (ofDiffeo g hg) := by
  have hd : circle.orientation.Preserves circle.orientation (g.symm.trans f) :=
    hg.diffeomorph_symm.diffeomorph_trans hf
  have hfg : g.trans (g.symm.trans f) = f := by
    ext x
    simp
  have key : ∀ (e : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
      (he : N.orientation.Preserves circle.orientation e), e = f →
      Hom.mk (ofDiffeo e he) = Hom.mk (ofDiffeo f hf) := by
    rintro e he rfl
    rfl
  have h : N.orientation.Preserves circle.orientation (g.trans (g.symm.trans f)) :=
    hg.diffeomorph_trans hd
  have h1 := Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq g hg (g.symm.trans f) hd h
  rw [← key _ h hfg, ← h1]
  exact (congrArg (fun φ => Hom.comp (Hom.mk (ofDiffeo g hg)) φ)
    (Hom.ofDiffeo_circle (g.symm.trans f) hd)).trans (Hom.comp_id _)

end BordismB
