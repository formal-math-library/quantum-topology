/-
A twist about the waist is not a class of a diffeomorphism which commutes with a reflection.
-/
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.Surface.PlanarHalfTwist
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Reflections exclude twists

For an isomorphism `P` of a bordism whose mapping cylinder has the class of the cylinder, every
circle-valued function winds as often along `P γ` as along `γ`, for a path `γ` from the incoming
to the outgoing end.  In an axial model the segment of the real axis from the rightmost hole to
the waist is fixed by the reflection, so its image under an isomorphism which commutes with the
reflection is real as well and does not wind about the hole, while a twist of the waist makes it
wind once.

## Main results

* `BordismB.CollarDiffeo.lift_sub_eq_of_ofDiffeo_eq_id`: the winding is unchanged.
* `BordismB.IsAxialModel.exists_waistTwist`: the twist of the waist.
* `BordismB.IsAxialModel.exists_ofDiffeo_ne_of_commute`: no isomorphism which commutes with the
  reflection has the class of that twist.
-/

open Set Filter
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismB

open TwoBordism (Class)
open PlanarDomain Manifold

/-- If the class of the mapping cylinder of `P` is the class of the cylinder, then along a path
`γ` from the incoming to the outgoing end a circle-valued function winds as often after `P` as
before: continuous lifts of the two composites have the same increment. -/
theorem CollarDiffeo.lift_sub_eq_of_ofDiffeo_eq_id {M N : ClosedOrientedManifold 1}
    {S : BordismB M N} {P : CollarDiffeo S S} (hP : Class.ofDiffeo P = Class.id S)
    (f : C(S.carrier, Circle)) (γ : C(ℝ, S.carrier))
    (hin : ∃ x, γ 0 = S.inCollar (halfLineMk 0, x))
    (hout : ∃ y, γ 1 = S.outCollar (halfLineMk 0, y)) {L₀ L₁ : ℝ → ℝ} (hL₀ : Continuous L₀)
    (hL₁ : Continuous L₁) (h₀ : ∀ t, Circle.exp (L₀ t) = f (γ t))
    (h₁ : ∀ t, Circle.exp (L₁ t) = f (P (γ t))) : L₁ 1 - L₁ 0 = L₀ 1 - L₀ 0 := by
  obtain ⟨Φ, -, ε, hε, hsrc, htgt, hinC, houtC⟩ :=
    Class.mk_eq_mk_iff.1 (hP.trans (Class.ofDiffeo_refl S).symm)
  have hz : (halfLineMk 0).1 0 < ε := by
    rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl]
    simpa using hε
  have hc0 : ∀ q : S.carrier, cylinderInCollar S.carrier (halfLineMk 0, q) =
      ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) := fun q => by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [cylinderInCollar_fst]
    simp [collarProfile]
  have hc1 : ∀ q : S.carrier, cylinderOutCollar S.carrier (halfLineMk 0, q) =
      ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), q) := fun q => by
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [cylinderOutCollar_fst]
    simp [collarProfile]
  have e0 : ∀ q, Φ ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) :=
    fun q => by
      have h := hsrc (halfLineMk 0, q) hz
      change Φ (cylinderInCollar _ _) = cylinderInCollar _ _ at h
      rwa [hc0] at h
  have e1 : ∀ q, Φ ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), q) = ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), P q) :=
    fun q => by
      have h := htgt (halfLineMk 0, P q) hz
      change Φ (cylinderOutCollar _ (halfLineMk 0, P.toDiffeomorph.symm (P.toDiffeomorph q))) =
        cylinderOutCollar _ (halfLineMk 0, P.toDiffeomorph q) at h
      rw [Diffeomorph.symm_apply_apply, hc1, hc1] at h
      exact h
  obtain ⟨x, hx⟩ := hin
  obtain ⟨y, hy⟩ := hout
  have e2 : ∀ u : Icc (0 : ℝ) 1, Φ (u, γ 0) = (u, γ 0) := fun u => by
    have h := hinC (halfLineMk 0, (cylinderDiffeomorph M).symm (u, x)) hz
    change Φ (u, S.inCollar (halfLineMk 0, x)) = (u, S.inCollar (halfLineMk 0, x)) at h
    rwa [← hx] at h
  have e3 : ∀ u : Icc (0 : ℝ) 1, Φ (u, γ 1) = (u, γ 1) := fun u => by
    have h := houtC (halfLineMk 0, (cylinderDiffeomorph N).symm (u, y)) hz
    change Φ (u, S.outCollar (halfLineMk 0, y)) = (u, S.outCollar (halfLineMk 0, y)) at h
    rwa [← hy] at h
  let p : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => f (Φ (p q.1, γ q.2)).2, f.continuous.comp (continuous_snd.comp
      (Φ.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (γ.continuous.comp continuous_snd))))⟩
  obtain ⟨e, he⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts H (0 : ℝ × ℝ) e he
  have hL' : ∀ q, Circle.exp (L q) = f (Φ (p q.1, γ q.2)).2 := fun q => congrFun hL q
  have hc := L.continuous
  have hp0 : p 0 = ⟨0, by simp⟩ := projIcc_left _
  have hp1 : p 1 = ⟨1, by simp⟩ := projIcc_right _
  have hb : (fun s : ℝ => L (s, 0)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun s => by simp [hL', e2]) 0 rfl
  have ht : (fun s : ℝ => L (s, 1)) = fun _ => L (0, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun s => by simp [hL', e3]) 0 rfl
  have hl : (fun t : ℝ => L (0, t)) = fun t => L₀ t + (L (0, 0) - L₀ 0) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun t => ?_) 0 (by ring)
    rw [Circle.exp_add, Circle.exp_sub, h₀, h₀, hL', hL', hp0, e0, e0, div_self', mul_one]
  have hr : (fun t : ℝ => L (1, t)) = fun t => L₁ t + (L (1, 0) - L₁ 0) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun t => ?_) 0 (by ring)
    rw [Circle.exp_add, Circle.exp_sub, h₁, h₁, hL', hL', hp1, e1, e1, div_self', mul_one]
  have k₀ : L (0, 1) = L₀ 1 + (L (0, 0) - L₀ 0) := congrFun hl 1
  have k₁ : L (1, 1) = L₁ 1 + (L (1, 0) - L₁ 0) := congrFun hr 1
  have k₂ : L (1, 1) = L (0, 1) := congrFun ht 1
  have k₃ : L (1, 0) = L (0, 0) := congrFun hb 1
  linarith

/-- The angle of the twist of the waist at the point `z`: it is `2π` in the disc of radius `1 / 2`
and `0` outside the disc of radius `3 / 4`. -/
def waistAngle (z : ℂ) : ℝ :=
  2 * Real.pi * Surface.PlanarHalfTwist.cutoff (1 / 4) (9 / 16) (‖z‖ ^ 2)

open Surface.PlanarHalfTwist in
/-- **The twist of the waist** of an axial model whose holes lie well inside the disc of radius
`1 / 2`: an isomorphism of the bordism which turns the point `z` by the angle `waistAngle z`. -/
theorem IsAxialModel.exists_waistTwist {M : ClosedOrientedManifold 1} {W : BordismB M circle}
    {ι : W.carrier → ℂ} {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r : ℝ}
    (h : IsAxialModel W ι cen dir r) (hr : 0 < r) (hcen : ∀ y, ‖cen y‖ + 2 * r ≤ 1 / 2) :
    ∃ T : CollarDiffeo W W,
      ∀ x, ι (T x) = Complex.exp ((waistAngle (ι x) : ℝ) * Complex.I) * ι x := by
  have hinv : ∀ s z, rotation 0 (1 / 4) (9 / 16) (-(2 * s), rotation 0 (1 / 4) (9 / 16)
      (2 * s, z)) = z ∧ rotation 0 (1 / 4) (9 / 16) (2 * s, rotation 0 (1 / 4) (9 / 16)
        (-(2 * s), z)) = z :=
    fun s z => ⟨rotation_neg_rotation _ _ _ _ z, rotation_rotation_neg _ _ _ _ z⟩
  obtain ⟨F, hF, hFz⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy
    (Φ := fun p => rotation 0 (1 / 4) (9 / 16) (2 * p.1, p.2))
    (Ψ := fun p => rotation 0 (1 / 4) (9 / 16) (-(2 * p.1), p.2))
    ((contDiff_rotation _ _ _).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
    ((contDiff_rotation _ _ _).comp ((contDiff_const.mul contDiff_fst).neg.prodMk contDiff_snd))
    hinv (fun z => by rw [mul_zero, rotation_zero])
  have hFval : ∀ z, F z = Complex.exp ((waistAngle z : ℝ) * Complex.I) * z := fun z => by
    rw [hFz, rotation, waistAngle]
    simp only [sub_zero, zero_add, mul_one]
    congr 2
    push_cast
    ring
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → F z = z := fun z hz => by
    rw [hFval, waistAngle, cutoff_of_le (by norm_num) (by nlinarith [norm_nonneg z]), mul_one]
    rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, one_mul]
  have hlarge : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → F z = z := fun z hz => by
    rw [hFval, waistAngle, cutoff_of_ge (by norm_num) (by nlinarith), mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hball : ∀ y, F '' Metric.ball (cen y) r = Metric.ball (cen y) r := fun y => by
    have hfix : ∀ z ∈ Metric.ball (cen y) r, F z = z := fun z hz => hsmall z (by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z (cen y), hcen y])
    exact Set.EqOn.image_eq_self hfix
  obtain ⟨ψ, hψ, hψι⟩ := h.isPlanarEmbedding.exists_diffeomorph_of_image h.isPlanarEmbedding hF (by
    rw [h.range_eq, Set.image_sdiff F.injective, image_iUnion,
      PlaneDiffeo.image_closedBall_of_fix (R := 3 / 4) (by norm_num) hlarge]
    simp only [hball])
  obtain ⟨δ, hδ, hk⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → kappa t < 2 ∧ 3 / 4 < kappa (-t) := by
    have hcont : Continuous kappa := (contDiff_kappa (n := 0)).continuous
    have h1 := (hcont.continuousAt (x := 0)).eventually_lt continuousAt_const
      (g := fun _ : ℝ => (2 : ℝ)) (by norm_num [kappa_zero])
    have h2 := (continuousAt_const (x := (0 : ℝ)) (y := (3 / 4 : ℝ))).eventually_lt
      (g := fun t : ℝ => kappa (-t)) (hcont.comp continuous_neg).continuousAt
      (by norm_num [kappa_zero])
    obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨δ, hδ, fun t ht => hball' (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨ε₁, hε₁, hin⟩ := h.inCollar_eq
  obtain ⟨ε₂, hε₂, hout⟩ := h.outCollar_eq
  refine ⟨⟨ψ, hψ, ⟨min ε₁ δ, lt_min hε₁ hδ, fun ⟨t, y⟩ ht => h.isPlanarEmbedding.1 ?_⟩,
    ⟨min ε₂ δ, lt_min hε₂ hδ, fun ⟨t, w⟩ ht => h.isPlanarEmbedding.1 ?_⟩⟩,
    fun x => (hψι x).trans (hFval _)⟩
  · have habs : |halfLineCoord t| < δ := by
      rw [abs_of_nonneg (halfLineCoord_nonneg t)]
      exact ht.trans_le (min_le_right _ _)
    rw [hψι, hin t y (ht.trans_le (min_le_left _ _)), hsmall]
    have h3 := norm_le_norm_add_norm_sub' (polar (cen y) r (halfLineCoord t, dir y)) (cen y)
    rw [norm_polar_sub _ hr] at h3
    nlinarith [hcen y, (hk _ habs).1]
  · have habs : |halfLineCoord t| < δ := by
      rw [abs_of_nonneg (halfLineCoord_nonneg t)]
      exact ht.trans_le (min_le_right _ _)
    rw [hψι]
    refine (congrArg F (hout t w (ht.trans_le (min_le_left _ _)))).trans
      ((hlarge _ ?_).trans (hout t w (ht.trans_le (min_le_left _ _))).symm)
    rw [← sub_zero (polar 0 1 (-halfLineCoord t, w)), norm_polar_sub 0 one_pos, one_mul]
    exact (hk _ habs).2.le

/-- **A reflection excludes the twist of the waist.**  In an axial model with a hole at
`c ≥ 0` to the right of all others, there is an isomorphism whose class differs from the class
of every isomorphism which commutes with the reflection. -/
theorem IsAxialModel.exists_ofDiffeo_ne_of_commute {M : ClosedOrientedManifold 1}
    {W : BordismB M circle} {ι : W.carrier → ℂ} {cen : M.carrier → ℂ} {dir : M.carrier → Circle}
    {r : ℝ} (h : IsAxialModel W ι cen dir r) (hr : 0 < r)
    (hcen : ∀ y, ‖cen y‖ + 2 * r ≤ 1 / 2) {y₀ : M.carrier} {c : ℝ} (hc : 0 ≤ c)
    (hy₀ : cen y₀ = c) (hdir : dir y₀ = 1) (hright : ∀ y, (cen y).re ≤ c)
    {τ : W.carrier → W.carrier} (hτ : ∀ x, ι (τ x) = conj (ι x)) :
    ∃ T : CollarDiffeo W W, ∀ g : CollarDiffeo W W, (∀ x, g (τ x) = τ (g x)) →
      Class.ofDiffeo g ≠ Class.ofDiffeo T := by
  obtain ⟨T, hT⟩ := h.exists_waistTwist hr hcen
  refine ⟨T, fun g hg heq => ?_⟩
  have hid : Class.ofDiffeo (g.trans T.symm) = Class.id W := by
    rw [← Class.vcomp_ofDiffeo, heq, Class.vcomp_ofDiffeo_symm]
  have hcb : c + r < 1 := by
    have := h.inside y₀
    rwa [hy₀, Complex.norm_real, Real.norm_of_nonneg hc] at this
  -- the segment of the real axis from the hole to the waist
  let x : ℝ → ℝ := fun t => c + r + projIcc 0 1 zero_le_one t * (1 - c - r)
  have hx : ∀ t, c + r ≤ x t ∧ x t ≤ 1 := fun t => by
    have h01 := (projIcc 0 1 zero_le_one t).2
    constructor <;> simp only [x] <;> nlinarith [h01.1, h01.2]
  have hmem : ∀ t, ((x t : ℝ) : ℂ) ∈ range ι := fun t => by
    rw [h.range_eq]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx t])]
      exact (hx t).2
    · simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm, not_exists, not_lt]
      intro y
      have hre := Complex.re_le_norm ((x t : ℂ) - cen y)
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      linarith [hright y, (hx t).1]
  choose γ hγ using hmem
  have hemb := h.isPlanarEmbedding.isEmbedding
  have hγc : Continuous γ := by
    rw [hemb.continuous_iff]
    exact (Complex.continuous_ofReal.comp (continuous_const.add
      ((continuous_subtype_val.comp continuous_projIcc).mul continuous_const))).congr
        fun t => (hγ t).symm
  have hγin : γ 0 = W.inCollar (halfLineMk 0, y₀) := h.isPlanarEmbedding.1 (by
    rw [hγ, h.inCollar_zero, hy₀, hdir]
    simp [x])
  have hout0 : ι (W.outCollar (halfLineMk 0, (1 : Circle))) = 1 := by
    obtain ⟨ε, hε, he⟩ := h.outCollar_eq
    rw [he _ _ (by
      rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl]
      simpa using hε)]
    simp [polar, kappa]
  have hγout : γ 1 = W.outCollar (halfLineMk 0, (1 : Circle)) := h.isPlanarEmbedding.1 (by
    rw [hγ, hout0]
    simp [x])
  -- its image stays real, to the right of the hole
  have hreal : ∀ t, conj (ι (g (γ t))) = ι (g (γ t)) := fun t => by
    have hfix : τ (γ t) = γ t := h.isPlanarEmbedding.1 (by rw [hτ, hγ, Complex.conj_ofReal])
    rw [← hτ, ← hg, hfix]
  let a : ℝ → ℝ := fun t => (ι (g (γ t))).re
  have ha : ∀ t, ι (g (γ t)) = (a t : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.1 (hreal t)).symm
  have hac : Continuous a := Complex.continuous_re.comp
    (hemb.continuous.comp (g.toDiffeomorph.continuous.comp hγc))
  obtain ⟨δ₁, hδ₁, hgin⟩ := g.inCollar
  obtain ⟨δ₂, hδ₂, hgout⟩ := g.outCollar
  have hz : ∀ δ : ℝ, 0 < δ → (halfLineMk 0).1 0 < δ := fun δ hδ => by
    rw [show (halfLineMk 0).1 0 = halfLineCoord (halfLineMk 0) from rfl]
    simpa using hδ
  have hg0 : g (γ 0) = γ 0 := by rw [hγin]; exact hgin _ (hz _ hδ₁)
  have hg1 : g (γ 1) = γ 1 := by rw [hγout]; exact hgout _ (hz _ hδ₂)
  have ha0 : a 0 = c + r := by
    simp only [a]
    rw [hg0, hγ, Complex.ofReal_re]
    simp [x]
  have ha1 : a 1 = 1 := by
    simp only [a]
    rw [hg1, hγ, Complex.ofReal_re]
    simp [x]
  have hfar : ∀ t, r ≤ |a t - c| := fun t => by
    have := h.le_norm_sub (g (γ t)) y₀
    rwa [ha, hy₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  have hac' : ∀ t, c < a t := fun t => by
    by_contra hle
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := 0) hac.continuousOn
      (show c ∈ uIcc (a t) (a 0) from mem_uIcc.2 (Or.inl ⟨not_lt.1 hle, by linarith⟩))
    have := hfar s
    rw [hs, sub_self, abs_zero] at this
    linarith
  -- the angle about the hole, before and after the twist is undone
  have hne : ∀ p, ι p - c ≠ 0 := fun p hp => by
    have := h.le_norm_sub p y₀
    rw [hy₀, hp, norm_zero] at this
    linarith
  have hsphere : ∀ p, (ι p - c) / (‖ι p - c‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hne p))]
  let f : C(W.carrier, Circle) :=
    ⟨fun p => ⟨(ι p - c) / (‖ι p - c‖ : ℂ), hsphere p⟩,
      ((hemb.continuous.sub continuous_const).div (Complex.continuous_ofReal.comp
        (hemb.continuous.sub continuous_const).norm)
        fun p => by simpa using hne p).subtype_mk hsphere⟩
  have hTsymm : ∀ q : W.carrier,
      ι (T.symm q) = Complex.exp ((-waistAngle (ι q) : ℝ) * Complex.I) * ι q := fun q => by
    have e := hT (T.symm q)
    rw [CollarDiffeo.apply_symm_apply] at e
    have hn : ‖ι (T.symm q)‖ = ‖ι q‖ := by
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hw : waistAngle (ι (T.symm q)) = waistAngle (ι q) := by simp only [waistAngle, hn]
    rw [hw] at e
    refine mul_left_cancel₀ (Complex.exp_ne_zero ((waistAngle (ι q) : ℝ) * Complex.I)) ?_
    rw [← e, ← mul_assoc, ← Complex.exp_add]
    simp
  let θ : ℝ → ℝ := fun t => waistAngle ((a t : ℝ) : ℂ)
  have hθc : Continuous θ := by
    simp only [θ, waistAngle]
    exact continuous_const.mul ((Surface.PlanarHalfTwist.contDiff_cutoff _ _).continuous.comp
      ((Complex.continuous_ofReal.comp hac).norm.pow 2))
  let w : ℝ → ℂ := fun t => 1 - ((c / a t : ℝ) : ℂ) * Complex.exp ((θ t : ℝ) * Complex.I)
  have hwre : ∀ t, 0 < (w t).re := fun t => by
    have hq : c / a t < 1 := (div_lt_one (hc.trans_lt (hac' t))).2 (hac' t)
    have hq0 : 0 ≤ c / a t := div_nonneg hc (hc.trans_lt (hac' t)).le
    have := Real.cos_le_one (θ t)
    simp only [w, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    nlinarith
  have hwc : Continuous fun t => Complex.arg (w t) := by
    refine continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Or.inl (hwre t))).comp (f := w) ?_
    refine Continuous.continuousAt ?_
    exact continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_const.div hac
      fun t => (hc.trans_lt (hac' t)).ne')).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp hθc).mul continuous_const)))
  have hlift := CollarDiffeo.lift_sub_eq_of_ofDiffeo_eq_id hid f ⟨γ, hγc⟩ ⟨y₀, hγin⟩
    ⟨(1 : Circle), hγout⟩ (L₀ := fun _ => 0) (L₁ := fun t => -θ t + Complex.arg (w t))
    continuous_const (hθc.neg.add hwc) (fun t => ?_) fun t => ?_
  · have hw01 : Complex.arg (w 0) = 0 ∧ Complex.arg (w 1) = 0 := by
      have hθ0 : Complex.exp ((θ 0 : ℝ) * Complex.I) = 1 := by
        have hle : ‖((a 0 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
          have := hcen y₀
          rw [hy₀, Complex.norm_real, Real.norm_of_nonneg hc] at this
          rw [ha0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        simp only [θ, waistAngle]
        rw [Surface.PlanarHalfTwist.cutoff_of_le (by norm_num)
          (by nlinarith [norm_nonneg ((a 0 : ℝ) : ℂ)]), mul_one,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      have hθ1 : θ 1 = 0 := by
        simp only [θ, waistAngle]
        rw [ha1, Surface.PlanarHalfTwist.cutoff_of_ge (by norm_num) (by norm_num), mul_zero]
      have hle : ∀ t, 0 ≤ 1 - c / a t := fun t =>
        sub_nonneg.2 ((div_le_one (hc.trans_lt (hac' t))).2 (hac' t).le)
      constructor
      · simp only [w, hθ0, mul_one]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.arg_ofReal_of_nonneg (hle 0)
      · simp only [w, hθ1, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.arg_ofReal_of_nonneg (hle 1)
    have hθ : θ 0 = 2 * Real.pi ∧ θ 1 = 0 := by
      have hle : ‖((a 0 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        have := hcen y₀
        rw [hy₀, Complex.norm_real, Real.norm_of_nonneg hc] at this
        rw [ha0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      constructor <;> simp only [θ, waistAngle]
      · rw [Surface.PlanarHalfTwist.cutoff_of_le (by norm_num)
          (by nlinarith [norm_nonneg ((a 0 : ℝ) : ℂ)]), mul_one]
      · rw [ha1, Surface.PlanarHalfTwist.cutoff_of_ge (by norm_num) (by norm_num), mul_zero]
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    simp only [hw01.1, hw01.2, hθ.1, hθ.2] at hlift
    linarith
  · refine Subtype.ext ?_
    have hpos : (0 : ℝ) < x t - c := by linarith [(hx t).1]
    change ((Circle.exp 0 : Circle) : ℂ) = (ι (γ t) - c) / (‖ι (γ t) - c‖ : ℂ)
    rw [Circle.exp_zero, Circle.coe_one, hγ, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hpos.le,
      div_self (Complex.ofReal_ne_zero.2 hpos.ne')]
  · refine Subtype.ext ?_
    have hapos : 0 < a t := hc.trans_lt (hac' t)
    have hpt : ι ((g.trans T.symm) (γ t)) - c =
        (a t : ℂ) * (Complex.exp ((-θ t : ℝ) * Complex.I) * w t) := by
      rw [CollarDiffeo.trans_apply, hTsymm, ha]
      have e : Complex.exp ((-θ t : ℝ) * Complex.I) * Complex.exp ((θ t : ℝ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        simp
      have hq : (a t : ℂ) * ((c / a t : ℝ) : ℂ) = c := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hapos.ne']
      change Complex.exp ((-θ t : ℝ) * Complex.I) * (a t : ℂ) - c = _
      linear_combination ((a t : ℂ) * ((c / a t : ℝ) : ℂ)) * e + hq
    change ((Circle.exp (-θ t + Complex.arg (w t)) : Circle) : ℂ) =
      (ι ((g.trans T.symm) (γ t)) - c) / (‖ι ((g.trans T.symm) (γ t)) - c‖ : ℂ)
    rw [Circle.coe_exp, hpt, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real,
      Real.norm_of_nonneg hapos.le, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.ofReal_mul]
    have hw0 : w t ≠ 0 := fun hw => by
      have := hwre t
      rw [hw, Complex.zero_re] at this
      exact lt_irrefl _ this
    have hwn : (‖w t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
    have hane : (a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hapos.ne'
    field_simp
    rw [mul_comm, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

end BordismB
