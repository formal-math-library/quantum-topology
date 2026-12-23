/-
A logarithm of the secants of a map of the plane.
-/
import Canon.Lemmas.Analysis.PlaneSecant.LinearPart
import Canon.Lemmas.Analysis.ContinuousExpLift
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Logarithms of secants

An injective continuous map `G` of the plane has secants `(G b - G a) / (b - a)` without zeros.
Suppose it is continuously differentiable with positive Jacobian on an open set `W`, which may
leave out singular points.  In polar coordinates `b = a + r e^{iθ}` about `a` the secants extend
over the points `r = 0`, `a ∈ W` by the derivative.  The part `r > 0` of the parameter space is
simply connected, so they have a logarithm.  If `W` is not empty it is periodic in `θ`, so it is
a function of the pair `(a, b)`, symmetric, and near the diagonal over `W` it is a logarithm of
the linear part of the derivative corrected by the principal logarithm of `1 + μ e^{-2iθ}`,
`|μ| < 1`.  In particular the linear part has no turns about the singular points.

## Main results

* `PlaneSecant.exists_log`: the logarithm.
-/

open Set Filter Function Topology
open scoped Real ComplexConjugate unitInterval

noncomputable section

namespace PlaneSecant

/-- The point `e^{iθ}`. -/
def direction (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem continuous_direction : Continuous direction := by unfold direction; fun_prop

theorem direction_ne_zero (θ : ℝ) : direction θ ≠ 0 := Complex.exp_ne_zero _

theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem direction_add (θ η : ℝ) : direction (θ + η) = direction θ * direction η := by
  simp [direction, ← Complex.exp_add, add_mul]

theorem direction_pi : direction π = -1 := Complex.exp_pi_mul_I

theorem direction_two_pi : direction (2 * π) = 1 := by
  simp [direction]

theorem norm_conj_div_self_le (w : ℂ) : ‖conj w / w‖ ≤ 1 := by
  rw [norm_div, Complex.norm_conj]
  exact div_self_le_one _

variable {G : ℂ → ℂ} {W : Set ℂ}

/-- The principal logarithm that corrects the linear part to the value on the direction `u`. -/
def bend (G : ℂ → ℂ) (a u : ℂ) : ℂ :=
  Complex.log (1 + Complex.conjPart (fderiv ℝ G a) / Complex.linearPart (fderiv ℝ G a) *
    (conj u / u))

/-- The secant at `a` in the direction `θ` at distance `r`, the derivative at `r = 0`. -/
def secant (G : ℂ → ℂ) (p : ℂ × ℝ × ℝ) : ℂ :=
  if p.2.1 = 0 then fderiv ℝ G p.1 (direction p.2.2) / direction p.2.2
  else (G (p.1 + p.2.1 • direction p.2.2) - G p.1) / (p.2.1 • direction p.2.2)

theorem exp_bend {a : ℂ} (hpos : 0 < (fderiv ℝ G a).det) (θ : ℝ) :
    Complex.linearPart (fderiv ℝ G a) * Complex.exp (bend G a (direction θ)) =
      fderiv ℝ G a (direction θ) / direction θ := by
  have hre := Complex.re_pos_one_add_conjPart_div hpos (norm_conj_div_self_le (direction θ))
  rw [bend, Complex.exp_log (fun e => by simp [e] at hre), Complex.apply_eq_parts]
  have h0 := Complex.linearPart_ne_zero_of_det_pos hpos
  have h1 := direction_ne_zero θ
  field_simp

theorem continuousOn_bend (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W)
    (hpos : ∀ a ∈ W, 0 < (fderiv ℝ G a).det) :
    ContinuousOn (fun q : ℂ × ℝ => bend G q.1 (direction q.2)) (W ×ˢ univ) := by
  have hd : ContinuousOn (fun q : ℂ × ℝ => fderiv ℝ G q.1) (W ×ˢ univ) :=
    (hG.continuousOn_fderiv_of_isOpen hW le_rfl).comp continuousOn_fst fun q hq => hq.1
  have hu : Continuous fun q : ℂ × ℝ => direction q.2 := continuous_direction.comp continuous_snd
  refine ContinuousOn.clog ?_ fun q hq => Or.inl
    (Complex.re_pos_one_add_conjPart_div (hpos q.1 hq.1) (norm_conj_div_self_le _))
  exact continuousOn_const.add (((Complex.continuous_conjPart.comp_continuousOn hd).div
    (Complex.continuous_linearPart.comp_continuousOn hd) fun q hq =>
      Complex.linearPart_ne_zero_of_det_pos (hpos q.1 hq.1)).mul
    (((Complex.continuous_conj.comp hu).div hu fun q => direction_ne_zero _).continuousOn))

theorem secant_ne_zero (hinj : Injective G) (hpos : ∀ a ∈ W, 0 < (fderiv ℝ G a).det)
    {p : ℂ × ℝ × ℝ} (hp : p.2.1 ≠ 0 ∨ p.1 ∈ W) : secant G p ≠ 0 := by
  rw [secant]
  split_ifs with h
  · have hd := hpos _ (hp.resolve_left fun h' => h' h)
    rw [← exp_bend hd]
    exact mul_ne_zero (Complex.linearPart_ne_zero_of_det_pos hd) (Complex.exp_ne_zero _)
  · have h1 : p.2.1 • direction p.2.2 ≠ 0 := smul_ne_zero h (direction_ne_zero _)
    exact div_ne_zero (sub_ne_zero.2 fun e => h1 (by simpa using hinj e)) h1

theorem continuousAt_secant (hG : Continuous G) (hW : IsOpen W) (hGW : ContDiffOn ℝ 1 G W)
    {p : ℂ × ℝ × ℝ} (hp : p.2.1 ≠ 0 ∨ p.1 ∈ W) : ContinuousAt (secant G) p := by
  obtain ⟨a, r, θ⟩ := p
  by_cases hr : r = 0
  · subst hr
    have ha : W ∈ 𝓝 a := hW.mem_nhds (hp.resolve_left fun h => h rfl)
    have hN : Continuous fun p : ℂ × ℝ × ℝ => fderiv ℝ G a (direction p.2.2) / direction p.2.2 :=
      ((fderiv ℝ G a).continuous.comp (continuous_direction.comp continuous_snd.snd)).div
        (continuous_direction.comp continuous_snd.snd) fun p => direction_ne_zero _
    have hs := (hGW.contDiffAt ha).hasStrictFDerivAt one_ne_zero
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + δ < ε := ⟨ε / 3, by positivity, by linarith⟩
    have hlim : Tendsto (fun p : ℂ × ℝ × ℝ => (p.1 + p.2.1 • direction p.2.2, p.1))
        (𝓝 (a, 0, θ)) (𝓝 (a, a)) := by
      have hc : Continuous fun p : ℂ × ℝ × ℝ => (p.1 + p.2.1 • direction p.2.2, p.1) :=
        (continuous_fst.add (continuous_snd.fst.smul
          (continuous_direction.comp continuous_snd.snd))).prodMk continuous_fst
      simpa using hc.tendsto (a, 0, θ)
    have hcd : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (a, 0, θ), ‖fderiv ℝ G p.1 - fderiv ℝ G a‖ < δ := by
      have : ContinuousAt (fun p : ℂ × ℝ × ℝ => fderiv ℝ G p.1) (a, 0, θ) :=
        ContinuousAt.comp (f := fun p : ℂ × ℝ × ℝ => p.1)
          ((hGW.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt ha) continuousAt_fst
      filter_upwards [this.eventually (Metric.ball_mem_nhds _ hδ)] with p hp'
      rwa [← dist_eq_norm]
    filter_upwards [hlim.eventually ((Asymptotics.isLittleO_iff.1 hs.isLittleO) hδ), hcd,
      (Metric.tendsto_nhds.1 (hN.tendsto (a, 0, θ))) δ hδ] with p hp hpd hpN
    have hu := norm_direction p.2.2
    have key : ‖secant G p - fderiv ℝ G a (direction p.2.2) / direction p.2.2‖ ≤ δ := by
      rw [secant]
      split_ifs with h
      · rw [← sub_div, ← sub_apply, norm_div, hu, div_one]
        exact ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [hu, mul_one])).trans hpd.le
      · simp only [add_sub_cancel_left, map_smul] at hp
        have h0 : (p.2.1 : ℂ) ≠ 0 := by exact_mod_cast h
        have h1 := direction_ne_zero p.2.2
        rw [show (G (p.1 + p.2.1 • direction p.2.2) - G p.1) / (p.2.1 • direction p.2.2) -
            fderiv ℝ G a (direction p.2.2) / direction p.2.2 =
            (G (p.1 + p.2.1 • direction p.2.2) - G p.1 -
              p.2.1 • fderiv ℝ G a (direction p.2.2)) / (p.2.1 • direction p.2.2) by
          simp only [Complex.real_smul]; field_simp, norm_div,
          div_le_iff₀ (norm_pos_iff.2 (smul_ne_zero h h1))]
        exact hp
    have h0 : secant G (a, 0, θ) = fderiv ℝ G a (direction θ) / direction θ := if_pos rfl
    rw [h0]
    calc dist (secant G p) (fderiv ℝ G a (direction θ) / direction θ)
        ≤ dist (secant G p) (fderiv ℝ G a (direction p.2.2) / direction p.2.2) +
          dist (fderiv ℝ G a (direction p.2.2) / direction p.2.2)
            (fderiv ℝ G a (direction θ) / direction θ) := dist_triangle _ _ _
      _ < ε := by rw [dist_eq_norm (secant G p)]; linarith
  · have hu : Continuous fun p : ℂ × ℝ × ℝ => p.2.1 • direction p.2.2 :=
      continuous_snd.fst.smul (continuous_direction.comp continuous_snd.snd)
    refine ContinuousAt.congr ?_ ((continuous_snd.fst.continuousAt
      (x := (a, r, θ))).eventually_ne hr |>.mono fun p hp => (if_neg hp).symm)
    exact ((hG.comp (continuous_fst.add hu)).sub
      (hG.comp continuous_fst)).continuousAt.div hu.continuousAt
        (smul_ne_zero hr (direction_ne_zero θ))

/-- Two continuous functions with one exponential on a connected space agree if they agree at one
point. -/
theorem eq_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, Complex.exp (f x) = Complex.exp (g x))
    (x₀ : A) (h₀ : f x₀ = g x₀) (x : A) : f x = g x :=
  congrFun (Complex.eq_of_forall_exp_eq_exp hf hg h (x₀ := x₀) h₀) x

/-- A logarithm of the secants in polar coordinates, periodic in the angle and unchanged by half
a turn about the other end. -/
theorem exists_polar (hG : Continuous G) (hinj : Injective G) (hW : IsOpen W)
    (hGW : ContDiffOn ℝ 1 G W) (hpos : ∀ a ∈ W, 0 < (fderiv ℝ G a).det) (hne : W.Nonempty) :
    ∃ (F : ℂ × ℝ × ℝ → ℂ) (l : ℂ → ℂ), ContinuousOn F {p | p.1 ∈ W ∨ 0 < p.2.1} ∧
      (∀ a r θ, 0 < r → Complex.exp (F (a, r, θ)) = secant G (a, r, θ)) ∧
      ContinuousOn l W ∧ (∀ a ∈ W, Complex.exp (l a) = Complex.linearPart (fderiv ℝ G a)) ∧
      (∀ a ∈ W, ∀ θ, F (a, 0, θ) = l a + bend G a (direction θ)) ∧
      (∀ a r θ (k : ℤ), 0 < r → F (a, r, θ + k * (2 * π)) = F (a, r, θ)) ∧
      ∀ a r θ, 0 < r → F (a + r • direction θ, r, θ + π) = F (a, r, θ) := by
  classical
  -- pull the part over the diagonal out, where the parameters form a product
  set 𝒟 : Set (ℂ × ℝ × ℝ) := {p | 0 < p.2.1 ∨ (p.2.1 = 0 ∧ p.1 ∈ W)}
  have hmem : ∀ q : I × 𝒟, 0 < q.2.1.2.1 + (1 - (q.1 : ℝ)) ∨
      (q.2.1.2.1 + (1 - (q.1 : ℝ)) = 0 ∧ q.2.1.1 ∈ W) := fun q => by
    rcases q.2.2 with h | ⟨h, hW'⟩
    · exact Or.inl (by linarith [q.1.2.2])
    · rcases eq_or_lt_of_le q.1.2.2 with h1 | h1
      · exact Or.inr ⟨by rw [h, h1]; ring, hW'⟩
      · exact Or.inl (by linarith)
  have hmem' : ∀ q : I × 𝒟, q.2.1.2.1 + (1 - (q.1 : ℝ)) ≠ 0 ∨ q.2.1.1 ∈ W := fun q =>
    (hmem q).imp ne_of_gt And.right
  -- a logarithm where the distance is positive
  obtain ⟨F', hF', hF'e⟩ := CircleLog.exists_continuous_log
    (fun p : ℂ × ℝ × ℝ => secant G (p.1, Real.exp p.2.1, p.2.2))
    (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
      (f := fun p : ℂ × ℝ × ℝ => (p.1, Real.exp p.2.1, p.2.2))
      (continuousAt_secant hG hW hGW (Or.inl (Real.exp_pos _).ne')) (by fun_prop))
    fun p => secant_ne_zero (W := W) hinj hpos (Or.inl (Real.exp_pos _).ne')
  have hpos' : ∀ q : 𝒟, 0 < q.1.2.1 + 1 := fun q => by
    rcases q.2 with h | ⟨h, -⟩ <;> linarith
  have hF'' : Continuous fun q : 𝒟 => F' (q.1.1, Real.log (q.1.2.1 + 1), q.1.2.2) := by
    have hq : Continuous fun q : 𝒟 => (q.1 : ℂ × ℝ × ℝ) := continuous_subtype_val
    exact hF'.comp (hq.fst.prodMk (((hq.snd.fst.add continuous_const).log
      fun q => (hpos' q).ne').prodMk hq.snd.snd))
  obtain ⟨L, hL, hLe, -⟩ := Complex.exists_continuous_log_homotopy
    (G := fun q : I × 𝒟 => secant G (q.2.1.1, q.2.1.2.1 + (1 - (q.1 : ℝ)), q.2.1.2.2))
    (continuous_iff_continuousAt.2 fun q => ContinuousAt.comp
      (f := fun q : I × 𝒟 => (q.2.1.1, q.2.1.2.1 + (1 - (q.1 : ℝ)), q.2.1.2.2))
      (continuousAt_secant hG hW hGW (hmem' q)) (by fun_prop))
    (fun q => secant_ne_zero hinj hpos (hmem' q)) hF'' fun q => by
      rw [hF'e, Real.exp_log (hpos' q)]
      simp
  -- read on an open set of parameters
  set O : Set (ℂ × ℝ × ℝ) := {p | p.1 ∈ W ∨ 0 < p.2.1}
  set clamp : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ := fun p => (p.1, max p.2.1 0, p.2.2)
  have hclamp : ∀ p ∈ O, clamp p ∈ 𝒟 := fun p hp => by
    rcases lt_or_ge 0 p.2.1 with h | h
    · exact Or.inl (lt_max_of_lt_left h)
    · exact Or.inr ⟨max_eq_right h, hp.resolve_right h.not_gt⟩
  set F : ℂ × ℝ × ℝ → ℂ := fun p => if h : p ∈ O then L (1, ⟨clamp p, hclamp p h⟩) else 0
  have hF : ContinuousOn F O := continuousOn_iff_continuous_domRestrict.2 <| by
    refine (hL.comp ((continuous_const (y := (1 : I))).prodMk
      (Continuous.subtype_mk (f := fun p : O => clamp p)
      (by fun_prop) fun p => hclamp p p.2))).congr fun p => ?_
    show _ = F p
    simp only [F, dif_pos p.2]
    rfl
  have hFe : ∀ p ∈ O, Complex.exp (F p) = secant G (clamp p) := fun p hp => by
    simp only [F, dif_pos hp, hLe]
    simp [clamp]
  have hOo : IsOpen O :=
    (hW.preimage continuous_fst).union (isOpen_lt continuous_const continuous_snd.fst)
  have hOc : IsPreconnected O := by
    refine isPreconnected_of_forall (0, 1, 0) fun p hp => ?_
    have hH : IsPreconnected {q : ℂ × ℝ × ℝ | 0 < q.2.1} := by
      rw [show {q : ℂ × ℝ × ℝ | 0 < q.2.1} = univ ×ˢ (Ioi (0 : ℝ) ×ˢ univ) by ext; simp]
      exact isPreconnected_univ.prod (isPreconnected_Ioi.prod isPreconnected_univ)
    refine ⟨{q | 0 < q.2.1} ∪ (fun r : ℝ => (p.1, r, p.2.2)) '' Icc (min p.2.1 1) (max p.2.1 1),
      ?_, Or.inl (show (0 : ℝ) < 1 from one_pos),
      Or.inr ⟨p.2.1, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩, ?_⟩
    · rintro q (hq | ⟨r, hr, rfl⟩)
      · exact Or.inr hq
      · exact hp.imp id fun h => (lt_min h one_pos).trans_le hr.1
    · exact hH.union (p.1, 1, p.2.2) (show (0 : ℝ) < 1 from one_pos)
        ⟨1, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
        (isPreconnected_Icc.image _ (by fun_prop))
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hOc
  -- over the diagonal
  have h00 : ∀ a ∈ W, ∀ θ, secant G (clamp (a, 0, θ)) =
      Complex.linearPart (fderiv ℝ G a) * Complex.exp (bend G a (direction θ)) := fun a ha θ => by
    rw [exp_bend (hpos a ha)]
    simp [clamp, secant]
  set l : ℂ → ℂ := fun a => F (a, 0, 0) - bend G a (direction 0)
  have hb := continuousOn_bend hW hGW hpos
  have hl : ContinuousOn l W := (hF.comp (by fun_prop) fun a ha => Or.inl ha).sub
    (hb.comp (f := fun a : ℂ => (a, (0 : ℝ))) (by fun_prop) fun a ha => ⟨ha, mem_univ _⟩)
  have hlexp : ∀ a ∈ W, Complex.exp (l a) = Complex.linearPart (fderiv ℝ G a) := fun a ha => by
    rw [Complex.exp_sub, hFe _ (Or.inl ha), h00 a ha, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  have h0 : ∀ a ∈ W, ∀ θ, F (a, 0, θ) = l a + bend G a (direction θ) := fun a ha θ =>
    eq_of_exp_eq (A := ℝ) (f := fun θ => F (a, 0, θ))
      (g := fun θ => l a + bend G a (direction θ))
      (hF.comp_continuous (by fun_prop) fun θ => Or.inl ha)
      (continuous_const.add (hb.comp_continuous (f := fun θ : ℝ => (a, θ)) (by fun_prop)
        fun θ => ⟨ha, mem_univ _⟩))
      (fun θ => by rw [hFe _ (Or.inl ha), h00 a ha, Complex.exp_add, hlexp a ha])
      0 (sub_add_cancel _ _).symm θ
  obtain ⟨a₀, ha₀⟩ := hne
  have hbend : ∀ (a u c : ℂ), c = 1 ∨ c = -1 → bend G a (u * c) = bend G a u := by
    rintro a u c (rfl | rfl) <;> simp [bend, neg_div_neg_eq]
  -- a map of the parameters that keeps the secants keeps the logarithm
  have hinv : ∀ {τ : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}, Continuous τ → MapsTo τ O O →
      (∀ p ∈ O, secant G (clamp (τ p)) = secant G (clamp p)) →
      F (τ (a₀, 0, 0)) = F (a₀, 0, 0) → ∀ p ∈ O, F (τ p) = F p := fun {τ} hτ hτO hτe h p hp =>
    eq_of_exp_eq (A := O) (f := fun p => F (τ p)) (g := fun p => F p)
      (hF.comp_continuous (hτ.comp continuous_subtype_val) fun p => hτO p.2)
      (hF.comp_continuous continuous_subtype_val fun p => p.2)
      (fun p => by rw [hFe _ (hτO p.2), hFe _ p.2, hτe p p.2]) ⟨_, Or.inl ha₀⟩ h ⟨p, hp⟩
  have hper := hinv (τ := fun p => (p.1, p.2.1, p.2.2 + 2 * π)) (by fun_prop) (fun p hp => hp)
    (fun p _ => by simp only [clamp, secant, direction_add, direction_two_pi, mul_one])
    (by rw [h0 a₀ ha₀, h0 a₀ ha₀, direction_add, direction_two_pi, mul_one])
  have hsymm := hinv
    (τ := fun p => (p.1 + max p.2.1 0 • direction p.2.2, p.2.1, p.2.2 + π))
    ((continuous_fst.add ((continuous_snd.fst.max continuous_const).smul
      (continuous_direction.comp continuous_snd.snd))).prodMk (by fun_prop))
    (fun p hp => by
      rcases lt_or_ge 0 p.2.1 with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa [max_eq_right h] using hp.resolve_right h.not_gt))
    (fun p _ => by
      simp only [clamp, secant, direction_add, direction_pi, mul_neg, mul_one, smul_neg,
        add_neg_cancel_right]
      by_cases h : max p.2.1 0 = 0
      · simp [h, neg_div_neg_eq]
      · rw [if_neg h, if_neg h, div_neg, ← neg_div, neg_sub])
    (by
      simp only [max_self, zero_smul, add_zero]
      rw [h0 a₀ ha₀, h0 a₀ ha₀, direction_add, direction_pi, hbend _ _ _ (Or.inr rfl)])
  refine ⟨F, l, hF, fun a r θ hr => ?_, hl, hlexp, h0, fun a r θ k hr => ?_, fun a r θ hr => ?_⟩
  · rw [hFe _ (Or.inr hr)]
    simp [clamp, max_eq_left hr.le]
  · exact Function.Periodic.int_mul (f := fun t => F (a, r, t))
      (fun t => hper (a, r, t) (Or.inr hr)) k θ
  · simpa [max_eq_left hr.le] using hsymm (a, r, θ) (Or.inr hr)

/-- **The logarithm of the secants.**  It is symmetric, and near the diagonal over `W` it
approaches a logarithm `l` of the linear part of the derivative, corrected by `bend`. -/
theorem exists_log (hG : Continuous G) (hinj : Injective G) (hW : IsOpen W)
    (hGW : ContDiffOn ℝ 1 G W) (hpos : ∀ a ∈ W, 0 < (fderiv ℝ G a).det) (hne : W.Nonempty) :
    ∃ (Λ : ℂ → ℂ → ℂ) (l : ℂ → ℂ), ContinuousOn l W ∧
      (∀ a ∈ W, Complex.exp (l a) = Complex.linearPart (fderiv ℝ G a)) ∧
      ContinuousOn (uncurry Λ) {p | p.1 ≠ p.2} ∧
      (∀ a b, a ≠ b → Complex.exp (Λ a b) = (G b - G a) / (b - a)) ∧
      (∀ a b, a ≠ b → Λ a b = Λ b a) ∧
      ∀ a ∈ W, Tendsto (fun b => Λ a b - bend G a (b - a)) (𝓝[≠] a) (𝓝 (l a)) := by
  obtain ⟨F, l, hF, hFe, hl, hlexp, h0, hz, hsymm⟩ := exists_polar hG hinj hW hGW hpos hne
  have hO : IsOpen {p : ℂ × ℝ × ℝ | p.1 ∈ W ∨ 0 < p.2.1} :=
    (hW.preimage continuous_fst).union (isOpen_lt continuous_const continuous_snd.fst)
  -- the function of the two points
  set Λ : ℂ → ℂ → ℂ := fun a b => F (a, ‖b - a‖, (b - a).arg)
  have hval : ∀ a (r θ : ℝ), 0 < r → Λ a (a + r • direction θ) = F (a, r, θ) := by
    intro a r θ hr
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (r • direction θ).arg = θ + k * (2 * π) := by
      refine ⟨-toIocDiv Real.two_pi_pos (-π) θ, ?_⟩
      rw [Complex.real_smul, direction, Complex.exp_mul_I,
        Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod hr]
      rw [← self_sub_toIocDiv_zsmul Real.two_pi_pos (-π) θ, zsmul_eq_mul]
      push_cast
      ring
    simp only [Λ, add_sub_cancel_left, hk, norm_smul, norm_direction, mul_one, Real.norm_eq_abs,
      abs_of_pos hr, hz _ _ _ _ hr]
  have hpolar : ∀ a b : ℂ, b = a + ‖b - a‖ • direction (b - a).arg := fun a b => by
    rw [Complex.real_smul, direction, Complex.norm_mul_exp_arg_mul_I]
    ring
  refine ⟨Λ, l, hl, hlexp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hw : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    set η : ℂ × ℂ → ℝ := fun p => ((p.2 - p.1) / (b - a)).arg + (b - a).arg
    have hη : ContinuousAt η (a, b) := by
      refine ((Complex.continuousAt_arg ?_).comp (by fun_prop)).add continuousAt_const
      simp [div_self hw]
    have hc : ContinuousAt (fun p : ℂ × ℂ => F (p.1, ‖p.2 - p.1‖, η p)) (a, b) :=
      ContinuousAt.comp (hF.continuousAt (hO.mem_nhds (Or.inr (norm_pos_iff.2 hw))))
        (continuousAt_fst.prodMk ((by fun_prop : ContinuousAt
        (fun p : ℂ × ℂ => ‖p.2 - p.1‖) (a, b)).prodMk hη))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hab] with p hp
    have hw' : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
    rw [uncurry]
    conv_rhs => rw [hpolar p.1 p.2]
    rw [← hval p.1 ‖p.2 - p.1‖ (η p) (norm_pos_iff.2 hw')]
    congr 2
    simp only [η, direction_add]
    have e1 := Complex.norm_mul_exp_arg_mul_I ((p.2 - p.1) / (b - a))
    have e2 := Complex.norm_mul_exp_arg_mul_I (b - a)
    have e3 := Complex.norm_mul_exp_arg_mul_I (p.2 - p.1)
    simp only [direction, Complex.real_smul]
    rw [e3]
    rw [norm_div] at e1
    push_cast at e1
    have hn : (‖b - a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hw).ne'
    field_simp at e1
    refine mul_left_cancel₀ hw ?_
    linear_combination Complex.exp ((b - a).arg * Complex.I) * e1 + (p.2 - p.1) * e2
  · intro a b hab
    have hw : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    simp only [Λ, hFe _ _ _ (norm_pos_iff.2 hw), secant, norm_ne_zero_iff.2 hw, if_false]
    rw [← hpolar a b, Complex.real_smul, direction, Complex.norm_mul_exp_arg_mul_I]
  · intro a b hab
    have hw : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have h := hsymm a ‖b - a‖ (b - a).arg (norm_pos_iff.2 hw)
    rw [← hpolar a b, ← hval b ‖b - a‖ _ (norm_pos_iff.2 hw)] at h
    rw [show b + ‖b - a‖ • direction ((b - a).arg + π) = a by
      rw [direction_add, direction_pi, mul_neg, mul_one, smul_neg, ← sub_eq_add_neg,
        sub_eq_iff_eq_add, ← hpolar a b]] at h
    exact h.symm
  · intro a ha
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ θ ∈ Icc (-π) π,
        dist (F (a, r, θ) - bend G a (direction θ)) (l a) < ε :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => by
        have hH : ContinuousAt (fun q : ℝ × ℝ => F (a, q.1, q.2) - bend G a (direction q.2))
            (0, θ) :=
          (ContinuousAt.comp (f := fun q : ℝ × ℝ => (a, q.1, q.2))
            (hF.continuousAt (hO.mem_nhds (Or.inl ha))) (by fun_prop)).sub
          (ContinuousAt.comp (f := fun q : ℝ × ℝ => (a, q.2))
            ((continuousOn_bend hW hGW hpos).continuousAt
              (prod_mem_nhds (hW.mem_nhds ha) univ_mem)) (by fun_prop))
        refine hH.eventually (Metric.ball_mem_nhds _ hε) |>.mono ?_
        intro q hq
        simpa [h0 a ha θ] using hq
    have hn : Tendsto (fun b => ‖b - a‖) (𝓝[≠] a) (𝓝 0) := by
      simpa using
        ((by fun_prop : Continuous fun b => ‖b - a‖).tendsto a).mono_left nhdsWithin_le_nhds
    filter_upwards [hn.eventually hev, self_mem_nhdsWithin] with b hb hne
    have hw : b - a ≠ 0 := sub_ne_zero.2 hne
    have e : bend G a (b - a) = bend G a (direction (b - a).arg) := by
      have h1 := hpolar a b
      rw [← sub_eq_iff_eq_add'] at h1
      conv_lhs => rw [h1]
      rw [bend, bend, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
    rw [e]
    exact hb _ ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

end PlaneSecant
