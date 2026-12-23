/-
The linearised operator of a cover of the source is Fredholm.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Extension
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Transfers
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.EndComposition
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective

/-!
# The linearised operator of a cover

On the strip of each chart the linearised equation is `∂_s + J ∂_t + A` with a positively oriented
complex structure `J` of the plane that tends far up and far down, with its derivative, to fields
not depending on `t`, while `A` tends to rotations by angles outside `π ℤ`.  Such an operator is
Fredholm.  This covers the linearisation at a map that is only asymptotic to the ends, as well as
coefficients that are static there.  Where two charts meet the operators have
leading parts that are carried to each other by the frames of the sections and of the values, so
the operator glued from them between the spaces of the two systems is Fredholm.

## Main definitions

* `BorderedFloer.Strips.TendsToStatic`: fields of the strip asymptotic to fields of `s`.
* `BorderedFloer.Strips.IsModelCoeff`: the coefficients on one strip.
* `BorderedFloer.Strips.SourceCover.IsCovariant`: agreement of the leading parts.

## Main results

* `BorderedFloer.Strips.IsModelCoeff.isFredholm`: the operators of the strips are Fredholm.
* `BorderedFloer.Strips.SourceCover.isFredholm_operator`: so is the glued one.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis StripCover EuclideanHalfSpace
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- Along `L` in `t` the field tends, with its derivative, to the smooth field `l` of `s`. -/
structure TendsToStatic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (l : ℝ → F) (L : Filter ℝ) : Prop where
  /-- The limit is smooth. -/
  smooth : ContDiffOn ℝ ∞ l (Icc 0 1)
  /-- The values tend to it. -/
  value : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto f (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 (l s))
  /-- The derivatives tend to its. -/
  deriv : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fderivWithin ℝ f strip) (𝓝[Icc (0 : ℝ) 1] s ×ˢ L)
    (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s)))

/-- **Static fields at decaying values.**  A smooth family of fields that does not depend on `t`
on an open set of times, read at values that tend to zero with their derivatives, tends to its
static member at zero. -/
theorem TendsToStatic.comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ × ℝ → E → F} {B : Set E} (hB : IsOpen B)
    (h0 : (0 : E) ∈ B) (ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E => a q.1 q.2) (strip ×ˢ B))
    {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f strip) (hfB : MapsTo f strip B) {L : Filter ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hUL : U ∈ L) {t₀ : ℝ}
    (hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ v ∈ B, a (s, t) v = a (s, t₀) v)
    (hf0 : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto f (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 0))
    (hf1 : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fderivWithin ℝ f strip) (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 0)) :
    TendsToStatic (fun x => a x (f x)) (fun s => a (s, t₀) 0) L := by
  set g : ℝ × E → F := fun q => a (q.1, t₀) q.2
  set S : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ B
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod hB.uniqueDiffOn
  have hg : ContDiffOn ℝ ∞ g S :=
    ha.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨⟨hq.1, trivial⟩, hq.2⟩
  have hl : ContDiffOn ℝ ∞ (fun s : ℝ => g (s, 0)) (Icc 0 1) :=
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, h0⟩
  have hmem : ∀ s : ℝ, ∀ᶠ x : ℝ × ℝ in 𝓝[Icc (0 : ℝ) 1] s ×ˢ L, x ∈ Icc (0 : ℝ) 1 ×ˢ U :=
    fun s => prod_mem_prod self_mem_nhdsWithin hUL
  have hval : ∀ x : ℝ × ℝ, x ∈ Icc (0 : ℝ) 1 ×ˢ U → a x (f x) = g (x.1, f x) := fun x hx =>
    hst x.1 hx.1 x.2 hx.2 _ (hfB ⟨hx.1, trivial⟩)
  have hd : ∀ x : ℝ × ℝ, x ∈ Icc (0 : ℝ) 1 ×ˢ U → fderivWithin ℝ (fun x => a x (f x)) strip x =
      (fderivWithin ℝ g S (x.1, f x)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ f strip x)) := fun x hx => by
    have hxs : x ∈ strip := ⟨hx.1, trivial⟩
    have he : (fun x => a x (f x)) =ᶠ[𝓝[strip] x] fun y => g (y.1, f y) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_snd).mem_nhds hx.2)] with y hy hyU
        using hval y ⟨hy.1, hyU⟩
    rw [he.fderivWithin_eq (hval x hx)]
    exact ((hg.differentiableOn (by simp) (x.1, f x) ⟨hx.1, hfB hxs⟩).hasFDerivWithinAt.comp
      (f := fun y : ℝ × ℝ => (y.1, f y)) x ((hasFDerivWithinAt_fst (s := strip)).prodMk
        (hf.differentiableOn (by simp) x hxs).hasFDerivWithinAt)
      fun y (hy : y ∈ strip) => (⟨hy.1, hfB hy⟩ : (y.1, f y) ∈ S)).fderivWithin
      (TR.uniqueDiffOn_strip x hxs)
  have hpair : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun x : ℝ × ℝ => (x.1, f x))
      (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝[S] (s, 0)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds (hf0 s hs),
      (hmem s).mono fun x hx => ⟨hx.1, hfB ⟨hx.1, trivial⟩⟩⟩
  refine ⟨hl, fun s hs => ?_, fun s hs => ?_⟩
  · exact ((hg.continuousOn (s, 0) ⟨hs, h0⟩).tendsto.comp (hpair s hs)).congr'
      ((hmem s).mono fun x hx => (hval x hx).symm)
  have hlim : (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (derivWithin (fun s : ℝ => g (s, 0)) (Icc 0 1) s) = (fderivWithin ℝ g S (s, 0)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) := by
    have h1 : HasDerivWithinAt (fun s : ℝ => g (s, 0)) (fderivWithin ℝ g S (s, 0) (1, 0))
        (Icc 0 1) s :=
      (hg.differentiableOn (by simp) (s, 0) ⟨hs, h0⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun s : ℝ => (s, (0 : E))) s
        ((hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ _))
        fun t ht => (⟨ht, h0⟩ : (t, (0 : E)) ∈ S)
    rw [h1.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.smulRight_apply, ← map_smul]
    simp
  show Tendsto _ _ (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    (derivWithin (fun s : ℝ => g (s, 0)) (Icc 0 1) s)))
  rw [hlim]
  exact (Gauge.tendsto_clm_comp
    (((hg.continuousOn_fderivWithin hS (by simp)) (s, 0) ⟨hs, h0⟩).tendsto.comp (hpair s hs))
    (Gauge.tendsto_clm_prod tendsto_const_nhds (hf1 s hs))).congr'
    ((hmem s).mono fun x hx => (hd x hx).symm)

/-- Coefficients of a model operator in one fibre coordinate: a smooth field of positively
oriented complex structures, asymptotic far up and far down to fields of `s`, and a continuous term
of order zero that tends there to rotations by angles outside `π ℤ`. -/
structure IsModelCoeff (J A : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : Prop where
  /-- The structures are smooth up to the edges. -/
  smooth : ContDiffOn ℝ ∞ J strip
  /-- The term of order zero is continuous. -/
  continuousOn_zero : ContinuousOn A strip
  /-- They square to minus one. -/
  sq : ∀ x ∈ strip, ∀ w, J x (J x w) = -w
  /-- They turn `1` upwards. -/
  pos : ∀ x ∈ strip, 0 < (J x (fun _ => 1) 0).im
  /-- The upper end. -/
  top : ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧ (∃ l, TendsToStatic J l atTop) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, Tendsto A (𝓝[Icc (0 : ℝ) 1] s ×ˢ atTop) (𝓝 (φ • Gauge.mulI 1))
  /-- The lower end. -/
  bot : ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧ (∃ l, TendsToStatic J l atBot) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, Tendsto A (𝓝[Icc (0 : ℝ) 1] s ×ˢ atBot) (𝓝 (φ • Gauge.mulI 1))

/-- A positively oriented structure of the plane is tamed by the area. -/
theorem area_structure_pos {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) (hpos : 0 < (L 1).im) {v : ℂ}
    (hv : v ≠ 0) : 0 < (conj v * L v).im := by
  obtain ⟨h1, h2, -⟩ := structure_entries hL hpos
  have e : (conj v * L v).im = v.re ^ 2 * (L 1).im - 2 * v.re * v.im * (L 1).re -
      v.im ^ 2 * (L Complex.I).re := by
    rw [planeMap_apply L v]
    simp [h1]
    ring
  have hkey : (L 1).im * (conj v * L v).im =
      (v.re * (L 1).im - v.im * (L 1).re) ^ 2 + v.im ^ 2 := by
    rw [e]
    linear_combination (-v.im ^ 2) * h2
  refine pos_of_mul_pos_right (hkey ▸ ?_) hpos.le
  rcases eq_or_ne v.im 0 with h | h
  · have hre : v.re ≠ 0 := fun h' => hv (Complex.ext h' h)
    rw [h]
    simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact pow_two_pos_of_ne_zero (mul_ne_zero hre hpos.ne')
  · positivity

/-- The area form on vectors with one component. -/
private def area : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp
    (ContinuousLinearMap.mul ℝ ℂ)).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp scalarEquiv.toContinuousLinearMap)
    scalarEquiv.toContinuousLinearMap

private theorem area_apply (v w : Fin 1 → ℂ) : area v w = (conj (v 0) * w 0).im := rfl

/-- A rotation does not change the area. -/
private theorem area_rotation (φ : Fin 1 → ℝ) (s : ℝ) (v w : Fin 1 → ℂ) :
    area (TR.endRotation φ s v) (TR.endRotation φ s w) = area v w := by
  simp only [area_apply, TR.endRotation_apply, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I]
  rw [show ∀ a b c e : ℂ, a * b * (c * e) = a * c * (b * e) from fun a b c e => by ring,
    ← Complex.exp_add]
  simp

namespace IsModelCoeff

variable {J A : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

/-- Model coefficients are coefficients. -/
theorem isCoeff (h : IsModelCoeff J A) : IsCoeff J A := by
  refine ⟨h.smooth.continuousOn, h.continuousOn_zero, ?_⟩
  obtain ⟨φp, -, ⟨lp, hlp⟩, hAp⟩ := h.top
  obtain ⟨φm, -, ⟨lm, hlm⟩, hAm⟩ := h.bot
  obtain ⟨C₁, hC₁⟩ := FloerAnalysis.exists_bound_of_ends (f := J) (gp := lp) (gm := lm)
    isCompact_Icc
    h.smooth.continuousOn hlp.value hlm.value
  obtain ⟨C₂, hC₂⟩ := FloerAnalysis.exists_bound_of_ends (f := A) (gp := fun _ => φp • Gauge.mulI 1)
    (gm := fun _ => φm • Gauge.mulI 1) isCompact_Icc h.continuousOn_zero hAp hAm
  exact ⟨max C₁ C₂, fun x hx => ⟨(hC₁ x.1 hx.1 x.2).trans (le_max_left _ _),
    (hC₂ x.1 hx.1 x.2).trans (le_max_right _ _)⟩⟩

/-- At a limit the structures still square to minus one and turn `1` upwards. -/
theorem limit_facts (h : IsModelCoeff J A) {l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {L : Filter ℝ}
    [L.NeBot] (hl : TendsToStatic J l L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ w, l s (l s w) = -w) ∧ 0 < (l s (fun _ => 1) 0).im := by
  have ht : Tendsto (fun t => J (s, t)) L (𝓝 (l s)) := (hl.value s hs).comp
    ((tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hs⟩).prodMk
      tendsto_id)
  have hsq : ∀ w, l s (l s w) = -w := fun w => by
    have h1 : Tendsto (fun t => J (s, t) (J (s, t) w)) L (𝓝 (l s (l s w))) :=
      (Continuous.tendsto (f := fun B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => B (B w))
        (continuous_id.clm_apply (continuous_id.clm_apply continuous_const)) (l s)).comp ht
    exact tendsto_nhds_unique (h1.congr fun t => h.sq (s, t) ⟨hs, trivial⟩ w) tendsto_const_nhds
  set o : Fin 1 → ℂ := fun _ => 1 with ho
  have hv : Continuous fun B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => (B o 0).im :=
    Complex.continuous_im.comp
      ((continuous_apply (0 : Fin 1)).comp (continuous_id.clm_apply continuous_const))
  refine ⟨hsq, lt_of_le_of_ne (ge_of_tendsto ((hv.tendsto (l s)).comp ht)
    (Eventually.of_forall fun t => (h.pos (s, t) ⟨hs, trivial⟩).le)) fun h0 => ?_⟩
  -- a structure moves the real vectors off the real ones
  have hr : l s o = (l s o 0).re • o := funext fun j => by
    rw [Subsingleton.elim j 0]
    show l s o 0 = (l s o 0).re • (1 : ℂ)
    apply Complex.ext <;> simp [h0.symm]
  have h2 := congrArg Complex.re (congrFun (hsq o) 0)
  rw [hr, map_smul, hr] at h2
  simp [ho] at h2
  nlinarith [sq_nonneg (l s (fun _ => 1) 0).re]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The operator of a strip is Fredholm.** -/
theorem isFredholm (h : IsModelCoeff J A) (hp : 2 < p) (hp' : p ≠ ⊤) :
    IsFredholm (chartOperator p J A) := by
  obtain ⟨φp, hφp, ⟨lp, hlp⟩, hAp⟩ := h.top
  obtain ⟨φm, hφm, ⟨lm, hlm⟩, hAm⟩ := h.bot
  have hskew : ∀ v w : Fin 1 → ℂ, area v w = -area w v := fun v w => by
    simp [area_apply]
    ring
  have hI : ∀ v w : Fin 1 → ℂ, area (Complex.I • v) (Complex.I • w) = area v w := fun v w => by
    simp [area_apply]
  have hpos : ∀ v : Fin 1 → ℂ, v ≠ 0 → 0 < area v (Complex.I • v) := fun v hv => by
    have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)
    have hn := Complex.normSq_pos.2 h0
    rw [Complex.normSq_apply] at hn
    simp [area_apply]
    linarith
  have htame : ∀ (φ s : ℝ) (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), (∀ w, B (B w) = -w) →
      0 < (B (fun _ => 1) 0).im → ∀ v : Fin 1 → ℂ, v ≠ 0 →
      0 < area (TR.endRotation (fun _ => φ) s v) (TR.endRotation (fun _ => φ) s (B v)) :=
    fun φ s B hB hB1 v hv => by
      rw [area_rotation, area_apply]
      have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)
      have h2 : 0 < (scalarEquiv (B (scalarEquiv.symm 1))).im := by
        rw [show scalarEquiv.symm 1 = fun _ => (1 : ℂ) from funext (scalarEquiv_symm_apply 1)]
        exact hB1
      have h1 := area_structure_pos (L := scalarEquiv.toContinuousLinearMap.comp
        (B.comp scalarEquiv.symm.toContinuousLinearMap))
        (fun w => by simp [hB]) h2 h0
      have hv' : scalarEquiv.symm (v 0) = v := scalarEquiv.symm_apply_apply v
      simpa [hv', scalarEquiv_apply] using h1
  have hiso : ∀ (φ : ℝ) (v w : Fin 1 → ℂ), (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) →
      area v w = 0 ∧ area (TR.endRotation (fun _ => φ) 1 v)
        (TR.endRotation (fun _ => φ) 1 w) = 0 := fun φ v w hv hw => by
    rw [area_rotation]
    simp [area_apply, hv 0, hw 0]
  have hfacts : (∀ s ∈ Icc (0 : ℝ) 1, (∀ w, lp s (lp s w) = -w) ∧ 0 < (lp s (fun _ => 1) 0).im) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (∀ w, lm s (lm s w) = -w) ∧ 0 < (lm s (fun _ => 1) 0).im :=
    ⟨fun s hs => h.limit_facts hlp hs, fun s hs => h.limit_facts hlm hs⟩
  have hsc := TR.isTamedFamily_scaleToI (φ := fun _ : Fin 1 => φp) hskew hI hpos (hiso φp) h.smooth
    h.sq fun x hx => htame φp x.1 _ (h.sq x hx) (h.pos x hx)
  have hst : ∀ (φ : ℝ) (l : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), ContDiffOn ℝ ∞ l (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (∀ w, l s (l s w) = -w) ∧ 0 < (l s (fun _ => 1) 0).im) → _ :=
    fun φ l hl hf => TR.isTamedFamily_scaleToI (K := fun x : ℝ × ℝ => l x.1)
      (φ := fun _ : Fin 1 => φ) hskew hI hpos (hiso φ)
      (hl.comp contDiff_fst.contDiffOn fun x hx => hx.1) (fun x hx => (hf x.1 hx.1).1)
      fun x hx => htame φ x.1 _ (hf x.1 hx.1).1 (hf x.1 hx.1).2
  have hΦ : ∀ (s τ : ℝ) (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), (∀ w, B (B w) = -w) →
      0 < (B (fun _ => 1) 0).im → τ ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun a : ℝ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) =>
        Scaling.scaleToI a.1 a.2) (τ, B) := fun s τ B hB hB1 hτ => by
    obtain ⟨h1, h2, -⟩ := TR.scaleToI_turned_pos (φ := fun _ : Fin 1 => φp) (s := s) hskew hI hpos
      hB (htame φp s B hB hB1) hτ
    exact Scaling.contDiffAt_scaleToI h1 h2
  have hq : ∀ (L : Filter ℝ) (τ s : ℝ), Tendsto (fun q : ℝ × ℝ × ℝ => q.2)
      (Gauge.endFilter τ s L) (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) := fun _ _ _ => tendsto_snd
  obtain ⟨hKs, hlim, hdlim⟩ := Orientation.contDiffOn_hasEndLimits_comp_of_tendsto
    (Φ := fun a : ℝ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => Scaling.scaleToI a.1 a.2) h.smooth
    hlp.smooth hlm.smooth (fun τ hτ x hx => hΦ x.1 τ _ (h.sq x hx) (h.pos x hx) hτ)
    (fun τ hτ s hs => hΦ s τ _ (hfacts.1 s hs).1 (hfacts.1 s hs).2 hτ)
    (fun τ hτ s hs => hΦ s τ _ (hfacts.2 s hs).1 (hfacts.2 s hs).2 hτ)
    (fun τ _ s hs => ⟨(hlp.value s hs).comp (hq _ _ _), (hlp.deriv s hs).comp (hq _ _ _)⟩)
    (fun τ _ s hs => ⟨(hlm.value s hs).comp (hq _ _ _), (hlm.deriv s hs).comp (hq _ _ _)⟩)
  have hdiag : ∀ φ : ℝ, CR.diagTerm (d := 1) (fun _ _ => φ) (0, 0) = φ • Gauge.mulI 1 := fun φ => by
    refine ContinuousLinearMap.ext fun w => funext fun l => ?_
    simp [Gauge.mulI, Complex.real_smul, mul_assoc]
  have hA : TR.HasEndLimits (fun q : ℝ × ℝ × ℝ => A q.2)
      (fun _ => CR.diagTerm (d := 1) (fun _ _ => φp) (0, 0))
      (fun _ => CR.diagTerm (d := 1) (fun _ _ => φm) (0, 0)) := by
    simp only [hdiag]
    exact ⟨h.continuousOn_zero.comp continuous_snd.continuousOn fun q hq => ⟨hq.2.1, trivial⟩,
      fun τ _ s hs => (hAp s hs).comp (hq _ _ _), fun τ _ s hs => (hAm s hs).comp (hq _ _ _)⟩
  obtain ⟨hF, -⟩ := TR.isFredholm_index_linOperator_of_tamedFamily (p := p) hp hp'
    (J := fun q => Scaling.scaleToI q.1 (J q.2)) hsc.1 hKs
    (Jp := fun a => Scaling.scaleToI a.1 (lp a.2)) (Jm := fun a => Scaling.scaleToI a.1 (lm a.2))
    (hst φp lp hlp.smooth hfacts.1).1 (hst φp lp hlp.smooth hfacts.1).2.1
    (hst φp lm hlm.smooth hfacts.2).1 (hst φp lm hlm.smooth hfacts.2).2.1 hlim hdlim (A := A)
    (φp := fun _ => φp) (φm := fun _ => φm) (fun _ => hφp) (fun _ => hφm) hA
    (fun τ hτ => ⟨area, hskew, hiso φp, fun s hs v hv =>
      (hst φp lp hlp.smooth hfacts.1).2.2 τ hτ (s, 0) ⟨hs, trivial⟩ v hv⟩)
    (fun τ hτ => ⟨area, hskew, hiso φm, fun s hs v hv =>
      (hst φm lm hlm.smooth hfacts.2).2.2 τ hτ (s, 0) ⟨hs, trivial⟩ v hv⟩)
  -- the last member of the family is the given one
  obtain ⟨C, hC⟩ := h.isCoeff.bound
  have hK1 : EqOn (fun x : ℝ × ℝ => Scaling.scaleToI 1 (J (x.1, x.2))) J strip := fun x hx =>
    Scaling.scaleToI_one (ContinuousLinearMap.ext (h.sq x hx))
      (TR.scaleToI_turned_pos (φ := fun _ : Fin 1 => φp) hskew hI hpos (h.sq x hx)
        (s := x.1) (htame φp x.1 _ (h.sq x hx) (h.pos x hx)) (right_mem_Icc.2 zero_le_one)).1
  refine (congrArg IsFredholm (ContinuousLinearMap.ext fun η => Lp.ext ?_)).mpr hF
  filter_upwards [TR.linOperator_ae_eq (h.smooth.continuousOn.congr hK1) h.continuousOn_zero
      ⟨C, fun x hx => ⟨(congrArg norm (hK1 hx)).trans_le (hC x hx).1, (hC x hx).2⟩⟩ η,
    TR.linOperator_ae_eq h.smooth.continuousOn h.continuousOn_zero ⟨C, hC⟩ η,
    CR.ae_mem_strip] with x h₁ h₂ hx
  refine h₂.trans (Eq.trans ?_ h₁.symm)
  simp only [show Scaling.scaleToI 1 (J (x.1, x.2)) = J x from hK1 hx]

end IsModelCoeff

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r)

/-- Inside the overlaps of the supports of the plateaus, off east infinity, the frames `L` of
sections and `L'` of values carry the leading parts of the operators of the charts to each other.
Off these supports the coefficients are cut off and need not agree. -/
def IsCovariant (L L' : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (J : Fin C.size → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : Prop :=
  ∀ i j, i ≠ j → ∀ q ∈ ((C.chart i).source ∩ (C.chart j).source) \ E,
    q ∉ (𝓡∂ 2).boundary X → q ∈ tsupport (C.plateau i) → q ∈ tsupport (C.plateau j) →
      ∀ a b : Fin 1 → ℂ,
      L i j q ((deriv (C.chartChange i j) ((C.chart i).toFun q)).re • a +
          (deriv (C.chartChange i j) ((C.chart i).toFun q)).im • b) +
        J i (Complex.equivRealProdCLM ((C.chart i).toFun q))
          (L i j q ((-(deriv (C.chartChange i j) ((C.chart i).toFun q)).im) • a +
            (deriv (C.chartChange i j) ((C.chart i).toFun q)).re • b)) =
      L' i j q (a + J j (Complex.equivRealProdCLM ((C.chart j).toFun q)) b)

variable [CompactSpace X] (hv : IsStripMap v Pm Pp)
  {L L' : Fin C.size → Fin C.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {J A : Fin C.size → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {a b : Fin C.size → X → ℝ}

/-- Transfers with the same weights, carried by the plateaus, for the two frames intertwine the
operators of the charts. -/
theorem isIntertwined_transfer (hL : C.IsFrame L) (hL' : C.IsFrame L')
    (hcov : C.IsCovariant L L' J) (ha : C.IsWeight a) (hb : C.IsWeight b)
    (ha' : ∀ i, tsupport (a i) ⊆ tsupport (C.plateau i))
    (hb' : ∀ i, tsupport (b i) ⊆ tsupport (C.plateau i)) (i j : Fin C.size) :
    IsIntertwined (C.transfer hv hL ha hb i j) (C.transfer hv hL' ha hb i j)
      (J i) (A i) (J j) (A j) := by
  refine ⟨(C.transfer_map hv hL' ha hb i j).trans (C.transfer_map hv hL ha hb i j).symm,
    fun x hx w w' => ?_, ?_⟩
  · have hxs : x ∈ strip := interior_subset hx
    rw [C.transfer_map, C.transfer_mult hv hL ha hb i j hxs, C.transfer_mult hv hL' ha hb i j hxs]
    by_cases hxt : toC x ∈ (C.chart i).target
    · obtain ⟨q, hq, hqx⟩ : ∃ q ∈ (C.chart i).source,
          Complex.equivRealProdCLM ((C.chart i).toFun q) = x :=
        ⟨_, (C.chart i).map_target' hxt, by rw [(C.chart i).right_inv' hxt]; simp⟩
      subst hqx
      simp only [chartField_coord _ _ hq, ContinuousLinearEquiv.symm_apply_apply, field,
        smul_apply, map_smul]
      rcases eq_or_ne (b j q) 0 with h0 | h0
      · simp [h0]
      have hqj := C.mem_source hq (hb.subset j (subset_tsupport _ h0))
      rcases eq_or_ne (a i q) 0 with h0' | h0'
      · simp [h0']
      rw [← smul_add]
      congr 1
      rcases eq_or_ne i j with rfl | hij
      · have hd : deriv (C.chartChange i i) ((C.chart i).toFun q) = 1 := by
          rw [C.chartChange_self]
          exact deriv_id _
        simp only [hd, hL.self i q hq, hL'.self i q hq, Complex.one_re, Complex.one_im,
          one_smul, zero_smul, add_zero, neg_zero, zero_add, ContinuousLinearMap.id_apply,
          C.holoMap_chartChange hq hq]
      · rw [C.holoMap_chartChange hq hqj]
        refine hcov i j hij q ⟨⟨hq, hqj⟩, C.notMem_east hij (C.mem_nbhd hq) (C.mem_nbhd hqj)⟩
          (fun hbd => ?_) (ha' i (subset_tsupport _ h0')) (hb' j (subset_tsupport _ h0)) w w'
        have h1 := ((C.chart i).mem_boundary_iff q hq).1 hbd
        have h2 := mem_interior_strip_iff.1 hx
        simp only [ContinuousLinearEquiv.symm_apply_apply] at h2
        exact h1 h2
    · simp [chartField_of_notMem _ _ hxt]
  · obtain ⟨R, hR⟩ := C.exists_transfer_far hv hL ha hb i j
    obtain ⟨R', hR'⟩ := C.exists_transfer_far hv hL' ha hb i j
    refine ⟨|R| + |R'| + 1, fun x hx hxR => ?_⟩
    have h1 := hR x hx (by linarith [le_abs_self R, abs_nonneg R'])
    have h2 := hR' x hx (by linarith [le_abs_self R', abs_nonneg R])
    simp only [Linear.defect, h1.1, zero_apply, ContinuousLinearMap.comp_zero, zero_add]
    rcases eq_or_ne i j with rfl | hij
    · have he : (C.transfer hv hL ha hb i i).mult x = (C.transfer hv hL' ha hb i i).mult x := by
        rw [C.transfer_mult hv hL ha hb i i hx, C.transfer_mult hv hL' ha hb i i hx]
        by_cases hxt : toC x ∈ (C.chart i).target
        · have hq := (C.chart i).map_target' hxt
          simp only [chartField_of_mem _ _ hxt, field]
          rw [hL.self i _ hq, hL'.self i _ hq]
        · simp [chartField_of_notMem _ _ hxt]
      have hmap : holoMap (C.transfer hv hL ha hb i i).map x = x := by
        rw [C.transfer_map, C.chartChange_self]
        simp [holoMap]
      rw [hmap, ← he]
      rcases h1.2 with h | ⟨-, h⟩ <;> simp [h]
    · rw [h1.2.resolve_right fun h => hij h.1, h2.2.resolve_right fun h => hij h.1]
      simp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A transfer of values after a cut-off glues the values. -/
theorem pullValue_glue_cutoff (hL' : C.IsFrame L') (hp' : p ≠ ⊤) (i j : Fin C.size)
    (η : Lp (Fin 1 → ℂ) p (volume.restrict strip)) :
    ((C.system hv hL').glue i j).pullValue p ((C.cutoff hv hL' j).pullValue p η) =
      (C.gluing hv hL' i j).pullValue p η := by
  have hprod : IsProduct (fun _ _ : Unit => (C.system hv hL').glue i j)
      (fun _ _ : Unit => C.cutoff hv hL' j) fun _ _ : Unit => C.gluing hv hL' i j := by
    intro _ _ x hx f
    rw [Fintype.sum_unique]
    refine (C.transfer_mult_comp hv hL' C.isWeight_psi C.isWeight_plateau C.isWeight_psi
      C.isWeight_plateau i j j hx f).trans ?_
    simp only [gluing, C.transfer_mult hv hL' _ _ i j hx]
    rw [C.transfer_map hv hL' C.isWeight_psi C.isWeight_plateau,
      C.transfer_map hv hL' C.isWeight_psi C.isWeight_psi]
    by_cases hxt : toC x ∈ (C.chart i).target
    · simp only [chartField_of_mem _ _ hxt, field, smul_apply, smul_smul]
      congr 1
      have h := C.psi_mul_plateau j ((C.chart i).invFun (toC x))
      linear_combination
        (C.psi i ((C.chart i).invFun (toC x)) * C.plateau j ((C.chart i).invFun (toC x)) +
          C.psi i ((C.chart i).invFun (toC x))) * h
    · simp [chartField_of_notMem _ _ hxt]
  have h := congrFun (congrArg
    (fun T : (Unit → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ]
      (Unit → Lp (Fin 1 → ℂ) p (volume.restrict strip)) => T fun _ => η)
    (combineValue_comp_combineValue hp' hprod)) ()
  simpa using h

/-- The value of the operator is glued from those of the strips. -/
theorem coe_operator_eq_gluing (hL : C.IsFrame L) (hL' : C.IsFrame L') (hp' : p ≠ ⊤)
    (η : (C.system hv hL).sections p) :
    ((C.system hv hL).operator (C.system hv hL') p (C.reading hv hL) (C.cutoff hv hL') J A η).1 =
      combineValue (C.gluing hv hL') p fun j =>
        chartOperator p (J j) (A j) (combine (C.reading hv hL) p η.1 j) := by
  funext i
  rw [GluingSystem.coe_operator_apply, combineValue_apply, combineValue_apply]
  exact Finset.sum_congr rfl fun j _ => C.pullValue_glue_cutoff hv hL' hp' i j _

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The cut-off functions are carried by the plateaus. -/
theorem tsupport_psi_subset (i : Fin C.size) : tsupport (C.psi i) ⊆ tsupport (C.plateau i) :=
  closure_mono fun q hq h => hq (by rw [← C.psi_mul_plateau i q, h, mul_zero])

/-- **The linearised operator of a cover is Fredholm.** -/
theorem isFredholm_operator (hL : C.IsFrame L) (hL' : C.IsFrame L') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hm : ∀ j, IsModelCoeff (J j) (A j)) (hcov : C.IsCovariant L L' J) :
    IsFredholm
      ((C.system hv hL).operator (C.system hv hL') p (C.reading hv hL) (C.cutoff hv hL') J A) :=
  GluingSystem.isFredholm_operator (μ := C.cutoff hv hL) hp hp' (fun j => (hm j).isCoeff)
    (fun j => (hm j).isFredholm hp hp')
    (fun i j => C.isIntertwined_transfer hv hL hL' hcov C.isWeight_psi C.isWeight_plateau
      C.tsupport_psi_subset (fun _ => Subset.rfl) i j)
    (fun j => C.isIntertwined_transfer hv hL hL' hcov C.isWeight_psi C.isWeight_plateau
      C.tsupport_psi_subset (fun _ => Subset.rfl) j j)
    (C.isProduct_reading hv hL)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {lead : Fin C.size → TR.LeadCoeff 1 Q} {zero : Fin C.size → TR.ZeroCoeff 1 Q} {U : Set Q}
  {ρ R : Fin C.size → ℝ}

end SourceCover

end BorderedFloer.Strips
