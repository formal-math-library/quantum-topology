/-
The regulator of a symbol along closed curves.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.LoopSymbol
import Canon.Lemmas.ComplementaryLemmas.KTwo.Point
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Order.Filter.Germ.Basic

/-!
# The regulator along closed curves

Two functions on a compact Riemann surface restrict to two loops along each closed curve that avoids
their zeros and poles. The symbol of these loops is bilinear and satisfies the relation of
Steinberg, for all but finitely many points of the surface, so it is defined on the second K-group
of the field of functions.

## Main definitions

* `ComplementaryLemmas.IsRegularAt f p`: the function `f` is holomorphic at `p` and not zero there.
* `ComplementaryLemmas.IsClosedCurve γ`: a closed curve of class `C¹`.

## Main result

* `ComplementaryLemmas.IsFunctionField.exists_loopSymbol_pow_eq_one`: if the symbol of two functions is
  torsion, the symbol of their loops is a root of unity of a fixed order, along the closed curves
  that avoid some finite set.
-/

noncomputable section

open Filter Set EynardOrantin TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The function `f` is holomorphic at `p` and not zero there. -/
def IsRegularAt (f : X → ℂ) (p : X) : Prop :=
  AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧ f p ≠ 0

/-- A closed curve of class `C¹`. -/
def IsClosedCurve (γ : ℝ → X) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ ∧ Function.Periodic γ 1

/-- A curve of class `C¹` read in a chart. -/
theorem contDiffAt_extChartAt {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    ContDiffAt ℝ 1 (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t := by
  have h := (contMDiffAt_iff_target.1 (hγ t)).2
  simpa [Function.comp_def] using contMDiffAt_iff_contDiffAt.1 h

/-- A function that is regular along a closed curve gives a loop. -/
theorem IsClosedCurve.isLoop {γ : ℝ → X} (hγ : IsClosedCurve γ) {f : X → ℂ}
    (hf : ∀ t, IsRegularAt f (γ t)) : IsLoop (f ∘ γ) := by
  refine ⟨fun t _ => ⟨?_, (hf t).2⟩, congrArg f (by simpa using (hγ.2 0).symm)⟩
  have h1 : ContDiffAt ℝ 1 ((f ∘ (extChartAt 𝓘(ℂ) (γ t)).symm) ∘ extChartAt 𝓘(ℂ) (γ t) ∘ γ) t :=
    ((hf t).1.contDiffAt.restrict_scalars ℝ).comp t (contDiffAt_extChartAt hγ.1 t)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hγ.1.continuous.continuousAt.eventually
    ((isOpen_extChartAt_source (I := 𝓘(ℂ)) (γ t)).mem_nhds (mem_extChartAt_source (γ t)))] with s hs
  exact congrArg f ((extChartAt 𝓘(ℂ) (γ t)).left_inv hs).symm

variable [RiemannSurface X]

/-- Whether a function is regular may be read in any chart. -/
theorem isRegularAt_of_analyticAt {f : X → ℂ} {a q : X} (hq : q ∈ (extChartAt 𝓘(ℂ) a).source)
    (h : AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a q)) (h0 : f q ≠ 0) :
    IsRegularAt f q := by
  refine ⟨?_, h0⟩
  have hq' : (extChartAt 𝓘(ℂ) q).symm (extChartAt 𝓘(ℂ) q q) ∈ (extChartAt 𝓘(ℂ) a).source := by
    rwa [extChartAt_to_inv]
  have h1 := analyticAt_transition (b := a) (mem_extChartAt_target (I := 𝓘(ℂ)) q) hq'
  have h2 : AnalyticAt ℂ ((f ∘ (extChartAt 𝓘(ℂ) a).symm) ∘
      extChartAt 𝓘(ℂ) a ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) :=
    AnalyticAt.comp (by rwa [Function.comp_apply, extChartAt_to_inv]) h1
  refine h2.congr ?_
  filter_upwards [eventually_transition (b := a) (mem_extChartAt_target (I := 𝓘(ℂ)) q) hq']
    with w hw
  exact congrArg f hw

omit [RiemannSurface X] in
/-- The chart at a point carries punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_chartAt_nhdsNE (p : X) :
    Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) :=
  tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.mono_left
    nhdsWithin_le_nhds, (chartAt ℂ p).eventually_ne_nhdsWithin (mem_chart_source ℂ p)⟩

/-- On a compact surface a property holds outside a finite set if it does near each point. -/
theorem eventually_cofinite_iff [CompactSpace X] {P : X → Prop} :
    (∀ᶠ p in cofinite, P p) ↔ ∀ p, ∀ᶠ q in 𝓝[≠] p, P q := by
  rw [← codiscrete_eq_cofinite]
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.trans ?_
  simp only [mem_univ, true_imp_iff, compl_univ, union_empty]
  rfl

/-- A meromorphic function without zeros outside a finite set is regular outside a finite set. -/
theorem eventually_isRegularAt [CompactSpace X] {f : X → ℂ}
    (hf : RiemannSurface.MeromorphicOn f univ) (h0 : ∀ᶠ p in cofinite, f p ≠ 0) :
    ∀ᶠ p in cofinite, IsRegularAt f p := by
  have h1 : ∀ᶠ q in cofinite, ∃ a, q ∈ (extChartAt 𝓘(ℂ) a).source ∧
      AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) a).symm) (extChartAt 𝓘(ℂ) a q) := by
    refine eventually_cofinite_iff.2 fun p => ?_
    filter_upwards [(tendsto_chartAt_nhdsNE p).eventually (hf p trivial).eventually_analyticAt,
      nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p)] with q h3 h4
    exact ⟨p, h4, h3⟩
  filter_upwards [h0, h1] with q h0 ⟨a, ha, h⟩
  exact isRegularAt_of_analyticAt ha h h0

variable [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {F : Type*} [Field F] [Algebra ℂ F]
  {a b : Fˣ}

/-- A polynomial in the two functions that is not zero in the field that they generate has finitely
many zeros. -/
theorem IsFunctionField.eventually_cofinite_ne (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ)
    {P : MvPolynomial (Fin 2) ℂ} (hP : MvPolynomial.aeval ![(a : F), (b : F)] P ≠ 0) :
    ∀ᶠ p in cofinite, MvPolynomial.eval ![x p, ℓ p] P ≠ 0 := by
  refine eventually_cofinite_iff.2 fun p => ?_
  filter_upwards [(tendsto_chartAt_nhdsNE p).eventually (h.eventually_ne hx hℓ hP p),
    nhdsWithin_le_nhds ((chartAt ℂ p).eventually_left_inverse (mem_chart_source ℂ p))] with q h1 h2
  rwa [h2] at h1

/-- Each element of the field is a meromorphic function, up to finitely many values. -/
theorem IsFunctionField.exists_functions (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ) :
    ∃ u : F → X → ℂ, (∀ f, RiemannSurface.MeromorphicOn (u f) univ) ∧
      (∀ f g, u (f + g) =ᶠ[cofinite] u f + u g) ∧ (∀ f g, u (f * g) =ᶠ[cofinite] u f * u g) ∧
      ∀ P, u (MvPolynomial.aeval ![(a : F), (b : F)] P) =ᶠ[cofinite] evalPolynomial x ℓ P := by
  have h1 (f : F) : ∃ P Q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![(a : F), (b : F)] Q ≠ 0 ∧
        f * MvPolynomial.aeval ![(a : F), (b : F)] Q =
          MvPolynomial.aeval ![(a : F), (b : F)] P := by
    have h2 : f ∈ IntermediateField.adjoin ℂ (range ![(a : F), (b : F)]) := by
      rw [Matrix.range_cons_cons_empty, h.1]
      trivial
    obtain ⟨P, Q, hf⟩ := (IntermediateField.mem_adjoin_range_iff ℂ _ f).1 h2
    by_cases hQ : MvPolynomial.aeval ![(a : F), (b : F)] Q = 0
    · exact ⟨0, 1, by simp, by simp [hf, hQ]⟩
    · exact ⟨P, Q, hQ, by rw [hf, div_mul_cancel₀ _ hQ]⟩
  choose P Q hQ hP using h1
  have h2 : ∀ (f : F) (N D : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval ![(a : F), (b : F)] D ≠ 0 →
        f * MvPolynomial.aeval ![(a : F), (b : F)] D = MvPolynomial.aeval ![(a : F), (b : F)] N →
          ∀ᶠ p in cofinite, evalPolynomial x ℓ (P f) p / evalPolynomial x ℓ (Q f) p =
            evalPolynomial x ℓ N p / evalPolynomial x ℓ D p := fun f N D hD hN => by
    have h3 : ∀ᶠ p in cofinite, MvPolynomial.eval ![x p, ℓ p] (P f * D - N * Q f) = 0 :=
      (h.2 _).1 (by
        rw [map_sub, map_mul, map_mul, ← hP, ← hN]
        ring)
    filter_upwards [h3, h.eventually_cofinite_ne hx hℓ (hQ f), h.eventually_cofinite_ne hx hℓ hD]
      with p h4 h5 h6
    rw [evalPolynomial, evalPolynomial, evalPolynomial, evalPolynomial, div_eq_div_iff h5 h6,
      ← sub_eq_zero, ← h4]
    simp
  refine ⟨fun f p => evalPolynomial x ℓ (P f) p / evalPolynomial x ℓ (Q f) p, fun f => ?_,
    fun f g => ?_, fun f g => ?_, fun N => ?_⟩
  · exact fun p _ => (meromorphicOn_evalPolynomial hx hℓ _ p trivial).div
      (meromorphicOn_evalPolynomial hx hℓ _ p trivial)
  · filter_upwards [h2 (f + g) (P f * Q g + P g * Q f) (Q f * Q g)
      (by rw [map_mul]; exact mul_ne_zero (hQ f) (hQ g)) (by
        rw [map_mul, map_add, map_mul, map_mul, ← hP, ← hP]
        ring), h.eventually_cofinite_ne hx hℓ (hQ f), h.eventually_cofinite_ne hx hℓ (hQ g)]
      with p h3 h4 h5
    rw [h3, Pi.add_apply, evalPolynomial, evalPolynomial, evalPolynomial, evalPolynomial,
      evalPolynomial, evalPolynomial, div_add_div _ _ h4 h5]
    simp [mul_comm]
  · filter_upwards [h2 (f * g) (P f * P g) (Q f * Q g)
      (by rw [map_mul]; exact mul_ne_zero (hQ f) (hQ g)) (by
        rw [map_mul, map_mul, ← hP, ← hP]
        ring)] with p h3
    rw [h3, Pi.mul_apply, div_mul_div_comm]
    simp [evalPolynomial]
  · filter_upwards [h2 (MvPolynomial.aeval ![(a : F), (b : F)] N) N 1 (by simp) (by simp)] with p h3
    rw [h3]
    simp [evalPolynomial]

/-- If the symbol of two functions is torsion, their regulator along the closed curves that avoid
some finite set is a root of unity of a fixed order. -/
theorem IsFunctionField.exists_loopSymbol_pow_eq_one (h : IsFunctionField x ℓ a b)
    (hab : IsOfFinAddOrder (KTwo.symbol a b)) (hx : RiemannSurface.MeromorphicOn x univ)
    (hℓ : RiemannSurface.MeromorphicOn ℓ univ) :
    ∃ N > 0, ∃ S : Set X, S.Finite ∧ ∀ γ : ℝ → X, IsClosedCurve γ → (∀ t, γ t ∉ S) →
      loopSymbol (x ∘ γ) (ℓ ∘ γ) ^ N = 1 := by
  obtain ⟨u, hu, hadd, hmul, hP⟩ := h.exists_functions hx hℓ
  let Γ := {γ : ℝ → X // IsClosedCurve γ}
  let 𝓕 : Filter Γ := ⨅ p : X, 𝓟 {γ | ∀ t, γ.1 t ≠ p}
  have h𝓕 : ∀ {Q : X → Prop}, (∀ᶠ p in cofinite, Q p) → ∀ᶠ γ in 𝓕, ∀ t, Q (γ.1 t) := fun hQ =>
    (hasBasis_iInf_principal_finite _).mem_iff.2 ⟨_, hQ, fun γ hγ t => by_contra fun h =>
      mem_iInter₂.1 hγ _ h t rfl⟩
  have h1 : u 1 =ᶠ[cofinite] 1 := by
    filter_upwards [hP 1] with p hp
    simpa [evalPolynomial] using hp
  have hloop : ∀ f : Fˣ, ∀ᶠ γ in 𝓕, IsLoop (u f ∘ γ.1) := fun f => by
    have h2 : ∀ᶠ p in cofinite, u f p ≠ 0 := by
      filter_upwards [hmul f (f⁻¹ : Fˣ), h1] with p h2 h3 h4
      rw [Units.mul_inv, h3, Pi.mul_apply, h4, zero_mul] at h2
      exact one_ne_zero h2
    filter_upwards [h𝓕 (eventually_isRegularAt (hu f) h2)] with γ hγ
    exact γ.2.isLoop hγ
  let s : Fˣ → Fˣ → Additive (𝓕.Germ ℂˣ) := fun f g => Additive.ofMul
    ((fun γ : Γ => Units.mk0 (loopSymbol (u f ∘ γ.1) (u g ∘ γ.1)) (loopSymbol_ne_zero _ _) :
      Γ → ℂˣ) : 𝓕.Germ ℂˣ)
  have hs₁ : ∀ f g k, s (f * g) k = s f k + s g k := fun f g k => by
    refine congrArg Additive.ofMul (Germ.coe_eq.2 ?_)
    filter_upwards [h𝓕 (hmul f g), hloop f, hloop g, hloop k] with γ h2 h3 h4 h5
    refine Units.ext (Eq.trans ?_ (loopSymbol_mul_left h3 h4 h5))
    exact congrArg (loopSymbol · _) (funext h2)
  have hs₂ : ∀ f g k, s f (g * k) = s f g + s f k := fun f g k => by
    refine congrArg Additive.ofMul (Germ.coe_eq.2 ?_)
    filter_upwards [h𝓕 (hmul g k), hloop f, hloop g, hloop k] with γ h2 h3 h4 h5
    refine Units.ext (Eq.trans ?_ (loopSymbol_mul_right h3 h4 h5))
    exact congrArg (loopSymbol _) (funext h2)
  have hs₃ : ∀ f g : Fˣ, (f + g : F) = 1 → s f g = 0 := fun f g hfg => by
    refine congrArg Additive.ofMul (Germ.coe_eq.2 ?_)
    filter_upwards [h𝓕 (hadd f g), h𝓕 h1, hloop f, hloop g] with γ h2 h3 h4 h5
    have h6 : u g ∘ γ.1 = fun t => 1 - (u f ∘ γ.1) t := funext fun t => by
      have h7 := h2 t
      rw [hfg] at h7
      exact eq_sub_of_add_eq' (h7.symm.trans (h3 t))
    rw [h6] at h5
    refine Units.ext (Eq.trans ?_ (loopSymbol_one_sub h4 h5))
    exact congrArg (loopSymbol _) h6
  have h2 := (KTwo.lift s hs₁ hs₂ hs₃).toAddMonoidHom.isOfFinAddOrder hab
  obtain ⟨N, hN, h3⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h2
  have h4 : ∀ᶠ γ in 𝓕, loopSymbol (u a ∘ γ.1) (u b ∘ γ.1) ^ N = 1 := by
    have h5 : (((fun γ : Γ => Units.mk0 (loopSymbol (u a ∘ γ.1) (u b ∘ γ.1))
        (loopSymbol_ne_zero _ _)) ^ N : Γ → ℂˣ) : 𝓕.Germ ℂˣ) = ((1 : Γ → ℂˣ) : 𝓕.Germ ℂˣ) :=
      Additive.ofMul.injective h3
    filter_upwards [Germ.coe_eq.1 h5] with γ h6
    exact congrArg Units.val h6
  obtain ⟨S, hS, h5⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 (h4.and ((h𝓕 (hP (.X 0))).and
    (h𝓕 (hP (.X 1)))))
  refine ⟨N, hN, S, hS, fun γ hγ hγS => ?_⟩
  obtain ⟨h6, h7, h8⟩ := h5 (a := ⟨γ, hγ⟩) (mem_iInter₂.2 fun p hp t ht =>
    hγS t (mem_of_eq_of_mem (x := γ t) ht hp))
  have h9 : u a ∘ γ = x ∘ γ := funext fun t => by simpa [evalPolynomial] using h7 t
  have h10 : u b ∘ γ = ℓ ∘ γ := funext fun t => by simpa [evalPolynomial] using h8 t
  rwa [h9, h10] at h6

end ComplementaryLemmas

end
