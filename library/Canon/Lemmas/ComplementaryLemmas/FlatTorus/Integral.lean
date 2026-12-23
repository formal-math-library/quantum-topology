import Canon.Lemmas.ComplementaryLemmas.FlatTorus.Basic
import Canon.Lemmas.ComplementaryLemmas.PathIntegral
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Abelian integrals of the first kind on a flat torus

An abelian integral of the first kind is a path integral whose local potentials are holomorphic.  On
the torus `ℂ / (ℤ + τ ℤ)` the integral of `dz` is one: it is the difference of the ends of a lift of
the path to the plane.  Every other one is a multiple of it.

## Main results

* `ComplementaryLemmas.FlatTorus.integral_eq`: the integral of `dz` is the difference of the ends of a
  lift.
* `ComplementaryLemmas.FlatTorus.isFirstKind_integral`: it is an integral of the first kind.
* `ComplementaryLemmas.FlatTorus.integral_fstCircle`, `ComplementaryLemmas.FlatTorus.integral_sndCircle`: its
  periods are `1` and `τ`.
* `ComplementaryLemmas.FlatTorus.eq_mul_integral`: every integral of the first kind is a multiple of it.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas

namespace FlatTorus

open EuclideanHalfSpace BorderedRiemannSurface BorderedRiemannSurface.HalfCylinder

variable {τ : UpperHalfPlane}

/-- Every path on the torus lifts to the plane, from each point over its start. -/
theorem exists_lift {p q : FlatTorus τ} (γ : Path p q) {z : ℂ} (hz : mk τ z = p) :
    ∃ (w : ℂ) (δ : Path z w), ∀ t, mk τ (δ t) = γ t := by
  have hc := AddCircle.isCoveringMap_coe (1 : ℝ)
  let γ₁ : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => (γ t).1, continuous_fst.comp γ.continuous⟩
  let γ₂ : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun t => (γ t).2, continuous_snd.comp γ.continuous⟩
  have h₁ : γ₁ 0 = ((liftFst τ z : ℝ) : AddCircle (1 : ℝ)) := by
    show (γ 0).1 = (mk τ z).1
    rw [γ.source, hz]
  have h₂ : γ₂ 0 = ((liftSnd τ z : ℝ) : AddCircle (1 : ℝ)) := by
    show (γ 0).2 = (mk τ z).2
    rw [γ.source, hz]
  let L₁ := hc.liftPath γ₁ _ h₁
  let L₂ := hc.liftPath γ₂ _ h₂
  refine ⟨L₁ 1 + τ * L₂ 1, ⟨⟨fun t => L₁ t + τ * L₂ t, ?_⟩, ?_, rfl⟩, fun t => ?_⟩
  · exact (Complex.continuous_ofReal.comp L₁.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp L₂.continuous))
  · show (L₁ 0 : ℂ) + τ * L₂ 0 = z
    rw [show L₁ 0 = liftFst τ z from hc.liftPath_zero .., show L₂ 0 = liftSnd τ z from
      hc.liftPath_zero .., liftFst_add_mul_liftSnd]
  · exact (mk_coord τ _ _).trans (Prod.ext (congrFun (hc.liftPath_lifts γ₁ _ h₁) t)
      (congrFun (hc.liftPath_lifts γ₂ _ h₂) t))

/-- Two real functions on the unit interval with the same angles differ by a constant. -/
theorem sub_eq_sub_of_coe_eq {f g : unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, (f t : AddCircle (1 : ℝ)) = g t) : f 1 - f 0 = g 1 - g 0 := by
  have key : f = fun t => g t + (f 0 - g 0) := by
    refine (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hf (hg.add continuous_const)
      (funext fun t => ?_) 0 (by ring)
    simp [h]
  have h1 : f 1 = g 1 + (f 0 - g 0) := congrFun key 1
  linarith

/-- The difference of the ends does not depend on the lift. -/
theorem sub_eq_sub_of_mk_eq {z w z' w' : ℂ} (δ : Path z w) (δ' : Path z' w')
    (h : ∀ t, mk τ (δ t) = mk τ (δ' t)) : w - z = w' - z' := by
  have h₁ := sub_eq_sub_of_coe_eq ((continuous_liftFst τ).comp δ.continuous)
    ((continuous_liftFst τ).comp δ'.continuous) fun t => congrArg Prod.fst (h t)
  have h₂ := sub_eq_sub_of_coe_eq ((continuous_liftSnd τ).comp δ.continuous)
    ((continuous_liftSnd τ).comp δ'.continuous) fun t => congrArg Prod.snd (h t)
  simp only [Function.comp_apply, Path.source, Path.target] at h₁ h₂
  rw [← liftFst_add_mul_liftSnd τ w, ← liftFst_add_mul_liftSnd τ z, ← liftFst_add_mul_liftSnd τ w',
    ← liftFst_add_mul_liftSnd τ z']
  have h₁' : (liftFst τ w : ℂ) - liftFst τ z = liftFst τ w' - liftFst τ z' := by exact_mod_cast h₁
  have h₂' : (liftSnd τ w : ℂ) - liftSnd τ z = liftSnd τ w' - liftSnd τ z' := by exact_mod_cast h₂
  linear_combination h₁' + τ * h₂'

/-- The integral of `dz` along a path on the torus: the difference of the ends of a lift to the
plane. -/
def integral (p q : FlatTorus τ) (γ : Path p q) : ℂ :=
  (exists_lift γ (mk_surjective τ p).choose_spec).choose - (mk_surjective τ p).choose

/-- The integral of `dz` is the difference of the ends of any lift. -/
theorem integral_eq {p q : FlatTorus τ} (γ : Path p q) {z w : ℂ} (δ : Path z w)
    (h : ∀ t, mk τ (δ t) = γ t) : integral p q γ = w - z := by
  obtain ⟨δ', h'⟩ := (exists_lift γ (mk_surjective τ p).choose_spec).choose_spec
  exact sub_eq_sub_of_mk_eq δ' δ fun t => (h' t).trans (h t).symm

/-- A function of paths is an abelian integral of the first kind: a path integral whose local
potentials are holomorphic in the charts. -/
structure IsFirstKind (I : ∀ p q : FlatTorus τ, Path p q → ℂ) : Prop where
  trans : ∀ {p q r : FlatTorus τ} (γ : Path p q) (δ : Path q r),
    I p r (γ.trans δ) = I p q γ + I q r δ
  exists_potential : ∀ p : FlatTorus τ, ∃ U : Set (FlatTorus τ), IsOpen U ∧ p ∈ U ∧
    ∃ F : FlatTorus τ → ℂ, (∀ e ∈ atlas (EuclideanHalfSpace 2) (FlatTorus τ), DifferentiableOn ℂ
      (F ∘ e.symm ∘ ofComplex) {w | 0 < w.im ∧ ofComplex w ∈ e.target ∩ e.symm ⁻¹' U}) ∧
      ∀ (q r : FlatTorus τ) (γ : Path q r), (∀ t, γ t ∈ U) → I q r γ = F r - F q

/-- An integral of the first kind is a path integral. -/
theorem IsFirstKind.isPathIntegral {I : ∀ p q : FlatTorus τ, Path p q → ℂ} (hI : IsFirstKind I) :
    IsPathIntegral I where
  trans := hI.trans
  exists_potential p := by
    obtain ⟨U, hU, hp, F, -, h⟩ := hI.exists_potential p
    exact ⟨U, hU.mem_nhds hp, F, h⟩

/-- The multiples of an integral of the first kind are of the first kind. -/
theorem IsFirstKind.const_mul {I : ∀ p q : FlatTorus τ, Path p q → ℂ} (hI : IsFirstKind I)
    (c : ℂ) : IsFirstKind fun p q γ => c * I p q γ where
  trans γ δ := by rw [hI.trans, mul_add]
  exists_potential p := by
    obtain ⟨U, hU, hp, F, hF, h⟩ := hI.exists_potential p
    exact ⟨U, hU, hp, fun q => c * F q, fun e he => (hF e he).const_mul c,
      fun q r γ hγ => by rw [h q r γ hγ, mul_sub]⟩

/-- The complex coordinate of a chart. -/
theorem toComplex_chart (a b : ℝ) (p : FlatTorus τ) :
    toComplex (chart τ a b p) =
      rep a p.1 + τ * rep b p.2 + (1 - τ.im * b : ℝ) * Complex.I := by
  show toComplex ⟨ofCoord τ b (rep a p.1) (rep b p.2), _⟩ = _
  apply Complex.ext
  · simp [toComplex, ofCoord]
  · simp [toComplex, ofCoord]
    ring

/-- The complex coordinate of the half-plane is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  have h : toComplex = fun v => ((v.val 1 : ℝ) : ℂ) + (v.val 0 : ℝ) * Complex.I :=
    funext fun v => Complex.ext (by simp [toComplex]) (by simp [toComplex])
  rw [h]
  have hc (i : Fin 2) : Continuous fun v : EuclideanHalfSpace 2 => v.val i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp (hc 1)).add
    ((Complex.continuous_ofReal.comp (hc 0)).mul continuous_const)

/-- The integral of `dz` is an integral of the first kind. -/
theorem isFirstKind_integral : IsFirstKind (integral (τ := τ)) where
  trans {p q r} γ δ := by
    obtain ⟨z, hz⟩ := mk_surjective τ p
    obtain ⟨w, γ', hγ⟩ := exists_lift γ hz
    obtain ⟨v, δ', hδ⟩ := exists_lift δ (z := w) (by simpa using hγ 1)
    rw [integral_eq γ γ' hγ, integral_eq δ δ' hδ, integral_eq (γ.trans δ) (γ'.trans δ')]
    · ring
    · intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hγ _
      · exact hδ _
  exists_potential p := by
    set e := chartAt (EuclideanHalfSpace 2) p with he
    refine ⟨e.source, e.open_source, mem_chart_source _ _, toComplex ∘ e, fun e' he' => ?_,
      fun q r γ hγ => ?_⟩
    · exact BorderedRiemannSurface.isHolomorphicInside e' he' e (chart_mem_atlas _ _)
    · obtain ⟨⟨a, b⟩, hab⟩ : e ∈ atlas (EuclideanHalfSpace 2) (FlatTorus τ) := chart_mem_atlas _ _
      have hcont : Continuous fun t => toComplex (e (γ t)) :=
        continuous_toComplex.comp (e.continuousOn.comp_continuous γ.continuous hγ)
      let δ : Path (toComplex (e q) - (1 - τ.im * b : ℝ) * Complex.I)
          (toComplex (e r) - (1 - τ.im * b : ℝ) * Complex.I) :=
        ⟨⟨fun t => toComplex (e (γ t)) - (1 - τ.im * b : ℝ) * Complex.I,
          hcont.sub continuous_const⟩, by simp, by simp⟩
      rw [integral_eq γ δ]
      · simp
      · intro t
        show mk τ (toComplex (e (γ t)) - (1 - τ.im * b : ℝ) * Complex.I) = γ t
        rw [← hab]
        simp only [toComplex_chart, add_sub_cancel_right]
        exact (mk_coord τ _ _).trans (Prod.ext (coe_rep a (γ t).1) (coe_rep b (γ t).2))

/-- Translation by a period does not change the image in the torus. -/
theorem mk_add_sub {z w : ℂ} (h : mk τ z = mk τ w) (u : ℂ) : mk τ (u + (w - z)) = mk τ u := by
  have h₁ : ((liftFst τ z : ℝ) : AddCircle (1 : ℝ)) = (liftFst τ w : ℝ) := congrArg Prod.fst h
  have h₂ : ((liftSnd τ z : ℝ) : AddCircle (1 : ℝ)) = (liftSnd τ w : ℝ) := congrArg Prod.snd h
  have e₁ : liftFst τ (u + (w - z)) = liftFst τ u + (liftFst τ w - liftFst τ z) := by
    simp only [liftFst, liftSnd, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    ring
  have e₂ : liftSnd τ (u + (w - z)) = liftSnd τ u + (liftSnd τ w - liftSnd τ z) := by
    simp only [liftSnd, Complex.add_im, Complex.sub_im]
    ring
  refine Prod.ext ?_ ?_
  · show ((liftFst τ (u + (w - z)) : ℝ) : AddCircle (1 : ℝ)) = (liftFst τ u : ℝ)
    rw [e₁, AddCircle.coe_add, AddCircle.coe_sub, h₁, sub_self, add_zero]
  · show ((liftSnd τ (u + (w - z)) : ℝ) : AddCircle (1 : ℝ)) = (liftSnd τ u : ℝ)
    rw [e₂, AddCircle.coe_add, AddCircle.coe_sub, h₂, sub_self, add_zero]

/-- An integral of the first kind is a multiple of the integral of `dz`. -/
theorem exists_eq_mul_integral {I : ∀ p q : FlatTorus τ, Path p q → ℂ} (hI : IsFirstKind I) :
    ∃ c : ℂ, ∀ (p q : FlatTorus τ) (γ : Path p q), I p q γ = c * integral p q γ := by
  let J (z w : ℂ) (δ : Path z w) : ℂ := I _ _ (δ.map (continuous_mk τ))
  have hJ : IsPathIntegral J := {
    trans := fun γ δ => by
      simp only [J, Path.map_trans, hI.trans]
    exists_potential := fun z => by
      obtain ⟨U, hU, hp, F, -, h⟩ := hI.exists_potential (mk τ z)
      exact ⟨mk τ ⁻¹' U, (continuous_mk τ).continuousAt (hU.mem_nhds hp), F ∘ mk τ,
        fun y w δ hδ => h _ _ _ hδ⟩ }
  let G (z : ℂ) : ℂ := J 0 z (Path.segment 0 z)
  have hG {z w : ℂ} (δ : Path z w) : J z w δ = G w - G z := by
    have h := hJ.eq_of_homotopic
      (SimplyConnectedSpace.paths_homotopic ((Path.segment 0 z).trans δ) (Path.segment 0 w))
    rw [hJ.trans] at h
    exact eq_sub_of_add_eq' h
  -- the primitive `G` changes by a constant under translation by a period
  have hper {z w : ℂ} (h : mk τ z = mk τ w) (u : ℂ) : G (u + (w - z)) = G u + G (w - z) := by
    have h' : J _ _ ((Path.segment 0 u).map (continuous_add_const (w - z))) = G u := by
      refine IsPathIntegral.congr I _ _ fun t => ?_
      exact mk_add_sub h _
    rw [hG, zero_add] at h'
    exact eq_add_of_sub_eq h'
  have hd : Differentiable ℂ G := fun z => by
    obtain ⟨U, hU, hp, F, hF, h⟩ := hI.exists_potential (mk τ z)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage (continuous_mk τ)) z hp
    refine ((differentiableAt_comp_mk τ hU hF hp).add_const (G z - F (mk τ z))
      ).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z hr] with u hu
    have h' : J z u (Path.segment z u) = F (mk τ u) - F (mk τ z) := by
      refine h _ _ _ fun t => hrU ?_
      exact (convex_ball z r).lineMap_mem (Metric.mem_ball_self hr) hu t.2
    rw [hG] at h'
    simp only [Function.comp_apply]
    linear_combination h'
  have hd' : ∀ z w, deriv G z = deriv G w := by
    refine hd.deriv.apply_eq_apply_of_bounded
      (isBounded_range τ hd.deriv.continuous fun z w h => ?_)
    have h' := deriv_comp_add_const G (w - z) z
    rw [funext (hper h), deriv_add_const, add_sub_cancel] at h'
    exact h'
  have hlin (z : ℂ) : G z = deriv G 0 * z := by
    have h0 : G 0 = 0 := (hG (Path.segment 0 0)).trans (sub_self _)
    have := is_const_of_deriv_eq_zero (f := fun z => G z - deriv G 0 * z)
      (hd.sub (differentiable_id.const_mul _)) (fun z => ?_) z 0
    · simpa [h0, sub_eq_zero] using this
    · rw [((hd z).hasDerivAt.fun_sub ((hasDerivAt_id' z).const_mul (deriv G 0))).deriv, mul_one,
        hd' z 0, sub_self]
  refine ⟨deriv G 0, fun p q γ => ?_⟩
  obtain ⟨z, hz⟩ := mk_surjective τ p
  obtain ⟨w, δ, hδ⟩ := exists_lift γ hz
  rw [integral_eq γ δ hδ, ← IsPathIntegral.congr I (δ.map (continuous_mk τ)) γ hδ]
  show J z w δ = _
  rw [hG, hlin, hlin z]
  ring

/-- The circle on which the second angle is `0`, from the segment from `0` to `1`. -/
def fstCircle (τ : UpperHalfPlane) : Path (mk τ 0) (mk τ 0) :=
  ((Path.segment 0 1).map (continuous_mk τ)).cast rfl (by simpa using (mk_add τ 0 1 0).symm)

/-- The circle on which the first angle is `0`, from the segment from `0` to `τ`. -/
def sndCircle (τ : UpperHalfPlane) : Path (mk τ 0) (mk τ 0) :=
  ((Path.segment 0 (τ : ℂ)).map (continuous_mk τ)).cast rfl (by simpa using (mk_add τ 0 0 1).symm)

/-- The first circle is run once by its angle. -/
theorem fstCircle_apply (t : unitInterval) :
    fstCircle τ t = (((t : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := by
  have h := mk_coord τ t 0
  simpa [fstCircle, AffineMap.lineMap_apply] using h

/-- The second circle is run once by its angle. -/
theorem sndCircle_apply (t : unitInterval) :
    sndCircle τ t = ((0 : AddCircle (1 : ℝ)), ((t : ℝ) : AddCircle (1 : ℝ))) := by
  have h := mk_coord τ 0 t
  simpa [sndCircle, AffineMap.lineMap_apply, mul_comm] using h

/-- The period of `dz` along the first circle is `1`. -/
theorem integral_fstCircle : integral _ _ (fstCircle τ) = 1 :=
  (integral_eq (fstCircle τ) (Path.segment 0 1) fun _ => rfl).trans (sub_zero 1)

/-- The period of `dz` along the second circle is `τ`. -/
theorem integral_sndCircle : integral _ _ (sndCircle τ) = τ :=
  (integral_eq (sndCircle τ) (Path.segment 0 (τ : ℂ)) fun _ => rfl).trans (sub_zero _)

/-- Every integral of the first kind is the multiple of the integral of `dz` by its period along the
first circle. -/
theorem eq_mul_integral {I : ∀ p q : FlatTorus τ, Path p q → ℂ} (hI : IsFirstKind I)
    {p q : FlatTorus τ} (γ : Path p q) : I p q γ = I _ _ (fstCircle τ) * integral p q γ := by
  obtain ⟨c, hc⟩ := exists_eq_mul_integral hI
  rw [hc, hc, integral_fstCircle, mul_one]

end FlatTorus

end ComplementaryLemmas
