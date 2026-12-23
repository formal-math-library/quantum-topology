/-
The derivative of a level equation tends at an end to that of the neck at zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Neck
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Pregluing

/-!
# The derivative of a level at an end

A level that at an end is a local equation `E` of the neck at the section `c`, for readings and
for insertions, has there the derivative of `E` at `c`.  By locality `c` may be replaced by its
cut-off far out, which tends to zero.  So the derivative of the level tends at the end to the
derivative of `E` at zero, with no bound on `c` or its first derivatives.

## Main definitions

* `BorderedFloer.Strips.Gluing.IsEndInsertion`: a level changes by the equation of the neck under
  an insertion.

## Main results

* `BorderedFloer.Strips.Gluing.isEndLimit_of_equation`: the limit of the derivative.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {W V X Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V} {U : Ideal A}

/-- An insertion at the end changes the equation `N` of the level by the insertion of the change
of the equation `E` of the neck at `c`. -/
def IsEndInsertion (e : End ρ U X) (f : End σ U Z) (E : W → V) (D : Set W) (O : Set X)
    (N : X → Z) (c : W) : Prop :=
  ∀ a ∈ U, ∀ w, c + ρ a w ∈ D → e.inn (ρ a w) ∈ O →
    N (e.inn (ρ a w)) = N 0 + f.inn (E (c + ρ a w) - E c)

variable {e : End ρ U X} {f : End σ U Z} {E : W → V} {D : Set W} {O : Set X} {N : X → Z} {c : W}
  {d : X →L[ℝ] Z} {DE : W → W →L[ℝ] V}

/-- The derivative read at the end is that of the neck at `c`. -/
theorem cut_out_deriv (hN : IsLevelEquation e f E D O N c) (hO : O ∈ 𝓝 0) (hc : D ∈ 𝓝 c)
    (hd : HasFDerivAt N d 0) (hE : HasFDerivAt E (DE c) c) {a : A} (ha : a ∈ U) (x : X) :
    σ a (f.out (d x)) = σ a (DE c (e.out x)) := by
  have h₁ := ((σ a).comp f.out).hasFDerivAt.comp (0 : X) hd
  have h₂ : HasFDerivAt (fun x => σ a (E (c + e.out x))) ((σ a).comp ((DE c).comp e.out)) 0 := by
    have hce : HasFDerivAt (fun x => c + e.out x) e.out (0 : X) := e.out.hasFDerivAt.const_add c
    exact (σ a).hasFDerivAt.comp (0 : X) (HasFDerivAt.comp (g := E) (0 : X) (by simpa using hE) hce)
  have hev : (fun x => σ a (f.out (N x))) =ᶠ[𝓝 0] fun x => σ a (E (c + e.out x)) := by
    have hcont : Tendsto (fun x => c + e.out x) (𝓝 (0 : X)) (𝓝 c) :=
      (continuous_const.add e.out.continuous).tendsto' _ _ (by simp)
    filter_upwards [hO, hcont.eventually hc] with x hx hx' using hN a ha x hx hx'
  exact congrArg (fun L : X →L[ℝ] V => L x) ((h₁.congr_of_eventuallyEq hev.symm).unique h₂)

/-- The derivative on insertions is that of the neck at `c`. -/
theorem deriv_inn (hins : IsEndInsertion e f E D O N c) (hO : O ∈ 𝓝 0) (hc : D ∈ 𝓝 c)
    (hd : HasFDerivAt N d 0) (hE : HasFDerivAt E (DE c) c) {a : A} (ha : a ∈ U) (w : W) :
    d (e.inn (ρ a w)) = f.inn (DE c (ρ a w)) := by
  have h₁ : HasFDerivAt (fun w => N (e.inn (ρ a w))) (d.comp (e.inn.comp (ρ a))) 0 :=
    HasFDerivAt.comp (g := N) (0 : W) (by simpa using hd) (e.inn.comp (ρ a)).hasFDerivAt
  have h₂ : HasFDerivAt (fun w => N 0 + f.inn (E (c + ρ a w) - E c))
      (f.inn.comp ((DE c).comp (ρ a))) 0 := by
    have hca : HasFDerivAt (fun w => c + ρ a w) (ρ a) (0 : W) := (ρ a).hasFDerivAt.const_add c
    exact (f.inn.hasFDerivAt.comp (0 : W)
      ((HasFDerivAt.comp (g := E) (0 : W) (by simpa using hE) hca).sub_const (E c))).const_add _
  have hev : (fun w => N (e.inn (ρ a w))) =ᶠ[𝓝 0]
      fun w => N 0 + f.inn (E (c + ρ a w) - E c) := by
    have hcont : Tendsto (fun w => c + ρ a w) (𝓝 (0 : W)) (𝓝 c) :=
      (continuous_const.add (ρ a).continuous).tendsto' _ _ (by simp)
    have hcont' : Tendsto (fun w => e.inn (ρ a w)) (𝓝 (0 : W)) (𝓝 0) :=
      (e.inn.continuous.comp (ρ a).continuous).tendsto' _ _ (by simp)
    filter_upwards [hcont.eventually hc, hcont'.eventually hO] with w hw hw'
      using hins a ha w hw hw'
  exact congrArg (fun L : W →L[ℝ] Z => L w) ((h₁.congr_of_eventuallyEq hev.symm).unique h₂)

/-- The derivatives of a local equation at two sections with one product with `a` have one
product with `a`. -/
theorem IsLocalEquation.cut_deriv_congr (h : IsLocalEquation ρ σ E D) {w w' : W} (hw : D ∈ 𝓝 w)
    (hw' : D ∈ 𝓝 w') (hE : HasFDerivAt E (DE w) w) (hE' : HasFDerivAt E (DE w') w') {a : A}
    (ha : ρ a w = ρ a w') (v : W) : σ a (DE w v) = σ a (DE w' v) := by
  have hs : ∀ {u : W}, HasFDerivAt E (DE u) u →
      HasFDerivAt (fun v => σ a (E (u + v))) ((σ a).comp (DE u)) 0 := fun {u} hu =>
    (σ a).hasFDerivAt.comp (0 : W) (HasFDerivAt.comp (g := E) (0 : W) (by simpa using hu)
      ((hasFDerivAt_id (0 : W)).const_add u))
  have hev : (fun v => σ a (E (w + v))) =ᶠ[𝓝 0] fun v => σ a (E (w' + v)) := by
    have h₁ : Tendsto (fun v : W => w + v) (𝓝 0) (𝓝 w) :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)
    have h₂ : Tendsto (fun v : W => w' + v) (𝓝 0) (𝓝 w') :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_zero w')
    filter_upwards [h₁.eventually hw, h₂.eventually hw'] with v hv hv'
    exact h a _ hv _ hv' (by rw [map_add, map_add, ha])
  exact congrArg (fun L : W →L[ℝ] V => L v) 
    (((hs hE).congr_of_eventuallyEq hev.symm).unique (hs hE'))

/-- A local derivative at a section carries a product with `a` to a product with `b`, if `b` is
one where `a` lives. -/
theorem IsLocalEquation.cut_deriv_self (h : IsLocalEquation ρ σ E D) {w : W} (hw : D ∈ 𝓝 w)
    (hE : HasFDerivAt E (DE w) w) {a b : A} (hab : a * b = a) (v : W) :
    σ b (DE w (ρ a v)) = DE w (ρ a v) := by
  have hzero : σ (1 - b) (DE w (ρ a v)) = 0 := by
    have hs : HasFDerivAt (fun v => σ (1 - b) (E (w + ρ a v)))
        ((σ (1 - b)).comp ((DE w).comp (ρ a))) 0 :=
      (σ (1 - b)).hasFDerivAt.comp (0 : W) (HasFDerivAt.comp (g := E) (0 : W) (by simpa using hE)
        ((ρ a).hasFDerivAt.const_add w))
    have hev : (fun v => σ (1 - b) (E (w + ρ a v))) =ᶠ[𝓝 0] fun _ => σ (1 - b) (E w) := by
      have h₁ : Tendsto (fun v : W => w + ρ a v) (𝓝 0) (𝓝 w) :=
        (continuous_const.add (ρ a).continuous).tendsto' _ _ (by simp)
      filter_upwards [h₁.eventually hw] with v hv
      refine h _ _ hv _ (mem_of_mem_nhds hw) ?_
      rw [map_add, ← mul_apply_eq_comp, ← map_mul,
        show (1 - b) * a = 0 by linear_combination -hab, map_zero, zero_apply, add_zero]
    exact congrArg (fun L : W →L[ℝ] V => L v)
      ((hs.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ _))
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
  exact hzero.symm

variable {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {σ : slowFunctions →ₐ[ℝ] V →L[ℝ] V}
  {S : ℝ → W ≃ₗᵢ[ℝ] W} {Sv : ℝ → V ≃ₗᵢ[ℝ] V}

/-- **The limit of the derivative.**  If the cut-offs `χ r` of the centre tend to zero, where the
derivative `DE` of the equation of the neck is continuous and commutes with cut-offs of small
slope up to a multiple of the slope, the derivative of the level tends to `DE 0` at the end. -/
theorem isEndLimit_of_equation (hρ : IsNeck ρ S) (hσ : IsNeck σ Sv) {far : ℝ → Set ℝ}
    (hfar : Antitone far) {r₀ : ℝ} {e : End ρ (supportedIn (far r₀)) X}
    {f : End σ (supportedIn (far r₀)) Z} (hN : IsLevelEquation e f E D O N c)
    (hins : IsEndInsertion e f E D O N c) (hloc : IsLocalEquation ρ σ E D) (hO : O ∈ 𝓝 0)
    (hD : IsOpen D) (hD0 : (0 : W) ∈ D) (hc : c ∈ D) (hd : HasFDerivAt N d 0)
    (hE : ∀ w ∈ D, HasFDerivAt E (DE w) w) (hcont : ContinuousAt DE 0) {C : ℝ}
    (hcomm : ∀ (a : slowFunctions) (η : ℝ), (∀ t, |deriv (a : ℝ → ℝ) t| ≤ η) → ∀ w,
      ‖DE 0 (ρ a w) - σ a (DE 0 w)‖ ≤ C * η * ‖w‖)
    {χ : ℝ → slowFunctions} (hχ : ∀ r, ∀ a ∈ supportedIn (far r), a * χ r = a)
    (hχ' : ∀ r, χ r * χ (r - 1) = χ r) (htail : Tendsto (fun r => ρ (χ r) c) atTop (𝓝 0)) :
    IsEndLimit e f (DE 0) d far := by
  intro ε hε
  set k := ‖e.out‖ + ‖f.inn‖ + 1 with hk
  have hk₀ : 0 < k := by positivity
  set δ := ε / (16 * k) with hδ
  have hsmall : ∀ᶠ r in atTop, ρ (χ r) c ∈ D ∧ ‖DE (ρ (χ r) c) - DE 0‖ ≤ δ := by
    refine (htail.eventually (hD.mem_nhds hD0)).and ?_
    have h := ((hcont.sub continuousAt_const).norm.tendsto.comp htail).eventually
      (ge_mem_nhds (show ‖DE 0 - DE 0‖ < δ by rw [sub_self, norm_zero]; positivity))
    exact h
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 hsmall
  refine ⟨max r₀ (r₁ + 1), min 1 (ε / (4 * k * (|C| + 1))), lt_min one_pos (by positivity),
    fun a ha ha₁ ha' => ?_⟩
  set r := max r₀ (r₁ + 1) with hr
  have haU : a ∈ supportedIn (far r₀) := fun t ht => ha t fun h => ht (hfar (le_max_left _ _) h)
  obtain ⟨hw'D, hw'⟩ := hr₁ (r - 1) (by linarith [le_max_right r₀ (r₁ + 1)])
  set w' := ρ (χ (r - 1)) c with hw'def
  have haχ : a * χ (r - 1) = a := by
    calc a * χ (r - 1) = a * χ r * χ (r - 1) := by rw [hχ r a ha]
      _ = a := by rw [mul_assoc, hχ', hχ r a ha]
  have hn₁ : ‖σ a‖ ≤ 2 := (hσ.norm_cut_le a 1 ha₁ fun t => (ha' t).trans (min_le_left _ _)).trans
    (by norm_num)
  have hn₂ : ‖ρ a‖ ≤ 2 := (hρ.norm_cut_le a 1 ha₁ fun t => (ha' t).trans (min_le_left _ _)).trans
    (by norm_num)
  have key := isEndOperator_of_local (e := e) (f := f) (d := d) (s := {a}) (c := k)
    (T := DE 0) (T' := DE w') (ε₁ := 2 * δ) (ε₂ := 4 * δ + |C| * (ε / (4 * k * (|C| + 1))))
    (by linarith [norm_nonneg f.inn]) (by linarith [norm_nonneg e.out]) (by positivity)
    (by positivity)
    (fun b hb x => by
      rw [mem_singleton_iff.1 hb, cut_out_deriv hN hO (hD.mem_nhds hc) hd (hE c hc) haU x]
      refine hloc.cut_deriv_congr (hD.mem_nhds hc) (hD.mem_nhds hw'D) (hE c hc) (hE w' hw'D) ?_ _
      rw [hw'def, ← mul_apply_eq_comp, ← map_mul, haχ])
    (fun b hb w => by
      rw [mem_singleton_iff.1 hb, deriv_inn hins hO (hD.mem_nhds hc) hd (hE c hc) haU w,
        ← hloc.cut_deriv_self (hD.mem_nhds hc) (hE c hc) (hχ r a ha) w,
        ← hloc.cut_deriv_self (hD.mem_nhds hw'D) (hE w' hw'D) (hχ r a ha) w]
      refine congrArg f.inn (hloc.cut_deriv_congr (hD.mem_nhds hc) (hD.mem_nhds hw'D) (hE c hc)
        (hE w' hw'D) ?_ _)
      rw [hw'def, ← mul_apply_eq_comp, ← map_mul, hχ' r])
    (fun b hb w => by
      rw [mem_singleton_iff.1 hb, ← map_sub, ← sub_apply, mul_assoc]
      exact ContinuousLinearMap.le_of_opNorm_le_of_le _ hn₁
        (ContinuousLinearMap.le_of_opNorm_le _ hw' w))
    (fun b hb w => by
      rw [mem_singleton_iff.1 hb,
        show DE w' (ρ a w) - σ a (DE w' w) = (DE w' - DE 0) (ρ a w) +
          (DE 0 (ρ a w) - σ a (DE 0 w)) + σ a ((DE 0 - DE w') w) by
        simp only [sub_apply, map_sub]; abel]
      refine norm_add₃_le.trans ?_
      have h₁ : ‖(DE w' - DE 0) (ρ a w)‖ ≤ δ * (2 * ‖w‖) :=
        ContinuousLinearMap.le_of_opNorm_le_of_le _ hw'
          (ContinuousLinearMap.le_of_opNorm_le _ hn₂ w)
      have h₂ : ‖σ a ((DE 0 - DE w') w)‖ ≤ 2 * (δ * ‖w‖) :=
        ContinuousLinearMap.le_of_opNorm_le_of_le _ hn₁
          (ContinuousLinearMap.le_of_opNorm_le _ (by rwa [norm_sub_rev]) w)
      have h₃ := (hcomm a _ (fun t => (ha' t).trans (min_le_right _ _)) w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (norm_nonneg w))
      linarith)
  have hle : k * (2 * δ + (4 * δ + |C| * (ε / (4 * k * (|C| + 1))))) ≤ ε := by
    rw [show k * (2 * δ + (4 * δ + |C| * (ε / (4 * k * (|C| + 1))))) =
      ε * (3 / 8) + ε / 4 * (|C| / (|C| + 1)) by rw [hδ]; field_simp; ring]
    nlinarith [(div_le_one (by positivity : (0 : ℝ) < |C| + 1)).2 (by linarith : |C| ≤ |C| + 1)]
  exact ⟨fun b hb x => (key.norm_out_sub_le b hb x).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg x)),
    fun b hb w => (key.norm_inn_sub_le b hb w).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg w))⟩

end BorderedFloer.Strips.Gluing
