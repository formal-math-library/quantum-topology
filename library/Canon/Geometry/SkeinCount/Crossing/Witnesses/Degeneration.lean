/-
Standard degenerations on either side of a wall.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.Walls.Family
import Canon.Lemmas.SkeinCount.Walls.Sides
import Canon.Lemmas.SkeinCount.Walls.Radius

/-!
# Standard degenerations at a wall

Let there be a curve for each time and, on one side of the time zero, a second one.  Where their
pieces in a chart are branches and smoothings, the curve at the time zero is a standard
degeneration.

## Main definition and results

* `AdditionalLemmas.Wall.weight`: the weights, one and a sign.
* `AdditionalLemmas.Wall.isRadiusChange_sqrt`, `AdditionalLemmas.Wall.isRadiusChange_expNegInvGlue`: the
  square root and the function `e^{-1/x}` are changes of radius.
* `AdditionalLemmas.Wall.isStandardDegeneration_of_radius`: the standard degeneration, for any change of
  radius.
* `AdditionalLemmas.Wall.isStandardDegeneration`: the same for the radius `e^{-1/x}`.
-/

open Set SkeinsOnBranes SkeinsOnBranes.Wall
open scoped Manifold ContDiff

namespace AdditionalLemmas.Wall

/-- The weights of the two families of curves: one for the first, the sign `e` for the second. -/
def weight (e : ℤˣ) (_ : ℝ) (c : ℝ ⊕ Ici (0 : ℝ)) : ℤ :=
  c.elim (fun _ => 1) fun _ => e

/-- If the second family is there after the time zero, then all weights are one. -/
theorem weight_one : weight 1 = fun _ _ => 1 :=
  funext fun _ => funext fun c => by cases c <;> rfl

/-- The radii after zero are positive. -/
theorem pos_of_isRadiusChange {r : ℝ → ℝ} (hr : IsRadiusChange r) {s : ℝ} (hs : 0 < s) : 0 < r s :=
  hr.2.2 ▸ hr.2.1 self_mem_Ici hs.le hs

/-- A change of time, run forwards or backwards. -/
theorem isTimeChange_smul {g : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hg : IsTimeChange g T t₀) (e : ℤˣ) :
    IsTimeChange (fun t => e • g t) T t₀ := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using hg
  · obtain ⟨hT, ht, hc, hm, h0, hd⟩ := hg
    simp only [Units.neg_smul, one_smul]
    exact ⟨hT, ht, hc.neg, hm.symm.imp StrictAntiOn.neg StrictMonoOn.neg, neg_eq_zero.2 h0,
      by rwa [deriv.fun_neg, neg_ne_zero]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {s t₀ : ℝ} {γ : ℝ → ℝ} {T : Set ℝ}

/-- A chart of a standing brane is a moving chart. -/
theorem isMovingChart {σ : ℝ → SymplecticForm 𝓘(ℝ, E) E} {B : RadialBraneFamily σ IM M} {U : Set E}
    {Φ : E → Fin 3 → ℂ} (hT : IsOpen T) (hch : B.IsAdaptedChart s U Φ) :
    IsMovingChart B.toBraneFamily (fun _ : ℝ => s) γ T (fun _ => U) fun _ => Φ :=
  ⟨fun _ _ => hch, continuousOn_standing hT hch.1 hch.2.2.1⟩

/-- **The square root is a change of radius.**  This is about the radius of holomorphic curves which
are glued at a node. -/
theorem isRadiusChange_sqrt : IsRadiusChange Real.sqrt :=
  ⟨Real.continuous_sqrt.continuousOn, Real.strictMonoOn_sqrt, Real.sqrt_zero⟩

/-- **The function `e^{-1/x}`, continued by zero, is a change of radius.** -/
theorem isRadiusChange_expNegInvGlue : IsRadiusChange expNegInvGlue :=
  expNegInvGlue_grows

/-- Where a path passes the wall with a speed, the curve at the time zero and the first one of the
second family are a standard degeneration, for any change of radius.  The second family is there
after the time zero or before it, with the weight `1` or `-1`. -/
theorem isStandardDegeneration_of_radius {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {B : RadialBraneFamily σ IM M} (e : ℤˣ) {curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap E X}
    {node : Sym2 (curve (Sum.inl 0)).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ} {U : Set X} {Φ : X → Fin 3 → ℂ} {r : ℝ → ℝ}
    (hr : IsRadiusChange r) (hγ : IsTimeChange γ T t₀)
    (hΦ : IsMovingChart B.toBraneFamily (fun _ : ℝ => s) γ T (fun _ => U) fun _ => Φ)
    (hnode : (curve (half 0)).IsomorphicWithNodes (curve (Sum.inl 0)) {node})
    (hU : ∀ p ∈ node, (curve (Sum.inl 0)).toFun p ∈ U)
    (ha : ∀ t, (curve (Sum.inl t)).IsModelPiece U Φ D (f t))
    (hb : ∀ g, 0 < g → (curve (half g)).IsModelPiece U Φ (D' (r g)) (h (r g))) :
    IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => s) curve (moduli ((e : ℤ) : ℝ)) (weight e)
    γ t₀
      (Sum.inl 0) node D f D' h := by
  have hc := hγ.2.2.1.continuousAt (hγ.1.mem_nhds hγ.2.1)
  have h0 := hγ.2.2.2.2.1
  have hm (t : ℝ) :
      range Sum.inr ∩ moduli ((e : ℤ) : ℝ) t = {c | c = half (e • t) ∧ 0 ≤ e • t} := by
    rw [inr_inter_moduli (by rcases Int.units_eq_one_or e with rfl | rfl <;> simp),
      ← zsmul_eq_mul, ← Units.smul_def]
  refine ⟨Sum.inl ∘ γ, fun t => half (e • γ t), side, r, T, 1, e, γ, fun _ => U, fun _ => Φ,
    congrArg _ h0, ?_, continuous_inl.continuousAt.comp hc,
    (continuous_half.continuousAt.comp (hc.const_smul e)).continuousWithinAt, isOpen_side, hr, hγ,
    hΦ, hU,
    fun t _ => ⟨inl_inter_moduli _ (γ t), hm (γ t), ha _, fun _ => rfl, fun ht =>
      ⟨(mul_one _).symm, ?_⟩⟩⟩
  · show (curve (half (e • γ t₀))).IsomorphicWithNodes _ _
    rwa [h0, smul_zero]
  · have habs : |γ t| = e • γ t := by
      rw [← abs_of_pos ht]
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [Units.smul_def]
    exact habs ▸ hb _ ht

/-- Where a path passes the wall with a speed, the curve at the time zero and the first one of the
second family are a standard degeneration.  The second family is there after the time zero or before
it, with the weight `1` or `-1`. -/
theorem isStandardDegeneration {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M}
    (e : ℤˣ) {curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap E X} {node : Sym2 (curve (Sum.inl 0)).carrier}
    {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ}
    {h : ℝ → κ → ℂ → Fin 3 → ℂ} {U : Set X} {Φ : X → Fin 3 → ℂ} (hγ : IsTimeChange γ T t₀)
    (hΦ : IsMovingChart B.toBraneFamily (fun _ : ℝ => s) γ T (fun _ => U) fun _ => Φ)
    (hnode : (curve (half 0)).IsomorphicWithNodes (curve (Sum.inl 0)) {node})
    (hU : ∀ p ∈ node, (curve (Sum.inl 0)).toFun p ∈ U)
    (ha : ∀ t, (curve (Sum.inl t)).IsModelPiece U Φ D (f t))
    (hb : ∀ g, 0 < g → (curve (half g)).IsModelPiece U Φ (D' (Real.exp (-1 / g)))
      (h (Real.exp (-1 / g)))) :
    IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => s) curve (moduli ((e : ℤ) : ℝ)) (weight e)
    γ t₀
      (Sum.inl 0) node D f D' h :=
  isStandardDegeneration_of_radius e isRadiusChange_expNegInvGlue hγ hΦ hnode hU ha fun g hg =>
    (expNegInvGlue_eq hg).symm ▸ hb g hg

end AdditionalLemmas.Wall
