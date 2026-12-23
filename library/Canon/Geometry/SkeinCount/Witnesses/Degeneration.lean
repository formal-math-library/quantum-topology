/-
Standard degenerations in a family at a wall.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.SmoothFamily
import Canon.Lemmas.SkeinCount.Walls.Family

/-!
# Standard degenerations

Where the pieces of the curves of a family at a wall are branches and smoothings, the curve at the
time zero is a standard degeneration.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) E} {B : RadialBraneFamily σ IM M} {s t₀ : ℝ} {U : Set E}
  {Φ : E → Fin 3 → ℂ} {γ : ℝ → ℝ} {T : Set ℝ}

/-- A chart of a standing brane as one which moves. -/
theorem isMovingChart (hT : IsOpen T) (hch : B.IsAdaptedChart s U Φ) :
    IsMovingChart B.toBraneFamily (fun _ : ℝ => s) γ T (fun _ => U) fun _ => Φ :=
  ⟨fun _ _ => hch, continuousOn_standing hT hch.1 hch.2.2.1⟩

/-- The radius `e^{-1/x}` is a change of radius. -/
theorem exists_isRadiusChange_exp :
    ∃ r : ℝ → ℝ, IsRadiusChange r ∧ ∀ x, 0 < x → r x = Real.exp (-1 / x) := by
  obtain ⟨r, h0, hr⟩ : ∃ r : ℝ → ℝ, r 0 = 0 ∧ ∀ x, 0 < x → r x = Real.exp (-1 / x) :=
    ⟨fun x => if x = 0 then 0 else Real.exp (-1 / x), if_pos rfl, fun x hx => if_neg hx.ne'⟩
  refine ⟨r, ⟨fun x hx => ?_, fun x hx y _ hxy => ?_, h0⟩, hr⟩
  · rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
    · have hle : ∀ y ∈ Ici (0 : ℝ), 0 ≤ r y ∧ r y ≤ y := by
        intro y hy
        rcases (mem_Ici.1 hy).eq_or_lt with rfl | hy
        · exact ⟨h0.ge, h0.le⟩
        · rw [hr y hy]
          refine ⟨(Real.exp_pos _).le, ?_⟩
          rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hy, ← one_div]
          exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      rw [ContinuousWithinAt, h0]
      exact squeeze_zero' (eventually_mem_nhdsWithin.mono fun y hy => (hle y hy).1)
        (eventually_mem_nhdsWithin.mono fun y hy => (hle y hy).2) continuousWithinAt_id
    · have h1 : ContinuousAt (fun y : ℝ => -1 / y) x :=
        continuousAt_const.div continuousAt_id hx.ne'
      have h2 : ContinuousAt r x :=
        h1.rexp.congr ((eventually_gt_nhds hx).mono fun y hy => (hr y hy).symm)
      exact h2.continuousWithinAt
  · have hy := (mem_Ici.1 hx).trans_lt hxy
    rw [hr y hy]
    rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
    · rw [h0]
      exact Real.exp_pos _
    · rw [hr x hx, Real.exp_lt_exp, neg_div, neg_div]
      exact neg_lt_neg (one_div_lt_one_div_of_lt hx hxy)

/-- Where a path passes the wall with a speed, the curve at the time zero and the first one of the
second family are a standard degeneration. -/
theorem isStandardDegeneration {curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap E E}
    {node : Sym2 (curve (Sum.inl 0)).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ} (hγ : IsTimeChange γ T t₀)
    (hch : B.IsAdaptedChart s U Φ)
    (hnode : (curve (half 0)).IsomorphicWithNodes (curve (Sum.inl 0)) {node})
    (hU : ∀ p ∈ node, (curve (Sum.inl 0)).toFun p ∈ U)
    (ha : ∀ t, (curve (Sum.inl t)).IsModelPiece U Φ D (f t))
    (hb : ∀ g, 0 < g → (curve (half g)).IsModelPiece U Φ (D' (Real.exp (-1 / g)))
      (h (Real.exp (-1 / g)))) :
    IsStandardDegeneration B.toBraneFamily (fun _ : ℝ => s) curve (moduli 1) (fun _ _ => (1 : ℤ))
    γ t₀
      (Sum.inl 0) node D f D' h := by
  have hc := hγ.2.2.1.continuousAt (hγ.1.mem_nhds hγ.2.1)
  have h0 := hγ.2.2.2.2.1
  obtain ⟨r, hr, hexp⟩ := exists_isRadiusChange_exp
  refine ⟨Sum.inl ∘ γ, half ∘ γ, fun i => cond i (range Sum.inr) (range Sum.inl), r, T, 1, 1, γ,
    fun _ => U, fun _ => Φ, congrArg _ h0, ?_, continuous_inl.continuousAt.comp hc,
    (continuous_half.continuousAt.comp hc).continuousWithinAt,
    Bool.forall_bool.2 ⟨isOpen_range_inl, isOpen_range_inr⟩, hr,
    hγ, isMovingChart hγ.1 hch, hU, fun t _ => ⟨inl_inter_moduli 1 (γ t), ?_, ha _, fun _ => rfl,
      fun ht => by
        have hg : 0 < γ t := by simpa using ht
        rw [abs_of_pos hg, hexp _ hg]
        exact ⟨rfl, hb _ hg⟩⟩⟩
  · rwa [Function.comp_apply, h0]
  · simpa using inr_inter_moduli (one_mul 1) (γ t)

end SkeinsOnBranes.Wall
