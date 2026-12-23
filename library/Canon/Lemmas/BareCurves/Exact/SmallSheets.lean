/-
Functions on the branches of a perturbation are nearly constant on small sheets.
-/
import Canon.Lemmas.BareCurves.Exact.BranchFunctions
import Canon.Lemmas.BareCurves.Exact.CurveScale
import Canon.Lemmas.BareCurves.Sheets.DomainSize

/-!
# Small sheets

## Main result

* `BareCurves.Sheets.IsBranchFunction.exists_forall_abs_sub_le`: on small connected parts of curves
  functions on the branches of a perturbation are nearly constant, off a set of small area.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number F}
  {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {K : Set X} {ε : ℝ}

/-- **Functions on the branches are nearly constant** on small connected parts of curves, off a set
of small area. -/
theorem IsBranchFunction.exists_forall_abs_sub_le {m : ℕ}
    {f : ℝ → ∀ u : BareMap L, Fin Λ.number → Fin m → u.carrier → ℝ} {B : ℝ}
    (hf : IsBranchFunction Λ D f B) (hD : Λ.IsLabelledBy D)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hL : IsClosed L) (hε : IsCurveScale σ J 𝒜 n K ε)
    (hμ : HasLimits σ J μ) (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u)) {C : Set X}
    (hC : IsCompact C) (hCL : Disjoint C L) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t u J', IsNearCurve σ J 𝒜 n ε t u J' → ∃ Z : Set u.carrier, MeasurableSet Z ∧
      (μ t u).real Z ≤ η ∧ ∀ A, IsPreconnected A →
        (∀ x ∈ A, ∀ y ∈ A, ‖w (u.toFun x) - w (u.toFun y)‖ ≤ δ) → ∀ x ∈ A \ Z, ∀ y ∈ A \ Z,
          u.toFun x ∈ C → u.toFun y ∈ C → ∀ k e, |f t u k e x - f t u k e y| ≤ η := by
  by_contra! hcon
  choose t u J' hu h using fun x : ULift.{1} ℕ => hcon (1 / (x.down + 1)) (by positivity)
  have hne (x) : Nonempty (u x).carrier := by
    obtain ⟨A, -, -, p, -⟩ := h x ∅ .empty (by simpa using hη.le)
    exact ⟨p⟩
  let l : Ultrafilter (ULift.{1} ℕ) := Ultrafilter.of (map ULift.up atTop)
  have hl {r : ℝ} (hr : 0 < r) : ∀ᶠ x : ULift.{1} ℕ in l, 1 / (x.down + 1 : ℝ) ≤ r :=
    Ultrafilter.of_le _ (mem_map.2
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds hr)))
  obtain ⟨t₀, ht₀, v, P, ψ, hv⟩ := hε.exists_isCurveLimit l t u J' hu
  have hb := hv.tendsto
  obtain ⟨π, hπ⟩ := hD.exists_perm (hσ t₀) hb
  -- pairs of points at which the limit has nearly the same values
  let Q : Set (v.carrier × v.carrier) := {x | ∀ k e, |f t₀ v k e x.1 - f t₀ v k e x.2| < η / 2}
  have hQ : IsOpen Q := by
    simp only [Q, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun e => isOpen_lt
      (((hf.continuous t₀ v k e).comp continuous_fst).sub
        ((hf.continuous t₀ v k e).comp continuous_snd)).abs continuous_const
  have hnear : (nearly (σ t₀) (J t₀) v P).NeBot := (tendsto_snd.comp hb).neBot
  obtain ⟨S, hS, hSP, r, hr, h1⟩ := exists_forall_mem_of_isPreconnected hw (hJ t₀) (hσ t₀) hL hμ hμ'
    hnear hC hCL hQ (fun p k e => by simpa using half_pos hη) hη
  obtain ⟨x, h2, h3, h4⟩ := ((hb.eventually h1).and ((hl hr).and (eventually_all.2 fun k =>
    eventually_all.2 fun e => hf.convergesOff hb (hπ k) e Sᶜ hS.isClosed.isOpen_compl
      (disjoint_left.1 hSP.symm) (η / 4) (by positivity)))).exists
  obtain ⟨A, hA, hAr, p, hp, q, hq, hpC, hqC, k, e, hk⟩ := h x
    (toMeasurable (μ (t x) (u x)) {y | (u x).toFun y ∈ C ∧ y ∉ ψ x '' S})
    (measurableSet_toMeasurable _ _) (by
      rw [Measure.real, measure_toMeasurable]
      exact h2.1)
  have h5 {y} (hy : y ∉ toMeasurable (μ (t x) (u x)) {y | (u x).toFun y ∈ C ∧ y ∉ ψ x '' S})
      (hyC : (u x).toFun y ∈ C) : ∃ z ∈ S, ψ x z = y :=
    by_contra fun h6 => hy (subset_toMeasurable _ _ ⟨hyC, h6⟩)
  obtain ⟨p', hp', rfl⟩ := h5 hp.2 hpC
  obtain ⟨q', hq', rfl⟩ := h5 hq.2 hqC
  have h6 := h2.2 p' hp' q' hq' A hA hp.1 hq.1 (fun z hz => (hAr z hz _ hp.1).trans h3) (π.symm k) e
  have h7 := h4 (π.symm k) e p' (not_not.2 hp')
  have h8 := h4 (π.symm k) e q' (not_not.2 hq')
  simp only [π.apply_symm_apply] at h7 h8
  have h7 := _root_.abs_le.1 h7
  have h8 := _root_.abs_le.1 h8
  have h6 := abs_lt.1 h6
  exact hk.not_ge (_root_.abs_le.2 ⟨by linarith, by linarith⟩)

end BareCurves.Sheets
