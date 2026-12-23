/-
Averages of series along frames.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.MovedSection
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Exponent
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Frames
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Substitution

/-!
# Fibre integrals and the embeddings of residual coordinates

A fibre integral is a Gaussian average along a frame, times a constant.  For a series with a
quadratic exponent over `ħ`, the rows of the embedding can be shifted along the lines of the frame.
So the fibre integral depends on the embedding only modulo the Lagrangian subspace.

## Main definitions

* `FieldTheoryResults.BVBFV.IsFrameAverage`: averages along a frame.

## Main results

* `FieldTheoryResults.BVBFV.isFibreIntegral_iff_average`: fibre integrals are such averages.
* `FieldTheoryResults.BVBFV.IsFibreIntegral.of_sub_mem`: embeddings that are equal modulo the subspace.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ} {A F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}

/-- The residual variables. -/
def IsResidual (x : (compositeSpace n N ι ρ aPart deg).Point) : Prop := Sum.isLeft x.1 = true

omit [Fintype ρ'] in
/-- The exponent of a series that is restricted to a frame. -/
theorem HasExponent.restrict (h : HasExponent IsResidual A F) :
    HasExponent (IsMarked IsResidual) (BVBFV.comap (fibreMap n aPart deg deg' de e M) A)
      (BVBFV.comap (fibreMap n aPart deg deg' de e M) F) := by
  refine h.comap ?_ ?_
  · rintro ⟨(x | a) | r, t⟩ hx y hy
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
      rfl
    · cases hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hc
      rfl
  · rintro ⟨(x | a) | r, t⟩ hx y hy
    · exact absurd rfl hx
    · obtain rfl := List.mem_singleton.1 hy
      exact fun h => by cases h
    · exact absurd trivial hx

variable (deg' de) in
/-- The factor of the series `F` next to the exponential of the quadratic weight `q`, on the rows of
`M` and the lines `e`. -/
def frameFactor (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) (e : Fin m → Bool × ι × ρ → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing :=
  mul (exp (-seriesQuadratic de q _)) (comap (fibreMap n aPart deg deg' de e M) F)

omit [Fintype ρ'] in
theorem mul_exp_frameFactor (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) :
    mul (exp (seriesQuadratic de q _)) (frameFactor deg' de F M e q) =
      comap (fibreMap n aPart deg deg' de e M) F := by
  rw [frameFactor, ← mul_assoc', ← exp_add (twist_seriesQuadratic _ _ _ hq)
    (twist_neg_seriesQuadratic hq), add_neg_cancel, exp_zero', one_mul']

omit [Fintype ρ'] in
theorem frameFactor_mem (hF : F ∈ formalFunctions _ StateRing)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r) :
    frameFactor deg' de F M e q ∈ formalFunctions _ StateRing :=
  mul_mem (exp_mem (neg_mem (seriesQuadratic_mem hq))) (comap_mem _ hF)

/-- The series `Ψ` is the average of `F` over the lines `e` of a Lagrangian frame, with the
quadratic weight `q`. -/
structure IsFrameAverage (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ)
    (L : Submodule ℝ (Bool × ι × ρ → ℝ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing)
    (Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing) {m : ℕ} (de : Fin m → ℤ)
    (e f : Fin m → Bool × ι × ρ → ℝ) (q : Matrix (Fin m) (Fin m) ℝ) : Prop where
  frame : IsLagrangianFrame n deg M L de e f
  symm : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)
  det_ne_zero : q.det ≠ 0
  coeff_zero : ∀ r s,
    PowerSeries.coeff 0 (frameFactor deg' de F M e q [unitLine de _ r, unitLine de _ s]) = 0
  average : IsSeriesExpectation de q _ (frameFactor deg' de F M e q) Ψ

/-- **Fibre integrals are averages along frames**, with their constants. -/
theorem isFibreIntegral_iff_average (hF : F ∈ formalFunctions _ StateRing) {κ : LaurentSeries ℂ} :
    IsFibreIntegral n aPart deg deg' M L F Ψ κ ↔ ∃ (m : ℕ) (de : Fin m → ℤ)
      (e f : Fin m → Bool × ι × ρ → ℝ) (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
      (q : Matrix (Fin m) (Fin m) ℝ), IsFrameAverage M L F Ψ de e f q ∧
      (∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) ∧
      Even (Fintype.card {r // Even (de r)}) ∧
      κ = gaussianFactor de q (frameBerezinian deg' de σ M e f) := by
  constructor
  · rintro ⟨m, de, e, f, σ, q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12, h13, h14⟩
    have hg : frameFactor deg' de F M e q = g := by
      rw [frameFactor, h12, mul_exp_neg_mul_exp fun r s => (h8 r s).2]
    exact ⟨m, de, e, f, σ, q, ⟨⟨h1, h2, h3, h4, h5⟩, h8, h9, hg ▸ h11, hg ▸ h13⟩, h6, h7, h14⟩
  · rintro ⟨m, de, e, f, σ, q, ⟨⟨h1, h2, h3, h4, h5⟩, h8, h9, h11, h13⟩, h6, h7, h14⟩
    exact ⟨m, de, e, f, σ, q, _, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      frameFactor_mem hF fun r s => (h8 r s).1, h11,
      (mul_exp_frameFactor fun r s => (h8 r s).2).symm, h13, h14⟩

variable (hF : F ∈ formalFunctions _ StateRing) (hM : IsSymplecticEmbedding n deg deg' M)
  (hA : HasExponent IsResidual A F) (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
  {M₁ : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  (hM₁ : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M₁ x y = 0)
  (hL : ∀ x, M₁ x - M x ∈ L)

include hF hM hA h0 hM₁ hL

/-- **The average depends on the rows only modulo the Lagrangian subspace.** -/
theorem IsFrameAverage.of_sub_mem (h : IsFrameAverage M L F Ψ de e f q)
    (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ) :
    ∃ f₁, IsFrameAverage M₁ L F Ψ de e f₁ q ∧
      frameBerezinian deg' de σ M₁ e f₁ = frameBerezinian deg' de σ M e f := by
  obtain ⟨rfl, hdeg, horth, hdual, htop⟩ := h.frame
  obtain ⟨f₁, k₁, k₂, k₃, k₄, k₅⟩ :=
    exists_frame_of_sub_mem σ hM hM₁ hL hdeg horth hdual htop
  have hq := fun r s => (h.symm r s).2
  have hsymm := fun r s => (h.symm r s).1
  let T : Bool × ι × ρ' → Fin m → ℝ := fun x r => coordinatePairing n deg (M₁ x - M x) (f r)
  have hT : ∀ x r, de r ≠ coordinateDegree deg' x → T x r = 0 := fun x r hr =>
    coordinatePairing_eq_zero_of_degrees (a := coordinateDegree deg' x)
      (fun y hy => by rw [Pi.sub_apply, hM₁ x y hy, hM.1 x y hy, sub_zero])
      (fun y => (hdeg r y).2) (by omega)
  have hshift : frameFactor deg' de F M₁ e q =
      shiftedFactor q (frameShift T) (frameFactor deg' de F M e q) := by
    rw [shiftedFactor, mul_exp_frameFactor hq,
      comap_lineShift_fibreMap hF hM.1 (fun r y => (hdeg r y).1) hT]
    refine congrArg (frameFactor deg' de F · e q) (funext fun x => sub_eq_iff_eq_add'.1 ?_)
    exact eq_sum_of_mem_span_lines (fun r s => (hdual r s).2) (hL x)
  refine ⟨f₁, ⟨⟨rfl, fun r y => ⟨(hdeg r y).1, k₁ r y⟩, k₂, fun r s => ⟨(hdual r s).1, k₃ r s⟩, k₄⟩,
    h.symm, h.det_ne_zero, fun r s => ?_, ?_⟩, k₅⟩ <;> rw [hshift]
  · exact (congrArg _ (shiftedFactor_lines hq [r, s])).trans (h.coeff_zero r s)
  · exact isSeriesExpectation_lineShift h.det_ne_zero hq hsymm (frameFactor_mem hF hsymm)
      (hA.restrict.hasShortLists_lines (fun _ => isMarked_of_isLine) (by rwa [comap_nil]) h.symm
        h.coeff_zero (mul_exp_frameFactor hq).symm) h.average

/-- **A fibre integral depends on the embedding only modulo the Lagrangian subspace.** -/
theorem IsFibreIntegral.of_sub_mem {κ : LaurentSeries ℂ}
    (h : IsFibreIntegral n aPart deg deg' M L F Ψ κ) :
    IsFibreIntegral n aPart deg deg' M₁ L F Ψ κ := by
  obtain ⟨m, de, e, f, σ, q, hg, hσ, hev, rfl⟩ := (isFibreIntegral_iff_average hF).1 h
  obtain ⟨f₁, h₁, hσ₁⟩ := hg.of_sub_mem hF hM hA h0 hM₁ hL σ
  exact (isFibreIntegral_iff_average hF).2 ⟨m, de, e, f₁, σ, q, h₁, hσ, hev, by rw [hσ₁]⟩

end FieldTheoryResults.BVBFV
