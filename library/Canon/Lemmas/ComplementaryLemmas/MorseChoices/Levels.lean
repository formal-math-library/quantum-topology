/-
Small levels of two functions.
-/
import Canon.Geometry.Manifold.MorseTheory.Choices

/-!
# Small levels of two functions

Small levels are positive and regular values. The level of the second function may be made smaller,
and that of a first function with constant value `1` lies below `1`.
-/

universe u

open Set Manifold
open scoped Manifold ContDiff

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An ordinary critical point that lies in a piece of a decomposition is critical for the
decomposition. -/
theorem isStratifiedCriticalPoint {ι : Type*} {A : ι → Set M} {α : ι} {f : M → ℝ} {x : M}
    (hx : x ∈ A α) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h : mfderiv I 𝓘(ℝ, ℝ) f x = 0) :
    IsStratifiedCriticalPoint I (conicalLagrangian I A) f x :=
  ⟨hf, α, hx, fun v _ => by
    simp only [h]
    rfl⟩

/-- An ordinary critical point is critical for every stratification. -/
theorem IsConormalOfStratification.isStratifiedCriticalPoint {S : AnalyticManifoldSetSystem.{u}}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M] {A : Set M}
    {Λ : Set (CotangentBundle I M)} (hΛ : IsConormalOfStratification S I A Λ) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h : mfderiv I 𝓘(ℝ, ℝ) f x = 0) :
    IsStratifiedCriticalPoint I Λ f x := by
  obtain ⟨ι, W, -, -, rfl⟩ := hΛ
  exact ComplementaryLemmas.isStratifiedCriticalPoint (α := W.strat x) rfl hf h

namespace AreSmallLevels

variable {Λ : Set (CotangentBundle I M)} {m n : M → ℝ} {η κ κ' : ℝ}

/-- Small levels are positive. -/
theorem pos (h : AreSmallLevels I Λ m n η κ) : 0 < η ∧ 0 < κ := by
  obtain ⟨R, hR, hmem, -⟩ := h
  exact ⟨hR.1 _ hmem 0, hR.1 _ hmem 1⟩

/-- Small levels are regular values. -/
theorem isStratifiedRegularValue (h : AreSmallLevels I Λ m n η κ) :
    IsStratifiedRegularValue I Λ m η ∧ IsStratifiedRegularValue I Λ n κ := by
  obtain ⟨R, -, hmem, hR⟩ := h
  exact ⟨(hR _ hmem).1, (hR _ hmem).2.1⟩

/-- The second level may be made smaller. -/
theorem mono (h : AreSmallLevels I Λ m n η κ) (h0 : 0 < κ') (hκ : κ' ≤ κ) :
    AreSmallLevels I Λ m n η κ' := by
  obtain ⟨R, hR, hmem, h'⟩ := h
  refine ⟨R, hR, ?_, h'⟩
  rcases hκ.eq_or_lt with rfl | hlt
  · exact hmem
  · have h1 := hR.2.2.2 _ hmem κ' h0 hlt
    rwa [show Function.update ![η, κ] (Fin.last 1) κ' = ![η, κ'] by
      ext i
      fin_cases i <;> rfl] at h1

/-- A small level of the constant function `1` lies below `1`. -/
theorem lt_one (h : AreSmallLevels I Λ (fun _ => 1) n η κ)
    (hΛ : ∃ x, IsStratifiedCriticalPoint I Λ (fun _ => 1) x) : η < 1 := by
  obtain ⟨R, ⟨-, -, ⟨a, -, ha⟩, -⟩, hmem, hR⟩ := h
  obtain ⟨x, hx⟩ := hΛ
  by_contra! hη
  have h0 : Fin.init ![η, κ] ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < a} :=
    ha ▸ mem_image_of_mem _ hmem
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ∈ Fin.init '' R := ha ▸ ⟨one_pos, hη.trans_lt h0.2⟩
  obtain ⟨r, hr, hr1⟩ := h1
  exact (hR r hr).1 ⟨x, hx, (congrFun hr1 0).symm⟩

end AreSmallLevels

end ComplementaryLemmas
