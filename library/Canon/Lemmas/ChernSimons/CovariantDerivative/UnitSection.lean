/-
Smooth unit sections of a Hermitian line bundle over the connections of a surface bundle.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothAlongPaths

/-!
# Smooth unit sections of a line bundle over the connections

## Main results

* `ChernSimons.SurfaceBundle.IsSmoothHermitianLineBundle.smooth_smul_iff`: a smooth unit section is
  a frame of the smooth sections.
* `ChernSimons.SurfaceBundle.IsSmoothHermitianLineBundle.exists_section`: it exists along families.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {L : P.Connection → Type} [∀ A, AddCommGroup (L A)]
  [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}

namespace IsSmoothHermitianLineBundle

variable (hL : P.IsSmoothHermitianLineBundle L unit smooth)

include hL

/-- Unit vectors are not zero. -/
theorem ne_zero_of_mem_unit {A : P.Connection} {u : L A} (hu : u ∈ unit A) : u ≠ 0 := by
  obtain ⟨u₀, h0, h⟩ := (hL.1 A).2
  obtain ⟨c, rfl⟩ := h ▸ hu
  exact smul_ne_zero (Circle.coe_ne_zero c) h0

/-- The unit vectors form a circle. -/
theorem smul_mem_unit {A : P.Connection} {u : L A} (hu : u ∈ unit A) (c : Circle) :
    (c : ℂ) • u ∈ unit A := by
  obtain ⟨u₀, -, h⟩ := (hL.1 A).2
  rw [h] at hu ⊢
  obtain ⟨b, rfl⟩ := hu
  exact ⟨c * b, (mul_smul (c : ℂ) (b : ℂ) u₀)⟩

/-- A unit vector spans its line. -/
theorem exists_smul_eq {A : P.Connection} {u : L A} (hu : u ∈ unit A) (w : L A) :
    ∃ c : ℂ, c • u = w :=
  (finrank_eq_one_iff_of_nonzero' u (hL.ne_zero_of_mem_unit hu)).1 (hL.1 A).1 w

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)

include hγ

/-- **A smooth unit section is a frame**: its multiples by smooth functions are the smooth
sections. -/
theorem smooth_smul_iff {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ) (hu : ∀ v, σ v ∈ unit (γ v))
    {f : V → ℂ} : smooth V γ (fun v => f v • σ v) ↔ ContDiff ℝ ∞ f := by
  obtain ⟨e, he, hs⟩ := (hL.2 V γ hγ).1
  have hs' : ∀ f : V → ℂ, smooth V γ (fun v => f v • e v) ↔ ContDiff ℝ ∞ f := fun f =>
    (hs f).trans ⟨fun h => contDiffOn_univ.1
      (FurtherProofs.HitchinFlatness.contDiffOn_of_smooth_curves isOpen_univ
        fun c hc _ => h c hc), fun h c hc => h.comp hc⟩
  choose k hk using fun v => hL.exists_smul_eq (he v) (σ v)
  have hk0 : ∀ v, k v ≠ 0 := fun v h => hL.ne_zero_of_mem_unit (hu v) (by rw [← hk, h, zero_smul])
  have hkc : ContDiff ℝ ∞ k := (hs' k).1 (by simpa only [hk] using hσ)
  have h1 : (fun v => f v • σ v) = fun v => (f v * k v) • e v := funext fun v => by
    rw [← hk, smul_smul]
  rw [h1, hs']
  exact ⟨fun h => by simpa [hk0] using h.mul (hkc.inv hk0), fun h => h.mul hkc⟩

/-- Along a smooth family there is a smooth unit section. -/
theorem exists_section : ∃ σ : ∀ v, L (γ v), smooth V γ σ ∧ ∀ v, σ v ∈ unit (γ v) := by
  obtain ⟨e, he, hs⟩ := (hL.2 V γ hγ).1
  exact ⟨e, by simpa using (hs fun _ => 1).2 fun _ _ => contDiff_const, he⟩

/-- A smooth section pulls back to a smooth section. -/
theorem smooth_comp {σ : ∀ v, L (γ v)} (hσ : smooth V γ σ) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : W → V} (hr : ContDiff ℝ ∞ r) :
    smooth W (fun w => γ (r w)) fun w => σ (r w) :=
  (hL.2 V γ hγ).2 W r hr σ hσ

end IsSmoothHermitianLineBundle

end ChernSimons.SurfaceBundle

end
