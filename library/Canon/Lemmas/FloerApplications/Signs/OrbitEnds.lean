/-
Lemmas only: the signs at the broken pairs of a space of orbits add up to zero.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# The signs of the broken pairs of a space of orbits

Let the orbits of the discs of a class form a one-manifold, let finitely many pairs of discs be
gluable and let every sequence subconverge or break along one of them.  Then the space has one
half line for each pair, made far out of orbits near the pair.  So if the space is oriented and
such a half line runs, far out, in the direction of the sign of its pair, then the signs of the
pairs add up to zero.

## Main results

* `FarFloer.Signs.exists_isEndSystem_of_gluable_pairs`: the half lines.
* `FarFloer.Signs.finsum_sign_eq_zero_of_gluable_pairs`: the sum of the signs.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff
open FloerAnalysis FloerAnalysis.GLUB
open HeegaardFloer (IsWhitneyDisk WhitneyClass moduliSpace IsTranslate)

noncomputable section

namespace FarFloer.Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x z : X} {φ : WhitneyClass Tα Tβ x z} {W : Type*} [MetricSpace W] {e : X → W}
  {ι : Type} [Finite ι] {y : ι → X} {w₁ w₂ : ι → C(closedBall (0 : ℂ) 1, X)}
  (he : IsEmbedding e) (hne : ∀ u ∈ moduliSpace I J Tα Tβ x z φ, ∃ p q, u p ≠ u q)
  (hM : ∀ p : UnparametrizedModuliSpace I J Tα Tβ x z φ,
    ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace I J Tα Tβ x z φ) ℝ, p ∈ Φ.source)
  (h₁ : ∀ i, IsWhitneyDisk Tα Tβ x (y i) (w₁ i)) (h₂ : ∀ i, IsWhitneyDisk Tα Tβ (y i) z (w₂ i))
  (hne₁ : ∀ i, ∃ p q, w₁ i p ≠ w₁ i q) (hne₂ : ∀ i, ∃ p q, w₂ i p ≠ w₂ i q)
  (hdiff : Pairwise fun i j => ¬(IsTranslate (w₁ i) (w₁ j) ∧ IsTranslate (w₂ i) (w₂ j)))
  (hglue : ∀ i, IsGluable I J φ e (w₁ i) (w₂ i))
  (hbreak : ∀ w : ℕ → moduliSpace I J Tα Tβ x z φ,
    (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => UnparametrizedModuliSpace.mk I J Tα Tβ x z φ (w (k n))) atTop (𝓝 p)) ∨
    ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      IsNearBroken (stripCurve e (w₁ i)) (stripCurve e (w₂ i)) ε (stripCurve e (w (k n)).1))
include he hne hM h₁ h₂ hne₁ hne₂ hdiff hglue hbreak

/-- **The half lines at the pairs.**  The space of orbits has a system of ends, one for each pair,
and far out the half line of a pair consists of orbits of discs as near to it as one likes. -/
theorem exists_isEndSystem_of_gluable_pairs :
    ∃ l : ι → ℝ → UnparametrizedModuliSpace I J Tα Tβ x z φ, IsEndSystem l ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace I J Tα Tβ x z φ,
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u = l i t ∧
          IsNearBroken (stripCurve e (w₁ i)) (stripCurve e (w₂ i)) ε (stripCurve e u.1) := by
  have := t2Space_unparametrized hne
  have := secondCountableTopology_unparametrized (φ := φ) (I := I) (J := J)
  let ev : moduliSpace I J Tα Tβ x z φ → C(closedBall (0 : ℂ) 1, W) :=
    fun u => (⟨e, he.continuous⟩ : C(X, W)).comp u.1
  have hev : Continuous ev :=
    (ContinuousMap.continuous_postcomp ⟨e, he.continuous⟩).comp continuous_subtype_val
  have htrans : ∀ u v : moduliSpace I J Tα Tβ x z φ,
      UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u =
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v →
      ∃ c : ℝ, ∀ s t, ev u (stripPointIn s t) = ev v (stripPointIn s (t + c)) := fun u v h =>
    (exists_eq_shift_of_mk_eq h).imp fun _ hc s t => congrArg e (hc s t)
  have hshift : ∀ (u : moduliSpace I J Tα Tβ x z φ) (c : ℝ), ∃ v,
      UnparametrizedModuliSpace.mk I J Tα Tβ x z φ v =
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u ∧
      ∀ s t, ev v (stripPointIn s t) = ev u (stripPointIn s (t + c)) := fun u c =>
    (exists_mk_eq_shift u c).imp fun _ hv => ⟨hv.1, fun s t => congrArg e (hv.2 s t)⟩
  have hl₁ := fun i => hasLimits_stripCurve he.continuous (h₁ i)
  have hl₂ := fun i => hasLimits_stripCurve he.continuous (h₂ i)
  have hn₁ := fun i => exists_stripCurve_ne he.injective (hne₁ i) x
  have hn₂ := fun i => exists_stripCurve_ne he.injective (hne₂ i) z
  choose Φ₁ Φ₂ hΦ₁ hΦ₂ hex huniq using hglue
  choose gap ε₀ hε₀ hgapc hgapq hgap hgex hguniq using fun i =>
    exists_gap hev htrans hshift (hl₁ i) (hl₂ i) (hn₁ i) (hn₂ i)
      (continuous_stripCurve he.continuous (w₁ i)) (continuous_stripCurve he.continuous (w₂ i))
      (hΦ₁ i) (hΦ₂ i) (hex i) (huniq i)
  have hlim : ∀ u : moduliSpace I J Tα Tβ x z φ,
      HasLimits (fun s t => ev u (stripPointIn s t)) (e x) (e z) := fun u => by
    obtain ⟨-, hu, -, -⟩ := u.2
    exact hasLimits_stripCurve he.continuous hu
  refine (exists_isEndSystem_of_gluing hM hev stripPointIn
    (q := UnparametrizedModuliSpace.mk I J Tα Tβ x z φ) isOpenQuotientMap_mk.isOpenMap
    isOpenQuotientMap_mk.surjective htrans hlim (f₁ := fun i => stripCurve e (w₁ i))
    (f₂ := fun i => stripCurve e (w₂ i)) hl₁ hl₂
    (fun i => continuous_stripCurve_apply he.continuous (w₁ i))
    (fun i => continuous_stripCurve_apply he.continuous (w₂ i))
    hn₁ hn₂ (fun i j hij h => hdiff hij.symm ?_) (C := 1)
    hε₀ hgapc hgapq hgap hgex hguniq
    fun w => ?_).elim fun l h => h.elim fun _ h => ⟨l, h.1, fun i ε hε => ?_⟩
  rotate_left 2
  · exact (h.2.2 i ε hε).mono fun t ⟨u, hu, hn, _⟩ => ⟨u, hu, hn⟩
  · obtain ⟨⟨τ₁, hτ₁⟩, τ₂, hτ₂⟩ := h
    exact ⟨isTranslate_of_stripCurve_eq he.injective hτ₁,
      isTranslate_of_stripCurve_eq he.injective hτ₂⟩
  · refine (hbreak w).imp_right ?_
    rintro ⟨i, k, hk, hnear⟩
    obtain ⟨j, hj, hjn⟩ := extraction_forall_of_eventually fun n : ℕ =>
      hnear (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨i, k ∘ j, fun n => 1 / ((n : ℝ) + 1), hk.comp hj,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ⟨Nat.one_div_pos_of_nat, hjn n⟩⟩

/-- **The signs of the pairs add up to zero** in an oriented space of orbits, where every half
line made far out of orbits near a pair runs far out in the direction of the sign of the pair. -/
theorem finsum_sign_eq_zero_of_gluable_pairs
    {C : Set (Set (UnparametrizedModuliSpace I J Tα Tβ x z φ) ×
      (UnparametrizedModuliSpace I J Tα Tβ x z φ → ℝ))}
    (hC : IsOrientingFamily C) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i (γ : ℝ → UnparametrizedModuliSpace I J Tα Tβ x z φ),
      ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
      (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace I J Tα Tβ x z φ,
        UnparametrizedModuliSpace.mk I J Tα Tβ x z φ u = γ t ∧
          IsNearBroken (stripCurve e (w₁ i)) (stripCurve e (w₂ i)) ε (stripCurve e u.1)) →
      ∀ᶠ t in atTop, IsDirectedAt C γ (σ i) t) :
    ∑ᶠ i, σ i = 0 := by
  have := t2Space_unparametrized hne
  have := secondCountableTopology_unparametrized (φ := φ) (I := I) (J := J)
  obtain ⟨l, hl, hfar⟩ := exists_isEndSystem_of_gluable_pairs he hne hM h₁ h₂ hne₁ hne₂ hdiff
    hglue hbreak
  exact hl.sum_sign_eq_zero hM hC hσ fun i => hend i (l i) (hl.continuousOn i) (hl.injOn i)
    (hfar i)

end FarFloer.Signs

end
