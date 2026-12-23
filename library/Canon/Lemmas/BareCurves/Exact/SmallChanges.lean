/-
Lemmas only: small changes of exact families of perturbations.
-/
import Canon.Lemmas.BareCurves.Exact.Changes
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.Stay

/-!
# Small changes of exact families

The solutions of a family of perturbations near a given one are near its solutions.  So a family
near an exact one is exact, if it is given by labels that are locally constant where the old ones
are.

## Main results

* `BareCurves.Family.exists_forall_mem_of_isCurveWithin`: curves for nearby structures.
* `BareCurves.Family.exists_forall_mem_of_isWithin`: the solutions of nearby families.
* `BareCurves.Family.IsExact.exists_forall_isExact`: nearby families are exact.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ} (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
include h hlim hε₀ hε hΛ hρ

omit hε₀ hε hΛ in
/-- **Curves for structures near those of a branch**, where `ρ` is at least `c`, have the properties
that hold near the solutions. -/
theorem Family.exists_forall_mem_of_isCurveWithin {c : ℝ}
    (hχ : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → eulerCharacteristic u.carrier = m)
    {P : T × BareMap (range i) → Prop}
    (hP : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ᶠ q in nearLevel σ J t u, P q) :
    ∃ δ > 0, ∀ t u J' k, IsCurveWithin σ J 𝒜 m A ε₁ t u J' →
      (∀ p x, IsWithin (σ t) (J t) δ x (J' p x) (Λ.branch t u k p x)) → c ≤ ρ t u →
        eulerCharacteristic u.carrier = m ∧ P (t, u) :=
  hlim.exists_forall_mem h (Λ := Λ) (𝒢 := fun _ => {q | c ≤ ρ q.1 q.2 →
    eulerCharacteristic q.2.carrier = m ∧ P q}) fun t ht u hu Q => by
      suffices h1 : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u Q, m ≤ eulerCharacteristic q.2.1.carrier →
          eulerCharacteristic q.2.1.carrier ≤ eulerCharacteristic u.carrier → c ≤ ρ q.1 q.2.1 →
            eulerCharacteristic q.2.1.carrier = m ∧ P (q.1, q.2.1) from h1.prod_inr _
      by_cases hc : c ≤ ρ t u
      · filter_upwards [eventually_of_nearLevel (hP t ht u hu hc) Q] with q hq h1 h2 _
        rw [hχ t ht u hu hc] at h2 hq
        exact ⟨h2.antisymm h1, hq h1⟩
      · filter_upwards [(hρ t u Q).eventually (gt_mem_nhds (not_le.1 hc))] with q hq _ _ hq'
          using absurd hq' (not_le.2 hq)

/-- **The solutions of nearby families**, where `ρ` is at least `c`, have the properties that hold
near the solutions of the given family. -/
theorem Family.exists_forall_mem_of_isWithin {c : ℝ}
    (hχ : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → eulerCharacteristic u.carrier = m)
    {P : T × BareMap (range i) → Prop}
    (hP : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ᶠ q in nearLevel σ J t u, P q) :
    ∃ δ > 0, ∀ Λ' : Family σ J J₀ (range i), (∀ t ∈ A, ∀ u k, ∃ k', ∀ p x,
        IsWithin (σ t) (J t) δ x (Λ'.branch t u k p x) (Λ.branch t u k' p x)) →
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, c ≤ ρ t u →
        eulerCharacteristic u.carrier = m ∧ P (t, u) := by
  obtain ⟨δ, hδ, h1⟩ := Family.exists_forall_mem_of_isCurveWithin h hlim hρ hχ hP
  refine ⟨min δ (ε₁ - ε), lt_min hδ (sub_pos.2 hε), fun Λ' h2 t ht u hu hc => ?_⟩
  obtain ⟨⟨k, hk⟩, hu', hA⟩ := hu
  obtain ⟨k', h3⟩ := h2 t ht u k
  have hδ' : 0 ≤ min δ (ε₁ - ε) := le_min hδ.le (sub_nonneg.2 hε.le)
  refine h1 t u (Λ'.branch t u k) k' ⟨ht, Λ'.comp_self t u k, fun p => ?_, hk, hu', hA⟩
    (fun p x => isWithin_mono (h.isTamed t) hδ' (min_le_left _ _) (h3 p x)) hc
  exact isWithin_mono (h.isTamed t) (add_nonneg hδ' hε₀) (by linarith [min_le_right δ (ε₁ - ε)])
    (isWithin_add (h.isTamed t) hδ' hε₀ (h3 p _) (hΛ t ht u k' p _))

/-- **Nearby families are exact**, if their labels are locally constant where the old ones are. -/
theorem Family.IsExact.exists_forall_isExact {O : Set X} {N : ℕ} {R : Fin N → EndoField E X}
    {W : Fin N → Set X} {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    (he : Λ.IsExact 𝒜 m A O ρ R W D) : ∃ δ > 0, ∀ (Λ' : Family σ J J₀ (range i)) {N' : ℕ}
      (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' : Labels σ J (range i) Λ'.number (Fin N' → ℝ)), Λ'.IsGivenBy O ρ R' W' D' →
      Λ.IsChange Λ' A O ρ δ R D R' D' →
      (∀ t u, (∀ k j p, u.toFun p ∈ W j → ∀ᶠ p' in 𝓝 p, D.label t u k p' j = D.label t u k p j) →
        ∀ k j p, u.toFun p ∈ W' j → ∀ᶠ p' in 𝓝 p, D'.label t u k p' j = D'.label t u k p j) →
      Λ'.IsExact 𝒜 m A O ρ R' W' D' := by
  let P (q : T × BareMap (range i)) : Prop := ∀ᶠ q' in nearLevel σ J q.1 q.2, ∀ k j p,
    q'.2.toFun p ∈ W j → ∀ᶠ p' in 𝓝 p, D.label q'.1 q'.2 k p' j = D.label q'.1 q'.2 k p j
  have hP {t u} (ht : t ∈ A) (hu : u ∈ Λ.solutions 𝒜 m t) (h0 : 0 < ρ t u) : P (t, u) :=
    eventually_nearLevel_iff.2 (he.exists_isMapOpen t ht u hu h0)
  obtain ⟨δ, hδ, h1⟩ := Family.exists_forall_mem_of_isWithin h hlim hε₀ hε hΛ hρ (c := 1)
    (fun t ht u hu hc => he.eulerCharacteristic_eq t ht u hu (one_pos.trans_le hc)) (P := P)
    fun t ht u hu hc => by
      let := levelTopology σ J (range i)
      exact (eventually_eventually_nhds (x := (t, u))).2 (hP ht hu (one_pos.trans_le hc))
  refine ⟨δ, hδ, fun Λ' N' R' W' D' hg hΛΛ hD => ?_⟩
  obtain ⟨n, e, hΛΛ⟩ := hΛΛ
  have key {t u} (ht : t ∈ A) (hu : u ∈ Λ'.solutions 𝒜 m t) (h0 : 0 < ρ t u) :
      eulerCharacteristic u.carrier = m ∧ P (t, u) := by
    obtain h2 | h2 := le_total 1 (ρ t u)
    · exact h1 Λ' (fun t ht u k => ⟨(e k).1, fun p x => ((hΛΛ t u k p x).2 ht).1⟩) t ht u hu h2
    · have hu' : u ∈ Λ.solutions 𝒜 m t := by
        obtain ⟨⟨k, hk⟩, hu⟩ := hu
        exact ⟨⟨(e k).1, (isHolomorphic_congr fun p => (hΛΛ t u k p _).1 (.inl h2)).1 hk⟩, hu⟩
      exact ⟨he.eulerCharacteristic_eq t ht u hu' h0, hP ht hu' h0⟩
  exact ⟨hg, fun t ht u hu h0 => (key ht hu h0).1, fun t ht u hu h0 =>
    eventually_nearLevel_iff.1 ((key ht hu h0).2.mono fun q hq => hD q.1 q.2 hq)⟩

end BareCurves
