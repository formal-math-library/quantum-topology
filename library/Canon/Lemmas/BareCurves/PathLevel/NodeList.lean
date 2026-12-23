/-
Solutions with a node that can be frozen are finitely many.
-/
import Canon.Lemmas.BareCurves.Exact.IsolatedSolutions
import Canon.Lemmas.BareCurves.PathLevel.NodeFreezing

/-!
# Solutions with a node are finitely many

## Main result

* `BareCurves.Family.IsExact.exists_nodeList`
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {Γ : Family σ J J₀ (range i)} {ρ : ℝ → BareMap (range i) → ℝ} {O : Set X} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X} {D : Labels σ J (range i) Γ.number (Fin N → ℝ)}

/-- **Near a solution with a node** that can be frozen the other solutions are clean. -/
theorem IsNodeFreezing.eventually_isClean (hΓ : Γ.IsGivenBy O ρ R W D)
    (hρ : IsMapContinuous σ J (range i) ρ) {t : ℝ} {u : BareMap (range i)} (hu : 0 < ρ t u)
    {k : Fin Γ.number} {ε : ℝ} {ν : ℕ} {T : Fin ν → EndoField E X}
    {κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ} {c : ℝ → Fin ν → ℝ}
    (h : IsNodeFreezing closes J₀ O ε D R t u k T κ c) (P : Finset u.carrier) :
    ∀ᶠ x in D.near t u k P, eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      x.1.2.1.IsHolomorphic (Γ.branch x.1.1 x.1.2.1 x.2) →
        IsClean E x.1.2.1 ∨ x.1.1 = t ∧ u.IsIsomorphic x.1.2.1 := by
  have h1 := (h.eventually 0 (by simp) P).filter_mono (prod_mono (pure_le_nhds 0) le_rfl)
  rw [pure_prod, eventually_map] at h1
  have h2 : ∀ᶠ x in D.near t u k P, 0 < ρ x.1.1 x.1.2.1 :=
    (tendsto_fst.mono_left inf_le_left).eventually ((hρ t u P).eventually (lt_mem_nhds hu))
  filter_upwards [h1, h2] with x hx hxρ hχ hxk
  obtain ⟨h3, h4⟩ := hx (by simp) hχ
  refine h4 ((isHolomorphic_congr fun p => ?_).1 hxk)
  rw [hΓ.branch_eq _ _ hxρ]
  exact congrArg (conjugateStructure (E := E) _) (h3 p).symm

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {ε ε' ε₁ : ℝ}

/-- **Solutions with a node** that can be frozen are finitely many, up to isomorphism. -/
theorem Family.IsExact.exists_nodeList (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m (Icc 0 1) ε₁) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁) (hε1 : ε < 1)
    (hρ : IsMapContinuous σ J (range i) ρ) (he : Γ.IsExact 𝒜 m (Icc 0 1) O ρ R W D)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x) ∧
      IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, 1 ≤ ρ t u → ¬ IsClean E u →
      ∀ k, u.IsHolomorphic (Γ.branch t u k) → ∃ (ν : ℕ) (T : Fin ν → EndoField E X)
        (κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ) (c : ℝ → Fin ν → ℝ),
        IsNodeFreezing closes J₀ O ε' D R t u k T κ c) :
    ∃ (r : ℕ) (t : Fin r → ℝ) (u : Fin r → BareMap (range i)),
      (∀ j, t j ∈ Icc (0 : ℝ) 1 ∧ u j ∈ Γ.solutions 𝒜 m (t j) ∧ 1 ≤ ρ (t j) (u j) ∧
        ¬ IsClean E (u j)) ∧
      (∀ j j', t j = t j' → (u j).IsIsomorphic (u j') → j = j') ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Γ.solutions 𝒜 m s, 1 ≤ ρ s v → ¬ IsClean E v →
        ∃ j, s = t j ∧ (u j).IsIsomorphic v :=
  he.exists_list h hlim hε₀ hε hε1 hρ hΓ one_pos fun t ht u hu hρu huc k hk P => by
    obtain ⟨ν, T, κ, c, hN⟩ := hN t ht u hu hρu huc k hk
    exact hN.eventually_isClean he.toIsGivenBy hρ (one_pos.trans_le hρu) P

end BareCurves
