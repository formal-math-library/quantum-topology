/-
The pairing of two states along a seam is unique.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelUnique

/-!
# The pairing along a seam is unique

The contraction along the seam does not depend on the kernels nor on the bound on the number of
seam fields, and the variables of the glued manifold determine their restrictions, so there is at
most one pairing of two functionals.

## Main results

* `BVBFV.IsCompositeSeamContraction.eq`
* `BVBFV.IsVariableRestriction.eq`
* `BVBFV.IsCompositeSeamPairing.eq`

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} [Fintype ι]

/-- **The contraction along the seam is unique.** -/
theorem IsCompositeSeamContraction.eq {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {a : List (c₁.gaugeData.variables ι).Point} {c : List (c₂.gaugeData.variables ι).Point}
    {w w' : StateRing} (h : IsCompositeSeamContraction G f₁ f₂ a c w)
    (h' : IsCompositeSeamContraction G f₁ f₂ a c w') : w = w' := by
  refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  obtain ⟨m, κ₁, κ₂, hv, hκ, -, hw⟩ := h K
  obtain ⟨m', κ₁', κ₂', hv', hκ', -, hw'⟩ := h' K
  rw [hw e, hw' e]
  set T := fun (κ₁ κ₂ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamKernel G k)
      (k : ℕ) => (Complex.I * (-1) ^ (n + 1)) ^ k / (k.factorial : ℂ) *
    ∑ i : Fin k → ι, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
      configurationIntegral P.orientation G.seamOrientation
        (signedKernelSum G ((c₁.gaugeData.variables ι).listDegree a)
          (fun q => κ₁ k i q K' e₁) fun q => κ₂ k i q (K - K') (e - e₁ - k))
  show ∑ k ∈ Finset.range (m + 1), T κ₁ κ₂ k = ∑ k ∈ Finset.range (m' + 1), T κ₁' κ₂' k
  -- beyond either bound the terms of the other choice of kernels vanish
  have hzero : ∀ (m m' : ℕ)
      (κ₁ κ₂ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamKernel G k),
      (∀ k, m' < k → ∀ K' ≤ K, ∀ (i : Fin k → ι) (q : Fin k → Fin (n + 1))
        (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
        PowerSeries.coeff K' (f₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a)) = 0) →
      (∀ k ≤ m, ∀ i q, ∀ K' ≤ K, ∀ e, IsSeamKernelB G f₁ a i q K' e (κ₁ k i q K' e) ∧
        IsSeamKernelA G f₂ c i q K' e (κ₂ k i q K' e)) →
      ∀ k ∈ Finset.range (m + 1), k ∉ Finset.range (min m m' + 1) → T κ₁ κ₂ k = 0 := by
    intro m m' κ₁ κ₂ hv hκ k hk hk'
    rw [Finset.mem_range] at hk hk'
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    have hK'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')
    exact configurationIntegral_signedKernelSum_eq_zero _
      (fun q => (hκ k (by omega) i q K' hK'' e₁).1) fun q β => hv k (by omega) K' hK'' i q β
  refine (Finset.sum_subset (s₁ := Finset.range (min m m' + 1))
    (Finset.range_mono (by omega)) (hzero m m' κ₁ κ₂ hv' hκ)).symm.trans (Eq.trans ?_
      (Finset.sum_subset (s₁ := Finset.range (min m m' + 1)) (Finset.range_mono (by omega))
        (by rw [min_comm]; exact hzero m' m κ₁' κ₂' hv hκ')))
  refine Finset.sum_congr rfl fun k hk => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun K' hK' => finsum_congr fun e₁ => ?_)
  rw [Finset.mem_range] at hk hK'
  exact configurationIntegral_signedKernelSum_eq _
    (fun q => (hκ k (by omega) i q K' (by omega) e₁).1)
    (fun q => (hκ' k (by omega) i q K' (by omega) e₁).1)
    (fun q => (hκ k (by omega) i q (K - K') (Nat.sub_le _ _) _).2)
    (fun q => (hκ' k (by omega) i q (K - K') (Nat.sub_le _ _) _).2)

/-- A pair of forms on the pieces which vanish on the seam is determined by the pull-back to the
boundary of the glued manifold. -/
theorem BoundaryGluing.sumForm_pullback_injective (G : BoundaryGluing P₁ P₂ P) {q : ℕ}
    {α₁ α₁' : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    {α₂ α₂' : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ s, α₁ (G.seam₁ s) = 0 ∧ α₂ (G.seam₂ s) = 0)
    (h' : ∀ s, α₁' (G.seam₁ s) = 0 ∧ α₂' (G.seam₂ s) = 0)
    (he : pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁ α₂) =
      pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁' α₂')) : α₁ = α₁' ∧ α₂ = α₂' := by
  have key : ∀ x ∈ Set.range G.outer, sumForm α₁ α₂ x = sumForm α₁' α₂' x := by
    rintro _ ⟨z, rfl⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    choose v' hv' using fun i => (G.bijective_mfderiv_outer z).2 (v i)
    have h := congrArg (fun θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ => θ z v') he
    simp only [pullback_apply] at h
    rwa [show (fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v' i)) = v from funext hv'] at h
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · by_cases hy : y ∈ Set.range G.seam₁
    · obtain ⟨s, rfl⟩ := hy
      rw [(h s).1, (h' s).1]
    · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl hy
      exact key _ ⟨w, hw⟩
  · by_cases hy : y ∈ Set.range G.seam₂
    · obtain ⟨s, rfl⟩ := hy
      rw [(h s).2, (h' s).2]
    · obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hy
      exact key _ ⟨w, hw⟩

omit [Fintype ι] in
/-- **A variable of the glued state determines its restrictions.** -/
theorem IsVariableRestriction.eq {x : (gluedVariables c₁ c₂ G ι).Point}
    {x₁ x₁' : Option (c₁.gaugeData.variables ι).Point}
    {x₂ x₂' : Option (c₂.gaugeData.variables ι).Point}
    (h : IsVariableRestriction G x x₁ x₂) (h' : IsVariableRestriction G x x₁' x₂') :
    x₁ = x₁' ∧ x₂ = x₂' := by
  obtain ⟨i, v⟩ := x
  rcases i with ⟨inA, i, r | r⟩ | ⟨inA, I, q⟩
  · exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  · exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  · obtain ⟨α₁, α₂, rfl, rfl, hs, hα⟩ := h
    obtain ⟨β₁, β₂, rfl, rfl, hs', hβ⟩ := h'
    obtain ⟨h₁, h₂⟩ := G.sumForm_pullback_injective hs hs' (hα.symm.trans hβ)
    rw [Subtype.ext h₁, Subtype.ext h₂]
    exact ⟨rfl, rfl⟩

/-- **The pairing along the seam is unique.** -/
theorem IsCompositeSeamPairing.eq {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {f f' : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (h : IsCompositeSeamPairing G f₁ f₂ f) (h' : IsCompositeSeamPairing G f₁ f₂ f') : f = f' := by
  obtain ⟨-, r₁, r₂, hr, hl⟩ := h
  obtain ⟨-, r₁', r₂', hr', hl'⟩ := h'
  obtain rfl : r₁ = r₁' := funext fun x => ((hr x).eq (hr' x)).1
  obtain rfl : r₂ = r₂' := funext fun x => ((hr x).eq (hr' x)).2
  funext l
  obtain ⟨w, hw, hw0, he⟩ := hl l
  obtain ⟨w', hw', hw0', he'⟩ := hl' l
  rw [he, he']
  refine congrArg List.sum (List.map_congr_left fun s hs => congrArg (s.2.2 * ·) ?_)
  by_cases hsome : (∀ x ∈ s.1, (r₁ x).isSome) ∧ ∀ x ∈ s.2.1, (r₂ x).isSome
  · exact (hw s hs hsome).eq (hw' s hs hsome)
  · rw [hw0 s hs hsome, hw0' s hs hsome]

end BVBFV
