import Canon.AltlandZirnbauer.BandInsulator
import Canon.AltlandZirnbauer.MomentumPhases
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A homotopy of gapped Hamiltonians keeps one gap

A continuous family of invertible operators over a compact space satisfies
`α ‖v‖² ≤ ‖H v‖² ≤ α⁻¹ ‖v‖²` with one `α > 0`, so that a homotopy among gapped Hamiltonians is
the same as a homotopy among Hamiltonians with a common bound `α`.

## Main results

* `ContinuousLinearMap.exists_gap_of_isCompact`: the bound for a family over a compact set.
* `AltlandZirnbauer.MomentumPair.homotopic_iff_exists_gap`: the same for pairs on momentum space.
* `AltlandZirnbauer.InsulatorPair.homotopic_iff_exists_gap`,
  `AltlandZirnbauer.GappedSystem.homotopic_iff_exists_gap`: the same for lattice systems.
-/

/-- A continuous family of invertible operators over a compact set has one two-sided bound. -/
theorem ContinuousLinearMap.exists_gap_of_isCompact {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {s : Set X} (hs : IsCompact s)
    {f : X → E →L[ℂ] E} (hf : ContinuousOn f s) (hu : ∀ x ∈ s, IsUnit (f x)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ x ∈ s, ∀ v, α * ‖v‖ ^ 2 ≤ ‖f x v‖ ^ 2 ∧ ‖f x v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2 := by
  have hinv : ContinuousOn (fun x => Ring.inverse (f x)) s := fun x hx => by
    obtain ⟨u, e⟩ := hu x hx
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
      (e ▸ NormedRing.inverse_continuousAt u) (hf x hx)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn hinv
  set M := max 1 (max C D)
  have h1 : (1 : ℝ) ≤ M := le_max_left _ _
  refine ⟨(M ^ 2)⁻¹, by positivity, fun x hx v => ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    conv_lhs => rw [← show Ring.inverse (f x) (f x v) = v from
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x hx)) v]
    exact (le_opNorm _ _).trans (by gcongr; exact (hD x hx).trans (by simp [M]))
  · rw [inv_inv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((le_opNorm _ _).trans (by gcongr; exact (hC x hx).trans (by simp [M]))) 2

noncomputable section

namespace AltlandZirnbauer


variable {L : CartanLabel} {d : ℕ}

/-- Two pairs are homotopic exactly if they are joined by a path of pairs with one bound
`α ‖v‖² ≤ ‖H v‖² ≤ α⁻¹ ‖v‖²` at all times and momenta. -/
theorem MomentumPair.homotopic_iff_exists_gap (P Q : MomentumPair L d) :
    P.Homotopic Q ↔ ∃ (V : ClassSpace L)
      (H : C(unitInterval × EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier))
      (Hlim : C(unitInterval, V.carrier →L[ℂ] V.carrier))
      (h : ∀ t : unitInterval, V.IsAdmissible fun k => H (t, k))
      (h' : ∀ t : unitInterval, V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => Hlim t)
      (R : ℝ)
      (hR : ∀ (t : unitInterval) (k : EuclideanSpace ℝ (Fin d)), R < ‖k‖ → H (t, k) = Hlim t),
      (∃ α : ℝ, 0 < α ∧ ∀ (t : unitInterval) (v : V.carrier),
        (∀ k, α * ‖v‖ ^ 2 ≤ ‖H (t, k) v‖ ^ 2 ∧ ‖H (t, k) v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
          α * ‖v‖ ^ 2 ≤ ‖Hlim t v‖ ^ 2 ∧ ‖Hlim t v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨V, H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), Hlim 0, h 0, h' 0,
        R, hR 0⟩ ∧
      Q = ⟨V, H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), Hlim 1, h 1, h' 1,
        R, hR 1⟩ := by
  refine ⟨fun ⟨V, H, Hlim, h, h', R, hR, e⟩ => ⟨V, H, Hlim, h, h', R, hR, ?_, e⟩,
    fun ⟨V, H, Hlim, h, h', R, hR, _, e⟩ => ⟨V, H, Hlim, h, h', R, hR, e⟩⟩
  have := V.finiteDimensional
  have := FiniteDimensional.complete ℂ V.carrier
  obtain ⟨α, hα, hb⟩ := ContinuousLinearMap.exists_gap_of_isCompact
    (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
    H.continuous.continuousOn
    fun p _ => ContinuousLinearMap.isUnit_iff_bijective.2 ((h p.1).1 p.2).2
  obtain ⟨β, hβ, hb'⟩ := ContinuousLinearMap.exists_gap_of_isCompact isCompact_univ
    Hlim.continuous.continuousOn
    fun t _ => ContinuousLinearMap.isUnit_iff_bijective.2 ((h' t).1 0).2
  refine ⟨min α β, lt_min hα hβ, fun t v => ⟨fun k => ?_, ?_⟩⟩
  · rcases le_or_gt ‖k‖ R with hk | hk
    · obtain ⟨h₁, h₂⟩ := hb (t, k) ⟨trivial, mem_closedBall_zero_iff.2 hk⟩ v
      exact ⟨le_trans (by gcongr; exact min_le_left _ _) h₁,
        h₂.trans (by gcongr; exact min_le_left _ _)⟩
    · rw [hR t k hk]
      obtain ⟨h₁, h₂⟩ := hb' t trivial v
      exact ⟨le_trans (by gcongr; exact min_le_right _ _) h₁,
        h₂.trans (by gcongr; exact min_le_right _ _)⟩
  · obtain ⟨h₁, h₂⟩ := hb' t trivial v
    exact ⟨le_trans (by gcongr; exact min_le_right _ _) h₁,
      h₂.trans (by gcongr; exact min_le_right _ _)⟩

variable {σ : LatticeSymmetry d}

/-- Two gapped systems are homotopic exactly if they are joined by a path of Hamiltonians with one
bound `α ‖v‖² ≤ ‖a v‖² ≤ α⁻¹ ‖v‖²`. -/
theorem GappedSystem.homotopic_iff_exists_gap (P Q : GappedSystem σ) :
    P.Homotopic Q ↔ ∃ (S : LatticeSystem σ) (a : unitInterval → S.Hamiltonian),
      Continuous (fun t => (a t).op) ∧
      (∃ α : ℝ, 0 < α ∧
        ∀ t v, α * ‖v‖ ^ 2 ≤ ‖(a t).op v‖ ^ 2 ∧ ‖(a t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨S, a 0⟩ ∧ Q = ⟨S, a 1⟩ := by
  refine ⟨fun ⟨S, a, ha, e⟩ => ⟨S, a, ha, ?_, e⟩, fun ⟨S, a, ha, _, e⟩ => ⟨S, a, ha, e⟩⟩
  obtain ⟨α, hα, hb⟩ := ContinuousLinearMap.exists_gap_of_isCompact isCompact_univ
    ha.continuousOn fun t _ => (a t).isUnit
  exact ⟨α, hα, fun t v => hb t trivial v⟩

/-- Two pairs of insulators are homotopic exactly if they are joined by paths of Hamiltonians with
one bound `α ‖v‖² ≤ ‖a v‖² ≤ α⁻¹ ‖v‖²`, and likewise for the second path. -/
theorem InsulatorPair.homotopic_iff_exists_gap (P Q : InsulatorPair σ) :
    P.Homotopic Q ↔ ∃ (S : LatticeSystem σ) (h : S.IsFree) (a b : unitInterval → S.Hamiltonian),
      Continuous (fun t => (a t).op) ∧ Continuous (fun t => (b t).op) ∧
      (∃ α : ℝ, 0 < α ∧ ∀ t v,
        (α * ‖v‖ ^ 2 ≤ ‖(a t).op v‖ ^ 2 ∧ ‖(a t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
          α * ‖v‖ ^ 2 ≤ ‖(b t).op v‖ ^ 2 ∧ ‖(b t).op v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨S, h, a 0, b 0⟩ ∧ Q = ⟨S, h, a 1, b 1⟩ := by
  refine ⟨fun ⟨S, h, a, b, ha, hb, e⟩ => ⟨S, h, a, b, ha, hb, ?_, e⟩,
    fun ⟨S, h, a, b, ha, hb, _, e⟩ => ⟨S, h, a, b, ha, hb, e⟩⟩
  obtain ⟨α, hα, hA⟩ := ContinuousLinearMap.exists_gap_of_isCompact isCompact_univ
    ha.continuousOn fun t _ => (a t).isUnit
  obtain ⟨β, hβ, hB⟩ := ContinuousLinearMap.exists_gap_of_isCompact isCompact_univ
    hb.continuousOn fun t _ => (b t).isUnit
  refine ⟨min α β, lt_min hα hβ, fun t v => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact le_trans (by gcongr; exact min_le_left _ _) (hA t trivial v).1
  · exact (hA t trivial v).2.trans (by gcongr; exact min_le_left _ _)
  · exact le_trans (by gcongr; exact min_le_right _ _) (hB t trivial v).1
  · exact (hB t trivial v).2.trans (by gcongr; exact min_le_right _ _)

end AltlandZirnbauer
