import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FreeClass
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Members

/-!
# Families of finite sets of points

A closed bounded family of submanifolds of dimension zero consists, near each parameter, of finitely
many points that move continuously.
-/

open Set Filter Function CobordismProgram.Submanifolds CobordismProgram.Topological
open FurtherTheorems.TopologicalCobordism Canon.Bordism TopologicalSpace
open scoped Topology

noncomputable section

namespace ComparisonTheorems.DimensionZero

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [TopologicalSpace P] {S : Set (V × P)}

/-- Near a parameter a closed bounded family of submanifolds of dimension zero consists of finitely
many points that move continuously. -/
theorem exists_points (hS : IsFibrewiseSubmanifold 0 S) (hcl : IsClosed S) {s₀ : P} {C : ℝ}
    (hC : ∀ᶠ s in 𝓝 s₀, ∀ e, (e, s) ∈ S → ‖e‖ ≤ C) :
    {e | (e, s₀) ∈ S}.Finite ∧ ∃ (U : Opens P) (F : {e | (e, s₀) ∈ S} → C(U, V)), s₀ ∈ U ∧
      ∀ s : U, Injective (fun w ↦ F w s) ∧ {e | (e, s.1) ∈ S} = range fun w ↦ F w s := by
  refine ⟨?_, ?_⟩
  · refine ((isCompact_closedBall (0 : V) C).of_isClosed_subset
      (hcl.preimage (Continuous.prodMk_left s₀)) fun e he ↦
        mem_closedBall_zero_iff.2 (hC.self_of_nhds e he)).finite
          (isDiscrete_iff_forall_mem_exists_isOpen.2 fun e he ↦ ?_)
    obtain ⟨Φ, L, heΦ, hL, hfst, -, -, hmem⟩ := hS _ he
    have hL0 : L = ⊥ := Submodule.finrank_eq_zero.1 hL
    refine ⟨_, Φ.open_source.preimage (Continuous.prodMk_left s₀), subset_antisymm ?_
      (singleton_subset_iff.2 ⟨heΦ, he⟩)⟩
    rintro e' ⟨h₁, h₂⟩
    have h : ∀ {q}, q ∈ Φ.source → q ∈ S → q.2 = s₀ → Φ q = (0, s₀) := fun hq hqS hs ↦ by
      have h₀ := (hmem _ hq).1 hqS
      rw [hL0, Submodule.mem_bot] at h₀
      exact Prod.ext h₀ ((hfst _ hq).trans hs)
    exact congrArg Prod.fst (Φ.injOn h₁ heΦ ((h h₁ h₂ rfl).trans (h heΦ he rfl).symm))
  · obtain ⟨δ, U, F, -, hU, hs₀, hF, hbij⟩ := (isCutOut_of_isFibrewiseSubmanifold hS).exists_bijOn
      hcl isClosed_univ (hC.mono fun s hs e _ he ↦ hs e he) one_pos fun _ _ _ _ _ ↦ Iff.rfl
    refine ⟨⟨U, hU⟩, fun w ↦ ⟨fun s ↦ F (w, s), continuous_iff_continuousAt.2 fun s ↦ ?_⟩, hs₀,
      fun s ↦ ⟨fun w w' h ↦ Subtype.ext ((hbij s s.2).injOn ⟨w.2, trivial⟩ ⟨w'.2, trivial⟩ h), ?_⟩⟩
    · obtain ⟨N, F', hN, hwN, hF', h⟩ := hF.exists_smooth w ⟨w.2, trivial⟩ s s.2
      have hc : ContinuousAt (fun s : U ↦ F' (w, s)) s :=
        (hF'.continuousOn.continuousAt (hN.mem_nhds hwN)).comp (f := fun s : U ↦ (w.1, s.1))
          (continuous_const.prodMk continuous_subtype_val).continuousAt
      refine hc.congr ?_
      filter_upwards [(hN.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds hwN]
        with s' hs'
      exact (h _ hs' ⟨w.2, trivial⟩ s'.2).symm
    · have h := (hbij s s.2).image_eq
      simp only [inter_univ] at h
      rw [← h]
      ext e
      simp

end ComparisonTheorems.DimensionZero
