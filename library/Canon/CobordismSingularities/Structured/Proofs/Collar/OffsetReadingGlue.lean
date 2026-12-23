import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# Gluing smooth families

Over a metrisable space of parameters smooth families given near each point, their maps having a
property which is kept by convex combinations, are glued by a partition of unity to one smooth
family whose maps have it.

## Main results

* `CobordismSingularities.IsSmoothFamily.exists_of_local`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.IsSmoothFamily

variable {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}

/-- A finite sum of smooth families. -/
theorem finsetSum {κ : Type*} (I : Finset κ) {Ψ : κ → A → (Fin r → ℝ) → (Fin r' → ℝ)}
    (h : ∀ i ∈ I, IsSmoothFamily U (Ψ i)) :
    IsSmoothFamily U fun a e ↦ ∑ i ∈ I, Ψ i a e := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using IsSmoothFamily.of_contDiff (U := U) (contDiff_const (c := (0 : Fin r' → ℝ)))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq))

/-- A family is smooth when it is so near every point of its parameters. -/
theorem of_locally {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)}
    (h : ∀ a ∈ U, ∃ O, IsOpen O ∧ a ∈ O ∧
      ∃ Φ, IsSmoothFamily (O ∩ U) Φ ∧ ∀ b ∈ O ∩ U, Ψ b = Φ b) : IsSmoothFamily U Ψ := by
  refine ⟨fun a ha ↦ ?_, fun q z hz ↦ ?_⟩
  · obtain ⟨O, -, haO, Φ, hΦ, he⟩ := h a ha
    rw [he a ⟨haO, ha⟩]
    exact hΦ.1 a ⟨haO, ha⟩
  · obtain ⟨O, hO, haO, Φ, hΦ, he⟩ := h z.1 hz.1
    refine ((hΦ.2 q z ⟨⟨haO, hz.1⟩, trivial⟩).congr (fun y hy ↦ by rw [he _ hy.1])
      (by rw [he _ ⟨haO, hz.1⟩])).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hO.preimage continuous_fst).mem_nhds haO)] with y hy hyO using ⟨⟨hyO, hy.1⟩, hy.2⟩

/-- **Gluing.** Local smooth families with a convex property make one. -/
theorem exists_of_local [TopologicalSpace.MetrizableSpace A]
    (P : A → ((Fin r → ℝ) → (Fin r' → ℝ)) → Prop) (hP : ∀ a ∈ U, Convex ℝ {g | P a g})
    (h : ∀ a ∈ U, ∃ O, IsOpen O ∧ a ∈ O ∧
      ∃ Φ, IsSmoothFamily (O ∩ U) Φ ∧ ∀ b ∈ O ∩ U, P b (Φ b)) :
    ∃ Ψ, IsSmoothFamily U Ψ ∧ ∀ a ∈ U, P a (Ψ a) := by
  classical
  choose O hO hmem Φ hΦ hPΦ using fun a : U ↦ h a a.2
  let := TopologicalSpace.metrizableSpaceMetric A
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := U) isClosed_univ
    (fun i : U ↦ (Subtype.val ⁻¹' O i : Set U)) (fun i ↦ (hO i).preimage continuous_subtype_val)
    fun a _ ↦ mem_iUnion.2 ⟨a, hmem a⟩
  let w : U → A → ℝ := fun i a ↦ if ha : a ∈ U then ρ i ⟨a, ha⟩ else 0
  have hw : ∀ i, ContinuousOn (w i) U := fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ρ i).continuous.congr fun a ↦ by simp [w]
  let Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ) := fun a e ↦
    if ha : a ∈ U then ∑ i ∈ ρ.finsupport ⟨a, ha⟩, w i a • Φ i a e else 0
  refine ⟨Ψ, of_locally fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · let I := ρ.fintsupport ⟨a, ha⟩
    have hev : ∀ᶠ b in 𝓝 (⟨a, ha⟩ : U),
        ρ.finsupport b ⊆ I ∧ ∀ i ∈ I, (b : A) ∈ O i :=
      (ρ.eventually_finsupport_subset _).and ((Filter.eventually_all_finset I).2 fun i hi ↦
        ((hO i).preimage continuous_subtype_val).mem_nhds
          (hρ i ((ρ.mem_fintsupport_iff _ i).1 hi)))
    obtain ⟨W, hW, hWO, haW⟩ := mem_nhds_iff.1 hev
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hWO
    refine ⟨W', hW', haW, fun b e ↦ ∑ i ∈ I, w i b • Φ i b e, finsetSum I fun i hi ↦
      (((hΦ i).mono fun b hb ↦ ⟨(hW (show (⟨b, hb.2⟩ : U) ∈ _ from hb.1)).2 i hi, hb.2⟩).smul
        ((hw i).mono inter_subset_right)), fun b hb ↦ funext fun e ↦ ?_⟩
    simp only [Ψ, dif_pos hb.2]
    refine Finset.sum_subset (hW (show (⟨b, hb.2⟩ : U) ∈ _ from hb.1)).1 fun i _ hi ↦ ?_
    have h0 : ρ i ⟨b, hb.2⟩ = 0 := by simpa using hi
    simp [w, hb.2, h0]
  · have he : Ψ a = ∑ i ∈ ρ.finsupport ⟨a, ha⟩, w i a • Φ i a := funext fun e ↦ by
      simp [Ψ, ha, Finset.sum_apply]
    rw [he]
    refine (hP a ha).sum_mem (fun i _ ↦ ?_) ?_ fun i hi ↦ hPΦ i a ⟨?_, ha⟩
    · simp only [w, dif_pos ha]
      exact ρ.nonneg i _
    · simp only [w, dif_pos ha]
      exact ρ.sum_finsupport (mem_univ _)
    · exact hρ i ((ρ.mem_fintsupport_iff _ i).1 (ρ.finsupport_subset_fintsupport _ hi))

end CobordismSingularities.IsSmoothFamily
