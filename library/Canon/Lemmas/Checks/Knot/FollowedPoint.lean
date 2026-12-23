/-
Following a point of a link through a family of links with the same points.
-/
import Canon.Lemmas.Knot.FamilyOnLink
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Following a point through a family of links

A family of links whose points stay those of one link may only slide the link along itself.

## Main result

* `Knot.Link.exists_continuous_parameter`: the parameter of a fixed point can be followed.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ}

/-- In a continuous family of links with the points of the link `L` the parameter of a fixed point
of `L` can be followed continuously. -/
theorem exists_continuous_parameter (L : Link I M n) (Φ : ℝ → Link I M n)
    (hc : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) (h0 : Φ 0 = L)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Φ t).carrier = L.carrier) (i : Fin n) (θ₀ : ℝ) :
    ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = θ₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ t i (u t) = L i θ₀ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Ψ : unitInterval × AddCircle (2 * Real.pi) → M := fun p => ((Φ p.1).periodic i).lift p.2
  have hΨ : Continuous Ψ := by
    have hq := (IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi)))
    exact hq.isQuotientMap.continuous_iff.2
      ((hc i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hemb : Topology.IsClosedEmbedding fun p : unitInterval × AddCircle (2 * Real.pi) =>
      (p.1, Ψ p) := by
    refine (continuous_fst.prodMk hΨ).isClosedEmbedding ?_
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    induction x' using QuotientAddGroup.induction_on with | H x' => ?_
    obtain ⟨-, k, hk⟩ := (Φ t).injective h
    exact Prod.ext rfl (QuotientAddGroup.eq_iff_sub_mem.2 ⟨k, by simp [hk]⟩)
  have hex (t : unitInterval) : ∃ x : AddCircle (2 * Real.pi), Ψ (t, x) = L i θ₀ := by
    have hx : L i θ₀ ∈ (Φ t).carrier := by
      rw [heq t t.2]
      exact L.apply_mem_carrier i θ₀
    obtain ⟨k, θ, hk⟩ := mem_carrier.1 hx
    obtain ⟨s, hs⟩ := L.apply_mem_range_of_carrier_subset Φ hc h0 (fun t ht => (heq t ht).le) k θ t.2
    obtain rfl : k = i := (L.injective (hs.trans hk)).1
    exact ⟨θ, hk⟩
  choose a ha using hex
  have hcont : Continuous a := by
    have h1 : Continuous fun t => (t, a t) := by
      rw [hemb.isEmbedding.continuous_iff]
      simpa only [Function.comp_def, ha] using
        (Continuous.prodMk_left (L i θ₀) : Continuous fun t : unitInterval => (t, L i θ₀))
    exact continuous_snd.comp h1
  have ha0 : a 0 = (θ₀ : AddCircle (2 * Real.pi)) := by
    have h1 : Ψ (0, (θ₀ : AddCircle (2 * Real.pi))) = L i θ₀ := by
      show Φ 0 i θ₀ = L i θ₀
      rw [h0]
    exact congrArg Prod.snd (hemb.injective (a₁ := (0, a 0)) (a₂ := (0, (θ₀ : AddCircle _)))
      (Prod.ext rfl ((ha 0).trans h1.symm)))
  have hcov := AddCircle.isCoveringMap_coe (2 * Real.pi)
  let Γ := hcov.liftPath ⟨a, hcont⟩ θ₀ ha0
  refine ⟨fun t => Γ (Set.projIcc 0 1 zero_le_one t), Γ.continuous.comp continuous_projIcc, ?_,
    fun t ht => ?_⟩
  · show Γ (Set.projIcc 0 1 zero_le_one 0) = θ₀
    rw [Set.projIcc_left]
    exact hcov.liftPath_zero _ _ _
  · have h1 := congrFun (hcov.liftPath_lifts ⟨a, hcont⟩ θ₀ ha0) (Set.projIcc 0 1 zero_le_one t)
    have h2 := ha (Set.projIcc 0 1 zero_le_one t)
    show Φ t i (Γ (Set.projIcc 0 1 zero_le_one t)) = L i θ₀
    rw [Set.projIcc_of_mem zero_le_one ht] at h1 h2 ⊢
    rw [← h2]
    exact congrArg (fun x => Ψ (⟨t, ht⟩, x)) h1

end Link

end Knot
