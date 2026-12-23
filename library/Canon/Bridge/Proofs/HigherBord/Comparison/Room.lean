import Canon.Bridge.Proofs.HigherBord.Comparison.Member

/-!
# Roomy families of bordisms

A family is roomy when the end points of its intervals increase strictly and, locally uniformly
in the parameter, it is cut submersively over slightly enlarged intervals.

## Main definitions

* `HigherBord.FamilyMember.Cuts`: a member is cut submersively over intervals enlarged by `δ`.
* `HigherBord.IsRoomyFamily`: roomy families.
-/

open Set Filter
open scoped Topology

namespace HigherBord

variable {d m : ℕ} {k : Fin d → ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- Where the `i`-th time of a point of a part is within `δ` of the `j`-th interval, the part
projects submersively to the times in directions `i, …, d`. -/
def FamilyMember.Cuts (μ : FamilyMember d m k) (δ : ℝ) : Prop :=
  ∀ β, ∀ e ∈ μ.part β, ∀ i, ∀ j, e.2 i ∈ Icc (μ.lo i j - δ) (μ.hi i j + δ) →
    Canon.Bordism.SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ (μ.part β) e)) i

/-- Enlarging less keeps a member cut. -/
theorem FamilyMember.Cuts.mono {μ : FamilyMember d m k} {δ δ' : ℝ} (h : μ.Cuts δ) (hle : δ' ≤ δ) :
    μ.Cuts δ' :=
  fun β e he i j hj ↦ h β e he i j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- A family is roomy when the end points of its intervals increase strictly and it is cut, near
each parameter, over intervals enlarged by a fixed amount. -/
def IsRoomyFamily (v : P → FamilyMember d m k) : Prop :=
  (∀ s i, StrictMono ((v s).lo i) ∧ StrictMono ((v s).hi i)) ∧
    ∀ s₀, ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, (v s).Cuts δ

/-- Roomy families pull back along continuous maps. -/
theorem IsRoomyFamily.comp {v : P → FamilyMember d m k} (hv : IsRoomyFamily v) (φ : C(P', P)) :
    IsRoomyFamily (v ∘ φ) :=
  ⟨fun _ i ↦ hv.1 _ i, fun s₀ ↦ (hv.2 (φ s₀)).imp fun _ h ↦
    ⟨h.1, φ.continuous.continuousAt.eventually h.2⟩⟩

/-- Roominess is local for finite closed covers. -/
theorem IsRoomyFamily.of_closedCover {ι : Type} [Finite ι] {v : P → FamilyMember d m k}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsRoomyFamily fun x : C j ↦ v x) : IsRoomyFamily v := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun s i ↦ ?_, fun s₀ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hcov s
    exact (hv j).1 ⟨s, hj⟩ i
  · obtain ⟨j₀, hj₀⟩ := hcov s₀
    choose δ hδ hev using fun j : {j // s₀ ∈ C j} ↦ (hv j.1).2 ⟨s₀, j.2⟩
    have : Nonempty {j // s₀ ∈ C j} := ⟨⟨j₀, hj₀⟩⟩
    refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ ↦ hδ j, ?_⟩
    have h1 : ∀ j, ∀ᶠ s in 𝓝 s₀, ∀ h : s ∈ C j, ∃ h₀ : s₀ ∈ C j, (v s).Cuts (δ ⟨j, h₀⟩) := by
      intro j
      by_cases h₀ : s₀ ∈ C j
      · obtain ⟨U, hU, hUsub⟩ := mem_nhds_subtype _ _ _ |>.1 (hev ⟨j, h₀⟩)
        filter_upwards [hU] with s hs h
        exact ⟨h₀, hUsub (show (⟨s, h⟩ : C j) ∈ Subtype.val ⁻¹' U from hs)⟩
      · filter_upwards [(hC j).isOpen_compl.mem_nhds h₀] with s hs h
        exact absurd h hs
    filter_upwards [eventually_all.2 h1] with s hs
    obtain ⟨j, hj⟩ := hcov s
    obtain ⟨h₀, hcut⟩ := hs j hj
    exact hcut.mono (Finset.inf'_le _ (Finset.mem_univ _))

end HigherBord
