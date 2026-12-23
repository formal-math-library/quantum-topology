/-
Limits of the branches of a perturbation together with labels.
-/
import Canon.Lemmas.BareCurves.Exact.SameDomain
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Limits of branches

The branches of a perturbation may have labels that are continuous together with them, up to one
order of the branches.  Along an ultrafilter of maps the order is fixed, and each branch has a
limit.

## Main definitions

* `BareCurves.Family.IsLabelledBy`: labels of a family.
* `BareCurves.Family.IsBranchLimit`: branches and labels along maps tend to a branch of the limit.

## Main results

* `BareCurves.Family.IsLabelledBy.exists_perm`, `BareCurves.Family.isLabelledBy_of_exists_perm`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Λ : Family σ J J₀ L) (D : Labels σ J L Λ.number F)

/-- Labels of the family `Λ`: **continuous together** with its branches, up to their order. -/
def IsLabelledBy : Prop :=
  ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O → ↑P ⊆ O →
    ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ p ∉ O,
        ‖D.label q.1 q.2.1 (π k) (q.2.2 p) - D.label t u k p‖ ≤ ε ∧ ∀ x ∈ K,
          IsWithin (σ t) (J t) ε x (Λ.branch q.1 q.2.1 (π k) (q.2.2 p) x) (Λ.branch t u k p x)

/-- Along `l` the branches `k a` of the maps `b a` and their labels **tend to** the branch `k₀` of
`u`, off `P`. -/
def IsBranchLimit {ι : Type*} (l : Filter ι) (t : ℝ) {u : BareMap L} (P : Finset u.carrier)
    (b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier) (k : ι → Fin Λ.number)
    (k₀ : Fin Λ.number) : Prop :=
  ∀ O, IsOpen O → ↑P ⊆ O → ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∉ O,
    ‖D.label (b a).1 (b a).2.1 (k a) ((b a).2.2 p) - D.label t u k₀ p‖ ≤ ε ∧ ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (Λ.branch (b a).1 (b a).2.1 (k a) ((b a).2.2 p) x)
        (Λ.branch t u k₀ p x)

variable {Λ D} {ι : Type*} {l : Ultrafilter ι} {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
  {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}

/-- Along an ultrafilter the order of the branches is fixed. -/
theorem IsLabelledBy.exists_perm (hD : Λ.IsLabelledBy D) (hσ : (σ t).IsTamed (J t))
    (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) : ∃ π : Equiv.Perm (Fin Λ.number),
      ∀ k, Λ.IsBranchLimit D l t P b (fun _ => π k) k := by
  by_contra! h
  simp only [IsBranchLimit, not_forall] at h
  choose k O hO hP K hK ε hε h using h
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' > 0, ∀ π, ε' ≤ ε π := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ π, r ≤ ε π := eventually_all.2 fun π =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε π))
    obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  have h1 := hb.eventually (hD t u P (⋂ π, O π) (isOpen_iInter_of_finite hO) (subset_iInter hP)
    (⋃ π, K π) (isCompact_iUnion hK) ε' hε')
  obtain ⟨a, ⟨π, hπ⟩, ha⟩ :=
    (h1.and (eventually_all.2 fun π => Ultrafilter.eventually_not.2 (h π))).exists
  refine ha π fun p hp => ?_
  have h2 := hπ (k π) p fun h => hp (mem_iInter.1 h _)
  exact ⟨h2.1.trans (hεε _), fun x hx => isWithin_mono hσ hε'.le (hεε _)
    (h2.2 x (mem_iUnion.2 ⟨_, hx⟩))⟩

/-- Branches along an ultrafilter of maps have a limit. -/
theorem IsLabelledBy.exists_isBranchLimit (hD : Λ.IsLabelledBy D) (hσ : (σ t).IsTamed (J t))
    (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) (k : ι → Fin Λ.number) :
    ∃ k₀, Λ.IsBranchLimit D l t P b k k₀ := by
  obtain ⟨π, hπ⟩ := hD.exists_perm hσ hb
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, ∀ᶠ a in l, k a = k₁ := by
    obtain ⟨k₁, -, hk₁⟩ := (Ultrafilter.finite_biUnion_mem_iff (finite_univ (α := Fin Λ.number))
      (s := fun j => {a | k a = j})).1 (Filter.univ_mem' fun a => mem_biUnion (mem_univ (k a)) rfl)
    exact ⟨k₁, hk₁⟩
  refine ⟨π.symm k₁, fun O hO hP K hK ε hε => ?_⟩
  filter_upwards [hπ (π.symm k₁) O hO hP K hK ε hε, hk₁] with a ha hka
  rw [π.apply_symm_apply] at ha
  rwa [hka]

/-- Labels belong to the family if this is so along ultrafilters. -/
theorem isLabelledBy_of_exists_perm
    (h : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier)
      (l : Ultrafilter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)),
      ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P → ∃ π : Equiv.Perm (Fin Λ.number),
        ∀ k, Λ.IsBranchLimit D l t P id (fun _ => π k) k) : Λ.IsLabelledBy D := by
  refine fun t u P O hO hP K hK ε hε => mem_iff_ultrafilter.2 fun l hl => ?_
  obtain ⟨π, hπ⟩ := h t u P l hl
  exact (eventually_all.2 fun k => hπ k O hO hP K hK ε hε).mono fun q hq => ⟨π, hq⟩

end BareCurves.Family
