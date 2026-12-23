/-
Observables that stay away from a compact set along the linearised flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Supports that stay away from a compact set

Along the linearised flow a series of functionals whose supports have no point in a large enough
compact set has at every time supports without points in a given one.  So the linearised flow is
local in the observable.

## Main results

* `BVTheory.exists_avoids`: the supports of observables stay away from a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {M : Type u} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [LocallyCompactSpace M] {E : FieldBundle n M} {S : Set (Fin 2 → M)} {A : Series E}

/-- **Observables stay away from a compact set** along the linearised flow if they start away from a
large enough one, uniformly in the time, in the interactions with supports among those of a given
one and in the kernels supported in one proper set. -/
theorem exists_avoids
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (S ∩ {x | x j ∈ C}))
    (hA : ∀ i k, HasProperSupport (A i k)) (a : ℕ × ℕ) {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ η : ℝ → Series E,
      (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      (∀ t i k, IsDistribution (η t i k)) →
      (∀ i m, seriesRank (i, m) ≤ seriesRank a → 0 < m → ∀ w : Kernel E m, IsTestKernel w →
        ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
          (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
      (∀ b : ℕ × ℕ, seriesRank b ≤ seriesRank a → ∀ x ∈ distSupport (η 0 b.1 b.2), ∀ p, x p ∉ L) →
      ∀ t, ∀ x ∈ distSupport (η t a.1 a.2), ∀ p, x p ∉ K := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r → ∀ {K : Set M}, IsCompact K →
      ∃ L, IsCompact L ∧ ∀ P : Kernel E 2, tsupport P ⊆ S → ∀ γ η : ℝ → Series E,
        (∀ b : ℕ × ℕ, distSupport (γ 0 b.1 b.2) ⊆ distSupport (A b.1 b.2)) →
        (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        (∀ t i k, IsDistribution (η t i k)) →
        (∀ i m, seriesRank (i, m) ≤ seriesRank a → 0 < m → ∀ w : Kernel E m, IsTestKernel w →
          ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
            (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
        (∀ b : ℕ × ℕ, seriesRank b ≤ seriesRank a → ∀ x ∈ distSupport (η 0 b.1 b.2), ∀ p,
          x p ∉ L) →
        ∀ t, ∀ x ∈ distSupport (η t a.1 a.2), ∀ p, x p ∉ K from this _ a rfl hK
  clear! a K
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr K hK
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (2 * a.1 + a.2 + 1)
  choose Lg hLg hconf using fun b : {b : ℕ × ℕ // b ∈ s₁} =>
    exists_confined_flow hP b.1 (fun c _ => hA c.1 c.2) hK₁
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset (isCompact_iUnion hLg)
  obtain ⟨L₂, hL₂, hPL⟩ := exists_isConfinedOver hP hL₁
  obtain ⟨s₀, hs₀⟩ := exists_finset_weight_le (2 * a.1 + a.2)
  have : Finite {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} :=
    Set.Finite.to_subtype (s₀.finite_toSet.subset fun _ hb => hb.1)
  choose Lb hLb hb using fun b : {b : ℕ × ℕ // b ∈ s₀ ∧ seriesRank b < seriesRank a} =>
    ih (seriesRank b.1) (hr ▸ b.2.2) b.1 rfl (hK₁.union hL₂)
  refine ⟨K₁ ∪ ⋃ b, Lb b, hK₁.union (isCompact_iUnion hLb),
    fun P hPS γ η hγ0 hγ hdγ hη hdη hη₀ t => ?_⟩
  have hlow : ∀ b : ℕ × ℕ, seriesRank b < seriesRank a → ∀ t, ∀ x ∈ distSupport (η t b.1 b.2),
      ∀ p, x p ∉ K₁ ∪ L₂ := fun b hba =>
    have hw := weight_le_of_seriesRank_lt hba
    hb ⟨b, hs₀ b hw, hba⟩ P hPS γ η hγ0 hγ hdγ hη (fun i m h => hdη i m (h.trans hba.le))
      fun b' hb' x hx p hp => hη₀ b' (hb'.trans hba.le) x hx p (.inr (mem_iUnion_of_mem _ hp))
  obtain ⟨i, m⟩ := a
  intro x hx p hp
  refine notMem_distSupport (W := (fun z : Fin m → M => z p) ⁻¹' interior K₁)
    (isOpen_interior.preimage (continuous_apply p)) (hKK₁ hp) (fun w hw hsupp => ?_) hx
  have hwK : ∀ z ∈ tsupport w, z p ∈ K₁ := fun z hz => interior_subset (hsupp hz)
  have h0 : η 0 i m w = 0 := (hη 0 i m).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun z hz hzF => hη₀ (i, m) le_rfl z hzF p (.inl (hwK z hz)))
  rw [← h0]
  refine eq_apply_zero_of_hasDerivAt_zero (f := fun t => η t i m w) (fun t => ?_) t
  convert hdη i m le_rfl (Fin.pos p) w hw t using 1
  have hc : hbarShift (fun _ => contract P) (η t) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · have hlt : seriesRank (i, 2 + m) < seriesRank (i + 1, m) :=
        seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩)
      exact contract_eq_zero (hη t i (2 + m)) P fun x hx _ hxw =>
        hlow (i, 2 + m) hlt t x hx (Fin.natAdd 2 p) (.inl (hwK _ hxw))
  have hx' : seriesCross P (γ t) (η t) i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases (hγ t).eq_zero_or_weight i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero ((hγ t).isDistribution _ _) (hη t _ _) P
      (isOpen_setOf_confined hK₁.isClosed (isOpen_interior (s := L₁)))
      (fun x hx => (hconf ⟨(i₁, 1 + k), hs₁ _ (by simp only; omega)⟩ P hPS γ hγ0
        (fun t => (hγ t).isDistribution) (fun t => (hγ t).eq_zero_or_weight) hdγ t).mono
        ((subset_iUnion Lg _).trans hLL₁) x hx)
      fun x hx y hy q q' hqq z hz' hmem => ?_
    have hzp : z p ∈ K₁ := hwK z (tsupport_castKernel_subset _ _ hz')
    rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
    · have hxq : x q ∈ L₁ := interior_subset (hx q₀ (hq₀ ▸ hzp) q)
      exact hlow (i₂, 1 + l) hlt₂ t y hy q' (.inr (hqq.elim (fun h => hPL _ (hPS h) 0 hxq 1)
        fun h => hPL _ (hPS h) 1 hxq 0))
    · exact hlow (i₂, 1 + l) hlt₂ t y hy q₀ (.inl (hq₀ ▸ hzp))
  rw [hc, hx', add_zero]

end BVTheory
