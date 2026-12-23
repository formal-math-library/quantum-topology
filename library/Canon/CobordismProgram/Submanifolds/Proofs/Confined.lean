import Canon.CobordismProgram.Submanifolds.Proofs.Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Submanifolds confined in the last coordinates

A family of submanifolds of `ℝ^N` is confined from the coordinate `k` on when, locally uniformly
in the parameter, bounds on the first `k` coordinates bound all others.  The families of closed
confined submanifolds form the class whose space is Galatius and Randal-Williams' `ψ(N, k)`: for
`k = 0` compact submanifolds, for `k ≥ N` all closed ones.

## Main definitions

* `CobordismProgram.Submanifolds.IsConfined`: confined families.
* `CobordismProgram.Submanifolds.confinedClass`: the class of closed confined families.
* `CobordismProgram.Submanifolds.confinedSpace`: its space.

## Main results

* `CobordismProgram.Submanifolds.IsConfined.isCompact_inter`: the part of a confined family over
  a compact set of parameters and of first coordinates is compact.
* `CobordismProgram.Submanifolds.isConfined_of_le`: from `k ≥ N` every family is confined.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {P P' : Type*} [TopologicalSpace P]
  [TopologicalSpace P'] {k : ℕ} {v : P → Member D}

/-- The first `k` coordinates have absolute value at most `R`. -/
def InWindow (k : ℕ) (R : ℝ) (e : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ i : Fin N, (i : ℕ) < k → |e i| ≤ R

/-- Locally uniformly in the parameter, bounded first `k` coordinates give bounded members. -/
def IsConfined (k : ℕ) (v : P → Member D) : Prop :=
  ∀ (s₀ : P) (R : ℝ), ∃ C : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ e ∈ carrier (v s), InWindow k R e →
    ∀ i : Fin N, k ≤ i → |e i| ≤ C

/-- Confinement pulls back. -/
theorem IsConfined.comp (hv : IsConfined k v) (φ : C(P', P)) : IsConfined k (v ∘ φ) :=
  fun s₀ R ↦ by
    obtain ⟨C, hC⟩ := hv (φ s₀) R
    exact ⟨C, φ.continuous.continuousAt.eventually hC⟩

/-- Confinement is local for finite closed covers. -/
theorem IsConfined.of_closedCover {ι : Type*} [Finite ι] (C : ι → Set P) (hC : ∀ j, IsClosed (C j))
    (hcov : ∀ s, ∃ j, s ∈ C j) (hv : ∀ j, IsConfined k fun s : C j ↦ v s) : IsConfined k v := by
  classical
  intro s₀ R
  cases nonempty_fintype ι
  choose c hc using fun (j : ι) (h : s₀ ∈ C j) ↦ hv j ⟨s₀, h⟩ R
  let B : ι → ℝ := fun j ↦ if h : s₀ ∈ C j then |c j h| else 0
  have hB : ∀ j, 0 ≤ B j := fun j ↦ by
    by_cases h : s₀ ∈ C j <;> simp [B, h]
  refine ⟨∑ j, B j, ?_⟩
  have h₁ : ∀ j, ∀ᶠ s in 𝓝 s₀, s ∈ C j → ∀ e ∈ carrier (v s), InWindow k R e →
      ∀ i : Fin N, k ≤ i → |e i| ≤ B j := fun j ↦ by
    by_cases h : s₀ ∈ C j
    · have h₂ := hc j h
      rw [nhds_subtype_eq_comap, eventually_comap] at h₂
      filter_upwards [h₂] with s hs hsC e he hR i hi
      simpa [B, h] using (hs ⟨s, hsC⟩ rfl e he hR i hi).trans (le_abs_self (c j h))
    · filter_upwards [(hC j).isOpen_compl.mem_nhds h] with s hs hsC
      exact absurd hsC hs
  filter_upwards [eventually_all.2 h₁] with s hs e he hR i hi
  obtain ⟨j, hj⟩ := hcov s
  exact (hs j hj e he hR i hi).trans (Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ j))

/-- Confined from `k` on is confined from `k'` on, for `k ≤ k'`. -/
theorem IsConfined.mono (hv : IsConfined k v) {k' : ℕ} (h : k ≤ k') : IsConfined k' v :=
  fun s₀ R ↦ by
    obtain ⟨C, hC⟩ := hv s₀ R
    refine ⟨C, hC.mono fun s hs e he hR i hi ↦ ?_⟩
    exact hs e he (fun j hj ↦ hR j (hj.trans_le h)) i (h.trans hi)

/-- With no coordinate left to bound every family is confined. -/
theorem isConfined_of_le (h : N ≤ k) (v : P → Member D) : IsConfined k v := fun _ _ ↦
  ⟨0, Eventually.of_forall fun _ _ _ _ i hi ↦ absurd (h.trans hi) (not_le.2 i.2)⟩

variable {d : ℕ}

/-- The part of a closed confined family over a compact set of parameters, within bounds on the
first coordinates, is compact. -/
theorem IsConfined.isCompact_inter (hv : IsConfined k v) (hv' : IsFamily D d univ v)
    {K : Set P} (hK : IsCompact K) (hK' : IsClosed K) (R : ℝ) :
    IsCompact {p ∈ familyGraph v | p.2 ∈ K ∧ InWindow k R p.1} := by
  choose C hC using fun s₀ ↦ hv s₀ R
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun s₀ ↦ {s | ∀ e ∈ carrier (v s), InWindow k R e →
    ∀ i : Fin N, k ≤ i → |e i| ≤ C s₀}) fun s₀ _ ↦ hC s₀
  set B : ℝ := |R| + ∑ s₀ ∈ t, |C s₀|
  have hB : 0 ≤ ∑ s₀ ∈ t, |C s₀| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let box : Set (EuclideanSpace ℝ (Fin N)) := {e | ∀ i, |e i| ≤ B}
  have hbox : IsCompact box := by
    have h : box = (EuclideanSpace.equiv (Fin N) ℝ).symm '' (univ.pi fun _ ↦ Icc (-B) B) := by
      ext e
      refine ⟨fun he ↦ ⟨EuclideanSpace.equiv (Fin N) ℝ e, fun i _ ↦ abs_le.1 (he i),
        (EuclideanSpace.equiv (Fin N) ℝ).symm_apply_apply e⟩, ?_⟩
      rintro ⟨f, hf, rfl⟩ i
      exact abs_le.2 (hf i trivial)
    rw [h]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (ContinuousLinearEquiv.continuous _)
  refine (hbox.prod hK).of_isClosed_subset ?_ ?_
  · have hw : IsClosed {p : EuclideanSpace ℝ (Fin N) × P | InWindow k R p.1} := by
      simp only [InWindow, ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le
        (((PiLp.continuous_apply 2 _ i).comp continuous_fst).abs) continuous_const
    exact (isClosed_of_closure_subset fun p hp ↦ hv'.isClosed p hp trivial).inter
      ((hK'.preimage continuous_snd).inter hw)
  · rintro p ⟨hp, hpK, hpR⟩
    refine ⟨fun i ↦ ?_, hpK⟩
    by_cases hi : (i : ℕ) < k
    · exact ((hpR i hi).trans (le_abs_self R)).trans (le_add_of_nonneg_right hB)
    · obtain ⟨s₀, hs₀, hp₀⟩ : ∃ s₀ ∈ t, p.2 ∈ {s | ∀ e ∈ carrier (v s), InWindow k R e →
          ∀ i : Fin N, k ≤ i → |e i| ≤ C s₀} := by
        simpa using ht hpK
      refine ((hp₀ p.1 hp hpR i (not_lt.1 hi)).trans (le_abs_self _)).trans ?_
      exact (Finset.single_le_sum (fun s _ ↦ abs_nonneg (C s)) hs₀).trans
        (le_add_of_nonneg_left (abs_nonneg R))

/-- The class of closed families confined from `k` on. -/
def confinedClass (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k : ℕ) : FamilyClass
    (Member D) where
  IsMember v := IsFamily D d univ v ∧ IsConfined k v
  comp hv φ := ⟨hv.1.comp φ, hv.2.comp φ⟩
  glue C hC hcov hv := ⟨IsFamily.of_closedCover C hC hcov fun j ↦ (hv j).1,
    IsConfined.of_closedCover C hC hcov fun j ↦ (hv j).2⟩

/-- The space of closed submanifolds of `ℝ^N` confined from `k` on. -/
def confinedSpace (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k : ℕ) : SSet.{0} :=
  (confinedClass D d k).space

/-- The empty family is confined. -/
theorem isMember_confinedClass_empty {Q : Type} [TopologicalSpace Q] :
    (confinedClass D d k).IsMember fun _ : Q ↦ emptyMember D :=
  ⟨IsFamily.empty, fun _ _ ↦ ⟨0, Eventually.of_forall fun _ e he ↦ by
    simp [carrier_emptyMember] at he⟩⟩

end CobordismProgram.Submanifolds
