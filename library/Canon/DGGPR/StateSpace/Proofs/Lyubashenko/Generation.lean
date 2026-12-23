import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Lemmas.FurtherTheory.HandleCycles.Pattern

/-!
# The twists about the cycles of the handles generate the mapping class group

Among the cycles of the handles of a closed surface are the curves of Humphries' generators.  So a
homomorphism out of the mapping class group is known from its values at the twists about them.

## Main results

* `FurtherTheory.IsHandleCycles.closure_twists_eq_top`: the twists generate.
* `FurtherTheory.IsHandleCycles.monoidHom_ext`: homomorphisms that agree on the twists are equal.
-/

open Set Surface BordismPresentation.Generation
open scoped Manifold ContDiff

namespace FurtherTheory.IsHandleCycles

/-- The cycles `d k` and `b k` of the handles and the cycles `a k` between them cross in the pattern
of Humphries' curves. -/
theorem isHandleCurves_nat {S : Type*} [TopologicalSpace S] {n : ℕ} {U : Set S}
    {a b d e : Fin (n + 1) → Set S} (h : IsHandleCycles U a b d e) :
    BordismPresentation.Generation.IsHandleCurves (n + 1) (fun i => d (Fin.ofNat (n + 1) i))
      (fun i => b (Fin.ofNat (n + 1) i)) fun i => a (Fin.ofNat (n + 1) (i + 1)) := by
  have hc := h.isHandleCurves
  have hne : ∀ i < n + 1, ∀ j < n + 1, i ≠ j → Fin.ofNat (n + 1) i ≠ Fin.ofNat (n + 1) j :=
    fun i hi j hj hij h' => hij <| by
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val h'
  have hs : ∀ i (hi : i + 1 < n + 1), Fin.ofNat (n + 1) i = (⟨i, by omega⟩ : Fin n).castSucc ∧
      Fin.ofNat (n + 1) (i + 1) = (⟨i, by omega⟩ : Fin n).succ := fun i hi =>
    ⟨Fin.ext (Nat.mod_eq_of_lt (by omega)), Fin.ext (Nat.mod_eq_of_lt hi)⟩
  exact {
    isSimpleClosedCurve_a := fun i _ => (hc.isSimpleClosedCurve_ab _).1
    isSimpleClosedCurve_b := fun i _ => (hc.isSimpleClosedCurve_ab _).2
    isSimpleClosedCurve_v := fun i hi => (hs i hi).2 ▸ hc.isSimpleClosedCurve_c _
    crossOnce_ab := fun i _ => hc.crossOnce_ab _
    crossOnce_bv := fun i hi => by
      simpa only [(hs i hi).1, (hs i hi).2] using (hc.crossOnce_cb ⟨i, by omega⟩).1.symm
    crossOnce_vb := fun i hi => (hs i hi).2 ▸ (hc.crossOnce_cb ⟨i, by omega⟩).2
    disjoint_aa := fun i hi j hj hij => (hc.disjoint_handles _ _ (hne i hi j hj hij)).1
    disjoint_ab := fun i hi j hj hij => (hc.disjoint_handles _ _ (hne i hi j hj hij)).2.1
    disjoint_av := fun i _ j hj => (hs j hj).2 ▸ ((hc.disjoint_c ⟨j, by omega⟩).1 _).1.symm
    disjoint_bb := fun i hi j hj hij => (hc.disjoint_handles _ _ (hne i hi j hj hij)).2.2.1
    disjoint_bv := fun i hi j hj h1 h2 => (hs j hj).2 ▸ ((hc.disjoint_c ⟨j, by omega⟩).2 _
      ((hs j hj).1 ▸ hne i hi j (by omega) h1) ((hs j hj).2 ▸ hne i hi (j + 1) hj h2)).symm
    disjoint_vv := fun i hi j hj hij => by
      simpa only [(hs i hi).2, (hs j hj).2] using
        hc.disjoint_cc ⟨i, by omega⟩ ⟨j, by omega⟩ fun h' => hij (congrArg Fin.val h') }

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {n : ℕ} {o : Manifold.Orientation (𝓡 2) S} {U : Set S}
  {a b d e : Fin (n + 1) → Set S}

/-- **The twists about the cycles of the handles generate** the mapping class group. -/
theorem closure_twists_eq_top (h : IsHandleCycles U a b d e)
    {α β δ : Fin (n + 1) → Mod o (∅ : Set S)} (hα : ∀ k, IsDehnTwist o ∅ (a k) (α k))
    (hβ : ∀ k, IsDehnTwist o ∅ (b k) (β k)) (hδ : ∀ k, IsDehnTwist o ∅ (d k) (δ k)) :
    Subgroup.closure (range α ∪ range β ∪ range δ) = ⊤ := by
  have hS : IsOfType S (n + 1) 0 0 := h.isHandleCurves.isOfType
  have := hS.connectedSpace
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hc := h.isHandleCurves_nat.isHumphriesSystem fun x =>
    ⟨(chartAt _ x).trans L.toOpenPartialHomeomorph, by simp⟩
  have hτ : ∀ i ∈ humphriesIndices (n + 1), ∃ t ∈ range α ∪ range β ∪ range δ,
      IsDehnTwist o ∅ (humphriesChain (fun i => d (Fin.ofNat (n + 1) i))
        (fun i => b (Fin.ofNat (n + 1) i)) (fun i => a (Fin.ofNat (n + 1) (i + 1))) i) t := by
    intro i hi
    obtain ⟨j, -, -, he⟩ | ⟨j, -, -, he⟩ | ⟨j, -, -, he⟩ :=
      BordismPresentation.Generation.IsHandleCurves.label_cases
        (a := fun i => d (Fin.ofNat (n + 1) i)) (b := fun i => b (Fin.ofNat (n + 1) i))
        (v := fun i => a (Fin.ofNat (n + 1) (i + 1))) hi <;> rw [he]
    exacts [⟨_, .inr ⟨_, rfl⟩, hδ _⟩, ⟨_, .inl (.inr ⟨_, rfl⟩), hβ _⟩,
      ⟨_, .inl (.inl ⟨_, rfl⟩), hα _⟩]
  choose! τ hmem hτ using hτ
  rw [eq_top_iff, ← DehnLickorish.closure_twists_eq_top ⟨o, hS⟩ (by omega) hc hτ]
  exact Subgroup.closure_mono (image_subset_iff.2 hmem)

/-- A homomorphism from the mapping class group is known from its values at the twists about the
cycles `a k`, `b k` and `d k` of the handles. -/
theorem monoidHom_ext (h : IsHandleCycles U a b d e) {G : Type*} [Group G]
    {ρ ρ' : Mod o (∅ : Set S) →* G}
    (ha : ∀ k, ∃ t, IsDehnTwist o ∅ (a k) t ∧ ρ t = ρ' t)
    (hb : ∀ k, ∃ t, IsDehnTwist o ∅ (b k) t ∧ ρ t = ρ' t)
    (hd : ∀ k, ∃ t, IsDehnTwist o ∅ (d k) t ∧ ρ t = ρ' t) : ρ = ρ' := by
  choose α hα hα' using ha
  choose β hβ hβ' using hb
  choose δ hδ hδ' using hd
  refine MonoidHom.eq_of_eqOn_dense (h.closure_twists_eq_top hα hβ hδ) ?_
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  exacts [hα' k, hβ' k, hδ' k]

end FurtherTheory.IsHandleCycles
