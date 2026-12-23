/-
Admissibility bounds the non-negative domains, shifted by constants.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.PositiveOrder
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness

/-!
# Shifted domains in an admissible diagram

In an admissible diagram two classes with the same ends and the same multiplicities at the
basepoints have one domain when that of one is nowhere below that of the other, and only finitely
many functions that are nowhere negative and have given values at the basepoints are domains of
classes between two generators shifted by constants.

## Main results

* `FloerAnalysis.PointedDiagram.eqOn_of_isDomain_of_le`: comparable domains are equal.
* `FloerAnalysis.PointedDiagram.exists_shifted_domain_bound`: the bound.
-/

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- **Comparable domains are equal.**  In an admissible diagram two classes with the same ends
and the same multiplicities at the basepoints, the domain of one nowhere below that of the other,
have equal domains. -/
theorem eqOn_of_isDomain_of_le (hadm : D.IsAdmissible)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f')
    (hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p ≤ f' p)
    (hw : ∀ m, f (D.w m) = f' (D.w m)) :
    EqOn f f' (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun p hp => by
  have := eq_zero_of_nonneg_domain_loop hadm (D.isPeriodicDomain_sub hf hf' hw)
    (f := f' - f) (fun _ _ => rfl) (fun q hq => sub_nonneg.2 (hle q hq)) p hp
  simp only [Pi.sub_apply] at this
  linarith

/-- **The bound.**  In an admissible diagram the domains of classes between two generators,
shifted by constants, that are nowhere negative and have given values at the basepoints are
bounded. -/
theorem exists_shifted_domain_bound (hadm : D.IsAdmissible) (x y : D.Generator)
    (n : Fin D.k → ℤ) :
    ∃ L : ℕ, ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (e : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p + e) →
      (∀ i, f (D.w i) + e = n i) →
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p + e ≤ (L : ℤ) := by
  obtain ⟨R, hRfin, -, hRoff, hR⟩ := Diag.exists_finite_meetsEveryRegion D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (W := (∅ : Set D.Surface)) finite_empty (empty_disjoint _)
  have hRo : ∀ z ∈ R, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun z hz h =>
    Set.disjoint_left.1 hRoff hz (by rwa [iUnion_union_distrib])
  have hcirc : Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper =
      ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_union_distrib]
    rfl
  let κ := {g : R → ℤ // ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1) (f : D.Surface → ℤ) (e : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ z ∈ R, 0 ≤ f z + e) ∧ (∀ i, f (D.w i) + e = n i) ∧ g = fun z : R => f z.1 + e}
  choose φ f e hf hpos hwn hg using fun g : κ => g.2
  have : Finite R := hRfin.to_subtype
  have hκ : Finite κ := by
    refine finite_of_nonneg_domain (b := range D.w) hRfin (hcirc ▸ hRoff) hR hadm
      (fun g p => f g p + e g) (fun g g' => ?_) hpos fun g => ?_
    · have h := IsDomain.isPeriodicDomain_sub (fun i => (D.isClosed_circles i).1)
        (fun i => (D.isClosed_circles i).2) (hf g) (hf g') (B := ∅) (by simp)
      refine ⟨fun p hp q hq => ?_, ?_, fun p hp c hc q hq => ?_⟩
      · have := h.1 p hp q hq
        simp only [Pi.sub_apply] at this ⊢
        linarith
      · rintro _ ⟨i, rfl⟩
        simp only [Pi.sub_apply]
        linarith [hwn g i, hwn g' i]
      · have h' := h.2.2 p hp c hc q hq
        simp only [Pi.sub_apply,
          Manifold3.sum_neg_one_pow_mul_quarter fun j => f g' (q j) - f g (q j)] at h'
        simp only [Pi.sub_apply,
          Manifold3.sum_neg_one_pow_mul_quarter fun j => f g' (q j) + e g' - (f g (q j) + e g)]
        linarith
    · refine (finite_singleton g).subset fun g' hg' => Subtype.ext ?_
      rw [hg g', hg g]
      exact funext fun z => hg' z.2
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : κ × R => (q.1.1 q.2).toNat
  refine ⟨L, fun ψ h m hh hnn hw p hp => ?_⟩
  obtain ⟨z, hz, hzp⟩ := hR p (by rw [offCurves_eq] at hp; exact hp)
  rw [← hh.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) hp (show z ∈ connectedComponentIn
      (offCurves (range ∘ D.lower) (range ∘ D.upper)) p by rw [offCurves_eq]; exact hzp)]
  exact (Int.self_le_toNat _).trans (Nat.cast_le.2 (hL (⟨fun z : R => h z.1 + m, ψ, h, m, hh,
    fun z hz => hnn z (hRo z hz), hw, rfl⟩, ⟨z, hz⟩)))

end FloerAnalysis.PointedDiagram
