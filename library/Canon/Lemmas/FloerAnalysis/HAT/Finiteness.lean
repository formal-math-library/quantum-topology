/-
In an admissible diagram only finitely many classes of non-negative domain carry holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CosetFiniteness
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Finiteness of the classes that enter the hat differential

A domain is a function on the surface that is constant on every region.  When finitely many
marked points meet every region, a domain is its values at these points.  In an admissible
diagram the periodic domains that avoid the basepoints have no non-zero non-negative element, so
only finitely many non-negative domains differ from each other by such periodic domains
(Ozsváth and Szabó, Lemma 4.13).  Hence a family of classes with non-negative domains is finite
as soon as finitely many of its members have any given domain.

## Main results

* `Manifold3.IsPeriodicDomain` is closed under differences: `FloerAnalysis.periodicDomains`.
* `FloerAnalysis.eqOn_of_eqOn_marked`: a domain is determined by its values at the marked points.
* `FloerAnalysis.finite_of_nonneg_domain`: the finiteness.
-/

open Set HeegaardFloer Manifold3

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S]

/-- The periodic domains of a surface that avoid the points of `b`, as a group of functions. -/
def periodicDomains (T A A' b : Set S) : AddSubgroup (S → ℤ) where
  carrier := {φ | IsPeriodicDomain T A A' b φ}
  add_mem' := by
    rintro φ ψ ⟨hφ, hφb, hφc⟩ ⟨hψ, hψb, hψc⟩
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩
    · simp [hφ x hx y hy, hψ x hx y hy]
    · simp [hφb y hy, hψb y hy]
    · simp [mul_add, Finset.sum_add_distrib, hφc p hp c hc q hq, hψc p hp c hc q hq]
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  neg_mem' := by
    rintro φ ⟨hφ, hφb, hφc⟩
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩
    · simp [hφ x hx y hy]
    · simp [hφb y hy]
    · simp [Finset.sum_neg_distrib, hφc p hp c hc q hq]

/-- Membership in the group of periodic domains. -/
theorem mem_periodicDomains {T A A' b : Set S} {φ : S → ℤ} :
    φ ∈ periodicDomains T A A' b ↔ IsPeriodicDomain T A A' b φ :=
  Iff.rfl

variable {d : ℕ} {a c : Fin d → Circle → S} {B : Set S}

omit [TopologicalSpace S] in
/-- The complement of the curves of two families, written for regions and for periodic domains. -/
theorem univ_diff_circleSet (a c : Fin d → Circle → S) :
    univ \ (circleSet a ∪ circleSet c) =
      (⋃ k, (range ∘ a) k ∪ (range ∘ c) k)ᶜ := by
  rw [compl_eq_univ_sdiff, circleSet, circleSet, iUnion_union_distrib]
  rfl

/-- Two functions constant on the regions that agree at the marked points agree off the curves. -/
theorem eqOn_of_eqOn_marked (hB : MeetsEveryRegion (range ∘ a) (range ∘ c) B) {f g : S → ℤ}
    (hf : ∀ x ∈ univ \ (circleSet a ∪ circleSet c),
      ∀ y ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x, f y = f x)
    (hg : ∀ x ∈ univ \ (circleSet a ∪ circleSet c),
      ∀ y ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x, g y = g x)
    (h : EqOn f g B) : EqOn f g (univ \ (circleSet a ∪ circleSet c)) := by
  intro x hx
  have hx' := hx
  rw [univ_diff_circleSet] at hx'
  obtain ⟨z, hzB, hz⟩ := hB x hx'
  rw [← univ_diff_circleSet] at hz
  rw [← hf x hx z hz, ← hg x hx z hz]
  exact h hzB

/-- A function constant on the regions that is non-negative at the marked points is non-negative
off the curves. -/
theorem nonneg_of_nonneg_marked (hB : MeetsEveryRegion (range ∘ a) (range ∘ c) B) {f : S → ℤ}
    (hf : ∀ x ∈ univ \ (circleSet a ∪ circleSet c),
      ∀ y ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x, f y = f x)
    (h : ∀ z ∈ B, 0 ≤ f z) : ∀ x ∈ univ \ (circleSet a ∪ circleSet c), 0 ≤ f x := by
  intro x hx
  have hx' := hx
  rw [univ_diff_circleSet] at hx'
  obtain ⟨z, hzB, hz⟩ := hB x hx'
  rw [← univ_diff_circleSet] at hz
  rw [← hf x hx z hz]
  exact h z hzB

/-- **Finiteness from admissibility.**  A family of classes with domains that are non-negative at
the marked points and differ by periodic domains avoiding the basepoints is finite when finitely
many of its members have each given domain.  The marked points are finitely many, lie off the
curves and meet every region; the basepoints are among them. -/
theorem finite_of_nonneg_domain {κ : Type*} {b : Set S} (hBfin : B.Finite)
    (hBoff : Disjoint B (circleSet a ∪ circleSet c))
    (hB : MeetsEveryRegion (range ∘ a) (range ∘ c) B)
    (hadm : IsAdmissibleDiagram univ a c b) (dom : κ → S → ℤ)
    (hdiff : ∀ φ φ', IsPeriodicDomain univ (circleSet a) (circleSet c) b (dom φ' - dom φ))
    (hpos : ∀ φ, ∀ z ∈ B, 0 ≤ dom φ z)
    (hfib : ∀ φ, {φ' | EqOn (dom φ') (dom φ) B}.Finite) : Finite κ := by
  have : Finite B := hBfin.to_subtype
  let res : (S → ℤ) →+ (B → ℤ) :=
    AddMonoidHom.mk' (fun f z => f z) fun _ _ => rfl
  have hP : ∀ D ∈ (periodicDomains univ (circleSet a) (circleSet c) b).map res,
      0 ≤ D → D = 0 := by
    rintro _ ⟨f, hf, rfl⟩ h0
    have hf' := mem_periodicDomains.1 hf
    have hz := hadm f hf' (nonneg_of_nonneg_marked hB hf'.1 fun z hz => h0 ⟨z, hz⟩)
    funext z
    exact hz z.1 ⟨mem_univ _, fun h => Set.disjoint_left.1 hBoff z.2 h⟩
  have hfin : {φ : κ | (0 : B → ℤ) ≤ res (dom φ)}.Finite := by
    refine finite_preimage_bounded_below hP 0 (fun φ => res (dom φ))
      (fun φ φ' => ⟨dom φ' - dom φ, hdiff φ φ', map_sub res _ _⟩) fun D => ?_
    rcases ({φ : κ | res (dom φ) = D}).eq_empty_or_nonempty with h | ⟨φ, hφ⟩
    · rw [h]
      exact finite_empty
    · refine (hfib φ).subset fun φ' hφ' z hz => ?_
      exact congrFun ((show res (dom φ') = D from hφ').trans (show D = res (dom φ) from hφ.symm))
        ⟨z, hz⟩
  exact Set.finite_univ_iff.1 (hfin.subset fun φ _ z => hpos φ z.1 z.2)

end FloerAnalysis
