/-
Points whose total vanishes on periodic domains lie off the curves, and they give levels.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Levels
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Levels from a total that vanishes on periodic domains

A finite set `z` of points whose total multiplicity is zero on every periodic domain avoiding the
basepoints lies off the curves: the function that is one at a point of a curve and zero elsewhere
is such a domain.  If moreover the domain of every class from a generator to itself, less the
common multiplicity at the basepoints, is periodic, then the total at `z` is the difference of a
level on the generators.

## Main results

* `FloerAnalysis.notMem_of_vanishes_periodic`: the points of `z` lie off the curves.
* `FloerAnalysis.exists_level_of_periodic`: the level.
-/

open scoped Manifold ContDiff

open HeegaardFloer Manifold3 Set

namespace FloerAnalysis

/-- A finite set on which every periodic domain avoiding `b` has total zero is off the curves. -/
theorem notMem_of_vanishes_periodic {S : Type*} [TopologicalSpace S] {A A' b : Set S}
    (hb : Disjoint b (A ∪ A')) {z : Finset S}
    (h : ∀ P, IsPeriodicDomain univ A A' b P → ∑ p ∈ z, P p = 0) :
    ∀ p ∈ z, p ∉ A ∪ A' := by
  classical
  intro p hp hmem
  refine one_ne_zero (α := ℤ) ?_
  have hP : IsPeriodicDomain univ A A' b fun y => if y = p then (1 : ℤ) else 0 := by
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun r _ c hc q hq => ?_⟩
    · have hx' : x ≠ p := fun e => hx.2 (e ▸ hmem)
      have hy' : y ≠ p := fun e => (connectedComponentIn_subset _ _ hy).2 (e ▸ hmem)
      simp [hx', hy']
    · have : y ≠ p := fun e => Set.disjoint_left.1 hb hy (e ▸ hmem)
      simp [this]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have : q j ≠ p := fun e => (hc.cornerSet_subset j (hq j)).2 (e ▸ hmem)
      simp [this]
  simpa [hp] using h _ hP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b : Fin d → Circle → S} {w : Fin k → S}

/-- **Levels exist.**  If the total at `z` vanishes on the periodic domains avoiding the
basepoints, and the domain of every class from a generator to itself with one multiplicity `c` at
all basepoints, less `c`, is such a periodic domain, then there are levels for `z`. -/
theorem exists_level_of_periodic {Γ : Type*} [AddCommGroupWithOne Γ] {z : Finset S}
    (hw : ∀ i, w i ∉ circleSet a ∪ circleSet b)
    (hz : ∀ P, IsPeriodicDomain univ (circleSet a) (circleSet b) (range w) P →
      ∑ p ∈ z, P p = 0)
    (hdom : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) x)
      (f : S → ℤ) (c : ℤ), IsDomain (range ∘ a) (range ∘ b) φ f → (∀ i, f (w i) = c) →
      IsPeriodicDomain univ (circleSet a) (circleSet b) (range w) fun p => f p - c) :
    ∃ A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Γ,
      ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (c : ℤ) (n : S → ℤ),
        (∀ i, IsClassMultiplicity (range ∘ a) (range ∘ b) (w i) φ c) →
        (∀ p ∈ z, IsClassMultiplicity (range ∘ a) (range ∘ b) p φ (n p)) →
        A x - A y = ((∑ p ∈ z, (n p - c) : ℤ) : Γ) := by
  classical
  have hoff : ∀ {p : S}, p ∉ circleSet a ∪ circleSet b →
      ∀ j, p ∉ (range ∘ a) j ∧ p ∉ (range ∘ b) j := fun hp j =>
    ⟨fun h => hp (Or.inl (mem_iUnion.2 ⟨j, h⟩)), fun h => hp (Or.inr (mem_iUnion.2 ⟨j, h⟩))⟩
  have hzoff := notMem_of_vanishes_periodic
    (Set.disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact hw i)) hz
  obtain ⟨A, hA⟩ := exists_level z (fun i => hoff (hw i)) (fun p hp => hoff (hzoff p hp))
    fun x φ c n hc hn => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      have hfp : ∀ {p : S} {m : ℤ}, p ∉ circleSet a ∪ circleSet b →
          IsClassMultiplicity (range ∘ a) (range ∘ b) p φ m → f p = m := fun hp hm =>
        ((hf _ hp _).1 hm).symm
      have h0 := hz _ (hdom x φ f c hf fun i => hfp (hw i) (hc i))
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h0
      rw [← h0, Finset.sum_congr rfl fun p hp => hfp (hzoff p hp) (hn p hp)]
  refine ⟨fun x => (A x : Γ), fun x y φ c n hc hn => ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA x y φ c n hc hn, Int.cast_sub]

end FloerAnalysis
