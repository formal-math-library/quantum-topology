/-
Every class of Whitney disks has a domain, which is constant on the regions.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# Domains of classes

The multiplicities of a class at the points off the curves are the values of its domain.  For
closed curves the domain is constant on the regions, and a class is `w`-free exactly when its
domain vanishes at the basepoints.

## Main results

* `FloerAnalysis.exists_isDomain`, `FloerAnalysis.IsDomain.eqOn`: existence and uniqueness.
* `FloerAnalysis.IsDomain.eq_of_mem_connectedComponentIn`, `FloerAnalysis.IsDomain.eqOn_region`:
  constancy on the regions.
* `FloerAnalysis.IsDomain.isWFree_iff`: the basepoints.
-/

open Set Topology HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}

/-- Every class of Whitney disks has a domain. -/
theorem exists_isDomain (φ : WhitneyClass (torus a) (torus b) x y) : ∃ f, IsDomain a b φ f := by
  have h : ∀ p : S, ∃ n : ℤ, p ∈ offCurves a b → ∀ m, IsClassMultiplicity a b p φ m ↔ m = n := by
    intro p
    by_cases hp : p ∈ offCurves a b
    · obtain ⟨n, hn, huniq⟩ := CLS.existsUnique_hasClassMultiplicity (notMem_of_mem_offCurves hp).1
        (notMem_of_mem_offCurves hp).2 φ
      exact ⟨n, fun _ m => ⟨huniq m, fun hm => hm ▸ hn⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose f hf using h
  exact ⟨f, fun p hp => hf p hp⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Two domains of one class agree off the curves. -/
theorem IsDomain.eqOn {φ : WhitneyClass (torus a) (torus b) x y} {f g : S → ℤ}
    (hf : IsDomain a b φ f) (hg : IsDomain a b φ g) : EqOn f g (offCurves a b) := fun p hp =>
  (hg p hp (f p)).1 ((hf p hp (f p)).2 rfl)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Off closed curves is an open set. -/
theorem isOpen_offCurves (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) :
    IsOpen (offCurves a b) :=
  ((isClosed_iUnion_of_finite ha).union (isClosed_iUnion_of_finite hb)).isOpen_compl

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points off the curves, with the two families joined curve by curve. -/
theorem offCurves_eq : offCurves a b = (⋃ k, a k ∪ b k)ᶜ := by
  rw [iUnion_union_distrib]; rfl

/-- The domain of a class is constant on every component of the complement of the curves. -/
theorem IsDomain.eq_of_mem_connectedComponentIn (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) {φ : WhitneyClass (torus a) (torus b) x y} {f : S → ℤ}
    (hf : IsDomain a b φ f) {p s : S} (hp : p ∈ offCurves a b)
    (hs : s ∈ connectedComponentIn (offCurves a b) p) : f s = f p := by
  have hso : s ∈ offCurves a b := connectedComponentIn_subset _ _ hs
  rw [offCurves_eq] at hs
  refine ((hf s hso (f p)).1 ?_).symm
  exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb
    (by simpa only [offCurves_eq, mem_compl_iff] using hp) hs ((hf p hp (f p)).2 rfl)

/-- The domain of a class takes one value on every region, its value there. -/
theorem IsDomain.eqOn_region (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {φ : WhitneyClass (torus a) (torus b) x y} {f : S → ℤ} (hf : IsDomain a b φ f) {R : Set S}
    (hR : R ∈ regions a b) {s : S} (hs : s ∈ R) : f s = regionValue f R := by
  obtain ⟨p, hp, rfl⟩ := hR
  have hne : (connectedComponentIn (offCurves a b) p).Nonempty := ⟨s, hs⟩
  rw [regionValue, dif_pos hne, hf.eq_of_mem_connectedComponentIn ha hb hp hs,
    hf.eq_of_mem_connectedComponentIn ha hb hp hne.some_mem]

omit [Nonempty S] in
/-- A class is `w`-free exactly when its domain vanishes at the basepoints. -/
theorem IsDomain.isWFree_iff {φ : WhitneyClass (torus a) (torus b) x y} {f : S → ℤ}
    (hf : IsDomain a b φ f) {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b) :
    IsWFree a b w φ ↔ ∀ i, f (w i) = 0 := by
  rw [FloerAnalysis.isWFree_iff hw]
  exact forall_congr' fun i => (hf (w i) (hw i) 0).trans eq_comm

end FloerAnalysis
