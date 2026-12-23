/-
The quadruple of the surgery triangle has the far data and the matching of a model.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact
import Canon.Lemmas.FloerAnalysis.SURG.TriangleGenerators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops

/-!
# The quadruple as a model

For a small width the three upper families miss the compact set of the coarse picture and the
far points are off all four families.  The middle generators are matched with the other two in
the windows, and the tops are generators of the quadruple.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.topFirst`, `topSecond`: the tops as generators.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.disjoint_families`,
  `FloerAnalysis.Surgery.TriangleFrame.IsSmall.notMem_families`.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_matching`: the matching.
-/

open scoped Manifold
open Set Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame.IsSmall

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

omit [RiemannSurface S] [Nonempty S] in
/-- The upper families miss the compact set. -/
theorem disjoint_families (h : F.IsSmall Q K circ lo hi ch q hε hε') (i : Fin 4) (hi0 : i ≠ 0) :
    Disjoint (circleSet (F.families hε hε' i)) K := by
  fin_cases i
  · exact absurd rfl hi0
  · exact (h.isFarData.disjoint.mono_right (by
      rw [circleSet_coarseSystem]; exact subset_union_left)).symm
  · exact h.isThin.middle_disjoint.symm
  · exact h.isThin.longitude_disjoint.symm

omit [RiemannSurface S] [Nonempty S] in
/-- The far points are off all the families. -/
theorem notMem_families (h : F.IsSmall Q K circ lo hi ch q hε hε') {p : S} (hp : p ∈ Q)
    (i : Fin 4) : p ∉ circleSet (F.families hε hε' i) := by
  by_cases hi0 : i = 0
  · subst hi0
    exact fun e => (h.isFarData.off hp).2 (Or.inl e)
  · exact fun e => disjoint_left.1 (h.disjoint_families i hi0) e (h.isFarData.subset hp)

variable (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

/-- The first top, a generator of the second and the third family. -/
def topFirst (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    (F.quadruple h hS hconn).Generator 1 2 :=
  ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩

/-- The second top, a generator of the third and the fourth family. -/
def topSecond (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    (F.quadruple h hS hconn).Generator 2 3 :=
  ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩

/-- **The matching of generators**, within the windows, which tell middle generators apart. -/
theorem exists_matching (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    ∃ g : (F.quadruple h hS hconn).Generator 0 1 ⊕ (F.quadruple h hS hconn).Generator 0 3 ≃
        (F.quadruple h hS hconn).Generator 0 2,
      (∀ x (s u : Fin (t + 1) → ℝ),
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) =
          Sum.elim Subtype.val Subtype.val x →
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = (g x).1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u) ∧
      ∀ (v v' : (F.quadruple h hS hconn).Generator 0 2) (s u : Fin (t + 1) → ℝ),
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = v.1 →
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v'.1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u → v = v' := by
  obtain ⟨e, he⟩ := h.exists_generatorEquiv
  exact ⟨e, he, fun v v' s u hs hu hw => h.mk_eq_of_windowCount_middle hs hu hw⟩

end FloerAnalysis.Surgery.TriangleFrame.IsSmall
