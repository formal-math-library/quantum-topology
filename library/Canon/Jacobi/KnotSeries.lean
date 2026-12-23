/-
The series of configuration space integrals of a knot.
-/
import Canon.Jacobi.Algebra
import Canon.Jacobi.KnotIntegral
import Canon.Knot.Basic
import Canon.RingTheory.GradedCompletion
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The Chern–Simons series of a knot

The sum `Z_CS(K) = Σ_Γ I(K; Γ)/#Aut Γ [Γ]` over the isomorphism classes of Jacobi diagrams on the
circle without small loop is also a sum over the diagrams with named vertices: with `t` trivalent
vertices named by `Fin t`, their slots named, and `s` legs named by `Fin s` in cyclic order, a
diagram has `t! 6^t s` namings, which are permuted transitively with stabiliser its automorphisms.

## Main definitions

* `Jacobi.Diagram.closedClass`: the class in `A(S¹)` of a named diagram on the circle.
* `Jacobi.Diagram.circleNamingCount`: the number of namings.
* `Jacobi.knotConfigurationSeries`: the series `Z_CS(K)`.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

variable (k : Type*) [Field k] [CharZero k]

namespace Diagram

variable {t s : ℕ}

/-- A named graph with a leg in every component as a diagram on one component of skeleton, the
legs in their natural order. -/
def toTangleDiagram (D : Diagram (Fin t) (Fin s)) (h : D.IsLegLinked) : TangleDiagram Unit where
  V := Fin t
  L := Fin s
  graph := D
  legs _ := List.finRange s
  legs_nodup _ := List.nodup_finRange s
  legs_disjoint x y hxy := absurd (Subsingleton.elim x y) hxy
  legs_cover l := ⟨(), List.mem_finRange l⟩
  linked_leg := h

open Classical in
/-- The class in `A(S¹; k)` of a named graph whose legs lie on the circle in their natural cyclic
order, and zero for a graph with a component without legs, which is no diagram.

See more: ohtsuki-problems-invariants p.59
See more: poirier-configuration-space-integral p.2
Convention: every component of a diagram must meet the circle (Poirier p.2; Ohtsuki is silent), so a named graph with a component without leg is no diagram and gets zero, dropping out of sums over named graphs; the slots `0, 1, 2` give the vertex orientation; uni-trivalent graphs may have loops and multiple edges, as in Ohtsuki, and a graph with a loop has class zero by AS. -/
def closedClass (D : Diagram (Fin t) (Fin s)) : ClosedSpace k :=
  if h : D.IsLegLinked then TangleSpace.of k _ (D.toTangleDiagram h) else 0

/-- The number `t! 6^t s` of namings of a diagram on the circle with `t` trivalent vertices and
`s` legs, and one for the empty diagram. -/
def circleNamingCount (t s : ℕ) : ℕ :=
  t.factorial * 6 ^ t * max 1 s

theorem closedClass_mem_degreePart (D : Diagram (Fin t) (Fin s)) {n : ℕ} (hn : t + s = 2 * n) :
    D.closedClass k ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := by
  classical
  rw [closedClass]
  split_ifs with h
  · refine Submodule.subset_span ⟨D.toTangleDiagram h, ?_, rfl⟩
    change (Fintype.card (Fin t) + Fintype.card (Fin s)) / 2 = n
    rw [Fintype.card_fin, Fintype.card_fin, hn]
    omega
  · exact Submodule.zero_mem _

end Diagram

variable [Algebra ℝ k]

/-- The term of degree `n` of the series of configuration space integrals on the curve `γ`: the
sum over the named diagrams with `2 n` vertices and no small loop of integral times class, each
divided by the number of namings. -/
def knotConfigurationTerm (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) : ClosedSpace k :=
  ∑ s ∈ Finset.range (2 * n + 1),
    (Diagram.circleNamingCount (2 * n - s) s : k)⁻¹ •
      ∑ᶠ D ∈ {D : Diagram (Fin (2 * n - s)) (Fin s) | D.IsLoopFree},
        algebraMap ℝ k (D.knotConfigurationIntegral γ) • D.closedClass k

theorem knotConfigurationTerm_mem_degreePart (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    knotConfigurationTerm k γ n ∈
      TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := by
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  refine finsum_mem_induction _ (Submodule.zero_mem _)
    (fun _ _ ha hb => Submodule.add_mem _ ha hb) fun D _ => Submodule.smul_mem _ _ ?_
  refine D.closedClass_mem_degreePart k ?_
  rw [Finset.mem_range] at hs
  omega

/-- The **series of configuration space integrals** `Z_CS(K) = Σ_Γ I(K; Γ)/#Aut Γ [Γ]` of a
knot `K` in `ℝ³`, in the completion of `A(S¹; k)` by the degree: the sum runs over the
isomorphism classes of Jacobi diagrams on the circle without small loop and without vertex
orientation, the empty one included, and `#Aut Γ` counts the automorphisms of the uni-trivalent
graph that keep the cyclic order of the univalent vertices.  It is written as the sum over the
diagrams with named vertices, slots and legs, each divided by the number of namings, the product
of integral and class being independent of the naming.

See more: ohtsuki-problems-invariants p.59
See more: poirier-configuration-space-integral p.5
Convention: automorphisms permute half-edges, so may exchange the edges of a multiple edge; the coefficients are in a field of characteristic zero that is a real algebra, the source's being `ℝ`; every component of a diagram has a univalent vertex; isotopy invariance is no part of it. -/
def knotConfigurationSeries
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle)) :=
  ⟨PowerSeries.mk (knotConfigurationTerm k (K 0)), fun n => by
    rw [PowerSeries.coeff_mk]
    exact knotConfigurationTerm_mem_degreePart k (K 0) n⟩

end Jacobi
