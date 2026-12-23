/-
Tests for word-hyperbolic groups.
-/
import Canon.GroupTheory.WordHyperbolic
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex
import Canon.Lemmas.GroupTheory.WordHyperbolicPlane
import Canon.Lemmas.GroupTheory.WordHyperbolicSurface
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Tests for word-hyperbolic groups

* The definition is that of centred geodesic triangles in the Cayley graph, a condition on
  walks alone, and is invariant under isomorphisms.
* Word-hyperbolic groups are finitely generated.
* Examples: finite groups, free groups of finite rank, the integers, closed surface groups of
  genus at least two.
* Non-examples: the lattice of the plane, for every finite generating set, and groups that are not
  finitely generated.
* The finite generating set does not matter: if one gives slim triangles, each does.
* A group acting properly and coboundedly by isometries on a geodesic hyperbolic space is
  word-hyperbolic, as in the definition of Aschenbrenner, Friedl and Wilton; so are the
  fundamental groups of closed hyperbolic 3-manifolds.
-/

namespace Group.WordHyperbolicSanity

open SimpleGraph

/-- The definition in terms of walks in the Cayley graph. -/
theorem iff_centred (G : Type*) [Group G] :
    IsWordHyperbolic G ↔ ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ k : ℝ, (mulCayley S).IsCentredHyperbolic k :=
  isWordHyperbolic_iff_exists_isCentredHyperbolic G

/-- Isomorphic groups are word-hyperbolic together. -/
theorem iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsWordHyperbolic G ↔ IsWordHyperbolic H :=
  ⟨IsWordHyperbolic.of_mulEquiv e, IsWordHyperbolic.of_mulEquiv e.symm⟩

/-- Word-hyperbolic groups are finitely generated. -/
theorem fg (G : Type*) [Group G] (h : IsWordHyperbolic G) : Group.FG G := by
  obtain ⟨S, hf, hS, -⟩ := (iff_centred G).1 h
  exact Group.fg_iff.2 ⟨S, hS, hf⟩

/-- Finite groups are word-hyperbolic. -/
theorem finite (G : Type*) [Group G] [Finite G] : IsWordHyperbolic G :=
  isWordHyperbolic_of_finite G

/-- The cyclic group of order three is word-hyperbolic. -/
theorem zmod_three : IsWordHyperbolic (Multiplicative (ZMod 3)) :=
  have := Finite.of_equiv (ZMod 3) Multiplicative.ofAdd
  isWordHyperbolic_of_finite _

/-- Free groups of finite rank are word-hyperbolic. -/
theorem freeGroup (n : ℕ) : IsWordHyperbolic (FreeGroup (Fin n)) :=
  isWordHyperbolic_freeGroup _

/-- The integers are word-hyperbolic. -/
theorem int : IsWordHyperbolic (Multiplicative ℤ) :=
  (isWordHyperbolic_freeGroup Unit).of_mulEquiv FreeGroup.mulEquivIntOfUnique

/-- The fundamental group of a closed orientable surface of genus at least two is word-hyperbolic:
the model example of the notion besides free groups. -/
theorem surfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    IsWordHyperbolic (PresentedGroup {Surface.surfaceRelator g}) :=
  isWordHyperbolic_surfaceGroup hg

/-- The lattice of the plane is not word-hyperbolic. -/
theorem not_plane : ¬IsWordHyperbolic (Multiplicative (ℤ × ℤ)) :=
  not_isWordHyperbolic_plane

/-- The lattice of the plane is finitely generated, so finite generation alone is not
word-hyperbolicity. -/
theorem plane_fg : Group.FG (Multiplicative (ℤ × ℤ)) :=
  inferInstance

/-- A group that is not finitely generated is not word-hyperbolic. -/
theorem not_of_not_fg (G : Type*) [Group G] (h : ¬Group.FG G) : ¬IsWordHyperbolic G :=
  fun hG => h (fg G hG)

/-- Hyperbolicity is a property of the group alone: a group is word-hyperbolic exactly when it
is finitely generated and the Cayley graph of each finite generating set has slim triangles. -/
theorem iff_forall_generating_set (G : Type*) [Group G] :
    IsWordHyperbolic G ↔ Group.FG G ∧ ∀ S : Set G, S.Finite → Subgroup.closure S = ⊤ →
      ∃ δ : ℝ, EMetric.IsSlimHyperbolic (MetricGraph (mulCayley S)) δ := by
  refine ⟨fun h => ⟨fg G h, fun S hS hgen => h.exists_isSlimHyperbolic hS hgen⟩, fun ⟨hfg, h⟩ => ?_⟩
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.1 hfg
  exact ⟨S, hS, hgen, h S hS hgen⟩

/-- Adding superfluous generators to a free basis leaves the triangles slim, though the Cayley
graph is then no tree. -/
theorem freeGroup_extraGenerators (n : ℕ) (T : Finset (FreeGroup (Fin n))) :
    ∃ δ : ℝ, EMetric.IsSlimHyperbolic
      (MetricGraph (mulCayley ((Set.range FreeGroup.of : Set (FreeGroup (Fin n))) ∪ ↑T))) δ :=
  (freeGroup n).exists_isSlimHyperbolic ((Set.finite_range _).union T.finite_toSet)
    (eq_top_iff.2 (FreeGroup.closure_range_of (Fin n) ▸
      Subgroup.closure_mono Set.subset_union_left))

/-- A group acting by isometries, properly and coboundedly, on a geodesic space with the
four-point condition of Gromov is word-hyperbolic. -/
theorem of_action {G X : Type*} [Group G] [PseudoMetricSpace X] (φ : G →* (X ≃ᵢ X)) {o : X}
    {δ : ℝ} (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) : IsWordHyperbolic G :=
  isWordHyperbolic_of_orbit φ hδ hδ0 hseg hD hfin

/-- The fundamental group of a closed hyperbolic 3-manifold is word-hyperbolic. -/
theorem closedHyperbolicManifold {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (S : Hyperbolic.CompleteStructure M) (x : M) : IsWordHyperbolic (FundamentalGroup M x) :=
  S.isWordHyperbolic_fundamentalGroup x

end Group.WordHyperbolicSanity
