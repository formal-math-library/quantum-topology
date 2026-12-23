import Canon.Combinatorics.FiniteSimplicialComplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Convex hulls of vertex sets, and four small simplicial complexes

Facts on the geometric simplices spanned by the images of sets of vertices:

* for the basis vectors `e_v` of `ℝ^V` the geometric simplex of `σ` is the part of the standard
  simplex supported in `σ`, and two geometric simplices meet in that of `σ ∩ τ`;
* the same holds for the images under any affinely independent family of points;
* a set with at most one vertex spans its image.

The complexes are two isolated vertices, two disjoint edges with their vertices at the corners of
a square, so that the edges are the crossing diagonals, and an edge.
-/

namespace FiniteSimplicialComplex

section Standard

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The geometric simplex `|σ|` in `ℝ^V`, the convex hull of the basis vectors `e_v` with
`v ∈ σ`, consists of the points of the standard simplex (nonnegative coordinates of sum `1`)
whose nonzero coordinates all lie in `σ`. -/
theorem convexHull_single_image (σ : Set V) :
    convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' σ) =
      {x | x ∈ stdSimplex ℝ V ∧ ∀ v, x v ≠ 0 → v ∈ σ} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨single_mem_stdSimplex ℝ v, fun w hw => ?_⟩
      by_contra hwσ
      exact hw (Pi.single_eq_of_ne (fun h : w = v => hwσ (by rw [h]; exact hv)) 1)
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab, fun v hv => ?_⟩
      by_contra hvσ
      have hx0 : x v = 0 := by_contra fun h => hvσ (hx.2 v h)
      have hy0 : y v = 0 := by_contra fun h => hvσ (hy.2 v h)
      exact hv (by simp [hx0, hy0])
  · rintro x ⟨hx, hσ⟩
    have hsum : ∑ v ∈ Finset.univ.filter (fun v => x v ≠ 0), x v = 1 := by
      rw [Finset.sum_filter_ne_zero]
      exact hx.2
    have hxe : x = ∑ v ∈ Finset.univ.filter (fun v => x v ≠ 0), x v • (Pi.single v 1 : V → ℝ) := by
      funext w
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hw : x w = 0 <;> simp [hw]
    rw [hxe]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v) hsum fun v hv =>
      subset_convexHull ℝ _ ⟨v, hσ v (Finset.mem_filter.1 hv).2, rfl⟩

omit [Fintype V] in
/-- The basis vectors `e_v` of `ℝ^V` are distinct. -/
theorem injective_single : Function.Injective fun v : V => (Pi.single v 1 : V → ℝ) := by
  intro v w h
  by_contra hvw
  have h1 := congrFun h v
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hvw] at h1
  exact one_ne_zero h1

/-- The basis vectors `e_v` of `ℝ^V` with `v` in a set `σ` are affinely independent. -/
theorem affineIndependent_single (σ : Set V) :
    AffineIndependent ℝ fun v : σ => (Pi.single (v : V) 1 : V → ℝ) := by
  have hli : LinearIndependent ℝ fun v : V => (Pi.single v 1 : V → ℝ) := by
    have h := (Pi.basisFun ℝ V).linearIndependent
    have e : ⇑(Pi.basisFun ℝ V) = fun v : V => (Pi.single v 1 : V → ℝ) :=
      funext fun v => Pi.basisFun_apply ℝ V v
    rwa [e] at h
  exact (hli.comp _ Subtype.val_injective).affineIndependent

/-- In `ℝ^V` the geometric simplices `|σ|` and `|τ|` meet in `|σ ∩ τ|`. -/
theorem convexHull_single_image_inter (σ τ : Set V) :
    convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' σ) ∩
      convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' τ) =
        convexHull ℝ ((fun v : V => (Pi.single v 1 : V → ℝ)) '' (σ ∩ τ)) := by
  simp only [convexHull_single_image]
  ext x
  constructor
  · rintro ⟨⟨hx, h1⟩, -, h2⟩
    exact ⟨hx, fun v hv => ⟨h1 v hv, h2 v hv⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun v hv => (h v hv).1⟩, hx, fun v hv => (h v hv).2⟩

end Standard

section General

variable {V : Type*} [Finite V] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For an affinely independent family `f` of points the geometric simplices `f(σ)` and `f(τ)`
meet in `f(σ ∩ τ)`. -/
theorem convexHull_image_inter_of_affineIndependent (f : V → E) (hf : AffineIndependent ℝ f)
    (σ τ : Set V) :
    convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' (σ ∩ τ)) := by
  classical
  cases nonempty_fintype V
  have hinj : Function.Injective f := hf.injective
  let s : Finset E := Finset.univ.image f
  have hmem : ∀ x : s, ∃ v, f v = x := fun x => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 x.2
    exact ⟨v, hv⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun x y hxy => Subtype.ext (by rw [← hg x, ← hg y, hxy])
  have hs : AffineIndependent ℝ ((↑) : s → E) := by
    have h := hf.comp_embedding ⟨g, hginj⟩
    have e : f ∘ (⟨g, hginj⟩ : s ↪ V) = ((↑) : s → E) := funext hg
    rwa [e] at h
  have e : ∀ ρ : Set V, (((Finset.univ.filter (· ∈ ρ)).image f : Finset E) : Set E) = f '' ρ := by
    intro ρ
    ext x
    simp
  have h := hs.convexHull_inter (t₁ := (Finset.univ.filter (· ∈ σ)).image f)
    (t₂ := (Finset.univ.filter (· ∈ τ)).image f)
    (Finset.image_subset_image (Finset.filter_subset _ _))
    (Finset.image_subset_image (Finset.filter_subset _ _))
  rw [e, e, ← Set.image_inter hinj] at h
  exact h.symm

omit [Finite V] in
/-- The convex hull of the image of a set with at most one element is that image. -/
theorem convexHull_image_of_subsingleton (f : V → E) {σ : Set V}
    (hσ : σ.Subsingleton) : convexHull ℝ (f '' σ) = f '' σ := by
  rcases hσ.eq_empty_or_singleton with rfl | ⟨v, rfl⟩
  · rw [Set.image_empty, convexHull_empty]
  · rw [Set.image_singleton, convexHull_singleton]

/-- An injective family of points indexed by a type with at most two elements is affinely
independent. -/
theorem affineIndependent_of_injective_of_le_two {ι : Type*} (p : ι → E)
    (hp : Function.Injective p) (h : ∀ x y z : ι, x = y ∨ y = z ∨ x = z) :
    AffineIndependent ℝ p := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact affineIndependent_of_subsingleton ℝ p
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ p i]
    have : Subsingleton {x // x ≠ i} := ⟨fun x y => Subtype.ext <| by
      rcases h x y i with e | e | e
      · exact e
      · exact absurd e y.2
      · exact absurd e x.2⟩
    rw [linearIndependent_subsingleton_index_iff]
    exact fun x => vsub_ne_zero.2 (hp.ne x.2)

end General

/-- The complex of two isolated vertices: its simplices are the sets with at most one vertex. -/
def twoPoints : FiniteSimplicialComplex (Fin 2) where
  simplices := {σ | σ.Subsingleton}
  subset_mem := fun _ _ hσ hτσ => Set.Subsingleton.anti hσ hτσ
  singleton_mem := fun _ => Set.subsingleton_singleton

/-- The complex on four vertices with the two disjoint edges `{0, 2}` and `{1, 3}`: a set of
vertices is a simplex when any two distinct vertices in it differ by `2`. -/
def twoEdges : FiniteSimplicialComplex (Fin 4) where
  simplices := {σ | ∀ a ∈ σ, ∀ b ∈ σ, a = b ∨ a.val + 2 = b.val ∨ b.val + 2 = a.val}
  subset_mem := fun _ _ hσ hτσ a ha b hb => hσ a (hτσ ha) b (hτσ hb)
  singleton_mem := fun _ _ ha _ hb =>
    Or.inl ((Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm)

/-- The corners of a square in the plane `ℝ²`, the edge `{0, 2}` going to the horizontal diagonal
from `(-1, 0)` to `(1, 0)` and the edge `{1, 3}` to the vertical diagonal from `(0, -1)` to
`(0, 1)`. -/
def crossing : Fin 4 → Fin 2 → ℝ := ![![-1, 0], ![0, -1], ![1, 0], ![0, 1]]

/-- The four corners of the square are distinct. -/
theorem crossing_injective : Function.Injective crossing := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (exfalso; revert h0 h1; simp only [crossing]; norm_num)

/-- The corners of each simplex of the two disjoint edges are affinely independent. -/
theorem affineIndependent_crossing {σ : Set (Fin 4)} (hσ : σ ∈ twoEdges.simplices) :
    AffineIndependent ℝ fun v : σ => crossing v := by
  refine affineIndependent_of_injective_of_le_two _
    (fun x y e => Subtype.ext (crossing_injective e)) fun x y z => ?_
  have hxy := hσ x x.2 y y.2
  have hyz := hσ y y.2 z z.2
  have hxz := hσ x x.2 z z.2
  have hx := x.1.isLt
  have hy := y.1.isLt
  have hz := z.1.isLt
  simp only [Subtype.ext_iff, Fin.ext_iff] at hxy hyz hxz ⊢
  omega

/-- The complex with two vertices and the edge joining them. -/
def edge : FiniteSimplicialComplex (Fin 2) where
  simplices := Set.univ
  subset_mem := fun _ _ _ _ => trivial
  singleton_mem := fun _ => trivial

end FiniteSimplicialComplex
