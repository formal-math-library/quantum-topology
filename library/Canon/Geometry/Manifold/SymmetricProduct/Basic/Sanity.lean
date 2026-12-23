/-
Tests for the symmetric product of a space.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Lemmas.SymmetricProduct.Vieta
import Mathlib.Tactic

/-!
# Tests for `SymmetricProductSpace`

* The points: every point is the unordered tuple of a tuple of points, two tuples give the same
  point exactly when they differ by a permutation of their entries, and a point has `d` points
  of the space, the entries of any tuple that gives it.
* The topology: a set is open exactly when its preimage in the product is open; the symmetric
  product is homeomorphic to the orbit space of the product under the permutations of the
  entries, and to the multisets with the topology of `Topology.symmetricProduct`; the quotient
  map is open; the symmetric product of a Hausdorff space is Hausdorff.
* Values: the zero-fold symmetric product is a point; the first symmetric product is the space
  itself; the `d`-fold symmetric product of the plane is homeomorphic to `ℂ^d`, by the
  coefficients of the monic polynomial with given roots; in the symmetric square of the plane
  the pairs `(1, 2)` and `(2, 1)` give the same point, the pairs `(1, 2)` and `(1, 1)` do not,
  so that the product is not the symmetric product.
* The symmetric product of a Riemann surface is a complex manifold of dimension `d`, the
  quotient map is holomorphic, and its derivative is bijective at the tuples of distinct
  points.
-/

namespace SymmetricProductSpace
namespace Sanity

open scoped Manifold ContDiff

/-! ### The points -/

section Points

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Every point of the symmetric product is the unordered tuple of a tuple of points. -/
theorem exists_mk_eq (s : SymmetricProductSpace S d) : ∃ p : Fin d → S, mk p = s :=
  mk_surjective s

/-- Two tuples give the same point of the symmetric product exactly when they differ by a
permutation of their entries: the points are the orbits of the symmetric group. -/
theorem mk_eq_mk_iff_exists_perm (p p' : Fin d → S) :
    (mk p : SymmetricProductSpace S d) = mk p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
  mk_eq_mk_iff p p'

/-- The order of the entries does not matter. -/
theorem mk_comp_perm (p : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    (mk (p ∘ σ) : SymmetricProductSpace S d) = mk p :=
  ((mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm

/-- A point of the `d`-fold symmetric product has `d` points, counted with repetitions. -/
theorem card_points_eq (s : SymmetricProductSpace S d) : Multiset.card (points s) = d :=
  card_points s

/-- The points of the unordered tuple of a tuple are its entries. -/
theorem mem_points_mk_iff (p : Fin d → S) (x : S) :
    x ∈ points (mk p : SymmetricProductSpace S d) ↔ ∃ k, p k = x :=
  mem_points_mk

/-- A point of the symmetric product is determined by its points. -/
theorem eq_of_points_eq {s t : SymmetricProductSpace S d} (h : points s = points t) : s = t :=
  ext h

end Points

/-! ### The topology -/

section Topology

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The topology is the quotient topology: a set of unordered tuples is open exactly when the
set of the tuples that give them is open in the product. -/
theorem isOpen_iff_isOpen_preimage_mk (V : Set (SymmetricProductSpace S d)) :
    IsOpen V ↔ IsOpen ((mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹' V) :=
  isQuotientMap_mk.isOpen_preimage.symm

/-- The symmetric product is the orbit space: it is homeomorphic to the quotient of the product
by the relation of having the same unordered tuple, with the quotient topology, compatibly with
the quotient maps. -/
theorem exists_homeomorph_quotient :
    ∃ e : Quotient (Setoid.ker (mk : (Fin d → S) → SymmetricProductSpace S d)) ≃ₜ
        SymmetricProductSpace S d,
      ∀ p : Fin d → S, e (Quotient.mk _ p) = mk p :=
  ⟨isQuotientMap_mk.homeomorph, fun _ => rfl⟩

/-- The relation of having the same unordered tuple is the orbit relation of the symmetric
group permuting the entries. -/
theorem ker_mk_iff (p p' : Fin d → S) :
    (Setoid.ker (mk : (Fin d → S) → SymmetricProductSpace S d)) p p' ↔
      ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ :=
  mk_eq_mk_iff p p'

/-- The symmetric product is the space of `Topology.symmetricProduct`: the identity of the
multisets of `d` points is a homeomorphism onto them with the topology of that pair, and it
takes the quotient map to the map of that pair. -/
theorem exists_homeomorph_symmetricProduct :
    ∃ e : @Homeomorph (SymmetricProductSpace S d) (Sym S d) _ (Topology.symmetricProduct S d).1,
      ∀ p : Fin d → S, e (mk p) = (Topology.symmetricProduct S d).2 p :=
  ⟨@Homeomorph.refl (Sym S d) (Topology.symmetricProduct S d).1, fun _ => rfl⟩

/-- The quotient map is continuous and open. -/
theorem continuous_mk_and_isOpenMap_mk :
    Continuous (mk : (Fin d → S) → SymmetricProductSpace S d) ∧
      IsOpenMap (mk : (Fin d → S) → SymmetricProductSpace S d) :=
  ⟨mk.continuous, isOpenMap_mk⟩

/-- The symmetric product of a Hausdorff space is a Hausdorff space. -/
theorem t2Space_symmetricProductSpace [T2Space S] : T2Space (SymmetricProductSpace S d) :=
  inferInstance

end Topology

/-! ### Values -/

section Values

variable {S : Type*} [TopologicalSpace S]

/-- The zero-fold symmetric product is a point. -/
theorem subsingleton_zero : Subsingleton (SymmetricProductSpace S 0) :=
  ⟨fun s t => by
    obtain ⟨p, rfl⟩ := mk_surjective s
    obtain ⟨p', rfl⟩ := mk_surjective t
    rw [Subsingleton.elim p p']⟩

/-- The zero-fold symmetric product is not empty: it contains the empty tuple. -/
theorem nonempty_zero : Nonempty (SymmetricProductSpace S 0) :=
  ⟨mk fun k => k.elim0⟩

/-- The first symmetric product is the space itself: the quotient map from the one-fold product
is a bijection. -/
theorem bijective_mk_one :
    Function.Bijective (mk : (Fin 1 → S) → SymmetricProductSpace S 1) := by
  refine ⟨fun p p' h => ?_, mk_surjective⟩
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p p').1 h
  rw [Subsingleton.elim σ 1]
  rfl

/-- The first symmetric product is homeomorphic to the one-fold product, by the quotient
map. -/
theorem exists_homeomorph_one :
    ∃ e : (Fin 1 → S) ≃ₜ SymmetricProductSpace S 1, ∀ p, e p = mk p :=
  ⟨(Equiv.ofBijective _ bijective_mk_one).toHomeomorphOfContinuousOpen mk.continuous
      isOpenMap_mk, fun _ => rfl⟩

/-- The `d`-fold symmetric product of the plane is homeomorphic to `ℂ^d`: an unordered tuple of
complex numbers is given by the coefficients of the monic polynomial with these roots.  For the
unordered pair `{u, v}` these are `u * v` and `-(u + v)`. -/
theorem exists_homeomorph_complex (d : ℕ) :
    ∃ e : SymmetricProductSpace ℂ d ≃ₜ (Fin d → ℂ), ∀ p : Fin d → ℂ, ∀ z : ℂ,
      z ^ d + ∑ i : Fin d, e (mk p) i * z ^ (i : ℕ) = ∏ k, (z - p k) := by
  refine ⟨vieta, fun p z => ?_⟩
  have h := congrArg (Polynomial.eval z) (monicPolynomial_coefficients (fun x => x) (mk p))
  rw [points_mk] at h
  have h' : z ^ d + ∑ i : Fin d, coefficients (fun x => x) (mk p) i * z ^ (i : ℕ) =
      ∏ k, (z - p k) := by
    simpa [monicPolynomial, Polynomial.eval_finsetSum, List.prod_ofFn, Polynomial.eval_prod]
      using h
  exact h'

/-- In the symmetric square of the plane the pairs `(1, 2)` and `(2, 1)` give the same
point. -/
theorem mk_one_two : (mk ![(1 : ℂ), 2] : SymmetricProductSpace ℂ 2) = mk ![2, 1] := by
  rw [mk_eq_mk_iff]
  refine ⟨Equiv.swap 0 1, funext fun k => ?_⟩
  fin_cases k <;> simp

/-- In the symmetric square of the plane the pairs `(1, 2)` and `(1, 1)` give different
points: repetitions count. -/
theorem mk_one_two_ne : (mk ![(1 : ℂ), 2] : SymmetricProductSpace ℂ 2) ≠ mk ![1, 1] := by
  intro h
  have h2 : (2 : ℂ) ∈ points (mk ![(1 : ℂ), 1] : SymmetricProductSpace ℂ 2) := by
    rw [← h, mem_points_mk]
    exact ⟨1, rfl⟩
  obtain ⟨k, hk⟩ := mem_points_mk.1 h2
  fin_cases k <;> norm_num at hk

/-- The product is not the symmetric product: for two factors the quotient map is not
injective. -/
theorem not_injective_mk_two :
    ¬ Function.Injective (mk : (Fin 2 → ℂ) → SymmetricProductSpace ℂ 2) := fun h => by
  have h1 := congrFun (h mk_one_two) 0
  norm_num at h1

end Values

/-! ### The symmetric product of a Riemann surface -/

section Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The symmetric product of a Riemann surface is a complex manifold of dimension `d`. -/
theorem isManifold_symmetricProductSpace :
    IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d) :=
  inferInstance

/-- The quotient map from the product of a Riemann surface onto its symmetric product is
holomorphic. -/
theorem mdifferentiable_mk_pi :
    MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) :=
  mdifferentiable_mk

/-- At a tuple of distinct points the derivative of the quotient map is bijective: there the
quotient map is a local biholomorphism. -/
theorem bijective_mfderiv_mk_of_injective {p : Fin d → S} (hp : Function.Injective p) :
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) p) :=
  bijective_mfderiv_mk hp

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The chart of the symmetric product given by a chart `φ` of the surface is defined at the
unordered tuples of points of the domain of `φ`. -/
theorem mem_chart_source_iff (φ : OpenPartialHomeomorph S ℂ) (s : SymmetricProductSpace S d) :
    s ∈ (chart φ : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)).source ↔
      ∀ x ∈ points s, x ∈ φ.source :=
  Iff.rfl

end Manifold

end Sanity
end SymmetricProductSpace
