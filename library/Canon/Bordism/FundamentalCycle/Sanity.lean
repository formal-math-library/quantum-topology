/-
Tests for the fundamental cycles of closed oriented manifolds and their images in a space.
-/
import Canon.Bordism.FundamentalCycle
import Canon.Bordism.Lagrangian.Sanity
import Canon.Bordism.FundamentalChain
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# Tests for fundamental cycles of closed oriented manifolds

* `BordismB.FundamentalCycle`: every closed oriented manifold has one; any two differ by a
  boundary; the chain is a cycle, and adding a boundary to it gives the chain of another one;
  the chain of an oriented triangulation is one, as for the boundary of the simplex on the
  sphere; the positive point has exactly one, the point with coefficient `1`, and the negative
  point has one whose coefficients add up to `-1`; the chain of a fundamental cycle of a
  manifold of dimension zero is zero only when the signs of the points add up to zero; the
  empty manifold has exactly one, the zero chain; the fundamental cycles of a disjoint union
  are the sums of the images of fundamental cycles of the two manifolds.
* `BordismB.FundamentalCycle.push`: the image along the identity is the chain; images compose;
  the image is a cycle; it is the image of the chain under the map of singular chains; for the
  cycle of an oriented triangulation it is the cycle of the triangulation carried into the
  space; the push-forward to a space of any universe comes from one of these images.
-/

namespace BordismB

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology
open scoped Manifold

universe u

variable {m : ℕ} {Y Y' : ClosedOrientedManifold m}

/-! ### Fundamental cycles -/

/-- **Existence.** Every closed oriented manifold has a fundamental cycle. -/
theorem nonempty_fundamentalCycle (Y : ClosedOrientedManifold m) :
    Nonempty (FundamentalCycle Y) := by
  obtain ⟨y, hy⟩ := Y.exists_isFundamentalCycle
  exact ⟨⟨y, hy⟩⟩

/-- **Uniqueness of the class.** Two fundamental cycles of a closed oriented manifold differ by
a boundary. -/
theorem FundamentalCycle.exists_boundary_eq_sub (y y' : FundamentalCycle Y) :
    ∃ a : singularChain Y.carrier (m + 1),
      singularChainBoundary Y.carrier (m + 1) a = y'.chain - y.chain :=
  Y.exists_boundary_eq_sub y.isFundamentalCycle y'.isFundamentalCycle

/-- The chain of a fundamental cycle is a cycle. -/
theorem FundamentalCycle.singularChainBoundary_chain (y : FundamentalCycle Y) :
    singularChainBoundary Y.carrier m y.chain = 0 :=
  Manifold.IsFundamentalCycle.boundary_eq_zero y.isFundamentalCycle

/-- Adding a boundary to the chain of a fundamental cycle gives the chain of a fundamental
cycle: every chain `a` is the difference of two fundamental cycles, one of them given, so the
fundamental cycles are all the chains of one homology class. -/
theorem FundamentalCycle.exists_boundary_eq_chain_sub {n : ℕ}
    {Y : ClosedOrientedManifold (n + 1)} (y : FundamentalCycle Y)
    (a : singularChain Y.carrier (n + 2)) :
    ∃ y' : FundamentalCycle Y,
      singularChainBoundary Y.carrier (n + 2) a = y'.chain - y.chain :=
  ⟨⟨_, y.isFundamentalCycle.add_boundary a rfl⟩, (add_sub_cancel_left _ _).symm⟩

/-- A fundamental cycle is determined by its chain. -/
theorem FundamentalCycle.ext_chain {y y' : FundamentalCycle Y} (h : y.chain = y'.chain) :
    y = y' := by
  cases y
  cases y'
  cases h
  rfl

/-- **Oriented triangulations.** The chain `∑ sign Δ • Δ` of a triangulation of a closed
oriented manifold, with signs that induce the orientation of the manifold, is the chain of a
fundamental cycle. -/
theorem exists_fundamentalCycle_of_isFundamental {T : TriangulationB Y.carrier}
    (o : T.Orientation m) (ho : o.IsFundamental Y.orientation) :
    ∃ y : FundamentalCycle Y, y.chain = o.singularChain :=
  ⟨⟨_, o.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt ho.1 ho.2⟩, rfl⟩

/-- **The sphere.** The boundary of the `(n + 1)`-simplex, in which the simplex opposite the
vertex `a` has the sign `(-1) ^ a`, gives a fundamental cycle of the sphere `Sⁿ` with its
standard orientation. -/
theorem exists_fundamentalCycle_unitSphere (n : ℕ) :
    ∃ y : FundamentalCycle (unitSphere n),
      y.chain = (Manifold.sphereTriangulationOrientation n).singularChain :=
  ⟨⟨_, Manifold.isFundamentalCycle_sphereTriangulation n⟩, rfl⟩

/-- **The positive point.** The fundamental cycles of the positive point are the point with
the coefficient `1`: with another coefficient, such as `-1` or `0`, the chain is not one. -/
theorem exists_fundamentalCycle_point_iff
    (p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌) (z : singularChain point.carrier 0) :
    (∃ y : FundamentalCycle point, y.chain = z) ↔ z = Finsupp.single p 1 := by
  refine Iff.trans ?_ (isFundamentalCycle_euclidean_zero_iff p z)
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.isFundamentalCycle, fun h => ⟨⟨z, h⟩, rfl⟩⟩

open Classical in
/-- **Signs.** The coefficients of a fundamental cycle of a closed oriented manifold of
dimension zero add up to the sum of the signs of its points. -/
theorem FundamentalCycle.linearCombination_one (S : ClosedOrientedManifold 0)
    (y : FundamentalCycle S) :
    Finsupp.linearCombination ℤ
        (fun _ : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋0⦌ => (1 : ℤ)) y.chain =
      ∑ᶠ x : S.carrier,
        if S.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
        else -1 :=
  linearCombination_one_of_isFundamentalCycle S y.isFundamentalCycle

/-- The coefficients of a fundamental cycle of the positive point add up to `1`; so its chain
is not zero. -/
theorem FundamentalCycle.linearCombination_one_point (y : FundamentalCycle point) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌ => (1 : ℤ)) y.chain = 1 :=
  linearCombination_one_of_isFundamentalCycle_point y.isFundamentalCycle

/-- The coefficients of a fundamental cycle of the negative point add up to `-1`. -/
theorem FundamentalCycle.linearCombination_one_negPoint (y : FundamentalCycle negPoint) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of negPoint.carrier)) _⦋0⦌ => (1 : ℤ)) y.chain = -1 :=
  linearCombination_one_of_isFundamentalCycle_negPoint y.isFundamentalCycle

/-- **The empty manifold** has exactly one fundamental cycle, the zero chain. -/
theorem FundamentalCycle.chain_eq_zero_of_isEmpty [IsEmpty Y.carrier] (y : FundamentalCycle Y) :
    y.chain = 0 := by
  ext σ
  exact isEmptyElim (TopCat.toSSetObjEquiv (TopCat.of Y.carrier) (op ⦋m⦌) σ
    ⟨fun _ => 1 / (m + 1), by intro i; positivity, by simp; field_simp⟩)

/-! ### Disjoint unions -/

/-- **Disjoint unions.** The sum of the images of fundamental cycles of two closed oriented
manifolds in their disjoint union is the chain of a fundamental cycle of the disjoint
union. -/
theorem exists_fundamentalCycle_tensor (y : FundamentalCycle Y) (y' : FundamentalCycle Y') :
    ∃ y'' : FundamentalCycle (Y ⊗ Y'),
      y''.chain = y.push (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y ⊗ Y').carrier)) +
        y'.push (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y ⊗ Y').carrier)) :=
  ⟨⟨_, Manifold.IsFundamentalCycle.sum y.isFundamentalCycle y'.isFundamentalCycle⟩, rfl⟩

/-- Every fundamental cycle of a disjoint union of two closed oriented manifolds is the sum of
the images of a fundamental cycle of the first and a fundamental cycle of the second. -/
theorem FundamentalCycle.exists_chain_eq_push_add_push (y'' : FundamentalCycle (Y ⊗ Y')) :
    ∃ (y : FundamentalCycle Y) (y' : FundamentalCycle Y'),
      y''.chain = y.push (⟨Sum.inl, continuous_inl⟩ : C(Y.carrier, (Y ⊗ Y').carrier)) +
        y'.push (⟨Sum.inr, continuous_inr⟩ : C(Y'.carrier, (Y ⊗ Y').carrier)) := by
  obtain ⟨z, z', hz, hz', h⟩ := Manifold.IsFundamentalCycle.exists_sum
    (o := Y.orientation) (o' := Y'.orientation) y''.isFundamentalCycle
  exact ⟨⟨z, hz⟩, ⟨z', hz'⟩, h⟩

/-! ### Images in a space -/

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The image of a fundamental cycle is the image of its chain under the map of singular chains
that the map of spaces induces. -/
theorem FundamentalCycle.push_eq_singularChainPush (y : FundamentalCycle Y)
    (ι : C(Y.carrier, X)) : y.push ι = singularChainPush m ι y.chain :=
  rfl

/-- **The identity.** The image of a fundamental cycle along the identity map is its chain. -/
theorem FundamentalCycle.push_id (y : FundamentalCycle Y) :
    y.push (ContinuousMap.id Y.carrier) = y.chain :=
  singularChainPush_id m y.chain

/-- **Composition.** The image under a map `κ` of the image along `ι` is the image along
`κ ∘ ι`. -/
theorem FundamentalCycle.singularChainPush_push (y : FundamentalCycle Y) (ι : C(Y.carrier, X))
    (κ : C(X, X')) : singularChainPush m κ (y.push ι) = y.push (κ.comp ι) :=
  (singularChainPush_comp m κ ι y.chain).symm

/-- **The image is a cycle** of the space. -/
theorem FundamentalCycle.singularChainBoundary_push (y : FundamentalCycle Y)
    (ι : C(Y.carrier, X)) : singularChainBoundary X m (y.push ι) = 0 := by
  rw [y.push_eq_singularChainPush, singularChainBoundary_singularChainPush,
    y.singularChainBoundary_chain, map_zero]

/-- The image depends on the fundamental cycle through its class only: the images of two
fundamental cycles differ by the boundary of a chain of the space. -/
theorem FundamentalCycle.exists_boundary_eq_push_sub (y y' : FundamentalCycle Y)
    (ι : C(Y.carrier, X)) :
    ∃ a : singularChain X (m + 1), singularChainBoundary X (m + 1) a = y'.push ι - y.push ι := by
  obtain ⟨a, ha⟩ := y.exists_boundary_eq_sub y'
  refine ⟨singularChainPush (m + 1) ι a, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  exact (congrArg (singularChainPush m ι) ha).trans (map_sub _ _ _)

/-- **The positive point.** The image of the fundamental cycle of the positive point along a
map to a space is the point of the space, as a singular simplex, with the coefficient `1`. -/
theorem FundamentalCycle.push_point (y : FundamentalCycle point) (ι : C(point.carrier, X))
    (p : (TopCat.toSSet.obj (TopCat.of point.carrier)) _⦋0⦌) :
    y.push ι = Finsupp.single (singularSimplexMap 0 ι p) 1 := by
  rw [y.push_eq_singularChainPush, (exists_fundamentalCycle_point_iff p y.chain).1 ⟨y, rfl⟩,
    singularChainPush_single]

/-- **Oriented triangulations.** The image of the fundamental cycle of an oriented
triangulation is the cycle of the triangulation carried into the space
(`TriangulationB.Orientation.cycle`). -/
theorem FundamentalCycle.push_eq_cycle (y : FundamentalCycle Y) {T : TriangulationB Y.carrier}
    (o : T.Orientation m) (h : y.chain = o.singularChain) (ι : C(Y.carrier, X)) :
    y.push ι = o.cycle ι := by
  rw [FundamentalCycle.push, h]
  rfl

/-- **Spaces of any universe.** The push-forward to a space `Z` of any universe composes the
simplices of `y` with `ι`. The map `ι` factors as `κ` followed by an embedding `j` of a space `S`
as in the definition, and `j` carries `y.push κ` to this push-forward. -/
theorem FundamentalCycle.exists_isEmbedding_push {Z : Type u} [TopologicalSpace Z]
    (y : FundamentalCycle Y) (ι : C(Y.carrier, Z)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (κ : C(Y.carrier, S)) (j : C(S, Z)),
      Topology.IsEmbedding j ∧ j.comp κ = ι ∧
        (y.push κ).mapDomain (fun σ => j.comp (TopCat.toSSetObjEquiv (.of S) (op ⦋m⦌) σ)) =
          y.chain.mapDomain fun σ =>
            ι.comp (TopCat.toSSetObjEquiv (.of Y.carrier) (op ⦋m⦌) σ) := by
  let f : Quotient (Setoid.ker ι) → Z := Setoid.kerLift ι
  let _ : TopologicalSpace (Quotient (Setoid.ker ι)) := .induced f inferInstance
  exact ⟨Quotient (Setoid.ker ι), inferInstance,
    ⟨fun x => Quotient.mk _ x, continuous_induced_rng.2 ι.continuous⟩,
    ⟨f, continuous_induced_dom⟩, ⟨⟨rfl⟩, Setoid.kerLift_injective ι⟩, rfl,
    (Finsupp.mapDomain_comp (v := y.chain)).symm⟩

end BordismB
