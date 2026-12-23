/-
Closed four-manifolds charted over `ℝ⁴` as closed bordisms.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Duality
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# Closed four-manifolds over `ℝ⁴` as closed bordisms

A closed oriented four-manifold charted over `ℝ⁴` is, charted over the half-space, a bordism
between empty three-manifolds.  Both have the same intersection forms, and a homeomorphism of the
two bordisms which is differentiable and positive at one point preserves orientation as a
homeomorphism of the given manifolds.

## Main definitions

* `SimplyConnectedFour.ofEuclidean`: the bordism.

## Main results

* `SimplyConnectedFour.homeomorphPreserves_of_preservesAt`: one point suffices.
* `SimplyConnectedFour.isHomologyIntersectionForm_ofEuclidean_iff`: the forms agree.
* `SimplyConnectedFour.exists_homeomorphPreserves_of_ofEuclidean`: back to the manifolds.
-/

open AlgebraicTopology Function
open HandleCalculus.Wall (ClosedFour H₂)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A homeomorphism of connected oriented manifolds which is differentiable and positive at one
point preserves orientation. -/
theorem homeomorphPreserves_of_preservesAt {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [PreconnectedSpace M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
    {o : Manifold.Orientation (𝓡 n) M} {o' : Manifold.Orientation (𝓡 n) N} {h : M ≃ₜ N} {x : M}
    (hd : MDifferentiableAt (𝓡 n) (𝓡 n) h x) (hp : o.PreservesAt o' h x) :
    o.HomeomorphPreserves o' h := by
  obtain ⟨A, hA, hor⟩ := hp
  exact (o.homeomorphPreserves_toOther_iff o' h).1
    ((Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation (o := o.toOther)
      (o' := o'.toOther) isOpen_univ
      (Set.mem_univ x) h.continuous.continuousOn h.injective.injOn hd
      ((Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).2
        ⟨A, hA, hor⟩)).isTopologicallyOrientationPreserving h.continuous h.injective)

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]

/-- A closed oriented four-manifold over `ℝ⁴`, as a bordism between empty three-manifolds. -/
def ofEuclidean (o : Manifold.Orientation (𝓡 4) X) : ClosedFour :=
  haveI : IsManifold (𝓡∂ (3 + 1)) ∞ (Manifold.OverHalfSpace 4 X) :=
    Manifold.OverHalfSpace.instIsManifold 4 X
  haveI : BoundarylessManifold (𝓡∂ (3 + 1)) (Manifold.OverHalfSpace 4 X) :=
    Manifold.OverHalfSpace.instBoundarylessManifold 4 X
  BordismB.ofClosed (m := 3) (Manifold.OverHalfSpace 4 X) (Manifold.OverHalfSpace.orientation 4 o)

variable {X} (o : Manifold.Orientation (𝓡 4) X)

/-- The bordism of a manifold has no boundary point. -/
instance : BoundarylessManifold (𝓡∂ (3 + 1)) (ofEuclidean X o).carrier :=
  Manifold.OverHalfSpace.instBoundarylessManifold 4 X

instance : BoundarylessManifold (𝓡∂ 4) (ofEuclidean X o).carrier :=
  Manifold.OverHalfSpace.instBoundarylessManifold 4 X

/-- The bordism of a simply connected manifold is simply connected. -/
instance [SimplyConnectedSpace X] : SimplyConnectedSpace (ofEuclidean X o).carrier :=
  ‹SimplyConnectedSpace X›

/-- A manifold over `ℝ⁴` is diffeomorphic to its bordism charted back over `ℝ⁴`. -/
def euclideanDiffeo :
    X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Manifold.OverEuclidean 4 (ofEuclidean X o).carrier :=
  (Manifold.OverHalfSpace.diffeomorph 4 X ∞).trans
    (Manifold.OverEuclidean.diffeomorph 4 (ofEuclidean X o).carrier ∞)

/-- The identification preserves orientation. -/
theorem preserves_euclideanDiffeo :
    o.Preserves (Manifold.OverEuclidean.orientation 4 (ofEuclidean X o).orientation)
      (euclideanDiffeo o) := fun x =>
  Manifold.Orientation.PreservesAt.comp
    (f := Manifold.OverHalfSpace.diffeomorph 4 X ∞)
    (g := Manifold.OverEuclidean.diffeomorph 4 (ofEuclidean X o).carrier ∞)
    (o' := (ofEuclidean X o).orientation)
    (Manifold.ModelChange.preserves_equiv _ _ (ofEuclidean X o).orientation _)
    (Manifold.ModelChange.preserves_equiv _ _ o x)
    ((Manifold.OverEuclidean.diffeomorph 4 (ofEuclidean X o).carrier ∞).contMDiff.mdifferentiableAt
      (by simp))
    ((Manifold.OverHalfSpace.diffeomorph 4 X ∞).contMDiff.mdifferentiableAt (by simp))

/-- The manifold and its bordism have the same fundamental cycles. -/
theorem isFundamentalCycle_ofEuclidean_iff {n : ℕ} (z : singularChain X n) :
    Manifold.IsFundamentalCycle o z ↔ Manifold.IsFundamentalCycle (ofEuclidean X o).orientation
      (show singularChain (ofEuclidean X o).carrier n from z) := by
  have hid : ∀ w : singularChain X n,
      singularChainPush n (⟨id, continuous_id⟩ : C(X, X)) w = w := fun w => by
    have h : singularSimplexMap n (⟨id, continuous_id⟩ : C(X, X)) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  refine Iff.trans ?_ (Manifold.OverEuclidean.isFundamentalCycle_iff (m := 4)
    (ofEuclidean X o).orientation z)
  constructor
  · intro h
    exact (congrArg (Manifold.IsFundamentalCycle
      (Manifold.OverEuclidean.orientation 4 (ofEuclidean X o).orientation)) (hid z)).mp
        (h.push_diffeomorph (euclideanDiffeo o) (preserves_euclideanDiffeo o))
  · intro h
    exact (congrArg (Manifold.IsFundamentalCycle o) (hid z)).mp
      (h.push_diffeomorph (euclideanDiffeo o).symm
        (preserves_euclideanDiffeo o).diffeomorph_symm)

/-- **The manifold and its bordism have the same intersection forms.** -/
theorem isHomologyIntersectionForm_ofEuclidean_iff (P : LinearMap.BilinForm ℤ (H₂ X)) :
    Manifold.IsHomologyIntersectionForm o P ↔
      Manifold.IsHomologyIntersectionForm (ofEuclidean X o).orientation
        (show LinearMap.BilinForm ℤ (H₂ (ofEuclidean X o).carrier) from P) := by
  have hb : (𝓡 4).boundary X = (𝓡∂ 4).boundary (ofEuclidean X o).carrier :=
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 4) (M := X)).trans
      (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 4)
        (M := (ofEuclidean X o).carrier)).symm
  have hr : ∀ {α : singularCochain X ℤ 2},
      α ∈ relativeCocycles ℤ X ℤ ((𝓡 4).boundary X) 2 →
        α ∈ relativeCocycles ℤ X ℤ (show Set X from (𝓡∂ 4).boundary (ofEuclidean X o).carrier) 2 :=
    fun h => hb ▸ h
  have hr' : ∀ {α : singularCochain X ℤ 2},
      α ∈ relativeCocycles ℤ X ℤ (show Set X from (𝓡∂ 4).boundary (ofEuclidean X o).carrier) 2 →
        α ∈ relativeCocycles ℤ X ℤ ((𝓡 4).boundary X) 2 :=
    fun h => hb.symm ▸ h
  constructor
  · rintro ⟨⟨μ, hμ, hsurj⟩, hval⟩
    exact ⟨⟨μ, (isFundamentalCycle_ofEuclidean_iff o μ).1 hμ, fun x =>
        let ⟨α, hα⟩ := hsurj x
        ⟨⟨α.1, hr α.2⟩, hα⟩⟩,
      fun ν α β x y hν => hval ν ⟨α.1, hr' α.2⟩ ⟨β.1, hr' β.2⟩ x y
        ((isFundamentalCycle_ofEuclidean_iff o ν).2 hν)⟩
  · rintro ⟨⟨μ, hμ, hsurj⟩, hval⟩
    exact ⟨⟨μ, (isFundamentalCycle_ofEuclidean_iff o μ).2 hμ, fun x =>
        let ⟨α, hα⟩ := hsurj x
        ⟨⟨α.1, hr' α.2⟩, hα⟩⟩,
      fun ν α β x y hν => hval ν ⟨α.1, hr α.2⟩ ⟨β.1, hr β.2⟩ x y
        ((isFundamentalCycle_ofEuclidean_iff o ν).1 hν)⟩

/-- A closed oriented four-manifold has an intersection form. -/
theorem exists_isHomologyIntersectionForm :
    ∃ P, Manifold.IsHomologyIntersectionForm o (k := 2) P :=
  let ⟨Q, hQ, _⟩ := HandleCalculus.Wall.existsUnique_form (ofEuclidean X o).orientation
  ⟨Q, (isHomologyIntersectionForm_ofEuclidean_iff o Q).2 hQ⟩

/-- A homeomorphism of the bordisms which is differentiable and positive at one point gives an
orientation-preserving homeomorphism of the manifolds. -/
theorem exists_homeomorphPreserves_of_ofEuclidean {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y]
    [PreconnectedSpace X] {oY : Manifold.Orientation (𝓡 4) Y}
    (f : (ofEuclidean X o).carrier ≃ₜ (ofEuclidean Y oY).carrier) {x : (ofEuclidean X o).carrier}
    (hd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f x)
    (hp : (ofEuclidean X o).orientation.PreservesAt (ofEuclidean Y oY).orientation f x) :
    ∃ g : X ≃ₜ Y, o.HomeomorphPreserves oY g := by
  let a := Manifold.OverHalfSpace.diffeomorph 4 X ∞
  let b := Manifold.OverHalfSpace.diffeomorph 4 Y ∞
  let g : X ≃ₜ Y := a.toHomeomorph.trans (f.trans b.toHomeomorph.symm)
  have ha : ∀ p, MDifferentiableAt (𝓡 4) (𝓡∂ 4) a p := fun p =>
    a.contMDiff.mdifferentiableAt (by simp)
  have hb : ∀ q, MDifferentiableAt (𝓡∂ 4) (𝓡 4) b.symm q := fun q =>
    b.symm.contMDiff.mdifferentiableAt (by simp)
  let x₀ : X := show Manifold.OverHalfSpace 4 X from x
  have hfa : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (f ∘ a) x₀ :=
    MDifferentiableAt.comp (I' := 𝓡∂ 4) (g := f) (f := a) x₀ hd (ha x₀)
  refine ⟨g, homeomorphPreserves_of_preservesAt (x := x₀)
    (MDifferentiableAt.comp (I' := 𝓡∂ 4) (g := b.symm) (f := f ∘ a) _ (hb _) hfa) ?_⟩
  refine Manifold.Orientation.PreservesAt.comp (g := b.symm) (f := f ∘ a)
    (o' := (ofEuclidean Y oY).orientation)
    (Manifold.ModelChange.preserves_equiv_symm _ _ oY _) ?_ (hb _) hfa
  refine Manifold.Orientation.PreservesAt.comp (g := f) (f := a)
    (o' := (ofEuclidean X o).orientation) hp (Manifold.ModelChange.preserves_equiv _ _ o _) hd
    (ha _)

end SimplyConnectedFour

end
