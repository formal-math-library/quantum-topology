/-
Disjoint unions of bounding manifolds, and cells of the componentwise-signature bordism
bicategory with two pieces.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.SignatureTorus
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Topology.SumComponent

/-!
# Disjoint unions of bounding manifolds

The disjoint union of a bounding manifold of `P` and a bounding manifold of `P'` is a bounding
manifold of the disjoint union `P ⊕ P'`, and it is componentwise if the two are.  So two
disjoint solid tori make a componentwise bounding 3-manifold of two disjoint tori, and two
disjoint copies of `S¹ × (S¹ × D²)` make a componentwise bounding 4-manifold of two disjoint
3-tori.

## Main definitions

* `BordismB.Bounding.sum W W'`: the disjoint union of two bounding manifolds.
* `BordismB.TwoBordism.ofBounding X o W`: a bounding manifold `W` of a closed surface `X`, as a
  bordism with corners from the empty surface to `X`.
* `BordismB.SolidTorus.filling`: the solid torus, as a bounding manifold of the torus.
* `BordismB.SolidTorus.homSum A B`: two disjoint tori with two disjoint solid tori, as a
  1-morphism between two objects without points.
* `BordismB.SolidTorus.twoHomSum f g`: two disjoint 3-tori with two disjoint copies of
  `S¹ × (S¹ × D²)`, as a representative of a 2-morphism between two 1-morphisms whose
  closed-up surfaces have no points.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Componentwise

variable {P W P' W' : Type*} [TopologicalSpace P] [TopologicalSpace W] [TopologicalSpace P']
  [TopologicalSpace W']

/-- The disjoint union of two componentwise maps is componentwise. -/
theorem IsComponentwise.sumMap {i : P → W} {i' : P' → W'} (h : IsComponentwise i)
    (h' : IsComponentwise i') : IsComponentwise (Sum.map i i') := by
  refine ⟨?_, ?_⟩
  · rintro (w | w)
    · obtain ⟨x, hx⟩ := h.1 w
      exact ⟨Sum.inl x, by rw [connectedComponent_sumInl]; exact mem_image_of_mem _ hx⟩
    · obtain ⟨x, hx⟩ := h'.1 w
      exact ⟨Sum.inr x, by rw [connectedComponent_sumInr]; exact mem_image_of_mem _ hx⟩
  · rintro (x | x) (y | y) hxy
    · rw [Sum.map_inl, Sum.map_inl, connectedComponent_sumInl] at hxy
      obtain ⟨z, hz, hzy⟩ := hxy
      rw [connectedComponent_sumInl]
      exact mem_image_of_mem _ (h.2 x y (Sum.inl_injective hzy ▸ hz))
    · rw [Sum.map_inl, Sum.map_inr, connectedComponent_sumInl] at hxy
      obtain ⟨z, -, hzy⟩ := hxy
      exact absurd hzy Sum.inl_ne_inr
    · rw [Sum.map_inr, Sum.map_inl, connectedComponent_sumInr] at hxy
      obtain ⟨z, -, hzy⟩ := hxy
      exact absurd hzy Sum.inr_ne_inl
    · rw [Sum.map_inr, Sum.map_inr, connectedComponent_sumInr] at hxy
      obtain ⟨z, hz, hzy⟩ := hxy
      rw [connectedComponent_sumInr]
      exact mem_image_of_mem _ (h'.2 x y (Sum.inr_injective hzy ▸ hz))

end Componentwise

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o : Manifold.Orientation I P} {o' : Manifold.Orientation I P'}

/-- The disjoint union of a bounding manifold of `P` and a bounding manifold of `P'`, a
bounding manifold of the disjoint union `P ⊕ P'`: the disjoint union of the two oriented
manifolds, with the disjoint union of the two collars. -/
def Bounding.sum (W : Bounding I P o) (W' : Bounding I P' o') :
    Bounding I (P ⊕ P') (o.sum o') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
  collar := Manifold.sumCollar W.collar W'.collar
  isLocalDiffeomorph_collar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_collar
      W'.isLocalDiffeomorph_collar
  injective_collar := Manifold.injective_sumCollar W.injective_collar W'.injective_collar
  reverses_collar := Manifold.Orientation.reverses_sumCollar W.reverses_collar W'.reverses_collar
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, W.boundary_eq, W'.boundary_eq]
    exact (Manifold.image_sumCollar W.collar W'.collar {t : EuclideanHalfSpace 1 | t.1 0 = 0}).symm

/-- The inclusion of the boundary in a disjoint union of bounding manifolds is the disjoint
union of the two inclusions. -/
theorem Bounding.sum_collar_zero (W : Bounding I P o) (W' : Bounding I P' o') :
    (fun p : P ⊕ P' => (W.sum W').collar (Manifold.halfLineMk 0, p)) =
      Sum.map (fun x => W.collar (Manifold.halfLineMk 0, x))
        (fun x => W'.collar (Manifold.halfLineMk 0, x)) := by
  funext p
  cases p <;> rfl

/-- The disjoint union of two componentwise bounding manifolds is componentwise. -/
theorem Bounding.isComponentwise_sum (W : Bounding I P o) (W' : Bounding I P' o')
    (h : IsComponentwise fun x : P => W.collar (Manifold.halfLineMk 0, x))
    (h' : IsComponentwise fun x : P' => W'.collar (Manifold.halfLineMk 0, x)) :
    IsComponentwise fun p : P ⊕ P' => (W.sum W').collar (Manifold.halfLineMk 0, p) := by
  rw [Bounding.sum_collar_zero]
  exact h.sumMap h'

end Bounding

section Closed

open ClosedOrientedManifold (empty)

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (1 + 1)) X] [IsManifold (𝓡∂ (1 + 1)) ∞ X]
  [BoundarylessManifold (𝓡∂ (1 + 1)) X] (o : Manifold.Orientation (𝓡∂ (1 + 1)) X)

/-- A bounding manifold `W` of a closed oriented surface `X`, as a bordism with corners from the
empty surface to `X`: the collar of its target is the collar of `W`, and the three other
collars are empty. -/
def TwoBordism.ofBounding (W : Bounding (𝓡∂ (1 + 1)) X o) :
    TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.ofClosed X o) :=
  haveI := isEmpty_cylinder_empty 1
  { carrier := W.carrier
    orientation := W.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := W.collar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_collar
    injective_targetCollar := W.injective_collar
    reverses_targetCollar := W.reverses_collar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [W.boundary_eq]
      have h1 : (fun p : EuclideanHalfSpace 1 × (emptyBordism (empty 1) (empty 1)).carrier =>
          (isEmptyElim p.2 : W.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      have h2 : (fun p : EuclideanHalfSpace 1 × (BordismB.cylinder (empty 1)).carrier =>
          (isEmptyElim p.2 : W.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [h1, h2, empty_union, union_empty, union_empty]
      rfl }

end Closed

namespace SolidTorus

open ClosedOrientedManifold (empty)

/-- The solid torus `S¹ × D²`, as a bounding manifold of the torus. -/
def filling : Bounding (𝓡∂ (1 + 1)) Manifold.TorusOverHalfSpace
    Manifold.TorusOverHalfSpace.orientation where
  carrier := Core × disc.carrier
  orientation := coreOrientation.prod disc.orientation
  collar := collar
  isLocalDiffeomorph_collar := isLocalDiffeomorph_collar
  injective_collar := injective_collar
  reverses_collar := reverses_collar
  boundary_eq := boundary_eq

/-- Two disjoint tori with two disjoint solid tori as their bounding 3-manifold: a 1-morphism
of the componentwise-signature bordism bicategory between two objects `A` and `B` without
points. -/
def homSum (A B : CSig.Obj) [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier] :
    CSig.Hom A B :=
  CSig.Hom.ofClosed A B (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace)
    (Manifold.TorusOverHalfSpace.orientation.sum Manifold.TorusOverHalfSpace.orientation)
    (TwoBordism.ofBounding _ _ (filling.sum filling))
    (Bounding.isComponentwise_sum filling filling isComponentwise_solidTorus
      isComponentwise_solidTorus)

/-- Two disjoint 3-tori with two disjoint copies of the 4-manifold `S¹ × (S¹ × D²)` as their
bounding 4-manifold: a representative of a 2-morphism of the componentwise-signature bordism
bicategory between two 1-morphisms `f` and `g` whose closed-up surfaces have no points. -/
def twoHomSum {A B : CSig.Obj} (f g : CSig.Hom A B) [IsEmpty f.closed.carrier]
    [IsEmpty g.closed.carrier] : CSig.TwoHom f g :=
  CSig.TwoHom.ofClosed f g (ThreeTorus ⊕ ThreeTorus)
    (threeTorusOrientation.sum threeTorusOrientation) (bounding.sum bounding)
    (Bounding.isComponentwise_sum bounding bounding isComponentwise_bounding
      isComponentwise_bounding)

end SolidTorus

end BordismB
