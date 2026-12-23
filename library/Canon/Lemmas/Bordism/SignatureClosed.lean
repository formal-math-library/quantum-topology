/-
Closed manifolds as cells between cells without points, with their bounding manifolds.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.TwoClosed

/-!
# Closed manifolds as cells of the componentwise-signature bordism bicategory

A closed oriented surface with a componentwise bounding 3-manifold is a 1-morphism of the
componentwise-signature bordism bicategory between objects without points, and a closed
oriented 3-manifold with a componentwise bounding 4-manifold represents a 2-morphism between
1-morphisms without points.

## Main definitions

* `BordismB.CSig.Hom.ofClosed A B X o V hV`: a closed oriented surface `X` with a componentwise
  bounding 3-manifold `V`, as a 1-morphism between objects `A`, `B` without points.
* `BordismB.CSig.TwoHom.ofClosed f g X o W hW`: a closed oriented 3-manifold `X` with a
  componentwise bounding 4-manifold `W`, as a representative of a 2-morphism between
  1-morphisms `f`, `g` whose closed-up surfaces have no points.

## Main results

* `BordismB.CSig.isClosedUpSurface_ofClosed`, `BordismB.CSig.isClosedUpBordism_ofClosed`: the
  closed-up manifold of a closed manifold is the manifold itself.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace CSig

open ClosedOrientedManifold (empty)

/-- The bounding surface of an object without points has no points. -/
theorem Obj.isEmpty_bounding (A : Obj) [IsEmpty A.manifold.carrier] :
    IsEmpty A.bounding.carrier :=
  ⟨fun w => (A.componentwise.1 w).elim fun x _ => isEmptyElim x⟩

section Hom

variable (A B : Obj) [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier] (X : Type)
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (1 + 1)) X]
  [IsManifold (𝓡∂ (1 + 1)) ∞ X] [BoundarylessManifold (𝓡∂ (1 + 1)) X]
  (o : Manifold.Orientation (𝓡∂ (1 + 1)) X)

/-- Between objects without points, the closed-up surface of a closed surface is the surface
itself. -/
theorem isClosedUpSurface_ofClosed (iIn : A.bounding.carrier → X)
    (iOut : B.bounding.reverse.carrier → X) :
    IsClosedUpSurface A.bounding (BordismB.ofClosed X o) B.bounding (BordismB.ofClosed X o) iIn
      id iOut := by
  have hA := A.isEmpty_bounding
  have hB : IsEmpty B.bounding.reverse.carrier := B.isEmpty_bounding
  obtain rfl : iIn = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain rfl : iOut = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  exact ⟨BordismB.ofClosed X o, _, _, _, isGluing_ofClosed_right X o A.bounding,
    isGluing_ofClosed_left X o B.bounding.reverse, rfl, rfl⟩

/-- A closed oriented surface `X` with a componentwise bounding 3-manifold `V`, as a 1-morphism
between two objects `A` and `B` without points.  Its surface and its closed-up surface are
`X`. -/
def Hom.ofClosed
    (V : TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.ofClosed X o))
    (hV : IsComponentwise fun p : X => V.targetCollar (Manifold.halfLineMk 0, p)) : Hom A B where
  bordism := BordismB.ofClosed X o
  closed := BordismB.ofClosed X o
  inclIn := fun w => (A.isEmpty_bounding).elim w
  inclBordism := id
  inclOut := fun w => (B.isEmpty_bounding).elim w
  isClosedUp := isClosedUpSurface_ofClosed A B X o _ _
  bounding := V
  componentwise := hV

end Hom

section TwoHom

variable {A B : Obj} (f g : Hom A B)

/-- A 1-morphism whose closed-up surface has no points has a surface without points. -/
theorem Hom.isEmpty_bordism [IsEmpty f.closed.carrier] : IsEmpty f.bordism.carrier :=
  ⟨fun p => isEmptyElim (f.inclBordism p)⟩

/-- A 1-morphism whose closed-up surface has no points has a bounding 3-manifold without
points. -/
theorem Hom.isEmpty_bounding [IsEmpty f.closed.carrier] : IsEmpty f.bounding.carrier :=
  ⟨fun w => (f.componentwise.1 w).elim fun x _ => isEmptyElim x⟩

/-- A 1-morphism whose closed-up surface has no points starts at an object whose bounding
surface has no points. -/
theorem Hom.isEmpty_bounding_source [IsEmpty f.closed.carrier] : IsEmpty A.bounding.carrier :=
  ⟨fun p => isEmptyElim (f.inclIn p)⟩

/-- A 1-morphism whose closed-up surface has no points ends at an object whose bounding
surface has no points. -/
theorem Hom.isEmpty_bounding_target [IsEmpty f.closed.carrier] : IsEmpty B.bounding.carrier :=
  ⟨fun p => isEmptyElim (f.inclOut p)⟩

/-- A 1-morphism whose closed-up surface has no points starts at an object without points. -/
theorem Hom.isEmpty_manifold_source [IsEmpty f.closed.carrier] : IsEmpty A.manifold.carrier :=
  ⟨fun x => isEmptyElim (f.inclIn (A.bounding.outCollar (Manifold.halfLineMk 0, x)))⟩

/-- A 1-morphism whose closed-up surface has no points ends at an object without points. -/
theorem Hom.isEmpty_manifold_target [IsEmpty f.closed.carrier] : IsEmpty B.manifold.carrier :=
  ⟨fun x => isEmptyElim (f.inclOut (B.bounding.outCollar (Manifold.halfLineMk 0, x)))⟩

variable [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] (X : Type) [TopologicalSpace X]
  [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)

/-- Between 1-morphisms whose closed-up surfaces have no points, the closed-up 3-manifold of a
closed 3-manifold is the manifold itself. -/
theorem isClosedUpBordism_ofClosed [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
    [IsEmpty f.bordism.carrier] [IsEmpty g.bordism.carrier] (iS : f.bounding.carrier → X)
    (iIn : (TwoBordism.cylinder A.bounding).carrier → X)
    (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → X)
    (iT : g.bounding.carrier → X) :
    IsClosedUpBordism (TwoBordism.ofClosed f.bordism g.bordism X o)
      (TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))
        X o) iS iIn id iOut iT := by
  have h1 := f.isEmpty_bounding
  have h2 := g.isEmpty_bounding
  have h3 := f.isEmpty_bounding_source
  have h4 : IsEmpty B.bounding.reverse.carrier := f.isEmpty_bounding_target
  have h5 : IsEmpty (TwoBordism.cylinder A.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × A.bounding.carrier))
  have h6 : IsEmpty (TwoBordism.cylinder B.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × B.bounding.reverse.carrier))
  obtain rfl : iS = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain rfl : iIn = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain rfl : iOut = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain rfl : iT = fun w => isEmptyElim w := funext fun w => isEmptyElim w
  obtain ⟨G, a₁, a₂, c, hf₁, hf₂, hfi, hfs⟩ := f.isClosedUp
  obtain ⟨G', b₁, b₂, d, hg₁, hg₂, hgi, hgs⟩ := g.isClosedUp
  have hG : IsEmpty G.carrier :=
    ⟨fun p => (hf₁.2.2.1.1 ▸ mem_univ p : p ∈ range a₁ ∪ range a₂).elim
      (fun ⟨q, _⟩ => isEmptyElim q) fun ⟨q, _⟩ => isEmptyElim q⟩
  have hG' : IsEmpty G'.carrier :=
    ⟨fun p => (hg₁.2.2.1.1 ▸ mem_univ p : p ∈ range b₁ ∪ range b₂).elim
      (fun ⟨q, _⟩ => isEmptyElim q) fun ⟨q, _⟩ => isEmptyElim q⟩
  exact ⟨G, G', TwoBordism.ofClosed G G' X o, TwoBordism.ofClosed f.closed g.closed X o,
    TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) g.closed X o, a₁, a₂, b₁, b₂, c, d,
    fun w => isEmptyElim w, id, id, fun w => isEmptyElim w, fun w => isEmptyElim w, id, id,
    TwoBordism.isHorizontalGluing_ofClosed_right X o hf₁ hg₁ (TwoBordism.cylinder A.bounding),
    TwoBordism.isHorizontalGluing_ofClosed_left X o hf₂ hg₂
      (TwoBordism.cylinder B.bounding.reverse),
    ⟨hfi.symm, hfs.symm, hgi.symm, hgs.symm⟩,
    TwoBordism.isVerticalGluing_ofClosed_right X o f.bounding,
    isSeamGluing_of_isEmpty_right _ _ _ _ _ _, funext fun w => isEmptyElim w,
    funext fun w => isEmptyElim w, rfl, funext fun w => isEmptyElim w⟩

/-- A closed oriented 3-manifold `X` with a componentwise bounding 4-manifold `W`, as a
representative of a 2-morphism between two 1-morphisms `f` and `g` whose closed-up surfaces
have no points.  Its bordism and its closed-up 3-manifold are `X`. -/
def TwoHom.ofClosed (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o)
    (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p)) : TwoHom f g :=
  haveI := f.isEmpty_manifold_source
  haveI := f.isEmpty_manifold_target
  haveI := f.isEmpty_bordism
  haveI := g.isEmpty_bordism
  { bordism := TwoBordism.ofClosed f.bordism g.bordism X o
    closed := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
      (emptyBordism (empty 1) (empty 1)) X o
    inclSource := fun w => (f.isEmpty_bounding).elim w
    inclIn := fun w => (f.isEmpty_bounding_source).elim w.2
    inclBordism := id
    inclOut := fun w => (f.isEmpty_bounding_target).elim w.2
    inclTarget := fun w => (g.isEmpty_bounding).elim w
    isClosedUp := isClosedUpBordism_ofClosed f g X o _ _ _ _
    bounding := W
    componentwise := hW }

end TwoHom

end CSig

end BordismB
