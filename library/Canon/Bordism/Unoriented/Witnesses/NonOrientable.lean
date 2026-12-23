/-
Bordisms without an orientation.
-/
import Canon.Lemmas.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Witnesses.KleinBottle
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Bordisms that are not oriented bordisms

An unoriented bordism whose manifold is not orientable is not equivalent to the bordism
underlying any oriented bordism.  Such bordisms exist: a closed manifold which is not orientable
is a bordism from the empty manifold to itself.

## Main definitions

* `Unoriented.BordismB.ofClosed X hX`: a compact manifold `X` without boundary, as a bordism from
  the empty manifold to the empty manifold.

## Main results

* `Unoriented.BordismB.Equiv.isOrientable`: a bordism equivalent to the bordism underlying an
  oriented bordism has an orientable manifold.
* `Unoriented.BordismB.not_equiv_forget_ofClosed`: a closed manifold which is not orientable is
  not equivalent, as a bordism between empty manifolds, to the bordism underlying an oriented one.
* `Unoriented.BordismB.kleinBottle`, `Unoriented.BordismB.not_kleinBottle_equiv_forget`,
  `Unoriented.BordismB.forget_ne_mk_kleinBottle`: the Klein bottle is a bordism of dimension two
  between empty manifolds which underlies no oriented bordism, and its class is not the image of
  a morphism of the oriented bordism category.
* `Unoriented.BordismB.reflectionTorusBundle`,
  `Unoriented.BordismB.not_reflectionTorusBundle_equiv_forget`: the same in dimension three, for
  the torus bundle over the circle whose monodromy is a reflection of the torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ}

/-- A bordism which is equivalent to the bordism underlying an oriented bordism has an
orientable manifold: the orientation is pulled back along the diffeomorphism. -/
theorem Equiv.isOrientable {M N : _root_.BordismB.ClosedOrientedManifold m}
    {V : BordismB M.forget N.forget} {W : _root_.BordismB M N} (h : V.Equiv W.forget) :
    Manifold.IsOrientableB (𝓡∂ (m + 1)) V.carrier := by
  obtain ⟨ψ, -, -⟩ := h
  have hψ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 ψ := ψ.contMDiff.of_le (by simp)
  exact Manifold.IsOrientableB.of_bijective_mfderiv ⟨W.orientation⟩ hψ fun x =>
    (ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp)

/-- A compact Hausdorff manifold `X` of dimension `m + 1` without boundary points, as a bordism
from the empty manifold to the empty manifold. -/
def ofClosed (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hX : (𝓡∂ (m + 1)).boundary X = ∅) :
    BordismB (ClosedManifold.empty m) (ClosedManifold.empty m) where
  carrier := X
  inCollar := fun p => isEmptyElim p.2
  outCollar := fun p => isEmptyElim p.2
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (fun p => isEmptyElim p.2)
      (fun p => isEmptyElim p.2)
  injective_collar := Manifold.injective_elimCollar
      (fun p => isEmptyElim p.2)
      (fun p => isEmptyElim p.2)
      (by
        rw [Set.disjoint_left]
        rintro - ⟨p, -⟩
        exact isEmptyElim p.2)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (by
        rw [hX]
        ext x
        simp only [Set.mem_empty_iff_false, Set.mem_union, Set.mem_image, false_iff, not_or]
        constructor <;> (rintro ⟨p, -⟩; exact isEmptyElim p.2))

/-- The points of the bordism of a closed manifold are the points of the manifold. -/
theorem ofClosed_carrier (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hX : (𝓡∂ (m + 1)).boundary X = ∅) : (ofClosed X hX).carrier = X :=
  rfl

/-- The manifold of an oriented bordism is orientable, so it is not diffeomorphic to a manifold
which is not orientable. -/
theorem isEmpty_diffeomorph_carrier_of_not_isOrientable {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hno : ¬ Manifold.IsOrientableB (𝓡∂ (m + 1)) X) {M N : _root_.BordismB.ClosedOrientedManifold m}
    (W : _root_.BordismB M N) : IsEmpty (X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier) := by
  refine ⟨fun ψ => hno ?_⟩
  have hψ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 ψ := ψ.contMDiff.of_le (by simp)
  exact Manifold.IsOrientableB.of_bijective_mfderiv ⟨W.orientation⟩ hψ fun x =>
    (ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp)

/-- A closed manifold which is not orientable, seen as a bordism from the empty manifold to
itself, is not equivalent to the bordism underlying any oriented bordism from the empty manifold
to itself. -/
theorem not_equiv_forget_ofClosed (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hX : (𝓡∂ (m + 1)).boundary X = ∅) (hno : ¬ Manifold.IsOrientableB (𝓡∂ (m + 1)) X)
    (W : _root_.BordismB (_root_.BordismB.ClosedOrientedManifold.empty m)
      (_root_.BordismB.ClosedOrientedManifold.empty m)) :
    ¬ (ofClosed X hX).Equiv W.forget := fun h =>
  hno (Equiv.isOrientable (M := _root_.BordismB.ClosedOrientedManifold.empty m)
    (N := _root_.BordismB.ClosedOrientedManifold.empty m) (V := ofClosed X hX) h)

/-- The class of a closed manifold which is not orientable is not the image, under forgetting
the orientations, of any morphism of the oriented bordism category from the empty manifold to
itself. -/
theorem forget_ne_mk_ofClosed (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    (hX : (𝓡∂ (m + 1)).boundary X = ∅) (hno : ¬ Manifold.IsOrientableB (𝓡∂ (m + 1)) X)
    (f : _root_.BordismB.Hom (_root_.BordismB.ClosedOrientedManifold.empty m)
      (_root_.BordismB.ClosedOrientedManifold.empty m)) :
    f.forget ≠ Hom.mk (ofClosed X hX) := by
  obtain ⟨W, rfl⟩ := _root_.BordismB.Hom.exists_rep f
  intro h
  exact not_equiv_forget_ofClosed X hX hno W
    ((equiv_equivalence _ _).symm (Quotient.exact h))

/-- The Klein bottle, as a bordism of dimension two from the empty manifold to itself. -/
def kleinBottle : BordismB (ClosedManifold.empty 1) (ClosedManifold.empty 1) :=
  ofClosed Manifold.KleinBottle Manifold.KleinBottle.boundary_eq_empty

/-- The manifold of the Klein bottle bordism is not orientable. -/
theorem not_isOrientable_kleinBottle : ¬ Manifold.IsOrientableB (𝓡∂ 2) kleinBottle.carrier :=
  Manifold.KleinBottle.not_isOrientable

/-- The Klein bottle is not equivalent to the bordism underlying any oriented bordism from the
empty manifold to itself. -/
theorem not_kleinBottle_equiv_forget
    (W : _root_.BordismB (_root_.BordismB.ClosedOrientedManifold.empty 1)
      (_root_.BordismB.ClosedOrientedManifold.empty 1)) : ¬ kleinBottle.Equiv W.forget :=
  not_equiv_forget_ofClosed _ _ Manifold.KleinBottle.not_isOrientable W

/-- The class of the Klein bottle, an endomorphism of the empty manifold in the unoriented
bordism category of dimension two, is not the image of a morphism of the oriented bordism
category: forgetting the orientations is not surjective on morphisms. -/
theorem forget_ne_mk_kleinBottle
    (f : _root_.BordismB.Hom (_root_.BordismB.ClosedOrientedManifold.empty 1)
      (_root_.BordismB.ClosedOrientedManifold.empty 1)) : f.forget ≠ Hom.mk kleinBottle :=
  forget_ne_mk_ofClosed _ _ Manifold.KleinBottle.not_isOrientable f

/-- The torus bundle over the circle whose monodromy is a reflection of the torus, as a bordism
of dimension three from the empty surface to itself. -/
def reflectionTorusBundle : BordismB (ClosedManifold.empty 2) (ClosedManifold.empty 2) :=
  ofClosed Manifold3.ReflectionTorusBundle Manifold3.ReflectionTorusBundle.boundary_eq_empty

/-- The torus bundle of the reflection is not equivalent to the bordism underlying any oriented
bordism from the empty surface to itself. -/
theorem not_reflectionTorusBundle_equiv_forget
    (W : _root_.BordismB (_root_.BordismB.ClosedOrientedManifold.empty 2)
      (_root_.BordismB.ClosedOrientedManifold.empty 2)) : ¬ reflectionTorusBundle.Equiv W.forget :=
  not_equiv_forget_ofClosed _ _ Manifold3.ReflectionTorusBundle.not_isOrientable W

end BordismB

end Unoriented
