/-
Tests of the bordism of a diffeomorphism.
-/
import Canon.Bordism.Unoriented.Companion
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.SquareCell.Sanity
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.CompanionEquations

/-!
# Tests of the bordism of a diffeomorphism

Its manifold and incoming end are those of the cylinder over the source and its outgoing end is
read through the diffeomorphism.  An identity gives the identity 1-morphism and the classes
compose as the diffeomorphisms do.  For the exchange of two copies of a point it is not the
identity.
-/

namespace Unoriented.CobBicat.CompanionSanity

open CategoryTheory Bicategory
open Unoriented.BordismB
open scoped ContDiff

variable {m : ℕ} {X Y Z : CobBicat m}

/-- The incoming end is the end of the cylinder. -/
theorem companion_inCollar (φ : Tight X Y) (q : EuclideanHalfSpace 1 × ClosedManifold.carrier X) :
    BordismB.inCollar (companion φ) q = (BordismB.cylinder X).inCollar q :=
  rfl

/-- For a diffeomorphism of an object with itself too, the incoming end is not moved. -/
theorem companion_inCollar_endo (X : CobBicat m) (φ : Tight X X)
    (q : EuclideanHalfSpace 1 × ClosedManifold.carrier X) :
    BordismB.inCollar (companion φ) q = (BordismB.cylinder X).inCollar q :=
  rfl

/-- The point `(1, x)` is the point `φ x` of the outgoing end. -/
theorem companion_outCollar (φ : Tight X Y) (t : EuclideanHalfSpace 1)
    (x : ClosedManifold.carrier X) :
    BordismB.outCollar (companion φ) (t, φ x) = (BordismB.cylinder X).outCollar (t, x) :=
  congrArg (fun y => (BordismB.cylinder X).outCollar (t, y)) (φ.symm_apply_apply x)

/-- The identity diffeomorphism gives the identity 1-morphism. -/
theorem companion_refl (X : CobBicat m) : companion (Tight.refl X) = 𝟙 X :=
  rfl

/-- The classes of the bordisms compose as the diffeomorphisms do. -/
theorem mk_companion_comp (φ : Tight X Y) (ψ : Tight Y Z) :
    (Hom.mk (companion φ)).comp (Hom.mk (companion ψ)) = Hom.mk (companion (φ.trans ψ)) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq φ ψ

/-- For the diffeomorphisms of one object to itself: `φ` followed by `ψ` gives the class of
`φ` followed by that of `ψ`, not the classes in the other order. -/
theorem mk_companion_comp_endo (X : CobBicat m) (φ ψ : Tight X X) :
    (Hom.mk (companion φ)).comp (Hom.mk (companion ψ)) = Hom.mk (companion (φ.trans ψ)) :=
  mk_companion_comp φ ψ

/-- Failure: the exchange of two copies of a manifold with a point does not give the identity. -/
theorem companion_sumComm_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    companion (m := m) (X := M.sum M) (Y := M.sum M) (ClosedManifold.sumComm M M) ≠
      BordismB.cylinder (M.sum M) := fun h =>
  ClosedManifold.braiding_hom_ne_id M
    (congrArg (fun B : BordismB (M.sum M) (M.sum M) => Hom.mk B) h)

/-- Failure: for any manifold with a point the exchange of two copies is not even equivalent to
the cylinder, so its class is not that of the identity. -/
theorem not_equiv_companion_exchange {m : ℕ} (M : ClosedManifold m) [Nonempty M.carrier] :
    ¬ BordismB.Equiv (companion (m := m) (X := M.sum M) (Y := M.sum M)
      (ClosedManifold.sumComm M M)) (BordismB.cylinder (M.sum M)) := fun h =>
  ClosedManifold.braiding_hom_ne_id M (Hom.mk_eq_mk_iff.2 h)

/-- Failure: for two points it is not even an equivalent bordism. -/
theorem not_equiv_companion_point :
    ¬ BordismB.Equiv (companion (m := 0) (X := point.sum point) (Y := point.sum point)
      (ClosedManifold.sumComm point point)) (BordismB.cylinder (point.sum point)) := fun h =>
  ClosedManifold.braiding_hom_ne_id point (Hom.mk_eq_mk_iff.2 h)

/-- Two diffeomorphisms between the same objects can give bordisms of different classes. -/
theorem exists_companion_ne :
    ∃ (X Y : CobBicat 0) (φ ψ : Tight X Y), ¬ BordismB.Equiv (companion φ) (companion ψ) :=
  ⟨_, _, ClosedManifold.sumComm point point, Tight.refl _, not_equiv_companion_point⟩

/-- **Companionship** (Definition 3.15): the two squares of cylinders that have `φ` on one pair of
opposite edges and identities on the other give 2-morphisms between `companion φ` and the identity
1-morphisms, and these are the comparisons of `companion φ` with the two composites. -/
theorem exists_companion_squares (φ : Tight X Y) :
    (∃ h : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X)),
      (squareCell (f := companion (Tight.refl X)) (g := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X)) h).hom =
        (companionComp (Tight.refl X) φ).hom ≫ 𝟙 _ ≫ (companionComp (Tight.refl X) φ).inv) ∧
    ∃ h : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ),
      (squareCell (f := companion φ) (g := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ) h).hom =
        (companionComp φ (Tight.refl Y)).hom ≫ 𝟙 _ ≫ (companionComp φ (Tight.refl Y)).inv :=
  ⟨SquareCellSanity.squareCell_companion rfl, SquareCellSanity.squareCell_companion rfl⟩

/-- **The first equation of Definition 3.15**: the square over `(id, φ)` pasted to that over
`(φ, id)` is the square of the identity 1-morphisms over `(φ, φ)`. -/
theorem companion_equation_vertical (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ))
    (h : BordismB.IsOver ((Tight.refl X).trans φ) (φ.trans (Tight.refl Y))
      (S := companion (Tight.refl X)) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    companion (Tight.refl X) ◁ (companionComp φ (Tight.refl Y)).hom ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h).hom =
      (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
          (companionComp (Tight.refl X) φ).hom ▷ companion (Tight.refl Y) :=
  CobBicat.companion_equation_vertical φ h₁ h₂ h

/-- **The second equation of Definition 3.15**: side by side the two squares are the composite
of the unitors, the identity square of the companion. -/
theorem companion_equation_horizontal (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom =
      (ρ_ (𝟙 X ≫ companion φ)).hom ≫ (λ_ (companion φ)).hom ≫
        (ρ_ (companion φ)).inv ≫ (λ_ (companion φ ≫ 𝟙 Y)).inv :=
  CobBicat.companion_equation_horizontal φ h₁ h₂

/-- The bordism of a diffeomorphism is an adjoint equivalence, with inverse the bordism of the
inverse diffeomorphism. -/
theorem exists_equivalence_companion (φ : Tight X Y) :
    ∃ e : Bicategory.Equivalence X Y, e.hom = companion φ ∧ e.inv = companion φ.symm :=
  CobBicat.exists_equivalence_companion φ

/-- The bordism of the inverse diffeomorphism is a right and a left adjoint. -/
theorem nonempty_adjunction_companion (φ : Tight X Y) :
    Nonempty (Bicategory.Adjunction (companion φ) (companion φ.symm)) ∧
      Nonempty (Bicategory.Adjunction (companion φ.symm) (companion φ)) :=
  CobBicat.nonempty_adjunction_companion φ

/-- **The other model.**  The cylinder over the target whose incoming end is read through `φ` is
equivalent to the bordism of `φ`, so that it does not matter over which of the two manifolds the
cylinder is built. -/
theorem equiv_companion_relabelIn (φ : Tight X Y) :
    BordismB.Equiv (companion φ) ((BordismB.cylinder Y).relabelIn φ) :=
  ⟨(companionDiffeo φ).toDiffeomorph, (companionDiffeo φ).inCollar,
    (companionDiffeo φ).outCollar⟩

/-- The bordism of the exchange of two points is an involution of the bordism category which is
not the identity. -/
theorem mk_companion_point_involution :
    (Hom.mk (companion (m := 0) (X := point.sum point) (Y := point.sum point)
        (ClosedManifold.sumComm point point))).comp
      (Hom.mk (companion (m := 0) (X := point.sum point) (Y := point.sum point)
        (ClosedManifold.sumComm point point))) =
      Hom.mk (BordismB.cylinder (point.sum point)) := by
  refine (mk_companion_comp _ _).trans ?_
  refine congrArg (fun B : BordismB (point.sum point) (point.sum point) => Hom.mk B) ?_
  refine Eq.trans (congrArg companion ?_) (companion_refl (m := 0) (point.sum point))
  ext x
  rcases x with x | x <;> rfl

/-- The bordism of a disjoint union of diffeomorphisms is, up to an invertible 2-morphism, the
disjoint union of their bordisms. -/
theorem nonempty_iso_companion_sum {X' Y' : CobBicat m} (φ : Tight X X') (ψ : Tight Y Y') :
    Nonempty (homSum (companion φ) (companion ψ) ≅ companion (φ.sum ψ)) :=
  ⟨companionSum φ ψ⟩

end Unoriented.CobBicat.CompanionSanity
