/-
Tests of the bordism of a diffeomorphism.
-/
import Canon.Bordism.Companion
import Canon.Bordism.Category
import Canon.Bordism.Monoidal
import Canon.Bordism.SquareCell.Sanity
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Oriented.BordismData

/-!
# Tests of the bordism of an oriented diffeomorphism

Its manifold, orientation and incoming end are those of the cylinder over the source; the point
`(1, x)` lies over `φ x` at the outgoing end.  The identity gives the identity 1-morphism and the
classes compose as the diffeomorphisms do, so that these bordisms are invertible.  The exchange of two copies of a manifold with a point
does not give the identity, not even up to equivalence.
-/

namespace Oriented.CobBicat.CompanionSanity

open CategoryTheory Bicategory
open BordismB
open scoped ContDiff

variable {m : ℕ} {X Y Z : CobBicat m}

/-- The incoming end is the end of the cylinder over the source. -/
theorem companion_inCollar (φ : Tight X Y) (q : EuclideanHalfSpace 1 × X.as.carrier) :
    BordismB.inCollar (companion φ) q = (BordismB.cylinder X.as).inCollar q :=
  rfl

/-- The point `(1, x)` is the point `φ x` of the outgoing end, with the same collar. -/
theorem companion_outCollar (φ : Tight X Y) (t : EuclideanHalfSpace 1) (x : X.as.carrier) :
    BordismB.outCollar (companion φ) (t, φ.1 x) = (BordismB.cylinder X.as).outCollar (t, x) :=
  congrArg (fun y => (BordismB.cylinder X.as).outCollar (t, y)) (φ.1.symm_apply_apply x)

/-- The manifold is the cylinder over the source, with its product orientation. -/
theorem orientation_companion (φ : Tight X Y) :
    (BordismB.cylinder X.as).orientation.Preserves (BordismB.orientation (companion φ)) id :=
  Manifold.Orientation.Preserves.id _

/-- **The other model.**  The cylinder over the target whose incoming end is read through `φ` is
an equivalent bordism, so that it does not matter over which of the two manifolds the cylinder is
built. -/
theorem equiv_companion_relabelIn (φ : Tight X Y) :
    BordismB.Equiv (companion φ) ((BordismB.cylinder Y.as).relabelIn φ.1 φ.2) :=
  BordismB.ofDiffeo_equiv_relabelIn_cylinder φ.1 φ.2

/-- The identity diffeomorphism gives the identity 1-morphism. -/
theorem companion_refl (X : CobBicat m) : companion (Tight.refl X) = 𝟙 X :=
  rfl

/-- The classes of the bordisms compose as the diffeomorphisms do. -/
theorem mk_companion_comp (φ : Tight X Y) (ψ : Tight Y Z) :
    (Hom.mk (companion φ)).comp (Hom.mk (companion ψ)) = Hom.mk (companion (φ.trans ψ)) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq φ.1 φ.2 ψ.1 ψ.2 _

/-- For diffeomorphisms of one object to itself: the class of `φ` followed by that of `ψ` is the
class of `φ` followed by `ψ`, not that of the composite in the other order. -/
theorem mk_companion_comp_endo (X : CobBicat m) (φ ψ : Tight X X) :
    (Hom.mk (companion φ)).comp (Hom.mk (companion ψ)) = Hom.mk (companion (φ.trans ψ)) :=
  mk_companion_comp φ ψ

/-- The bordism of a diffeomorphism is invertible up to 2-isomorphism, with the bordism of the
inverse diffeomorphism as its inverse. -/
theorem nonempty_iso_companion_symm (φ : Tight X Y) :
    Nonempty (companion φ ≫ companion φ.symm ≅ 𝟙 X) ∧
      Nonempty (companion φ.symm ≫ companion φ ≅ 𝟙 Y) :=
  ⟨⟨cancelMarks (Tight.trans_symm φ)⟩, ⟨cancelMarks (Tight.symm_trans φ)⟩⟩

/-- The exchange of two copies of a manifold, as an oriented diffeomorphism. -/
noncomputable abbrev exchange (M : ClosedOrientedManifold m) :
    Tight (m := m) (CobBicat.of (M.sum M)) (CobBicat.of (M.sum M)) :=
  ⟨ClosedOrientedManifold.sumComm M M, ClosedOrientedManifold.preserves_sumComm M M⟩

/-- Failure: the exchange of two copies of a manifold with a point does not give the identity. -/
theorem companion_exchange_ne_id (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    companion (exchange M) ≠ BordismB.cylinder (M.sum M) := fun h =>
  Hom.ofDiffeo_sumComm_ne_id M
    (congrArg (fun B : BordismB (M.sum M) (M.sum M) => Hom.mk B) h)

/-- Failure: for two positive points it is not even an equivalent bordism. -/
theorem not_equiv_companion_point :
    ¬ BordismB.Equiv (companion (exchange point)) (BordismB.cylinder (point.sum point)) :=
  fun h =>
    haveI : Nonempty point.carrier := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 0)))
    Hom.ofDiffeo_sumComm_ne_id point (Hom.mk_eq_mk_iff.2 h)

/-- Two diffeomorphisms between the same objects may give different bordisms. -/
theorem exists_companion_ne :
    ∃ (X Y : CobBicat 0) (φ ψ : Tight X Y), companion φ ≠ companion ψ :=
  haveI : Nonempty point.carrier := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 0)))
  ⟨_, _, exchange point, Tight.refl _, companion_exchange_ne_id point⟩

open scoped Manifold in
/-- **Companionship** (Definition 3.15): the two squares of cylinders that have `φ` on one pair of
opposite edges and identities on the other give 2-morphisms between `companion φ` and the identity
1-morphisms, and these are the comparisons of `companion φ` with the two composites. -/
theorem exists_companion_squares (φ : Tight X Y) :
    (∃ h : BordismB.IsOver (Tight.refl X).1 φ.1 (S := companion (Tight.refl X)) (T := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X).1),
      (squareCell (f := companion (Tight.refl X)) (g := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X).1) h).hom =
        (companionComp (Tight.refl X) φ).hom ≫ 𝟙 _ ≫ (companionComp (Tight.refl X) φ).inv) ∧
    ∃ h : BordismB.IsOver φ.1 (Tight.refl Y).1 (S := companion φ) (T := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ.1),
      (squareCell (f := companion φ) (g := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ.1) h).hom =
        (companionComp φ (Tight.refl Y)).hom ≫ 𝟙 _ ≫ (companionComp φ (Tight.refl Y)).inv :=
  ⟨SquareCellSanity.squareCell_companion rfl, SquareCellSanity.squareCell_companion rfl⟩

/-- The two squares satisfy the equations of Definition 3.15. -/
theorem companion_equations (φ : Tight X Y) :
    ∃ (hβ : BordismB.IsOver (Tight.refl X).1 φ.1 (S := companion (Tight.refl X))
        (T := companion φ) (cylinderCongrDiffeomorph (Tight.refl X).1))
      (hα : BordismB.IsOver φ.1 (Tight.refl Y).1 (S := companion φ)
        (T := companion (Tight.refl Y)) (cylinderCongrDiffeomorph φ.1)),
      ((α_ _ _ _).inv ≫
          (squareCell (f := companion (Tight.refl X)) (g := companion φ)
            (cylinderCongrDiffeomorph (Tight.refl X).1) hβ).hom ▷ companion (Tight.refl Y) ≫
          (α_ _ _ _).hom ≫ companion (Tight.refl X) ◁
            (squareCell (f := companion φ) (g := companion (Tight.refl Y))
              (cylinderCongrDiffeomorph φ.1) hα).hom ≫
          (α_ _ _ _).inv ≫ (companionComp (Tight.refl X) φ).hom ▷ companion (Tight.refl Y) =
        (𝟙 X ◁ (companionComp φ (Tight.refl Y)).hom ≫ (λ_ (companion φ)).hom ≫
          (ρ_ (companion φ)).inv :)) ∧
      ((α_ _ _ _).hom ≫ companion (Tight.refl X) ◁
          (squareCell (f := companion φ) (g := companion (Tight.refl Y))
            (cylinderCongrDiffeomorph φ.1) hα).hom ≫
          (α_ _ _ _).inv ≫
          (squareCell (f := companion (Tight.refl X)) (g := companion φ)
            (cylinderCongrDiffeomorph (Tight.refl X).1) hβ).hom ▷ companion (Tight.refl Y) ≫
          (α_ _ _ _).hom =
        ((ρ_ (𝟙 X ≫ companion φ)).hom ≫ (λ_ (companion φ)).hom ≫ (ρ_ (companion φ)).inv ≫
          (λ_ (companion φ ≫ 𝟙 Y)).inv :)) :=
  SquareCellSanity.companion_equations φ

end Oriented.CobBicat.CompanionSanity
