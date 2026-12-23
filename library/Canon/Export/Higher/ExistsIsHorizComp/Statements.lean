import Canon.Bordism.Gluing
import Canon.Bordism.TwoGluing
import Canon.Bordism.Unoriented.Gluing
import Canon.Bordism.Unoriented.TwoGluing

/-!
# Horizontal composites of bordisms between bordisms in dimensions 0, 1, 2

Two surfaces with corners that share a side can be glued along it.  The statement is made for
surfaces without orientation and for oriented ones.
-/

open scoped Manifold ContDiff

namespace Export

/-- In dimensions 0, 1, 2 horizontal composites exist.  Let `S, T` be 1-bordisms from `X` to `Y`
and `S', T'` from `Y` to `Z`.  The glued 1-bordisms `S ∪ S'` and `T ∪ T'` exist, and for every
presentation of them as gluings along `Y`, a 2-bordism from `S` to `T` and a 2-bordism from `S'`
to `T'` have a horizontal composite between the two glued 1-bordisms: a surface glued from the
two along the side `[0, 1] × Y` by the collars of that side.  The first half is about manifolds
without orientation, the second about oriented ones.

Convention: unoriented and oriented are both asserted; the glued 1-bordisms are any presentations as gluings, whose existence is asserted too; in the unoriented half 2-bordisms are taken up to diffeomorphism relative to the boundary.

Catalogue: qt-thm-w-export-exists-ishorizcomp -/
theorem exists_horizontalComposite :
    (∀ {X Y Z : Unoriented.BordismB.ClosedManifold 0} (S T : Unoriented.BordismB X Y)
        (S' T' : Unoriented.BordismB Y Z),
      (∃ (A : Unoriented.BordismB X Z) (a₁ : S.carrier → A.carrier)
          (a₂ : S'.carrier → A.carrier), Unoriented.BordismB.IsGluing S S' A a₁ a₂) ∧
      (∃ (B : Unoriented.BordismB X Z) (b₁ : T.carrier → B.carrier)
          (b₂ : T'.carrier → B.carrier), Unoriented.BordismB.IsGluing T T' B b₁ b₂) ∧
      ∀ (A B : Unoriented.BordismB X Z) (a₁ : S.carrier → A.carrier)
        (a₂ : S'.carrier → A.carrier) (b₁ : T.carrier → B.carrier)
        (b₂ : T'.carrier → B.carrier),
        Unoriented.BordismB.IsGluing S S' A a₁ a₂ →
        Unoriented.BordismB.IsGluing T T' B b₁ b₂ →
        ∀ (f : Unoriented.BordismB.TwoBordism.Class S T)
          (g : Unoriented.BordismB.TwoBordism.Class S' T'),
          ∃ h : Unoriented.BordismB.TwoBordism.Class A B,
            Unoriented.BordismB.TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g h) ∧
    ∀ {X Y Z : BordismB.ClosedOrientedManifold 0} (S T : BordismB X Y) (S' T' : BordismB Y Z),
      (∃ (A : BordismB X Z) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier),
          BordismB.IsGluing S S' A a₁ a₂) ∧
      (∃ (B : BordismB X Z) (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier),
          BordismB.IsGluing T T' B b₁ b₂) ∧
      ∀ (A B : BordismB X Z) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
        (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier),
        BordismB.IsGluing S S' A a₁ a₂ → BordismB.IsGluing T T' B b₁ b₂ →
        ∀ (W : BordismB.TwoBordism S T) (W' : BordismB.TwoBordism S' T'),
          ∃ (U : BordismB.TwoBordism A B) (j : W.carrier → U.carrier)
            (j' : W'.carrier → U.carrier),
            BordismB.TwoBordism.IsHorizontalGluing W W' U a₁ a₂ b₁ b₂ j j' :=
  sorry

end Export
