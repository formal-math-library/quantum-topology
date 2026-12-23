import Canon.Export.Higher.ExistsIsHorizComp.Statements
import Canon.Bordism.Glue
import Canon.Bordism.Unoriented.Glue
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.Unoriented.TwoHGlue

/-!
# Proof that horizontal composites of 2-bordisms exist

The glued 1-bordisms are the collared gluings of the library, and the 2-bordisms are glued along
their common side by the same construction one dimension up.
-/

namespace Export

/-- In dimensions 0, 1, 2 horizontal composites exist, without orientation and with orientation.

Route: the argument of the older `exists_isHorizComp` (cut the two surfaces at collars of the
common side and glue) is carried out over the collared bordisms, where it is already
proved: the glued 1-bordisms by `exists_isGluing`, the composite of classes by
`Unoriented.BordismB.TwoBordism.exists_isHGluing`, the oriented composite by
`BordismB.TwoBordism.exists_isHorizontalGluing`. Departure: the older surfaces are embedded in a
Euclidean space with cutting profiles; here they are abstract manifolds with collars, so no
profile is chosen. -/
theorem exists_horizontalComposite_proved :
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
  ⟨fun S T S' T' ↦
    ⟨Unoriented.BordismB.exists_isGluing S S', Unoriented.BordismB.exists_isGluing T T',
      fun _ _ _ _ _ _ hA hB f g ↦
        Unoriented.BordismB.TwoBordism.Class.exists_isHComp hA hB f g⟩,
   fun S T S' T' ↦
    ⟨BordismB.exists_isGluing S S', BordismB.exists_isGluing T T',
      fun _ _ _ _ _ _ hA hB W W' ↦
        BordismB.TwoBordism.exists_isHorizontalGluing hA hB W W'⟩⟩

end Export
