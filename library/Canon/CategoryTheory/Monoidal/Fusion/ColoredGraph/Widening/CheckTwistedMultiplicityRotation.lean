import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph


namespace ColoredGraphChecks

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Preadditive C] [Linear k C]
variable [LeftRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem twistedMultiplicityRotation_pivot [PivotalCategory C] (Y : Center C) (l : List C)
    (B : C) (φ : TwistedMultiplicitySpace Y (l ++ [B])) :
    twistedMultiplicityRotation k Y l B (PivotalCategory.pivot B) φ =
      rotateMultiplicity k (Y.1 :: l) B (PivotalCategory.pivot B) φ ≫ B ◁ (tensorListAppendIso [Y.1] l).hom ≫
        (α_ B Y.1 (tensorList l)).inv ≫ (Y.2.β B).inv ▷ tensorList l ≫
        (α_ Y.1 B (tensorList l)).hom ≫ Y.1 ◁ (tensorListAppendIso [B] l).inv :=
  rfl

theorem twistedMultiplicityRotation_of_inv_eq_neg (Y : Center C) (l : List C) (B : C)
    (q q' : B ≅ ᘁ(ᘁB : C)) (h : q'.inv = -q.inv) (φ : TwistedMultiplicitySpace Y (l ++ [B])) :
    twistedMultiplicityRotation k Y l B q' φ = -twistedMultiplicityRotation k Y l B q φ := by
  have hn : ∀ X : C, q'.inv ▷ X = -(q.inv ▷ X) := by
    intro X
    rw [h, eq_neg_iff_add_eq_zero, ← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
      MonoidalPreadditive.zero_whiskerRight]
  have hz : ∀ (L : List C) (ψ : MultiplicitySpace (L ++ [B])),
      rotateMultiplicity k L B q' ψ = -rotateMultiplicity k L B q ψ := by
    intro L ψ
    have key : ∀ {O P Q R S : C} (a : O ⟶ P) (b : P ⟶ Q) (f f' : Q ⟶ R) (t : R ⟶ S),
        f' = -f → a ≫ b ≫ f' ≫ t = -(a ≫ b ≫ f ≫ t) := by
      intro O P Q R S a b f f' t e
      rw [e, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg]
    simp only [rotateMultiplicity, LinearMap.coe_mk, AddHom.coe_mk]
    exact key _ _ _ _ _ (hn _)
  change rotateMultiplicity k (Y.1 :: l) B q' φ ≫ _ =
    -(rotateMultiplicity k (Y.1 :: l) B q φ ≫ _)
  rw [hz, Preadditive.neg_comp]

end ColoredGraphChecks
