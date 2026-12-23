import Canon.Bridge.Proofs.CraneYetter.Category
import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Norm
import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Symbol
import Canon.DouglasReutter.TenJ

/-!
# The 10j symbols of a delooping

The 10j symbol of a state of a one-object delooping, on 2-morphisms that come from morphisms of
the ribbon category, is the 10j symbol of the ribbon category on these morphisms.

## Main results

* `DouglasReutter.Delooping.endUnitEquiv_backTrace_catTrace`: the traces.
* `DouglasReutter.Delooping.tenJ_true_eq`, `DouglasReutter.Delooping.tenJ_false_eq`
-/

universe w' w v u v₁ u₁ u₂

namespace DouglasReutter.Delooping

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory
  PreAbstractSimplicialComplex

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [Subsingleton B]
  {M : SemistrictMonoidal B} [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  [TensorCat.IsFusion k C] {F : C ⥤ EndUnit M}
  [hFb : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)
  (hi : ∀ A, ∃ h : _ = _, S.coev A = eqToHom h) (he : ∀ A, ∃ h : _ = _, S.ev A = eqToHom h)
  (hC : ∀ A, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
  (hsmul : ∀ {X Y : C} (r : k) (α : X ⟶ Y),
    ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop)
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)
  {V : Type u₂} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (Γ : State M K)
  (a : K.OrdTriangle → C) {Y : K.OrdTriangle → EndUnit M} (hY : ∀ t, HEq (Γ.hom t) (Y t).unmop)
  (e : ∀ t, F.obj (a t) ≅ Y t) (ξ : K.OrdFourSimplex)

include hθ hi he hC hD hsmul hτ

/-- The back trace of the conjugate of the image of an endomorphism is the trace in the ribbon
category, as a scalar. -/
theorem endUnitEquiv_backTrace_catTrace {W : C} {Z : EndUnit M} (i : F.obj W ≅ Z) {A X : B}
    {f : A ⟶ X} {α : f ⟶ f} (g : W ⟶ W) (hg : CellEq α (i.inv ≫ F.map g ≫ i.hom).unmop) :
    h.endUnitEquiv (S.backTrace α) = Canon.endScalar k (Canon.catTrace g) :=
  (DouglasReutter.endUnitEquiv_backTrace h S hi he hC hD hsmul hτ i g hg).trans (by
    rw [TensorCat.otherEndScalar_eq k, CraneYetter.Bridge.catTrace_eq_ribbonTrace hθ])

include hY

/-- The 10j symbol of a positive 4-simplex. -/
theorem tenJ_true_eq {α₀ : Γ.AssocSpace true ξ.face0} {β₁ : Γ.AssocSpace false ξ.face1}
    {α₂ : Γ.AssocSpace true ξ.face2} {β₃ : Γ.AssocSpace false ξ.face3}
    {α₄ : Γ.AssocSpace true ξ.face4}
    {p0123 : a ξ.face4.face1 ⊗ a ξ.face4.face3 ⟶ a ξ.face4.face2 ⊗ a ξ.face4.face0}
    {p0134 : a ξ.face2.face1 ⊗ a ξ.face2.face3 ⟶ a ξ.face2.face2 ⊗ a ξ.face2.face0}
    {p1234 : a ξ.face0.face1 ⊗ a ξ.face0.face3 ⟶ a ξ.face0.face2 ⊗ a ξ.face0.face0}
    {m0124 : a ξ.face3.face2 ⊗ a ξ.face3.face0 ⟶ a ξ.face3.face1 ⊗ a ξ.face3.face3}
    {m0234 : a ξ.face1.face2 ⊗ a ξ.face1.face0 ⟶ a ξ.face1.face1 ⊗ a ξ.face1.face3}
    (c₄ : CellEq α₄ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map p0123 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₂ : CellEq α₂ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map p0134 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₀ : CellEq α₀ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map p1234 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₃ : CellEq β₃ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map m0124 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₁ : CellEq β₁ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map m0234 ≫
        (tensorImageIso F (e _) (e _)).hom).unmop) :
    Γ.tenJOfSign h S ξ true α₀ β₁ α₂ β₃ α₄ =
      Canon.StateSum.tenJPos k p0123 p0134 p1234 m0124 m0234 := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have c := cellEq_pentagonPos (M := M) (hY ξ.face4.face3) (hY ξ.face4.face0) (hY ξ.face0.face0)
    (hY ξ.face2.face2) (hY ξ.face3.face1) (hY ξ.face1.face1) c₄ c₂ c₀ c₃ c₁
  have hm := map_ribbonPentagonPos F (e ξ.face4.face3) (e ξ.face4.face2) (e ξ.face2.face2)
    (e ξ.face4.face1) (e ξ.face3.face1) (e ξ.face1.face1) (e ξ.face4.face0) (e ξ.face0.face2)
    (e ξ.face0.face1) (e ξ.face0.face0) p0123 p0134 p1234 m0124 m0234
  exact endUnitEquiv_backTrace_catTrace h S hθ hi he hC hD hsmul hτ _ _
    (c.trans (CellEq.of_eq (congrArg Quiver.Hom.unmop hm)))

/-- The 10j symbol of a negative 4-simplex. -/
theorem tenJ_false_eq {β₀ : Γ.AssocSpace false ξ.face0} {α₁ : Γ.AssocSpace true ξ.face1}
    {β₂ : Γ.AssocSpace false ξ.face2} {α₃ : Γ.AssocSpace true ξ.face3}
    {β₄ : Γ.AssocSpace false ξ.face4}
    {p0234 : a ξ.face1.face1 ⊗ a ξ.face1.face3 ⟶ a ξ.face1.face2 ⊗ a ξ.face1.face0}
    {p0124 : a ξ.face3.face1 ⊗ a ξ.face3.face3 ⟶ a ξ.face3.face2 ⊗ a ξ.face3.face0}
    {m1234 : a ξ.face0.face2 ⊗ a ξ.face0.face0 ⟶ a ξ.face0.face1 ⊗ a ξ.face0.face3}
    {m0134 : a ξ.face2.face2 ⊗ a ξ.face2.face0 ⟶ a ξ.face2.face1 ⊗ a ξ.face2.face3}
    {m0123 : a ξ.face4.face2 ⊗ a ξ.face4.face0 ⟶ a ξ.face4.face1 ⊗ a ξ.face4.face3}
    (c₁ : CellEq α₁ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map p0234 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₃ : CellEq α₃ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map p0124 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₀ : CellEq β₀ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map m1234 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₂ : CellEq β₂ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map m0134 ≫ (tensorImageIso F (e _) (e _)).hom).unmop)
    (c₄ : CellEq β₄ (let _ := M.toGrayMonoid.endUnitBraided
      (tensorImageIso F (e _) (e _)).inv ≫ F.map m0123 ≫
        (tensorImageIso F (e _) (e _)).hom).unmop) :
    Γ.tenJOfSign h S ξ false β₀ α₁ β₂ α₃ β₄ =
      Canon.StateSum.tenJNeg k p0234 p0124 m1234 m0134 m0123 := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have c := cellEq_pentagonNeg (M := M) (hY ξ.face4.face3) (hY ξ.face4.face0) (hY ξ.face0.face0)
    (hY ξ.face2.face2) (hY ξ.face3.face1) (hY ξ.face1.face1) c₁ c₃ c₀ c₂ c₄
  have hm := map_ribbonPentagonNeg F (e ξ.face4.face3) (e ξ.face4.face2) (e ξ.face2.face2)
    (e ξ.face4.face1) (e ξ.face3.face1) (e ξ.face1.face1) (e ξ.face4.face0) (e ξ.face0.face2)
    (e ξ.face0.face1) (e ξ.face0.face0) p0234 p0124 m1234 m0134 m0123
  exact endUnitEquiv_backTrace_catTrace h S hθ hi he hC hD hsmul hτ _ _
    (c.trans (CellEq.of_eq (congrArg Quiver.Hom.unmop hm)))

end DouglasReutter.Delooping
