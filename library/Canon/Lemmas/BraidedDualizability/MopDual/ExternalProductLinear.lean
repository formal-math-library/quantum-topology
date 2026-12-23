/-
The functor of an external product of bimodule categories in the presentable setting, on
generators.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.PrTensor.ExternalProduct

/-!
# The external product on generators, in the presentable setting

Let `e` present the bimodule category `P` as the external product of `M` and `N` over the
presentations `TA` and `TB` of the acting tensor categories. Then `(m, n) ↦ m ⊠ n` commutes
with the componentwise actions on `M × N` through `TA` and `TB`, compatibly
(`BraidedDualizability.TensDual.externalLeftLinearOver`, `externalRightLinearOver`,
`isBilinearOver_external`).
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : PrTensor.TensCat k}
  {M : PrTensor.BimodCatB A₁ B₁} {N : PrTensor.BimodCatB A₂ B₂}
  {TA : PrTensor.TensCat.Product A₁ A₂ A} {TB : PrTensor.TensCat.Product B₁ B₂ B}
  {P : PrTensor.BimodCatB A B}

attribute [local instance] TensorCat.prodLeftAction TensorCat.prodRightAction
  TensorCat.prodBimoduleCategory

/-- The functor `(m, n) ↦ m ⊠ n` of an external product commutes with the componentwise
left action on `M × N` through the presentation of the tensor category acting on the
left. -/
def externalLeftLinearOver (e : PrTensor.BimodCatB.ExternalProduct M N TA TB P) :
    TensorCat.LeftLinearOver TA.functor (Functor.uncurry.obj e.functor) where
  iso a y := e.leftIso a.1 a.2 y.1 y.2
  naturality_left {a a'} f y := by
    have h := e.leftIso_naturality f.1 f.2 (𝟙 y.1) (𝟙 y.2)
    simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  naturality_right a {y y'} g := by
    have h := e.leftIso_naturality (𝟙 a.1) (𝟙 a.2) g.1 g.2
    have h' : TA.functor.map (Prod.mkHom (𝟙 a.1) (𝟙 a.2)) = 𝟙 _ := TA.functor.map_id a
    rw [h'] at h
    simp only [MonoidalLeftAction.id_actionHom] at h
    exact (Category.assoc _ _ _).trans h
  associativity a a' y :=
    (e.leftIso_associativity a.1 a'.1 a.2 a'.2 y.1 y.2).symm.trans (Category.assoc _ _ _).symm
  unitality y := e.leftIso_unitality y.1 y.2

/-- The functor `(m, n) ↦ m ⊠ n` of an external product commutes with the componentwise
right action on `M × N` through the presentation of the tensor category acting on the
right. -/
def externalRightLinearOver (e : PrTensor.BimodCatB.ExternalProduct M N TA TB P) :
    TensorCat.RightLinearOver TB.functor (Functor.uncurry.obj e.functor) where
  iso y b := e.rightIso y.1 y.2 b.1 b.2
  naturality_left {y y'} g b := by
    have h := e.rightIso_naturality g.1 g.2 (𝟙 b.1) (𝟙 b.2)
    have h' : TB.functor.map (Prod.mkHom (𝟙 b.1) (𝟙 b.2)) = 𝟙 _ := TB.functor.map_id b
    rw [h'] at h
    simp only [MonoidalRightAction.actionHom_id] at h
    exact (Category.assoc _ _ _).trans h
  naturality_right y {b b'} f := by
    have h := e.rightIso_naturality (𝟙 y.1) (𝟙 y.2) f.1 f.2
    simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  associativity y b b' :=
    (e.rightIso_associativity y.1 y.2 b.1 b'.1 b.2 b'.2).symm.trans (Category.assoc _ _ _).symm
  unitality y := e.rightIso_unitality y.1 y.2

/-- The left and the right linear structures of the functor of an external product are
compatible: this is the compatibility of the external product with the middle
associators. -/
theorem isBilinearOver_external (e : PrTensor.BimodCatB.ExternalProduct M N TA TB P) :
    TensorCat.IsBilinearOver (externalLeftLinearOver e) (externalRightLinearOver e) := fun a y b =>
  (Category.assoc _ _ _).trans (e.middle a.1 a.2 y.1 y.2 b.1 b.2)

end BraidedDualizability.TensDual
