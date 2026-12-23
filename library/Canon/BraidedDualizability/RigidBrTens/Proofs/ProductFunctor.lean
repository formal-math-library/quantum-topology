/-
Products of centered bimodule functors.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.Base.Proofs.CenteredProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductFunctor.Existence
import Canon.PrTensor.CentralProduct
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# Products of centered bimodule functors exist

A `PrTensor.CenteredBimod.Product` read on pairs with unit slots is a
`Canon.CenteredBimoduleProduct` over the translated products of central algebras, so two centered
bimodule functors have a product between any products of their sources and of their targets.

* `BraidedDualizability.centeredProduct`: the translation.
* `BraidedDualizability.exists_isProductFunctor`: the product of two centered bimodule functors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.4.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided bimoduleCategory
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y}
  {C' D' : CentralAlg X' Y'} {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
  {PD : CentralAlg.Product D D' PX PY DD} {M : CenteredBimod C D} {M' : CenteredBimod C' D'}
  {Q : CenteredBimod CC DD} (E : CenteredBimod.Product M M' PC PD Q)

/-- An associativity square through three isomorphisms, read through their inverses. -/
theorem assoc_inv {W : Type (u + 1)} [Category.{u} W] {s t t₁ t₂ t₃ b b' : W} {l₀ : s ≅ b}
    {a : s ⟶ t} {c : t ⟶ t₁} {l₁ : t₁ ≅ t₂} {l₂ : t₂ ≅ t₃} {d : b ⟶ b'} {al : b' ⟶ t₃}
    (h : a ≫ c ≫ l₁.hom ≫ l₂.hom = l₀.hom ≫ d ≫ al) :
    l₀.inv ≫ a ≫ c = d ≫ al ≫ l₂.inv ≫ l₁.inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% h]
  simp

/-- A square through four isomorphisms, read through their inverses. -/
theorem middle_inv {W : Type (u + 1)} [Category.{u} W] {s s' t t₁ t₂ t₃ b : W} {l₀ : s ≅ s'}
    {l₃ : s' ≅ b} {a : s ⟶ t} {c : t ⟶ t₁} {l₁ : t₁ ≅ t₂} {l₂ : t₂ ≅ t₃} {al : b ⟶ t₃}
    (h : a ≫ c ≫ l₁.hom ≫ l₂.hom = l₀.hom ≫ l₃.hom ≫ al) :
    l₃.inv ≫ l₀.inv ≫ a ≫ c = al ≫ l₂.inv ≫ l₁.inv := by
  rw [← Category.assoc, ← Iso.trans_inv, Iso.inv_comp_eq, Iso.trans_hom, Category.assoc,
    ← reassoc_of% h]
  simp

include E in
/-- The centered structure at a pair that maps to the images of two pairs is, on a pure tensor,
the pair of theirs. -/
theorem centering_pureTensor {w : XX.carrier × YY.bop.carrier} (p : X.carrier × Y.bop.carrier)
    (p' : X'.carrier × Y'.bop.carrier)
    (s : w ⟶ (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2))) (m : M.carrier)
    (n : M'.carrier) :
    (Q.centering w ((E.toExternalProduct.functor.obj m).obj n)).hom ≫
        (E.toExternalProduct.functor.obj m).obj n ⊴ᵣ
            ((DD.functor.map s).f ≫ (PD.centralIso p p').inv) ≫
          (E.toExternalProduct.rightIso m n (D.functor.obj p).1 (D'.functor.obj p').1).inv =
      ((CC.functor.map s).f ≫ (PC.centralIso p p').inv) ⊵ₗ
          (E.toExternalProduct.functor.obj m).obj n ≫
        (E.toExternalProduct.leftIso (C.functor.obj p).1 (C'.functor.obj p').1 m n).inv ≫
          (Functor.uncurry.obj E.toExternalProduct.functor).map
            ((M.centering p m).hom ×ₘ (M'.centering p' n).hom) := by
  have hn := intertwines_centering Q s ((E.toExternalProduct.functor.obj m).obj n)
  rw [E.centering_eq p p' m n] at hn
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, ← reassoc_of% hn,
    MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- A `PrTensor.CenteredBimod.Product` as a `Canon.CenteredBimoduleProduct`. -/
noncomputable def centeredProduct :
    Canon.CenteredBimoduleProduct (algProduct PC) (algProduct PD) (centered M) (centered M')
      (centered Q) where
  box := Functor.uncurry.obj E.toExternalProduct.functor
  isDeligneKellyProduct := isDeligneKellyProduct_iff.1
    (E.toExternalProduct.isDeligneKellyProduct.of_iso
      (Functor.currying.unitIso.app E.toExternalProduct.functor))
  leftIso p m n := (E.toExternalProduct.leftIso p.1 p.2 m n).symm
  rightIso m n q := (E.toExternalProduct.rightIso m n q.1 q.2).symm
  leftIso_naturality {_ _} f {_ _} g {_ _} h :=
    TensorCat.comp_inv_eq_inv_comp _ _ ((Category.assoc _ _ _).trans
      (E.toExternalProduct.leftIso_naturality f.1 f.2 g h))
  rightIso_naturality {_ _} g {_ _} h {_ _} f :=
    TensorCat.comp_inv_eq_inv_comp _ _ ((Category.assoc _ _ _).trans
      (E.toExternalProduct.rightIso_naturality g h f.1 f.2))
  leftIso_assoc p p' m n :=
    assoc_inv (l₂ := (MonoidalLeftAction.actionLeft Q.carrier _).mapIso
        (E.toExternalProduct.leftIso p'.1 p'.2 m n))
      (E.toExternalProduct.leftIso_associativity p.1 p'.1 p.2 p'.2 m n)
  rightIso_assoc m n q q' :=
    assoc_inv (l₂ := (MonoidalRightAction.actionRight Q.carrier _).mapIso
        (E.toExternalProduct.rightIso m n q.1 q.2))
      (E.toExternalProduct.rightIso_associativity m n q.1 q'.1 q.2 q'.2)
  leftIso_unit m n :=
    (Iso.inv_comp_eq _).2 (E.toExternalProduct.leftIso_unitality m n).symm
  rightIso_unit m n :=
    (Iso.inv_comp_eq _).2 (E.toExternalProduct.rightIso_unitality m n).symm
  leftIso_rightIso p m n q :=
    middle_inv (l₂ := (MonoidalLeftAction.actionLeft Q.carrier _).mapIso
        (E.toExternalProduct.rightIso m n q.1 q.2))
      (l₃ := (MonoidalRightAction.actionRight Q.carrier _).mapIso
        (E.toExternalProduct.leftIso p.1 p.2 m n))
      (E.toExternalProduct.middle p.1 p.2 m n q.1 q.2)
  centeredLeft x m n :=
    centering_pureTensor E (x.1, 𝟙_ Y.bop.carrier) (x.2, 𝟙_ Y'.bop.carrier)
      (Prod.mkHom (𝟙 (PX.functor.obj x)) (ε PY.functor)) m n
  centeredRight y m n :=
    centering_pureTensor E (𝟙_ X.carrier, y.1) (𝟙_ X'.carrier, y.2)
      (Prod.mkHom (ε PX.functor) (𝟙 (PY.functor.obj y))) m n

/-- A compatibility with lineators, read through their inverses. -/
theorem comparison_inv {W W' : Type (u + 1)} [Category.{u} W] [Category.{u} W'] {H : W ⥤ W'}
    {s s' : W} {x : s ≅ s'} {t t' t₁ t₂ : W'} {y : t ≅ H.obj s'} {e : H.obj s ≅ t₁}
    {z : t ≅ t'} {l : t₂ ≅ t'} {f : t₂ ≅ t₁}
    (h : y.hom ≫ H.map x.inv ≫ e.hom = z.hom ≫ l.inv ≫ f.hom) :
    H.map x.hom ≫ y.inv ≫ z.hom = e.hom ≫ f.inv ≫ l.hom := by
  have := congrArg (fun q ↦ H.map x.hom ≫ y.inv ≫ q ≫ f.inv ≫ l.hom) h
  simpa using this.symm

variable {N : CenteredBimod C D} {N' : CenteredBimod C' D'} {R : CenteredBimod CC DD}

/-- Two centered bimodule functors have a product between any products of their sources and of
their targets. -/
theorem exists_isProductFunctor (E' : CenteredBimod.Product N N' PC PD R) (F : M ⟶ N)
    (G : M' ⟶ N') :
    ∃ H : Q ⟶ R, BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom
      G.toHom H.toHom := by
  obtain ⟨H, ⟨c⟩⟩ := Canon.exists_isProductFunctor (centeredProduct E) (centeredProduct E')
    (centeredHom F) (centeredHom G)
  refine ⟨centeredHomBack H, c.iso, ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · intro m m' n n' f g
    exact c.naturality f g
  · exact (comparison_inv (H := H.functor.toFunctor)
      (x := E.toExternalProduct.leftIso a₁ a₂ m n)
      (y := Functor.LeftLinear.μₗIso H.functor.toFunctor _ _)
      (z := (MonoidalLeftAction.actionLeft R.carrier _).mapIso (c.iso m n))
      (e := c.iso _ _)
      (l := E'.toExternalProduct.leftIso a₁ a₂ _ _)
      (f := (Functor.uncurry.obj E'.toExternalProduct.functor).mapIso
        (Iso.prod (Functor.LeftLinear.μₗIso F.toHom.toBimoduleFunctor.toFunctor _ _)
          (Functor.LeftLinear.μₗIso G.toHom.toBimoduleFunctor.toFunctor _ _)))
      (c.leftAction (a₁, a₂) m n)).trans
      (congrArg _ (Category.assoc _ _ _))
  · exact (comparison_inv (H := H.functor.toFunctor)
      (x := E.toExternalProduct.rightIso m n b₁ b₂)
      (y := Functor.RightLinear.μᵣIso H.functor.toFunctor _ _)
      (z := (MonoidalRightAction.actionRight R.carrier _).mapIso (c.iso m n))
      (e := c.iso _ _)
      (l := E'.toExternalProduct.rightIso _ _ b₁ b₂)
      (f := (Functor.uncurry.obj E'.toExternalProduct.functor).mapIso
        (Iso.prod (Functor.RightLinear.μᵣIso F.toHom.toBimoduleFunctor.toFunctor _ _)
          (Functor.RightLinear.μᵣIso G.toHom.toBimoduleFunctor.toFunctor _ _)))
      (c.rightAction m n (b₁, b₂))).trans
      (congrArg _ (Category.assoc _ _ _))

end BraidedDualizability
