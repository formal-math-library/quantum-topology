/-
Composites of bimodule transformations along an object.
-/
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.PrTensor.HInducedDiagram
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Composition of 4-morphisms along an object

Between centred bimodule functors induced on composites along a braided tensor category by two
pairs of such functors, two bimodule transformations induce a bimodule transformation: it is
prescribed on the objects `m ⊠ n`, and it commutes with the lineators because it does so for the
objects `c₁ ⊠ c₂` acting on the objects `m ⊠ n`, and these detect transformations.

* `BraidedDualizability.exists_hom_hinduced`: the induced bimodule transformation.
* `BraidedDualizability.exists_isHInducedDiagram`: the induced diagram of two arrows.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.13.
-/

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
  CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂}
  {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁}
  {N N' : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q Q' : CenteredBimod CC DD}

/-- Morphisms carried by comparison isomorphisms to commuting ones commute. -/
theorem comparison_square {K : Type*} [Category K] {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' Z Z' : K}
    {h : X₁ ⟶ X₂} {h' : X₁' ⟶ X₂'} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₁' : X₁' ≅ Y₁')
    (e₂' : X₂' ≅ Y₂') {P₁ : Y₁ ⟶ Y₁'} {P₂ : Y₂ ⟶ Y₂'} {d : Y₂ ⟶ Z} {d' : Y₂' ⟶ Z'}
    {t : Y₁ ⟶ Z} {t' : Y₁' ⟶ Z'} (q : Z ⟶ Z') (hd : Mono d') (hh : h ≫ e₂.hom ≫ d = e₁.hom ≫ t)
    (hh' : h' ≫ e₂'.hom ≫ d' = e₁'.hom ≫ t') (h₂ : P₂ ≫ d' = d ≫ q) (h₁ : t ≫ q = P₁ ≫ t') :
    h ≫ e₂.hom ≫ P₂ ≫ e₂'.inv = (e₁.hom ≫ P₁ ≫ e₁'.inv) ≫ h' := by
  rw [← cancel_mono e₂'.hom, ← cancel_mono d']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hh', h₂, reassoc_of% hh, h₁, Iso.inv_hom_id_assoc]

/-- A natural transformation between bimodule functors that commutes with the left lineators for
the objects `c₁ ⊠ c₂` acting on the objects `m ⊠ n` commutes with all of them: both sides are
natural and cocontinuous in the acting object and in the object acted on. -/
theorem leftLineator_comm_of_generators (c : CenteredBimod.HComposite M N cC cD Q)
    {H H' : Q ⟶ Q'}
    (γ : H.toHom.toBimoduleFunctor.toFunctor ⟶ H'.toHom.toBimoduleFunctor.toFunctor)
    (hγ : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
            ((c.functor.functor.obj m).obj n) ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ γ.app ((c.functor.functor.obj m).obj n)) =
        γ.app ((cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ (c.functor.functor.obj m).obj n) ≫
          δₗ H'.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
            ((c.functor.functor.obj m).obj n))
    (x : CC.carrier) (p : Q.carrier) :
    δₗ H.toHom.toBimoduleFunctor.toFunctor x p ≫ (x ⊴ₗ γ.app p) =
      γ.app (x ⊙ₗ p) ≫ δₗ H'.toHom.toBimoduleFunctor.toFunctor x p := by
  have := Q'.toBimodCatB.isLocallyPresentable
  let K := H.toHom.toBimoduleFunctor.toFunctor
  let K' := H'.toHom.toBimoduleFunctor.toFunctor
  have hK : IsCocontinuousLinear k K := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H.toHom
  have hK' : IsCocontinuousLinear k K' := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'.toHom
  let lA := MonoidalLeftAction.curriedAction CC.carrier Q.carrier
  let lA' := MonoidalLeftAction.curriedAction CC.carrier Q'.carrier
  have step : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (p : Q.carrier),
      δₗ K ((cC.balanced.functor.obj c₁).obj c₂) p ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ γ.app p) =
        γ.app ((cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ p) ≫
          δₗ K' ((cC.balanced.functor.obj c₁).obj c₂) p := by
    intro c₁ c₂
    let y := (cC.balanced.functor.obj c₁).obj c₂
    let ν₁ : lA.obj y ⋙ K ⟶ K' ⋙ lA'.obj y :=
      { app := fun p => δₗ K y p ≫ (y ⊴ₗ γ.app p)
        naturality := fun p p' f => by
          change K.map (y ⊴ₗ f) ≫ δₗ K y p' ≫ (y ⊴ₗ γ.app p') =
            (δₗ K y p ≫ (y ⊴ₗ γ.app p)) ≫ (y ⊴ₗ K'.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            γ.naturality] }
    let ν₂ : lA.obj y ⋙ K ⟶ K' ⋙ lA'.obj y :=
      { app := fun p => γ.app (y ⊙ₗ p) ≫ δₗ K' y p
        naturality := fun p p' f => by
          change K.map (y ⊴ₗ f) ≫ γ.app (y ⊙ₗ p') ≫ δₗ K' y p' =
            (γ.app (y ⊙ₗ p) ≫ δₗ K' y p) ≫ (y ⊴ₗ K'.map f)
          rw [← Category.assoc, γ.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : ν₁ = ν₂ := c.isRelativeDeligneKellyProduct.natTrans_ext
      ((Q.toBimodCatB.leftAction_bilinear.1 y).comp k hK)
      (hK'.comp k (Q'.toBimodCatB.leftAction_bilinear.1 y)) ν₁ ν₂ fun m n => hγ c₁ c₂ m n
    exact fun p => congrArg (fun t => t.app p) key
  let μ₁ : lA.flip.obj p ⋙ K ⟶ lA'.flip.obj (K'.obj p) :=
    { app := fun x => δₗ K x p ≫ (x ⊴ₗ γ.app p)
      naturality := fun x x' f => by
        change K.map (f ⊵ₗ p) ≫ δₗ K x' p ≫ (x' ⊴ₗ γ.app p) =
          (δₗ K x p ≫ (x ⊴ₗ γ.app p)) ≫ (f ⊵ₗ K'.obj p)
        rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange] }
  let μ₂ : lA.flip.obj p ⋙ K ⟶ lA'.flip.obj (K'.obj p) :=
    { app := fun x => γ.app (x ⊙ₗ p) ≫ δₗ K' x p
      naturality := fun x x' f => by
        change K.map (f ⊵ₗ p) ≫ γ.app (x' ⊙ₗ p) ≫ δₗ K' x' p =
          (γ.app (x ⊙ₗ p) ≫ δₗ K' x p) ≫ (f ⊵ₗ K'.obj p)
        rw [← Category.assoc, γ.naturality, Category.assoc, Category.assoc,
          δₗ_naturality_left] }
  exact congrArg (fun t => t.app x) (cC.isRelativeDeligneKellyProduct.natTrans_ext
    ((Q.toBimodCatB.leftAction_bilinear.2 p).comp k hK)
    (Q'.toBimodCatB.leftAction_bilinear.2 (K'.obj p)) μ₁ μ₂ fun c₁ c₂ => step c₁ c₂ p)

/-- A natural transformation between bimodule functors that commutes with the right lineators for
the objects `d₁ ⊠ d₂` acting on the objects `m ⊠ n` commutes with all of them. -/
theorem rightLineator_comm_of_generators (c : CenteredBimod.HComposite M N cC cD Q)
    {H H' : Q ⟶ Q'}
    (γ : H.toHom.toBimoduleFunctor.toFunctor ⟶ H'.toHom.toBimoduleFunctor.toFunctor)
    (hγ : ∀ (d₁ : D₁.carrier) (d₂ : D₂.carrier) (m : M.carrier) (n : N.carrier),
      δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
            ((cD.balanced.functor.obj d₁).obj d₂) ≫
          (γ.app ((c.functor.functor.obj m).obj n) ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        γ.app ((c.functor.functor.obj m).obj n ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
          δᵣ H'.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
            ((cD.balanced.functor.obj d₁).obj d₂))
    (p : Q.carrier) (x : DD.carrier) :
    δᵣ H.toHom.toBimoduleFunctor.toFunctor p x ≫ (γ.app p ⊵ᵣ x) =
      γ.app (p ⊙ᵣ x) ≫ δᵣ H'.toHom.toBimoduleFunctor.toFunctor p x := by
  have := Q'.toBimodCatB.isLocallyPresentable
  let K := H.toHom.toBimoduleFunctor.toFunctor
  let K' := H'.toHom.toBimoduleFunctor.toFunctor
  have hK : IsCocontinuousLinear k K := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H.toHom
  have hK' : IsCocontinuousLinear k K' := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'.toHom
  let rA := MonoidalRightAction.curriedAction DD.carrier Q.carrier
  let rA' := MonoidalRightAction.curriedAction DD.carrier Q'.carrier
  have step : ∀ (d₁ : D₁.carrier) (d₂ : D₂.carrier) (p : Q.carrier),
      δᵣ K p ((cD.balanced.functor.obj d₁).obj d₂) ≫
          (γ.app p ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        γ.app (p ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
          δᵣ K' p ((cD.balanced.functor.obj d₁).obj d₂) := by
    intro d₁ d₂
    let y := (cD.balanced.functor.obj d₁).obj d₂
    let ν₁ : rA.obj y ⋙ K ⟶ K' ⋙ rA'.obj y :=
      { app := fun p => δᵣ K p y ≫ (γ.app p ⊵ᵣ y)
        naturality := fun p p' f => by
          change K.map (f ⊵ᵣ y) ≫ δᵣ K p' y ≫ (γ.app p' ⊵ᵣ y) =
            (δᵣ K p y ≫ (γ.app p ⊵ᵣ y)) ≫ (K'.map f ⊵ᵣ y)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            γ.naturality] }
    let ν₂ : rA.obj y ⋙ K ⟶ K' ⋙ rA'.obj y :=
      { app := fun p => γ.app (p ⊙ᵣ y) ≫ δᵣ K' p y
        naturality := fun p p' f => by
          change K.map (f ⊵ᵣ y) ≫ γ.app (p' ⊙ᵣ y) ≫ δᵣ K' p' y =
            (γ.app (p ⊙ᵣ y) ≫ δᵣ K' p y) ≫ (K'.map f ⊵ᵣ y)
          rw [← Category.assoc, γ.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : ν₁ = ν₂ := c.isRelativeDeligneKellyProduct.natTrans_ext
      ((Q.toBimodCatB.rightAction_bilinear.1 y).comp k hK)
      (hK'.comp k (Q'.toBimodCatB.rightAction_bilinear.1 y)) ν₁ ν₂ fun m n => hγ d₁ d₂ m n
    exact fun p => congrArg (fun t => t.app p) key
  let μ₁ : rA.flip.obj p ⋙ K ⟶ rA'.flip.obj (K'.obj p) :=
    { app := fun x => δᵣ K p x ≫ (γ.app p ⊵ᵣ x)
      naturality := fun x x' f => by
        change K.map (p ⊴ᵣ f) ≫ δᵣ K p x' ≫ (γ.app p ⊵ᵣ x') =
          (δᵣ K p x ≫ (γ.app p ⊵ᵣ x)) ≫ (K'.obj p ⊴ᵣ f)
        rw [δᵣ_naturality_right_assoc, Category.assoc, MonoidalRightAction.action_exchange] }
  let μ₂ : rA.flip.obj p ⋙ K ⟶ rA'.flip.obj (K'.obj p) :=
    { app := fun x => γ.app (p ⊙ᵣ x) ≫ δᵣ K' p x
      naturality := fun x x' f => by
        change K.map (p ⊴ᵣ f) ≫ γ.app (p ⊙ᵣ x') ≫ δᵣ K' p x' =
          (γ.app (p ⊙ᵣ x) ≫ δᵣ K' p x) ≫ (K'.obj p ⊴ᵣ f)
        rw [← Category.assoc, γ.naturality, Category.assoc, Category.assoc,
          δᵣ_naturality_right] }
  exact congrArg (fun t => t.app x) (cD.isRelativeDeligneKellyProduct.natTrans_ext
    ((Q.toBimodCatB.rightAction_bilinear.2 p).comp k hK)
    (Q'.toBimodCatB.rightAction_bilinear.2 (K'.obj p)) μ₁ μ₂ fun d₁ d₂ => step d₁ d₂ p)

variable (c : CenteredBimod.HComposite M N cC cD Q) (c' : CenteredBimod.HComposite M' N' cC cD Q')
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'}

/-- Between centred bimodule functors exhibited by `e` and `e'` as induced on composites along an
object by `(F, G)` and by `(F', G')`, there is a bimodule transformation that `e` and `e'` carry
to `α m ⊠ β n`. -/
theorem exists_hom_hinduced
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n))
    (hn : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫
          (c'.functor.functor.map (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G.toHom.toBimoduleFunctor.toFunctor.map g))
    (hb : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (hl : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e m n).hom) =
        (e (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ F.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj (c₁ ⊙ₗ F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (hr : ∀ (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
      H.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
          δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
              ((cD.balanced.functor.obj d₁).obj d₂) ≫
            ((e m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        (e (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
          (c'.functor.functor.map (δᵣ F.toHom.toBimoduleFunctor.toFunctor m d₁)).app
              (G.toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
            (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                (δᵣ G.toHom.toBimoduleFunctor.toFunctor n d₂) ≫
              (c'.rightIso (F.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G.toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom)
    (e' : ∀ (m : M.carrier) (n : N.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G'.toHom.toBimoduleFunctor.toFunctor.obj n))
    (hn' : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H'.toHom.toBimoduleFunctor.toFunctor.map
            ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e' m' n').hom =
        (e' m n).hom ≫
          (c'.functor.functor.map (F'.toHom.toBimoduleFunctor.toFunctor.map f)).app
              (G'.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m')).map
              (G'.toHom.toBimoduleFunctor.toFunctor.map g))
    (hb' : ∀ (m : M.carrier) (a : A₂.carrier) (n : N.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.map (c.functor.balancing m a n).hom ≫
          (e' m (a ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (δₗ G'.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n) =
        (e' (m ⊙ᵣ a) n).hom ≫
          (c'.functor.functor.map
              (δᵣ F'.toHom.toBimoduleFunctor.toFunctor m (D₁.right.obj a).1)).app
              (G'.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.balancing (F'.toHom.toBimoduleFunctor.toFunctor.obj m) a
              (G'.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (hl' : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom ≫
          δₗ H'.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
              ((c.functor.functor.obj m).obj n) ≫
            ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ (e' m n).hom) =
        (e' (c₁ ⊙ₗ m) (c₂ ⊙ₗ n)).hom ≫
          (c'.functor.functor.map (δₗ F'.toHom.toBimoduleFunctor.toFunctor c₁ m)).app
              (G'.toHom.toBimoduleFunctor.toFunctor.obj (c₂ ⊙ₗ n)) ≫
            (c'.functor.functor.obj (c₁ ⊙ₗ F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
                (δₗ G'.toHom.toBimoduleFunctor.toFunctor c₂ n) ≫
              (c'.leftIso c₁ c₂ (F'.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G'.toHom.toBimoduleFunctor.toFunctor.obj n)).hom)
    (hr' : ∀ (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier),
      H'.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom ≫
          δᵣ H'.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
              ((cD.balanced.functor.obj d₁).obj d₂) ≫
            ((e' m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        (e' (m ⊙ᵣ d₁) (n ⊙ᵣ d₂)).hom ≫
          (c'.functor.functor.map (δᵣ F'.toHom.toBimoduleFunctor.toFunctor m d₁)).app
              (G'.toHom.toBimoduleFunctor.toFunctor.obj (n ⊙ᵣ d₂)) ≫
            (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ d₁)).map
                (δᵣ G'.toHom.toBimoduleFunctor.toFunctor n d₂) ≫
              (c'.rightIso (F'.toHom.toBimoduleFunctor.toFunctor.obj m)
                (G'.toHom.toBimoduleFunctor.toFunctor.obj n) d₁ d₂).hom)
    (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫
          (c'.functor.functor.map (α.1.app m)).app (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
              (β.1.app n) := by
  have := Q'.toBimodCatB.isLocallyPresentable
  let P := fun m n =>
    (c'.functor.functor.map (α.1.app m)).app (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
    (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map (β.1.app n)
  obtain ⟨γ₀, hγ₀⟩ := c.isRelativeDeligneKellyProduct.exists_natTrans
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H.toHom)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'.toHom)
    (fun m n => (e m n).hom ≫ P m n ≫ (e' m n).inv)
    (by
      intro m m' n n' f g
      rw [← cancel_mono (e' m' n').hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hn' f g, Iso.inv_hom_id_assoc, reassoc_of% (hn f g)]
      congr 1
      have h₃ := TensorCat.curry_map_square c'.functor.functor (α.1.naturality f) (β.1.naturality g)
      simp only [Category.assoc] at h₃
      simp only [P, Category.assoc]
      exact h₃)
    (by
      intro m a n
      have hα := α.2.2 m (D₁.right.obj a).1
      have hβ := β.2.1 (C₂.left.obj a).1 n
      let Gn := G.toHom.toBimoduleFunctor.toFunctor.obj n
      have hq := c'.functor.balancing_naturality (α.1.app m) (𝟙 a) (β.1.app n)
      rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at hq
      refine comparison_square (e (m ⊙ᵣ a) n) (e m (a ⊙ₗ n)) (e' (m ⊙ᵣ a) n) (e' m (a ⊙ₗ n))
        (d := (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
          (δₗ G.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n))
        (d' := (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
          (δₗ G'.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n))
        ((c'.functor.functor.map (α.1.app m)).app ((C₂.left.obj a).1 ⊙ₗ Gn) ≫
          (c'.functor.functor.obj (F'.toHom.toBimoduleFunctor.toFunctor.obj m)).map
            ((C₂.left.obj a).1 ⊴ₗ β.1.app n))
        ?_ (hb m a n) (hb' m a n) ?_ ?_
      · exact (SplitMono.map ⟨_, Functor.LeftLinear.δₗ_comp_μₗ
          G'.toHom.toBimoduleFunctor.toFunctor (C₂.left.obj a).1 n⟩ _).mono
      · dsimp only [P]
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
          ((congrArg _ hβ.symm).trans (Functor.map_comp _ _ _)))).trans ?_
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((c'.functor.functor.map (α.1.app m)).naturality _).symm)).trans
            (Category.assoc _ _ _)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq.symm).trans ?_)
        dsimp only [P]
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _)
          (((congrArg (fun t => NatTrans.app t Gn) (Functor.map_comp _ _ _)).symm.trans
            (congrArg (fun t => (c'.functor.functor.map t).app Gn) hα)).trans
              (congrArg (fun t => NatTrans.app t Gn) (Functor.map_comp _ _ _)))).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((c'.functor.functor.map _).naturality (β.1.app n)).symm)).trans
            (Category.assoc _ _ _))
  have hγ : ∀ m n, γ₀.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
      (e m n).hom ≫ P m n := fun m n => by
    rw [hγ₀ m n, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hleft : ∀ c₁ c₂ m n,
      δₗ H.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
            ((c.functor.functor.obj m).obj n) ≫
          ((cC.balanced.functor.obj c₁).obj c₂ ⊴ₗ γ₀.app ((c.functor.functor.obj m).obj n)) =
        γ₀.app ((cC.balanced.functor.obj c₁).obj c₂ ⊙ₗ (c.functor.functor.obj m).obj n) ≫
          δₗ H'.toHom.toBimoduleFunctor.toFunctor ((cC.balanced.functor.obj c₁).obj c₂)
            ((c.functor.functor.obj m).obj n) := fun c₁ c₂ m n => by
    let x := (cC.balanced.functor.obj c₁).obj c₂
    have hsq := TensorCat.curry_map_square c'.functor.functor (α.2.1 c₁ m) (β.2.1 c₂ n)
    have hnat' := c'.leftIso_naturality (𝟙 c₁) (𝟙 c₂) (α.1.app m) (β.1.app n)
    simp only [MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at hnat'
    simp only [Category.assoc] at hsq
    rw [← cancel_epi (H.toHom.toBimoduleFunctor.toFunctor.map (c.leftIso c₁ c₂ m n).hom),
      ← cancel_mono (x ⊴ₗ (e' m n).hom)]
    simp only [Category.assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp, hγ, MonoidalLeftAction.actionHomRight_comp]
    erw [reassoc_of% (hl c₁ c₂ m n)]
    simp only [P]
    erw [← hnat', reassoc_of% hsq]
    rw [reassoc_of% (γ₀.naturality (c.leftIso c₁ c₂ m n).hom)]
    erw [hl' c₁ c₂ m n, reassoc_of% (hγ (c₁ ⊙ₗ m) (c₂ ⊙ₗ n))]
    simp only [P, Category.assoc]
  have hright : ∀ d₁ d₂ m n,
      δᵣ H.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
            ((cD.balanced.functor.obj d₁).obj d₂) ≫
          (γ₀.app ((c.functor.functor.obj m).obj n) ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂) =
        γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ (cD.balanced.functor.obj d₁).obj d₂) ≫
          δᵣ H'.toHom.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n)
            ((cD.balanced.functor.obj d₁).obj d₂) := fun d₁ d₂ m n => by
    let x := (cD.balanced.functor.obj d₁).obj d₂
    have hsq := TensorCat.curry_map_square c'.functor.functor (α.2.2 m d₁) (β.2.2 n d₂)
    have hnat' := c'.rightIso_naturality (α.1.app m) (β.1.app n) (𝟙 d₁) (𝟙 d₂)
    simp only [MonoidalRightAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at hnat'
    simp only [Category.assoc] at hsq
    rw [← cancel_epi (H.toHom.toBimoduleFunctor.toFunctor.map (c.rightIso m n d₁ d₂).hom),
      ← cancel_mono ((e' m n).hom ⊵ᵣ x)]
    simp only [Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft, hγ, MonoidalRightAction.comp_actionHomLeft]
    erw [reassoc_of% (hr m n d₁ d₂)]
    simp only [P]
    erw [← hnat', reassoc_of% hsq]
    rw [reassoc_of% (γ₀.naturality (c.rightIso m n d₁ d₂).hom)]
    erw [hr' m n d₁ d₂, reassoc_of% (hγ (m ⊙ᵣ d₁) (n ⊙ᵣ d₂))]
    simp only [P, Category.assoc]
  exact ⟨⟨γ₀, leftLineator_comm_of_generators c γ₀ hleft,
    rightLineator_comm_of_generators c γ₀ hright⟩, hγ⟩

/-- Two bimodule transformations between centred bimodule functors induce, between any choice of
functors induced on composites along an object, a bimodule transformation with which these form
an induced diagram. -/
theorem exists_isHInducedDiagram (hH : CenteredBimod.IsHInducedFunctor c c' F G H)
    (hH' : CenteredBimod.IsHInducedFunctor c c' F' G' H') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', CenteredBimod.IsHInducedDiagram c c' (ComposableArrows.mk₁ α)
      (ComposableArrows.mk₁ β) (ComposableArrows.mk₁ γ) := by
  obtain ⟨e, hn, hb, hl, hr⟩ := hH
  obtain ⟨e', hn', hb', hl', hr'⟩ := hH'
  obtain ⟨γ, hγ⟩ := exists_hom_hinduced c c' e hn hb hl hr e' hn' hb' hl' hr' α β
  refine ⟨γ, Fin.cases e fun i => Fin.cases e' (fun i => i.elim0) i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hn
    · exact hn'
  · intro j
    fin_cases j
    · exact hb
    · exact hb'
  · intro j
    fin_cases j
    · exact hl
    · exact hl'
  · intro j
    fin_cases j
    · exact hr
    · exact hr'
  · intro i j s m n
    fin_cases i <;> fin_cases j
    · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ _ = _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
        (c'.functor.functor.obj _).map (𝟙 _)
      simp
    · exact hγ m n
    · exact absurd (leOfHom s) (by decide)
    · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ _ = _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
        (c'.functor.functor.obj _).map (𝟙 _)
      simp

end BraidedDualizability
