/-
Powers of homotopy fibre products of diagrams.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerEval
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.PathSpace
import Canon.HigherCat.UnderlyingSegal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow

/-!
# Powers of homotopy fibre products

A family of points of a homotopy fibre product has two families of points and a family of paths,
which is a path of families. So a power of a homotopy fibre product of diagrams maps to a homotopy
fibre product as soon as the powers of its three diagrams do compatibly.

## Main definitions and results

* `FusionFieldTheory.powerPath`: families of paths as paths of families.
* `FusionFieldTheory.powerTensor`: powers of products of diagrams.
* `FusionFieldTheory.powerHoPullback`: the map of a power of a homotopy fibre product.
* `FusionFieldTheory.powerHoPullback_map`: composition with maps of homotopy fibre products.
* `FusionFieldTheory.powerHoPullback_evalPower`: evaluation at a vertex.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  HigherCat
open CobordismLow.DimensionOne (evalPower swapLeft)

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

variable (K) in
/-- A family of paths is a path of families. -/
def powerPath (Z : SSet.{0}) : (ihom K).obj (pathSpace Z) ⟶ pathSpace ((ihom K).obj Z) :=
  curry (curry ((swapLeft K Δ[1] _).hom ≫ Δ[1] ◁ (ihom.ev K).app (pathSpace Z) ≫
    (ihom.ev Δ[1]).app Z))

/-- The ends of the path of families are the families of ends. -/
@[reassoc]
theorem powerPath_ev (Z : SSet.{0}) (i : Fin 2) :
    powerPath K Z ≫ pathSpace.ev ((ihom K).obj Z) i = (ihom K).map (pathSpace.ev Z i) := by
  refine (Canon.comp_evalVertex (powerPath K Z) (SSet.stdSimplex.obj₀Equiv.symm i)).trans ?_
  rw [powerPath, uncurry_curry]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_eq, ihom.ev_naturality, pathSpace.ev]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [swapLeft, SSet.comp_const]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
    rw [← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
      (Category.id_comp _)
    · simp [swapLeft]
    · simp [swapLeft]

/-- Paths of families evaluated at a vertex are the paths there. -/
theorem powerPath_evalVertex (Z : SSet.{0}) (k : K _⦋0⦌) :
    powerPath K Z ≫ (ihom Δ[1]).map (Canon.evalVertex k Z) = Canon.evalVertex k (pathSpace Z) := by
  apply uncurry_injective
  rw [uncurry_natural_right, powerPath, uncurry_curry, Canon.comp_evalVertex, uncurry_curry,
    uncurry_eq]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [swapLeft]
  · simp only [Category.assoc, whiskerLeft_snd, Canon.evalVertex]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [swapLeft, SSet.comp_const]
    · simp [swapLeft]

/-- A family of paths carried by a map is the path of families carried by it. -/
@[reassoc]
theorem powerPath_naturality {Z Z' : SSet.{0}} (γ : Z ⟶ Z') :
    (ihom K).map ((ihom Δ[1]).map γ) ≫ powerPath K Z' =
      powerPath K Z ≫ (ihom Δ[1]).map ((ihom K).map γ) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, powerPath, powerPath, uncurry_curry,
    uncurry_curry, ← curry_natural_left, ← curry_natural_right]
  refine congrArg curry ?_
  rw [Category.assoc, Category.assoc, ← ihom.ev_naturality, ← whiskerLeft_comp_assoc,
    ← ihom.ev_naturality, whiskerLeft_comp_assoc, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  rfl

section Point

variable {X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'} (a : (ihom K).obj X ⟶ X') (b : (ihom K).obj Y ⟶ Y') (c : (ihom K).obj Z ⟶ Z')
  (h₁ : (ihom K).map f ≫ c = a ≫ f') (h₂ : (ihom K).map g ≫ c = b ≫ g')

/-- A family of points of a homotopy fibre product carried to another by maps of families. -/
def powerPoint : (ihom K).obj (hoPullback f g) ⟶ hoPullback f' g' :=
  hoPullback.mk ((ihom K).map (hoPullback.fst f g) ≫ a) ((ihom K).map (hoPullback.snd f g) ≫ b)
    ((ihom K).map (hoPullback.path f g) ≫ powerPath K _ ≫ (ihom Δ[1]).map c)
    (by rw [Category.assoc, Category.assoc, Category.assoc, pathSpace.map_ev, powerPath_ev_assoc,
      ← Functor.map_comp_assoc, ← hoPullback.condition₀, Functor.map_comp_assoc, h₁])
    (by rw [Category.assoc, Category.assoc, Category.assoc, pathSpace.map_ev, powerPath_ev_assoc,
      ← Functor.map_comp_assoc, ← hoPullback.condition₁, Functor.map_comp_assoc, h₂])

/-- The family of first points at an index. -/
theorem powerPoint_fst :
    powerPoint a b c h₁ h₂ ≫ hoPullback.fst f' g' = (ihom K).map (hoPullback.fst f g) ≫ a :=
  hoPullback.mk_fst _ _ _ _ _

/-- The family of second points at an index. -/
theorem powerPoint_snd :
    powerPoint a b c h₁ h₂ ≫ hoPullback.snd f' g' = (ihom K).map (hoPullback.snd f g) ≫ b :=
  hoPullback.mk_snd _ _ _ _ _

/-- The family of paths at an index. -/
theorem powerPoint_path :
    powerPoint a b c h₁ h₂ ≫ hoPullback.path f' g' =
      (ihom K).map (hoPullback.path f g) ≫ powerPath K _ ≫ (ihom Δ[1]).map c :=
  hoPullback.mk_path _ _ _ _ _

/-- The carried families commute with maps of homotopy fibre products. -/
theorem map_powerPoint {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} (p : X'' ⟶ X) (q : Y'' ⟶ Y)
    (r : Z'' ⟶ Z) (k₁ : f'' ≫ r = p ≫ f) (k₂ : g'' ≫ r = q ≫ g) :
    (ihom K).map (hoPullback.map p q r k₁ k₂) ≫ powerPoint a b c h₁ h₂ =
      powerPoint ((ihom K).map p ≫ a) ((ihom K).map q ≫ b) ((ihom K).map r ≫ c)
        (by rw [← Functor.map_comp_assoc, k₁, Functor.map_comp_assoc, h₁, Category.assoc])
        (by rw [← Functor.map_comp_assoc, k₂, Functor.map_comp_assoc, h₂, Category.assoc]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, powerPoint_fst, powerPoint_fst, ← Functor.map_comp_assoc,
      hoPullback.map_fst, Functor.map_comp_assoc]
  · rw [Category.assoc, powerPoint_snd, powerPoint_snd, ← Functor.map_comp_assoc,
      hoPullback.map_snd, Functor.map_comp_assoc]
  · rw [Category.assoc, powerPoint_path, powerPoint_path, ← Functor.map_comp_assoc,
      hoPullback.map_path, Functor.map_comp_assoc, powerPath_naturality_assoc, ← Functor.map_comp]

/-- The carried families followed by a map of homotopy fibre products. -/
theorem powerPoint_map {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} (p : X' ⟶ X'') (q : Y' ⟶ Y'')
    (r : Z' ⟶ Z'') (k₁ : f' ≫ r = p ≫ f'') (k₂ : g' ≫ r = q ≫ g'') :
    powerPoint a b c h₁ h₂ ≫ hoPullback.map p q r k₁ k₂ =
      powerPoint (a ≫ p) (b ≫ q) (c ≫ r)
        (by rw [← Category.assoc, h₁, Category.assoc, k₁, Category.assoc])
        (by rw [← Category.assoc, h₂, Category.assoc, k₂, Category.assoc]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.map_fst, ← Category.assoc, powerPoint_fst, powerPoint_fst,
      Category.assoc]
  · rw [Category.assoc, hoPullback.map_snd, ← Category.assoc, powerPoint_snd, powerPoint_snd,
      Category.assoc]
  · rw [Category.assoc, hoPullback.map_path, ← Category.assoc, powerPoint_path, powerPoint_path,
      Category.assoc, Category.assoc, ← Functor.map_comp]

end Point

variable {J : Type} [SmallCategory J] {A A' A'' B B' B'' H H' H'' : J ⥤ SSet.{0}}

/-- A power of a product maps to a product when the powers of the factors do. -/
def powerTensor (α : A ⋙ ihom K ⟶ A') (β : B ⋙ ihom K ⟶ B') :
    (A ⊗ B) ⋙ ihom K ⟶ A' ⊗ B' :=
  CartesianMonoidalCategory.lift (Functor.whiskerRight (fst A B) (ihom K) ≫ α)
    (Functor.whiskerRight (snd A B) (ihom K) ≫ β)

variable {f : A ⟶ H} {g : B ⟶ H} {f' : A' ⟶ H'} {g' : B' ⟶ H'}
  (a : A ⋙ ihom K ⟶ A') (b : B ⋙ ihom K ⟶ B') (c : H ⋙ ihom K ⟶ H')
  (h₁ : Functor.whiskerRight f (ihom K) ≫ c = a ≫ f')
  (h₂ : Functor.whiskerRight g (ihom K) ≫ c = b ≫ g')

/-- A power of a homotopy fibre product maps to one when the powers of the three diagrams do
compatibly. -/
def powerHoPullback : hoPullbackFunctor f g ⋙ ihom K ⟶ hoPullbackFunctor f' g' where
  app j := powerPoint (a.app j) (b.app j) (c.app j) (NatTrans.congr_app h₁ j)
    (NatTrans.congr_app h₂ j)
  naturality j j' u := by
    refine (map_powerPoint _ _ _ _ _ _ _ _ (f.naturality u).symm (g.naturality u).symm).trans
      (Eq.trans ?_ (powerPoint_map _ _ _ _ _ _ _ _ (f'.naturality u).symm
        (g'.naturality u).symm).symm)
    congr 1
    · exact a.naturality u
    · exact b.naturality u
    · exact c.naturality u

/-- Composition with a map of homotopy fibre products composes the three maps. -/
theorem powerHoPullback_map {f'' : A'' ⟶ H''} {g'' : B'' ⟶ H''} (p : A' ⟶ A'') (q : B' ⟶ B'')
    (r : H' ⟶ H'') (k₁ : f' ≫ r = p ≫ f'') (k₂ : g' ≫ r = q ≫ g'') :
    powerHoPullback a b c h₁ h₂ ≫ hoPullbackFunctor.map p q r k₁ k₂ =
      powerHoPullback (a ≫ p) (b ≫ q) (c ≫ r)
        (by rw [← Category.assoc, h₁, Category.assoc, k₁, Category.assoc])
        (by rw [← Category.assoc, h₂, Category.assoc, k₂, Category.assoc]) :=
  NatTrans.ext (funext fun j ↦ powerPoint_map _ _ _ (NatTrans.congr_app h₁ j)
    (NatTrans.congr_app h₂ j) _ _ _ (NatTrans.congr_app k₁ j) (NatTrans.congr_app k₂ j))

/-- Evaluation at a vertex is evaluation of the homotopy fibre product. -/
theorem powerHoPullback_evalPower (k : K _⦋0⦌) (h₁ : Functor.whiskerRight f (ihom K) ≫
      evalPower H k = evalPower A k ≫ f)
    (h₂ : Functor.whiskerRight g (ihom K) ≫ evalPower H k = evalPower B k ≫ g) :
    powerHoPullback (evalPower A k) (evalPower B k) (evalPower H k) h₁ h₂ =
      evalPower (hoPullbackFunctor f g) k := by
  refine NatTrans.ext (funext fun j ↦ hoPullback.hom_ext ?_ ?_ ?_)
  · exact (powerPoint_fst _ _ _ (NatTrans.congr_app h₁ j)
    (NatTrans.congr_app h₂ j)).trans (Canon.ihom_map_evalVertex _ k)
  · exact (powerPoint_snd _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)).trans
      (Canon.ihom_map_evalVertex _ k)
  · refine (powerPoint_path _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)).trans ?_
    exact (congrArg (_ ≫ ·) (powerPath_evalVertex _ k)).trans (Canon.ihom_map_evalVertex _ k)

end FusionFieldTheory
