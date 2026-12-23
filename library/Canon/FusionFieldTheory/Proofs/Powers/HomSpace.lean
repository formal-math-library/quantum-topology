/-
Families in spaces of arrows.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Contractible
import Canon.FusionFieldTheory.Proofs.Powers.HoPullback
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Families in spaces of arrows

The powers of a simplicial set commute with homotopy fibre products. So families of arrows between
fixed objects are arrows between the constant families, in every direction.

* `FusionFieldTheory.isIso_powerPoint`, `isIso_powerHoPullback`: powers of fibre products.
* `FusionFieldTheory.powerHomSpace`, `isIso_powerHomSpace`: the isomorphisms.
* `FusionFieldTheory.powerTwoHomSpace`: families of 2-morphisms.
* `FusionFieldTheory.constPower_powerHomSpace`, `powerHomSpace_evalPower`: constants, evaluation.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  HigherCat
open CobordismLow.DimensionOne (evalPower swapLeft constPower)

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

/-- The exchange of two exponents is inverse to the exchange the other way. -/
theorem curry_curry_swapLeft_comp (A B Z : SSet.{0}) :
    curry (curry ((swapLeft A B _).hom ≫ B ◁ (ihom.ev A).app ((ihom B).obj Z) ≫
        (ihom.ev B).app Z)) ≫
      curry (curry ((swapLeft B A _).hom ≫ A ◁ (ihom.ev B).app ((ihom A).obj Z) ≫
        (ihom.ev A).app Z)) = 𝟙 ((ihom A).obj ((ihom B).obj Z)) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, uncurry_eq,
    uncurry_eq]
  set p := curry (curry ((swapLeft A B _).hom ≫ B ◁ (ihom.ev A).app ((ihom B).obj Z) ≫
    (ihom.ev B).app Z))
  have hp : A ◁ (B ◁ p ≫ (ihom.ev B).app ((ihom A).obj Z)) ≫ (ihom.ev A).app Z =
      (swapLeft A B _).hom ≫ B ◁ (ihom.ev A).app ((ihom B).obj Z) ≫ (ihom.ev B).app Z :=
    (uncurry_eq _).symm.trans ((congrArg uncurry ((uncurry_eq p).symm.trans
      (uncurry_curry _))).trans (uncurry_curry _))
  have hs : B ◁ (A ◁ p) ≫ (swapLeft B A _).hom = (swapLeft B A _).hom ≫ A ◁ (B ◁ p) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [swapLeft]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]
  rw [← Category.assoc, hs, Category.assoc, ← whiskerLeft_comp_assoc, hp, ← Category.assoc,
    whiskerLeft_id, Category.id_comp]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [swapLeft]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]

/-- Families of paths are paths of families. -/
instance isIso_powerPath (Z : SSet.{0}) : IsIso (powerPath K Z) :=
  ⟨_, curry_curry_swapLeft_comp K Δ[1] Z, curry_curry_swapLeft_comp Δ[1] K Z⟩

section Point

variable {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- Families of points of a homotopy fibre product are determined by their three families. -/
theorem ihom_hoPullback_hom_ext {W : SSet.{0}} {φ ψ : W ⟶ (ihom K).obj (hoPullback f g)}
    (h₁ : φ ≫ (ihom K).map (hoPullback.fst f g) = ψ ≫ (ihom K).map (hoPullback.fst f g))
    (h₂ : φ ≫ (ihom K).map (hoPullback.snd f g) = ψ ≫ (ihom K).map (hoPullback.snd f g))
    (h₃ : φ ≫ (ihom K).map (hoPullback.path f g) = ψ ≫ (ihom K).map (hoPullback.path f g)) :
    φ = ψ := by
  apply uncurry_injective
  refine hoPullback.hom_ext ?_ ?_ ?_ <;>
    rw [← uncurry_natural_right, ← uncurry_natural_right]
  exacts [congrArg _ h₁, congrArg _ h₂, congrArg _ h₃]

/-- **A power of a homotopy fibre product is one.** -/
theorem isIso_powerPoint (a : (ihom K).obj X ⟶ X') (b : (ihom K).obj Y ⟶ Y')
    (c : (ihom K).obj Z ⟶ Z') (h₁ : (ihom K).map f ≫ c = a ≫ f')
    (h₂ : (ihom K).map g ≫ c = b ≫ g') [IsIso a] [IsIso b] [IsIso c] :
    IsIso (powerPoint a b c h₁ h₂) := by
  have hev : ∀ i, inv (powerPath K Z) ≫ (ihom K).map (pathSpace.ev Z i) =
      pathSpace.ev ((ihom K).obj Z) i := fun i ↦ by
    rw [← powerPath_ev, IsIso.inv_hom_id_assoc]
  let p : hoPullback f' g' ⟶ (ihom K).obj (pathSpace Z) :=
    hoPullback.path f' g' ≫ (ihom Δ[1]).map (inv c) ≫ inv (powerPath K Z)
  have hp : ∀ i, p ≫ (ihom K).map (pathSpace.ev Z i) =
      hoPullback.path f' g' ≫ pathSpace.ev Z' i ≫ inv c := fun i ↦ by
    rw [Category.assoc, Category.assoc, hev, pathSpace.map_ev]
  let q := curry (hoPullback.mk (uncurry (hoPullback.fst f' g' ≫ inv a))
    (uncurry (hoPullback.snd f' g' ≫ inv b)) (uncurry p)
    (by
      rw [← uncurry_natural_right, ← uncurry_natural_right, hp, ← hoPullback.condition₀_assoc,
        Category.assoc]
      refine congrArg uncurry (congrArg (_ ≫ ·) ?_)
      exact (IsIso.inv_comp_eq _).2 (((IsIso.comp_inv_eq _).2 h₁.symm).symm.trans
        (Category.assoc _ _ _)))
    (by
      rw [← uncurry_natural_right, ← uncurry_natural_right, hp, ← hoPullback.condition₁_assoc,
        Category.assoc]
      refine congrArg uncurry (congrArg (_ ≫ ·) ?_)
      exact (IsIso.inv_comp_eq _).2 (((IsIso.comp_inv_eq _).2 h₂.symm).symm.trans
        (Category.assoc _ _ _))))
  have q₁ : q ≫ (ihom K).map (hoPullback.fst f g) = hoPullback.fst f' g' ≫ inv a := by
    rw [← curry_natural_right, hoPullback.mk_fst, curry_uncurry]
  have q₂ : q ≫ (ihom K).map (hoPullback.snd f g) = hoPullback.snd f' g' ≫ inv b := by
    rw [← curry_natural_right, hoPullback.mk_snd, curry_uncurry]
  have q₃ : q ≫ (ihom K).map (hoPullback.path f g) = p := by
    rw [← curry_natural_right, hoPullback.mk_path, curry_uncurry]
  refine ⟨q, ihom_hoPullback_hom_ext ?_ ?_ ?_, hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [Category.assoc, q₁, ← Category.assoc, powerPoint_fst, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, q₂, ← Category.assoc, powerPoint_snd, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, q₃, ← Category.assoc, powerPoint_path, Category.assoc, Category.assoc,
      Functor.map_inv, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, powerPoint_fst, reassoc_of% q₁, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, powerPoint_snd, reassoc_of% q₂, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, powerPoint_path, reassoc_of% q₃]
    simp [p]

end Point

variable {J : Type} [SmallCategory J] {A A' B B' H H' : J ⥤ SSet.{0}} {f : A ⟶ H} {g : B ⟶ H}
  {f' : A' ⟶ H'} {g' : B' ⟶ H'}

/-- A power of a homotopy fibre product of diagrams is one. -/
theorem isIso_powerHoPullback (a : A ⋙ ihom K ⟶ A') (b : B ⋙ ihom K ⟶ B') (c : H ⋙ ihom K ⟶ H')
    (h₁ : Functor.whiskerRight f (ihom K) ≫ c = a ≫ f')
    (h₂ : Functor.whiskerRight g (ihom K) ≫ c = b ≫ g') [IsIso a] [IsIso b] [IsIso c] :
    IsIso (powerHoPullback a b c h₁ h₂) :=
  have : ∀ j, IsIso ((powerHoPullback a b c h₁ h₂).app j) := fun j ↦
    isIso_powerPoint _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)
  NatIso.isIso_of_isIso_app _

section Tensor

variable {I : Type} [SmallCategory I] {D A₁ A₁' A₂ A₂' : I ⥤ SSet.{0}}

/-- Families of pairs are pairs of families. -/
theorem whiskerRight_lift_powerTensor (p : D ⟶ A₁) (q : D ⟶ A₂) (α : A₁ ⋙ ihom K ⟶ A₁')
    (β : A₂ ⋙ ihom K ⟶ A₂') :
    Functor.whiskerRight (lift p q) (ihom K) ≫ powerTensor α β =
      lift (Functor.whiskerRight p (ihom K) ≫ α) (Functor.whiskerRight q (ihom K) ≫ β) := by
  rw [powerTensor, comp_lift, ← Functor.whiskerRight_comp_assoc, ← Functor.whiskerRight_comp_assoc,
    lift_fst, lift_snd]

/-- The first of a family of pairs. -/
theorem powerTensor_fst (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') :
    powerTensor α β ≫ fst A₁' A₂' = Functor.whiskerRight (fst A₁ A₂) (ihom K) ≫ α :=
  lift_fst _ _

/-- The second of a family of pairs. -/
theorem powerTensor_snd (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') :
    powerTensor α β ≫ snd A₁' A₂' = Functor.whiskerRight (snd A₁ A₂) (ihom K) ≫ β :=
  lift_snd _ _

/-- A power of a product is a product. -/
instance isIso_powerTensor (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') [IsIso α] [IsIso β] :
    IsIso (powerTensor α β) := by
  have key : ∀ {X Y X' Y' : SSet.{0}} (a : (ihom K).obj X ⟶ X') (b : (ihom K).obj Y ⟶ Y')
      [IsIso a] [IsIso b],
      IsIso (lift ((ihom K).map (fst X Y) ≫ a) ((ihom K).map (snd X Y) ≫ b)) := fun a b ↦ by
    rw [← lift_map]
    exact inferInstanceAs (IsIso (prodComparison (ihom K) _ _ ≫ _))
  have : ∀ j, IsIso ((powerTensor α β).app j) := fun j ↦ key (α.app j) (β.app j)
  exact NatIso.isIso_of_isIso_app _

end Tensor

section Maps

/-- Equal maps carry families equally. -/
theorem powerHoPullback_congr {a a' : A ⋙ ihom K ⟶ A'} {b b' : B ⋙ ihom K ⟶ B'}
    {c c' : H ⋙ ihom K ⟶ H'} {h₁ : Functor.whiskerRight f (ihom K) ≫ c = a ≫ f'}
    {h₂ : Functor.whiskerRight g (ihom K) ≫ c = b ≫ g'}
    {h₁' : Functor.whiskerRight f (ihom K) ≫ c' = a' ≫ f'}
    {h₂' : Functor.whiskerRight g (ihom K) ≫ c' = b' ≫ g'} (e : a = a') (e' : b = b')
    (e'' : c = c') : powerHoPullback a b c h₁ h₂ = powerHoPullback a' b' c' h₁' h₂' := by
  subst e e' e''
  rfl

end Maps

section Natural

/-- Evaluation at a vertex is natural in the diagram. -/
theorem whiskerRight_evalPower {J : Type} [SmallCategory J] {A A' : J ⥤ SSet.{0}} (φ : A ⟶ A')
    (k : K _⦋0⦌) :
    Functor.whiskerRight φ (ihom K) ≫ evalPower A' k = evalPower A k ≫ φ :=
  NatTrans.ext (funext fun _ ↦ Canon.ihom_map_evalVertex _ k)

/-- Constant families are natural in the diagram. -/
theorem constPower_whiskerRight {J : Type} [SmallCategory J] {A A' : J ⥤ SSet.{0}}
    (φ : A ⟶ A') :
    constPower A K ≫ Functor.whiskerRight φ (ihom K) = φ ≫ constPower A' K :=
  NatTrans.ext (funext fun _ ↦
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality (K := K) _).symm)

/-- The constant family on a path is the path of constant families. -/
theorem constantFamilyMaps_powerPath (Z : SSet.{0}) :
    Canon.constantFamilyMaps K (pathSpace Z) ≫ powerPath K Z =
      (ihom Δ[1]).map (Canon.constantFamilyMaps K Z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, powerPath, uncurry_curry, uncurry_natural_left, uncurry_curry]
  rw [show uncurry ((ihom Δ[1]).map (Canon.constantFamilyMaps K Z)) =
    (ihom.ev Δ[1]).app Z ≫ Canon.constantFamilyMaps K Z from by
      rw [← Category.id_comp ((ihom Δ[1]).map _), uncurry_natural_right, uncurry_id_eq_ev],
    Canon.constantFamilyMaps, Canon.constantFamilyMaps, ← curry_natural_left, uncurry_curry,
    whiskerLeft_snd]
  have h : K ◁ (Δ[1] ◁ curry (snd K (pathSpace Z))) ≫ (swapLeft K Δ[1] _).hom =
      (swapLeft K Δ[1] _).hom ≫ Δ[1] ◁ (K ◁ curry (snd K (pathSpace Z))) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [swapLeft]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]
  rw [← Category.assoc, h, Category.assoc, ← whiskerLeft_comp_assoc,
    show K ◁ curry (snd K (pathSpace Z)) ≫ (ihom.ev K).app (pathSpace Z) = snd K (pathSpace Z) from
      (uncurry_eq _).symm.trans (uncurry_curry _)]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [swapLeft]

/-- The constant family on a point of a homotopy fibre product. -/
theorem constantFamilyMaps_powerPoint {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (a : (ihom K).obj X ⟶ X') (b : (ihom K).obj Y ⟶ Y')
    (c : (ihom K).obj Z ⟶ Z') (h₁ : (ihom K).map f ≫ c = a ≫ f')
    (h₂ : (ihom K).map g ≫ c = b ≫ g') :
    Canon.constantFamilyMaps K (hoPullback f g) ≫ powerPoint a b c h₁ h₂ =
      hoPullback.map (Canon.constantFamilyMaps K X ≫ a) (Canon.constantFamilyMaps K Y ≫ b)
        (Canon.constantFamilyMaps K Z ≫ c)
        (by rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc,
          CobordismLow.DimensionOne.constantFamilyMaps_naturality])
        (by rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc,
          CobordismLow.DimensionOne.constantFamilyMaps_naturality]) := by
  have n : ∀ {S T : SSet.{0}} (φ : S ⟶ T) {U : SSet.{0}} (ψ : (ihom K).obj T ⟶ U),
      Canon.constantFamilyMaps K S ≫ (ihom K).map φ ≫ ψ =
        φ ≫ Canon.constantFamilyMaps K T ≫ ψ := fun φ U ψ ↦ by
    rw [← Category.assoc, ← CobordismLow.DimensionOne.constantFamilyMaps_naturality, Category.assoc]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, powerPoint_fst, hoPullback.map_fst, n]
  · rw [Category.assoc, powerPoint_snd, hoPullback.map_snd, n]
  · rw [Category.assoc, powerPoint_path, hoPullback.map_path, n,
      reassoc_of% constantFamilyMaps_powerPath, ← Functor.map_comp]

/-- Constant families in a homotopy fibre product. -/
theorem constPower_powerHoPullback (a : A ⋙ ihom K ⟶ A') (b : B ⋙ ihom K ⟶ B')
    (c : H ⋙ ihom K ⟶ H') (h₁ : Functor.whiskerRight f (ihom K) ≫ c = a ≫ f')
    (h₂ : Functor.whiskerRight g (ihom K) ≫ c = b ≫ g') :
    constPower (hoPullbackFunctor f g) K ≫ powerHoPullback a b c h₁ h₂ =
      hoPullbackFunctor.map (constPower A K ≫ a) (constPower B K ≫ b) (constPower H K ≫ c)
        (by rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc, constPower_whiskerRight])
        (by rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc,
          constPower_whiskerRight]) := by
  exact NatTrans.ext (funext fun j ↦
    constantFamilyMaps_powerPoint _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j))

end Natural

section Pairs

variable {I : Type} [SmallCategory I] {A₁ A₁' A₂ A₂' A₁'' A₂'' : I ⥤ SSet.{0}}

/-- The constant family on a pair is the pair of constant families. -/
theorem constPower_powerTensor (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') :
    constPower (A₁ ⊗ A₂) K ≫ powerTensor α β =
      (constPower A₁ K ≫ α) ⊗ₘ (constPower A₂ K ≫ β) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, powerTensor_fst, ← Category.assoc, constPower_whiskerRight, tensorHom_fst,
      Category.assoc]
  · rw [Category.assoc, powerTensor_snd, ← Category.assoc, constPower_whiskerRight, tensorHom_snd,
      Category.assoc]

/-- Maps of the factors act on families of pairs factorwise. -/
theorem powerTensor_tensorHom (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂')
    (φ : A₁' ⟶ A₁'') (ψ : A₂' ⟶ A₂'') :
    powerTensor α β ≫ (φ ⊗ₘ ψ) = powerTensor (α ≫ φ) (β ≫ ψ) := by
  rw [powerTensor, powerTensor, lift_map, Category.assoc, Category.assoc]

/-- Evaluation at a vertex of a family of pairs is the pair of evaluations. -/
theorem powerTensor_evalPower (k : K _⦋0⦌) :
    powerTensor (evalPower A₁ k) (evalPower A₂ k) = evalPower (A₁ ⊗ A₂) k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [powerTensor_fst, whiskerRight_evalPower]
  · rw [powerTensor_snd, whiskerRight_evalPower]

end Pairs

section Constants

variable (K)

/-- The families of points of a point are the point. -/
def powerTerminal (J : Type) [SmallCategory J] :
    (Functor.const J).obj (Δ[0] : SSet.{0}) ⋙ ihom K ⟶ (Functor.const J).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- There is one family of points of a point. -/
theorem ihom_obj₀_hom_ext {W : SSet.{0}} (φ ψ : W ⟶ (ihom K).obj Δ[0]) : φ = ψ :=
  uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

instance isIso_powerTerminal (J : Type) [SmallCategory J] : IsIso (powerTerminal K J) :=
  have : ∀ j, IsIso ((powerTerminal K J).app j) := fun _ ↦
    ⟨Canon.constantFamilyMaps K Δ[0], ihom_obj₀_hom_ext K _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  NatIso.isIso_of_isIso_app _

variable {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))

/-- The families over `K` of an `n`-uple simplicial space. -/
abbrev powerSpace {m : ℕ} (Z : NUpleSimplicialSpace.{0} m) : NUpleSimplicialSpace.{0} m :=
  Z ⋙ ihom K

/-- The constant family on an object. -/
abbrev constObj {m : ℕ} {Z : NUpleSimplicialSpace.{0} m} (x : Z.Obj) : (powerSpace K Z).Obj :=
  NUpleSimplicialSpace.objMap (constPower Z K) x

/-- The degenerate images of a constant family are the constant families. -/
theorem whiskerRight_objPoint (x : X.Obj) :
    Functor.whiskerRight (X.objPoint x) (ihom K) =
      powerTerminal K _ ≫ (powerSpace K X).objPoint (constObj K x) := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  have e : (SSet.const ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x) :
      Δ[0] ⟶ _) ≫ (constPower X K).app (op ((consFunctor n).obj (⦋0⦌, k.unop))) =
        ((powerSpace K X).objPoint (constObj K x)).app k := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    rw [← NatTrans.comp_app_apply, (constPower X K).naturality]
    rfl
  refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·) e)
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality (K := K) _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact ((congrArg (· ≫ _) (ihom_obj₀_hom_ext K _ (𝟙 _))).trans (Category.id_comp _)).symm

/-- **Families of arrows are arrows between constant families.** -/
def powerHomSpace (x y : X.Obj) :
    powerSpace K (X.homSpace x y) ⟶ (powerSpace K X).homSpace (constObj K x) (constObj K y) :=
  powerHoPullback (𝟙 _) (powerTerminal K _) (powerTensor (𝟙 _) (𝟙 _))
    (((whiskerRight_lift_powerTensor _ _ _ _).trans
      (congrArg₂ lift (Category.comp_id _) (Category.comp_id _))).trans (Category.id_comp _).symm)
    ((whiskerRight_lift_powerTensor _ _ _ _).trans ((congrArg₂ lift
      ((Category.comp_id _).trans (whiskerRight_objPoint K X x))
      ((Category.comp_id _).trans (whiskerRight_objPoint K X y))).trans (comp_lift _ _ _).symm))

instance isIso_powerHomSpace (x y : X.Obj) : IsIso (powerHomSpace K X x y) :=
  @isIso_powerHoPullback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _) inferInstance
    (@isIso_powerTensor _ _ _ _ _ _ _ _ _ (IsIso.id _) (IsIso.id _))

open NUpleSimplicialSpace

/-- The constant family on an arrow is that arrow between constant families. -/
theorem constPower_powerHomSpace (x y : X.Obj) :
    constPower (X.homSpace x y) K ≫ powerHomSpace K X x y =
      homSpaceMap (constPower X K) x y := by
  refine (constPower_powerHoPullback _ _ _ _ _).trans (hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_)
  · exact Category.comp_id _
  · exact NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact (constPower_powerTensor _ _).trans
      (congrArg₂ MonoidalCategory.tensorHom (Category.comp_id _) (Category.comp_id _))

/-- Evaluation at a vertex of a family of arrows is the arrow of evaluations. -/
theorem powerHomSpace_evalPower (k : K _⦋0⦌) (x y : X.Obj)
    (hx : objMap (evalPower X k) (constObj K x) = x)
    (hy : objMap (evalPower X k) (constObj K y) = y) :
    powerHomSpace K X x y ≫ homSpaceMapOfEq (evalPower X k) hx hy =
      evalPower (X.homSpace x y) k := by
  refine (powerHoPullback_map _ _ _ _ _ _ _ _ _ _).trans ((powerHoPullback_congr ?_ ?_ ?_).trans
    (powerHoPullback_evalPower k (whiskerRight_evalPower _ k) (whiskerRight_evalPower _ k)))
  · exact Category.id_comp _
  · exact NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact (powerTensor_tensorHom _ _ _ _).trans ((congrArg₂ powerTensor (Category.id_comp _)
      (Category.id_comp _)).trans (powerTensor_evalPower k))

/-- The arrow between constant families of a constant family on an arrow. -/
theorem objMap_powerHomSpace_constObj (x y : X.Obj) (u : (X.homSpace x y).Obj) :
    objMap (powerHomSpace K X x y) (constObj K u) =
      objMap (homSpaceMap (constPower X K) x y) u :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun φ ↦ objMap φ u) (constPower_powerHomSpace K X x y))

/-- **Families of 2-morphisms are 2-morphisms between constant families.** -/
def powerTwoHomSpace (Y : NUpleSimplicialSpace.{0} (n + 1 + 1)) (x y : Y.Obj)
    (u v : (Y.homSpace x y).Obj) :
    powerSpace K ((Y.homSpace x y).homSpace u v) ⟶
      ((powerSpace K Y).homSpace (constObj K x) (constObj K y)).homSpace
        (objMap (homSpaceMap (constPower Y K) x y) u)
        (objMap (homSpaceMap (constPower Y K) x y) v) :=
  powerHomSpace K (Y.homSpace x y) u v ≫ homSpaceMapOfEq (powerHomSpace K Y x y)
    (objMap_powerHomSpace_constObj K Y x y u) (objMap_powerHomSpace_constObj K Y x y v)

/-- A map between named spaces of arrows is invertible with the map. -/
theorem isIso_homSpaceMapOfEq {W W' : NUpleSimplicialSpace.{0} (n + 1)} (φ : W ⟶ W') [IsIso φ]
    {a b : W.Obj} {a' b' : W'.Obj} (ha : objMap φ a = a') (hb : objMap φ b = b') :
    IsIso (homSpaceMapOfEq φ ha hb) := by
  subst ha hb
  exact isIso_homSpaceMap φ a b

instance isIso_powerTwoHomSpace (Y : NUpleSimplicialSpace.{0} (n + 1 + 1)) (x y : Y.Obj)
    (u v : (Y.homSpace x y).Obj) : IsIso (powerTwoHomSpace K Y x y u v) :=
  have := isIso_homSpaceMapOfEq (powerHomSpace K Y x y)
    (objMap_powerHomSpace_constObj K Y x y u) (objMap_powerHomSpace_constObj K Y x y v)
  IsIso.comp_isIso

end Constants

end FusionFieldTheory
