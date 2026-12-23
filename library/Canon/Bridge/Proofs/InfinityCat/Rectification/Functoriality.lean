import Canon.Bridge.Proofs.InfinityCat.Rectification.GammaPowers

/-!
# Rectification along maps over the base

A map over the nerve of a category which keeps coCartesian edges composes slice sections.  So the
rectified diagram, the slice sections along functors and their comparisons with relative nerves
and with sections of powers are natural in such maps.

## Main definitions and results

* `InfinityCat.Rectification.straightenMap`, `InfinityCat.Rectification.alongPush`
* `InfinityCat.Rectification.alongPush_alongToRelativeNerve`
* `InfinityCat.Rectification.alongPush_alongToSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C C' : SSet.{u}} {p : C ⟶ nerve I} {p' : C' ⟶ nerve I}
  (φ : C ⟶ C') (hw : φ ≫ p' = p)
  (hφ : ∀ e : C _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p' (φ.app _ e))

include hw hφ

/-- Families compose with a map keeping coCartesian edges. -/
theorem IsUnderSection.comp {i : I} {A : SSet.{u}} {s : A ⊗ nerve (Under i) ⟶ C}
    (hs : IsUnderSection p i s) : IsUnderSection p' i (s ≫ φ) :=
  ⟨by rw [Category.assoc, hw, hs.1], fun v e => hφ _ (hs.2 v e)⟩

/-- Slice sections compose with a map keeping coCartesian edges. -/
theorem IsSliceSection.comp {K : SSet.{u}} {a : K ⟶ nerve I}
    {s : (arrOver a : SSet.{u}) ⟶ C} (hs : IsSliceSection p a s) :
    IsSliceSection p' a (s ≫ φ) :=
  ⟨by rw [Category.assoc, hw, hs.1], fun e he => hφ _ (hs.2 e he)⟩

/-- The map of rectified diagrams given by a map keeping coCartesian edges. -/
def straightenMap : straighten p ⟶ straighten p' where
  app i :=
    { app := fun m => ↾fun s : (straightenObj p i).obj m =>
        (⟨s.1 ≫ φ, s.2.comp φ hw hφ⟩ : (straightenObj p' i).obj m)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  naturality _ _ _ := rfl

variable {A : Type u} [Category.{0} A] {G G' : A ⥤ I}

variable (G) in
/-- The map of slice sections along a functor given by a map keeping coCartesian edges. -/
def alongPush : (sectionsAlong p G : SSet.{u}) ⟶ (sectionsAlong p' G : SSet.{u}) where
  app _ := ↾fun z => ⟨(z.1.1,
    { base := z.1.2.base
      sect := z.1.2.sect ≫ φ
      isSection := z.1.2.isSection.comp φ hw hφ }), z.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The map lies over the nerve. -/
theorem alongPush_alongBase : alongPush φ hw hφ G ≫ alongBase p' G = alongBase p G :=
  rfl

/-- The map is natural in the functor. -/
theorem alongMap_alongPush (α : G ⟶ G') :
    alongMap p α ≫ alongPush φ hw hφ G' = alongPush φ hw hφ G ≫ alongMap p' α :=
  rfl

/-- The map commutes with the comparisons with relative nerves. -/
theorem alongPush_alongToRelativeNerve :
    alongPush φ hw hφ G ≫ alongToRelativeNerve p' G = alongToRelativeNerve p G ≫
      Canon.RelativeNerve.mapNat (Functor.whiskerLeft G (straightenMap φ hw hφ)) := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => rfl))

variable {P : Type u} [Category.{0} P] {H : P × A ⥤ I}

/-- The map commutes with taking sections. -/
theorem alongPush_alongToSections (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    alongPush φ hw hφ G ≫ alongToSections p' β ≫
        (coCartesianSections p' (nerveProd P A ≫ nerveMap H)).ι =
      alongToSections p β ≫ (coCartesianSections p (nerveProd P A ≫ nerveMap H)).ι ≫
        (ihom (nerve P)).map φ ▷ nerve A := by
  have h : (nerve P ◁ alongPush φ hw hφ G) ≫ alongEval p' β = alongEval p β ≫ φ := rfl
  rw [alongToSections_ι, ← Category.assoc (alongToSections p β), alongToSections_ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
      ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, h]
  · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd,
      alongPush_alongBase]

end

noncomputable section Gamma

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} (φ : V ⟶ V')
  (hw : φ ≫ q' = q)
  (hφ : ∀ e : V _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (φ.app _ e)) (n : ℕ)

include hw hφ

/-- The map of rectified diagrams of powers given by a map keeping coCartesian edges. -/
def gammaDiagramsMap : gammaDiagrams q n ⟶ gammaDiagrams q' n :=
  Functor.whiskerLeft (gammaIndex.{u} n) (Functor.whiskerRight
    ((Functor.whiskeringRight _ _ _).map (straightenMap (I := FinPtd.{u}) φ hw hφ))
    ((Functor.whiskeringLeft _ _ _).obj (DeltaN.lift.{u} n).op))

/-- The map of slice sections along the smash products. -/
def gammaSectionsMap : gammaSections q n ⟶ gammaSections q' n where
  app m := alongPush (I := FinPtd.{u}) φ hw hφ ((gammaIndex n).obj m)
  naturality _ _ f := alongMap_alongPush (I := FinPtd.{u}) φ hw hφ ((gammaIndex n).map f)

/-- It lies over the base. -/
theorem gammaSectionsMap_proj (m : HigherCat.SegalGamma) :
    (gammaSectionsMap φ hw hφ n).app m ≫ gammaSections.proj q' n m =
      gammaSections.proj q n m :=
  rfl

/-- It commutes with the maps to the powers. -/
theorem gammaSectionsMap_gammaToPower (m : HigherCat.SegalGamma) :
    (gammaSectionsMap φ hw hφ n).app m ≫ (gammaToPower q' n).app m ≫ (deltaPower q' n m).ι =
      (gammaToPower q n).app m ≫ (deltaPower q n m).ι ≫
        (ihom (gammaUnder.{u}.obj (op m))).map φ ▷ NDelta.{u} n :=
  alongPush_alongToSections (I := FinPtd.{u}) φ hw hφ (gammaArrow n m)

/-- It commutes with the maps to the relative nerves. -/
theorem gammaSectionsMap_gammaToRelative (m : HigherCat.SegalGamma) :
    (gammaSectionsMap φ hw hφ n).app m ≫ (gammaToRelative q' n).app m =
      (gammaToRelative q n).app m ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsMap φ hw hφ n).app m) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (alongPush_alongToRelativeNerve (I := FinPtd.{u}) φ hw hφ)).trans ?_)
  rfl

end Gamma

end InfinityCat.Rectification
