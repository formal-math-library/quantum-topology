import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageFamily

/-!
# Evaluation of the family of the collages at the word of no letters

The word of no letters has no arrows, so a member of the family of the collages evaluates there to
the source of the adjunction for words out of `1` and to its target for words out of `2`.

## Main definitions

* `HigherFusion.AdjunctionOver.collageEval₀`, `HigherFusion.AdjunctionOver.collageEval₁`

## Main results

* `HigherFusion.AdjunctionOver.isInjectiveFibration_collageEval₀` and its three companions.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift toUnit)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation WordCollage

/-- A point of a simplicial set with one simplex in each dimension makes constant maps all maps. -/
theorem isIso_constantSection {K : SSet.{0}} (x : K _⦋0⦌) [∀ n, Subsingleton (K.obj n)]
    (X : MultiSimplicialSpace.{0} 2) : IsIso (constantSection (innerCylinder K) X) := by
  let q : ∀ Y : MultiSimplicialSpace.{0} 2, Y ⟶ innerCylinder K ⊗ Y := fun Y ↦
    lift (toUnit _ ≫ innerPoint x) (𝟙 Y)
  have hq : ∀ Y, q Y ≫ snd _ _ = 𝟙 Y := fun Y ↦ CartesianMonoidalCategory.lift_snd _ _
  have hn : ∀ {Y Z : MultiSimplicialSpace.{0} 2} (f : Y ⟶ Z),
      q Y ≫ innerCylinder K ◁ f = f ≫ q Z := fun f ↦
    CartesianMonoidalCategory.hom_ext _ _
      (by simp [q])
      (by simp [q])
  refine ⟨q _ ≫ (ihom.ev _).app X, ?_, uncurry_injective ?_⟩
  · rw [← Category.assoc, ← hn, Category.assoc, ← uncurry_eq, uncurry_curry, hq]
  · rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      uncurry_id_eq_ev]
    have e : snd (innerCylinder K) ((ihom (innerCylinder K)).obj X) ≫ q _ = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _
        (NatTrans.ext (funext fun k ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
          fun _ ↦ Subsingleton.elim (α := K.obj (op ((k.unop 1 : SimplexCategory)))) _ _))
        (by simp [q])
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _))

/-- Out of an empty simplicial set all exponentials agree. -/
theorem isIso_ihom_map_innerCylinder {K : SSet.{0}} [∀ n, IsEmpty (K.obj n)]
    {X Y : MultiSimplicialSpace.{0} 2} (f : X ⟶ Y) :
    IsIso ((ihom (innerCylinder K)).map f) := by
  have : ∀ (A Z : MultiSimplicialSpace.{0} 2), Subsingleton (A ⟶ (ihom (innerCylinder K)).obj Z) :=
    fun A Z ↦ ⟨fun a b ↦ uncurry_injective (NatTrans.ext (funext fun k ↦ SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ (IsEmpty.false (α := K.obj (op (k.unop 1))) z.1).elim))⟩
  refine ⟨curry
    { app := fun k ↦
        { app := fun m ↦ ↾fun z ↦ (IsEmpty.false (α := K.obj (op (k.unop 1))) z.1).elim
          naturality := fun m m' _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            (IsEmpty.false (α := K.obj (op (k.unop 1))) z.1).elim }
      naturality := fun k k' _ ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        (IsEmpty.false (α := K.obj (op (k.unop 1))) z.1).elim },
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The chain at the word of no letters. -/
def freePoint (s : Bool) :
    ((freeSubcomplex s : (nerve (WordCollage s)).Subcomplex) : SSet.{0}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (free s), fun _ ↦ rfl⟩

/-- The word of no letters has one map to itself. -/
theorem subsingleton_end_free (s : Bool) {X Y : WordCollage s} (hX : X = free s) (hY : Y = free s)
    (f g : X ⟶ Y) : f = g := by
  subst hX hY
  refine hom_ext fun x ↦ ?_
  have h : ∀ y : Fin (free s).len, (y : ℕ) = 0 := fun y ↦ by
    have := y.isLt
    cases s <;> simp [free] at this ⊢; omega
  exact (h _).trans (h _).symm

instance subsingleton_freeSubcomplex (s : Bool) (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((freeSubcomplex s : (nerve (WordCollage s)).Subcomplex) : SSet.{0}).obj n) :=
  ⟨fun a b ↦ Subtype.ext (CategoryTheory.Functor.ext (fun i ↦ (a.2 i).trans (b.2 i).symm)
    fun i j _ ↦ subsingleton_end_free s (a.2 i) (a.2 j) _ _)⟩

/-- The left words among the word of no letters. -/
theorem leftWords_inf_free_false :
    (leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false =
      freeSubcomplex false :=
  inf_eq_right.2 fun _ _ hx i ↦ congrArg WordCollage.right (hx i)

instance isEmpty_leftWords_inf_free (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((leftWords true).preimage (𝟙 (nerve (WordCollage true))) ⊓ freeSubcomplex true :
      (nerve (WordCollage true)).Subcomplex).toSSet.obj n) :=
  ⟨fun x ↦ Bool.false_ne_true ((x.2.1 0).symm.trans (congrArg WordCollage.right (x.2.2 0)))⟩

instance subsingleton_leftWords_inf_free (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓
      freeSubcomplex false : (nerve (WordCollage false)).Subcomplex).toSSet.obj n) :=
  ⟨fun a b ↦ Subtype.ext (congrArg
    (fun z : ((freeSubcomplex false : (nerve (WordCollage false)).Subcomplex) : SSet.{0}).obj n ↦
      z.1) ((subsingleton_freeSubcomplex false n).allEq ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩))⟩

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (hc : ∀ a, (innerColumn B a).IsCompleteSegalSpace)
  (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)

namespace AdjunctionOver

instance isIso_pre_free_false :
    IsIso ((MonoidalClosed.pre (innerCylinderMap (SSet.Subcomplex.homOfLE
      (inf_le_right : (leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓
        freeSubcomplex false ≤ freeSubcomplex false)))).app E₁.left) := by
  have : IsIso (SSet.Subcomplex.homOfLE (inf_le_right : (leftWords false).preimage
      (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false ≤ freeSubcomplex false)) :=
    ⟨SSet.Subcomplex.homOfLE leftWords_inf_free_false.ge, SSet.Subcomplex.homOfLE_comp _ _ |>.trans
      (SSet.Subcomplex.homOfLE_refl _), SSet.Subcomplex.homOfLE_comp _ _ |>.trans
        (SSet.Subcomplex.homOfLE_refl _)⟩
  have hpre : ∀ {W W' : MultiSimplicialSpace.{0} 2} (c : W ⟶ W') [IsIso c],
      IsIso (MonoidalClosed.pre c) := fun c _ ↦
    ⟨⟨MonoidalClosed.pre (inv c),
      by rw [← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id],
      by rw [← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]⟩⟩
  have : IsIso (innerCylinderMap (SSet.Subcomplex.homOfLE (inf_le_right :
      (leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓
        freeSubcomplex false ≤ freeSubcomplex false))) :=
    inferInstanceAs (IsIso ((innerShape ⋙ innerConst 1).map _))
  have := hpre (innerCylinderMap (SSet.Subcomplex.homOfLE (inf_le_right :
      (leftWords false).preimage (𝟙 (nerve (WordCollage false))) ⊓
        freeSubcomplex false ≤ freeSubcomplex false)))
  infer_instance

/-- The value at the word of no letters out of `1`. -/
noncomputable def freeValue₀ :
    mixedPower A.left.left E₁.hom ((leftWords false).preimage (𝟙 (nerve (WordCollage false))))
      (freeSubcomplex false) ⟶ E₀.left :=
  have := isIso_constantSection (K := ((leftWords false).preimage
    (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex).toSSet)
    ⟨(freePoint false).1, leftWords_inf_free_false.ge _ (freePoint false).2⟩ E₀.left
  pullback.fst _ _ ≫ pullback.fst _ _ ≫ inv (constantSection (innerCylinder _) E₀.left)

/-- The value at the word of no letters out of `2`. -/
noncomputable def freeValue₁ :
    mixedPower A.left.left E₁.hom ((leftWords true).preimage (𝟙 (nerve (WordCollage true))))
      (freeSubcomplex true) ⟶ E₁.left :=
  have := isIso_constantSection (freePoint true) E₁.left
  pullback.fst _ _ ≫ pullback.snd _ _ ≫ inv (constantSection (innerCylinder _) E₁.left)

instance isIso_freeValue₀ : IsIso A.freeValue₀ := by
  have := isIso_constantSection (K := ((leftWords false).preimage
    (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex).toSSet)
    ⟨(freePoint false).1, leftWords_inf_free_false.ge _ (freePoint false).2⟩ E₀.left
  have := isIso_constantSection (freePoint false) B
  unfold freeValue₀
  infer_instance

instance isIso_freeValue₁ : IsIso A.freeValue₁ := by
  have := isIso_constantSection (freePoint true) E₁.left
  have := isIso_constantSection (freePoint true) B
  have := isIso_ihom_map_innerCylinder (K := ((leftWords true).preimage
    (𝟙 (nerve (WordCollage true))) ⊓ freeSubcomplex true :
      (nerve (WordCollage true)).Subcomplex).toSSet) A.left.left
  unfold freeValue₁
  infer_instance

theorem freeValue₀_w : A.freeValue₀ ≫ E₀.hom = pullback.snd _ _ := by
  have := isIso_constantSection (K := ((leftWords false).preimage
    (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex).toSSet)
    ⟨(freePoint false).1, leftWords_inf_free_false.ge _ (freePoint false).2⟩ E₀.left
  have := isIso_constantSection (K := ((leftWords false).preimage
    (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex).toSSet)
    ⟨(freePoint false).1, leftWords_inf_free_false.ge _ (freePoint false).2⟩ B
  refine (cancel_mono (constantSection (innerCylinder ((leftWords false).preimage
    (𝟙 (nerve (WordCollage false))) ⊓ freeSubcomplex false :
      (nerve (WordCollage false)).Subcomplex).toSSet) B)).1 ?_
  rw [Category.assoc, constantSection_naturality, freeValue₀, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, ← Over.w A.left, Functor.map_comp,
    ← constantSection_pre (innerCylinderMap (SSet.Subcomplex.homOfLE inf_le_right)) B]
  refine (congrArg (pullback.fst _ _ ≫ ·) (pullback.condition_assoc _)).trans ?_
  refine (congrArg (fun t ↦ pullback.fst _ _ ≫ pullback.snd _ _ ≫ t)
    ((MonoidalClosed.pre _).naturality E₁.hom).symm).trans ?_
  refine Eq.trans ?_ (pullback.condition_assoc _)
  exact congrArg (pullback.fst _ _ ≫ ·) (Category.assoc _ _ _).symm

theorem freeValue₁_w : A.freeValue₁ ≫ E₁.hom = pullback.snd _ _ := by
  have := isIso_constantSection (freePoint true) E₁.left
  have := isIso_constantSection (freePoint true) B
  refine (cancel_mono (constantSection
    (innerCylinder ((freeSubcomplex true : (nerve (WordCollage true)).Subcomplex) : SSet.{0}))
      B)).1 ?_
  rw [Category.assoc, constantSection_naturality, freeValue₁, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, ← pullback.condition]

/-- Evaluation at the word of no letters out of `1`. -/
noncomputable def collageEval₀ : A.collageMember hB h₀ h₁ false ⟶ E₀ :=
  Over.homMk (A.collageFree hB h₀ h₁ false ≫ A.freeValue₀)
    (by rw [Category.assoc, freeValue₀_w, collageFree_snd])

/-- Evaluation at the word of no letters out of `2`. -/
noncomputable def collageEval₁ : A.collageMember hB h₀ h₁ true ⟶ E₁ :=
  Over.homMk (A.collageFree hB h₀ h₁ true ≫ A.freeValue₁)
    (by rw [Category.assoc, freeValue₁_w, collageFree_snd])

theorem isInjectiveFibration_collageEval₀ :
    IsInjectiveFibration (A.collageEval₀ hB h₀ h₁).left :=
  (A.isInjectiveFibration_collageFree hB h₀ h₁ false).comp fun _ _ _ _ _ ↦ inferInstance

theorem isInjectiveFibration_collageEval₁ :
    IsInjectiveFibration (A.collageEval₁ hB h₀ h₁).left :=
  (A.isInjectiveFibration_collageFree hB h₀ h₁ true).comp fun _ _ _ _ _ ↦ inferInstance

include hc in
theorem isLevelwiseWeakEquivalence_collageEval₀ :
    IsLevelwiseWeakEquivalence (A.collageEval₀ hB h₀ h₁).left := fun k ↦
  (A.isLevelwiseWeakEquivalence_collageFree hB hc h₀ h₁ false k).comp
    (Canon.IsWeakEquivalence.of_isIso _)

include hc in
theorem isLevelwiseWeakEquivalence_collageEval₁ :
    IsLevelwiseWeakEquivalence (A.collageEval₁ hB h₀ h₁).left := fun k ↦
  (A.isLevelwiseWeakEquivalence_collageFree hB hc h₀ h₁ true k).comp
    (Canon.IsWeakEquivalence.of_isIso _)

end AdjunctionOver

end HigherFusion
