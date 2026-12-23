import Canon.AlgebraicTopology.Theta.FramedTangle
import Canon.Lemmas.ComplementaryLemmas.TowerLimit.HalfLines
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# A tower of tangle enrichments with contractible stages and empty limit

Over a category with one object factorization homology is the value of the coefficients.  With the
half-lines `[k, ∞)` as coefficients the tangle enrichments make a tower whose stages are
contractible at every cell, and whose limit is empty at every cell.
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ComplementaryLemmas

/-- All objects of the category with one object. -/
abbrev allPoints : ObjectProperty (Discrete PUnit.{1}) := ⊤

/-- The one object, as an object with the trivial property. -/
abbrev onePoint : allPoints.FullSubcategory := ⟨⟨PUnit.unit⟩, trivial⟩

/-- The coefficients with the half-line `[k, ∞)` as their value. -/
abbrev halfLineCoefficients (k : ℕ) : allPoints.FullSubcategory ⥤ TopCat.{0} :=
  (Functor.const _).obj (halfLine k)

/-- The inclusions of the half-lines, as maps of coefficients. -/
abbrev coefficientsMap (k : ℕ) : halfLineCoefficients (k + 1) ⟶ halfLineCoefficients k :=
  (Functor.const _).map (halfLineMap k.le_succ)

/-- The realised nerve of a category with one object and one morphism is a point. -/
theorem subsingleton_toTop_nerve (C : Type) [SmallCategory C] [Nonempty C] [Subsingleton C]
    [∀ a b : C, Subsingleton (a ⟶ b)] :
    Subsingleton (SSet.toTop.obj (SSet.uliftFunctor.{0, 0}.obj (nerve C))) := by
  let N := SSet.uliftFunctor.{0, 0}.obj (nerve C)
  let e : N ≅ Δ[0] :=
    { hom := SSet.stdSimplex.isTerminalObj₀.from N
      inv := SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₀ (Classical.arbitrary C)))
      hom_inv_id := by
        ext n x
        exact ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
          fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  let e' : SSet.toTop.obj N ≅ SimplexCategory.toTop.{0}.obj ⦋0⦌ :=
    SSet.toTop.mapIso e ≪≫ SSet.toTopSimplex.app ⦋0⦌
  exact ⟨fun a b ↦ (TopCat.homeoOfIso e').injective (Subsingleton.elim _ _)⟩

instance (a b : allPoints.FullSubcategory) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

instance (a b : CostructuredArrow allPoints.ι onePoint.obj) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

instance : Subsingleton (CostructuredArrow allPoints.ι onePoint.obj) := by
  constructor
  rintro ⟨⟨⟨⟨⟩⟩, _⟩, ⟨⟨⟩⟩, f⟩ ⟨⟨⟨⟨⟩⟩, _⟩, ⟨⟨⟩⟩, g⟩
  obtain rfl : f = g := Subsingleton.elim _ _
  rfl

instance (j : CostructuredArrow allPoints.ι onePoint.obj) : Subsingleton (Under j) := by
  constructor
  rintro ⟨⟨⟨⟩⟩, a, f⟩ ⟨⟨⟨⟩⟩, b, g⟩
  obtain rfl : a = b := Subsingleton.elim _ _
  obtain rfl : f = g := Subsingleton.elim _ _
  rfl

instance (j : CostructuredArrow allPoints.ι onePoint.obj) : Subsingleton (Under j)ᵒᵖ :=
  ⟨fun _ _ => Opposite.unop_injective (Subsingleton.elim _ _)⟩

instance (j : CostructuredArrow allPoints.ι onePoint.obj) (a b : (Under j)ᵒᵖ) :
    Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Quiver.Hom.unop_inj (Under.UnderMorphism.ext (Subsingleton.elim _ _))⟩

variable (F : allPoints.FullSubcategory ⥤ TopCat.{0})

/-- Over the category with one object factorization homology is contractible if the value of the
coefficients is. -/
theorem contractibleSpace_factorizationHomology [ContractibleSpace (F.obj onePoint)] :
    ContractibleSpace ((allPoints.factorizationHomologyFunctor F).obj onePoint.obj) := by
  let D := CostructuredArrow.proj allPoints.ι onePoint.obj ⋙ F
  let G := ((Under.mapFunctor (CostructuredArrow allPoints.ι onePoint.obj) ⋙ Cat.opFunctor ⋙
    nerveFunctor.{0, 0}) ⋙ (SSet.uliftFunctor.{0, 0} ⋙ SSet.toTop.{0})) ⋙
      (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft _ _ _).obj D
  let j₀ : CostructuredArrow allPoints.ι onePoint.obj :=
    CostructuredArrow.mk (Y := onePoint) (𝟙 onePoint.obj)
  let c : (nerve (Under j₀)ᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ (op (Under.mk (𝟙 j₀)))
  let w : SSet.toTop.obj (SSet.uliftFunctor.{0, 0}.obj (nerve (Under j₀)ᵒᵖ)) :=
    (SSet.toTop.map (SSet.yonedaEquiv.symm (ULift.up c))).hom
      ((SSet.toTopSimplex.{0}.inv.app ⦋0⦌).hom default)
  have : Nonempty (Under j₀)ᵒᵖ := ⟨op (Under.mk (𝟙 j₀))⟩
  have hw := subsingleton_toTop_nerve (Under j₀)ᵒᵖ
  let a : coend G ⟶ F.obj onePoint := allPoints.augmentation F onePoint
  let s : F.obj onePoint ⟶ coend G := lift (𝟙 _) (TopCat.const w) ≫ coend.ι G j₀
  have ha : coend.ι G j₀ ≫ a = fst _ _ := by
    refine (coend.ι_desc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.comp_id _)
    exact congrArg (fst _ _ ≫ ·) (F.map_id onePoint)
  have h : a ≫ s = 𝟙 _ := by
    refine coend.hom_ext (F := G) fun j => ?_
    obtain rfl : j = j₀ := Subsingleton.elim _ _
    rw [← Category.assoc, ha, Category.comp_id]
    ext ⟨x, v⟩
    exact congrArg (fun v => (coend.ι G j₀) (x, v)) (hw.elim _ _)
  have h' : s ≫ a = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) ha).trans (lift_fst _ _))
  exact (TopCat.homeoOfIso ⟨a, s, h, h'⟩).contractibleSpace

/-- The augmentation of factorization homology is natural in the coefficients. -/
theorem factorizationHomologyNatTrans_augmentation {F F' : allPoints.FullSubcategory ⥤ TopCat.{0}}
    (α : F ⟶ F') :
    (allPoints.factorizationHomologyNatTrans α).app onePoint.obj ≫
      allPoints.augmentation F' onePoint = allPoints.augmentation F onePoint ≫ α.app onePoint := by
  let G (F : allPoints.FullSubcategory ⥤ TopCat.{0}) :=
    ((Under.mapFunctor (CostructuredArrow allPoints.ι onePoint.obj) ⋙ Cat.opFunctor ⋙
      nerveFunctor.{0, 0}) ⋙ (SSet.uliftFunctor.{0, 0} ⋙ SSet.toTop.{0})) ⋙
        (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft _ _ _).obj
          (CostructuredArrow.proj allPoints.ι onePoint.obj ⋙ F)
  refine coend.hom_ext (F := G F) fun j => ?_
  let f : j.left ⟶ onePoint := ObjectProperty.homMk j.hom
  have h₁ : coend.ι (G F) j ≫ (allPoints.factorizationHomologyNatTrans α).app onePoint.obj =
      (α.app j.left ▷ _) ≫ coend.ι (G F') j := coend.ι_map _ _
  have h₂ : coend.ι (G F') j ≫ allPoints.augmentation F' onePoint = fst _ _ ≫ F'.map f :=
    coend.ι_desc _ _ _
  have h₃ : coend.ι (G F) j ≫ allPoints.augmentation F onePoint = fst _ _ ≫ F.map f :=
    coend.ι_desc _ _ _
  ext ⟨x, v⟩
  have e₁ := ConcreteCategory.congr_hom h₁ (x, v)
  have e₂ := ConcreteCategory.congr_hom h₂ (α.app j.left x, v)
  have e₃ := ConcreteCategory.congr_hom h₃ (x, v)
  exact (congrArg (allPoints.augmentation F' onePoint) e₁).trans (e₂.trans
    ((ConcreteCategory.congr_hom (α.naturality f) x).symm.trans
      (congrArg (α.app onePoint) e₃.symm)))

variable (n : ℕ)

/-- The functor from the cells to the category with one object. -/
abbrev toPoint : (Theta.ZeroPointed n)ᵒᵖ ⥤ Discrete PUnit.{1} :=
  (Functor.const _).obj onePoint.obj

/-- The maps of the tower of the tangle enrichments with the half-lines as coefficients. -/
noncomputable def tangleTowerMap (k : ℕ) :
    Theta.geometricTangleEnrichment (toPoint n) (𝟭 _) allPoints (halfLineCoefficients (k + 1)) ⟶
      Theta.geometricTangleEnrichment (toPoint n) (𝟭 _) allPoints (halfLineCoefficients k) :=
  Functor.whiskerLeft (toPoint n ⋙ 𝟭 _)
    (allPoints.factorizationHomologyNatTrans (coefficientsMap k))

/-- The stages of the tower are contractible at every cell. -/
theorem contractibleSpace_tangleStage (k : ℕ) (T : (Theta.ZeroPointed n)ᵒᵖ) :
    ContractibleSpace ((Theta.geometricTangleEnrichment (toPoint n) (𝟭 _) allPoints
      (halfLineCoefficients k)).obj T) :=
  have : ContractibleSpace ((halfLineCoefficients k).obj onePoint) :=
    inferInstanceAs (ContractibleSpace (halfLine k))
  contractibleSpace_factorizationHomology (halfLineCoefficients k)

/-- At every cell the tower has no compatible sequence of points, so its limit is empty there. -/
theorem not_exists_tangleTower_point (T : (Theta.ZeroPointed n)ᵒᵖ) :
    ¬ ∃ x : ∀ k, (Theta.geometricTangleEnrichment (toPoint n) (𝟭 _) allPoints
      (halfLineCoefficients k)).obj T, ∀ k, (tangleTowerMap n k).app T (x (k + 1)) = x k := by
  rintro ⟨x, hx⟩
  refine false_of_halfLine
    (fun k => allPoints.augmentation (halfLineCoefficients k) onePoint (x k)) fun k => ?_
  exact (ConcreteCategory.congr_hom (factorizationHomologyNatTrans_augmentation
    (coefficientsMap k)) (x (k + 1))).symm.trans
      (congrArg (allPoints.augmentation (halfLineCoefficients k) onePoint) (hx k))

/-- The limit of the tower of the tangle enrichments is empty at every cell. -/
theorem isEmpty_limit_tangleTower (T : (Theta.ZeroPointed n)ᵒᵖ) :
    IsEmpty ((limit (Functor.ofOpSequence (X := fun k => Theta.geometricTangleEnrichment
      (toPoint n) (𝟭 _) allPoints (halfLineCoefficients k)) (tangleTowerMap n))).obj T) := by
  let K := Functor.ofOpSequence (X := fun k => Theta.geometricTangleEnrichment
    (toPoint n) (𝟭 _) allPoints (halfLineCoefficients k)) (tangleTowerMap n)
  refine ⟨fun x => not_exists_tangleTower_point n T
    ⟨fun k => (limit.π K (op k)).app T x, fun k => ?_⟩⟩
  have h := limit.w K (homOfLE (Nat.le_add_right k 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) x

end ComplementaryLemmas
