import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.GappedBoundary.CircleTheory.Sanity
import Canon.HigherFusion.GappedBoundary.CircleTheory.Witnesses.TheoryValues
import Canon.HigherFusion.GappedBoundary.CircleValue.ReshetikhinTuraev
import Canon.HigherFusion.GappedBoundary.DiscLoop.Sanity
import Canon.HigherFusion.GappedBoundary.FramedCircle.Sanity
import Canon.HigherFusion.GappedBoundary.Truncation.Sanity
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.Lemmas.TensorCat.VecEndofunctor
import Canon.TensorCat.Nondegenerate.Sanity
import Canon.TensorCat.TC.Presentation.Sanity

/-!
# Tests for Reshetikhin–Turaev theories

* The tautological theory of the framed bordisms has every bordism for its own value, so it tells
  the two framed circles apart. A strict map of the bordisms to a target is a theory too, and so is
  the truncation of a fully extended theory.
* A theory is a functor: it respects the faces of bordisms up to a path, so the source and the
  target of a bordism, and carries equivalent 1-manifolds to equivalent objects.
* It is symmetric monoidal: the empty 1-manifold goes to a unit and a disjoint union to a product.
  In `Cat_ℂ` these are the category of vector spaces and the Deligne–Kelly product.
* The targets of any two Reshetikhin–Turaev theories are equivalent 2-categories, by an equivalence
  that respects the categories that label the objects, the unit and the products.
* A computed case: with values in a commutative monoid, taken as a 2-category with only
  identities, the numbers of 1-manifolds add and the bounding circle has the number zero.
* In `Cat_ℂ` a 2-dimensional bordism goes to a right exact linear functor between the values at its
  ends, and a closed surface to a vector space. So every Reshetikhin–Turaev theory has a value at
  the bounding circle, with the object that the disc gives, and only one up to linear equivalence.
* Non-examples: there is no theory with values in a target without objects, and only vector spaces
  can be the value of a Reshetikhin–Turaev theory at every 1-manifold.
* Over every presentation of `Cat_ℂ` some Reshetikhin–Turaev theory has vector spaces, a modular
  fusion category, as value at the bounding circle, with the line as unit.
-/

noncomputable section

namespace FurtherNotions.OnceExtendedSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}

/-- Every strict map `F` from the bordisms to `K` is a theory, whose value at a bordism is its
image. -/
theorem value_ofNatTrans (F : framedBordLoop.{1} ⟶ K) (k : (Fin 2 → SimplexCategory)ᵒᵖ)
    (p : (((framedBordLoop.{1}).obj (1 : ℕ)).obj k) _⦋0⦌) :
    OnceExtendedTheory.value (symmMonoidalFun.ofNatTrans F) k p =
      ((F.app (1 : ℕ)).app k).app (op ⦋0⦌) p :=
  MonoidalFunSanity.evalAt_ofNatTrans F k p

/-- The tautological theory, with values in the framed bordisms themselves. -/
def tautological : OnceExtendedTheory framedBordLoop.{1} :=
  symmMonoidalFun.ofNatTrans (𝟙 _)

/-- The value of the tautological theory at a bordism is that bordism. -/
theorem value_tautological (k : (Fin 2 → SimplexCategory)ᵒᵖ)
    (p : (((framedBordLoop.{1}).obj (1 : ℕ)).obj k) _⦋0⦌) : tautological.value k p = p :=
  value_ofNatTrans _ k p

/-- Some theory has different values at the bounding and at the non-bounding circle. -/
theorem exists_value_circles_ne :
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (Z : OnceExtendedTheory K),
      Z.value (op (zeroIndex 2)) boundingCircleLoop ≠
        Z.value (op (zeroIndex 2)) nonBoundingCircleLoop :=
  ⟨_, tautological, fun h => FramedCircleSanity.boundingCircleLoop_ne_nonBoundingCircleLoop
    ((value_tautological _ _).symm.trans (h.trans (value_tautological _ _)))⟩

/-- The truncation of a fully extended theory is a theory, and that of the tautological one tells
the two framed circles apart. -/
theorem exists_truncation_value_circles_ne :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3)
      (T : (symmMonoidalFun framedBordThree.{1} A).Obj)
      (Z : OnceExtendedTheory (truncationTarget emptyBordBase T)), Z = truncation emptyBordBase T ∧
        Z.value (op (zeroIndex 2)) boundingCircleLoop ≠
          Z.value (op (zeroIndex 2)) nonBoundingCircleLoop :=
  ⟨_, symmMonoidalFun.ofNatTrans (𝟙 _), truncation emptyBordBase _, rfl, fun h =>
    TruncationSanity.evalObj_truncation_circles_ne.{1} (by
      rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
      exact h)⟩

/-- There is no theory with values in a target without objects. -/
theorem isEmpty_of_isEmpty_target [IsEmpty (K.obj (1 : ℕ)).Obj] : IsEmpty (OnceExtendedTheory K) :=
  MonoidalFunSanity.isEmpty_obj_of_isEmpty (boundingCircleLoop.{1})

section Functor

/-- A theory respects faces up to a path: the source and the target of its value at a bordism are
its values at the source and the target. -/
theorem π₀_mk_value_map (Z : OnceExtendedTheory K) {k k' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : k ⟶ k')
    (p : (((framedBordLoop.{1}).obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk (Z.value k' ((((framedBordLoop.{1}).obj (1 : ℕ)).map f).app (op ⦋0⦌) p)) =
      SSet.π₀.mk (((K.obj (1 : ℕ)).map f).app (op ⦋0⦌) (Z.value k p)) :=
  TheoryValues.π₀_mk_evalAt_map Z f p

/-- A theory carries equivalent closed 1-manifolds to equivalent objects. -/
theorem isEquivalentObj_value (hK : IsCompleteNFoldSegal (K.obj (1 : ℕ)))
    (Z : OnceExtendedTheory K) {x y : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj ((framedBordLoop.{1}).obj (1 : ℕ)) x y) :
    IsEquivalentObj (K.obj (1 : ℕ)) (Z.value (op (zeroIndex 2)) x)
      (Z.value (op (zeroIndex 2)) y) :=
  TheoryValues.isEquivalentObj_evalAt Z hK h

end Functor

section Monoidal

/-- The empty 1-manifold, the unit of disjoint union. -/
def emptyManifold : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj :=
  objMap ((framedBordLoop.{1}).map (SegalGamma.unitHom (1 : ℕ)))
    (((framedBordThree.{1}).obj (0 : ℕ)).idHom
      (gammaBase framedBordThree.{1} emptyBordBase (0 : ℕ)))

/-- The part `j` of a pair of closed 1-manifolds next to each other. -/
def part (j : Fin 2) (p : ((framedBordLoop.{1}).obj (2 : ℕ)).Obj) :
    ((framedBordLoop.{1}).obj (1 : ℕ)).Obj :=
  objMap ((framedBordLoop.{1}).map (SegalGamma.segalMorphism 2 j)) p

/-- The disjoint union of the two parts. -/
def union (p : ((framedBordLoop.{1}).obj (2 : ℕ)).Obj) : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj :=
  objMap ((framedBordLoop.{1}).map foldMorphism) p

/-- For a symmetric monoidal target the value at the empty 1-manifold is a unit. -/
theorem isUnitObj_value_empty (hK : IsSymmetricMonoidalComplete K) (Z : OnceExtendedTheory K) :
    IsUnitObj K (Z.value (op (zeroIndex 2)) emptyManifold) :=
  TheoryValues.isUnitObj_evalAt_unit Z hK _

/-- Some 1-manifold, the empty one, goes to the unit under every theory. -/
theorem exists_forall_isUnitObj_value :
    ∃ p : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj,
      ∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}, IsSymmetricMonoidalComplete K →
        ∀ Z : OnceExtendedTheory K, IsUnitObj K (Z.value (op (zeroIndex 2)) p) :=
  ⟨emptyManifold, isUnitObj_value_empty⟩

/-- For a symmetric monoidal target the value at a disjoint union is a product of the values. -/
theorem isTensorObj_value_union (hK : IsSymmetricMonoidalComplete K) (Z : OnceExtendedTheory K)
    (p : ((framedBordLoop.{1}).obj (2 : ℕ)).Obj) :
    IsTensorObj K (Z.value (op (zeroIndex 2)) (part 0 p)) (Z.value (op (zeroIndex 2)) (part 1 p))
      (Z.value (op (zeroIndex 2)) (union p)) :=
  have h (γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hK.2 (1 : ℕ)) _ _).2
      (MonoidalFunSanity.π₀_mk_coherentHom_evalAt_map γ (op (zeroIndex 2)) p Z).symm
  ⟨_, h _, h _, h _⟩

end Monoidal

section Numbers

variable {M : Type 1} [AddCommMonoid M]

/-- The element of a commutative monoid `M`, as a 2-category with only identities, that a theory
gives a closed 1-manifold. -/
def number (Z : OnceExtendedTheory ((gammaConst 2).obj (AddCommMonCat.of M)))
    (p : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj) : M :=
  gammaConst.toElement (Z.value (op (zeroIndex 2)) p)

/-- The value is that of the number, as an element of `M`. -/
theorem eq_number (Z : OnceExtendedTheory ((gammaConst 2).obj (AddCommMonCat.of M)))
    (p : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj) :
    Z.value (op (zeroIndex 2)) p = gammaConst.ofElement 2 _ (number Z p) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The empty 1-manifold has the number zero. -/
theorem number_empty (Z : OnceExtendedTheory ((gammaConst 2).obj (AddCommMonCat.of M))) :
    number Z emptyManifold = 0 :=
  (isUnitObj_gammaConst_iff _).1 (eq_number Z emptyManifold ▸
    isUnitObj_value_empty (isSymmetricMonoidalComplete_gammaConst 2 M) Z)

/-- Numbers of disjoint unions add. -/
theorem number_union (Z : OnceExtendedTheory ((gammaConst 2).obj (AddCommMonCat.of M)))
    (p : ((framedBordLoop.{1}).obj (2 : ℕ)).Obj) :
    number Z (union p) = number Z (part 0 p) + number Z (part 1 p) := by
  have h := isTensorObj_value_union (isSymmetricMonoidalComplete_gammaConst 2 M) Z p
  rw [eq_number, eq_number, eq_number] at h
  exact (isTensorObj_gammaConst_iff _ _ _).1 h

/-- The bounding circle has the number zero, since the disc joins it to the empty 1-manifold. -/
theorem number_boundingCircleLoop
    (Z : OnceExtendedTheory ((gammaConst 2).obj (AddCommMonCat.of M))) :
    number Z boundingCircleLoop = 0 := by
  have hK := isSymmetricMonoidalComplete_gammaConst.{1} 2 M
  have inj : ∀ {x y : M}, IsEquivalentObj (((gammaConst 2).obj (AddCommMonCat.of M)).obj (1 : ℕ))
      (gammaConst.ofElement 2 _ x) (gammaConst.ofElement 2 _ y) → x = y :=
    (isEquivalentObj_gammaConst_iff _ _).1
  have h : ∀ j, number Z ((((framedBordLoop.{1}).obj (1 : ℕ)).map
      (DiscLoopSanity.endOf j).op).app (op ⦋0⦌) boundingDiscLoop) =
      gammaConst.toElement (Z.value _ boundingDiscLoop) := fun j => by
    refine inj ?_
    rw [← eq_number]
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hK.2 (1 : ℕ)) _ _).2
      ((π₀_mk_value_map Z (DiscLoopSanity.endOf j).op boundingDiscLoop).trans
        (congrArg SSet.π₀.mk (funext fun i => ?_)))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have h' := isEquivalentObj_value (hK.2 (1 : ℕ)) Z DiscLoopSanity.source_boundingDiscLoop
  rw [eq_number, eq_number] at h'
  rw [← DiscLoopSanity.target_boundingDiscLoop, h 1, ← h 0, inj h']
  exact number_empty Z

end Numbers

section Target

open CobordismLurie StatementNotions

/-- The 2-category of the cells of a target that is `Cat_ℂ`. -/
abbrev Cells {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K) : Type 1 :=
  HomotopyBicategory (K.obj (1 : ℕ)) (isNFoldSegal_of_complete (P.monoidal.2 (1 : ℕ)))

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- Its objects are equivalent when they are isomorphic up to isomorphism of 1-morphisms. -/
theorem isEquivalentObj_iff_iso (x y : Cells P) : IsEquivalentObj (K.obj (1 : ℕ)) x.obj y.obj ↔
    Nonempty ((⟨x⟩ : HomotopyOneCategory (Cells P)) ≅ ⟨y⟩) :=
  ⟨fun h => HomotopyOneCategory.nonempty_iso_iff_equivalent.2
    (HomotopyBicategory.equivalent_of_isEquivalentObj h), fun ⟨i⟩ =>
    isEquivalentObj_of_hoCat_iso (P.monoidal.2 (1 : ℕ)) ((toHoCat (P.monoidal.2 (1 : ℕ))).mapIso i)⟩

/-- The products in the target are exactly the Deligne–Kelly products. -/
theorem isTensorObj_iff (x y z : (K.obj (1 : ℕ)).Obj) : IsTensorObj K x y z ↔
    ∃ A B E, Nonempty (CatCProduct A B E) ∧ IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) x ∧
      IsEquivalentObj (K.obj (1 : ℕ)) (P.obj B) y ∧
        IsEquivalentObj (K.obj (1 : ℕ)) (P.obj E) z := by
  have hK := P.monoidal
  constructor
  · intro h
    obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
    obtain ⟨B, hB⟩ := P.isCatC.obj_essSurj y
    obtain ⟨E, T, hE⟩ := CatCPresentationSanity.exists_isTensorObj_obj P A B
    exact ⟨A, B, E, T, hA, hB, (hE.of_isEquivalentObj (hK.2 _) hA hB
      (IsEquivalentObj.refl _ _)).isEquivalentObj hK.1 (hK.2 _) h⟩
  · rintro ⟨A, B, E, ⟨T⟩, hA, hB, hE⟩
    exact (CatCPresentationSanity.isTensorObj_obj P A B E T).1.of_isEquivalentObj (hK.2 _) hA hB hE

/-- A homomorphism between two targets preserves and reflects labels, units and products: `A` labels
`x` in the one when it labels the image of `x` in the other, and so on. -/
def RespectsProducts {K K' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {P : CatCPresentation K}
    {P' : CatCPresentation K'} (E : Pseudofunctor (Cells P) (Cells P')) : Prop :=
  (∀ A x, IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) x.obj ↔
    IsEquivalentObj (K'.obj (1 : ℕ)) (P'.obj A) (E.obj x).obj) ∧
  (∀ x, IsUnitObj K x.obj ↔ IsUnitObj K' (E.obj x).obj) ∧
  ∀ x y z, IsTensorObj K x.obj y.obj z.obj ↔
    IsTensorObj K' (E.obj x).obj (E.obj y).obj (E.obj z).obj

/-- **The target is determined up to equivalence**: between the 2-categories that are the targets of
two theories there is a biequivalence that respects labels, units and products. -/
theorem exists_isBiequivalence_target (Z Z' : ReshetikhinTuraevTheory) :
    ∃ E : Pseudofunctor (Cells Z.catC) (Cells Z'.catC), E.IsBiequivalence ∧ RespectsProducts E := by
  let P := Z.catC
  let P' := Z'.catC
  let Λ := Supplements.CatC.labelPseudofunctor P'
  obtain ⟨G, h, h'⟩ := (Supplements.CatC.isBiequivalence_labelPseudofunctor P).isEquivalence
  have hG : G.IsBiequivalence := Pseudofunctor.IsEquivalence.isBiequivalence ⟨_, h', h⟩
  have hΛ : Λ.IsBiequivalence := Supplements.CatC.isBiequivalence_labelPseudofunctor P'
  let E : Pseudofunctor (Cells P) (Cells P') := G.comp Λ
  obtain ⟨τ, τ', ⟨η⟩, ⟨ε⟩⟩ := h'
  have e (A : CatCObj) : Nonempty ((⟨E.obj ⟨P.obj A⟩⟩ : HomotopyOneCategory (Cells P')) ≅
      ⟨⟨P'.obj A⟩⟩) :=
    ((HomotopyOneCategory.nonempty_iso_iff_equivalent (a := A) (b := G.obj ⟨P.obj A⟩)).2
      ⟨τ.app A, τ'.app A,
        ⟨η.hom.as.app A, η.inv.as.app A, congrArg (fun m => m.as.app A) η.hom_inv_id,
          congrArg (fun m => m.as.app A) η.inv_hom_id⟩,
        ⟨ε.hom.as.app A, ε.inv.as.app A, congrArg (fun m => m.as.app A) ε.hom_inv_id,
          congrArg (fun m => m.as.app A) ε.inv_hom_id⟩⟩).map fun i =>
      (HomotopyOneCategory.map Λ).mapIso i.symm
  have hE : E.IsBiequivalence := by
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · obtain ⟨A, ⟨i⟩⟩ := hΛ.1 c
      obtain ⟨f, g, ⟨u⟩, ⟨v⟩⟩ := HomotopyOneCategory.nonempty_iso_iff_equivalent.1
        ⟨(e A).some ≪≫ HomotopyOneCategory.isoOfEquivalence i⟩
      exact ⟨_, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v⟩⟩
    · have := hG.2 a b
      have := hΛ.2 (G.obj a) (G.obj b)
      exact inferInstanceAs (G.mapFunctor a b ⋙ Λ.mapFunctor (G.obj a) (G.obj b)).IsEquivalence
  have := HomotopyOneCategory.isEquivalence_map E hE
  have hA (A : CatCObj) (x : Cells P) : IsEquivalentObj (Z.target.obj (1 : ℕ)) (P.obj A) x.obj ↔
      IsEquivalentObj (Z'.target.obj (1 : ℕ)) (P'.obj A) (E.obj x).obj :=
    (isEquivalentObj_iff_iso P ⟨P.obj A⟩ x).trans (Iff.trans
      ⟨fun ⟨i⟩ => ⟨(e A).some.symm ≪≫ (HomotopyOneCategory.map E).mapIso i⟩,
        fun ⟨i⟩ => ⟨(HomotopyOneCategory.map E).preimageIso ((e A).some ≪≫ i)⟩⟩
      (isEquivalentObj_iff_iso P' ⟨P'.obj A⟩ (E.obj x)).symm)
  refine ⟨E, hE, hA, fun x => ?_, fun x y z => ?_⟩
  · rw [P.isCatC.product.2.1.iff_isEquivalentObj P.monoidal.1 (P.monoidal.2 _),
      P'.isCatC.product.2.1.iff_isEquivalentObj P'.monoidal.1 (P'.monoidal.2 _)]
    exact hA _ _
  · simp only [isTensorObj_iff P, isTensorObj_iff P', hA]

end Target

section CatC

variable (Z : ReshetikhinTuraevTheory)

/-- The category `A` is the value of the theory at the closed 1-manifold `p`. -/
def IsValue (p : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj) (A : CatCObj) : Prop :=
  IsEquivalentObj (Z.target.obj (1 : ℕ)) (Z.catC.obj A) (Z.functor.value (op (zeroIndex 2)) p)

/-- The empty 1-manifold goes to the category of vector spaces. -/
theorem isValue_empty : IsValue Z emptyManifold catCVect :=
  have hK := Z.catC.monoidal
  IsUnitObj.isEquivalentObj ⟨fun m => (hK.2 m).1, hK.1.2⟩ (hK.2 _) Z.catC.isCatC.product.2.1
    (isUnitObj_value_empty hK Z.functor)

/-- A disjoint union goes to the Deligne–Kelly product of the values. -/
theorem isValue_union (p : ((framedBordLoop.{1}).obj (2 : ℕ)).Obj) {A B E : CatCObj}
    (T : CatCProduct A B E) (hA : IsValue Z (part 0 p) A) (hB : IsValue Z (part 1 p) B) :
    IsValue Z (union p) E :=
  have hK := Z.catC.monoidal
  IsTensorObj.isEquivalentObj ⟨fun m => (hK.2 m).1, hK.1.2⟩ (hK.2 _)
    (IsTensorObj.of_isEquivalentObj (hK.2 _)
      (CatCPresentationSanity.isTensorObj_obj Z.catC A B E T).1 hA hB (IsEquivalentObj.refl _ _))
    (isTensorObj_value_union hK Z.functor p)

/-- Only vector spaces can be the value of one theory at every closed 1-manifold. -/
theorem nonempty_equivalence_of_forall_value {A : CatCObj} (h : ∀ p, IsValue Z p A) :
    Nonempty (Bicategory.Equivalence catCVect A) :=
  Z.catC.isCatC.obj_equiv_iff.1 (isEquivalentObj_trans_of_isCompleteNFoldSegal
    (Z.catC.monoidal.2 _) (isValue_empty Z) (isEquivalentObj_symm (h _)))

/-- The source and the target of a 2-dimensional bordism. -/
def endAt (w : (((framedBordLoop.{1}).obj (1 : ℕ)).obj (op loopArrowLevel)) _⦋0⦌) (j : Fin 2) :
    ((framedBordLoop.{1}).obj (1 : ℕ)).Obj :=
  (((framedBordLoop.{1}).obj (1 : ℕ)).map (DiscLoopSanity.endOf j).op).app (op ⦋0⦌) w

/-- The right exact linear functor `f` is the value of the theory at the 2-dimensional bordism
`w`. -/
def IsFunctorValue (w : (((framedBordLoop.{1}).obj (1 : ℕ)).obj (op loopArrowLevel)) _⦋0⦌)
    {A B : CatCObj} (f : A ⟶ B) : Prop :=
  IsEquivalentObj ((Z.target.obj (1 : ℕ)).curry _⦋1⦌)
    (objMap (homSpaceArrow _ (Z.catC.obj A) (Z.catC.obj B)) (Z.catC.one f))
    (Z.functor.value (op loopArrowLevel) w)

/-- A 2-dimensional bordism `w` goes to a right exact linear functor between the categories that
are the values at its source and at its target. -/
theorem exists_functor_value
    (w : (((framedBordLoop.{1}).obj (1 : ℕ)).obj (op loopArrowLevel)) _⦋0⦌) {A B : CatCObj}
    (hA : IsValue Z (endAt w 0) A) (hB : IsValue Z (endAt w 1) B) :
    ∃ f : A ⟶ B, IsFunctorValue Z w f :=
  TheoryValues.exists_functor Z.functor Z.catC w hA hB

/-- A 1-morphism from vector spaces to vector spaces is the tensor product with its value at the
line. -/
theorem nonempty_iso_tensorRight (f : catCVect ⟶ catCVect) : Nonempty (f.functor ≅
    tensorRight (C := FGModuleCat.{0} ℂ) (f.functor.obj (FGModuleCat.of ℂ ℂ))) := by
  let F : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ := f.functor
  have : F.Additive := f.additive
  have : F.Linear ℂ := f.linear
  exact ⟨(NatIso.ofComponents (fun m => (wattsEquiv F m).toFGModuleCatIso) fun g =>
    FGModuleCat.hom_ext (LinearMap.ext fun t => (wattsMap_naturality F g t).symm)).symm⟩

/-- **A closed surface goes to a vector space**, exactly one up to isomorphism: a 2-dimensional
bordism `w` with empty source and target goes to the tensor product with it. -/
theorem exists_vectorSpace_value
    (w : (((framedBordLoop.{1}).obj (1 : ℕ)).obj (op loopArrowLevel)) _⦋0⦌)
    (hw : ∀ j, IsEquivalentObj ((framedBordLoop.{1}).obj (1 : ℕ)) emptyManifold (endAt w j)) :
    ∃ V : FGModuleCat.{0} ℂ, ∀ V' : FGModuleCat.{0} ℂ, Nonempty (V ≅ V') ↔
      ∃ f : catCVect ⟶ catCVect, Nonempty (f.functor ≅ tensorRight (C := FGModuleCat.{0} ℂ) V') ∧
        IsFunctorValue Z w f := by
  let P := Z.catC
  have hK := P.monoidal.2 (1 : ℕ)
  have hc := isCompleteNFoldSegal_arrows hK
  have e := fun j => isEquivalentObj_trans_of_isCompleteNFoldSegal hK
    (isValue_empty Z) (isEquivalentObj_value hK Z.functor (hw j))
  obtain ⟨f, hf⟩ := exists_functor_value Z w (e 0) (e 1)
  refine ⟨f.functor.obj (FGModuleCat.of ℂ ℂ), fun V' => ⟨fun ⟨i⟩ => ?_, ?_⟩⟩
  · obtain ⟨j⟩ := nonempty_iso_tensorRight f
    exact ⟨f, ⟨j ≪≫ (tensoringRight (FGModuleCat.{0} ℂ)).mapIso i⟩, hf⟩
  · rintro ⟨f', ⟨i⟩, hf'⟩
    obtain ⟨u, v, huv⟩ := ArrowConjugate.exists_iso_of_π₀_eq hK (P.one f) (P.one f')
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hf).trans
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hf').symm)
    obtain ⟨U, hU⟩ := CatCPresentationSanity.exists_equivalence_of_iso P u
    obtain ⟨V, hV⟩ := CatCPresentationSanity.exists_equivalence_of_iso P v
    obtain ⟨c⟩ := P.isCatC.one_equiv_iff.1 (CatCPresentationSanity.isEquivalentObj_of_homMk_eq hK
      (show hoCat.homMk (P.one f') = hoCat.homMk (P.one (U.hom ≫ f ≫ V.hom)) by
        rw [CatCPresentationSanity.homMk_one_comp, CatCPresentationSanity.homMk_one_comp, hU, hV]
        exact huv))
    obtain ⟨l⟩ := CircleTheorySanity.nonempty_iso_line U
    obtain ⟨l'⟩ := CircleTheorySanity.nonempty_iso_line V
    obtain ⟨t⟩ := nonempty_iso_tensorRight V.hom
    exact ⟨(ρ_ (show FGModuleCat.{0} ℂ from f.functor.obj (FGModuleCat.of ℂ ℂ))).symm ≪≫
      ((tensorLeft (C := FGModuleCat.{0} ℂ) _).mapIso l').symm ≪≫ (t.app _).symm ≪≫
      (V.hom.functor.mapIso (f.functor.mapIso l)).symm ≪≫
      ((CircleTheorySanity.functorIso c).app _).symm ≪≫ i.app (FGModuleCat.of ℂ ℂ) ≪≫ λ_ V'⟩

/-- Every Reshetikhin–Turaev theory has a value at the bounding circle, with the object that the
disc gives, and only one: any two are linearly equivalent, by an equivalence that keeps the
object. -/
theorem exists_isPointedCircleValue :
    ∃ (A : CatCObj) (a : A), Z.catC.IsPointedCircleValue Z.functor A a ∧
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] (b : B),
        Z.catC.IsPointedCircleValue Z.functor B b → ∃ (H : A ⥤ B) (_ : H.Additive),
          H.Linear ℂ ∧ H.IsEquivalence ∧ Nonempty (H.obj a ≅ b) :=
  CircleTheorySanity.exists_isPointedCircleValue Z.catC Z.functor

/-- The target of a Reshetikhin–Turaev theory has an object with inequivalent endomorphisms: the
category of vector spaces, with the identity and the zero functor. -/
theorem exists_not_isEquivalentObj : ∃ (x : (Z.target.obj (1 : ℕ)).Obj)
    (f g : ((Z.target.obj (1 : ℕ)).homSpace x x).Obj), ¬ IsEquivalentObj _ f g := by
  by_contra! h
  exact (CatCPresentationSanity.isEmpty_of_forall_isEquivalentObj h).false Z.catC

end CatC

section Theories

/-- Over every presentation of `Cat_ℂ` some Reshetikhin–Turaev theory has vector spaces with the
line as value at the bounding circle, and these are a modular fusion category. -/
theorem exists_isPointedCircleValue_vect (P : CatCPresentation K) :
    ∃ Z : ReshetikhinTuraevTheory, Z.target = K ∧
      Z.catC.IsPointedCircleValue Z.functor (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) ∧
        TensorCat.IsNondegenerate ℂ (FGModuleCat.{0} ℂ) :=
  let ⟨Z, hZ, _⟩ := CircleTheorySanity.exists_isPointedCircleValue_vect P
  ⟨⟨_, P, Z⟩, rfl, hZ, NondegenerateSanity.isNondegenerate_fgModuleCat ℂ⟩

/-- There is no theory with values in a target without objects, whereas every presentation of
`Cat_ℂ` is the target of a Reshetikhin–Turaev theory. -/
theorem isEmpty_and_exists_target_eq :
    (∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} [IsEmpty (K.obj (1 : ℕ)).Obj],
      IsEmpty (OnceExtendedTheory K)) ∧
    ∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}, CatCPresentation K →
      ∃ Z : ReshetikhinTuraevTheory, Z.target = K :=
  ⟨isEmpty_of_isEmpty_target, fun P => (exists_isPointedCircleValue_vect P).imp fun _ h => h.1⟩

/-- The framing is a part of a bordism: some theory has different values at the bounding and at the
non-bounding circle. Over every presentation of `Cat_ℂ` some Reshetikhin–Turaev theory has one value
at both. -/
theorem exists_value_circles_ne_and_eq :
    (∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (Z : OnceExtendedTheory K),
      Z.value (op (zeroIndex 2)) boundingCircleLoop ≠
        Z.value (op (zeroIndex 2)) nonBoundingCircleLoop) ∧
    ∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}, CatCPresentation K →
      ∃ Z : ReshetikhinTuraevTheory, Z.target = K ∧
        Z.functor.value (op (zeroIndex 2)) boundingCircleLoop =
          Z.functor.value (op (zeroIndex 2)) nonBoundingCircleLoop := by
  refine ⟨exists_value_circles_ne, fun {K} P => ?_⟩
  obtain ⟨-, e, -⟩ := P.isCatC.product.2.1
  exact ⟨⟨K, P, symmMonoidalFun.ofNatTrans (unitTrans _ e)⟩, rfl,
    (value_ofNatTrans _ _ _).trans ((const_app_vertex _ _).trans
      ((value_ofNatTrans _ _ _).trans (const_app_vertex _ _)).symm)⟩

/-- One closed 1-manifold, the empty one, goes to the unit under every theory, so to the category of
vector spaces under every Reshetikhin–Turaev theory. -/
theorem exists_forall_isUnitObj_value_and_vect :
    ∃ p : ((framedBordLoop.{1}).obj (1 : ℕ)).Obj,
      (∀ {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}, IsSymmetricMonoidalComplete K →
        ∀ Z : OnceExtendedTheory K, IsUnitObj K (Z.value (op (zeroIndex 2)) p)) ∧
      ∀ Z : ReshetikhinTuraevTheory, IsEquivalentObj (Z.target.obj (1 : ℕ)) (Z.catC.obj catCVect)
        (Z.functor.value (op (zeroIndex 2)) p) :=
  ⟨emptyManifold, isUnitObj_value_empty, isValue_empty⟩

end Theories

end FurtherNotions.OnceExtendedSanity

end
