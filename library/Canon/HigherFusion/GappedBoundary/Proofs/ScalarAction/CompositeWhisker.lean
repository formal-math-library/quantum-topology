/-
Whiskering endomorphisms by the second factor of a composite of bimodule categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.RegularEnd
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PairComparison

/-!
# Whiskering by the second factor of a composite

Let `N` be a composite of `M₁` and `M`. In a presentation the endomorphisms of `M₁` act on `N` by
whiskering at a witness of the composite, moved to the images of the three. This functor is
monoidal in the homotopy bicategories, keeps products with endomorphisms of the unit, and takes
`f`, among the 2-morphisms with free ends, to the class of the transformation induced by `f`.

* `HigherFusion.exists_compositeWhisker`: the functor.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open MonoidalCategory
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)
open FusionFieldTheory.Dualizable
open CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅

section Pairs

variable {W : Type u₁} [Category.{v₁} W] {L₁ : Type u₂} [Category.{v₂} L₁] {L₂ : Type u₃}
  [Category.{v₃} L₂] {L₃ : Type u₄} [Category.{v₄} L₃] (π₁ : W ⥤ L₁) (π₂ : W ⥤ L₂)
  (π₃ : W ⥤ L₃) [(π₁.prod' π₂).IsEquivalence] (b : L₂)

/-- Composition with a fixed second member, where pairs are witnesses. -/
def pairWhisker : L₁ ⥤ L₃ :=
  ((𝟭 L₁).prod' ((Functor.const L₁).obj b) ⋙ (π₁.prod' π₂).inv) ⋙ π₃

variable {W' : Type u₅} [Category.{v₅} W'] {V₁ : Type u₂} [Category.{v₂} V₁] {V₂ : Type u₃}
  [Category.{v₃} V₂] {V₃ : Type u₄} [Category.{v₄} V₃] (p₁ : W' ⥤ V₁) (p₂ : W' ⥤ V₂)
  (p₃ : W' ⥤ V₃) [(p₁.prod' p₂).IsEquivalence] (U : W ⥤ W') (U₁ : L₁ ⥤ V₁) (U₂ : L₂ ⥤ V₂)
  (U₃ : L₃ ⥤ V₃)

/-- Squares compare composition at a fixed second member with composition of pairs. -/
theorem nonempty_iso_pairWhisker (h₁ : π₁ ⋙ U₁ = U ⋙ p₁) (h₂ : π₂ ⋙ U₂ = U ⋙ p₂)
    (h₃ : π₃ ⋙ U₃ = U ⋙ p₃) :
    Nonempty (pairWhisker π₁ π₂ π₃ b ⋙ U₃ ≅
      U₁.prod' ((Functor.const L₁).obj (U₂.obj b)) ⋙ (p₁.prod' p₂).inv ⋙ p₃) :=
  (nonempty_iso_of_squares π₁ π₂ π₃ p₁ p₂ p₃ U U₁ U₂ U₃ h₁ h₂ h₃).map fun i =>
    Functor.isoWhiskerRight (Functor.associator _ _ _) U₃ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact Prod.ext rfl (U₂.map_id b) :
      ((𝟭 L₁).prod' ((Functor.const L₁).obj b)) ⋙ U₁.prod U₂ ≅
        U₁.prod' ((Functor.const L₁).obj (U₂.obj b))) _

end Pairs

/-- Transported composition at a fixed second member, with free ends. -/
theorem nonempty_iso_of_transported {L₁ L₁' : Type u₁} [Category.{v₁} L₁] [Category.{v₁} L₁']
    {L₃ L₃' : Type u₂} [Category.{v₂} L₃] [Category.{v₂} L₃'] {V₁ : Type u₃} [Category.{v₃} V₁]
    {V₂ : Type u₄} [Category.{v₄} V₂] {V₃ : Type u₅} [Category.{v₅} V₃] {Θ₁ : L₁ ⥤ L₁'}
    {K : L₁' ⥤ L₃'} {Θ₃ : L₃' ⥤ L₃} {U₁ : L₁ ⥤ V₁} {U₁' : L₁' ⥤ V₁} {U₃ : L₃ ⥤ V₃}
    {U₃' : L₃' ⥤ V₃} {S : V₁ × V₂ ⥤ V₃} {u u' : V₂} (v₁ : Θ₁ ⋙ U₁' ≅ U₁) (v₂ : u' ≅ u)
    (v₃ : Θ₃ ⋙ U₃ ≅ U₃') (κ : K ⋙ U₃' ≅ U₁'.prod' ((Functor.const L₁').obj u') ⋙ S) (x : L₁)
    {q : V₃} (ω : S.obj (U₁.obj x, u) ≅ q) :
    Nonempty (U₃.obj (((Θ₁ ⋙ K) ⋙ Θ₃).obj x) ≅ q) :=
  ⟨v₃.app _ ≪≫ κ.app (Θ₁.obj x) ≪≫ S.mapIso (Iso.prod (v₁.app x) v₂) ≪≫ ω⟩

/-- Composition with a fixed second member keeps products, given the statement on witnesses. -/
theorem IsUnitMultiple.pairWhisker {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete A) {W : Type u₁} [Category.{v₁} W] {K : Type u₂}
    [Category.{v₂} K] {x y x' y' : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj} {h h' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (E₁ : W ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')) (E₂ : W ⥤ K)
    [(E₁.prod' E₂).IsEquivalence]
    (H : W ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x' y').homSpace h h')) (b : K)
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (hH : ∀ {p q : W} (w w' : p ⟶ q), E₂.map w = E₂.map w' →
      IsUnitMultiple φ (E₁.map w) (E₁.map w') → IsUnitMultiple φ (H.map w) (H.map w'))
    {g g'} {η θ : g ⟶ g'} (hη : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((HigherFusion.pairWhisker E₁ E₂ H b).map η)
      ((HigherFusion.pairWhisker E₁ E₂ H b).map θ) :=
  IsUnitMultiple.of_pair hC E₁ E₂ H hH hη (𝟙 b)

section Witness

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y z : (A.obj (1 : ℕ)).Obj}
  (T : ((A.obj (1 : ℕ)).compSpace x y z).Obj)

/-- A map of 2-fold spaces on 2-morphisms with free ends. -/
abbrev freeSide {Y Y' : NUpleSimplicialSpace.{0} 2} (F : Y ⟶ Y') :
    hoCat (Y.curry _⦋1⦌) ⥤ hoCat (Y'.curry _⦋1⦌) :=
  hoCat.map ((curryMap F).app (op ⦋1⦌))

/-- A 2-morphism as one with free ends. -/
abbrev freeArrow {Y : NUpleSimplicialSpace.{0} 2} (u : Y.Obj) :
    hoCat (Y.homSpace u u) ⥤ hoCat (Y.curry _⦋1⦌) :=
  hoCat.map (homSpaceArrow Y u u)

/-- The square of a map on 2-morphisms and on 2-morphisms with free ends. -/
theorem hoCat_map_arrow {Y Y' : NUpleSimplicialSpace.{0} 2} (F : Y ⟶ Y') (u : Y.Obj) :
    hoCat.map (homSpaceMapOfEq F (rfl : objMap (m := 2) F u = _) (rfl : objMap (m := 2) F u = _)) ⋙
        freeArrow (objMap (m := 2) F u) =
      freeArrow u ⋙ freeSide F := by
  rw [← hoCat.map_comp, ← hoCat.map_comp, homSpaceMapOfEq_comp_homSpaceArrow]

omit T in
/-- A map of 2-fold spaces lifts monoidally. -/
theorem liftsMonoidally_map {Y Y' : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    (hY' : IsCompleteNFoldSegal Y') (F : Y ⟶ Y') {u : Y.Obj} {u' : Y'.Obj}
    (h : objMap F u = u') :
    LiftsMonoidally hY hY' (hoCat.map (homSpaceMapOfEq F h h)) :=
  liftsMonoidally_pushArrow hY' F h

/-- The first sides of the endomorphisms of a witness. -/
abbrev witnessEndFirst :=
  hoCat.map (homSpaceMapOfEq ((A.obj (1 : ℕ)).compFirst x y z)
    (rfl : objMap (m := 2) _ T = _) (rfl : objMap (m := 2) _ T = _))

/-- The second sides of the endomorphisms of a witness. -/
abbrev witnessEndSecond :=
  hoCat.map (homSpaceMapOfEq ((A.obj (1 : ℕ)).compSecond x y z)
    (rfl : objMap (m := 2) _ T = _) (rfl : objMap (m := 2) _ T = _))

/-- The composites of the endomorphisms of a witness. -/
abbrev witnessEndComposite :=
  hoCat.map (homSpaceMapOfEq ((A.obj (1 : ℕ)).compComposite x y z)
    (rfl : objMap (m := 2) _ T = _) (rfl : objMap (m := 2) _ T = _))

variable (hC : IsSymmetricMonoidalComplete A)

include hC in
/-- Endomorphisms of a witness are pairs of endomorphisms of its sides. -/
theorem isEquivalence_witnessEnds :
    ((witnessEndFirst T).prod' (witnessEndSecond T)).IsEquivalence := by
  have h := FusionFieldTheory.Colour.isEquivalence_witnessHomPair (hC.2 (1 : ℕ)) x y z T T
  simp only [FusionFieldTheory.Colour.witnessHomPair, ← homSpaceMapOfEq_rfl] at h
  exact h

variable (b : hoCat (((A.obj (1 : ℕ)).homSpace y z).homSpace
  (objMap (m := 2) ((A.obj (1 : ℕ)).compSecond x y z) T)
  (objMap (m := 2) ((A.obj (1 : ℕ)).compSecond x y z) T)))

/-- Composition at a witness with an endomorphism of its second side. -/
abbrev witnessWhisker :
    hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace
        (objMap (m := 2) ((A.obj (1 : ℕ)).compFirst x y z) T)
        (objMap (m := 2) ((A.obj (1 : ℕ)).compFirst x y z) T)) ⥤
      hoCat (((A.obj (1 : ℕ)).homSpace x z).homSpace
        (objMap (m := 2) ((A.obj (1 : ℕ)).compComposite x y z) T)
        (objMap (m := 2) ((A.obj (1 : ℕ)).compComposite x y z) T)) :=
  haveI := isEquivalence_witnessEnds T hC
  pairWhisker (witnessEndFirst T) (witnessEndSecond T) (witnessEndComposite T) b

/-- Composition with a unit at a witness lifts monoidally. -/
theorem liftsMonoidally_witnessWhisker (hxy : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x y))
    (hyz : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace y z))
    (hxz : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x z))
    (β : (realizeAt hyz _).obj b ≅ 𝟙_ _) : LiftsMonoidally hxy hxz (witnessWhisker T hC b) := by
  have := isEquivalence_witnessEnds T hC
  have hT := BraidedDualizability.Reading.isCompleteNFoldSegal_compSpace
    (hC.2 (1 : ℕ)) x y z
  exact (LiftsMonoidally.insertUnit
    (liftsMonoidally_map hT hxy ((A.obj (1 : ℕ)).compFirst x y z) (u := T) rfl)
    (liftsMonoidally_map hT hyz ((A.obj (1 : ℕ)).compSecond x y z) (u := T) rfl) b β).comp
      (liftsMonoidally_map hT hxz ((A.obj (1 : ℕ)).compComposite x y z) (u := T) rfl)

omit b in
include hC in
/-- Horizontal composition at a witness takes products in the first side to products. -/
theorem isUnitMultiple_witnessEndComposite
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {p q : hoCat (((A.obj (1 : ℕ)).compSpace x y z).homSpace T T)} (w w' : p ⟶ q)
    (h₂ : (witnessEndSecond T).map w = (witnessEndSecond T).map w')
    (h₁ : IsUnitMultiple φ ((witnessEndFirst T).map w) ((witnessEndFirst T).map w')) :
    IsUnitMultiple φ ((witnessEndComposite T).map w) ((witnessEndComposite T).map w') :=
  (isUnitMultiple_horizontal hC rfl rfl rfl rfl rfl rfl w w' φ).1 h₂ h₁

/-- Composition at a witness keeps products. -/
theorem isUnitMultiple_witnessWhisker
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {g g'}
    {η θ : g ⟶ g'} (h : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((witnessWhisker T hC b).map η) ((witnessWhisker T hC b).map θ) := by
  have := isEquivalence_witnessEnds T hC
  exact IsUnitMultiple.pairWhisker hC (witnessEndFirst T) (witnessEndSecond T)
    (witnessEndComposite T) b
    (isUnitMultiple_witnessEndComposite T hC) h

/-- With free ends, composition at a witness is composition of pairs with free ends. -/
theorem nonempty_iso_witnessWhisker_free :
    haveI := isEquivalence_freePair (hC.2 (1 : ℕ)) x y z
    Nonempty (witnessWhisker T hC b ⋙ freeArrow _ ≅
      (freeArrow _).prod' ((Functor.const _).obj
          ((freeArrow _).obj b)) ⋙
        ((freeSide ((A.obj (1 : ℕ)).compFirst x y z)).prod'
          (freeSide ((A.obj (1 : ℕ)).compSecond x y z))).inv ⋙
            freeSide ((A.obj (1 : ℕ)).compComposite x y z)) := by
  have := isEquivalence_witnessEnds T hC
  have := isEquivalence_freePair (hC.2 (1 : ℕ)) x y z
  exact nonempty_iso_pairWhisker (witnessEndFirst T) (witnessEndSecond T) (witnessEndComposite T)
    b (freeSide ((A.obj (1 : ℕ)).compFirst x y z))
    (freeSide ((A.obj (1 : ℕ)).compSecond x y z))
    (freeSide ((A.obj (1 : ℕ)).compComposite x y z))
    (freeArrow T) _ _ _
    (hoCat_map_arrow ((A.obj (1 : ℕ)).compFirst x y z) T)
    (hoCat_map_arrow ((A.obj (1 : ℕ)).compSecond x y z) T)
    (hoCat_map_arrow ((A.obj (1 : ℕ)).compComposite x y z) T)

end Witness

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {B C D : FinTensorCat.{0, 0, 1} ℂ}

/-- The image of an identity is the unit of the endomorphisms. -/
theorem nonempty_realizeAt_threeFunctor_id (M : FinBimodCat ℂ B C) :
    Nonempty ((realizeAt (FusionFieldTheory.isCompleteNFoldSegal_oneHom P B C) (P.one M)).obj
      ((threeFunctor P M M).obj (𝟙 M)) ≅ 𝟙_ _) :=
  ⟨((twoTransfer P fun _ : Unit => M).idIso ()).symm.mop⟩

variable {M₁ : FinBimodCat ℂ B C} {M : FinBimodCat ℂ C D} {N : FinBimodCat ℂ B D}

/-- A transformation induced on a composite, as the value of a diagram with one object. -/
theorem isInducedDiagram_const (c : FinBimodCat.Composite M₁ M N) {f : M₁ ⟶ M₁} {g : M ⟶ M}
    {F : N ⟶ N} (h : c.IsInduced c f g F) :
    SubThreeCat.IsInducedDiagram c c ((Functor.const (Discrete PUnit.{2})).obj f)
      ((Functor.const _).obj g) ((Functor.const _).obj F) := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun _ => e, fun s => ⟨he, he, fun m n => ?_⟩⟩
  change 𝟙 _ ≫ (e m n).hom =
    (e m n).hom ≫ (c.functor.functor.map (𝟙 _)).app _ ≫ (c.functor.functor.obj _).map (𝟙 _)
  simp

/-- **Whiskering by the second factor.** -/
theorem exists_compositeWhisker (c : FinBimodCat.Composite M₁ M N) :
    ∃ H : hoCat (twoHom (A.obj (1 : ℕ)) (P.one M₁) (P.one M₁)) ⥤
        hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)),
      LiftsMonoidally (FusionFieldTheory.isCompleteNFoldSegal_oneHom P B C)
          (FusionFieldTheory.isCompleteNFoldSegal_oneHom P B D) H ∧
        (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ)) ∧
        ∀ (f : M₁ ⟶ M₁) (F : N ⟶ N), c.IsInduced c f (𝟙 M) F →
          IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (P.obj B) (P.obj D)).curry _⦋1⦌)
            (objMap (homSpaceArrow _ (P.one N) (P.one N))
              (H.obj ((threeFunctor P M₁ M₁).obj f)).as)
            (objMap (homSpaceArrow _ (P.one N) (P.one N))
              ((threeFunctor P N N).obj F).as) := by
  obtain ⟨T, e₁, e₂, e₃⟩ := exists_witness_one P c
  have hh := fun u v => isCompleteNFoldSegal_homSpace P.complete u v
  obtain ⟨Θ₁, -, l₁, ⟨v₁⟩, hm₁, -⟩ := exists_freeTransport_lifts P.monoidal (hh _ _) e₁
  obtain ⟨Θ₂, -, l₂, ⟨v₂⟩, -, -⟩ := exists_freeTransport_lifts P.monoidal (hh _ _) e₂
  obtain ⟨Θ₃, -, l₃, ⟨v₃⟩, hm₃, -⟩ := exists_freeTransport_lifts P.monoidal (hh _ _) e₃.symm
  let b := Θ₂.obj ((threeFunctor P M M).obj (𝟙 M))
  obtain ⟨β⟩ := LiftsMonoidally.nonempty_iso_unit l₂ (nonempty_realizeAt_threeFunctor_id P M)
  refine ⟨(Θ₁ ⋙ witnessWhisker T P.monoidal b) ⋙ Θ₃,
    (l₁.comp (liftsMonoidally_witnessWhisker T P.monoidal b (hh _ _) (hh _ _) (hh _ _) β)).comp l₃,
    fun {a} φ {g g'} η θ h => ?_, fun f F hF => ?_⟩
  · simp only [Functor.comp_map]
    exact hm₃ φ _ _ (isUnitMultiple_witnessWhisker T P.monoidal b (hm₁ φ _ _ h))
  obtain ⟨ω⟩ := nonempty_iso_freeComposite P c (isInducedDiagram_const c hF)
  obtain ⟨κ⟩ := nonempty_iso_witnessWhisker_free T P.monoidal b
  have := isEquivalence_freePair P.complete (P.obj B) (P.obj C) (P.obj D)
  refine isEquivalentObj_of_hoCat_iso
    (FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj (hh _ _) ⦋1⦌) ?_
  exact (nonempty_iso_of_transported v₁ (v₂.app ((threeFunctor P M M).obj (𝟙 M))) v₃ κ
    ((threeFunctor P M₁ M₁).obj f) (ω.app ⟨PUnit.unit⟩)).some

end HigherFusion

end
