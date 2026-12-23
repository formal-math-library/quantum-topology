/-
The composite of symmetric monoidal homomorphism data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.MapPair
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cubes
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# The composite of symmetric monoidal homomorphism data

The composite of homomorphism data `G : B → C` and `W : C → D` has the comparisons `χ_W` and
`ι_W` followed by the images under `W` of those of `G`, and the cells `ω`, `γ`, `δ`, `u` pasted
from those of `W`, the images of those of `G` and naturality squares of `χ_W`. Each of these
pastings taken among squares and pairs of 2-cells is compatible, which says that the pasted cells
are modifications.

## Main definitions

* `Canon.SymmetricMonoidalHomomorphismData.comp`: the composite.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon.SymmetricMonoidalHomomorphismData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData ArrowPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The unit square of a composite is pasted from those of the factors. -/
theorem unitorSquare_comp (F : B ⥤ᵖ C) (K : C ⥤ᵖ D) {x : D} {p : C} {a : B} (v : x ⟶ K.obj p)
    (w : p ⟶ F.obj a) :
    unitorSquare (F.comp K) (v ≫ K.map w) =
      BicatSquare.paste (unitorSquare K v)
        (BicatSquare.mapPseudofunctor K (unitorSquare F w)) := by
  ext
  change (λ_ _).hom ≫ (ρ_ _).inv ≫ (v ≫ K.map w) ◁ ((K.mapId (F.obj a)).inv ≫
    K.map₂ (F.mapId a).inv) = _
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Functor.mapIso_hom]
  simp [BicatSquare.map₂_rightUnitor_inv]

/-- A pseudofunctor respects naturality of squares. -/
theorem isNatural_mapPseudofunctor (K : C ⥤ᵖ D) {a a' b b' : C} {u : a ⟶ b} {v : a' ⟶ b'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {s : BicatSquare u v f g} {t : BicatSquare u v f₁ g₁}
    {p : f ⟶ f₁} {q : g ⟶ g₁} (h : BicatSquare.IsNatural s t p q) :
    BicatSquare.IsNatural (BicatSquare.mapPseudofunctor K s) (BicatSquare.mapPseudofunctor K t)
      (K.map₂ p) (K.map₂ q) := by
  simp only [BicatSquare.IsNatural, BicatSquare.mapPseudofunctor_hom] at h ⊢
  have h' := congrArg K.map₂ h
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc] at h'
  rw [← cancel_epi (K.mapComp f v).hom, ← cancel_mono (K.mapComp u g₁).inv]
  simpa using h'

/-- Undoing a change of the sides on the right. -/
theorem changeSides_trans_eq {a a' b b' : D} {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} (A : f ≅ f₁) (B : g ≅ g₁) (A' : f₁ ≅ f) (B' : g₁ ≅ g)
    (s : BicatSquare u v f g) (hA : A = A'.symm) (hB : B = B'.symm) :
    BicatSquare.changeSides A B s ≪≫ whiskerLeftIso u B' = whiskerRightIso A' v ≪≫ s := by
  subst hA hB
  ext
  simp

/-- Undoing a change of the sides on the left. -/
theorem trans_changeSides_eq {a a' b b' : D} {u : a ⟶ b} {v : a' ⟶ b'} {f f₁ : a ⟶ a'}
    {g g₁ : b ⟶ b'} (A A' : f ≅ f₁) (B B' : g ≅ g₁) (s : BicatSquare u v f g) (hA : A = A')
    (hB : B = B') :
    whiskerRightIso A' v ≪≫ BicatSquare.changeSides A B s = s ≪≫ whiskerLeftIso u B' := by
  subst hA hB
  ext
  simp

section

variable [SymmetricMonoidalBicategoryData B] [SymmetricMonoidalBicategoryData C]
  [SymmetricMonoidalBicategoryData D]
  (G : SymmetricMonoidalHomomorphismData B C) (W : SymmetricMonoidalHomomorphismData C D)

/-- An equivalence followed by the image of one. -/
noncomputable abbrev compEquivalence {x : D} {p q : C} (e : x ≌ W.obj p) (e' : p ≌ q) :
    x ≌ W.obj q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    ((WeakInverse.ofEquivalence e).comp
      ((WeakInverse.ofEquivalence e').map W.toPseudofunctor)).unit
    ((WeakInverse.ofEquivalence e).comp
      ((WeakInverse.ofEquivalence e').map W.toPseudofunctor)).counit

/-- The comparison `χ` of the composite. -/
abbrev compTensor (a b : B) :
    tensorObj (W.obj (G.obj a)) (W.obj (G.obj b)) ⟶ W.obj (G.obj (tensorObj a b)) :=
  (W.tensorComparison (G.obj a) (G.obj b)).hom ≫ W.map (G.tensorComparison a b).hom

/-- The square of `χ` of the composite. -/
abbrev compTensorNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare (compTensor G W a b) (compTensor G W a' b')
      (tensorHom (W.map (G.map f)) (W.map (G.map g))) (W.map (G.map (tensorHom f g))) :=
  BicatSquare.paste (W.tensorComparisonNat (G.map f) (G.map g))
    (BicatSquare.mapPseudofunctor W.toPseudofunctor (G.tensorComparisonNat f g))

/-- The cell `ω` of the composite. -/
abbrev compAssociativityCell (a b c : B) :
    (associator (W.obj (G.obj a)) (W.obj (G.obj b)) (W.obj (G.obj c))).hom ≫
        tensorHom (𝟙 (W.obj (G.obj a))) (compTensor G W b c) ≫
        compTensor G W a (tensorObj b c) ≅
      tensorHom (compTensor G W a b) (𝟙 (W.obj (G.obj c))) ≫ compTensor G W (tensorObj a b) c ≫
        W.map (G.map (associator a b c).hom) :=
  whiskerLeftIso _ (whiskerRightIso (compTensorLeft _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (W.tensorComparisonNatSecond (G.obj a) (G.tensorComparison b c).hom) _ ≪≫
        α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (W.associativityCell (G.obj a) (G.obj b) (G.obj c)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((W.mapComp₃ _ _ _).symm ≪≫
        W.toPseudofunctor.map₂Iso (G.associativityCell a b c) ≪≫ W.mapComp₃ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (W.tensorComparisonNatFirst (G.tensorComparison a b).hom (G.obj c)).symm _
        ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorRight _ _ _) _

/-- The cell `γ` of the composite. -/
abbrev compLeftUnitCell (a : B) :
    tensorHom (W.unitComparison.hom ≫ W.map G.unitComparison.hom) (𝟙 (W.obj (G.obj a))) ≫
        compTensor G W unit a ≫ W.map (G.map (leftUnitor a).hom) ≅
      (leftUnitor (W.obj (G.obj a))).hom :=
  whiskerRightIso (compTensorRight _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (W.tensorComparisonNatFirst G.unitComparison.hom (G.obj a)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ ((W.mapComp₃ _ _ _).symm ≪≫
        W.toPseudofunctor.map₂Iso (G.leftUnitCell a))) ≪≫
    W.leftUnitCell (G.obj a)

/-- The cell `δ` of the composite. -/
abbrev compRightUnitCell (a : B) :
    W.map (G.map (rightUnitor a).hom) ≅
      (rightUnitor (W.obj (G.obj a))).hom ≫
        tensorHom (𝟙 (W.obj (G.obj a))) (W.unitComparison.hom ≫ W.map G.unitComparison.hom) ≫
        compTensor G W a unit :=
  W.toPseudofunctor.map₂Iso (G.rightUnitCell a) ≪≫ W.mapComp₃ _ _ _ ≪≫
    whiskerRightIso (W.rightUnitCell (G.obj a)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (W.tensorComparisonNatSecond (G.obj a) G.unitComparison.hom).symm _ ≪≫
        α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft _ _ _) _)

/-- The cell `u` of the composite. -/
abbrev compBraidingCell (a b : B) :
    compTensor G W a b ≫ W.map (G.map (braiding a b)) ≅
      braiding (W.obj (G.obj a)) (W.obj (G.obj b)) ≫ compTensor G W b a :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (BicatSquare.mapPseudofunctor W.toPseudofunctor (G.braidingCell a b)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (W.braidingCell (G.obj a) (G.obj b)) _ ≪≫ α_ _ _ _

/-- The square of `χ` of the composite at identities. -/
theorem compTensorNat_id (a b : B) :
    compTensorNat G W (𝟙 a) (𝟙 b) ≪≫
        whiskerLeftIso (compTensor G W a b)
          ((G.toPseudofunctor.comp W.toPseudofunctor).map₂Iso (tensorId a b) ≪≫
            (G.toPseudofunctor.comp W.toPseudofunctor).mapId (tensorObj a b)) =
      whiskerRightIso (tensorIso ((G.toPseudofunctor.comp W.toPseudofunctor).mapId a)
        ((G.toPseudofunctor.comp W.toPseudofunctor).mapId b) ≪≫
          tensorId (W.obj (G.obj a)) (W.obj (G.obj b))) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm := by
  have e : BicatSquare.changeSides (tensorIso (W.toPseudofunctor.map₂Iso (G.mapId a).symm)
        (W.toPseudofunctor.map₂Iso (G.mapId b).symm))
      (W.toPseudofunctor.map₂Iso (tensorIso (G.mapId a).symm (G.mapId b).symm))
      (W.tensorComparisonNat (𝟙 (G.obj a)) (𝟙 (G.obj b))) =
    W.tensorComparisonNat (G.map (𝟙 a)) (G.map (𝟙 b)) :=
    BicatSquare.IsNatural.changeSides_eq
      (W.tensorComparisonNat_natural (G.mapId a).inv (G.mapId b).inv)
  rw [compTensorNat, ← e, W.tensorComparisonNat_id_eq, G.tensorComparisonNat_id_eq,
    BicatSquare.changeSides_changeSides, BicatSquare.mapPseudofunctor_changeSides,
    BicatSquare.mapPseudofunctor_idSides, BicatSquare.changeSides_changeSides]
  rw [show (W.mapId (tensorObj (G.obj a) (G.obj b))).symm ≪≫
      W.toPseudofunctor.map₂Iso (tensorIso (G.mapId a) (G.mapId b) ≪≫
        tensorId (G.obj a) (G.obj b)).symm =
    (W.toPseudofunctor.map₂Iso (tensorId (G.obj a) (G.obj b)) ≪≫
      W.mapId (tensorObj (G.obj a) (G.obj b))).symm ≪≫
      W.toPseudofunctor.map₂Iso (tensorIso (G.mapId a).symm (G.mapId b).symm) from Iso.ext ((congrArg (_ ≫ ·) (W.map₂_comp _ _)).trans (Category.assoc _ _ _).symm)]
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  have hA : (tensorIso (W.mapId (G.obj a)) (W.mapId (G.obj b)) ≪≫
        tensorId (W.obj (G.obj a)) (W.obj (G.obj b))).symm ≪≫
      tensorIso (W.toPseudofunctor.map₂Iso (G.mapId a).symm)
        (W.toPseudofunctor.map₂Iso (G.mapId b).symm) =
      (tensorIso ((G.toPseudofunctor.comp W.toPseudofunctor).mapId a)
        ((G.toPseudofunctor.comp W.toPseudofunctor).mapId b) ≪≫
          tensorId (W.obj (G.obj a)) (W.obj (G.obj b))).symm :=
    Iso.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensor.map₂_comp _ _).symm))
  have hB : (W.mapId (G.obj (tensorObj a b))).symm ≪≫ W.toPseudofunctor.map₂Iso
        (G.toPseudofunctor.map₂Iso (tensorId a b) ≪≫ G.mapId (tensorObj a b)).symm =
      ((G.toPseudofunctor.comp W.toPseudofunctor).map₂Iso (tensorId a b) ≪≫
        (G.toPseudofunctor.comp W.toPseudofunctor).mapId (tensorObj a b)).symm :=
    Iso.ext ((congrArg (_ ≫ ·) (W.map₂_comp _ _)).trans (Category.assoc _ _ _).symm)
  exact changeSides_trans_eq _ _ _ _ _ hA hB

/-- The square of `χ` of the composite at composites. -/
theorem compTensorNat_comp {a a' a'' b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') :
    whiskerRightIso (tensorComp (W.map (G.map f)) (W.map (G.map g)) (W.map (G.map f'))
          (W.map (G.map g')) ≪≫
          tensorIso ((G.toPseudofunctor.comp W.toPseudofunctor).mapComp f f').symm
            ((G.toPseudofunctor.comp W.toPseudofunctor).mapComp g g').symm) _ ≪≫
        compTensorNat G W (f ≫ f') (g ≫ g') =
      BicatSquare.comp (compTensorNat G W f g) (compTensorNat G W f' g') ≪≫
        whiskerLeftIso _ (((G.toPseudofunctor.comp W.toPseudofunctor).mapComp _ _).symm ≪≫
          (G.toPseudofunctor.comp W.toPseudofunctor).map₂Iso (tensorComp f g f' g')) := by
  have e : BicatSquare.changeSides (tensorIso (W.toPseudofunctor.map₂Iso (G.mapComp f f').symm)
        (W.toPseudofunctor.map₂Iso (G.mapComp g g').symm))
      (W.toPseudofunctor.map₂Iso (tensorIso (G.mapComp f f').symm (G.mapComp g g').symm))
      (W.tensorComparisonNat (G.map f ≫ G.map f') (G.map g ≫ G.map g')) =
    W.tensorComparisonNat (G.map (f ≫ f')) (G.map (g ≫ g')) :=
    BicatSquare.IsNatural.changeSides_eq
      (W.tensorComparisonNat_natural (G.mapComp f f').inv (G.mapComp g g').inv)
  rw [compTensorNat, ← e, W.tensorComparisonNat_comp_eq, G.tensorComparisonNat_comp_eq,
    BicatSquare.changeSides_changeSides, BicatSquare.mapPseudofunctor_changeSides,
    BicatSquare.mapPseudofunctor_comp, BicatSquare.changeSides_changeSides]
  rw [show (W.mapComp (tensorHom (G.map f) (G.map g)) (tensorHom (G.map f') (G.map g'))).symm ≪≫
      W.toPseudofunctor.map₂Iso (tensorComp (G.map f) (G.map g) (G.map f') (G.map g') ≪≫
        tensorIso (G.mapComp f f').symm (G.mapComp g g').symm) =
    ((W.mapComp (tensorHom (G.map f) (G.map g)) (tensorHom (G.map f') (G.map g'))).symm ≪≫
      W.toPseudofunctor.map₂Iso (tensorComp (G.map f) (G.map g) (G.map f') (G.map g'))) ≪≫
      W.toPseudofunctor.map₂Iso (tensorIso (G.mapComp f f').symm (G.mapComp g g').symm) from
    Iso.ext ((congrArg (_ ≫ ·) (W.map₂_comp _ _)).trans (Category.assoc _ _ _).symm)]
  rw [BicatSquare.paste_changeSides, ← BicatSquare.comp_paste]
  have hA : (tensorComp (W.map (G.map f)) (W.map (G.map g)) (W.map (G.map f'))
        (W.map (G.map g')) ≪≫ tensorIso (W.mapComp (G.map f) (G.map f')).symm
          (W.mapComp (G.map g) (G.map g')).symm) ≪≫
      tensorIso (W.toPseudofunctor.map₂Iso (G.mapComp f f').symm)
        (W.toPseudofunctor.map₂Iso (G.mapComp g g').symm) =
      tensorComp (W.map (G.map f)) (W.map (G.map g)) (W.map (G.map f')) (W.map (G.map g')) ≪≫
        tensorIso ((G.toPseudofunctor.comp W.toPseudofunctor).mapComp f f').symm
          ((G.toPseudofunctor.comp W.toPseudofunctor).mapComp g g').symm :=
    Iso.ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tensor.map₂_comp _ _).symm))
  have hB : (W.mapComp (G.map (tensorHom f g)) (G.map (tensorHom f' g'))).symm ≪≫
      W.toPseudofunctor.map₂Iso ((G.mapComp (tensorHom f g) (tensorHom f' g')).symm ≪≫
        G.toPseudofunctor.map₂Iso (tensorComp f g f' g')) =
      ((G.toPseudofunctor.comp W.toPseudofunctor).mapComp (tensorHom f g)
          (tensorHom f' g')).symm ≪≫
        (G.toPseudofunctor.comp W.toPseudofunctor).map₂Iso (tensorComp f g f' g') :=
    Iso.ext ((congrArg (_ ≫ ·) (W.map₂_comp _ _)).trans (Category.assoc _ _ _).symm)
  exact trans_changeSides_eq _ _ _ _ _ hA hB

end

section

variable [SymmetricMonoidalBicategoryData B] [SymmetricMonoidalBicategory C]
  [SymmetricMonoidalBicategory D]
  (G : SymmetricMonoidalHomomorphismData B C) (W : SymmetricMonoidalHomomorphismData C D)

/-- The composite homomorphism data. -/
noncomputable abbrev comp : SymmetricMonoidalHomomorphismData B D where
  toPseudofunctor := G.toPseudofunctor.comp W.toPseudofunctor
  tensorComparison a b :=
    compEquivalence W (W.tensorComparison (G.obj a) (G.obj b)) (G.tensorComparison a b)
  tensorComparisonNat f g := compTensorNat G W f g
  unitComparison := compEquivalence W W.unitComparison G.unitComparison
  associativityCell a b c := compAssociativityCell G W a b c
  leftUnitCell a := compLeftUnitCell G W a
  rightUnitCell a := compRightUnitCell G W a
  braidingCell a b := compBraidingCell G W a b
  tensorComparisonNat_natural {a a' b b' f f₁ g g₁} η θ := by
    exact BicatSquare.IsNatural.paste (W.tensorComparisonNat_natural (G.map₂ η) (G.map₂ θ))
      (isNatural_mapPseudofunctor W.toPseudofunctor (G.tensorComparisonNat_natural η θ))
  tensorComparisonNat_id a b := compTensorNat_id G W a b
  tensorComparisonNat_comp f f' g g' := compTensorNat_comp G W f f' g g'
  associativityCell_natural {a a' b b' c c'} f g h := by
    rw [BicatSquare.mapPseudofunctor_comp_pseudofunctor]
    exact (inferInstance : IsCompatiblePair
      (compAssociativityCell G.mapPair W.mapPair ⟨a, a', f⟩ ⟨b, b', g⟩ ⟨c, c', h⟩).hom).commutes
  leftUnitCell_natural {a a'} f := by
    rw [BicatSquare.mapPseudofunctor_comp_pseudofunctor]
    erw [unitorSquare_comp]
    exact (inferInstance : IsCompatiblePair
      (compLeftUnitCell G.mapPair W.mapPair ⟨a, a', f⟩).hom).commutes
  rightUnitCell_natural {a a'} f := by
    rw [BicatSquare.mapPseudofunctor_comp_pseudofunctor]
    erw [unitorSquare_comp]
    exact (inferInstance : IsCompatiblePair
      (compRightUnitCell G.mapPair W.mapPair ⟨a, a', f⟩).hom).commutes
  braidingCell_natural {a a' b b'} f g := by
    rw [BicatSquare.mapPseudofunctor_comp_pseudofunctor]
    exact (inferInstance : IsCompatiblePair
      (compBraidingCell G.mapPair W.mapPair ⟨a, a', f⟩ ⟨b, b', g⟩).hom).commutes

end

end Canon.SymmetricMonoidalHomomorphismData
