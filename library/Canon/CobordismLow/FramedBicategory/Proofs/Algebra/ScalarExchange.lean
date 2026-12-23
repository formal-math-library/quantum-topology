import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassageUnit
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.DualEvaluation

/-!
# Actions of scalars on the two sides of an evaluation commute

An endomorphism of the unit object passes every 1-morphism into the unit, naturally, and passes
endomorphisms of the unit by their braiding. Along the evaluation of a dual pair it becomes an
endomorphism of the dual, so an action which lands in an endomorphism of the dual commutes with
one landing in an endomorphism of the object.

## Main definitions

* `CobordismLow.pushScalar`: a scalar passes a 1-morphism into the unit.

## Main results

* `CobordismLow.pushScalar_unit`: on endomorphisms of the unit this is the braiding.
* `CobordismLow.evaluation_exchange`: actions on the two sides commute.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalBicategory
  Canon.BicatSquare

variable {M : Type u} [Bicategory.{w, v} M]

/-- A square on chosen inverses pasted with the square gives back the identity square. -/
theorem mate_paste {a a' b b' : M} {e : a ≌ b} {e' : a' ≌ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare e.hom e'.hom f g) :
    𝟙 g ⊗≫ g ◁ e'.counit.inv ⊗≫ s.mate.hom ▷ e'.hom ⊗≫ e.inv ◁ s.hom ⊗≫
        𝟙 (e.inv ≫ e.hom ≫ g) =
      𝟙 g ⊗≫ e.counit.inv ▷ g ⊗≫ 𝟙 (e.inv ≫ e.hom ≫ g) := by
  have hz : rightZigzag e'.counit.inv e'.unit.inv = (ρ_ e'.hom).hom ≫ (λ_ e'.hom).inv := by
    have := congrArg Iso.inv e'.left_triangle
    rwa [leftZigzagIso_inv] at this
  calc _ = 𝟙 _ ⊗≫ (𝟙 b ◁ (g ◁ e'.counit.inv) ≫ e.counit.inv ▷ (g ≫ e'.inv ≫ e'.hom)) ⊗≫
        e.inv ◁ s.inv ▷ (e'.inv ≫ e'.hom) ⊗≫ e.inv ◁ f ◁ e'.unit.inv ▷ e'.hom ⊗≫
        e.inv ◁ s.hom ⊗≫ 𝟙 (e.inv ≫ e.hom ≫ g) := by
          dsimp [BicatSquare.mate, whiskerLeftIso, whiskerRightIso]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ g ⊗≫ e.inv ◁ ((e.hom ≫ g) ◁ e'.counit.inv ≫
          s.inv ▷ (e'.inv ≫ e'.hom)) ⊗≫ e.inv ◁ f ◁ e'.unit.inv ▷ e'.hom ⊗≫
        e.inv ◁ s.hom ⊗≫ 𝟙 (e.inv ≫ e.hom ≫ g) := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ g ⊗≫ e.inv ◁ s.inv ⊗≫
        e.inv ◁ f ◁ rightZigzag e'.counit.inv e'.unit.inv ⊗≫
        e.inv ◁ s.hom ⊗≫ 𝟙 (e.inv ≫ e.hom ≫ g) := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ e.counit.inv ▷ g ⊗≫ e.inv ◁ (s.inv ≫ s.hom) ⊗≫ 𝟙 (e.inv ≫ e.hom ≫ g) := by
          rw [hz]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Passing a factor along two squares on chosen inverses and back is the exchange of the
factors. -/
theorem square_passage {a b : M} {l : a ≌ b} {u v : b ⟶ b} {U V : a ⟶ a}
    (J : BicatSquare l.inv l.inv v V) (N : BicatSquare l.inv l.inv u U)
    (S : BicatSquare l.hom l.hom U u) (β : u ≫ v ⟶ v ≫ u) (σ : U ≫ V ⟶ V ≫ U)
    (hN : 𝟙 u ⊗≫ u ◁ l.counit.inv ⊗≫ N.hom ▷ l.hom ⊗≫ l.inv ◁ S.hom ⊗≫
        𝟙 (l.inv ≫ l.hom ≫ u) =
      𝟙 u ⊗≫ l.counit.inv ▷ u ⊗≫ 𝟙 (l.inv ≫ l.hom ≫ u))
    (h : β ▷ l.inv ≫ (BicatSquare.comp J N).hom = (BicatSquare.comp N J).hom ≫ l.inv ◁ σ) :
    𝟙 _ ⊗≫ β ⊗≫ v ◁ (l.counit.inv ▷ u) ⊗≫ J.hom ▷ (l.hom ≫ u) ⊗≫
        𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) =
      𝟙 (u ≫ v) ⊗≫ (u ≫ v) ◁ l.counit.inv ⊗≫ u ◁ J.hom ▷ l.hom ⊗≫
        N.hom ▷ (V ≫ l.hom) ⊗≫ l.inv ◁ σ ▷ l.hom ⊗≫ (l.inv ≫ V) ◁ S.hom ⊗≫
          𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) := by
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso] at h
  calc _ = 𝟙 _ ⊗≫ β ⊗≫ v ◁ (𝟙 u ⊗≫ l.counit.inv ▷ u ⊗≫ 𝟙 (l.inv ≫ l.hom ≫ u)) ⊗≫
        J.hom ▷ (l.hom ≫ u) ⊗≫ 𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) := by bicategory
    _ = 𝟙 _ ⊗≫ β ⊗≫ v ◁ (u ◁ l.counit.inv ⊗≫ N.hom ▷ l.hom) ⊗≫
        ((v ≫ l.inv) ◁ S.hom ≫ J.hom ▷ (l.hom ≫ u)) ⊗≫ 𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) := by
          rw [← hN]; bicategory
    _ = 𝟙 _ ⊗≫ (β ▷ 𝟙 b ≫ (v ≫ u) ◁ l.counit.inv) ⊗≫
        ((α_ v u l.inv).hom ≫ v ◁ N.hom ≫ (α_ v l.inv U).inv ≫ J.hom ▷ U ≫
          (α_ l.inv V U).hom) ▷ l.hom ⊗≫
        (l.inv ≫ V) ◁ S.hom ⊗≫ 𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) := by
          rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ l.counit.inv ⊗≫
        (β ▷ l.inv ≫ (α_ v u l.inv).hom ≫ v ◁ N.hom ≫ (α_ v l.inv U).inv ≫ J.hom ▷ U ≫
          (α_ l.inv V U).hom) ▷ l.hom ⊗≫
        (l.inv ≫ V) ◁ S.hom ⊗≫ 𝟙 ((l.inv ≫ V ≫ l.hom) ≫ u) := by
          rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- Changing the sides of a square back and forth gives the square. -/
theorem changeEnds_symm {a a' b b' : M} {u u' : a ⟶ b} {w w' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (P : u ≅ u') (Q : w ≅ w') (s : BicatSquare u' w' f g) :
    changeEnds P Q (changeEnds P.symm Q.symm s) = s := by
  ext
  simp

variable [SymmetricMonoidalBicategory M]

/-- The product of a square with identity sides and an identity square is an interchange. -/
theorem tensor_idSides_id {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.tensor (BicatSquare.idSides f) (BicatSquare.id g) = (interchange f g).symm := by
  ext
  simp

/-- The product of an identity square and a square with identity sides is an interchange. -/
theorem tensor_id_idSides {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.tensor (BicatSquare.id f) (BicatSquare.idSides g) = interchange f g := by
  ext
  simp

variable (v : (unit : M) ⟶ unit)

/-- The square of the right unitor at a scalar, read on the left unitor. -/
def scalarSquare : BicatSquare (SymmetricMonoidalBicategoryData.leftUnitor (unit : M)).inv
    (SymmetricMonoidalBicategoryData.leftUnitor unit).inv v (tensorHom v (𝟙 unit)) :=
  changeEnds rightUnitorUnitIso rightUnitorUnitIso (rightUnitorNat v)

/-- A scalar acts on the unit as itself. -/
def unitScalarIso : v ≅ scalarAt v (unit : M) :=
  (ρ_ v).symm ≪≫ whiskerLeftIso v (SymmetricMonoidalBicategoryData.leftUnitor unit).counit.symm ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (scalarSquare v) (SymmetricMonoidalBicategoryData.leftUnitor unit).hom ≪≫
        α_ _ _ _

/-- Passing an endomorphism of the unit is the braiding. -/
theorem pushScalar_unit (u : (unit : M) ⟶ unit) :
    u ◁ (unitScalarIso v).hom ≫ (scalarNat v u).hom =
      (endUnitBraiding u v).hom ≫ (unitScalarIso v).hom ▷ u := by
  let l := SymmetricMonoidalBicategoryData.leftUnitor (unit : M)
  let J := scalarSquare v
  let N : BicatSquare l.inv l.inv u (tensorHom (𝟙 unit) u) := (leftUnitorNat u).mate
  have hN : changeEnds rightUnitorUnitIso rightUnitorUnitIso (unitSquareSnd u) = N :=
    changeEnds_symm rightUnitorUnitIso rightUnitorUnitIso (leftUnitorNat u).mate
  have h : IsNatural (BicatSquare.comp J N) (BicatSquare.comp N J) (endUnitBraiding v u).hom
      (interchange v u).hom := by
    have h₀ := (isNatural_endUnitBraiding v u).congr
      ((isCompatible_changeEnds rightUnitorUnitIso rightUnitorUnitIso (rightUnitorNat v)).comp
        (isCompatible_changeEnds rightUnitorUnitIso rightUnitorUnitIso (unitSquareSnd u)))
      ((isCompatible_changeEnds rightUnitorUnitIso rightUnitorUnitIso (unitSquareSnd u)).comp
        (isCompatible_changeEnds rightUnitorUnitIso rightUnitorUnitIso (rightUnitorNat v)))
    rwa [hN] at h₀
  have h' : (endUnitBraiding u v).hom ▷ l.inv ≫ (BicatSquare.comp J N).hom =
      (BicatSquare.comp N J).hom ≫ l.inv ◁ (interchange v u).inv := by
    rw [endUnitBraiding_symmetry u v]
    exact h.inv_cells
  have h := square_passage J N (leftUnitorNat u) (endUnitBraiding u v).hom (interchange v u).inv
    (mate_paste _) h'
  have hs : scalarNat v u = BicatSquare.paste (leftUnitorNat u).mate
      (BicatSquare.paste (interchange v u).symm (leftUnitorNat u)) := by
    rw [scalarNat, tensor_idSides_id]
  rw [hs, unitScalarIso]
  change u ◁ ((ρ_ v).inv ≫ v ◁ l.counit.inv ≫ (α_ _ _ _).inv ≫ J.hom ▷ l.hom ≫ (α_ _ _ _).hom) ≫
      (BicatSquare.paste N (BicatSquare.paste (interchange v u).symm (leftUnitorNat u))).hom =
    (endUnitBraiding u v).hom ≫
      ((ρ_ v).inv ≫ v ◁ l.counit.inv ≫ (α_ _ _ _).inv ≫ J.hom ▷ l.hom ≫ (α_ _ _ _).hom) ▷ u
  generalize J = J₀, N = N₀, leftUnitorNat u = S, interchange v u = σ,
    endUnitBraiding u v = β at h ⊢
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  refine Eq.trans ?_ (Eq.trans h.symm ?_) <;> bicategory

/-- A scalar passes a 1-morphism into the unit. -/
def pushScalar {P : M} (e : P ⟶ unit) : e ≫ v ≅ scalarAt v P ≫ e :=
  whiskerLeftIso e (unitScalarIso v) ≪≫ scalarNat v e

/-- The passage is natural in 2-morphisms. -/
theorem scalarNat_natural {x y : M} {f f' : x ⟶ y} (η : f ⟶ f') :
    IsNatural (scalarNat v f) (scalarNat v f') η η :=
  IsNatural.paste
    (mate_natural _ _ η (tensorHom₂ (𝟙 (𝟙 (unit : M))) η)
      (isTransformation.leftUnitorNat_natural η))
    (IsNatural.paste ((isNatural_refl _).tensor (isNatural_id η))
      (isTransformation.leftUnitorNat_natural η))

/-- The passage of a scalar is natural. -/
theorem pushScalar_natural {P : M} {e e' : P ⟶ unit} (η : e ⟶ e') :
    η ▷ v ≫ (pushScalar v e').hom = (pushScalar v e).hom ≫ scalarAt v P ◁ η := by
  change η ▷ v ≫ e' ◁ (unitScalarIso v).hom ≫ (scalarNat v e').hom =
    (e ◁ (unitScalarIso v).hom ≫ (scalarNat v e).hom) ≫ _
  rw [Category.assoc, ← whisker_exchange_assoc]
  exact congrArg (_ ≫ ·) (scalarNat_natural v η)

/-- The passage of a scalar past a composite. -/
theorem pushScalar_comp {Q P : M} (h : Q ⟶ P) (e : P ⟶ unit) :
    (pushScalar v (h ≫ e)).hom =
      (α_ h e v).hom ≫ h ◁ (pushScalar v e).hom ≫ (α_ h (scalarAt v P) e).inv ≫
        (scalarNat v h).hom ▷ e ≫ (α_ (scalarAt v Q) h e).hom := by
  rw [pushScalar, pushScalar, scalarNat_comp]
  generalize scalarNat v h = σ, scalarNat v e = τ
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- Passing a further endomorphism of the unit braids. -/
theorem pushScalar_comp_unit {P : M} (e : P ⟶ unit) (u : (unit : M) ⟶ unit) :
    (pushScalar v (e ≫ u)).hom =
      (α_ e u v).hom ≫ e ◁ (endUnitBraiding u v).hom ≫ (α_ e v u).inv ≫
        (pushScalar v e).hom ▷ u ≫ (α_ (scalarAt v P) e u).hom := by
  calc _ = 𝟙 _ ⊗≫ e ◁ (u ◁ (unitScalarIso v).hom ≫ (scalarNat v u).hom) ⊗≫
        (scalarNat v e).hom ▷ u ⊗≫ 𝟙 (scalarAt v P ≫ e ≫ u) := by
          rw [pushScalar, scalarNat_comp]
          generalize scalarNat v e = σ, scalarNat v u = τ
          dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
          bicategory
    _ = _ := by
          rw [pushScalar_unit, pushScalar]
          generalize scalarNat v e = σ
          dsimp [whiskerLeftIso, whiskerRightIso]
          bicategory

variable {a : M} (d : DualData a)

/-- An action of a scalar on the evaluation landing on the dual factor is whiskered from a
2-morphism which passes the endomorphisms of the object by interchange. -/
theorem exists_pushScalar_lift {Y : tensorObj a d.dual ⟶ tensorObj a d.dual}
    {y : d.dual ⟶ d.dual} (jY : Y ≅ tensorHom (𝟙 a) y) (g : d.ev ≫ v ⟶ Y ≫ d.ev) :
    ∃ b : scalarAt v (tensorObj a d.dual) ⟶ Y, g = (pushScalar v d.ev).hom ≫ b ▷ d.ev ∧
      ∀ (x : a ⟶ a) (X : tensorObj a d.dual ⟶ tensorObj a d.dual)
        (jX : X ≅ tensorHom x (𝟙 d.dual)),
        X ◁ b ≫ X ◁ jY.hom ≫ jX.hom ▷ tensorHom (𝟙 a) y ≫ (interchange x y).hom ≫
            tensorHom (𝟙 a) y ◁ jX.inv ≫ jY.inv ▷ X =
          (scalarNat v X).hom ≫ b ▷ X := by
  let slide := scalarSlide v a d.dual
  have := d.isEquivalence_evFunctor d.dual
  obtain ⟨ψ, hψ⟩ := (d.evFunctor d.dual).map_surjective (X := scalarAt v d.dual) (Y := y)
    (slide.hom ▷ d.ev ≫ (pushScalar v d.ev).inv ≫ g ≫ jY.hom ▷ d.ev)
  replace hψ : tensorHom₂ (𝟙 (𝟙 a)) ψ ▷ d.ev =
      slide.hom ▷ d.ev ≫ (pushScalar v d.ev).inv ≫ g ≫ jY.hom ▷ d.ev := hψ
  refine ⟨slide.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) ψ ≫ jY.inv, ?_, fun x X jX => ?_⟩
  · rw [comp_whiskerRight, comp_whiskerRight, hψ]
    simp
  have hs : tensorHom x (𝟙 d.dual) ◁ slide.hom ≫ (scalarNat v (tensorHom x (𝟙 d.dual))).hom =
      (interchange x (scalarAt v d.dual)).hom ≫ slide.hom ▷ tensorHom x (𝟙 d.dual) := by
    have e := scalarSlide_natural v x (𝟙 d.dual)
    rw [scalarNat_id, tensor_id_idSides] at e
    exact e
  have hσ : (scalarNat v X).hom = jX.hom ▷ _ ≫ (scalarNat v (tensorHom x (𝟙 d.dual))).hom ≫
      scalarAt v _ ◁ jX.inv := by
    rw [← reassoc_of% ((scalarNat_natural v jX.hom).symm : _ = jX.hom ▷ _ ≫ _),
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have hs' : tensorHom x (𝟙 d.dual) ◁ slide.inv ≫ (interchange x (scalarAt v d.dual)).hom =
      (scalarNat v (tensorHom x (𝟙 d.dual))).hom ≫ slide.inv ▷ tensorHom x (𝟙 d.dual) := by
    rw [← cancel_epi (tensorHom x (𝟙 d.dual) ◁ slide.hom), whiskerLeft_hom_inv_assoc,
      reassoc_of% hs, hom_inv_whiskerRight, Category.comp_id]
  rw [hσ]
  calc _ = (X ◁ (slide.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) ψ) ≫ jX.hom ▷ tensorHom (𝟙 a) y) ≫
        (interchange x y).hom ≫ tensorHom (𝟙 a) y ◁ jX.inv ≫ jY.inv ▷ X := by simp
    _ = jX.hom ▷ _ ≫ tensorHom x (𝟙 d.dual) ◁ slide.inv ≫
        (tensorHom x (𝟙 d.dual) ◁ tensorHom₂ (𝟙 (𝟙 a)) ψ ≫ (interchange x y).hom) ≫
          tensorHom (𝟙 a) y ◁ jX.inv ≫ jY.inv ▷ X := by
          rw [whisker_exchange]; simp
    _ = jX.hom ▷ _ ≫ (scalarNat v (tensorHom x (𝟙 d.dual))).hom ≫
        (slide.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) ψ) ▷ tensorHom x (𝟙 d.dual) ≫
          tensorHom (𝟙 a) y ◁ jX.inv ≫ jY.inv ▷ X := by
          rw [HomFunctor.interchange_natural x ψ]
          simp only [Category.assoc, comp_whiskerRight]
          rw [reassoc_of% hs']
    _ = _ := by
          simp only [Category.assoc, comp_whiskerRight, whisker_exchange_assoc]

/-- Actions of scalars on the two sides of an evaluation commute. -/
theorem evaluation_exchange {u v : (unit : M) ⟶ unit}
    {X Y : tensorObj a d.dual ⟶ tensorObj a d.dual} {x : a ⟶ a} {y : d.dual ⟶ d.dual}
    (jX : X ≅ tensorHom x (𝟙 d.dual)) (jY : Y ≅ tensorHom (𝟙 a) y) (c : X ≫ Y ≅ Y ≫ X)
    (hc : c.hom = X ◁ jY.hom ≫ jX.hom ▷ tensorHom (𝟙 a) y ≫ (interchange x y).hom ≫
      tensorHom (𝟙 a) y ◁ jX.inv ≫ jY.inv ▷ X)
    (f : d.ev ≫ u ⟶ X ≫ d.ev) (g : d.ev ≫ v ⟶ Y ≫ d.ev) :
    𝟙 (d.ev ≫ u ≫ v) ⊗≫ f ▷ v ⊗≫ X ◁ g ⊗≫ c.hom ▷ d.ev ⊗≫ 𝟙 (Y ≫ X ≫ d.ev) =
      d.ev ◁ (endUnitBraiding u v).hom ⊗≫ g ▷ u ⊗≫ Y ◁ f ⊗≫ 𝟙 (Y ≫ X ≫ d.ev) := by
  obtain ⟨b, rfl, hb⟩ := exists_pushScalar_lift v d jY g
  have hb' : X ◁ b ≫ c.hom = (scalarNat v X).hom ≫ b ▷ X := by rw [hc]; exact hb x X jX
  have key := pushScalar_comp v X d.ev
  generalize scalarNat v X = σ at hb' key
  calc _ = 𝟙 _ ⊗≫ f ▷ v ⊗≫ X ◁ (pushScalar v d.ev).hom ⊗≫ (X ◁ b ≫ c.hom) ▷ d.ev ⊗≫
        𝟙 (Y ≫ X ≫ d.ev) := by bicategory
    _ = 𝟙 _ ⊗≫ f ▷ v ⊗≫ ((α_ X d.ev v).hom ≫ X ◁ (pushScalar v d.ev).hom ≫ (α_ _ _ _).inv ≫
          σ.hom ▷ d.ev ≫ (α_ _ _ _).hom) ⊗≫ b ▷ (X ≫ d.ev) ⊗≫
        𝟙 (Y ≫ X ≫ d.ev) := by rw [hb']; bicategory
    _ = 𝟙 _ ⊗≫ (f ▷ v ≫ (pushScalar v (X ≫ d.ev)).hom) ⊗≫ b ▷ (X ≫ d.ev) ⊗≫
        𝟙 (Y ≫ X ≫ d.ev) := by rw [key]; bicategory
    _ = 𝟙 _ ⊗≫ (pushScalar v (d.ev ≫ u)).hom ⊗≫
        (scalarAt v (tensorObj a d.dual) ◁ f ≫ b ▷ (X ≫ d.ev)) ⊗≫ 𝟙 (Y ≫ X ≫ d.ev) := by
          rw [pushScalar_natural]; bicategory
    _ = _ := by rw [whisker_exchange, pushScalar_comp_unit]; bicategory

end CobordismLow
