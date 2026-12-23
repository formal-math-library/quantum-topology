import Canon.ClassicalLanglands.DModule.BaseChange
import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeMate

/-!
# Base change maps are invertible

Every cartesian square of smooth separated schemes of finite type has a base-change map on
holonomic complexes that is invertible: the mate along the projection `W × Y → Y` and the mate
along the graph of `g` both are.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicInputs.exists_isBaseChangeMap`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace CategoryTheory

variable {A B C D A' B' C' D' : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* A'] [Category* B'] [Category* C'] [Category* D']

/-- The composite through two invertible exchanges is invertible. -/
theorem isIso_whiskerRight_exchange_comp {PA : ObjectProperty A} {PB : ObjectProperty B}
    {PC : ObjectProperty C} {PD : ObjectProperty D} {PA' : ObjectProperty A'}
    {PB' : ObjectProperty B'} {F : A ⥤ B} {G : B ⥤ D} {p : B ⥤ C} {r : C ⥤ D} {p₁ : A ⥤ A'}
    {F₁ : A' ⥤ C} {r' : A' ⥤ B'} {F' : B' ⥤ D} {G' : A ⥤ B'}
    {hF : ∀ M : PA.FullSubcategory, PB (F.obj M.obj)}
    {hG : ∀ M : PB.FullSubcategory, PD (G.obj M.obj)}
    {hp : ∀ M : PB.FullSubcategory, PC (p.obj M.obj)}
    {hr : ∀ M : PC.FullSubcategory, PD (r.obj M.obj)}
    {hp₁ : ∀ M : PA.FullSubcategory, PA' (p₁.obj M.obj)}
    {hF₁ : ∀ M : PA'.FullSubcategory, PC (F₁.obj M.obj)}
    {hr' : ∀ M : PA'.FullSubcategory, PB' (r'.obj M.obj)}
    {hF' : ∀ M : PB'.FullSubcategory, PD (F'.obj M.obj)}
    {hG' : ∀ M : PA.FullSubcategory, PB' (G'.obj M.obj)}
    (a : PC.lift (PB.ι ⋙ p) hp ⋙ PD.lift (PC.ι ⋙ r) hr ≅ PD.lift (PB.ι ⋙ G) hG)
    (a' : PA'.lift (PA.ι ⋙ p₁) hp₁ ⋙ PB'.lift (PA'.ι ⋙ r') hr' ≅ PB'.lift (PA.ι ⋙ G') hG')
    {φ : PB.lift (PA.ι ⋙ F) hF ⋙ PC.lift (PB.ι ⋙ p) hp ⟶
      PA'.lift (PA.ι ⋙ p₁) hp₁ ⋙ PC.lift (PA'.ι ⋙ F₁) hF₁} (hφ : IsIso φ)
    {ψ : PB'.lift (PA'.ι ⋙ r') hr' ⋙ PD.lift (PB'.ι ⋙ F') hF' ⟶
      PC.lift (PA'.ι ⋙ F₁) hF₁ ⋙ PD.lift (PC.ι ⋙ r) hr} (hψ : IsIso ψ)
    {e : PA.ι ⋙ F ⋙ G ⟶ PA.ι ⋙ G' ⋙ F'}
    (he : e = Functor.whiskerRight
      (Functor.whiskerLeft (PB.lift (PA.ι ⋙ F) hF) a.inv ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight φ (PD.lift (PC.ι ⋙ r) hr) ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (PA'.lift (PA.ι ⋙ p₁) hp₁) (inv ψ) ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight a'.hom (PD.lift (PB'.ι ⋙ F') hF'))
      PD.ι) :
    IsIso e := by
  subst he
  exact inferInstanceAs (IsIso (Functor.whiskerRight _ PD.ι))

end CategoryTheory

namespace ClassicalLanglands.ProperComparison.HolonomicInputs

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- Base-change maps that are invertible, for smooth varieties. -/
theorem exists_isBaseChangeMap_of_smoothVariety {X Y W V : SmoothVariety k} (g' : V ⟶ X)
    (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    ∃ e, IsBaseChangeMap.{w} g'.hom f'.hom f.hom g.hom e ∧ IsIso e :=
  (exists_lift (toPoint W) (toPoint Y) (𝟙 W) g ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun γ ⟨hγ₁, hγ₂⟩ =>
  (exists_lift (toPoint W) (toPoint Y) (pullbackFst (toPoint W) (toPoint X))
    (pullbackSnd (toPoint W) (toPoint X) ≫ f) ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun f₁ ⟨hf₁, hf₂⟩ =>
  (exists_lift (toPoint W) (toPoint X) f' g' ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun γ' ⟨hγ'₁, hγ'₂⟩ => by
  let O := I.operations
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let r₁ := pullbackSnd (toPoint W) (toPoint X)
  have hsq : IsPullback (toSchemeHom r₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom r) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hf₂).symm
      (isPullback_pullbackVariety (toPoint W) (toPoint Y)).flip
    rw [show toSchemeHom f₁ ≫ toSchemeHom (pullbackFst (toPoint W) (toPoint Y)) =
        toSchemeHom (pullbackFst (toPoint W) (toPoint X)) from congrArg toSchemeHom hf₁,
      show toSchemeHom f ≫ toSchemeHom (toPoint Y) = toSchemeHom (toPoint X) from
        congrArg toSchemeHom (eq_toPoint (f ≫ toPoint Y))]
    exact (isPullback_pullbackVariety (toPoint W) (toPoint X)).flip
  have hw : γ' ≫ f₁ = f' ≫ γ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hf₁, hγ'₁, Category.assoc, hγ₁, Category.comp_id])
    (by rw [Category.assoc, hf₂, ← Category.assoc, hγ'₂, Category.assoc, hγ₂]
        exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w))
  have hl : IsPullback (toSchemeHom γ') (toSchemeHom f') (toSchemeHom f₁) (toSchemeHom γ) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hw) hsq
    rw [show toSchemeHom γ' ≫ toSchemeHom r₁ = toSchemeHom g' from congrArg toSchemeHom hγ'₂,
      show toSchemeHom γ ≫ toSchemeHom r = toSchemeHom g from congrArg toSchemeHom hγ₂]
    exact h
  have hc : IsClosedImmersion (toSchemeHom γ) := isClosedImmersion_of_comp_eq_id hγ₁
  have hc' : IsClosedImmersion (toSchemeHom γ') := MorphismProperty.of_isPullback hl.flip hc
  let b := (I.exists_isIso_mate_projection f f₁ hf₁ hf₂).choose
  have hb := (I.exists_isIso_mate_projection f f₁ hf₁ hf₂).choose_spec
  let a := (O.pullComp γ r).some ≪≫ eqToIso (congrArg P.holPull hγ₂)
  let a' := (O.pullComp γ' r₁).some ≪≫ eqToIso (congrArg P.holPull hγ'₂)
  let c := (O.pushComp f' γ).some ≪≫ eqToIso (congrArg P.holPush hw.symm) ≪≫
    (O.pushComp γ' f₁).some.symm
  let adjγ := (I.closedAdj γ hc).choose
  let adjγ' := (I.closedAdj γ' hc').choose
  have := P.isIso_holMate (fun f g => I.nonempty_pushComp f g) I.closedAdj γ' f' f₁ γ hl adjγ' adjγ c
  exact ⟨_, ⟨(pullbackVariety (toPoint W) (toPoint Y)).obj,
    (pullbackVariety (toPoint W) (toPoint X)).obj,
    (pullbackVariety (toPoint W) (toPoint Y)).property.1,
    (pullbackVariety (toPoint W) (toPoint Y)).property.2.1,
    (pullbackVariety (toPoint W) (toPoint Y)).property.2.2,
    (pullbackVariety (toPoint W) (toPoint X)).property.1,
    (pullbackVariety (toPoint W) (toPoint X)).property.2.1,
    (pullbackVariety (toPoint W) (toPoint X)).property.2.2,
    (pullbackFst (toPoint W) (toPoint Y)).hom, r.hom, γ.hom, r₁.hom, f₁.hom, γ'.hom,
    isPullback_pullbackVariety (toPoint W) (toPoint Y),
    congrArg (fun m : W ⟶ W => m.hom) hγ₁, congrArg (fun m : W ⟶ Y => m.hom) hγ₂, hsq, hl,
    congrArg (fun m : V ⟶ X => m.hom) hγ'₂,
    P.push f, P.push f₁, P.push f', P.push γ, P.push γ', P.pull g, P.pull g', P.pull r, P.pull r₁,
    P.pull γ, P.pull γ', P.star f, P.star f₁, O.starAdj f, O.starAdj f₁, adjγ, adjγ', a, a', b, c,
    this, rfl⟩, CategoryTheory.isIso_whiskerRight_exchange_comp a a' hb this rfl⟩

include I in
/-- **Every cartesian square has an invertible base-change map.** -/
theorem exists_isBaseChangeMap (Y Y' Y'' Z : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
    [QuasiCompact Y'.hom] [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
    [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
    (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y')
    (h : IsPullback g'.left f'.left f.left g.left) :
    ∃ e, IsBaseChangeMap.{w} g' f' f g e ∧ IsIso e :=
  I.exists_isBaseChangeMap_of_smoothVariety (X := ⟨Y, ‹_›, ‹_›, ‹_›⟩) (Y := ⟨Y', ‹_›, ‹_›, ‹_›⟩)
    (W := ⟨Y'', ‹_›, ‹_›, ‹_›⟩) (V := ⟨Z, ‹_›, ‹_›, ‹_›⟩) (ObjectProperty.homMk g')
    (ObjectProperty.homMk f') (ObjectProperty.homMk f) (ObjectProperty.homMk g) h

end ClassicalLanglands.ProperComparison.HolonomicInputs
