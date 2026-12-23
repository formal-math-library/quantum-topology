import Canon.Lemmas.CategoryTheory.Adjunction.SliceMate
import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections

/-!
# The choices in a base-change map are harmless

Whatever product, adjunctions and comparison isomorphisms are chosen, a base-change map of a
cartesian square of smooth separated schemes of finite type is invertible on holonomic complexes.
For the projection this holds because the slices `{w} × Y` invert every mate as soon as they
invert one.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicInputs.isIso_mate_projection`
* `ClassicalLanglands.ProperComparison.HolonomicInputs.isIso_of_isBaseChangeMap`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k]

/-- Maps into a cartesian square of smooth varieties. -/
theorem exists_lift_of_isPullback {A B C D W : SmoothVariety k} {p₁ : A ⟶ B} {p₂ : A ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D}
    (h : IsPullback (toSchemeHom p₁) (toSchemeHom p₂) (toSchemeHom f) (toSchemeHom g))
    (a : W ⟶ B) (b : W ⟶ C) (hab : a ≫ f = b ≫ g) :
    ∃ l : W ⟶ A, l ≫ p₁ = a ∧ l ≫ p₂ = b := by
  have hab' : toSchemeHom a ≫ toSchemeHom f = toSchemeHom b ≫ toSchemeHom g :=
    congrArg toSchemeHom hab
  have hA : toSchemeHom p₁ ≫ B.obj.hom = A.obj.hom := Over.w p₁.hom
  refine ⟨ObjectProperty.homMk (Over.homMk (h.lift _ _ hab') ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_fst _ _ hab')),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ hab'))⟩
  rw [← hA, ← Category.assoc, h.lift_fst]
  exact Over.w a.hom

variable [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

namespace HolonomicInputs

variable (I : HolonomicInputs P)

include I in
/-- For any presentation of the product some comparison along the projection has invertible
mate. -/
theorem exists_isIso_mate_product {W X Y Pr Q : SmoothVariety k} (f : X ⟶ Y) (q : Pr ⟶ W)
    (p : Pr ⟶ Y) (p₁ : Q ⟶ X) (f₁ : Q ⟶ Pr)
    (hP : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint W))
      (toSchemeHom (toPoint Y)))
    (hQ : IsPullback (toSchemeHom p₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom p)) :
    ∃ b : P.holPull p ⋙ P.holStar f₁ ≅ P.holStar f ⋙ P.holPull p₁,
      IsIso (mateEquiv (I.operations.starAdj f) (I.operations.starAdj f₁)
        (TwoSquare.mk _ _ _ _ b.hom)).natTrans :=
  (exists_lift (toPoint W) (toPoint Y) (pullbackFst (toPoint W) (toPoint X))
    (pullbackSnd (toPoint W) (toPoint X) ≫ f) ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun f₂ ⟨hf₂, hf₂'⟩ =>
  (exists_lift (toPoint W) (toPoint Y) q p ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun ρ ⟨hρ₁, hρ₂⟩ =>
  (exists_lift (toPoint W) (toPoint X) (f₁ ≫ q) p₁
    ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
    fun σ ⟨hσ₁, hσ₂⟩ => by
  let O := I.operations
  have hw : σ ≫ f₂ = f₁ ≫ ρ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hf₂, hσ₁, Category.assoc, hρ₁])
    (by rw [Category.assoc, hf₂', ← Category.assoc, hσ₂, Category.assoc, hρ₂]
        exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext hQ.w))
  have hρ : IsIso ρ :=
    (exists_lift_of_isPullback hP (pullbackFst (toPoint W) (toPoint Y))
      (pullbackSnd (toPoint W) (toPoint Y)) ((eq_toPoint _).trans (eq_toPoint _).symm)).elim
      fun τ ⟨hτ₁, hτ₂⟩ => ⟨τ,
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hP.hom_ext
          (congrArg toSchemeHom (show (ρ ≫ τ) ≫ q = 𝟙 Pr ≫ q by
            rw [Category.assoc, hτ₁, hρ₁, Category.id_comp]))
          (congrArg toSchemeHom (show (ρ ≫ τ) ≫ p = 𝟙 Pr ≫ p by
            rw [Category.assoc, hτ₂, hρ₂, Category.id_comp])))),
        pullbackVariety_hom_ext (by rw [Category.assoc, hρ₁, hτ₁, Category.id_comp])
          (by rw [Category.assoc, hρ₂, hτ₂, Category.id_comp])⟩
  have hσ : IsIso σ :=
    (exists_lift_of_isPullback hQ (pullbackSnd (toPoint W) (toPoint X)) (f₂ ≫ inv ρ) (by
      rw [← hρ₂, Category.assoc, IsIso.inv_hom_id_assoc, hf₂'])).elim
      fun τ ⟨hτ₁, hτ₂⟩ => ⟨τ,
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hQ.hom_ext
          (congrArg toSchemeHom (show (σ ≫ τ) ≫ p₁ = 𝟙 Q ≫ p₁ by
            rw [Category.assoc, hτ₁, hσ₂, Category.id_comp]))
          (congrArg toSchemeHom (show (σ ≫ τ) ≫ f₁ = 𝟙 Q ≫ f₁ by
            rw [Category.assoc, hτ₂, ← Category.assoc, hw, Category.assoc, IsIso.hom_inv_id,
              Category.comp_id, Category.id_comp])))),
        pullbackVariety_hom_ext
          (by rw [Category.assoc, hσ₁, ← Category.assoc, hτ₂, Category.assoc, ← hρ₁,
            IsIso.inv_hom_id_assoc, hf₂, Category.id_comp])
          (by rw [Category.assoc, hσ₂, hτ₁, Category.id_comp])⟩
  have : IsIso (toSchemeHom ρ) := ⟨toSchemeHom (inv ρ),
    congrArg toSchemeHom (IsIso.hom_inv_id ρ), congrArg toSchemeHom (IsIso.inv_hom_id ρ)⟩
  have : IsIso (toSchemeHom σ) := ⟨toSchemeHom (inv σ),
    congrArg toSchemeHom (IsIso.hom_inv_id σ), congrArg toSchemeHom (IsIso.inv_hom_id σ)⟩
  let tρ := (O.nonempty_star_iso_pull ρ).some
  let tσ := (O.nonempty_star_iso_pull σ).some
  have := O.isEquivalence_star ρ
  have := O.isEquivalence_star σ
  have : (O.pull ρ).IsEquivalence := Functor.isEquivalence_of_iso tρ
  have : (O.pull σ).IsEquivalence := Functor.isEquivalence_of_iso tσ
  let b₀ := (I.exists_isIso_mate_projection f f₂ hf₂ hf₂').choose
  have := (I.exists_isIso_mate_projection f f₂ hf₂ hf₂').choose_spec
  exact Adjunction.exists_isIso_mate_hpaste (O.starAdj f) (O.starAdj f₂) (O.starAdj f₁) b₀
    (Functor.isoWhiskerRight tρ.symm _ ≪≫ (O.starComp f₁ ρ).some ≪≫
      eqToIso (congrArg P.holStar hw.symm) ≪≫ (O.starComp σ f₂).some.symm ≪≫
      Functor.isoWhiskerLeft _ tσ)
    ((O.pullComp ρ _).some ≪≫ eqToIso (congrArg P.holPull hρ₂))
    ((O.pullComp σ _).some ≪≫ eqToIso (congrArg P.holPull hσ₂))

include I in
/-- **Along a projection every mate is invertible.** -/
theorem isIso_mate_projection {W X Y Pr Q : SmoothVariety k} (f : X ⟶ Y) (q : Pr ⟶ W)
    (p : Pr ⟶ Y) (p₁ : Q ⟶ X) (f₁ : Q ⟶ Pr)
    (hP : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint W))
      (toSchemeHom (toPoint Y)))
    (hQ : IsPullback (toSchemeHom p₁) (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom p))
    (adj : P.holStar f ⊣ P.holPush f) (adj₁ : P.holStar f₁ ⊣ P.holPush f₁)
    (b : P.holPull p ⋙ P.holStar f₁ ≅ P.holStar f ⋙ P.holPull p₁) :
    IsIso (mateEquiv adj adj₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans := by
  let O := I.operations
  let b₀ := (I.exists_isIso_mate_product f q p p₁ f₁ hP hQ).choose
  have hb₀ : IsIso (mateEquiv (O.starAdj f) (O.starAdj f₁) (TwoSquare.mk _ _ _ _ b₀.hom)).natTrans :=
    (I.exists_isIso_mate_product f q p p₁ f₁ hP hQ).choose_spec
  let φ := (mateEquiv adj adj₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans
  suffices ∀ M, IsIso (φ.app M) from NatIso.isIso_of_isIso_app φ
  intro M
  obtain ⟨C, c₁, c₂, hT⟩ := Pretriangulated.distinguished_cocone_triangle (φ.app M)
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      (isZero_of_shriekPullback_at_points C.property fun x => ?_))
  suffices IsZero ((P.holPull x).obj C) from (holonomicComplexes (point (k := k)).obj).ι.map_isZero this
  exact (exists_lift_of_isPullback hP (toPoint Y ≫ x ≫ q) (𝟙 Y)
    ((eq_toPoint _).trans (eq_toPoint _).symm)).elim fun s ⟨hs₁, hs₂⟩ =>
    (exists_lift_of_isPullback hQ (𝟙 X) (f ≫ s)
      (by rw [Category.assoc, hs₂, Category.comp_id, Category.id_comp])).elim
    fun s' ⟨hs'₁, hs'₂⟩ => by
    have hsq : IsPullback (toSchemeHom s') (toSchemeHom f) (toSchemeHom f₁) (toSchemeHom s) := by
      refine IsPullback.of_right ?_ (congrArg toSchemeHom hs'₂) hQ
      rw [show toSchemeHom s' ≫ toSchemeHom p₁ = 𝟙 _ from congrArg toSchemeHom hs'₁,
        show toSchemeHom s ≫ toSchemeHom p = 𝟙 _ from congrArg toSchemeHom hs₂]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    have hx : (x ≫ p) ≫ s = x := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hP.hom_ext
      (congrArg toSchemeHom (show ((x ≫ p) ≫ s) ≫ q = x ≫ q by
        rw [Category.assoc, hs₁, ← Category.assoc, eq_toPoint ((x ≫ p) ≫ toPoint Y),
          ← eq_toPoint (𝟙 point), Category.id_comp]))
      (congrArg toSchemeHom (show ((x ≫ p) ≫ s) ≫ p = x ≫ p by
        rw [Category.assoc, hs₂, Category.comp_id]))))
    let θ := (O.baseChange s' f f₁ s hsq).some
    let m : P.holStar f ⋙ P.holBang s' ≅ P.holBang s ⋙ P.holStar f₁ :=
      (((O.starAdj f).comp (O.bangAdj s')).ofNatIsoRight θ.symm).leftAdjointUniq
        ((O.bangAdj s).comp (O.starAdj f₁))
    have : IsIso ((P.holPull s).map (φ.app M)) :=
      Adjunction.isIso_map_mate_app_of_isIso adj adj₁ b
        ((O.pullComp s p).some ≪≫ eqToIso (congrArg P.holPull hs₂) ≪≫ (O.pull_id Y).some)
        ((O.pullComp s' p₁).some ≪≫ eqToIso (congrArg P.holPull hs'₁) ≪≫ (O.pull_id X).some)
        (O.bangAdj s) (O.bangAdj s') m (O.starAdj f) (O.starAdj f₁) b₀ hb₀ M
    have hC : IsZero ((P.holPull s).obj C) :=
      Pretriangulated.Triangle.isZero₃_of_isIso₁ _ ((P.holPull s).map_distinguished _ hT) this
    exact ((P.holPull (x ≫ p)).map_isZero hC).of_iso
      (((O.pullComp (x ≫ p) s).some ≪≫ eqToIso (congrArg P.holPull hx)).app C).symm

include I in
/-- Along a projection every mate is invertible, for schemes over the field. -/
theorem isIso_mate_product {Y Y' Y'' Pr Q : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
    [QuasiCompact Y'.hom] [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
    [Smooth Pr.hom] [IsSeparated Pr.hom] [QuasiCompact Pr.hom] [Smooth Q.hom]
    [IsSeparated Q.hom] [QuasiCompact Q.hom] (f : Y ⟶ Y') (q : Pr ⟶ Y'') (p : Pr ⟶ Y')
    (p₁ : Q ⟶ Y) (f₁ : Q ⟶ Pr) (hP : IsPullback q.left p.left Y''.hom Y'.hom)
    (hQ : IsPullback p₁.left f₁.left f.left p.left)
    {hf : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M)}
    {hf₁ : ∀ M, holonomicComplexes Q M → holonomicComplexes Pr ((directImage f₁).obj M)}
    {hp : ∀ M, holonomicComplexes Y' M → holonomicComplexes Pr ((shriekPullback p).obj M)}
    {hp₁ : ∀ M, holonomicComplexes Y M → holonomicComplexes Q ((shriekPullback p₁).obj M)}
    {hs : ∀ M, holonomicComplexes Y' M → holonomicComplexes Y ((starPullback f).obj M)}
    {hs₁ : ∀ M, holonomicComplexes Pr M → holonomicComplexes Q ((starPullback f₁).obj M)}
    (adjf : holonomicRestrict hs ⊣ holonomicRestrict hf)
    (adjf₁ : holonomicRestrict hs₁ ⊣ holonomicRestrict hf₁)
    (b : holonomicRestrict hp ⋙ holonomicRestrict hs₁ ≅
      holonomicRestrict hs ⋙ holonomicRestrict hp₁) :
    IsIso (mateEquiv adjf adjf₁ (TwoSquare.mk _ _ _ _ b.hom)).natTrans :=
  I.isIso_mate_projection (W := ⟨Y'', ‹_›, ‹_›, ‹_›⟩) (X := ⟨Y, ‹_›, ‹_›, ‹_›⟩)
    (Y := ⟨Y', ‹_›, ‹_›, ‹_›⟩) (Pr := ⟨Pr, ‹_›, ‹_›, ‹_›⟩) (Q := ⟨Q, ‹_›, ‹_›, ‹_›⟩)
    (ObjectProperty.homMk f) (ObjectProperty.homMk q) (ObjectProperty.homMk p)
    (ObjectProperty.homMk p₁) (ObjectProperty.homMk f₁) hP hQ adjf adjf₁ b

include I in
/-- **Every base-change map is invertible**, so the choices made in one are harmless. -/
theorem isIso_of_isBaseChangeMap {Y Y' Y'' Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom]
    [QuasiCompact Y'.hom] [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
    [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
    {g' : Z ⟶ Y} {f' : Z ⟶ Y''} {f : Y ⟶ Y'} {g : Y'' ⟶ Y'}
    {e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
      (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f'}
    (h : IsBaseChangeMap.{w} g' f' f g e) : IsIso e :=
  h.elim fun Pr h => h.elim fun Q h => h.elim fun hP₁ h => h.elim fun hP₂ h => h.elim fun hP₃ h
  => h.elim fun hQ₁ h => h.elim fun hQ₂ h => h.elim fun hQ₃ h => h.elim fun q h => h.elim fun p
  h => h.elim fun γ h => h.elim fun p₁ h => h.elim fun f₁ h => h.elim fun γ' h =>
  h.2.2.2.2.2.2.elim fun hf h' => h'.elim fun hf₁ h' => h'.elim fun hf' h' => h'.elim fun hc h'
  => h'.elim fun hc' h' => h'.elim fun hg h' => h'.elim fun hg' h' => h'.elim fun hp h' =>
  h'.elim fun hp₁ h' => h'.elim fun hr h' => h'.elim fun hr' h' => h'.elim fun hs h' => h'.elim
  fun hs₁ h' => h'.elim fun adjf h' => h'.elim fun adjf₁ h' => h'.elim fun adjγ h' => h'.elim
  fun adjγ' h' => h'.elim fun a h' => h'.elim fun a' h' => h'.elim fun b h' => h'.elim fun c h'
  => h'.elim fun hm he => by
    exact CategoryTheory.isIso_whiskerRight_exchange_comp a a'
      (I.isIso_mate_product f q p p₁ f₁ h.1 h.2.2.2.1 adjf adjf₁ b) hm he

end HolonomicInputs

end ClassicalLanglands.ProperComparison
