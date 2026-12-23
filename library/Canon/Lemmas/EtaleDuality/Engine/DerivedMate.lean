import Canon.Lemmas.GeometricCanonicalBasis.DerivedComposition
import Canon.Lemmas.GeometricCanonicalBasis.Mates
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle

/-!
# Units and base change maps of derived adjunctions

Let `G ⊣ F` be an adjunction of abelian categories with `G` exact. It induces an adjunction of
derived categories. We compute its unit, and the base change maps of squares, on complexes. They are
isomorphisms as soon as those for injective objects are, and `G` takes injective objects to acyclic
ones.

## Main results

* `isIso_derivedPlus_unit_app`: the unit.
* `isIso_mate_derivedPlus_app`: base change maps.
-/

open CategoryTheory Limits DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace EtaleDuality

section Unit

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives D] {G : C ⥤ D} {F : D ⥤ C} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.Additive] (adj : G ⊣ F)

/-- The counit of the derived adjunction is the one that defines it. -/
theorem derivedPlus_homEquiv_symm_apply {X : Plus C} {Y : Plus D}
    (φ : X ⟶ F.rightDerivedFunctorPlus.obj Y) : (adj.derivedPlus.homEquiv X Y).symm φ =
      G.mapDerivedPlus.map φ ≫ adj.derivedPlusCounit.app Y := by
  rw [Adjunction.derivedPlus, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The unit of the derived adjunction extends the one of complexes. -/
theorem derivedPlus_unit_app_comp (K : HomotopyCategory.Plus C) :
    adj.derivedPlus.unit.app (Plus.Qh.obj K) ≫
        F.rightDerivedFunctorPlus.map (G.mapDerivedPlusFactors.hom.app K) =
      Plus.Qh.map (adj.mapHomotopyPlus.unit.app K) ≫
        F.rightDerivedFunctorPlusUnit.app (G.mapHomotopyCategoryPlus.obj K) := by
  have h₁ := map_rightDerivedFunctorPlusUnit_comp_derivedPlusCounit adj
    (G.mapHomotopyCategoryPlus.obj K)
  have h₂ := G.mapDerivedPlusFactors.hom.naturality (adj.mapHomotopyPlus.unit.app K)
  have h₃ := congrArg Plus.Qh.map (adj.mapHomotopyPlus.left_triangle_components K)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at h₁ h₂ h₃
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h₃
  refine (adj.derivedPlus.homEquiv_unit _ _ _).symm.trans ((Equiv.eq_symm_apply _).1 ?_)
  refine Eq.trans ?_ (derivedPlus_homEquiv_symm_apply adj _).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (G.mapDerivedPlus.map_comp _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁.symm)
  refine Eq.trans ?_ ((reassoc_of% h₂) _).symm
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h₃.symm)

/-- The unit of the derived adjunction is an isomorphism if the one for injective objects is, and
`G` takes injective objects to objects that are acyclic for `F`. -/
theorem isIso_derivedPlus_unit_app [EnoughInjectives C] [h : PreservesAcyclic G F]
    (h' : ∀ (I : C) [Injective I], IsIso (adj.unit.app I)) (M : Plus C) :
    IsIso (adj.derivedPlus.unit.app M) := by
  let I := (injectiveQh C).objPreimage M
  let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  rw [← NatTrans.isIso_app_iff_of_iso _ ((injectiveQh C).objObjPreimageIso M)]
  have h₁ : IsIso (F.rightDerivedFunctorPlusUnit.app (G.mapHomotopyCategoryPlus.obj K)) := h.isIso I
  have h₂ : IsIso (adj.mapHomotopyPlus.unit.app K) := by
    have (n : ℤ) : IsIso ((adj.mapComplexes.unit.app K.obj.as).f n) := h' (K.obj.as.X n)
    have := HomologicalComplex.Hom.isIso_of_components (adj.mapComplexes.unit.app K.obj.as)
    have : IsIso ((HomotopyCategory.Plus.ι C).map (adj.mapHomotopyPlus.unit.app K)) :=
      Functor.map_isIso (HomotopyCategory.quotient C (.up ℤ)) (adj.mapComplexes.unit.app K.obj.as)
    exact isIso_of_fully_faithful (HomotopyCategory.Plus.ι C) _
  have h₃ := derivedPlus_unit_app_comp adj K
  have h₄ : IsIso (adj.derivedPlus.unit.app (Plus.Qh.obj K) ≫
      F.rightDerivedFunctorPlus.map (G.mapDerivedPlusFactors.hom.app K)) :=
    (congrArg IsIso h₃).mpr (IsIso.comp_isIso' (Functor.map_isIso _ _) h₁)
  exact (isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map
    (G.mapDerivedPlusFactors.hom.app K))).1 h₄

end Unit

section Mate

/-- Two squares with a common side, one of them inverted. -/
theorem comp_eq_of_comp_inv {T : Type*} [Category* T] {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z Z' : T} {a : X₁ ⟶ X₂}
    {b : X₂ ⟶ X₃} {c : X₃ ⟶ Z} {i : Y₃ ≅ Z} {s : X₁ ⟶ Z'} {j : Y₁ ≅ Z'} {t : Z' ⟶ Z} {a' : Y₁ ⟶ Y₂}
    {b' : Y₂ ⟶ Y₃} (h₁ : a ≫ b ≫ c = s ≫ t) (h₂ : a' ≫ b' ≫ i.hom = j.hom ≫ t) :
    a ≫ b ≫ c ≫ i.inv = (s ≫ j.inv) ≫ a' ≫ b' := by
  rw [← cancel_mono i.hom]
  simp [h₁, h₂]

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B'] [Abelian A]
  [Abelian A'] [Abelian B] [Abelian B'] {L' : A ⥤ A'} {R' : A' ⥤ A} {L : B ⥤ B'} {R : B' ⥤ B}
  (adj' : L' ⊣ R') (adj : L ⊣ R) {P : A ⥤ B} {P' : A' ⥤ B'} {H : A' ⥤ B} (e : R' ⋙ P ≅ H)
  (e' : P' ⋙ R ≅ H)
  [L'.Additive] [R'.Additive] [L.Additive] [R.Additive] [P.Additive] [P'.Additive] [H.Additive]

/-- The base change map for complexes up to homotopy. -/
def mateMap (K : HomotopyCategory.Plus A) :
    L.mapHomotopyCategoryPlus.obj (P.mapHomotopyCategoryPlus.obj K) ⟶
      P'.mapHomotopyCategoryPlus.obj (L'.mapHomotopyCategoryPlus.obj K) :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map
    ((NatTrans.mapHomologicalComplex (mate adj' adj (e ≪≫ e'.symm).hom) (.up ℤ)).app K.obj.as))

theorem unit_app_comp_map_mateMap (K : HomotopyCategory.Plus A) :
    adj.mapHomotopyPlus.unit.app (P.mapHomotopyCategoryPlus.obj K) ≫
        R.mapHomotopyCategoryPlus.map (mateMap adj' adj e e' K) =
      P.mapHomotopyCategoryPlus.map (adj'.mapHomotopyPlus.unit.app K) ≫
        (Functor.mapHomotopyCategoryPlusCompIso e ≪≫
          (Functor.mapHomotopyCategoryPlusCompIso e').symm).hom.app
            (L'.mapHomotopyCategoryPlus.obj K) := by
  apply ObjectProperty.hom_ext
  refine ((HomotopyCategory.quotient _ (.up ℤ)).map_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient _ (.up ℤ)).map_comp _ _))
  ext n
  exact unit_app_comp_map_mate_app adj' adj (e ≪≫ e'.symm).hom (K.obj.as.X n)

variable [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  [HasDerivedCategory B'] [EnoughInjectives A] [EnoughInjectives A'] [EnoughInjectives B']
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L'] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [R'.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

/-- The isomorphism of right derived functors for the two sides of a square extends the one of
complexes. -/
theorem unit_comp_square (K : HomotopyCategory.Plus A') :
    P.rightDerivedFunctorPlusUnit.app (R'.mapHomotopyCategoryPlus.obj K) ≫
        P.rightDerivedFunctorPlus.map (R'.rightDerivedFunctorPlusUnit.app K) ≫
          (rightDerivedFunctorPlusComp e ≪≫ (rightDerivedFunctorPlusComp e').symm).hom.app
            (Plus.Qh.obj K) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso e ≪≫
          (Functor.mapHomotopyCategoryPlusCompIso e').symm).hom.app K) ≫
        R.rightDerivedFunctorPlusUnit.app (P'.mapHomotopyCategoryPlus.obj K) ≫
          R.rightDerivedFunctorPlus.map (P'.rightDerivedFunctorPlusUnit.app K) := by
  have h₁ := isCompExtension_rightDerivedFunctorPlusComp e K
  have h₂ := isCompExtension_rightDerivedFunctorPlusComp e' K
  refine Eq.trans ?_ (congrArg (· ≫ _) (Plus.Qh.map_comp _ _).symm)
  exact comp_eq_of_comp_inv (i := (rightDerivedFunctorPlusComp e').app (Plus.Qh.obj K))
    (j := Plus.Qh.mapIso ((Functor.mapHomotopyCategoryPlusCompIso e').app K)) h₁ h₂

/-- The base change map of derived functors extends the one of complexes. -/
theorem mate_derivedPlus_app_comp (K : HomotopyCategory.Plus A) :
    L.mapDerivedPlus.map (P.rightDerivedFunctorPlusUnit.app K) ≫
        (mate adj'.derivedPlus adj.derivedPlus (rightDerivedFunctorPlusComp e ≪≫
          (rightDerivedFunctorPlusComp e').symm).hom).app (Plus.Qh.obj K) ≫
          P'.rightDerivedFunctorPlus.map (L'.mapDerivedPlusFactors.hom.app K) =
      L.mapDerivedPlusFactors.hom.app (P.mapHomotopyCategoryPlus.obj K) ≫
        Plus.Qh.map (mateMap adj' adj e e' K) ≫
          P'.rightDerivedFunctorPlusUnit.app (L'.mapHomotopyCategoryPlus.obj K) := by
  let σ := (rightDerivedFunctorPlusComp e ≪≫ (rightDerivedFunctorPlusComp e').symm).hom
  let θ := L'.mapDerivedPlusFactors.hom.app K
  have h₁ := adj.derivedPlus.unit.naturality (P.rightDerivedFunctorPlusUnit.app K)
  have h₂ := unit_app_comp_map_mate_app adj'.derivedPlus adj.derivedPlus σ (Plus.Qh.obj K)
  have h₃ := σ.naturality θ
  have h₄ := congrArg P.rightDerivedFunctorPlus.map (derivedPlus_unit_app_comp adj' K)
  have h₅ := P.rightDerivedFunctorPlusUnit.naturality (adj'.mapHomotopyPlus.unit.app K)
  have h₆ := unit_comp_square e e' (L'.mapHomotopyCategoryPlus.obj K)
  have h₇ := derivedPlus_unit_app_comp adj (P.mapHomotopyCategoryPlus.obj K)
  have h₈ := R.rightDerivedFunctorPlusUnit.naturality (mateMap adj' adj e e' K)
  have h₉ := congrArg Plus.Qh.map (unit_app_comp_map_mateMap adj' adj e e' K)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at *
  rw [Functor.map_comp, Functor.map_comp] at h₄ h₉
  apply (adj.derivedPlus.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Functor.map_comp]
  rw [← reassoc_of% h₁, reassoc_of% h₂, ← h₃, reassoc_of% h₄, ← reassoc_of% h₅, h₆,
    reassoc_of% h₇, ← reassoc_of% h₈, reassoc_of% h₉]

/-- The base change map of derived functors is an isomorphism if the one for injective objects is,
and `L'` takes injective objects to objects that are acyclic for `P'`. -/
theorem isIso_mate_derivedPlus_app [h : PreservesAcyclic L' P']
    (h' : ∀ (I : A) [Injective I], IsIso ((mate adj' adj (e ≪≫ e'.symm).hom).app I)) (M : Plus A) :
    IsIso ((mate adj'.derivedPlus adj.derivedPlus (rightDerivedFunctorPlusComp e ≪≫
      (rightDerivedFunctorPlusComp e').symm).hom).app M) := by
  let I := (injectiveQh A).objPreimage M
  let K := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I
  rw [← NatTrans.isIso_app_iff_of_iso _ ((injectiveQh A).objObjPreimageIso M)]
  have h₁ : IsIso (P'.rightDerivedFunctorPlusUnit.app (L'.mapHomotopyCategoryPlus.obj K)) :=
    h.isIso I
  have h₂ : IsIso (P.rightDerivedFunctorPlusUnit.app K) := inferInstance
  have h₃ : IsIso (mateMap adj' adj e e' K) := by
    let f := (NatTrans.mapHomologicalComplex (mate adj' adj (e ≪≫ e'.symm).hom) (.up ℤ)).app
      K.obj.as
    have (n : ℤ) : IsIso (f.f n) := h' (K.obj.as.X n)
    have := HomologicalComplex.Hom.isIso_of_components f
    have : IsIso ((HomotopyCategory.Plus.ι B').map (mateMap adj' adj e e' K)) :=
      Functor.map_isIso (HomotopyCategory.quotient B' (.up ℤ)) f
    exact isIso_of_fully_faithful (HomotopyCategory.Plus.ι B') _
  have h₄ := (congrArg IsIso (mate_derivedPlus_app_comp adj' adj e e' K)).mpr
    (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (Functor.map_isIso _ _) h₁))
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h₄)

end Mate

end EtaleDuality
