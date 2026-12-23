/-
Transformations between functors out of a bicolimit of presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Isomorphisms
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors

/-!
# A bicolimit classifies transformations

The 2-cells of the bicategory of presentable linear categories are isomorphisms.  With the
category of arrows of the target as target, a bicolimit classifies all transformations between
cocontinuous linear functors out of its apex.

* `FactorizationHomology.Bridge.arrowTarget E`: the category of arrows of `E`.
* `FactorizationHomology.Bridge.existsUnique_natTrans_of_restrictions`
-/

open CategoryTheory Limits Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable

variable {k : Type w} [CommRing k]

/-- The arrows of a locally presentable category form a locally presentable category. -/
theorem isLocallyPresentable_composableArrows (E : Type (w + 1)) [Category.{w} E]
    [IsLocallyPresentable.{w} E] : IsLocallyPresentable.{w} (ComposableArrows E 1) := by
  have := Canon.hasLimitsOfSize_of_isLocallyPresentable E
  have : HasPullbacks E := inferInstance
  exact ((opOpEquivalence (ULiftHom.{w} (ULift.{w} (Fin 2)))).trans
    (ULiftHomULiftCategory.equiv.{w, w} (Fin 2)).symm).congrLeft (E := E) |>.isLocallyPresentable

/-- The category of arrows of a presentable linear category. -/
def arrowTarget (E : PresentableLinearCategory.{w, w, w + 1} k) :
    PresentableLinearCategory.{w, w, w + 1} k where
  carrier := ComposableArrows E.carrier 1
  isLocallyPresentable := isLocallyPresentable_composableArrows E.carrier

variable {E : PresentableLinearCategory.{w, w, w + 1} k}

/-- The functor to arrows that a transformation is. -/
def toArrows {C : Type*} [Category C] {G H : C ⥤ E.carrier} (θ : G ⟶ H) :
    C ⥤ (arrowTarget E).carrier where
  obj x := ComposableArrows.mk₁ (θ.app x)
  map f := ComposableArrows.homMk₁ (G.map f) (H.map f) (θ.naturality f).symm
  map_id x := ComposableArrows.hom_ext₁ (G.map_id x) (H.map_id x)
  map_comp f g := ComposableArrows.hom_ext₁ (G.map_comp f g) (H.map_comp f g)

variable {C : PresentableLinearCategory.{w, w, w + 1} k}

/-- The cocontinuous linear functor to arrows that a transformation is. -/
def arrowHom {G H : C ⟶ E} (θ : G.functor ⟶ H.functor) : C ⟶ arrowTarget E where
  functor := toArrows θ
  additive := ⟨fun {_ _ f g} => by
    have := G.additive
    have := H.additive
    exact ComposableArrows.hom_ext₁ (G.functor.map_add (f := f) (g := g))
      (H.functor.map_add (f := f) (g := g))⟩
  linear := by
    have := G.linear
    have := H.linear
    exact ⟨fun f r => ComposableArrows.hom_ext₁ (G.functor.map_smul r f)
      (H.functor.map_smul r f)⟩
  preservesColimits := ⟨fun {K} _ => by
    have := G.preservesColimits
    have := H.preservesColimits
    refine preservesColimitsOfShape_of_evaluation _ K fun i => ?_
    fin_cases i
    · exact inferInstanceAs (PreservesColimitsOfShape K G.functor)
    · exact inferInstanceAs (PreservesColimitsOfShape K H.functor)⟩

/-- Evaluation of arrows at one end, as a cocontinuous linear functor. -/
def arrowEnd (E : PresentableLinearCategory.{w, w, w + 1} k) (i : Fin 2) : arrowTarget E ⟶ E :=
  haveI : HasColimitsOfSize.{w, w} E.carrier :=
    Canon.hasColimitsOfSize_of_isLocallyPresentable.{w, w + 1} E.carrier
  { functor := (evaluation _ E.carrier).obj i
    additive := ⟨fun {_ _ _ _} => rfl⟩
    linear := ⟨fun _ _ => rfl⟩
    preservesColimits := ⟨fun {K} _ =>
      have : HasColimitsOfShape K E.carrier := inferInstance
      (inferInstance : PreservesColimitsOfShape K ((evaluation (Fin (1 + 1)) E.carrier).obj i))⟩ }

variable {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D : PresentableLinearCategory.{w, w, w + 1} k} {σ : F ⟶ constPseudofunctor _ D}

/-- A compatible family of transformations between the restrictions of two functors out of the
apex of a bicolimit comes from exactly one transformation. -/
theorem existsUnique_natTrans_of_restrictions (hσ : Canon.IsBicolimit σ) {φ ψ : D ⟶ E}
    (θ : ∀ i : J, (σ.app ⟨i⟩).functor ⋙ φ.functor ⟶ (σ.app ⟨i⟩).functor ⋙ ψ.functor)
    (hθ : ∀ {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier),
      (θ j).app ((push F f).obj X) ≫ ψ.functor.map ((natIso σ f).hom.app X) =
        φ.functor.map ((natIso σ f).hom.app X) ≫ (θ i).app X) :
    ∃! η : φ.functor ⟶ ψ.functor,
      ∀ (i : J) (X : (F.obj ⟨i⟩).carrier),
        η.app ((σ.app ⟨i⟩).functor.obj X) = (θ i).app X := by
  refine existsUnique_of_exists_of_unique ?_ fun η η' hη hη' => ?_
  · let leg (i : J) : F.obj ⟨i⟩ ⟶ arrowTarget E :=
      arrowHom (G := σ.app ⟨i⟩ ≫ φ) (H := σ.app ⟨i⟩ ≫ ψ) (θ i)
    let iso {i j : J} (f : i ⟶ j) : push F f ⋙ (leg j).functor ≅ (leg i).functor :=
      NatIso.ofComponents
        (fun X => ComposableArrows.isoMk₁ (φ.functor.mapIso ((natIso σ f).app X))
          (ψ.functor.mapIso ((natIso σ f).app X)) (hθ f X))
        fun {X Y} g => by
          refine ComposableArrows.hom_ext₁ ?_ ?_
          · exact (φ.functor.map_comp _ _).symm.trans
              ((congrArg φ.functor.map ((natIso σ f).hom.naturality g)).trans
                (φ.functor.map_comp _ _))
          · exact (ψ.functor.map_comp _ _).symm.trans
              ((congrArg ψ.functor.map ((natIso σ f).hom.naturality g)).trans
                (ψ.functor.map_comp _ _))
    let τ : F ⟶ constPseudofunctor _ (arrowTarget E) := mkCocone leg iso
      (fun i X => ComposableArrows.hom_ext₁ (congrArg φ.functor.map (natIso_id σ i X))
        (congrArg ψ.functor.map (natIso_id σ i X)))
      fun f g X => ComposableArrows.hom_ext₁
        ((congrArg φ.functor.map (natIso_comp σ f g X)).trans (by simp; rfl))
        ((congrArg ψ.functor.map (natIso_comp σ f g X)).trans (by simp; rfl))
    obtain ⟨Φ, e, he⟩ := exists_factor hσ τ
    let c (n : Fin 2) (i : J) : (σ.app ⟨i⟩).functor ⋙ (Φ ≫ arrowEnd E n).functor ≅
        (leg i).functor ⋙ (arrowEnd E n).functor :=
      Functor.isoWhiskerRight (e i) ((evaluation _ _).obj n)
    obtain ⟨a, ha, -⟩ := existsUnique_iso_of_restrictions hσ (φ := Φ ≫ arrowEnd E 0) (ψ := φ)
      (c 0) fun {i j} f X => by
        have h := he f X
        rw [show (natIso τ f).hom.app X = (iso f).hom.app X from natIso_mkCocone _ _ _ _ f X] at h
        exact congrArg (fun u => u.app (0 : Fin 2)) h
    obtain ⟨b, hb, -⟩ := existsUnique_iso_of_restrictions hσ (φ := Φ ≫ arrowEnd E 1) (ψ := ψ)
      (c 1) fun {i j} f X => by
        have h := he f X
        rw [show (natIso τ f).hom.app X = (iso f).hom.app X from natIso_mkCocone _ _ _ _ f X] at h
        exact congrArg (fun u => u.app (1 : Fin 2)) h
    refine ⟨a.inv ≫ Functor.whiskerLeft Φ.functor
      ((evaluation _ _).map (homOfLE (Fin.zero_le (1 : Fin 2)))) ≫ b.hom, fun i X => ?_⟩
    refine (cancel_epi (a.hom.app ((σ.app ⟨i⟩).functor.obj X))).1 ?_
    refine (Iso.hom_inv_id_app_assoc a _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hb i X)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (θ i).app X) (ha i X).symm)
    exact (((e i).hom.app X).naturality (homOfLE (Fin.zero_le (1 : Fin 2))))
  · let c (i : J) : (σ.app ⟨i⟩).functor ⋙ (arrowHom η).functor ≅
        (σ.app ⟨i⟩).functor ⋙ (arrowHom η').functor :=
      NatIso.ofComponents (fun X => ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _)
        (show η.app _ ≫ 𝟙 _ = 𝟙 _ ≫ η'.app _ by rw [hη i X, hη' i X]; simp))
        fun {X Y} g => ComposableArrows.hom_ext₁
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
    obtain ⟨a, ha, -⟩ := existsUnique_iso_of_restrictions hσ (φ := arrowHom η) (ψ := arrowHom η') c
      fun {i j} f X => ComposableArrows.hom_ext₁
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    have key (n : Fin 2) (u : (arrowHom η).functor ⋙ (arrowEnd E n).functor ≅
        (arrowHom η).functor ⋙ (arrowEnd E n).functor)
        (hu : ∀ i X, u.hom.app ((σ.app ⟨i⟩).functor.obj X) = 𝟙 _) : u = Iso.refl _ :=
      (existsUnique_iso_of_restrictions hσ (φ := arrowHom η ≫ arrowEnd E n)
        (ψ := arrowHom η ≫ arrowEnd E n) (fun i => Iso.refl _) fun {i j} f X => by simp).unique hu
        fun i X => rfl
    have h₀ := key 0 (Functor.isoWhiskerRight a ((evaluation _ _).obj (0 : Fin 2)))
      fun i X => (congrArg (fun u => u.app (0 : Fin 2)) (ha i X)).trans rfl
    have h₁ := key 1 (Functor.isoWhiskerRight a ((evaluation _ _).obj (1 : Fin 2)))
      fun i X => (congrArg (fun u => u.app (1 : Fin 2)) (ha i X)).trans rfl
    ext X
    have e₀ : (a.hom.app X).app (0 : Fin 2) = 𝟙 _ := congrArg (fun u => u.hom.app X) h₀
    have e₁ : (a.hom.app X).app (1 : Fin 2) = 𝟙 _ := congrArg (fun u => u.hom.app X) h₁
    have h := (a.hom.app X).naturality (homOfLE (Fin.zero_le (1 : Fin 2)))
    rw [e₀, e₁] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end FactorizationHomology.Bridge

end
