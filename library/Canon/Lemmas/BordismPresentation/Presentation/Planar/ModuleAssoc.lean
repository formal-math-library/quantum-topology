/-
The slide of a torus is a map of modules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TwistNatural
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The slide is a map of modules

When a Frobeniusator is a map of modules, so is the slide of a torus through a multiplication
which it makes: sliding after acting is sliding twice before acting, up to a comparison of the
tori.  Hence a loop at the end of a slid torus commutes with the action.

## Main results

* `Planar.slide_coherent`: sliding after acting is sliding twice before acting.
* `Planar.mapped_slide_loop_coherent`: a loop of a slid torus is carried by the action.
* `Planar.carries_pairEndLoop`: in a ribbon object, `iotaR` carries a loop at the target of the
  torus on the second input to a cell which the multiplication on the left carries.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Planar

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {x y z t : B} {m : y ⟶ x} {d : x ⟶ y}
  {d₁ : y ⟶ z} {n₁ n₂ : z ⟶ y} {D₁ : z ⟶ t} {N₁ M M' : t ⟶ z}
  (F : d₁ ≫ n₂ ≅ m ≫ d) (a : n₂ ≫ m ≅ n₁ ≫ m) (LF : D₁ ≫ M ≅ n₁ ≫ d₁)
  (La : M ≫ n₁ ≅ N₁ ≫ n₁) (σ : M' ≫ n₁ ≅ N₁ ≫ n₂) (ω : M' ≫ n₂ ≅ M ≫ n₂)
  (ξ : D₁ ≫ M' ⟶ n₂ ≫ d₁)

/-- The slide made of a Frobeniusator and an action. -/
def moduleSlide : m ≫ d ≫ m ≅ (d₁ ≫ n₁) ≫ m :=
  (α_ m d m).symm ≪≫ whiskerRightIso F.symm m ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso d₁ a ≪≫
    (α_ _ _ _).symm

/-- The comparison of the torus before and after the action. -/
def slideShift : (D₁ ≫ N₁) ≫ n₂ ⟶ n₂ ≫ d₁ ≫ n₁ :=
  𝟙 _ ⊗≫ D₁ ◁ σ.inv ⊗≫ ξ ▷ n₁ ⊗≫ 𝟙 _

variable {F a LF La σ ω ξ}
  (hξ : 𝟙 (D₁ ≫ M' ≫ n₂) ⊗≫ ξ ▷ n₂ ⊗≫ n₂ ◁ F.hom ⊗≫ a.hom ▷ d ⊗≫ 𝟙 (n₁ ≫ m ≫ d) =
    𝟙 _ ⊗≫ D₁ ◁ ω.hom ⊗≫ LF.hom ▷ n₂ ⊗≫ n₁ ◁ F.hom ⊗≫ 𝟙 _)
  (hP : 𝟙 (M' ≫ n₂ ≫ m) ⊗≫ M' ◁ a.hom ⊗≫ σ.hom ▷ m ⊗≫ N₁ ◁ a.hom ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ m) =
    𝟙 _ ⊗≫ ω.hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La.hom ▷ m ⊗≫ 𝟙 _)

include hξ hP

/-- **Sliding after acting is sliding twice before acting.** -/
theorem slide_coherent :
    𝟙 ((n₁ ≫ m) ≫ d ≫ m) ⊗≫ a.inv ▷ (d ≫ m) ⊗≫ n₂ ◁ (moduleSlide F a).hom ⊗≫
        𝟙 ((n₂ ≫ d₁ ≫ n₁) ≫ m) =
      𝟙 _ ⊗≫ n₁ ◁ (moduleSlide F a).hom ⊗≫ (moduleSlide LF La).hom ▷ m ⊗≫
        (D₁ ≫ N₁) ◁ a.inv ⊗≫ slideShift σ ξ ▷ m ⊗≫ 𝟙 _ := by
  have hξ' : 𝟙 ((n₁ ≫ m) ≫ d) ⊗≫ a.inv ▷ d ⊗≫ n₂ ◁ F.inv ⊗≫ 𝟙 (n₂ ≫ d₁ ≫ n₂) =
      𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ ω.inv ⊗≫ ξ ▷ n₂ ⊗≫ 𝟙 _ := by
    symm
    calc _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ ω.inv ⊗≫
          (𝟙 (D₁ ≫ M' ≫ n₂) ⊗≫ ξ ▷ n₂ ⊗≫ n₂ ◁ (F.hom ≫ F.inv) ⊗≫
            𝟙 (n₂ ≫ d₁ ≫ n₂)) ⊗≫ 𝟙 _ := by rw [F.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ ω.inv ⊗≫ ξ ▷ n₂ ⊗≫ n₂ ◁ F.hom ⊗≫
          (a.hom ≫ a.inv) ▷ d ⊗≫ n₂ ◁ F.inv ⊗≫ 𝟙 _ := by rw [a.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ ω.inv ⊗≫
          (𝟙 (D₁ ≫ M' ≫ n₂) ⊗≫ ξ ▷ n₂ ⊗≫ n₂ ◁ F.hom ⊗≫ a.hom ▷ d ⊗≫
            𝟙 (n₁ ≫ m ≫ d)) ⊗≫ a.inv ▷ d ⊗≫ n₂ ◁ F.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ (ω.inv ≫ ω.hom) ⊗≫ LF.hom ▷ n₂ ⊗≫
          n₁ ◁ F.hom ⊗≫ a.inv ▷ d ⊗≫ n₂ ◁ F.inv ⊗≫ 𝟙 _ := by rw [hξ]; bicategory
      _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ⊗≫ (LF.inv ≫ LF.hom) ▷ n₂ ⊗≫ n₁ ◁ F.hom ⊗≫ a.inv ▷ d ⊗≫
          n₂ ◁ F.inv ⊗≫ 𝟙 _ := by rw [ω.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ n₁ ◁ (F.inv ≫ F.hom) ⊗≫ a.inv ▷ d ⊗≫ n₂ ◁ F.inv ⊗≫ 𝟙 _ := by
          rw [LF.inv_hom_id]; bicategory
      _ = _ := by rw [F.inv_hom_id]; bicategory
  have hP' : 𝟙 (M ≫ n₂ ≫ m) ⊗≫ M ◁ a.hom ⊗≫ La.hom ▷ m ⊗≫ N₁ ◁ a.inv ⊗≫ σ.inv ▷ m ⊗≫
      𝟙 (M' ≫ n₁ ≫ m) = 𝟙 _ ⊗≫ ω.inv ▷ m ⊗≫ M' ◁ a.hom ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (ω.inv ≫ ω.hom) ▷ m ⊗≫ M ◁ a.hom ⊗≫ La.hom ▷ m ⊗≫ N₁ ◁ a.inv ⊗≫
          σ.inv ▷ m ⊗≫ 𝟙 _ := by rw [ω.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ ω.inv ▷ m ⊗≫ (𝟙 (M' ≫ n₂ ≫ m) ⊗≫ ω.hom ▷ m ⊗≫ M ◁ a.hom ⊗≫ La.hom ▷ m ⊗≫
          𝟙 (N₁ ≫ n₁ ≫ m)) ⊗≫ N₁ ◁ a.inv ⊗≫ σ.inv ▷ m ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ω.inv ▷ m ⊗≫ M' ◁ a.hom ⊗≫ σ.hom ▷ m ⊗≫ N₁ ◁ (a.hom ≫ a.inv) ⊗≫
          σ.inv ▷ m ⊗≫ 𝟙 _ := by rw [← hP]; bicategory
      _ = 𝟙 _ ⊗≫ ω.inv ▷ m ⊗≫ M' ◁ a.hom ⊗≫ (σ.hom ≫ σ.inv) ▷ m ⊗≫ 𝟙 _ := by
          rw [a.hom_inv_id]; bicategory
      _ = _ := by rw [σ.hom_inv_id]; bicategory
  symm
  calc _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ▷ m ⊗≫ ((n₁ ≫ d₁) ◁ a.hom ≫ LF.inv ▷ (n₁ ≫ m)) ⊗≫
        D₁ ◁ La.hom ▷ m ⊗≫ (D₁ ≫ N₁) ◁ a.inv ⊗≫ D₁ ◁ σ.inv ▷ m ⊗≫ ξ ▷ (n₁ ≫ m) ⊗≫ 𝟙 _ := by
        simp only [moduleSlide, slideShift, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ▷ m ⊗≫ LF.inv ▷ (n₂ ≫ m) ⊗≫
        D₁ ◁ (𝟙 (M ≫ n₂ ≫ m) ⊗≫ M ◁ a.hom ⊗≫ La.hom ▷ m ⊗≫ N₁ ◁ a.inv ⊗≫ σ.inv ▷ m ⊗≫
          𝟙 (M' ≫ n₁ ≫ m)) ⊗≫ ξ ▷ (n₁ ≫ m) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ F.inv ▷ m ⊗≫ LF.inv ▷ (n₂ ≫ m) ⊗≫ D₁ ◁ ω.inv ▷ m ⊗≫
        ((D₁ ≫ M') ◁ a.hom ≫ ξ ▷ (n₁ ≫ m)) ⊗≫ 𝟙 _ := by rw [hP']; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((n₁ ≫ m) ≫ d) ⊗≫ n₁ ◁ F.inv ⊗≫ LF.inv ▷ n₂ ⊗≫ D₁ ◁ ω.inv ⊗≫ ξ ▷ n₂ ⊗≫
          𝟙 (n₂ ≫ d₁ ≫ n₂)) ▷ m ⊗≫ (n₂ ≫ d₁) ◁ a.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [← hξ']
        simp only [moduleSlide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

/-- **A loop at the end of a slid torus commutes with the action.** -/
theorem slide_loop_coherent (ℓ : 𝟙 y ⟶ 𝟙 y) (ℓ₁ : 𝟙 z ⟶ 𝟙 z)
    (hℓ : inLoop ℓ₁ n₂ = outLoop n₂ ℓ) :
    (α_ n₂ m (d ≫ m)).hom ≫ n₂ ◁ ((moduleSlide F a).hom ≫ outLoop (d₁ ≫ n₁) ℓ ▷ m ≫
        (moduleSlide F a).inv) ≫ (α_ n₂ m (d ≫ m)).inv ≫ a.hom ▷ (d ≫ m) =
      a.hom ▷ (d ≫ m) ≫ (α_ n₁ m (d ≫ m)).hom ≫ n₁ ◁ (moduleSlide F a).hom ≫
        (α_ n₁ (d₁ ≫ n₁) m).inv ≫
        ((moduleSlide LF La).hom ≫ outLoop (D₁ ≫ N₁) ℓ₁ ▷ n₁ ≫ (moduleSlide LF La).inv) ▷ m ≫
        (α_ n₁ (d₁ ≫ n₁) m).hom ≫ n₁ ◁ (moduleSlide F a).inv ≫ (α_ n₁ m (d ≫ m)).inv := by
  let P₁ : (n₁ ≫ m) ≫ d ≫ m ≅ ((D₁ ≫ N₁) ≫ n₁) ≫ m :=
    α_ _ _ _ ≪≫ whiskerLeftIso n₁ (moduleSlide F a) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (moduleSlide LF La) m
  let P₂ : (n₁ ≫ m) ≫ d ≫ m ≅ (n₂ ≫ d₁ ≫ n₁) ≫ m :=
    whiskerRightIso a.symm (d ≫ m) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso n₂ (moduleSlide F a) ≪≫
      (α_ _ _ _).symm
  let X : ((D₁ ≫ N₁) ≫ n₁) ≫ m ⟶ (n₂ ≫ d₁ ≫ n₁) ≫ m :=
    𝟙 _ ⊗≫ (D₁ ≫ N₁) ◁ a.inv ⊗≫ slideShift σ ξ ▷ m ⊗≫ 𝟙 _
  have hX : P₁.hom ≫ X = P₂.hom := by
    have h := slide_coherent hξ hP
    simp only [P₁, P₂, X, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    refine (Eq.trans ?_ h.symm).trans ?_ <;> bicategory
  have hnat : outLoop (D₁ ≫ N₁) ℓ₁ ▷ n₁ ▷ m ≫ X = X ≫ outLoop (n₂ ≫ d₁ ≫ n₁) ℓ ▷ m := by
    have e₁ := outLoop_natural (slideShift σ ξ) ℓ
    rw [outLoop_comp₂ (D₁ ≫ N₁) n₂, ← hℓ, ← outLoop_whiskerRight] at e₁
    calc _ = 𝟙 _ ⊗≫ (outLoop (D₁ ≫ N₁) ℓ₁ ▷ (n₁ ≫ m) ≫ (D₁ ≫ N₁) ◁ a.inv) ⊗≫
          slideShift σ ξ ▷ m ⊗≫ 𝟙 _ := by simp only [X]; bicategory
      _ = 𝟙 _ ⊗≫ (D₁ ≫ N₁) ◁ a.inv ⊗≫
          (outLoop (D₁ ≫ N₁) ℓ₁ ▷ n₂ ≫ slideShift σ ξ) ▷ m ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = _ := by rw [e₁]; simp only [X]; bicategory
  have hX' : X = P₁.inv ≫ P₂.hom := by rw [← hX, Iso.inv_hom_id_assoc]
  have key : P₂.hom ≫ outLoop (n₂ ≫ d₁ ≫ n₁) ℓ ▷ m ≫ P₂.inv =
      P₁.hom ≫ outLoop (D₁ ≫ N₁) ℓ₁ ▷ n₁ ▷ m ≫ P₁.inv := by
    rw [hX'] at hnat
    simp only [Category.assoc] at hnat
    rw [← cancel_epi P₁.inv, ← reassoc_of% hnat]
    simp
  rw [← cancel_epi (a.inv ▷ (d ≫ m)), inv_hom_whiskerRight_assoc]
  simp only [P₁, P₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    outLoop_comp₂ n₂] at key
  refine Eq.trans ?_ (Eq.trans key ?_) <;> bicategory

end Abstract

section Mapped

variable {B : Type u} [Bicategory.{w, v} B]

section Map

variable {C : Type*} [Bicategory C] (P : B ⥤ᵖ C) {x y z : B} {m : y ⟶ x} {d : x ⟶ y}
  {d₁ : y ⟶ z} {n₁ n₂ : z ⟶ y} (F : d₁ ≫ n₂ ≅ m ≫ d) (a : n₂ ≫ m ≅ n₁ ≫ m)

/-- A seam, or an associator, carried by a pseudofunctor between the composites. -/
abbrev mapSquareIso {y' : B} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ y'} {g' : y' ⟶ z}
    (i : f ≫ g ≅ f' ≫ g') : P.map f ≫ P.map g ≅ P.map f' ≫ P.map g' :=
  (P.mapComp f g).symm ≪≫ P.map₂Iso i ≪≫ P.mapComp f' g'

/-- A pseudofunctor carries a slide to the slide of the carried seam and associator. -/
theorem map₂_moduleSlide :
    (P.mapComp m (d ≫ m) ≪≫ whiskerLeftIso (P.map m) (P.mapComp d m)).symm ≪≫
        P.map₂Iso (moduleSlide F a) ≪≫
          P.mapComp (d₁ ≫ n₁) m ≪≫ whiskerRightIso (P.mapComp d₁ n₁) (P.map m) =
      moduleSlide (mapSquareIso P F) (mapSquareIso P a) := by
  refine Iso.ext ?_
  simp only [moduleSlide, mapSquareIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, P.map₂_comp]
  simp [P.map₂_iso_inv]

/-- A pseudofunctor carries a loop at the target to the carried loop at the target. -/
theorem map₂_outLoop (f : x ⟶ y) (l : 𝟙 y ⟶ 𝟙 y) :
    P.map₂ (outLoop f l) = outLoop (P.map f) (mapLoop P l) := by
  have e : P.map₂ (ρ_ f).inv =
      (ρ_ (P.map f)).inv ≫ P.map f ◁ (P.mapId y).inv ≫ (P.mapComp f (𝟙 y)).inv := by
    rw [← cancel_mono (P.map₂ (ρ_ f).hom), ← P.map₂_comp, Iso.inv_hom_id, P.map₂_id]
    simp
  simp only [outLoop, mapLoop, P.map₂_comp, e]
  simp

/-- A pseudofunctor carries a loop of a slid torus to one of the carried slid torus. -/
theorem map₂_moduleSlide_loop (ℓ : 𝟙 y ⟶ 𝟙 y) :
    P.map₂ ((moduleSlide F a).hom ≫ outLoop (d₁ ≫ n₁) ℓ ▷ m ≫ (moduleSlide F a).inv) =
      (P.mapComp m (d ≫ m)).hom ≫ P.map m ◁ (P.mapComp d m).hom ≫
        ((moduleSlide (mapSquareIso P F) (mapSquareIso P a)).hom ≫
          outLoop (P.map d₁ ≫ P.map n₁) (mapLoop P ℓ) ▷ P.map m ≫
            (moduleSlide (mapSquareIso P F) (mapSquareIso P a)).inv) ≫
        P.map m ◁ (P.mapComp d m).inv ≫ (P.mapComp m (d ≫ m)).inv := by
  rw [← map₂_moduleSlide]
  simp only [P.map₂_comp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    outLoop_natural, ← map₂_outLoop]
  simp

end Map

variable {P : B ⥤ᵖ B} {x : B} {m : P.obj x ⟶ x} {d : x ⟶ P.obj x}
  {n₂ : P.obj (P.obj x) ⟶ P.obj x} (F : P.map d ≫ n₂ ≅ m ≫ d) (a : n₂ ≫ m ≅ P.map m ≫ m)
  {M' : P.obj (P.obj (P.obj x)) ⟶ P.obj (P.obj x)}
  {σ : M' ≫ P.map m ≅ P.map (P.map m) ≫ n₂} {ω : M' ≫ n₂ ≅ P.map n₂ ≫ n₂}
  {ξ : P.map (P.map d) ≫ M' ⟶ n₂ ≫ P.map d}

/-- **A loop of a slid torus is carried by the action**, read on the composite `m ≫ d ≫ m`. -/
theorem mapped_slide_loop_coherent
    (hξ : 𝟙 (P.map (P.map d) ≫ M' ≫ n₂) ⊗≫ ξ ▷ n₂ ⊗≫ n₂ ◁ F.hom ⊗≫ a.hom ▷ d ⊗≫
        𝟙 (P.map m ≫ m ≫ d) =
      𝟙 _ ⊗≫ P.map (P.map d) ◁ ω.hom ⊗≫ (mapSquareIso P F).hom ▷ n₂ ⊗≫ P.map m ◁ F.hom ⊗≫ 𝟙 _)
    (hP : IsAssociative a σ.hom ω (mapSquareIso P a).hom)
    (ℓ : 𝟙 x ⟶ 𝟙 x) (hℓ : inLoop (mapLoop P (mapLoop P ℓ)) n₂ = outLoop n₂ (mapLoop P ℓ)) :
    P.map₂ ((moduleSlide F a).hom ≫ outLoop (P.map d ≫ P.map m) (mapLoop P ℓ) ▷ m ≫
          (moduleSlide F a).inv) ▷ m ≫ (P.mapComp m (d ≫ m)).hom ▷ m ≫ (α_ _ _ _).hom ≫
        P.map m ◁ ((P.mapComp d m).hom ▷ m ≫ (moduleSlide F a).inv) ≫
          (α_ _ _ _).inv ≫ a.inv ▷ (d ≫ m) ≫ (α_ _ _ _).hom =
      ((P.mapComp m (d ≫ m)).hom ▷ m ≫ (α_ _ _ _).hom ≫
        P.map m ◁ ((P.mapComp d m).hom ▷ m ≫ (moduleSlide F a).inv) ≫
          (α_ _ _ _).inv ≫ a.inv ▷ (d ≫ m) ≫ (α_ _ _ _).hom) ≫
        n₂ ◁ ((moduleSlide F a).hom ≫ outLoop (P.map d ≫ P.map m) (mapLoop P ℓ) ▷ m ≫
          (moduleSlide F a).inv) := by
  have h := slide_loop_coherent hξ hP (mapLoop P ℓ) (mapLoop P (mapLoop P ℓ)) hℓ
  rw [map₂_moduleSlide_loop]
  generalize (moduleSlide (mapSquareIso P F) (mapSquareIso P a)).hom ≫
    outLoop (P.map (P.map d) ≫ P.map (P.map m)) (mapLoop P (mapLoop P ℓ)) ▷ P.map m ≫
      (moduleSlide (mapSquareIso P F) (mapSquareIso P a)).inv = W at h ⊢
  generalize hL : (moduleSlide F a).hom ≫ outLoop (P.map d ≫ P.map m) (mapLoop P ℓ) ▷ m ≫
      (moduleSlide F a).inv = L at h ⊢
  have h' : n₂ ◁ L = (α_ n₂ m (d ≫ m)).inv ≫ a.hom ▷ (d ≫ m) ≫
      (α_ (P.map m) m (d ≫ m)).hom ≫ P.map m ◁ (moduleSlide F a).hom ≫
        (α_ (P.map m) (P.map d ≫ P.map m) m).inv ≫ W ▷ m ≫
        (α_ (P.map m) (P.map d ≫ P.map m) m).hom ≫ P.map m ◁ (moduleSlide F a).inv ≫
          (α_ (P.map m) m (d ≫ m)).inv ≫ a.inv ▷ (d ≫ m) ≫ (α_ n₂ m (d ≫ m)).hom := by
    rw [← reassoc_of% h]
    simp
  rw [h']
  simp

end Mapped

section Torus

open MappingClass

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- The loop `x` at the target of a torus on the second input, read on `m ≫ T`. -/
abbrev pairEndLoop (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.mul ≫ torus D ⟶ D.mul ≫ torus D :=
  (iotaR h).hom ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) x) ▷ D.mul ≫
    (iotaR h).inv

/-- The slide of `iotaR`, as the slide of the left Frobeniusator and the associator. -/
theorem iotaR_eq_moduleSlide (h : D.IsRibbon) :
    iotaR h = moduleSlide (leftSeam D (rigidityLaw_of_isRibbon h)) (leftAssoc D) ≪≫
      whiskerRightIso ((leftTensor D).mapComp D.comul D.mul).symm D.mul := by
  refine Iso.ext ?_
  simp only [iotaR, slide, moduleSlide, leftTensor_mapComp, frobeniusatorLeftIso, invAssoc,
    Pseudomonoid.assocInv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc]
  dsimp only [Iso.trans, Iso.symm, leftSeam, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The loop at the target of a slid torus, as a loop of the carried torus. -/
theorem pairEndLoop_eq (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    pairEndLoop h x = (moduleSlide (leftSeam D (rigidityLaw_of_isRibbon h)) (leftAssoc D)).hom ≫
      outLoop ((leftTensor D).map D.comul ≫ (leftTensor D).map D.mul)
        (mapLoop (leftTensor D) x) ▷ D.mul ≫
          (moduleSlide (leftSeam D (rigidityLaw_of_isRibbon h)) (leftAssoc D)).inv := by
  have e : ((leftTensor D).mapComp D.comul D.mul).inv ≫
      (leftTensor D).map₂ (outLoop (torus D) x) ≫ ((leftTensor D).mapComp D.comul D.mul).hom =
      outLoop ((leftTensor D).map D.comul ≫ (leftTensor D).map D.mul)
        (mapLoop (leftTensor D) x) := by
    rw [map₂_outLoop, outLoop_natural, Iso.inv_hom_id_assoc]
  rw [pairEndLoop, iotaR_eq_moduleSlide, ← e]
  dsimp only [Iso.trans, Iso.symm, whiskerRightIso]
  bicategory

/-- **The loop at the target of a torus on the second input is carried** by a multiplication on
the left. -/
theorem carries_pairEndLoop (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    Carries (carryComp (leftAssoc D).symm (iotaR h).symm)
      (carryComp (leftAssoc D).symm (iotaR h).symm) (pairEndLoop h x) := by
  set S := N.monoidal.toTensorAssociator
  let P := leftTensor D
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  have hℓ : inLoop (mapLoop P (mapLoop P x))
      (S.assocInvApp D.obj D.obj D.obj ≫ S.tensorHom D.mul (𝟙 D.obj)) =
      outLoop (S.assocInvApp D.obj D.obj D.obj ≫ S.tensorHom D.mul (𝟙 D.obj)) (mapLoop P x) := by
    have e : inLoop (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S (𝟙 (𝟙 D.obj)) x))
        (S.assocInvApp D.obj D.obj D.obj ≫ S.tensorHom D.mul (𝟙 D.obj)) =
        outLoop (S.assocInvApp D.obj D.obj D.obj ≫ S.tensorHom D.mul (𝟙 D.obj))
          (pairLoop S (𝟙 (𝟙 D.obj)) x) := by
      rw [outLoop_comp₂, outLoop_tensor_second, inLoop_comp₁, inLoop_assocInvApp, pairLoop_id,
        outLoop_whiskerRight]
    rw [← leftTensor_mapLoop, ← leftTensor_mapLoop] at e
    exact e
  have hzig : leftZigzag (N.monoidal.leftTensorUnit D.obj D.eta)
      (N.monoidal.leftTensorCounit D.obj D.epsilon) = _ :=
    leftZigzag_leftTensor S ⟨D.eta, D.epsilon, hB.1.1, hB.1.2⟩ D.obj
  have hξ := close_coherent D.eta (N.monoidal.leftTensorUnit D.obj D.eta)
    (N.monoidal.leftTensorCounit D.obj D.epsilon)
    (mapCounit P (N.monoidal.leftTensorCounit D.obj D.epsilon)) (leftAssoc D)
    (leftSwap D).hom (leftTwice D) hzig (tensorLeftAssocIso D).hom (tensorSeam D hR).hom
    (tensorSeam_close D hR hB) (leftTwice_pentagon D (pentagonLaw_of_isRibbon h))
  rw [← frobeniusatorLeft_eq_paste] at hξ
  have key := mapped_slide_loop_coherent (P := P) (F := leftSeam D hR) (a := leftAssoc D) hξ
    (leftTwice_pentagon D (pentagonLaw_of_isRibbon h)) x hℓ
  unfold Carries
  rw [pairEndLoop_eq]
  simp only [carryComp, iotaR_eq_moduleSlide, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  simp only [← leftTensor_mapComp]
  exact key

end Torus

end BordismPresentation.Planar
