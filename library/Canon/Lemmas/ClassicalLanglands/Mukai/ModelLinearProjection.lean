import Canon.Lemmas.CategoryTheory.Localization.HomMapNaturality
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedProjectionModel
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.HomotopyModel
import Canon.Lemmas.ClassicalLanglands.Mukai.ProjectionFormula
import Mathlib.CategoryTheory.Localization.Pi

/-!
# The projection formula in the homotopy category of a family

In a family of derived categories of quasi-coherent sheaves the arrows over the identity between
tuples of K-flat complexes are those of the derived categories, componentwise, and the arrows to
the entries, the pure tensors and the units of inverse image are natural for them.  So the
projection formula on K-flat complexes gives it in the homotopy category of the family, for every
morphism of quasi-compact separated schemes.

## Main results

* `CategoryTheory.LocalizerMorphism.exists_homMap_pair_eq`: a bifunctor on localised categories
  at a pair whose first arrow is invertible.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isCartesian_iff_bijective`: cartesian arrows.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.satisfiesProjectionFormula`: the projection
  formula.
-/

universe w w' u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory

/-- A bifunctor respects a class of morphisms on pairs if it does so componentwise. -/
theorem MorphismProperty.pi_le_inverseImage_pair {C : Type*} [Category C] (W : MorphismProperty C)
    (T : C × C ⥤ C)
    (h : ∀ (p p' : C × C) (φ : p ⟶ p'), W φ.1 → W φ.2 → W (T.map φ)) :
    MorphismProperty.pi (fun _ : Fin 2 ↦ W) ≤
      W.inverseImage ((Pi.eval (fun _ : Fin 2 ↦ C) 0).prod' (Pi.eval _ 1) ⋙ T) :=
  fun K L φ hφ ↦ h (K 0, K 1) (L 0, L 1) (φ 0, φ 1) (hφ 0) (hφ 1)

/-- Bijectivity of composition survives composing with an isomorphism. -/
theorem bijective_comp_comp_of_isIso {D : Type*} [Category D] {α : Type*} {x y z z' z'' : D}
    {m : α → (x ⟶ y)} {w : y ⟶ z} {v : z ⟶ z''} {u : z ⟶ z'} {t : z' ⟶ z''} [IsIso t]
    (h : Function.Bijective fun χ ↦ m χ ≫ w ≫ u) (hv : v = u ≫ t) :
    Function.Bijective fun χ ↦ m χ ≫ w ≫ v := by
  subst hv
  have hpost : Function.Bijective fun a : x ⟶ z' ↦ a ≫ t :=
    ⟨fun _ _ ↦ (cancel_mono t).1, fun a ↦ ⟨a ≫ inv t, by simp⟩⟩
  simpa [Function.comp_def] using hpost.comp h

section Bifunctor

variable {C D : Type*} [Category C] [Category D] {W : MorphismProperty C} [W.ContainsIdentities]
  (Q : C ⥤ D) [Q.IsLocalization W] (T : C × C ⥤ C)

/-- If the first component of a pair of arrows of localised categories is invertible, the arrow of
values of a bifunctor is, up to an isomorphism, that of the second component at a fixed first
argument. -/
theorem LocalizerMorphism.exists_homMap_pair_eq (K K' : Fin 2 → C)
    [(Functor.pi fun _ : Fin 2 ↦ Q).IsLocalization (MorphismProperty.pi fun _ : Fin 2 ↦ W)]
    (hT : MorphismProperty.pi (fun _ : Fin 2 ↦ W) ≤
      W.inverseImage ((Pi.eval (fun _ : Fin 2 ↦ C) 0).prod' (Pi.eval _ 1) ⋙ T))
    (hG : W ≤ W.inverseImage
      (((Functor.const C).obj (K 0)).prod' (𝟭 C) ⋙ T))
    (b : (Functor.pi fun _ : Fin 2 ↦ Q).obj K ⟶ (Functor.pi fun _ : Fin 2 ↦ Q).obj K')
    [IsIso (b 0)] :
    ∃ t : Q.obj (T.obj (K 0, K' 1)) ⟶ Q.obj (T.obj (K' 0, K' 1)), IsIso t ∧
      (LocalizerMorphism.mk _ hT).homMap (Functor.pi fun _ : Fin 2 ↦ Q) Q b =
        (LocalizerMorphism.mk _ hG).homMap Q Q (b 1) ≫ t := by
  let pQ := Functor.pi fun _ : Fin 2 ↦ Q
  let ins : LocalizerMorphism W (MorphismProperty.pi fun _ : Fin 2 ↦ W) :=
    { functor := Functor.pi' (Fin.cons ((Functor.const C).obj (K 0)) fun _ ↦ 𝟭 C)
      map := fun N N' φ hφ j ↦ by
        fin_cases j
        · exact W.id_mem _
        · exact hφ }
  let ev (j : Fin 2) : LocalizerMorphism (MorphismProperty.pi fun _ : Fin 2 ↦ W) W :=
    { functor := Pi.eval _ j
      map := fun _ _ _ hφ ↦ hφ j }
  let pr : LocalizerMorphism (MorphismProperty.pi fun _ : Fin 2 ↦ W) W := ⟨_, hT⟩
  let c := ins.homMap Q pQ (b 1)
  have hc (j : Fin 2) : c j = (ins.comp (ev j)).homMap Q Q (b 1) :=
    (((ev j).homMap_apply pQ Q (Pi.eval _ j) (Iso.refl _) c).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm.trans
      (LocalizerMorphism.homMap_homMap _ _ Q _ Q _)
  have hc₀ : c 0 = 𝟙 _ := (hc 0).trans
    (((ins.comp (ev 0)).homMap_apply Q Q ((Functor.const D).obj (Q.obj (K 0)))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
        (Category.comp_id _).trans ((Q.map_id _).trans (Category.id_comp _).symm)) _).trans
      ((Category.id_comp _).trans (Category.id_comp _)))
  have hc₁ : c 1 = b 1 := (hc 1).trans (LocalizerMorphism.id_homMap Q (b 1))
  let κ : pQ.obj (ins.functor.obj (K' 1)) ⟶ pQ.obj K' := fun j ↦ match j with
    | 0 => b 0
    | 1 => 𝟙 _
  have : IsIso κ := (isIso_pi_iff κ).2 fun j ↦
    match j with
      | 0 => (inferInstance : IsIso (b 0))
      | 1 => (inferInstance : IsIso (𝟙 (Q.obj (K' 1))))
  let ι : K ⟶ ins.functor.obj (K 1) := fun j ↦ match j with
    | 0 => 𝟙 _
    | 1 => 𝟙 _
  have hbκ : b = pQ.map ι ≫ c ≫ κ := funext (Fin.forall_fin_two.2
    ⟨((congrArg (· ≫ c 0 ≫ κ 0) (Q.map_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ b 0) hc₀).trans (Category.id_comp _)))).symm,
      ((congrArg (· ≫ c 1 ≫ κ 1) (Q.map_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ 𝟙 _) hc₁).trans (Category.comp_id _)))).symm⟩)
  refine ⟨pr.homMap pQ Q κ, ⟨pr.homMap pQ Q (CategoryTheory.inv κ),
    (pr.homMap_comp pQ Q κ (CategoryTheory.inv κ)).symm.trans
      ((congrArg (pr.homMap pQ Q) (IsIso.hom_inv_id κ)).trans (pr.homMap_id pQ Q _)),
    (pr.homMap_comp pQ Q (CategoryTheory.inv κ) κ).symm.trans
      ((congrArg (pr.homMap pQ Q) (IsIso.inv_hom_id κ)).trans (pr.homMap_id pQ Q _))⟩, ?_⟩
  exact (congrArg (pr.homMap pQ Q) hbκ).trans
    ((LocalizerMorphism.homMap_comp _ _ _ _ (c ≫ κ)).trans
      ((congrArg (· ≫ _) ((pr.homMap_map _ Q ι).trans
        ((Q.congr_map (T.map_id (K 0, K 1))).trans (Q.map_id _)))).trans
      ((Category.id_comp _).trans
        ((LocalizerMorphism.homMap_comp _ _ _ c κ).trans (congrArg (· ≫ _)
          (LocalizerMorphism.homMap_homMap ins pr Q pQ Q (b 1)))))))

end Bifunctor

end CategoryTheory

namespace AlgebraicGeometry.Scheme

open Modules

section Localizers

variable {X : Scheme.{u}}

instance containsIdentities_kFlatQuasiIso : (kFlatQuasiIso X).ContainsIdentities :=
  ⟨fun K ↦ show QuasiIso (𝟙 K.obj) from inferInstance⟩

variable (X) in
/-- The componentwise quasi-isomorphisms of pairs of K-flat complexes. -/
abbrev kFlatPairQuasiIso :
    MorphismProperty (Fin 2 → (isKFlatQuasicoherent X).FullSubcategory) :=
  MorphismProperty.pi fun _ ↦ kFlatQuasiIso X

variable (X) in
/-- The K-flat complexes of a pair in the derived category. -/
abbrev kFlatPairToDerived [HasDerivedCategory.{w} (qcProp X).FullSubcategory] :
    (Fin 2 → (isKFlatQuasicoherent X).FullSubcategory) ⥤
      (Fin 2 → DerivedCategory (qcProp X).FullSubcategory) :=
  Functor.pi fun _ ↦ kFlatToDerived X

/-- Taking an entry respects quasi-isomorphisms. -/
def evalLocalizer (j : Fin 2) : LocalizerMorphism (kFlatPairQuasiIso X) (kFlatQuasiIso X) where
  functor := Pi.eval _ j
  map _ _ _ hφ := hφ j

/-- The tensor product of a pair respects quasi-isomorphisms. -/
def pairTensorLocalizer : LocalizerMorphism (kFlatPairQuasiIso X) (kFlatQuasiIso X) where
  functor := (Pi.eval _ 0).prod' (Pi.eval _ 1) ⋙ kFlatTensor X
  map := MorphismProperty.pi_le_inverseImage_pair (kFlatQuasiIso X) (kFlatTensor X)
    fun _ _ φ h₁ h₂ ↦ quasiIso_kFlatTensor_map φ h₁ h₂

end Localizers

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory)

/-- The K-flat complexes on a scheme in the fibre of the homotopy category over one point. -/
abbrev singleModel : (isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
    (indexFunctor q).Fiber ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}) :=
  KFlatTuple.fibreFunctor X ⋙ h.fibreToHo ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1})

/-- The pairs of K-flat complexes on a scheme in the fibre of the homotopy category over two
points. -/
abbrev pairModel : (Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) ⥤
    (indexFunctor q).Fiber ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) :=
  KFlatTuple.tupleFunctor X 2 ⋙ h.fibreToHo ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1})

instance isLocalization_singleModel :
    (h.singleModel X).IsLocalization (kFlatQuasiIso X.obj.left) :=
  h.isLocalization_comp_fibreToHo _ (KFlatTuple.fibreFunctor X) _
    fun _ _ φ ↦ (KFlatTuple.verticalQuasiIso_fibreFunctor_map_iff φ).symm

instance isLocalization_pairModel :
    (h.pairModel X).IsLocalization (kFlatPairQuasiIso X.obj.left) :=
  h.isLocalization_comp_fibreToHo _ (KFlatTuple.tupleFunctor X 2) _
    fun _ _ φ ↦ (KFlatTuple.verticalQuasiIso_ofHoms_iff φ).symm

/-- The tuple of one complex in the homotopy category. -/
abbrev single (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    ((truncation 2).obj E).HomotopyCategory :=
  (KFlatTuple.toHo L).obj ⟨X, 1, fun _ ↦ K⟩

/-- The tuple of two complexes in the homotopy category. -/
abbrev pair (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    ((truncation 2).obj E).HomotopyCategory :=
  (KFlatTuple.toHo L).obj ⟨X, 2, K⟩

local instance isLocalization_kFlatToDerived_local (Z : Scheme.{u})
    [Z.IsSeparated] [CompactSpace Z]
    [HasDerivedCategory.{w} (qcProp Z).FullSubcategory] :
    (kFlatToDerived Z).IsLocalization (kFlatQuasiIso Z) :=
  isLocalization_kFlatToDerived

section Arrows

variable [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [HasDerivedCategory.{w} (qcProp X.obj.left).FullSubcategory]

variable {X}

/-- An arrow of the derived category as an arrow of the homotopy category of the family. -/
def arrow {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatToDerived X.obj.left).obj K ⟶ (kFlatToDerived X.obj.left).obj K') :
    single (L := L) X K ⟶ single (L := L) X K' :=
  Functor.Fiber.fiberInclusion.map (Localization.homEquiv (kFlatQuasiIso X.obj.left)
    (kFlatToDerived X.obj.left) (h.singleModel X) g)

/-- A pair of arrows of the derived category as an arrow of the homotopy category of the
family. -/
def pairArrow {K K' : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatPairToDerived X.obj.left).obj K ⟶ (kFlatPairToDerived X.obj.left).obj K') :
    pair (L := L) X K ⟶ pair (L := L) X K' :=
  Functor.Fiber.fiberInclusion.map (Localization.homEquiv (kFlatPairQuasiIso X.obj.left)
    (kFlatPairToDerived X.obj.left) (h.pairModel X) g)

instance isHomLift_arrow {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatToDerived X.obj.left).obj K ⟶ (kFlatToDerived X.obj.left).obj K') :
    (indexFunctor q).IsHomLift
      (𝟙 ((op X, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) (h.arrow g) :=
  (Localization.homEquiv (kFlatQuasiIso X.obj.left) (kFlatToDerived X.obj.left)
    (h.singleModel X) g).2

theorem arrow_comp {K K' K'' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatToDerived X.obj.left).obj K ⟶ (kFlatToDerived X.obj.left).obj K')
    (g' : (kFlatToDerived X.obj.left).obj K' ⟶ (kFlatToDerived X.obj.left).obj K'') :
    h.arrow (g ≫ g') = h.arrow g ≫ h.arrow g' :=
  (congrArg Functor.Fiber.fiberInclusion.map (Localization.homEquiv_comp _ _ _ g g')).trans
    (Functor.map_comp _ _ _)

theorem arrow_map {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : K ⟶ K') :
    h.arrow ((kFlatToDerived X.obj.left).map φ) =
      (KFlatTuple.toHo L).map (KFlatTuple.ofHoms (K := fun _ : Fin 1 ↦ K)
        (L := fun _ : Fin 1 ↦ K') fun _ ↦ φ) :=
  congrArg Functor.Fiber.fiberInclusion.map (Localization.homEquiv_map _ _ _ φ)

theorem arrow_id (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    h.arrow (𝟙 ((kFlatToDerived X.obj.left).obj K)) = 𝟙 _ :=
  (congrArg Functor.Fiber.fiberInclusion.map (Localization.homEquiv_id _ _ _ K)).trans
    (CategoryTheory.Functor.map_id _ _)

theorem arrow_injective {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory} :
    Function.Injective (h.arrow (K := K) (K' := K')) :=
  fun _ _ e ↦ (Localization.homEquiv _ _ _).injective (Functor.Fiber.hom_ext e)

theorem exists_arrow_eq {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (θ : single (L := L) X K ⟶ single (L := L) X K')
    [hθ : (indexFunctor q).IsHomLift
      (𝟙 ((op X, FinPtd.of 1) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) θ] :
    ∃ g, h.arrow g = θ := by
  obtain ⟨g, hg⟩ := (Localization.homEquiv (kFlatQuasiIso X.obj.left) (kFlatToDerived X.obj.left)
    (h.singleModel X)).surjective
      (⟨θ, hθ⟩ : (h.singleModel X).obj K ⟶ (h.singleModel X).obj K')
  exact ⟨g, congrArg Subtype.val hg⟩

theorem exists_pairArrow_eq {K K' : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (θ : pair (L := L) X K ⟶ pair (L := L) X K')
    [hθ : (indexFunctor q).IsHomLift
      (𝟙 ((op X, FinPtd.of 2) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) θ] :
    ∃ g, h.pairArrow g = θ := by
  obtain ⟨g, hg⟩ := (Localization.homEquiv (kFlatPairQuasiIso X.obj.left)
    (kFlatPairToDerived X.obj.left) (h.pairModel X)).surjective
      (⟨θ, hθ⟩ : (h.pairModel X).obj K ⟶ (h.pairModel X).obj K')
  exact ⟨g, congrArg Subtype.val hg⟩

/-- The arrows to the entries are natural for the arrows of derived categories. -/
theorem pairArrow_slot {K K' : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatPairToDerived X.obj.left).obj K ⟶ (kFlatPairToDerived X.obj.left).obj K')
    (j : Fin 2) :
    h.pairArrow g ≫ (KFlatTuple.toHo L).map (KFlatTuple.slot K' j) =
      (KFlatTuple.toHo L).map (KFlatTuple.slot K j) ≫ h.arrow (g j) := by
  let τ : h.pairModel X ⋙ Functor.Fiber.fiberInclusion ⟶
      (evalLocalizer j).functor ⋙ h.singleModel X ⋙ Functor.Fiber.fiberInclusion :=
    { app := fun M ↦ (KFlatTuple.toHo L).map (KFlatTuple.slot M j)
      naturality := fun M M' φ ↦ ((KFlatTuple.toHo L).map_comp _ _).symm.trans
        ((congrArg (KFlatTuple.toHo L).map (KFlatTuple.ofHoms_slot φ j)).trans
          ((KFlatTuple.toHo L).map_comp _ _)) }
  have hev : (evalLocalizer j).homMap (kFlatPairToDerived X.obj.left)
      (kFlatToDerived X.obj.left) g = g j :=
    ((evalLocalizer j).homMap_apply (kFlatPairToDerived X.obj.left)
      (kFlatToDerived X.obj.left) (Pi.eval _ j) (Iso.refl _) g).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have := (evalLocalizer j).map_homEquiv_comp_app (kFlatPairToDerived X.obj.left) (h.pairModel X)
    (kFlatToDerived X.obj.left) (h.singleModel X) τ g
  rw [hev] at this
  exact this

/-- The pure tensors are natural for the arrows of derived categories. -/
theorem pairArrow_tensorHom {K K' : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (kFlatPairToDerived X.obj.left).obj K ⟶ (kFlatPairToDerived X.obj.left).obj K') :
    h.pairArrow g ≫ (KFlatTuple.toHo L).map (KFlatTuple.tensorHom K') =
      (KFlatTuple.toHo L).map (KFlatTuple.tensorHom K) ≫
        h.arrow (pairTensorLocalizer.homMap (kFlatPairToDerived X.obj.left)
          (kFlatToDerived X.obj.left) g) := by
  let τ : h.pairModel X ⋙ Functor.Fiber.fiberInclusion ⟶
      pairTensorLocalizer.functor ⋙ h.singleModel X ⋙ Functor.Fiber.fiberInclusion :=
    { app := fun M ↦ (KFlatTuple.toHo L).map (KFlatTuple.tensorHom M)
      naturality := fun M M' φ ↦ ((KFlatTuple.toHo L).map_comp _ _).symm.trans
        ((congrArg (KFlatTuple.toHo L).map ((KFlatTuple.tensorTrans X).naturality φ)).trans
          ((KFlatTuple.toHo L).map_comp _ _)) }
  exact pairTensorLocalizer.map_homEquiv_comp_app (kFlatPairToDerived X.obj.left) (h.pairModel X)
    (kFlatToDerived X.obj.left) (h.singleModel X) τ g

end Arrows

variable {X} {Y : P.FullSubcategory} (f : X ⟶ Y) [X.obj.left.IsSeparated]
  [CompactSpace X.obj.left] [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left]
  [HasDerivedCategory.{w} (qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y.obj.left).FullSubcategory]

/-- The units of inverse image are natural for the arrows of derived categories. -/
theorem arrow_pullbackHom {C K : (isKFlatQuasicoherent Y.obj.left).FullSubcategory}
    (χ : (kFlatToDerived Y.obj.left).obj C ⟶ (kFlatToDerived Y.obj.left).obj K) :
    h.arrow χ ≫ (KFlatTuple.toHo L).map (KFlatTuple.pullbackHom f K) =
      (KFlatTuple.toHo L).map (KFlatTuple.pullbackHom f C) ≫
        h.arrow ((pullbackLocalizer f.hom.left).homMap (kFlatToDerived Y.obj.left)
          (kFlatToDerived X.obj.left) χ) := by
  let τ : h.singleModel Y ⋙ Functor.Fiber.fiberInclusion ⟶
      (pullbackLocalizer f.hom.left).functor ⋙ h.singleModel X ⋙ Functor.Fiber.fiberInclusion :=
    { app := fun M ↦ (KFlatTuple.toHo L).map (KFlatTuple.pullbackHom f M)
      naturality := fun M M' φ ↦ ((KFlatTuple.toHo L).map_comp _ _).symm.trans
        ((congrArg (KFlatTuple.toHo L).map ((KFlatTuple.pullbackTrans f).naturality φ)).trans
          ((KFlatTuple.toHo L).map_comp _ _)) }
  exact (pullbackLocalizer f.hom.left).map_homEquiv_comp_app (kFlatToDerived Y.obj.left)
    (h.singleModel Y) (kFlatToDerived X.obj.left) (h.singleModel X) τ χ

/-- An arrow over `f` is cartesian exactly when composing with it gives all arrows from inverse
images. -/
theorem isCartesian_iff_bijective {K : (isKFlatQuasicoherent Y.obj.left).FullSubcategory}
    {N : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (b : (kFlatToDerived X.obj.left).obj ((kFlatPullback f.hom.left).obj K) ⟶
      (kFlatToDerived X.obj.left).obj N) :
    (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1)))
        ((KFlatTuple.toHo L).map (KFlatTuple.pullbackHom f K) ≫ h.arrow b) ↔
      ∀ C, Function.Bijective fun χ : (kFlatToDerived Y.obj.left).obj C ⟶
          (kFlatToDerived Y.obj.left).obj K ↦
        (pullbackLocalizer f.hom.left).homMap (kFlatToDerived Y.obj.left)
          (kFlatToDerived X.obj.left) χ ≫ b := by
  let p := indexFunctor q
  let g := operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))
  let pb (C : (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :=
    (KFlatTuple.toHo L).map (KFlatTuple.pullbackHom f C)
  have hpb (C) : p.IsStronglyCocartesian g (pb C) :=
    have := KFlatTuple.isStronglyCocartesian_pullbackHom f C
    h.isStronglyCocartesian_toHo g (KFlatTuple.pullbackHom f C)
  have key {C} (χ : (kFlatToDerived Y.obj.left).obj C ⟶ (kFlatToDerived Y.obj.left).obj K) :
      h.arrow χ ≫ pb K ≫ h.arrow b =
        pb C ≫ h.arrow ((pullbackLocalizer f.hom.left).homMap (kFlatToDerived Y.obj.left)
          (kFlatToDerived X.obj.left) χ ≫ b) := by
    rw [h.arrow_comp, ← Category.assoc, h.arrow_pullbackHom f χ, Category.assoc]
  constructor
  · intro hδ C
    have := hpb C
    refine ⟨fun χ χ' e ↦ h.arrow_injective (Functor.IsCartesian.ext p g (pb K ≫ h.arrow b) _ _
      ((key χ).trans ((congrArg (fun z ↦ pb C ≫ h.arrow z) e).trans (key χ').symm))), fun ρ ↦ ?_⟩
    let χ' := Functor.IsCartesian.map p g (pb K ≫ h.arrow b) (pb C ≫ h.arrow ρ)
    obtain ⟨χ, hχ⟩ := h.exists_arrow_eq χ'
    refine ⟨χ, h.arrow_injective (Functor.IsStronglyCocartesian.ext p g (pb C) (𝟙 _) ?_)⟩
    rw [← key χ, hχ]
    exact Functor.IsCartesian.fac p g (pb K ≫ h.arrow b) _
  · intro hb
    have := hpb K
    refine { universal_property := fun {a'} φ' hφ' ↦ ?_ }
    let af : p.Fiber ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1}) :=
      Functor.Fiber.mk (IsHomLift.domain_eq p g φ')
    have := Localization.essSurj (h.singleModel Y) (kFlatQuasiIso Y.obj.left)
    let C := (h.singleModel Y).objPreimage af
    let i : single (L := L) Y C ≅ a' :=
      Functor.Fiber.fiberInclusion.mapIso ((h.singleModel Y).objObjPreimageIso af)
    have hi : p.IsHomLift (𝟙 ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1})) i.hom :=
      ((h.singleModel Y).objObjPreimageIso af).hom.2
    have hi' : p.IsHomLift (𝟙 ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1})) i.inv :=
      ((h.singleModel Y).objObjPreimageIso af).inv.2
    have := hpb C
    have : p.IsHomLift g (i.hom ≫ φ') := inferInstance
    let θ := Functor.IsCocartesian.map p g (pb C) (i.hom ≫ φ')
    obtain ⟨ρ, hρ⟩ := h.exists_arrow_eq θ
    obtain ⟨χ, hχ⟩ := (hb C).2 ρ
    have hfac : h.arrow χ ≫ pb K ≫ h.arrow b = i.hom ≫ φ' :=
      (key χ).trans ((congrArg (fun z ↦ pb C ≫ h.arrow z) hχ).trans
        ((congrArg (pb C ≫ ·) hρ).trans (Functor.IsCocartesian.fac p g (pb C) _)))
    refine ⟨i.inv ≫ h.arrow χ, ⟨inferInstance, ?_⟩, fun χ' ⟨hχ', e⟩ ↦ ?_⟩
    · rw [Category.assoc, hfac, Iso.inv_hom_id_assoc]
    · have : p.IsHomLift (𝟙 ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1})) (i.hom ≫ χ') :=
        inferInstance
      obtain ⟨χ₁, hχ₁⟩ := h.exists_arrow_eq (i.hom ≫ χ')
      have e' : χ₁ = χ := (hb C).1 (h.arrow_injective
        (Functor.IsStronglyCocartesian.ext p g (pb C) (𝟙 _) (by
          rw [← key χ₁, ← key χ, hfac, hχ₁, Category.assoc, e])))
      rw [← e', hχ₁, Iso.inv_hom_id_assoc]

include h in
/-- The projection formula for tuples of K-flat complexes in the homotopy category. -/
theorem isCartesian_of_pairs (K : Fin 2 → (isKFlatQuasicoherent Y.obj.left).FullSubcategory)
    (K' : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (φ : pair (L := L) Y K ⟶ pair (L := L) X K')
    [(indexFunctor q).IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of 2))) φ]
    (φ₀ : single (L := L) Y (K 0) ⟶ single (L := L) X (K' 0))
    [(indexFunctor q).IsCocartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) φ₀]
    (φ₁ : single (L := L) Y (K 1) ⟶ single (L := L) X (K' 1))
    [(indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) φ₁]
    (δ : single (L := L) Y ((kFlatTensor Y.obj.left).obj (K 0, K 1)) ⟶
      single (L := L) X ((kFlatTensor X.obj.left).obj (K' 0, K' 1)))
    [(indexFunctor q).IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ]
    (e₀ : φ ≫ (KFlatTuple.toHo L).map (KFlatTuple.slot K' 0) =
      (KFlatTuple.toHo L).map (KFlatTuple.slot K 0) ≫ φ₀)
    (e₁ : φ ≫ (KFlatTuple.toHo L).map (KFlatTuple.slot K' 1) =
      (KFlatTuple.toHo L).map (KFlatTuple.slot K 1) ≫ φ₁)
    (e : (KFlatTuple.toHo L).map (KFlatTuple.tensorHom K) ≫ δ =
      φ ≫ (KFlatTuple.toHo L).map (KFlatTuple.tensorHom K')) :
    (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ := by
  let p := indexFunctor q
  let T := KFlatTuple.toHo L
  let QX := kFlatToDerived X.obj.left
  let fK (i : Fin 2) := (kFlatPullback f.hom.left).obj (K i)
  have := KFlatTuple.isStronglyCocartesian_pullbackTuple f K
  have hψ := h.isStronglyCocartesian_toHo (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 2)))
    (KFlatTuple.pullbackTuple f K)
  let β := Functor.IsCocartesian.map p (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 2)))
    (T.map (KFlatTuple.pullbackTuple f K)) φ
  obtain ⟨b, hb⟩ := h.exists_pairArrow_eq β
  have hφ : φ = T.map (KFlatTuple.pullbackTuple f K) ≫ h.pairArrow b :=
    (Functor.IsCocartesian.fac p _ (T.map (KFlatTuple.pullbackTuple f K)) φ).symm.trans
      (congrArg (_ ≫ ·) hb.symm)
  have hpb (C : (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
      p.IsStronglyCocartesian (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1)))
        (T.map (KFlatTuple.pullbackHom f C)) :=
    have := KFlatTuple.isStronglyCocartesian_pullbackHom f C
    h.isStronglyCocartesian_toHo _ (KFlatTuple.pullbackHom f C)
  have hcomp (j : Fin 2) (φj : single (L := L) Y (K j) ⟶ single (L := L) X (K' j))
      [p.IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))) φj]
      (ej : φ ≫ T.map (KFlatTuple.slot K' j) = T.map (KFlatTuple.slot K j) ≫ φj) :
      φj = T.map (KFlatTuple.pullbackHom f (K j)) ≫ h.arrow (b j) := by
    have := KFlatTuple.isStronglyCocartesian_slot K j
    have := h.isStronglyCocartesian_toHo (operatorBase.hom (𝟙 Y) (FinPtd.rho.{u + 1} 2 j))
      (KFlatTuple.slot K j)
    have := hpb (K j)
    refine Functor.IsStronglyCocartesian.ext p (operatorBase.hom (𝟙 Y) (FinPtd.rho.{u + 1} 2 j))
      (T.map (KFlatTuple.slot K j)) (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))) ?_
    rw [← ej, hφ, Category.assoc, h.pairArrow_slot, ← Category.assoc, ← Category.assoc,
      ← T.map_comp, ← T.map_comp, KFlatTuple.pullbackTuple_slot]
  have h₀ := hcomp 0 φ₀ e₀
  have h₁ := hcomp 1 φ₁ e₁
  -- the first component is invertible
  have hb₀ : IsIso (b 0) := by
    have := hpb (K 0)
    let g := operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))
    have hid (M : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
        p.IsHomLift (𝟙 ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1})) (𝟙 (single (L := L) X M)) :=
      h.arrow_id M ▸ h.isHomLift_arrow _
    have := hid (fK 0)
    have := hid (K' 0)
    obtain ⟨s, hs⟩ := h.exists_arrow_eq
      (Functor.IsCocartesian.map p g φ₀ (T.map (KFlatTuple.pullbackHom f (K 0))))
    refine ⟨s, h.arrow_injective ((h.arrow_comp _ _).trans (Eq.trans ?_ (h.arrow_id _).symm)),
      h.arrow_injective ((h.arrow_comp _ _).trans (Eq.trans ?_ (h.arrow_id _).symm))⟩
    · refine Functor.IsCocartesian.ext p g (T.map (KFlatTuple.pullbackHom f (K 0))) _ _ ?_
      exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ h.arrow s) h₀.symm).trans
        ((congrArg (φ₀ ≫ ·) hs).trans (Functor.IsCocartesian.fac p g φ₀ _))).trans
          (Category.comp_id _).symm)
    · refine Functor.IsCocartesian.ext p g φ₀ _ _ ?_
      exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ h.arrow (b 0))
        ((congrArg (φ₀ ≫ ·) hs).trans (Functor.IsCocartesian.fac p g φ₀ _))).trans h₀.symm).trans
          (Category.comp_id _).symm)
  -- the arrow of tensor products
  let Tb := pairTensorLocalizer.homMap (kFlatPairToDerived X.obj.left) QX b
  let w := QX.map (kFlatPullbackTensor f.hom.left (K 0) (K 1))
  have hδ : δ = T.map (KFlatTuple.pullbackHom f ((kFlatTensor Y.obj.left).obj (K 0, K 1))) ≫
      h.arrow (w ≫ Tb) := by
    have := KFlatTuple.isStronglyCocartesian_tensorHom K
    have := h.isStronglyCocartesian_toHo (operatorBase.hom (𝟙 Y) (FinPtd.fold.{u + 1} 2))
      (KFlatTuple.tensorHom K)
    have := hpb ((kFlatTensor Y.obj.left).obj (K 0, K 1))
    refine Functor.IsStronglyCocartesian.ext p (operatorBase.hom (𝟙 Y) (FinPtd.fold.{u + 1} 2))
      (T.map (KFlatTuple.tensorHom K)) (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))) ?_
    rw [e, hφ, h.arrow_comp, h.arrow_map, Category.assoc, h.pairArrow_tensorHom,
      ← Category.assoc, ← T.map_comp, KFlatTuple.tensorHom_pullbackHom, T.map_comp, T.map_comp]
    simp only [Category.assoc]
    rfl
  -- the projection formula
  rw [hδ, h.isCartesian_iff_bijective f]
  intro C
  have hcart : p.IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1)))
      (T.map (KFlatTuple.pullbackHom f (K 1)) ≫ h.arrow (b 1)) := by
    rw [← h₁]
    infer_instance
  have hbij := bijective_homMap_comp_tensor (K 0) (K 1) (K' 1) (b 1)
    ((h.isCartesian_iff_bijective f (b 1)).1 hcart) C
  -- compare with the tensor product on the left
  obtain ⟨Tκ, _, hTb⟩ := LocalizerMorphism.exists_homMap_pair_eq QX (kFlatTensor X.obj.left) fK K'
    pairTensorLocalizer.map (tensorLeftLocalizer (fK 0)).map b
  replace hTb : Tb = (tensorLeftLocalizer (fK 0)).homMap QX QX (b 1) ≫ Tκ := hTb
  exact bijective_comp_comp_of_isIso hbij hTb

end IsDerivedQCohFamily

/-- An isomorphism over the identity under a coCartesian arrow changes its target. -/
theorem exists_iso_of_isCocartesian {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮] {p : 𝒳 ⥤ 𝒮}
    {R T : 𝒮} (g : R ⟶ T) {a a' b b' : 𝒳} (i : a' ≅ a) [p.IsHomLift (𝟙 R) i.hom] (π : a ⟶ b)
    [p.IsCocartesian g π] (π' : a' ⟶ b') [p.IsCocartesian g π'] :
    ∃ α : b' ≅ b, p.IsHomLift (𝟙 T) α.hom ∧ p.IsHomLift (𝟙 T) α.inv ∧
      π' ≫ α.hom = i.hom ≫ π ∧ i.inv ≫ π' = π ≫ α.inv := by
  let α := Functor.IsCocartesian.codomainUniqueUpToIso p g π' (i.hom ≫ π)
  have hα : π' ≫ α.hom = i.hom ≫ π := Functor.IsCocartesian.fac p g π' _
  refine ⟨α, Functor.IsCocartesian.map_isHomLift p g π' _,
    Functor.IsCocartesian.map_isHomLift p g (i.hom ≫ π) _, hα, ?_⟩
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hα, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The projection formula** holds in every family of derived categories of quasi-coherent
sheaves, along every morphism of quasi-compact separated schemes. -/
theorem IsDerivedQCohFamily.satisfiesProjectionFormula (h : IsDerivedQCohFamily P L q)
    {Y Z : P.FullSubcategory} (f : Z ⟶ Y) [Z.obj.left.IsSeparated] [CompactSpace Z.obj.left]
    [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left] :
    SatisfiesProjectionFormula q f := by
  intro A A₀ A₁ A' B B₀ B₁ B' π₀ π₁ c π₀' π₁' c' φ φ₀ φ₁ δ hπ₀ hπ₁ hc hπ₀' hπ₁' hc' hφ e₀ e₁
    hφ₀ hφ₁ hδ e
  let := HasDerivedCategory.standard (qcProp Y.obj.left).FullSubcategory
  let := HasDerivedCategory.standard (qcProp Z.obj.left).FullSubcategory
  let p := indexFunctor q
  -- representatives
  let Af : p.Fiber ((op Y, FinPtd.of 2) : _ × FinPtd.{u + 1}) :=
    Functor.Fiber.mk (IsHomLift.domain_eq p (operatorBase.hom (𝟙 Y) (FinPtd.rho 2 0)) π₀)
  let Bf : p.Fiber ((op Z, FinPtd.of 2) : _ × FinPtd.{u + 1}) :=
    Functor.Fiber.mk (IsHomLift.domain_eq p (operatorBase.hom (𝟙 Z) (FinPtd.rho 2 0)) π₀')
  have := Localization.essSurj (h.pairModel Y) (kFlatPairQuasiIso Y.obj.left)
  have := Localization.essSurj (h.pairModel Z) (kFlatPairQuasiIso Z.obj.left)
  let K := (h.pairModel Y).objPreimage Af
  let K' := (h.pairModel Z).objPreimage Bf
  let iA : IsDerivedQCohFamily.pair (L := L) Y K ≅ A :=
    Functor.Fiber.fiberInclusion.mapIso ((h.pairModel Y).objObjPreimageIso Af)
  let iB : IsDerivedQCohFamily.pair (L := L) Z K' ≅ B :=
    Functor.Fiber.fiberInclusion.mapIso ((h.pairModel Z).objObjPreimageIso Bf)
  have hiA : p.IsHomLift (𝟙 ((op Y, FinPtd.of 2) : _ × FinPtd.{u + 1})) iA.hom :=
    ((h.pairModel Y).objObjPreimageIso Af).hom.2
  have hiB : p.IsHomLift (𝟙 ((op Z, FinPtd.of 2) : _ × FinPtd.{u + 1})) iB.hom :=
    ((h.pairModel Z).objObjPreimageIso Bf).hom.2
  have hiB' : p.IsHomLift (𝟙 ((op Z, FinPtd.of 2) : _ × FinPtd.{u + 1})) iB.inv :=
    ((h.pairModel Z).objObjPreimageIso Bf).inv.2
  have hs {W : P.FullSubcategory} (M : Fin 2 → (isKFlatQuasicoherent W.obj.left).FullSubcategory)
      (j : Fin 2) : p.IsStronglyCocartesian (operatorBase.hom (𝟙 W) (FinPtd.rho.{u + 1} 2 j))
        ((KFlatTuple.toHo L).map (KFlatTuple.slot M j)) :=
    have := KFlatTuple.isStronglyCocartesian_slot M j
    h.isStronglyCocartesian_toHo _ (KFlatTuple.slot M j)
  have ht {W : P.FullSubcategory}
      (M : Fin 2 → (isKFlatQuasicoherent W.obj.left).FullSubcategory) :
      p.IsStronglyCocartesian (operatorBase.hom (𝟙 W) (FinPtd.fold.{u + 1} 2))
        ((KFlatTuple.toHo L).map (KFlatTuple.tensorHom M)) :=
    have := KFlatTuple.isStronglyCocartesian_tensorHom M
    h.isStronglyCocartesian_toHo _ (KFlatTuple.tensorHom M)
  have := hs K 0
  have := hs K 1
  have := hs K' 0
  have := hs K' 1
  have := ht K
  have := ht K'
  obtain ⟨α₀, hα₀, -, hα₀e, -⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Y) (FinPtd.rho.{u + 1} 2 0)) iA π₀
    ((KFlatTuple.toHo L).map (KFlatTuple.slot K 0))
  obtain ⟨α₁, hα₁, -, hα₁e, -⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Y) (FinPtd.rho.{u + 1} 2 1)) iA π₁
    ((KFlatTuple.toHo L).map (KFlatTuple.slot K 1))
  obtain ⟨γ, hγ, hγ', hγe, -⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Y) (FinPtd.fold.{u + 1} 2)) iA c
    ((KFlatTuple.toHo L).map (KFlatTuple.tensorHom K))
  obtain ⟨β₀, -, hβ₀, -, hβ₀e⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Z) (FinPtd.rho.{u + 1} 2 0)) iB π₀'
    ((KFlatTuple.toHo L).map (KFlatTuple.slot K' 0))
  obtain ⟨β₁, -, hβ₁, -, hβ₁e⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Z) (FinPtd.rho.{u + 1} 2 1)) iB π₁'
    ((KFlatTuple.toHo L).map (KFlatTuple.slot K' 1))
  obtain ⟨ε, hε, hε', -, hεe⟩ := exists_iso_of_isCocartesian (p := p)
    (operatorBase.hom (𝟙 Z) (FinPtd.fold.{u + 1} 2)) iB c'
    ((KFlatTuple.toHo L).map (KFlatTuple.tensorHom K'))
  let g := operatorBase.hom f (𝟙 (FinPtd.of.{u + 1} 1))
  have : p.IsCocartesian g (φ₀ ≫ β₀.symm.hom) :=
    have : p.IsHomLift (𝟙 ((op Z, FinPtd.of 1) : _ × FinPtd.{u + 1})) β₀.symm.hom := hβ₀
    inferInstance
  have : p.IsCartesian g (φ₁ ≫ β₁.symm.hom) :=
    have : p.IsHomLift (𝟙 ((op Z, FinPtd.of 1) : _ × FinPtd.{u + 1})) β₁.symm.hom := hβ₁
    inferInstance
  have : p.IsHomLift g (γ.hom ≫ δ ≫ ε.inv) := inferInstance
  have key := h.isCartesian_of_pairs f K K' (iA.hom ≫ φ ≫ iB.inv)
    (α₀.hom ≫ φ₀ ≫ β₀.symm.hom) (α₁.hom ≫ φ₁ ≫ β₁.symm.hom) (γ.hom ≫ δ ≫ ε.inv)
    (by simp only [Category.assoc, hβ₀e]; rw [reassoc_of% e₀, ← reassoc_of% hα₀e]; rfl)
    (by simp only [Category.assoc, hβ₁e]; rw [reassoc_of% e₁, ← reassoc_of% hα₁e]; rfl)
    (by simp only [Category.assoc, hεe]; rw [reassoc_of% hγe, reassoc_of% e])
  have : p.IsHomLift (𝟙 ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1})) γ.symm.hom := hγ'
  have : p.IsCartesian g (γ.symm.hom ≫ (γ.hom ≫ δ ≫ ε.inv) ≫ ε.hom) := inferInstance
  simpa using this

end AlgebraicGeometry.Scheme
