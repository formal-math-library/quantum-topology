import Canon.Bridge.Proofs.InfinityCat.ModuleExteriorProduct.Triples
import Canon.Lemmas.InfinityCat.AdjunctionOverFibreClasses
import Canon.Lemmas.InfinityCat.BilinearDomain.Components

/-!
# The mate of an exterior product is invertible

Let `hA : A ⟶ T` and `hB : B ⟶ T` be symmetric monoidal functors under `C`, with linear right
adjoints of `fA : C ⟶ A` and of `hB`.  If the square of `fA` and `hB` has invertible exchange
maps and `hB` satisfies the projection formula, then the mate of the comparison of the exterior
product on free objects with the action followed by `hB` is invertible over the empty set.

See more: Lurie, *Higher algebra*, Theorem 4.8.4.6 (proof); Gaitsgory–Rozenblyum, *A study in
derived algebraic geometry*, I.3.3.

## Main results

* `InfinityCat.IsExternalTensorProduct.isIso_mate`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open Operators

variable {C A B T : SymmetricMonoidalInfinityCategory.{u}} {fA : C.total ⟶ A.total}
  {fB : C.total ⟶ B.total} {fT : C.total ⟶ T.total} {hA : A.total ⟶ T.total}
  {hB : B.total ⟶ T.total}

/-- A map over `{*, 1}` preceded by an identification, on underlying objects. -/
theorem colours_inv_comp_val {E : SymmetricMonoidalInfinityCategory.{u}}
    {X Y Z : Colours (isOperatorCategory_homotopyIndex E)} (p : Y = X) {q : X ⟶ Y}
    (hq : q = eqToHom p.symm) (f : Y ⟶ Z) :
    (q ≫ f).1 = eqToHom (congrArg Subtype.val p.symm) ≫ f.1 := by
  subst hq p
  simp

/-- Changing the source of the class of an edge by an identification keeps the simplex. -/
theorem eqToHom_homMk_eq {X : SSet.{u}} {x x' y : X _⦋0⦌} (e : Edge x y) (e' : Edge x' y)
    (h : e.edge = e'.edge)
    (p : HomotopyCategory.mk (V := (truncation 2).obj X) x' = HomotopyCategory.mk x) :
    eqToHom p ≫ HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated :=
  (congrArg (eqToHom p ≫ ·) (Category.comp_id _).symm).trans
    (TwoCells.eqToHom_homMk_eqToHom e.toTruncated e'.toTruncated h p rfl)

namespace functorModule

/-- The image under `hA` of the class of the counit of the map out of `C`, along the square of
`fA` and `hB`, is a universal counit for `hB` when the square has invertible exchange maps. -/
theorem exists_isIso_homEquiv_counit (hfA : IsSymMonFunctor C.proj A.proj fA)
    (hfB : IsSymMonFunctor C.proj B.proj fB) (hhA : IsSymMonFunctor A.proj T.proj hA)
    (hhB : IsSymMonFunctor B.proj T.proj hB) (w : fB ≫ hB = fA ≫ hA)
    [InnerFibration (selfModule.toBase C.proj)] [InnerFibration (toBase A.proj fA)]
    {G : (⟨_, quasicategory_fibre (toBase A.proj fA) (NMarked.pt 0)⟩ : SSet.QCat.{u}) ⟶
      ⟨_, quasicategory_fibre (selfModule.toBase C.proj) (NMarked.pt 0)⟩}
    (a : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap (ofSelf hfA) (ofSelf_toBase hfA)
      (NMarked.pt 0))) G)
    {ΓA : Colours (isOperatorCategory_homotopyIndex A) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adjA : colourMap hfA ⊣ ΓA)
    {ΓB : Colours (isOperatorCategory_homotopyIndex T) ⥤
      Colours (isOperatorCategory_homotopyIndex B)}
    (adjB : colourMap hhB ⊣ ΓB)
    (hex : ∀ z, IsIso (CategoryTheory.Adjunction.exchangeMap adjA adjB
      (colourStrictSquare hfB hhB hfA hhA w).hom z))
    (va : (fibre (toBase A.proj fA) (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (α : (colourMap hhB).obj (colourAt B ((underlyingMap fB hfB.1).app _
          ((selfModule.sourceFibre C.proj).app _ (G.hom.app _ va)))) ⟶
        colourAt T ((underlyingMap hA hhA.1).app _ ((sourceFibre A.proj fA).app _ va)))
      (N : Edge (hB.app _ (fB.app _ ((selfModule.source C.proj).app _ (G.hom.app _ va).1)))
        (hA.app _ ((sourceFibre A.proj fA).app _ va).1)),
      α.1 = HomotopyCategory.homMk N.toTruncated ∧
      N.edge = (pullback.fst (selfModule.toAlgebra A.proj) fA ≫
        selfModule.source A.proj ≫ hA).app _
          (TwoCells.componentEdge (f := _ ≫ _) (g := 𝟙 _) a.counit a.ι₀_counit a.ι₁_counit
            va).edge.1 ∧
      IsIso (adjB.homEquiv _ _ α) := by
  have := isEquivalence_toColours hfA
  have h₁ : IsIso (a.homotopyCategoryAdjunction.homEquiv _ _
      (a.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk va))) := by
    rw [CategoryTheory.Adjunction.homEquiv_unit,
      CategoryTheory.Adjunction.right_triangle_components]
    exact inferInstance
  have h₂ := CategoryTheory.Adjunction.isIso_homEquiv_transport a.homotopyCategoryAdjunction
    adjA (selfModule.toColours C) (toColours A fA) (ofSelfColoursIso hfA) _ h₁
  have hg := @CategoryTheory.Adjunction.isIso_homEquiv_square _ _ _ _ _ _ _ _ _ _ _ _ _ _
    adjA adjB (colourStrictSquare hfB hhB hfA hhA w).hom _ _
    ((ofSelfColoursIso hfA).inv.app (HomotopyCategory.mk (G.hom.app _ va)) ≫
      (toColours A fA).map (a.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk va)))
    h₂ (hex _)
  let E : Edge _ ((sourceFibre A.proj fA).app _ va).1 :=
    ((TwoCells.componentEdge (f := _ ≫ _) (g := 𝟙 _) a.counit a.ι₀_counit a.ι₁_counit va).map
      (sourceFibre A.proj fA)).map (underlying A.proj).ι
  let D₁ : Edge (fA.app _ ((selfModule.source C.proj).app _ (G.hom.app _ va).1))
      ((sourceFibre A.proj fA).app _ va).1 :=
    Edge.mk E.edge (E.src_eq.trans (congrArg (fun φ : selfModule C.proj ⟶ A.total =>
      φ.app _ (G.hom.app _ va).1) (ofSelf_source hfA))) E.tgt_eq
  have hw : ∀ z : C.total _⦋0⦌, hA.app _ (fA.app _ z) = hB.app _ (fB.app _ z) := fun z =>
    congrArg (fun φ : C.total ⟶ T.total => φ.app _ z) w.symm
  let N : Edge (hB.app _ (fB.app _ ((selfModule.source C.proj).app _ (G.hom.app _ va).1)))
      (hA.app _ ((sourceFibre A.proj fA).app _ va).1) :=
    Edge.mk (D₁.map hA).edge ((D₁.map hA).src_eq.trans (hw _)) (D₁.map hA).tgt_eq
  refine ⟨_, N, ?_, rfl, hg⟩
  refine (colours_inv_comp_val (Subtype.ext (congrArg
    (fun z => HomotopyCategory.mk (V := (truncation 2).obj T.total) z) (hw _))) ?_ _).trans ?_
  · exact colourStrictSquare_app hfB hhB hfA hhA w _ _
  refine (congrArg (_ ≫ ·) (congrArg
    ((Truncated.mapHomotopyCategory ((truncation 2).map hA)).map)
    ((colours_inv_comp_val (Subtype.ext (congrArg (fun φ : selfModule C.proj ⟶ A.total =>
      HomotopyCategory.mk (V := (truncation 2).obj A.total) (φ.app _ (G.hom.app _ va).1))
        (ofSelf_source hfA))) rfl _).trans (eqToHom_homMk_eq E D₁ rfl _)))).trans ?_
  exact eqToHom_homMk_eq (D₁.map hA) N rfl _

/-- The class, between objects over `{*, 1}`, of two edges of the module of `fT` that start at
the image of an object of the module of `fB`. -/
theorem exists_mapColoursIso_inv_comp
    (hhB : IsSymMonFunctor B.proj T.proj hB) (eB : fB ≫ hB = fT)
    {z : (fibre (toBase B.proj fB) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    {c₁ c : (fibre (toBase T.proj fT) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (e₁ : Edge ((fibreMap (map hhB eB) (map_toBase hhB eB) (NMarked.pt 0)).app _ z) c₁)
    (e₂ : Edge c₁ c) :
    ∃ (N₁ : Edge (hB.app _ ((sourceFibre B.proj fB).app _ z).1)
        ((sourceFibre T.proj fT).app _ c₁).1)
      (N₂ : Edge ((sourceFibre T.proj fT).app _ c₁).1 ((sourceFibre T.proj fT).app _ c).1),
      ((mapColoursIso hhB eB).inv.app (HomotopyCategory.mk z) ≫ (toColours T fT).map
          (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated)).1 =
        HomotopyCategory.homMk N₁.toTruncated ≫ HomotopyCategory.homMk N₂.toTruncated ∧
      N₁.edge = (pullback.fst (selfModule.toAlgebra T.proj) fT ≫
        selfModule.source T.proj).app _ e₁.edge.1 ∧
      N₂.edge = (pullback.fst (selfModule.toAlgebra T.proj) fT ≫
        selfModule.source T.proj).app _ e₂.edge.1 := by
  let E := (e₁.map (sourceFibre T.proj fT)).map (underlying T.proj).ι
  let N₁ : Edge (hB.app _ ((sourceFibre B.proj fB).app _ z).1)
      ((sourceFibre T.proj fT).app _ c₁).1 :=
    Edge.mk E.edge (E.src_eq.trans (congrArg (fun φ : functorModule B.proj fB ⟶ T.total =>
      φ.app _ z.1) (map_source hhB eB))) E.tgt_eq
  refine ⟨N₁, (e₂.map (sourceFibre T.proj fT)).map (underlying T.proj).ι, ?_, rfl, rfl⟩
  refine (congrArg Subtype.val (congrArg (_ ≫ ·) ((toColours T fT).map_comp _ _))).trans ?_
  refine (congrArg Subtype.val (Category.assoc _ _ _).symm).trans ?_
  refine congrArg (· ≫ HomotopyCategory.homMk ((e₂.map (sourceFibre T.proj fT)).map
    (underlying T.proj).ι).toTruncated) ?_
  exact (colours_inv_comp_val (Subtype.ext (congrArg (fun φ : functorModule B.proj fB ⟶ T.total =>
    HomotopyCategory.mk (V := (truncation 2).obj T.total) (φ.app _ z.1))
      (map_source hhB eB))) rfl _).trans (eqToHom_homMk_eq E N₁ rfl _)

end functorModule

namespace IsExternalTensorProduct

/-- **The mate of an exterior product is invertible over the empty set.** -/
theorem isIso_mate [Quasicategory (T.total : SSet.{u})] [Quasicategory (selfModule C.proj)]
    [Quasicategory (functorModule A.proj fA)] [Quasicategory (functorModule B.proj fB)]
    [Quasicategory (functorModule T.proj fT)]
    [Quasicategory (selfDomain C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB))]
    [Quasicategory (functorPairs A.proj B.proj fA fB)]
    (hfA : IsSymMonFunctor C.proj A.proj fA) (hfB : IsSymMonFunctor C.proj B.proj fB)
    (hfT : IsSymMonFunctor C.proj T.proj fT)
    (hhA : IsSymMonFunctor A.proj T.proj hA) (hhB : IsSymMonFunctor B.proj T.proj hB)
    (eA : fA ≫ hA = fT) (eB : fB ≫ hB = fT)
    {P : functorPairs A.proj B.proj fA fB ⟶ functorModule T.proj fT}
    (hPs : P ≫ functorModule.toBase T.proj fT =
      functorPairs.set A.proj B.proj fA fB ≫ NMarked.relabel NMarked.keepBoth)
    {ε : exteriorFamilies A.proj B.proj T.proj fA fB hA hB ⟶
      (coCartesianArrows (selfModule.toBase T.proj) : SSet.{u})}
    (hε₀ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0 =
      pullback.fst _ _ ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 0)
    (hε₁ : ε ≫ (coCartesianArrows _).ι ≫ arrowEnd (selfModule T.proj) 1 =
      pullback.snd _ _ ≫ P ≫ pullback.fst _ _)
    (hεs : ε ≫ (coCartesianArrows _).ι ≫
        (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase T.proj) =
      pullback.snd _ _ ≫ bilinearDomain.toBase _ _ _ _ ≫ NMarked.mergePromotedArrow)
    {σ : selfDomain C.proj (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB) ⟶
      promotedLifts (functorModule.toBase B.proj fB)}
    (hm : IsCommutativeModule C.proj (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB))
    (hσ : σ ≫ promotedLifts.toDomain hm = 𝟙 _)
    {ζ : selfDomain C.proj (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB) ⊗
      Δ[1] ⟶ functorModule B.proj fB}
    (hζs : ζ ≫ functorModule.toBase B.proj fB =
      selfDomain.toBase C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted)
    (hζ₀ : ι₀ ≫ ζ = σ ≫ ι₀ ≫ promotedLifts.homotopy (functorModule.toBase B.proj fB))
    (hζc : ∀ k, IsCoCartesianEdge (functorModule.toBase B.proj fB)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ)))
    (hacts : (ι₁ ≫ ζ) ≫ functorModule.toBase B.proj fB =
      selfDomain.toBase C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ≫ NMarked.relabel NMarked.keepBoth)
    {fam : selfDomain C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ⟶
      exteriorFamilies A.proj B.proj T.proj fA fB hA hB}
    {ψ : selfDomain C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ⊗ Δ[1] ⟶ functorModule T.proj fT}
    (hψ₀ : ι₀ ≫ ψ = (ι₁ ≫ ζ) ≫ functorModule.map hhB eB)
    (hψ₁ : ι₁ ≫ ψ = bilinearDomain.mapFst (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) (functorModule.ofSelf hfA)
      (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA) ≫ P)
    (hψs : ψ ≫ functorModule.toBase T.proj fT = fst _ _ ≫
      selfDomain.toBase C.proj (functorModule.toBase B.proj fB)
        (functorModule.toAlgebra B.proj fB) ≫ NMarked.relabel NMarked.keepBoth)
    (hz₀ : ι₀ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
      (ι₀ ≫ ζ) ≫ functorModule.map hhB eB ≫ pullback.fst _ _)
    (hz₁ : ι₁ ≫ arrowHomotopy (fam ≫ ε ≫ (coCartesianArrows _).ι) =
      (bilinearDomain.mapFst (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB)
        (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
        (functorModule.ofSelf_toAlgebra hfA) ≫ P) ≫ pullback.fst _ _)
    (hfm : fam ≫ pullback.snd _ _ = bilinearDomain.mapFst (functorModule.toBase B.proj fB)
      (functorModule.toAlgebra B.proj fB) (functorModule.ofSelf hfA)
      (functorModule.ofSelf_toBase hfA) (functorModule.ofSelf_toAlgebra hfA))
    (hfy : fam ≫ pullback.fst _ _ ≫ (coCartesianArrows _).ι =
      (σ ≫ TransformationArrows.arrow (functorModule.toBase B.proj fB) MarkedFin.forgetPromoted) ≫
        (ihom (Δ[1] : SSet.{u})).map (functorModule.map hhB eB ≫ pullback.fst _ _))
    (hcomp : ∀ k, HomotopyCategory.homMk ((MapEdge.component ζ rfl rfl k).map
          (functorModule.map hhB eB ≫ pullback.fst _ _)).toTruncated ≫
        HomotopyCategory.homMk
            ((MapEdge.component ψ hψ₀ hψ₁ k).map (pullback.fst _ _)).toTruncated =
      HomotopyCategory.homMk (MapEdge.component _ hz₀ hz₁ k).toTruncated)
    {U : (⟨functorModule T.proj fT, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨functorModule B.proj fB, inferInstance⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk (functorModule.map hhB eB)) U}
    (hadj : adj.IsOver
      (lift (functorModule.toBase B.proj fB) (functorModule.toAlgebra B.proj fB))
      (lift (functorModule.toBase T.proj fT) (functorModule.toAlgebra T.proj fT)))
    {φ' : (⟨functorModule A.proj fA, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨selfModule C.proj, inferInstance⟩}
    {adjφ : InfinityCat.Adjunction (ObjectProperty.homMk (functorModule.ofSelf hfA)) φ'}
    (hadjφ : adjφ.IsOver (lift (selfModule.toBase C.proj) (selfModule.toAlgebra C.proj))
      (lift (functorModule.toBase A.proj fA) (functorModule.toAlgebra A.proj fA)))
    {ΓA : Colours (isOperatorCategory_homotopyIndex A) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adjA : colourMap hfA ⊣ ΓA)
    {ΓB : Colours (isOperatorCategory_homotopyIndex T) ⥤
      Colours (isOperatorCategory_homotopyIndex B)}
    (adjB : colourMap hhB ⊣ ΓB)
    (hex : ∀ a, IsIso (CategoryTheory.Adjunction.exchangeMap adjA adjB
      (colourStrictSquare hfB hhB hfA hhA (eB.trans eA.symm)).hom a))
    (hpf : ∀ a b, IsIso (adjB.projectionMapRight a b))
    (l : (functorPairs A.proj B.proj fA fB) _⦋0⦌)
    (hl : (functorPairs.set A.proj B.proj fA fB).app _ l = NMarked.pt 0) :
    IsIso (HomotopyCategory.homMk (MapEdge.component adj.unit adj.ι₀_unit adj.ι₁_unit
        ((ι₁ ≫ ζ).app _ ((bilinearDomain.mapFst (functorModule.toBase B.proj fB)
          (functorModule.toAlgebra B.proj fB) φ'.hom
          (bilinearDomain.components_of_over hadjφ.2.1).1
          (bilinearDomain.components_of_over hadjφ.2.1).2).app _ l))).toTruncated ≫
      HomotopyCategory.homMk ((MapEdge.component ψ hψ₀ hψ₁
        ((bilinearDomain.mapFst (functorModule.toBase B.proj fB)
          (functorModule.toAlgebra B.proj fB) φ'.hom
          (bilinearDomain.components_of_over hadjφ.2.1).1
          (bilinearDomain.components_of_over hadjφ.2.1).2).app _ l)).map U.hom).toTruncated ≫
      HomotopyCategory.homMk ((MapEdge.component
        (bilinearDomain.mapFstAdjunction (functorModule.toBase B.proj fB)
          (functorModule.toAlgebra B.proj fB) hadjφ).counit
        (bilinearDomain.mapFstAdjunction (functorModule.toBase B.proj fB)
          (functorModule.toAlgebra B.proj fB) hadjφ).ι₀_counit
        (bilinearDomain.mapFstAdjunction (functorModule.toBase B.proj fB)
          (functorModule.toAlgebra B.proj fB) hadjφ).ι₁_counit l).map
            (P ≫ U.hom)).toTruncated) := by
  let sB := functorModule.toBase B.proj fB
  let rB := functorModule.toAlgebra B.proj fB
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration sB := hm.isCoCartesianFibration.1
  have := (selfModule.isCommutativeModule C.isSymmetricMonoidal).isCoCartesianFibration.1
  have : InnerFibration (functorModule.toBase A.proj fA) :=
    ((selfModule.isCommutativeModule A.isSymmetricMonoidal).restrictAlong
      C.isSymmetricMonoidal hfA).isCoCartesianFibration.1
  have : InnerFibration (functorModule.toBase T.proj fT) :=
    ((selfModule.isCommutativeModule T.isSymmetricMonoidal).restrictAlong
      C.isSymmetricMonoidal hfT).isCoCartesianFibration.1
  have hsB : adj.IsOver sB (functorModule.toBase T.proj fT) := by
    simpa only [lift_fst] using hadj.comp_base (fst _ _)
  have hsφ : adjφ.IsOver (selfModule.toBase C.proj) (functorModule.toBase A.proj fA) := by
    simpa only [lift_fst] using hadjφ.comp_base (fst _ _)
  obtain ⟨aB', haB', -⟩ := hsB.exists_fibreAdjunction_unit (NMarked.pt 0)
  obtain ⟨aA', -, haA'⟩ := hsφ.exists_fibreAdjunction_unit (NMarked.pt 0)
  -- the objects over the empty set
  let J' : functorPairs A.proj B.proj fA fB ⟶ selfDomain C.proj sB rB :=
    bilinearDomain.mapFst sB rB φ'.hom (bilinearDomain.components_of_over hadjφ.2.1).1
      (bilinearDomain.components_of_over hadjφ.2.1).2
  let J : selfDomain C.proj sB rB ⟶ functorPairs A.proj B.proj fA fB :=
    bilinearDomain.mapFst sB rB (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
      (functorModule.ofSelf_toAlgebra hfA)
  let x : (selfDomain C.proj sB rB) _⦋0⦌ := J'.app _ l
  have hφ := bilinearDomain.components_of_over hadjφ.2.1
  obtain ⟨hxv, hxb, hxs⟩ := bilinearDomain.mapFst_app sB rB φ'.hom hφ.1 hφ.2 l
  have hx : (selfDomain.toBase C.proj sB rB).app _ x = NMarked.pt 0 := hxs.trans hl
  have hJx : (functorPairs.set A.proj B.proj fA fB).app _ (J.app _ x) = NMarked.pt 0 :=
    (bilinearDomain.mapFst_app sB rB (functorModule.ofSelf hfA) (functorModule.ofSelf_toBase hfA)
      (functorModule.ofSelf_toAlgebra hfA) x).2.2.trans hx
  have hrel : ∀ (κ : Fin 2 → Option Unit),
      (NMarked.relabel κ).app _ (NMarked.pt.{u} (ι := Fin 2) 0) = NMarked.pt.{u} (ι := Unit) 0 :=
    fun κ => ComposableArrows.ext₀ rfl
  let va : (fibre (functorModule.toBase A.proj fA) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, vertex_mem_fibre_of_comp_eq (hrel _) (bilinearDomain.fstVar_comp (functorModule.toBase
      A.proj fA) (functorModule.toAlgebra A.proj fA) sB rB) hl⟩
  let v := (fibreMap φ'.hom hsφ.2.1 (NMarked.pt 0)).app _ va
  let vb : (fibre sB (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, vertex_mem_fibre_of_comp_eq (hrel _) (bilinearDomain.sndVar_comp (selfModule.toBase C.proj)
      (selfModule.toAlgebra C.proj) sB rB) hx⟩
  let vw : (fibre sB (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, vertex_mem_fibre_of_comp_eq (hrel _) hacts hx⟩
  let c : (fibre (functorModule.toBase T.proj fT) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, vertex_mem_fibre_of_comp_eq (hrel _) hPs hl⟩
  let c₁ : (fibre (functorModule.toBase T.proj fT) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, vertex_mem_fibre_of_comp_eq (hrel _) hPs hJx⟩
  -- the edge of pairs
  have hcs := bilinearDomain.components_of_comp_lift hadjφ.2.2.2.1
  let adjJ := bilinearDomain.mapFstAdjunction sB rB hadjφ
  let d : Edge (J.app _ x) l := MapEdge.component adjJ.counit adjJ.ι₀_counit adjJ.ι₁_counit l
  obtain ⟨hd₁, hd, hdset⟩ :=
    bilinearDomain.mapFstFamily_component sB rB adjφ.counit hcs.1 hcs.2 l
  replace hd : (bilinearDomain.sndVar _ _ _ _).app _ d.edge =
      (functorModule B.proj fB).σ 0 ((selfDomain.sndVar C.proj sB rB).app _ x) :=
    hd.trans (congrArg _ hxb.symm)
  replace hd₁ : (bilinearDomain.fstVar _ _ _ _).app _ d.edge =
      (TwoCells.componentEdge (f := _ ≫ _) (g := 𝟙 _) aA'.counit aA'.ι₀_counit
        aA'.ι₁_counit va).edge.1 :=
    hd₁.trans (Adjunction.component_edge_of_comp_ι haA' va).symm
  have hψm := component_mem_fibre_of_comp_eq (hrel _) hψs hx
  have hPdm := edge_mem_fibre_of_comp_eq (hrel _) hPs (hdset.trans (congrArg _ hl))
  let e₁ : Edge ((fibreMap (functorModule.map hhB eB) hsB.1 (NMarked.pt 0)).app _ vw) c₁ :=
    Edge.mk ⟨_, hψm⟩ (Subtype.ext (MapEdge.component ψ hψ₀ hψ₁ x).src_eq)
      (Subtype.ext (MapEdge.component ψ hψ₀ hψ₁ x).tgt_eq)
  let e₂ : Edge c₁ c :=
    Edge.mk ⟨_, hPdm⟩ (Subtype.ext (d.map P).src_eq) (Subtype.ext (d.map P).tgt_eq)
  refine Adjunction.isIso_unit_comp_of_fibre hsB aB' haB' (x := vw) e₁ e₂
    (MapEdge.component ψ hψ₀ hψ₁ x) (d.map P) rfl rfl ?_
  have := functorModule.isEquivalence_toColours hfB
  have := functorModule.isEquivalence_toColours hfT
  refine CategoryTheory.Adjunction.isIso_homEquiv_of_equivalence aB'.homotopyCategoryAdjunction
    adjB (functorModule.toColours B fB) (functorModule.toColours T fT)
    (functorModule.mapColoursIso hhB eB) _ ?_
  obtain ⟨α, N₀, hα, hN₀, hαi⟩ := functorModule.exists_isIso_homEquiv_counit hfA hfB hhA hhB
    (eB.trans eA.symm) aA' adjA adjB hex va
  obtain ⟨N₁, N₂, hγ, hN₁, hN₂⟩ := functorModule.exists_mapColoursIso_inv_comp hhB eB e₁ e₂
  exact isIso_homEquiv_of_pairEdge hfB hhA hhB eA eB hε₀ hε₁ hεs hfA hm hσ hζs hζ₀ hζc hψ₀ hψ₁
    hz₀ hz₁ hfm hfy hcomp hx hl d hd
    (bB := (functorModule.sourceFibre B.proj fB).app _ vb)
    (congrArg (fun z => fB.app _ ((selfModule.source C.proj).app _ z)) hxv.symm) rfl rfl
    rfl rfl adjB N₀ hα
    (hN₀.trans (congrArg (fun z => (pullback.fst (selfModule.toAlgebra A.proj) fA ≫
      selfModule.source A.proj ≫ hA).app (op ⦋1⦌) z) hd₁.symm))
    N₁ N₂ hγ hN₁ hN₂ hαi (hpf _ _)

end IsExternalTensorProduct

end InfinityCat
