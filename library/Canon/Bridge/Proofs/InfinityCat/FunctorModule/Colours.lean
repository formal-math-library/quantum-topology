import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Map
import Canon.Bridge.Proofs.InfinityCat.SelfModule.MergeTriples
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# Modules of symmetric monoidal functors on homotopy categories

The homotopy category of the underlying infinity-category of the module of a symmetric monoidal
functor `f : V ⟶ B` is that of `B`, by the source of the edge of an object; the maps of modules of
symmetric monoidal functors become their monoidal functors of homotopy categories.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main definitions and results

* `InfinityCat.selfModule.sourceFibre`, `InfinityCat.functorModule.sourceFibre`: the equivalences
  of underlying infinity-categories.
* `InfinityCat.selfModule.toColours`, `InfinityCat.functorModule.toColours`: the equivalences of
  homotopy categories.
* `InfinityCat.functorModule.mapColoursIso`, `InfinityCat.functorModule.ofSelfColoursIso`: the
  maps of modules on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open Operators

namespace Operators

variable {E : Type*} [Category* E] {P : E ⥤ FinPtd.{u}} (hP : IsOperatorCategory P)

/-- An identification of objects over `{*, 1}` is one of the underlying objects. -/
theorem colours_eqToHom_val {x y : Colours hP} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = eqToHom (congrArg Subtype.val h) := by
  subst h
  rfl

/-- A map of objects over `{*, 1}` conjugated by identifications, on underlying objects. -/
theorem colours_conj_val {x x' y y' : Colours hP} (h₀ : x = x') (h₁ : y = y') (f : x ⟶ y) :
    ((eqToIso h₀).inv ≫ f ≫ (eqToIso h₁).hom).1 =
      eqToHom (congrArg Subtype.val h₀.symm) ≫ f.1 ≫ eqToHom (congrArg Subtype.val h₁) := by
  subst h₀ h₁
  simp

end Operators

namespace selfModule

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

theorem range_source_le :
    Subcomplex.range ((fibre (toBase q) (NMarked.pt 0)).ι ≫ source q) ≤
      fibre q (NFin.pt.{u} 1) := by
  refine range_le_fibre _ _ _ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (source_comp q)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap MarkedFin.withMarked) (fibre_ι_comp _ _)).trans ((const_comp _ _).trans
      (congrArg SSet.const ?_)))
  exact ComposableArrows.ext₀ rfl

/-- The sources of the objects over the empty set. -/
noncomputable def sourceFibre :
    (fibre (toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q :=
  Subcomplex.lift _ (range_source_le q)

/-- The sources give an equivalence of underlying infinity-categories. -/
theorem isEquivalence_sourceFibre {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) :
    IsEquivalence (sourceFibre q) := by
  obtain ⟨S, hS, hSι⟩ := exists_isEquivalence_underlying hq
  exact (congrArg IsEquivalence ((cancel_mono (underlying q).ι).1
    (hSι.trans (Subcomplex.lift_ι _ _).symm))).mp hS

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The homotopy category of the underlying infinity-category of `C` over itself, as that of
objects over `{*, 1}`. -/
noncomputable def toColours :
    ((truncation 2).obj (fibre (toBase C.proj) (NMarked.pt 0) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex C) :=
  Truncated.mapHomotopyCategory ((truncation 2).map (sourceFibre C.proj)) ⋙ underlyingToColours C

instance : (toColours C).IsEquivalence :=
  have : (Truncated.mapHomotopyCategory ((truncation 2).map (sourceFibre C.proj))).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_sourceFibre C.isSymmetricMonoidal)
  Functor.isEquivalence_trans _ _

end selfModule

namespace functorModule

section

variable {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (fB : V ⟶ B)

/-- The sources of the objects over the empty set. -/
noncomputable def sourceFibre :
    (fibre (toBase qB fB) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qB :=
  fibreMap (pullback.fst _ _) rfl _ ≫ selfModule.sourceFibre qB

/-- The sources give an equivalence of underlying infinity-categories. -/
theorem isEquivalence_sourceFibre {q : V ⟶ NFin.{u}} (hV : IsSymmetricMonoidal q)
    {qB : B ⟶ NFin.{u}} (hB : IsSymmetricMonoidal qB) {fB : V ⟶ B}
    (hfB : IsSymMonFunctor q qB fB) : IsEquivalence (sourceFibre qB fB) :=
  ((selfModule.isCommutativeModule hB).isEquivalence_fibreMap_restrictAlong hV hfB).comp
    (selfModule.isEquivalence_sourceFibre hB)

end

variable {C D E : SymmetricMonoidalInfinityCategory.{u}}

variable (D) in
/-- The homotopy category of the underlying infinity-category of the module of `f`, as that of
objects over `{*, 1}`. -/
noncomputable def toColours (f : C.total ⟶ D.total) :
    ((truncation 2).obj
        (fibre (toBase D.proj f) (NMarked.pt 0) : SSet.{u})).HomotopyCategory ⥤
      Colours (isOperatorCategory_homotopyIndex D) :=
  Truncated.mapHomotopyCategory ((truncation 2).map (sourceFibre D.proj f)) ⋙ underlyingToColours D

/-- The homotopy category of the module is equivalent to that of objects over `{*, 1}`. -/
theorem isEquivalence_toColours {f : C.total ⟶ D.total} (hf : IsSymMonFunctor C.proj D.proj f) :
    (toColours D f).IsEquivalence :=
  have : (Truncated.mapHomotopyCategory ((truncation 2).map (sourceFibre D.proj f))).IsEquivalence :=
    isEquivalence_hoFunctor_map
      (isEquivalence_sourceFibre C.isSymmetricMonoidal D.isSymmetricMonoidal hf)
  Functor.isEquivalence_trans _ _

variable {fD : C.total ⟶ D.total} {fE : C.total ⟶ E.total} {h : D.total ⟶ E.total}

/-- The map of modules takes the sources to their images. -/
theorem map_source (hh : IsSymMonFunctor D.proj E.proj h) (e : fD ≫ h = fE) :
    map hh e ≫ pullback.fst _ _ ≫ selfModule.source E.proj =
      pullback.fst _ _ ≫ selfModule.source D.proj ≫ h := by
  simp only [map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow_assoc,
    map_arrowEnd]

/-- The map out of `C` takes the sources to their images. -/
theorem ofSelf_source (hf : IsSymMonFunctor C.proj D.proj fD) :
    ofSelf hf ≫ pullback.fst _ _ ≫ selfModule.source D.proj =
      selfModule.source C.proj ≫ fD := by
  simp only [ofSelf, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow_assoc,
    map_arrowEnd]

/-- The map of modules of a symmetric monoidal functor on homotopy categories. -/
noncomputable def mapColoursIso (hh : IsSymMonFunctor D.proj E.proj h) (e : fD ≫ h = fE) :
    Truncated.mapHomotopyCategory ((truncation 2).map
        (fibreMap (map hh e) (map_toBase hh e) (NMarked.pt 0))) ⋙ toColours E fE ≅
      toColours D fD ⋙ colourMap hh :=
  HomotopyCategory.mkNatIso
    (fun x => eqToIso (Subtype.ext (congrArg (fun φ : functorModule D.proj fD ⟶ E.total =>
      HomotopyCategory.mk (V := (truncation 2).obj E.total) (φ.app (op ⦋0⦌) x.1))
        (map_source hh e))))
    fun {x y} d => by
      refine (Iso.inv_comp_eq _).1 (Subtype.ext ?_)
      refine (colours_conj_val _ _ _ _).trans ?_
      exact TwoCells.eqToHom_homMk_eqToHom
        (((SSet.Edge.ofTruncated d).map (fibre _ _).ι).map (map hh e ≫ pullback.fst _ _ ≫ selfModule.source E.proj)).toTruncated
        (((SSet.Edge.ofTruncated d).map (fibre _ _).ι).map (pullback.fst _ _ ≫ selfModule.source D.proj ≫ h)).toTruncated
        (congrArg (fun φ : functorModule D.proj fD ⟶ E.total => φ.app (op ⦋1⦌) d.edge.1)
          (map_source hh e)) _ _

/-- The map out of `C` of a symmetric monoidal functor on homotopy categories. -/
noncomputable def ofSelfColoursIso (hf : IsSymMonFunctor C.proj D.proj fD) :
    Truncated.mapHomotopyCategory ((truncation 2).map
        (fibreMap (ofSelf hf) (ofSelf_toBase hf) (NMarked.pt 0))) ⋙ toColours D fD ≅
      selfModule.toColours C ⋙ colourMap hf :=
  HomotopyCategory.mkNatIso
    (fun x => eqToIso (Subtype.ext (congrArg (fun φ : selfModule C.proj ⟶ D.total =>
      HomotopyCategory.mk (V := (truncation 2).obj D.total) (φ.app (op ⦋0⦌) x.1))
        (ofSelf_source hf))))
    fun {x y} d => by
      refine (Iso.inv_comp_eq _).1 (Subtype.ext ?_)
      refine (colours_conj_val _ _ _ _).trans ?_
      exact TwoCells.eqToHom_homMk_eqToHom
        (((SSet.Edge.ofTruncated d).map (fibre _ _).ι).map (ofSelf hf ≫ pullback.fst _ _ ≫ selfModule.source D.proj)).toTruncated
        (((SSet.Edge.ofTruncated d).map (fibre _ _).ι).map (selfModule.source C.proj ≫ fD)).toTruncated
        (congrArg (fun φ : selfModule C.proj ⟶ D.total => φ.app (op ⦋1⦌) d.edge.1)
          (ofSelf_source hf)) _ _

end functorModule

end InfinityCat
