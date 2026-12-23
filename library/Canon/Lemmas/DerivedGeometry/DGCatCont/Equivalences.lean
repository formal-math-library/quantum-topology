import Canon.Lemmas.DerivedGeometry.DGCatCont.MappingSpace
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CommutativeModuleEquivalence
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences

/-!
# Equivalences of DG categories

An invertible transformation of linear functors is an edge of the space of maps.  So a linear
functor that is an equivalence of the underlying infinity-categories is invertible in the
infinity-category of DG categories.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, 10.3.

## Main results

* `DerivedGeometry.CocompleteDGCategory.overSHomOfMap_mem_mappingSpace`
* `DerivedGeometry.CocompleteDGCategory.exists_inverse`
* `DerivedGeometry.CocompleteDGCategory.isInvertibleEdge_nerveEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits
open SimplicialCategory (sHom homEquiv')

namespace DerivedGeometry.CocompleteDGCategory

variable {k : Type u} [CommRing k] {C D : CocompleteDGCategory k}

/-- An invertible transformation of linear functors over the base, as a simplex of maps over the
base, is an edge of the space of maps. -/
theorem overSHomOfMap_mem_mappingSpace (H : C.total ⊗ Δ[1] ⟶ D.total)
    (hH : H ≫ lift D.toBase D.toVect = fst _ _ ≫ lift C.toBase C.toVect)
    (h₀ : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect (ι₀ ≫ H))
    (h₁ : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect (ι₁ ≫ H))
    (hi : IsInvertibleTransformation H) :
    overSHomOfMap (X := C.toOver) (Y := D.toOver) (n := op ⦋1⦌) H hH ∈
      (mappingSpace C D).obj (op ⦋1⦌) := by
  have := D.isCommutativeModule.innerFibration_lift
  have := D.isCommutativeModule.isIsofibration.1
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := lift D.toBase D.toVect)
    (m := lift C.toBase C.toVect)
    (P := IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect) H hH (fun v => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j
      · exact h₀
      · exact h₁)
  let e : Edge (X := (functors C D : SSet.{u + 1})) _ _ := Edge.mk' (yonedaEquiv g)
  have he : IsInvertibleEdge e := isInvertibleEdge_of_isInvertibleTransformation
    (π := lift D.toBase D.toVect) (v := lift C.toBase C.toVect) e hi (by
      rw [← hg, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp]
      rfl)
  refine (congrArg (· ∈ (mappingSpace C D).obj (op ⦋1⦌)) ?_).mp
    ((linearFunctorSpaceIso.{u} C.toBase C.toVect D.toBase D.toVect).inv.app _
      ⟨e.edge, mem_core_of_isInvertibleEdge e he⟩).2
  have hc : g ≫ (functors C D).ι = MonoidalClosed.curry H :=
    (MonoidalClosed.curry_uncurry _).symm.trans (congrArg MonoidalClosed.curry hg)
  refine Subtype.ext ((congrArg yonedaEquiv hc).trans (Functor.HomObj.ext ?_))
  funext m f
  ext x
  exact congrArg (fun i => H.app m (x, i))
    (stdSimplex.objEquiv.injective (Category.comp_id f.unop :))

/-- An invertible transformation of linear functors over the base gives an edge between them in the
space of maps. -/
theorem exists_mappingSpace_edge {F G : C.toOver ⟶ D.toOver}
    (hF : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect F.left)
    (hG : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect G.left)
    (H : C.total ⊗ Δ[1] ⟶ D.total) (h₀ : ι₀ ≫ H = F.left) (h₁ : ι₁ ≫ H = G.left)
    (hH : H ≫ lift D.toBase D.toVect = fst _ _ ≫ lift C.toBase C.toVect)
    (hi : IsInvertibleTransformation H) :
    ∃ e : (mappingSpace C D : SSet.{u + 1}) _⦋1⦌,
      (mappingSpace C D : SSet.{u + 1}).δ 1 e =
          ⟨homEquiv' _ _ F, (homEquiv'_mem_mappingSpace_iff F).2 hF⟩ ∧
        (mappingSpace C D : SSet.{u + 1}).δ 0 e =
          ⟨homEquiv' _ _ G, (homEquiv'_mem_mappingSpace_iff G).2 hG⟩ := by
  refine ⟨⟨_, overSHomOfMap_mem_mappingSpace H hH (by rwa [h₀]) (by rwa [h₁]) hi⟩, ?_, ?_⟩
  · refine Subtype.ext (Subtype.ext (Functor.HomObj.ext ?_))
    funext m t
    obtain rfl : t = (m.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) x
  · refine Subtype.ext (Subtype.ext (Functor.HomObj.ext ?_))
    funext m t
    obtain rfl : t = (m.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x

/-- A linear functor that is an equivalence of the underlying infinity-categories has an inverse
among the linear functors. -/
theorem exists_inverse {F : C.toOver ⟶ D.toOver}
    (hF : IsCocontinuousModuleFunctor.{u} C.toBase C.toVect D.toBase D.toVect F.left)
    (h : IsEquivalence (fibreMap F.left hF.2.1 (NMarked.pt 0))) :
    ∃ G : D.toOver ⟶ C.toOver,
      IsCocontinuousModuleFunctor.{u} D.toBase D.toVect C.toBase C.toVect G.left ∧
      (∃ H : C.total ⊗ Δ[1] ⟶ C.total, ι₀ ≫ H = F.left ≫ G.left ∧ ι₁ ≫ H = 𝟙 _ ∧
        H ≫ lift C.toBase C.toVect = fst _ _ ≫ lift C.toBase C.toVect ∧
        IsInvertibleTransformation H) ∧
      ∃ K : D.total ⊗ Δ[1] ⟶ D.total, ι₀ ≫ K = G.left ≫ F.left ∧ ι₁ ≫ K = 𝟙 _ ∧
        K ≫ lift D.toBase D.toVect = fst _ _ ≫ lift D.toBase D.toVect ∧
        IsInvertibleTransformation K := by
  have hC := C.isCommutativeModule
  have hD := D.isCommutativeModule
  have hE := hC.isEquivalence_of_underlying hD hF.1 hF.2.1 hF.2.2.1 h
  have : InnerFibration hD.toAlgebraOver := hD.isIsofibration.2.2.1
  obtain ⟨G, H, K, hG, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hE.exists_inverse_over_isofibration (r := hC.toAlgebraOver) (s := hD.toAlgebraOver)
      hC.isIsofibration (hC.comp_toAlgebraOver hD hF.1 hF.2.1)
  have := hC.isCoCartesianFibration.1
  have := hD.isCoCartesianFibration.1
  let w : pullback (vectProj k) NMarked.collapse ⟶ NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}) :=
    lift (pullback.snd _ _) (pullback.fst _ _)
  have hCw : hC.toAlgebraOver ≫ w = lift C.toBase C.toVect := by
    rw [comp_lift, pullback.lift_fst, pullback.lift_snd]
  have hDw : hD.toAlgebraOver ≫ w = lift D.toBase D.toVect := by
    rw [comp_lift, pullback.lift_fst, pullback.lift_snd]
  have hG' : G ≫ lift C.toBase C.toVect = lift D.toBase D.toVect := by
    rw [← hCw, ← hDw, reassoc_of% hG]
  have hGs : G ≫ C.toBase = D.toBase := by simpa using congrArg (· ≫ fst _ _) hG'
  have hGr : G ≫ C.toVect = D.toVect := by simpa using congrArg (· ≫ snd _ _) hG'
  have hH' : H ≫ lift C.toBase C.toVect = fst _ _ ≫ lift C.toBase C.toVect := by
    rw [← hCw, reassoc_of% hH]
  have hK' : K ≫ lift D.toBase D.toVect = fst _ _ ≫ lift D.toBase D.toVect := by
    rw [← hDw, reassoc_of% hK]
  have hFG : AreNaturallyEquivalentOver C.toBase (F.left ≫ G) (𝟙 _) :=
    areNaturallyEquivalentOver_of_transformation H H₀ H₁ (by
      simpa [hGs, hF.2.1] using congrArg (· ≫ fst _ _) hH') hHi
  have hGF : AreNaturallyEquivalentOver D.toBase (G ≫ F.left) (𝟙 _) :=
    areNaturallyEquivalentOver_of_transformation K K₀ K₁ (by
      simpa [hGs, hF.2.1] using congrArg (· ≫ fst _ _) hK') hKi
  have hGe : IsEquivalenceOver D.toBase C.toBase G :=
    ⟨hGs, F.left, hF.2.1, CatTransfer.areNaturallyEquivalentOver_symm hD.isCoCartesianFibration hGF,
      hFG⟩
  refine ⟨Over.homMk G hG', ⟨hGr, hGs, fun a ha => ?_, ?_⟩, ⟨H, H₀, H₁, hH', hHi⟩,
    K, K₀, K₁, hK', hKi⟩
  · exact CatTransfer.isCoCartesianEdge_of_app hC.isCoCartesianFibration hGs hF.2.1 hFG
      ((CatTransfer.isCoCartesianEdge_app_iff hD.isCoCartesianFibration hGF a).2 ha)
  · exact (hGe.isEquivalence_fibreMap (NMarked.pt 0)).preservesSmallColimits

/-- **A linear functor is invertible** among the DG categories if it is an equivalence of the
underlying infinity-categories. -/
theorem isInvertibleEdge_nerveEdge {X Y : (subcategory k).Obj} (F : X ⟶ Y)
    (hF : IsCocontinuousModuleFunctor.{u} (CocompleteDGCategory.toBase X)
      (CocompleteDGCategory.toVect X) (CocompleteDGCategory.toBase Y)
      (CocompleteDGCategory.toVect Y) F.1.left)
    (h : IsEquivalence (fibreMap F.1.left hF.2.1 (NMarked.pt 0))) :
    IsInvertibleEdge (CoherentNerve.nerveEdge F) := by
  obtain ⟨G, hG, ⟨H, H₀, H₁, hH, hHi⟩, K, K₀, K₁, hK, hKi⟩ := exists_inverse hF h
  let G' : Y ⟶ X := ⟨G, (homEquiv'_mem_mappingSpace_iff G).2 hG⟩
  have key : ∀ {A B : (subcategory k).Obj} (f g : A ⟶ B) (L : A.total ⊗ Δ[1] ⟶ B.total),
      ι₀ ≫ L = f.1.left → ι₁ ≫ L = g.1.left →
      L ≫ lift B.toBase B.toVect = fst _ _ ≫ lift A.toBase A.toVect →
      IsInvertibleTransformation L →
        Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge g).toTruncated =
          Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge f).toTruncated := by
    intro A B f g L h₀ h₁ hL hi
    obtain ⟨e, he, he'⟩ := exists_mappingSpace_edge
      ((homEquiv'_mem_mappingSpace_iff f.1).1 f.2) ((homEquiv'_mem_mappingSpace_iff g.1).1 g.2)
      L h₀ h₁ hL hi
    exact (CoherentNerve.homMk_nerveEdge_eq_iff f g).2 ⟨e, he, he'⟩
  have h₁ := key (F ≫ G') (𝟙 X) H H₀ H₁ hH hHi
  have h₂ := key (G' ≫ F) (𝟙 Y) K K₀ K₁ hK hKi
  rw [FurtherNotions.homMk_nerveEdge_comp] at h₁ h₂
  have hid : ∀ A : (subcategory k).Obj,
      Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge (𝟙 A)).toTruncated = 𝟙 _ :=
    fun A => (congrArg (fun e : SSet.Edge _ _ => Truncated.HomotopyCategory.homMk e.toTruncated)
      (SSet.Edge.ext (CoherentNerve.nerveEdge_id A))).trans
        (Truncated.HomotopyCategory.homMk_id _)
  exact (CoreKan.isInvertibleEdge_iff_isIso _).2
    ⟨_, h₁.symm.trans (hid X), h₂.symm.trans (hid Y)⟩

end DerivedGeometry.CocompleteDGCategory
