import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# The homology of the image of a complex under a left exact functor

A functor `F` preserving kernels maps the homology of `F` applied to a short complex to `F` of its
homology. This is natural in `F` and is an isomorphism when `F` is exact. For global sections this
is the class of a section which is a cycle.

## Main results

* `CategoryTheory.ShortComplex.mapHomologyComparison`
* `CategoryTheory.ShortComplex.mapHomologyComparison_naturality`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) [S.HasHomology] (F G : C ⥤ D) [F.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] [(S.map F).HasHomology] [(S.map G).HasHomology]

/-- `F` of the cycles maps to the cycles of the image. -/
def mapCyclesComparison : F.obj S.cycles ⟶ (S.map F).cycles :=
  (S.map F).liftCycles (F.map S.iCycles)
    ((F.map_comp _ _).symm.trans ((congrArg F.map S.iCycles_g).trans (F.map_zero _ _)))

@[reassoc (attr := simp)]
theorem mapCyclesComparison_iCycles :
    S.mapCyclesComparison F ≫ (S.map F).iCycles = F.map S.iCycles :=
  (S.map F).liftCycles_i _ _

variable [PreservesLimit (parallelPair S.g 0) F] [PreservesLimit (parallelPair S.g 0) G]

instance : IsIso (S.mapCyclesComparison F) := by
  let h := KernelFork.mapIsLimit _ S.cyclesIsKernel F
  let h' := (S.map F).cyclesIsKernel
  let e := IsLimit.conePointUniqueUpToIso h h'
  have : S.mapCyclesComparison F = e.hom :=
    (cancel_mono (S.map F).iCycles).1 ((S.mapCyclesComparison_iCycles F).trans
      (IsLimit.conePointUniqueUpToIso_hom_comp h h' WalkingParallelPair.zero).symm)
  exact this ▸ e.isIso_hom

theorem toCycles_inv_mapCyclesComparison :
    (S.map F).toCycles ≫ inv (S.mapCyclesComparison F) = F.map S.toCycles := by
  refine (IsIso.comp_inv_eq _).2 ((cancel_mono (S.map F).iCycles).1 ?_)
  exact (S.map F).toCycles_i.trans (((congrArg F.map S.toCycles_i).symm.trans
    ((F.map_comp _ _).trans (congrArg (F.map S.toCycles ≫ ·)
      (S.mapCyclesComparison_iCycles F).symm))).trans (Category.assoc _ _ _).symm)

/-- The homology of the image maps to the image of the homology. -/
def mapHomologyComparison : (S.map F).homology ⟶ F.obj S.homology :=
  (S.map F).descHomology (inv (S.mapCyclesComparison F) ≫ F.map S.homologyπ)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map S.homologyπ)
      (S.toCycles_inv_mapCyclesComparison F)).trans ((F.map_comp _ _).symm.trans
        ((congrArg F.map S.toCycles_comp_homologyπ).trans (F.map_zero _ _)))))

@[reassoc (attr := simp)]
theorem homologyπ_mapHomologyComparison :
    (S.map F).homologyπ ≫ S.mapHomologyComparison F =
      inv (S.mapCyclesComparison F) ≫ F.map S.homologyπ :=
  (S.map F).π_descHomology _ _

/-- The comparison is natural in the functor. -/
theorem mapHomologyComparison_naturality (τ : F ⟶ G) :
    homologyMap (S.mapNatTrans τ) ≫ S.mapHomologyComparison G =
      S.mapHomologyComparison F ≫ τ.app S.homology := by
  rw [← cancel_epi (S.map F).homologyπ, homologyπ_naturality_assoc,
    homologyπ_mapHomologyComparison, homologyπ_mapHomologyComparison_assoc,
    ← cancel_epi (S.mapCyclesComparison F), IsIso.hom_inv_id_assoc, τ.naturality]
  have h : S.mapCyclesComparison F ≫ cyclesMap (S.mapNatTrans τ) =
      τ.app S.cycles ≫ S.mapCyclesComparison G := by
    rw [← cancel_mono (S.map G).iCycles, Category.assoc, Category.assoc, cyclesMap_i,
      mapCyclesComparison_iCycles, mapCyclesComparison_iCycles_assoc]
    exact τ.naturality _
  rw [reassoc_of% h, IsIso.hom_inv_id_assoc]

/-- For an exact functor the comparison is an isomorphism. -/
theorem isIso_mapHomologyComparison [PreservesColimit (parallelPair S.toCycles 0) F] :
    IsIso (S.mapHomologyComparison F) := by
  let h := CokernelCofork.mapIsColimit _ S.homologyIsCokernel F
  have w : F.map S.toCycles ≫ S.mapCyclesComparison F ≫ (S.map F).homologyπ = 0 := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ (S.map F).homologyπ) ?_).trans (S.map F).toCycles_comp_homologyπ
    exact (IsIso.comp_inv_eq _).1 (S.toCycles_inv_mapCyclesComparison F) |>.symm
  let i := h.desc (CokernelCofork.ofπ _ w)
  have hi : F.map S.homologyπ ≫ i = S.mapCyclesComparison F ≫ (S.map F).homologyπ :=
    h.fac (CokernelCofork.ofπ _ w) WalkingParallelPair.one
  refine ⟨i, ?_, ?_⟩
  · refine (cancel_epi (S.map F).homologyπ).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i)
      (S.homologyπ_mapHomologyComparison F)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (inv (S.mapCyclesComparison F) ≫ ·) hi).trans
      ((IsIso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm))
  · refine Cofork.IsColimit.hom_ext h ?_
    change F.map S.homologyπ ≫ i ≫ _ = F.map S.homologyπ ≫ 𝟙 _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (S.mapCyclesComparison F ≫ ·)
      (S.homologyπ_mapHomologyComparison F)).trans
        ((IsIso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm))

end CategoryTheory.ShortComplex
