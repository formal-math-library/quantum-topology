/-
Complexes with homology in one degree.
-/
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Complexes with homology in one degree

Two natural maps, from the truncation to a complex and to its homology in degree `c` placed in
that degree, are quasi-isomorphisms when the homology is in degree `c` alone.

## Main definitions and results

* `CochainComplex.truncLEToSingle`
* `CochainComplex.quasiIso_truncLEToSingle`
-/

open CategoryTheory Category Limits HomologicalComplex

noncomputable section

namespace CochainComplex

variable (C : Type*) [Category* C] [Abelian C] (c : ℤ)

/-- The truncation above degree `c`, as a functor. -/
abbrev truncLEAt : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (ComplexShape.embeddingUpIntLE c).truncLEFunctor C

/-- The homology in degree `c`, placed in that degree. -/
abbrev singleHomology : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) c ⋙ HomologicalComplex.single C _ c

variable {C}

theorem isIso_homologyι_truncLE (K : CochainComplex C ℤ) :
    IsIso ((K.truncLE c).homologyι c) :=
  isIso_homologyι _ c (c + 1) (by simp)
    ((isZero_of_isStrictlyLE (K.truncLE c) c (c + 1)).eq_of_tgt _ _)

/-- The map from the truncation of a complex to its homology in degree `c`. -/
def truncLEToSingleApp (K : CochainComplex C ℤ) :
    K.truncLE c ⟶ (HomologicalComplex.single C _ c).obj (K.homology c) :=
  have := isIso_homologyι_truncLE c K
  mkHomToSingle ((K.truncLE c).pOpcycles c ≫ inv ((K.truncLE c).homologyι c) ≫
    homologyMap (K.ιTruncLE c) c) fun i _ => by
      rw [d_pOpcycles_assoc, zero_comp]

/-- The map from the truncation to the homology in degree `c`. -/
def truncLEToSingle : truncLEAt C c ⟶ singleHomology C c where
  app K := truncLEToSingleApp c K
  naturality K L f := by
    have := isIso_homologyι_truncLE c K
    have := isIso_homologyι_truncLE c L
    have h : opcyclesMap (truncLEMap f c) c ≫ inv ((L.truncLE c).homologyι c) =
        inv ((K.truncLE c).homologyι c) ≫ homologyMap (truncLEMap f c) c := by
      rw [IsIso.comp_inv_eq, assoc, homologyι_naturality, IsIso.inv_hom_id_assoc]
    change truncLEMap f c ≫ truncLEToSingleApp c L = truncLEToSingleApp c K ≫
      (HomologicalComplex.single C _ c).map (homologyMap f c)
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [truncLEToSingleApp, single_map_f_self]
    erw [← p_opcyclesMap_assoc, reassoc_of% h, ← homologyMap_comp_assoc, ιTruncLE_naturality,
      homologyMap_comp, assoc]

/-- **Homology in one degree is carried by the homology in that degree.** -/
theorem quasiIso_truncLEToSingle {K : CochainComplex C ℤ} (hK : ∀ n, n ≠ c → K.ExactAt n) :
    QuasiIso ((truncLEToSingle c).app K) ∧ QuasiIso (K.ιTruncLE c) := by
  have hι : QuasiIso (K.ιTruncLE c) := by
    rw [quasiIso_ιTruncLE_iff, isLE_iff]
    exact fun n hn => hK n (by omega)
  refine ⟨?_, hι⟩
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = c
  · subst hn
    have := isIso_homologyι_truncLE n K
    rw [quasiIsoAt_iff_isIso_homologyMap]
    show IsIso (homologyMap (truncLEToSingleApp n K) n)
    have h : homologyMap (truncLEToSingleApp n K) n ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) n (K.homology n)).hom =
          homologyMap (K.ιTruncLE n) n := by
      rw [← cancel_epi ((K.truncLE n).homologyπ n), homologyπ_naturality_assoc]
      erw [homologyπ_singleObjHomologySelfIso_hom]
      simp [truncLEToSingleApp, singleObjCyclesSelfIso_hom, ← homology_π_ι_assoc]
    rw [← IsIso.eq_comp_inv] at h
    rw [h]
    infer_instance
  · exact (quasiIsoAt_iff_exactAt _ _ ((hK n hn).of_iso (Iso.refl _) |> fun hK' =>
      (exactAt_iff_of_quasiIsoAt (K.ιTruncLE c) n).2 hK')).2 (exactAt_single_obj _ _ _ _ hn)

end CochainComplex

end
