import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Finite totalisations of K-flat complexes

Shifts, degreewise split extensions and total alternating complexes of finite systems of K-flat
complexes of modules are K-flat.

## Main results

* `CochainComplex.IsKFlat.shift`, `CochainComplex.IsKFlat.of_degreewiseSplit`;
* `CategoryTheory.AlternatingCech.isKFlat_total`.
-/

universe u w

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Shifts of acyclic complexes are acyclic. -/
lemma acyclic_shift {A : Type*} [Category A] [Abelian A] {K : CochainComplex A ℤ}
    (hK : K.Acyclic) (a : ℤ) : Acyclic (K⟦a⟧) := fun n ↦ by
  rw [exactAt_iff_isZero_homology]
  exact ((exactAt_iff_isZero_homology _ _).1 (hK (a + n))).of_iso
    (((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso a n (a + n) rfl).app K)

namespace IsKFlat

/-- A zero complex is K-flat. -/
theorem of_isZero {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : IsZero K) : IsKFlat K := by
  intro L _ _ n
  have h : IsZero (HomologicalComplex.tensorObj K L) := by
    have : HomologicalComplex.HasMapBifunctor K L (curriedTensor (ModuleCat.{u} R))
        (ComplexShape.up ℤ) := ‹_›
    have e : mapBifunctorMap (𝟙 K) (𝟙 L) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) =
        𝟙 (HomologicalComplex.tensorObj K L) :=
      HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
    rw [IsZero.iff_id_eq_zero, ← e, hK.eq_of_src (𝟙 K) 0]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
  exact ShortComplex.exact_of_isZero_X₂ _ ((eval _ _ n).map_isZero h)

/-- Shifts of K-flat complexes are K-flat. -/
theorem shift {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : K.IsKFlat) (a : ℤ) :
    IsKFlat (K⟦a⟧) := fun L _ hL n ↦
  (acyclic_shift (hK L hL) a n).of_iso
    (mapBifunctorShift₁Iso K L (curriedTensor (ModuleCat.{u} R)) a).symm

/-- A degreewise split extension of K-flat complexes is K-flat. -/
theorem of_degreewiseSplit (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (σ : ∀ n, (S.map (eval _ _ n)).Splitting) (h₁ : IsKFlat S.X₁) (h₃ : IsKFlat S.X₃) :
    IsKFlat S.X₂ :=
  ((((h₃.mappingCone (h₁.shift 1) (homOfDegreewiseSplit S σ)).of_iso
    (mappingConeHomOfDegreewiseSplitIso S σ)).shift (-1))).of_iso
      ((shiftEquiv (CochainComplex (ModuleCat.{u} R) ℤ) (1 : ℤ)).unitIso.app S.X₂).symm

end IsKFlat

end CochainComplex

namespace CategoryTheory.AlternatingCech

variable {R : Type u} [CommRing R] {ι : Type w} [LinearOrder ι]
  {U : Finset (Finset ι)}

/-- The total complex of a finite system of K-flat complexes is K-flat. -/
theorem isKFlat_total [Fintype ι] (hU : IsUpperFamily U)
    (G : Finset ι ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (hG : ∀ s ∈ U, (G.obj s).IsKFlat) :
    (total G hU).IsKFlat := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine CochainComplex.IsKFlat.of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
      exact HomologicalComplex.hom_ext _ _ fun n ↦
        hom_ext fun t ht ↦ absurd ht (Finset.notMem_empty t)
    · obtain ⟨s, hs, hmin⟩ := U.exists_min_image Finset.card hne
      exact CochainComplex.IsKFlat.of_degreewiseSplit (levelSequence G hU hmin)
        (levelSplitting G hU hs hmin)
        (ih _ (hn ▸ Finset.card_erase_lt_of_mem hs) (isUpperFamily_erase hU hmin)
          (fun t ht ↦ hG t (Finset.mem_of_mem_erase ht)) rfl) ((hG s hs).shift _)

end CategoryTheory.AlternatingCech
