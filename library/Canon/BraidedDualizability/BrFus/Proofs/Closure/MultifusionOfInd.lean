import Canon.BraidedDualizability.BrFus.Proofs.Closure.Basic
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.BraidedDualizability.BrFus.Proofs.Closure.CompactProjective
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Multifusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.PrTensor.SubBrTens

/-!
# Multifusion categories from ind-completions

A tensor category that is the ind-completion of a multifusion category is multifusion in the
presentable setting, and the objects and 1-morphisms of `BrFus` are the cells with such underlying
categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

namespace BraidedDualizability.Closure

open Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k]

section

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A]

/-- An ind-completion of a multifusion category that is a tensor category in the presentable
setting is multifusion in the presentable setting. -/
theorem isPrMultifusion_of_isIndMultifusionCategory (hT : IsPrTensor k A)
    [hI : Canon.IsIndMultifusionCategory k A] : IsPrMultifusion k A := by
  have hd := fun (x : A) (hx : IsCompactProjective k x) ↦
    hI.hasDuals_of_compact x
      (PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k x hx)
  refine ⟨{ toIsPrTensor := hT
            hasEnoughCompactProjectives := hasEnoughCompactProjectives_of_ind
              ⟨{ hasFiniteProducts := inferInstance
                 hasKernels := inferInstance
                 hasCokernels := inferInstance }, hI.toIsIndFiniteSemisimple⟩
            hasRightDual_of_isCompactProjective := fun x hx ↦ (hd x hx).2
            hasLeftDual_of_isCompactProjective := fun x hx ↦ (hd x hx).1 }, ?_, ?_, ?_⟩
  · intro X
    obtain ⟨ι, f, c, hf, hc, ⟨e⟩⟩ :=
      Canon.IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
    exact ⟨ι, f, c, hf, hc, ⟨e.symm⟩⟩
  · have := Canon.IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := A)
    obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (Canon.SimpleClass A)
    refine ⟨n, fun i ↦ (σ.symm i).rep, fun i ↦ inferInstance, fun X hX ↦
      ⟨σ (Canon.SimpleClass.mk X), ?_⟩⟩
    simpa using (Canon.IsIndFiniteSemisimple.nonempty_iso_rep X).map Iso.symm
  · have := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (Canon.IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k) (C := A))
      fun X hX ↦ (hI.hasDuals_of_compact X hX).2
    exact Canon.IsIndFiniteSemisimple.finite_hom k (𝟙_ A) (𝟙_ A)

/-- In an ind-completion of a fusion category the scalars are the endomorphisms of the unit. -/
theorem bijective_algebraMap_of_isIndFusionCategory [hI : Canon.IsIndFusionCategory k A] :
    Function.Bijective (algebraMap k (End (𝟙_ A))) := by
  have := hI.simple_unit
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
  · simp only [Algebra.algebraMap_eq_smul_one] at hab
    exact smul_left_injective k (id_nonzero (𝟙_ A)) hab
  · obtain ⟨c, hc⟩ := hI.end_unit f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

end

/-- The ind-completion of a multifusion category is multifusion in the presentable setting. -/
theorem isPrMultifusion_of_ind (C : TensCat k) (h : IsIndMultifusionTensorCat (tens C)) :
    IsPrMultifusion k C.carrier := by
  obtain ⟨hA, hI⟩ := h
  exact @isPrMultifusion_of_isIndMultifusionCategory k _ C.carrier _ hA.abelian _ _
    C.isPrTensor.monoidalPreadditiveB (tens C).monoidalLinear C.isPrTensor hI

/-- The objects of `BrFus` are the braided tensor categories that are ind-completions of fusion
categories. -/
theorem isObj_iff (X : BrTensCat k) :
    SubBrTens.IsBrFus.IsObj X ↔ (br X).IsBraidedFusion := by
  constructor
  · rintro ⟨⟨-, hM, hs⟩, hb⟩
    obtain ⟨hA, hI⟩ := exists_isIndMultifusionCategory X.toTensCat hM
    refine ⟨hA, @Canon.IsIndFusionCategory.mk k _ (br X).carrier _ hA.abelian (br X).linear
      (br X).monoidal (br X).monoidalPreadditive (br X).monoidalLinear hI hs fun f ↦ ?_⟩
    obtain ⟨c, hc⟩ := hb.2 f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩
  · rintro ⟨hA, hI⟩
    exact ⟨⟨X.isPrTensor, isPrMultifusion_of_ind X.toTensCat
      ⟨hA, hI.toIsIndMultifusionCategory⟩, hI.simple_unit⟩,
      @bijective_algebraMap_of_isIndFusionCategory k _ (br X).carrier _ hA.abelian (br X).linear
        (br X).monoidal (br X).monoidalPreadditive (br X).monoidalLinear hI⟩

/-- The 1-morphisms of `BrFus` are the central algebras whose tensor categories are
ind-completions of multifusion categories. -/
theorem isOne_iff {A B : BrTensCat k} (C : CentralAlg A B) :
    SubBrTens.IsBrFus.IsOne C ↔ (alg C).IsMultifusion :=
  ⟨exists_isIndMultifusionCategory C.toTensCat, isPrMultifusion_of_ind C.toTensCat⟩

end BraidedDualizability.Closure
