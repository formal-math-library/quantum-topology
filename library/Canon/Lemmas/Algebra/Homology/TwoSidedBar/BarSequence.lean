/-
The long sequence of bar complexes.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The long sequence of bar complexes

Over a field the bar complex is exact in the module in every degree, so a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` gives a long exact sequence.  If the bar complex of `M₂` has no cohomology
in degree `-1`, that of `M₃` in this degree is the kernel of `M₁ ⊗ K ⟶ M₂ ⊗ K`.

## Main results

* `CategoryTheory.Linear.RightModule.barHomologyZeroIso`: degree zero is the tensor product.
* `CategoryTheory.Linear.RightModule.nonempty_homology_bar_neg_one_iso_kernel`
-/

universe v

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  (K : PreBimodule k C D) [IsLinearBimodule K]

/-- In degree zero the cohomology of the bar complex is the tensor product, naturally. -/
def barHomologyZeroIso :
    bar K ⋙ HomologicalComplex.homologyFunctor _ _ 0 ≅ tensorWith K :=
  NatIso.ofComponents
    (fun M =>
      have := quasiIsoAt_zero_barToTensor K M
      isoOfQuasiIsoAt ((barToTensor K).app M) 0 ≪≫
        HomologicalComplex.singleObjHomologySelfIso _ 0 _)
    fun {M N} φ =>
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (HomologicalComplex.singleObjHomologySelfIso (up ℤ) 0 _).hom)
          ((HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
            ((congrArg (HomologicalComplex.homologyMap · 0) ((barToTensor K).naturality φ)).trans
              (HomologicalComplex.homologyMap_comp _ _ 0))))).trans
        ((Category.assoc _ _ _).trans ((congrArg (HomologicalComplex.homologyMap _ 0 ≫ ·)
          (HomologicalComplex.singleObjHomologySelfIso_hom_naturality (up ℤ) 0 _)).trans
            (Category.assoc _ _ _).symm))

/-- The bar complexes of a short exact sequence form one. -/
theorem shortExact_map_bar {S : ShortComplex (RightModule k C)} (hS : S.ShortExact) :
    (S.map (bar K)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p => by
    let G := bar K ⋙ HomologicalComplex.eval _ (up ℤ) p
    have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun _ h =>
      exact_map_bar_eval K h p
    have : G.Additive := inferInstance
    have := G.preservesFiniteLimits_of_preservesHomology
    have := G.preservesFiniteColimits_of_preservesHomology
    exact hS.map_of_exact G

/-- **Degree minus one of a quotient** is the kernel of the tensor products when that of the middle
module vanishes. -/
theorem nonempty_homology_bar_neg_one_iso_kernel {S : ShortComplex (RightModule k C)}
    (hS : S.ShortExact) (h₂ : ((bar K).obj S.X₂).ExactAt (-1)) :
    Nonempty (((bar K).obj S.X₃).homology (-1) ≅ kernel ((tensorWith K).map S.f)) := by
  have hB := shortExact_map_bar K hS
  have h := hB.homology_exact₁ (-1) 0 (by simp)
  have hmono : Mono (hB.δ (-1) 0 (by simp)) :=
    (hB.homology_exact₃ (-1) 0 (by simp)).mono_g
      (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h₂).eq_of_src _ _)
  let e := h.fIsKernel
  let e₀ := (barHomologyZeroIso K).app
  exact ⟨IsLimit.conePointUniqueUpToIso e (kernelIsKernel _) ≪≫
    kernel.mapIso _ _ (e₀ S.X₁) (e₀ S.X₂) ((barHomologyZeroIso K).hom.naturality S.f)⟩

end CategoryTheory.Linear.RightModule

end
