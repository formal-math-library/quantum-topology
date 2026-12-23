import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Inverse images along an open immersion

For an open immersion `j : V ⟶ Y` both `Lj^*` and `j^!` are the restriction of complexes of
D-modules: `D_{V→Y}` tensors as the exact restriction and the dimensions agree on every part.

## Main results

* `ClassicalLanglands.derivedInverseImageOpenIso`: `Lj^*` is restriction.
* `ClassicalLanglands.shriekPullbackOpenIso`: `j^!` is restriction.
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- An open subscheme has on each part the dimension of the scheme. -/
theorem preimage_dimensionLocus_le (n : ℕ) :
    j.left ⁻¹ᵁ dimensionLocus Y n ≤ dimensionLocus V n := fun x hx => by
  obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 hx
  refine Opens.mem_sSup.2 ⟨j.left ⁻¹ᵁ U, ?_, hxU⟩
  change SmoothOfRelativeDimension n ((j.left ⁻¹ᵁ (U : Y.left.Opens)).ι ≫ V.hom)
  let U' : Y.left.Opens := U
  have : SmoothOfRelativeDimension n (U'.ι ≫ Y.hom) := hU
  rw [← Over.w j, ← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  have h := smoothOfRelativeDimension_comp 0 n (j.left ∣_ U') (U'.ι ≫ Y.hom)
  rwa [Nat.zero_add] at h

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf V))]

/-- **`Lj^*` along an open immersion is restriction.** -/
def derivedInverseImageOpenIso :
    derivedInverseImage.{w, w', u} j ≅ (restrictDModules j).mapDerivedCategory :=
  haveI := preservesFiniteLimits_of_natIso (sheafTensorTransferIso j).symm
  haveI := preservesFiniteColimits_of_natIso (sheafTensorTransferIso j).symm
  RelativeBimodule.derivedTensorIsoOfExact (S := differentialOperatorSheaf V)
      (R := differentialOperatorSheaf Y) (constantsHom Y) (transferBimodule j) ≪≫
    NatIso.mapDerived (sheafTensorTransferIso j)

variable [Smooth V.hom] [Smooth Y.hom] [QuasiCompact V.hom]

/-- **`j^!` along an open immersion is restriction.** -/
def shriekPullbackOpenIso :
    shriekPullback.{w, w', u} j ≅ (restrictDModules j).mapDerivedCategory :=
  haveI : CompactSpace V.left := compactSpace_of_quasiCompact V
  letI (p : ℕ × ℕ) := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing (dimensionPairLocus j p) (differentialOperatorSheaf V)))
  Functor.isoWhiskerLeft (derivedInverseImage j)
      (componentShiftCongr (pairwise_disjoint_dimensionPairLocus j) (iSup_dimensionPairLocus j)
        (e := fun _ => 0) (fun p hp => by
          have : p.1 = p.2 := by
            by_contra h
            exact hp (eq_bot_iff.2 ((inf_le_inf le_rfl (preimage_dimensionLocus_le j p.2)).trans
              (pairwise_disjoint_dimensionLocus V h).le))
          simp [this]) ≪≫ componentShiftZeroIso _ _) ≪≫
    Functor.rightUnitor _ ≪≫ derivedInverseImageOpenIso j

end ClassicalLanglands
