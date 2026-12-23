import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.Topology.Covering.Basic
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Homotopy.Lifting

open CategoryTheory Limits TopologicalSpace

universe u

namespace TopCat

variable (R : Type u) [CommRing R]

noncomputable def localHomologyRestrict (X : TopCat.{u}) {K L : Set X} (h : K ⊆ L) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair X Lᶜ) ⟶
      (relativeSingularHomologyFunctor R n).obj (pair X Kᶜ) :=
  (relativeSingularHomologyFunctor R n).map (pairRestrict X (Set.compl_subset_compl.2 h))

noncomputable def inclusionChains (X : TopCat.{u}) (U : Set X) :
    (normalizedSingularChainFunctor R).obj (of U) ⟶ (normalizedSingularChainFunctor R).obj X :=
  (normalizedSingularChainFunctor R).map (pair X U).hom

noncomputable def relativeChainsRestrict (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) :
    cokernel (inclusionChains R X A) ⟶ cokernel (inclusionChains R X B) :=
  have hm : (pair X A).hom = (pairRestrict X h).left ≫ (pair X B).hom := rfl
  cokernel.map _ _ ((normalizedSingularChainFunctor R).map (pairRestrict X h).left) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (normalizedSingularChainFunctor R).map hm).trans
      ((normalizedSingularChainFunctor R).map_comp _ _)))

noncomputable def sumChainsMap (X : TopCat.{u}) (U₁ U₂ : Set X) :
    (normalizedSingularChainFunctor R).obj (of U₁) ⊞ (normalizedSingularChainFunctor R).obj (of U₂)
      ⟶ (normalizedSingularChainFunctor R).obj X :=
  biprod.desc (inclusionChains R X U₁) (inclusionChains R X U₂)

noncomputable def mayerVietorisShortComplex (X : TopCat.{u}) (K₁ K₂ : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℤ) where
  X₁ := cokernel (inclusionChains R X (K₁ ∪ K₂)ᶜ)
  X₂ := cokernel (inclusionChains R X K₁ᶜ) ⊞ cokernel (inclusionChains R X K₂ᶜ)
  X₃ := cokernel (sumChainsMap R X K₁ᶜ K₂ᶜ)
  f := biprod.lift (relativeChainsRestrict R X (Set.compl_subset_compl.2 Set.subset_union_left))
    (relativeChainsRestrict R X (Set.compl_subset_compl.2 Set.subset_union_right))
  g := biprod.desc (cokernel.map _ (sumChainsMap R X K₁ᶜ K₂ᶜ) biprod.inl (𝟙 _)
      ((Category.comp_id _).trans (biprod.inl_desc _ _).symm))
    (-cokernel.map _ (sumChainsMap R X K₁ᶜ K₂ᶜ) biprod.inr (𝟙 _)
      ((Category.comp_id _).trans (biprod.inr_desc _ _).symm))
  zero := biprod.lift_desc.trans (coequalizer.hom_ext (by
    simp only [coequalizer_as_cokernel, relativeChainsRestrict, cokernel.map, Category.id_comp,
      Preadditive.comp_neg, Preadditive.comp_add, cokernel.π_desc_assoc, cokernel.π_desc,
      add_neg_cancel, comp_zero]))

noncomputable def mayerVietorisδ (X : TopCat.{u}) (K₁ K₂ : Set X)
    (hS : (mayerVietorisShortComplex R X K₁ K₂).ShortExact) (i j : ℤ) (hij : j + 1 = i) :
    (mayerVietorisShortComplex R X K₁ K₂).X₃.homology i ⟶
      (relativeSingularHomologyFunctor R j).obj (pair X (K₁ ∪ K₂)ᶜ) :=
  hS.δ i j hij

noncomputable def mayerVietorisComparison (X : TopCat.{u}) (K₁ K₂ : Set X) :
    (mayerVietorisShortComplex R X K₁ K₂).X₃ ⟶ cokernel (inclusionChains R X (K₁ ∩ K₂)ᶜ) :=
  have h₁ : K₁ᶜ ⊆ (K₁ ∩ K₂)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_left
  have h₂ : K₂ᶜ ⊆ (K₁ ∩ K₂)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_right
  cokernel.desc _ (cokernel.π _) (biprod.hom_ext' _ _
    ((biprod.inl_desc_assoc _ _ _).trans ((congrArg (· ≫ cokernel.π _)
      ((congrArg (normalizedSingularChainFunctor R).map
        (show (pair X K₁ᶜ).hom = (pairRestrict X h₁).left ≫ (pair X (K₁ ∩ K₂)ᶜ).hom from
          rfl)).trans ((normalizedSingularChainFunctor R).map_comp _ _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cokernel.condition _)).trans
        ((comp_zero).trans comp_zero.symm)))))
    ((biprod.inr_desc_assoc _ _ _).trans ((congrArg (· ≫ cokernel.π _)
      ((congrArg (normalizedSingularChainFunctor R).map
        (show (pair X K₂ᶜ).hom = (pairRestrict X h₂).left ≫ (pair X (K₁ ∩ K₂)ᶜ).hom from
          rfl)).trans ((normalizedSingularChainFunctor R).map_comp _ _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cokernel.condition _)).trans
        ((comp_zero).trans comp_zero.symm))))))

abbrev LocalOrientation (M : TopCat.{u}) (n : ℕ) (x : M) : Type u :=
  {g : (relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ) //
    Function.Bijective (LinearMap.toSpanSingleton R _ g)}

def IsFundamentalClass (M : TopCat.{u}) (n : ℕ)
    (z : ((normalizedSingularChainFunctor R).obj M).homology n) : Prop :=
  ∀ x : M, Function.Bijective (LinearMap.toSpanSingleton R
    ((relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ))
    ((HomologicalComplex.homologyMap
      (cokernel.π ((normalizedSingularChainFunctor R).map (pair M {x}ᶜ).hom)) n).hom z))

abbrev OrientationDoubleCover (M : TopCat.{0}) (n : ℕ) : Type := OrientationCover ℤ M n

abbrev OrientationDoubleCover.proj (M : TopCat.{0}) (n : ℕ) : OrientationDoubleCover M n → M :=
  OrientationCover.proj ℤ M n

noncomputable def orientationCharacter (M : TopCat.{0}) (n : ℕ)
    (hp : IsDoubleCover (OrientationDoubleCover.proj M n)) (x₀ : M) :
    FundamentalGroup.Concat M x₀ →* ℤˣ :=
  letI : Finite (OrientationDoubleCover.proj M n ⁻¹' {x₀}) :=
    Nat.finite_of_card_ne_zero (by rw [hp.card_fiber x₀]; exact two_ne_zero)
  letI := Fintype.ofFinite (OrientationDoubleCover.proj M n ⁻¹' {x₀})
  letI := Classical.decEq (OrientationDoubleCover.proj M n ⁻¹' {x₀})
  { toFun γ := Equiv.Perm.sign (hp.isCoveringMap.monodromyPerm x₀ γ.unop)
    map_one' := by rw [MulOpposite.unop_one, map_one, map_one]
    map_mul' a b := by rw [MulOpposite.unop_mul, map_mul, map_mul, mul_comm] }

end TopCat

abbrev EuclideanSpace.LocalOrientation (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Type :=
  TopCat.LocalOrientation ℤ (TopCat.of (EuclideanSpace ℝ (Fin n))) n x
