import Canon.AlgebraicGeometry.Morphisms.FlatEtale
import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.AlgebraicGeometry.EtaleCohomology.CompactSupport
import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.BettiNumber
import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

universe w u

open CategoryTheory Limits Opposite MonoidalCategory Abelian
open scoped TensorProduct DirectSum Manifold

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

instance : MonoidalCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  have (N : ModuleCat.{u} Λ) : PreservesFilteredColimitsOfSize.{u, u} (tensorRight N) := by
    have := preservesColimits_of_natIso.{u, u} (BraidedCategory.tensorLeftIsoTensorRight N)
    infer_instance
  have := (isConservativeFamilyOfPoints_pointSmallEtale' X).isMonoidal_W (ModuleCat.{u} Λ)
  Sheaf.monoidalCategory _ _

variable {X Λ} [HasExt.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

def cupProduct (M N : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) [(tensorLeft M).Additive]
    [PreservesFiniteLimits (tensorLeft M)] [PreservesFiniteColimits (tensorLeft M)] (r s : ℕ) :
    Ext.{w} (𝟙_ _) M r →+ Ext.{w} (𝟙_ _) N s →+ Ext.{w} (𝟙_ _) (M ⊗ N) (r + s) :=
  (Ext.bilinearComp (𝟙_ _) M (M ⊗ N) r s (r + s) rfl).compl₂
    (((Ext.mk₀ (ρ_ M).inv).precomp (M ⊗ N) (zero_add s)).comp
      ((tensorLeft M).mapExtAddHom (𝟙_ _) N s))

variable (X Λ)

def rootsOfUnityPresheaf (n : ℕ) : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
    { obj R := .of Λ (Λ ⊗[ℤ] Additive (rootsOfUnity n R))
      map f := ModuleCat.ofHom
        ((restrictRootsOfUnity f.hom n).toAdditive.toIntLinearMap.baseChange Λ)
      map_id _ := ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl)
      map_comp _ _ := ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl) }

def etaleTateTwist (n : ℕ) : ℕ → Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  | 0 => 𝟙_ _
  | r + 1 => etaleTateTwist n r ⊗ (presheafToSheaf _ _).obj (X.rootsOfUnityPresheaf Λ n)

variable {X Λ}

def etaleTwist (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (n r : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) :=
  F ⊗ X.etaleTateTwist Λ n r

variable (X Λ)

def etaleTateTwistTensorIso (n r : ℕ) :
    ∀ s, X.etaleTateTwist Λ n r ⊗ X.etaleTateTwist Λ n s ≅ X.etaleTateTwist Λ n (r + s)
  | 0 => ρ_ _
  | s + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (etaleTateTwistTensorIso n r s) _

abbrev GradedEtaleCohomology (n : ℕ) : Type _ :=
  ⨁ r : ℕ, Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r)

variable {X Λ} (n : ℕ) [∀ r, (tensorLeft (X.etaleTateTwist Λ n r)).Additive]
  [∀ r, PreservesFiniteLimits (tensorLeft (X.etaleTateTwist Λ n r))]
  [∀ r, PreservesFiniteColimits (tensorLeft (X.etaleTateTwist Λ n r))]

def gradedCupPairing (r s : ℕ) : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r) →+
    Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s) →+
      Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n (r + s)) (2 * (r + s)) :=
  (cupProduct _ _ (2 * r) (2 * s)).compr₂
    ((Ext.mk₀ (X.etaleTateTwistTensorIso Λ n r s).hom).postcomp _ (by ring))

def GradedEtaleCohomology.mulOfPairing
    (m : ∀ r s, Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r) →+
      Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s) →+
        Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n (r + s)) (2 * (r + s))) :
    X.GradedEtaleCohomology Λ n →+ X.GradedEtaleCohomology Λ n →+
      X.GradedEtaleCohomology Λ n :=
  DirectSum.toAddMonoid fun r => (DirectSum.toAddMonoid fun s =>
    ((m r s).compr₂ (DirectSum.of (fun r => Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r))
      (r + s))).flip).flip

def gradedEtaleCohomologyMul :
    X.GradedEtaleCohomology Λ n →+ X.GradedEtaleCohomology Λ n →+
      X.GradedEtaleCohomology Λ n :=
  GradedEtaleCohomology.mulOfPairing n (gradedCupPairing n)

def rescaledCupCoeff (r s : ℕ) : ℤ :=
  if r = 0 ∨ s = 0 then 1
  else -(((r + s - 1).factorial / ((r - 1).factorial * (s - 1).factorial) : ℕ) : ℤ)

def gradedEtaleCohomologyRescaledMul :
    X.GradedEtaleCohomology Λ n →+ X.GradedEtaleCohomology Λ n →+
      X.GradedEtaleCohomology Λ n :=
  GradedEtaleCohomology.mulOfPairing n fun r s => rescaledCupCoeff r s • gradedCupPairing n r s

def poincarePairing (d : ℕ)
    (tr : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) (2 * d) ≃+ Λ) :
    (⨁ r : ℕ, Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) r) →+
      (⨁ r : ℕ, Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) r) →+ Λ :=
  haveI := Functor.additive_of_iso (leftUnitorNatIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).symm
  haveI := preservesFiniteLimits_of_natIso (leftUnitorNatIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).symm
  haveI := preservesFiniteColimits_of_natIso (leftUnitorNatIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).symm
  (DirectSum.toAddMonoid fun r => (DirectSum.toAddMonoid fun s =>
    (((cupProduct (𝟙_ _) (𝟙_ _) r s).compr₂
      ((Ext.mk₀ (λ_ (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))).hom).postcomp _
        (add_zero _))).compr₂
      (DirectSum.of (fun r => Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
        r) (r + s))).flip).flip).compr₂
    (tr.toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom
      (β := fun r => Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) r)
        (2 * d)))

end AlgebraicGeometry.Scheme

def Complex.tateTwistOne : AddSubgroup ℂ where
  carrier := {z | Complex.exp z = 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Complex.exp_add] at ha hb ⊢
    rw [ha, hb, mul_one]
  zero_mem' := Complex.exp_zero
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Complex.exp_neg] at ha ⊢
    rw [ha, inv_one]

abbrev Complex.TateTwistPow (r : ℕ) : Type :=
  ⨂[ℤ]^r Complex.tateTwistOne

namespace Manifold

variable {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

def SheafOrientation : Type :=
  orientationSheaf (𝓡 n) M ℤ ≅
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℤ)).obj (.of ℤ ℤ)

end Manifold
