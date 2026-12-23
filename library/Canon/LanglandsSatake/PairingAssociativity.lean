import Canon.LanglandsSatake.CodimensionClasses
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Associativity of pairings along associative multiplications

Given multiplications `P × Q ⟶ U`, `U × R ⟶ W` and `Q × R ⟶ V`, `P × V ⟶ W` that agree on
`P × Q × R`, classes `μ^* M_W → M_U ⊠ M_R` and `μ^* M_U → M_P ⊠ M_Q` give classes on the threefold
product, and so do the two for the other bracketing; associativity is their equality.

## Main definitions

* `LanglandsSatake.IsAssociatedPairings`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

variable {k : Type u} [Field k]

attribute [local instance] SheafOfModules.hasExt

variable
  (ext : ∀ X Y : Over (Spec (CommRingCat.of k)), SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤ SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
  [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), ((ext X Y).flip.obj N).Additive]
  (pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N))

variable {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom]
  (μPQ : P ⨯ Q ⟶ U) (μUR : U ⨯ R ⟶ W) (μQR : Q ⨯ R ⟶ V) (μPV : P ⨯ V ⟶ W)
  (hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR)
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)} {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)} {MR : SheafOfModules.{u} (differentialOperatorSheaf R)} {MU : SheafOfModules.{u} (differentialOperatorSheaf U)} {MV : SheafOfModules.{u} (differentialOperatorSheaf V)} {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}

/-- The two pairs of families of classes `x, y` and `x', y'`, for the bracketings `(P Q) R` and
`P (Q R)`, are **associated** along `α : M_W ⟶ M_W'` when their composites agree on the threefold
product: `y` pulled back along `μ × 1` followed by `x ⊠ M_R` is `α` followed by `y'` pulled back
along `1 × μ` and followed by `M_P ⊠ x'`, carried over by the associator.  The composites use
comparison maps of external products and of inverse images with the values of the canonical ones on
sections `1 ⊗ m` and `m ⊠ n`, and inverse images and products with a fixed factor are exact.

See more: standard notion (associativity of an external pairing: the two composite classes on the threefold product agree under the associativity of external products and inverse images)
Convention: exactness of the functors that carry the classes and the existence of the comparison maps are part of the condition; composites of families add degrees. -/
def IsAssociatedPairings
    (x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i)
    (y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i)
    (x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i)
    (y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i)
    (α : MW ⟶ MW') : Prop :=
  let F := (ext (P ⨯ Q) R).flip.obj MR
  let F' := (ext P (Q ⨯ R)).obj MP
  let G := modulePullback (prod.map μPQ (𝟙 R))
  let G' := modulePullback (prod.map (𝟙 P) μQR)
  let T := modulePullback (prod.associator P Q R).hom
  ∃ (_ : PreservesFiniteLimits F) (_ : PreservesFiniteColimits F)
    (_ : PreservesFiniteLimits F') (_ : PreservesFiniteColimits F')
    (_ : PreservesFiniteLimits G) (_ : PreservesFiniteColimits G)
    (_ : PreservesFiniteLimits G') (_ : PreservesFiniteColimits G')
    (_ : PreservesFiniteLimits T) (_ : PreservesFiniteColimits T)
    (θ : G.obj (((ext U R).obj MU).obj MR) ⟶ F.obj ((modulePullback μPQ).obj MU))
    (θ' : G'.obj (((ext P V).obj MP).obj MV) ⟶ F'.obj ((modulePullback μQR).obj MV))
    (γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      G.obj ((modulePullback μUR).obj MW))
    (γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ⟶
      G'.obj ((modulePullback μPV).obj MW'))
    (γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
      T.obj ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW'))
    (a : T.obj (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
      F.obj (((ext P Q).obj MP).obj MQ)),
    IsPairingPullback (prod.map μPQ (𝟙 R)) (pair U R MU MR)
      (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
      (b := 𝟙 R) (fun _ => transferUnitOn μPQ MU le_rfl)
      (fun _ => restrictDSection MR (le_of_eq rfl)) θ ∧
    IsPairingPullback (prod.map (𝟙 P) μQR) (pair P V MP MV)
      (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
      (a := 𝟙 P) (fun _ => restrictDSection MP (le_of_eq rfl))
      (fun _ => transferUnitOn μQR MV le_rfl) θ' ∧
    IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ ∧
    IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' γ' ∧
    IsPullbackComposition hμ MW' γT ∧
    IsPairingAssociator (prod.associator P Q R).hom (pair P Q MP MQ)
      (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
      (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a ∧
    gradedComp (gradedPre γ (gradedPost (gradedMap G y) θ)) (gradedMap F x) =
      gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT)
        (gradedPost (gradedMap T
          (gradedComp (gradedPre γ' (gradedPost (gradedMap G' y') θ')) (gradedMap F' x'))) a)

end LanglandsSatake

end
