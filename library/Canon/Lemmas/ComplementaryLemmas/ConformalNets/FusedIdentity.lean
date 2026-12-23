/-
The identity defect fused with itself.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityLaws

/-!
# The identity defect fused with itself

The fusion of the identity defect of a finite net with itself is a defect from the net to itself,
natural in the net. It is equivalent to the identity defect, but it is another defect: a segment
stands between its white and its black part.

## Main definitions

* `ComplementaryLemmas.FusedIdentity.defect A`: the defect.
* `ComplementaryLemmas.FusedIdentity.fusion A`: it is the fusion of the identity defect with itself.
* `ComplementaryLemmas.FusedIdentity.map α`: the action of an isomorphism of nets on it.
-/

open ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace ComplementaryLemmas.FusedIdentity

/-- The identity defect of a finite net fused with itself. -/
def defect (A : FiniteNet) : Defect A A where
  net := (BicolouredNet.identity A.net).padded unitGap 0
  isDefect := isDefect_padded A.isConformal.isDefect_identity _ _
  separable I := A.isConformal.separable (I.pad unitGap 0).oriented

/-- It is the fusion of the identity defect with itself. -/
def fusion (A : FiniteNet) : BicolouredNet.Fusion (BicolouredNet.identity A.net)
    (BicolouredNet.identity A.net) (defect A).net :=
  BicolouredNet.leftUnitFusion A.isConformal A.isConformal.isDefect_identity
    (exists_isVacuum (A := A) (B := A) ⟨BicolouredNet.identity A.net,
      A.isConformal.isDefect_identity, fun I => A.isConformal.separable I.oriented⟩)

/-- An isomorphism of nets acts on it. -/
def map {A B : FiniteNet} (α : NetIso A.net B.net) :
    DefectIsoOver α α (defect A).net (defect B).net where
  hom I := α.hom (I.pad unitGap 0).oriented
  bijective I := α.bijective (I.pad unitGap 0).oriented
  natural f x := α.natural (f.pad unitGap 0).oriented x
  natural_white _ x := α.natural _ x
  natural_black _ x := α.natural _ x

end ComplementaryLemmas.FusedIdentity

end
