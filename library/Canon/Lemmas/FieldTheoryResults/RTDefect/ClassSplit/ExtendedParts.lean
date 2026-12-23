/-
Parts of extended surfaces and bordisms at chosen Lagrangian subspaces.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SplitWeight
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartMaps

/-!
# Extended parts

The parts of an extended surface with chosen Lagrangian subspaces are extended surfaces, and the
parts of a gluing are gluings whose weights carry the corrections of the parts.

## Main definitions

* `FieldTheoryResults.RTDefect.extendedPart`, `FieldTheoryResults.RTDefect.extendedBordismPart`.
* `FieldTheoryResults.RTDefect.partCorrection`: the Maslov correction of the gluing of the parts.

## Main results

* `FieldTheoryResults.RTDefect.isGluing_extendedBordismPart`.
* `FieldTheoryResults.RTDefect.conjugatedWeight_eq_sub_sum_partCorrection`.
-/

open scoped Manifold ContDiff
open BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {K : Type*}

/-- A choice of a Lagrangian subspace on every part of a surface. -/
structure PartLagrangians (S : ClosedOrientedManifold 2) (c : LocallyConstant S.carrier K) where
  /-- The subspace of a part. -/
  space : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S c r).carrier ℝ 1)
  /-- It is Lagrangian. -/
  isLagrangian : ∀ r, (manifoldPart S c r).IsLagrangianB (space r)

/-- The subspace of the whole surface with the chosen parts. -/
abbrev PartLagrangians.total {S : ClosedOrientedManifold 2} {c : LocallyConstant S.carrier K}
    (a : PartLagrangians S c) : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
  splitLagrangian S c a.space

/-- The part of a surface as an extended surface with the chosen subspace. -/
@[reducible]
def extendedPart {S : ClosedOrientedManifold 2} {c : LocallyConstant S.carrier K}
    (a : PartLagrangians S c) (r : K) : ExtendedSurface :=
  ⟨manifoldPart S c r, a.space r, a.isLagrangian r⟩

variable {S T U : ExtendedSurface} {cS : LocallyConstant S.surface.carrier K}
  {cT : LocallyConstant T.surface.carrier K} {cU : LocallyConstant U.surface.carrier K}

/-- The part of an extended bordism, between the parts of its ends, with a given weight. -/
@[reducible]
def extendedBordismPart (M : ExtendedBordismB S T) (c : LocallyConstant M.toBordismB.carrier K)
    (hS : ∀ x, c (M.toBordismB.inEnd x) = cS x) (hT : ∀ y, c (M.toBordismB.outEnd y) = cT y)
    (a : PartLagrangians S.surface cS) (b : PartLagrangians T.surface cT) (r : K) (n : ℤ) :
    ExtendedBordismB (extendedPart a r) (extendedPart b r) :=
  ⟨bordismPart M.toBordismB c hS hT r, n⟩

variable {M : ExtendedBordismB S T} {M' : ExtendedBordismB T U} {X : ExtendedBordismB S U}
  {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M'.toBordismB.carrier → X.toBordismB.carrier}
  {c₁ : LocallyConstant M.toBordismB.carrier K} {c₂ : LocallyConstant M'.toBordismB.carrier K}
  {c : LocallyConstant X.toBordismB.carrier K}
  (hS₁ : ∀ x, c₁ (M.toBordismB.inEnd x) = cS x) (hT₁ : ∀ y, c₁ (M.toBordismB.outEnd y) = cT y)
  (hT₂ : ∀ y, c₂ (M'.toBordismB.inEnd y) = cT y) (hU₂ : ∀ z, c₂ (M'.toBordismB.outEnd z) = cU z)
  (hS : ∀ x, c (X.toBordismB.inEnd x) = cS x) (hU : ∀ z, c (X.toBordismB.outEnd z) = cU z)
  (a : PartLagrangians S.surface cS) (b : PartLagrangians T.surface cT)
  (d : PartLagrangians U.surface cU)

/-- The correction of the weights in the gluing of the parts of one value. -/
def partCorrection (r : K) : ℤ :=
  (surfaceIntersectionForm (manifoldPart T.surface cT r)).maslovIndexB
    ((bordismPart M.toBordismB c₁ hS₁ hT₁ r).pushLagrangian (a.space r)) (b.space r)
    ((bordismPart M'.toBordismB c₂ hT₂ hU₂ r).pullLagrangian (d.space r))

/-- **The parts of a gluing are glued**, the weight of the whole part being the correction. -/
theorem isGluing_extendedBordismPart (hg : M.IsGluing M' X j₁ j₂) (hj₁ : ∀ w, c (j₁ w) = c₁ w)
    (hj₂ : ∀ w, c (j₂ w) = c₂ w) (r : K) (n n' : ℤ) :
    (extendedBordismPart M c₁ hS₁ hT₁ a b r n).IsGluing
      (extendedBordismPart M' c₂ hT₂ hU₂ b d r n')
      (extendedBordismPart X c hS hU a d r
        (n + n' - partCorrection hS₁ hT₁ hT₂ hU₂ a b d r))
      (partLeft hS₁ hT₁ hS hU hj₁ r) (partRight hT₂ hU₂ hS hU hj₂ r) :=
  ⟨isGluing_bordismPart hS₁ hT₁ hT₂ hU₂ hS hU hg.1 hj₁ hj₂ r, _,
    isCupPairing_surfaceIntersectionForm _, rfl⟩

variable {J : Finset K}

/-- **The weights at the chosen subspaces** add up to the corrections of the parts. -/
theorem conjugatedWeight_eq_sub_sum_partCorrection (hJ₁ : ∀ w, c₁ w ∈ J) (hJ₂ : ∀ w, c₂ w ∈ J)
    (hg : M.IsGluing M' X j₁ j₂) :
    conjugatedWeight X a.total d.total = conjugatedWeight M a.total b.total +
      conjugatedWeight M' b.total d.total - ∑ r ∈ J, partCorrection hS₁ hT₁ hT₂ hU₂ a b d r :=
  conjugatedWeight_isGluing_split c₁ c₂ hS₁ hT₁ hT₂ hU₂ hJ₁ hJ₂ hg a.isLagrangian b.isLagrangian
    d.isLagrangian

end FieldTheoryResults.RTDefect

end
