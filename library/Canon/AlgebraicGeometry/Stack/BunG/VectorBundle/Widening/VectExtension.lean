import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Topology.KrullDimension

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Pseudofunctor

namespace AlgebraicGeometry.VectExtension.WideningProbe

attribute [-instance] CoGrothendieck.categoryStruct

/-- The point `Spec ℚ`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
abbrev pt : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The test scheme `T = Spec ℚ` over `S = Spec ℚ`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
abbrev baseT : Over pt := Over.mk (𝟙 pt)

section Free

variable {Y : Scheme.{0}}

/-- The free sheaf `O_Y^n`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
abbrev freeMod (Y : Scheme.{0}) (n : ℕ) : Y.Modules :=
  SheafOfModules.free.{0} (R := Y.ringCatSheaf) (ULift.{0} (Fin n))

/-- `O^n` is locally free of rank `n` (the free basis on the cover by `Y` itself).

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma isLocallyFreeOfRank_free (Y : Scheme.{0}) (n : ℕ) :
    (freeMod Y n).IsLocallyFreeOfRank n :=
  ⟨(SheafOfModules.free.generatingSections (ULift.{0} (Fin n))).localGeneratorsData,
    inferInstance, fun _ => ⟨Equiv.ulift⟩⟩

/-- The structure sheaf `O_Y` as an `O_Y`-module.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
abbrev unitMod (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- The generator `O → O^n` of the basis vector `j`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
abbrev basisVec {n : ℕ} (j : Fin n) : unitMod Y ⟶ freeMod Y n :=
  SheafOfModules.ιFree (ULift.up j)

/-- A map out of `O^n`, by its values on the basis vectors.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def freeDesc {n : ℕ} {M : Y.Modules} (v : Fin n → (unitMod Y ⟶ M)) :
    freeMod Y n ⟶ M :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin n))) fun j => v j.down

/-- `freeDesc v` sends the basis vector `j` to `v j`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
@[reassoc (attr := simp)]
lemma basisVec_freeDesc {n : ℕ} {M : Y.Modules}
    (v : Fin n → (unitMod Y ⟶ M)) (j : Fin n) :
    basisVec j ≫ freeDesc v = v j :=
  Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin n))) (fun j : ULift.{0} (Fin n) => v j.down) (ULift.up j)

/-- Maps out of `O^n` agree if they agree on the basis vectors.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma hom_ext_free {n : ℕ} {M : Y.Modules} {f g : freeMod Y n ⟶ M}
    (h : ∀ j : Fin n, basisVec j ≫ f = basisVec j ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin n))) _ _ fun j => h j.down

/-- `O → O²`, the first basis vector.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitι : freeMod Y 1 ⟶ freeMod Y 2 := freeDesc ![basisVec 0]

/-- `O² → O`, the second coordinate.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitπ : freeMod Y 2 ⟶ freeMod Y 1 := freeDesc ![0, basisVec 0]

/-- `O² → O`, the first coordinate (a retraction of `splitι`).

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitr : freeMod Y 2 ⟶ freeMod Y 1 := freeDesc ![basisVec 0, 0]

/-- `O → O²`, the second basis vector (a section of `splitπ`).

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splits : freeMod Y 1 ⟶ freeMod Y 2 := freeDesc ![basisVec 1]

/-- `O → O²` followed by `O² → O`, the second coordinate, is zero.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma splitι_splitπ : splitι (Y := Y) ≫ splitπ = 0 :=
  hom_ext_free fun j => by fin_cases j; simp [splitι, splitπ]

/-- The splitting `O² = O ⊕ O` of `0 → O → O² → O → 0`.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitting : (ShortComplex.mk (splitι (Y := Y)) splitπ splitι_splitπ).Splitting where
  r := splitr
  s := splits
  f_r := hom_ext_free fun j => by fin_cases j; simp [splitι, splitr]
  s_g := hom_ext_free fun j => by fin_cases j; simp [splits, splitπ]
  id := hom_ext_free fun j => by
    fin_cases j <;> simp [Preadditive.comp_add, splitι, splitπ, splitr, splits]

end Free

/-- The split extension `0 → O → O² → O → 0` over `X = S = T = Spec ℚ`, a point of `Fl^2_{1,1}`
(`n₁ = n₂ = 1`, all three terms nonzero).
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose), pdf p. 39.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitExtensionPt : VectExtension (𝟙 pt) 1 1 where
  base := baseT
  sub := freeMod ((Over.pullback (𝟙 pt)).obj baseT).left 1
  mid := freeMod ((Over.pullback (𝟙 pt)).obj baseT).left 2
  quot := freeMod ((Over.pullback (𝟙 pt)).obj baseT).left 1
  ι := splitι
  π := splitπ
  zero := splitι_splitπ
  shortExact := splitting.shortExact
  sub_rank := isLocallyFreeOfRank_free _ 1
  mid_rank := isLocallyFreeOfRank_free _ 2
  quot_rank := isLocallyFreeOfRank_free _ 1

/-- `Spec ℚ` has dimension zero, so it is no curve.

Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma topologicalKrullDim_pt : topologicalKrullDim pt = 0 := by
  rw [show topologicalKrullDim pt = topologicalKrullDim (PrimeSpectrum ℚ) from rfl,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- The widening of `VectExtension`: `Fl^2_{1,1}` is evaluated over `X = Spec ℚ → S = Spec ℚ`, of
dimension zero, which the source excludes (`X` a curve), and has a point there whose middle term
is the image under `p_{1,1}` and whose outer terms are the image under `q_{1,1}`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose), pdf p. 39.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem vectExtension_pt :
    ((toMid (𝟙 pt) 1 1).obj splitExtensionPt).obj.obj.fiber = splitExtensionPt.mid ∧
      ((toSubQuot (𝟙 pt) 1 1).obj splitExtensionPt).fst = splitExtensionPt.sub ∧
      ((toSubQuot (𝟙 pt) 1 1).obj splitExtensionPt).snd = splitExtensionPt.quot ∧
      topologicalKrullDim pt = 0 :=
  ⟨rfl, rfl, rfl, topologicalKrullDim_pt⟩

end AlgebraicGeometry.VectExtension.WideningProbe
