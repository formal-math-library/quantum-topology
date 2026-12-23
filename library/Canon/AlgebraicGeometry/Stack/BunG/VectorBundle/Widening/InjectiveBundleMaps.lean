import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Topology.KrullDimension

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Pseudofunctor

namespace AlgebraicGeometry.injectiveBundleMaps.WideningProbe

attribute [-instance] CoGrothendieck.categoryStruct

/-- The point `Spec ℚ`.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
abbrev pt : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The test scheme `T = Spec ℚ` over `S = Spec ℚ`.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
abbrev baseT : Over pt := Over.mk (𝟙 pt)

section Free

variable {Y : Scheme.{0}}

/-- The free sheaf `O_Y^n`.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
abbrev freeMod (Y : Scheme.{0}) (n : ℕ) : Y.Modules :=
  SheafOfModules.free.{0} (R := Y.ringCatSheaf) (ULift.{0} (Fin n))

/-- The structure sheaf `O_Y` as an `O_Y`-module.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
abbrev unitMod (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- The generator `O → O^n` of the basis vector `j`.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
abbrev basisVec {n : ℕ} (j : Fin n) : unitMod Y ⟶ freeMod Y n :=
  SheafOfModules.ιFree (ULift.up j)

/-- A map out of `O^n`, by its values on the basis vectors.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def freeDesc {n : ℕ} {M : Y.Modules} (v : Fin n → (unitMod Y ⟶ M)) :
    freeMod Y n ⟶ M :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin n))) fun j => v j.down

/-- `freeDesc v` sends the basis vector `j` to `v j`.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
@[reassoc (attr := simp)]
lemma basisVec_freeDesc {n : ℕ} {M : Y.Modules}
    (v : Fin n → (unitMod Y ⟶ M)) (j : Fin n) :
    basisVec j ≫ freeDesc v = v j :=
  Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin n))) (fun j : ULift.{0} (Fin n) => v j.down) (ULift.up j)

/-- Maps out of `O` agree if they agree on the basis vector.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
lemma hom_ext_one {M : Y.Modules} {f g : freeMod Y 1 ⟶ M}
    (h : basisVec 0 ≫ f = basisVec 0 ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf)
    (ULift.{0} (Fin 1))) _ _ fun j => by
      obtain ⟨j⟩ := j
      fin_cases j
      exact h

/-- `O → O²`, the first basis vector.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def splitι : freeMod Y 1 ⟶ freeMod Y 2 := freeDesc ![basisVec 0]

/-- `O² → O`, the first coordinate.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def splitr : freeMod Y 2 ⟶ freeMod Y 1 := freeDesc ![basisVec 0, 0]

/-- The first coordinate retracts the first basis vector.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
lemma splitι_splitr : splitι (Y := Y) ≫ splitr = 𝟙 _ :=
  hom_ext_one (by simp [splitι, splitr])

end Free

/-- The first basis vector `O → O²` over `X = S = T = Spec ℚ`, pulled back to `X ×_S T`: a point
of `Hom_0(O, O²)(T)`, injective on every fibre (it has a retraction).
See more: fgv-whittaker-patterns, §2.4, pdf p. 7.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem splitι_mem :
    (Scheme.Modules.pullback ((Over.pullback (𝟙 pt)).obj baseT).hom).map splitι ∈
      injectiveBundleMaps (𝟙 pt) (freeMod pt 1) (freeMod pt 2) baseT := fun _ => by
  have : IsSplitMono (splitι (Y := pt)) := IsSplitMono.mk' ⟨splitr, splitι_splitr⟩
  infer_instance

/-- `Spec ℚ` has dimension zero, so it is no curve.

Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
lemma topologicalKrullDim_pt : topologicalKrullDim pt = 0 := by
  rw [show topologicalKrullDim pt = topologicalKrullDim (PrimeSpectrum ℚ) from rfl,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- The widening of `injectiveBundleMaps`: it is evaluated over `X = Spec ℚ → S = Spec ℚ`, of
dimension zero, which the source excludes (`X` a curve), at `M = O`, `M' = O²` of different
ranks, and has the point `O → O²` there.
See more: fgv-whittaker-patterns, §2.4, pdf p. 7.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem injectiveBundleMaps_pt :
    (Scheme.Modules.pullback ((Over.pullback (𝟙 pt)).obj baseT).hom).map splitι ∈
      injectiveBundleMaps (𝟙 pt) (freeMod pt 1) (freeMod pt 2) baseT ∧
    topologicalKrullDim pt = 0 :=
  ⟨splitι_mem, topologicalKrullDim_pt⟩

/-- The widening of `injectiveBundleMaps.torsionQuotient`: its value at the point `O → O²` of
`Hom_0(O, O²)` over `X = Spec ℚ` (dimension zero, no curve) is an `O`-module on `X ×_S T`.
See more: fgv-whittaker-patterns, §2.4, pdf p. 7.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def torsionQuotientPt : ((Over.pullback (𝟙 pt)).obj baseT).left.Modules :=
  injectiveBundleMaps.torsionQuotient (𝟙 pt) ⟨_, splitι_mem⟩

end AlgebraicGeometry.injectiveBundleMaps.WideningProbe
