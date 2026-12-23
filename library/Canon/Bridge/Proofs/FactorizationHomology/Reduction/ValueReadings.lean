/-
The values of a map on surfaces at a connected surface as factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Laws
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.EmptyValue
import Canon.Bridge.Proofs.FactorizationHomology.Reading.SurfaceCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionModelMap

/-!
# The value at a surface read as factorization homology

A map on families of surfaces which is a left Kan extension from the disks and has a category as
its value at a small connected surface gives on the discs of a topological surface, along a map of
systems from tame planes, a disc cocone to that category which is a factorization homology.

## Main definitions

* `FactorizationHomology.Bridge.readingDiscCocone`: the disc cocone.
* `FactorizationHomology.Bridge.readingComparison`: its comparison with the values at tame planes.

## Main results

* `FactorizationHomology.Bridge.isFactorizationHomology_readingDiscCocone`.
-/

universe w uM

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Topology

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor

variable {k : Type w} [CommRing k]

variable {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier]
  {K : PlaneCoordinates (disksReading 𝔽) A.carrier} (O : PlaneMultiplication K)
  (hO : O.IsBalanced) {B : Pr.{w, w, w + 1} k}
  (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽)) ⟨Disk2Op.planes 1, K.mem 1⟩ =
    PrOp.Fam.single B)
  (hone' : (K.one ⋙ oneEval eB).IsEquivalence)
  (hone : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
  {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  {M : Type uM} [TopologicalSpace M] {o : Canon.SurfaceOrientation M}
  (φ : DiscSystem.Map (DiscSystem.smooth S) (DiscSystem.disc o))
  [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {D : Pr.{w, w, w + 1} k}
  (eS : readObj (familiesData 𝔽) ⟨Mfld2Op.single S, trivial⟩ = PrOp.Fam.single D)

/-- The values at the surface, on unions of disks. -/
abbrev readingRestricted : (diskReading hA).PathCocone S (asPresentable D).carrier :=
  valueRestricted (familiesReading 𝔽) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
    isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    (D := asPresentable D) trivial (singleEquiv eS)

omit [BoundarylessManifold S.corners S] in
include hA in
/-- At a small surface where the map is a left Kan extension, the restricted values are
universal. -/
theorem isUniversal_readingRestricted (hS : Small.{w} S)
    (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽) :
    (diskReadingLinear hA).IsUniversal (D := asPresentable D) (readingRestricted hA eS) := by
  obtain ⟨E, eE, -, hU⟩ := exists_isUniversal_allTautCocone hA hS (hK S hS)
  obtain rfl : E = D := eq_of_single_eq_single (eE.symm.trans eS)
  unfold readingRestricted valueRestricted
  rw [singleEquiv_inverse]
  exact hU

include eB hone' hone in
omit [BraidedCategory A.carrier] [Canon.BalancedBraided A.carrier] in
/-- The multiplication at families of planes is universal on unions of planes. -/
theorem isUniversal_readingProducts :
    (valueProducts (familiesReading 𝔽) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
      isDiskFamily_singleObj
      (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
      (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
      (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
      (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _) O.ofDisk).IsUniversal
        (diskReadingLinear hA) :=
  fun n => isUniversal_unionProducts hA O eB hone' hone n

variable (hG : ∀ X f, (diskReadingLinear hA).IsLinearLeg (E := asPresentable D)
  ((readingRestricted hA eS).cocone.leg X f))

/-- The value at the surface, as a disc cocone. -/
abbrev readingDiscCocone : Canon.DiscCocone k A.carrier (asPresentable D).carrier o :=
  valueDiscCocone (familiesReading 𝔽) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
    isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    O.ofDisk (isUniversal_readingProducts hA O eB hone' hone) hO.ofDisk.laws_products φ
    (D := asPresentable D) trivial (singleEquiv eS) hG

/-- The values at tame planes compare with the disc cocone. -/
def readingComparison :
    DiscSystem.Comparison
      (O.ofDisk.surfaceOps (singleEquiv eS) (smoothModel S (K.ofDisk 𝔽).mem))
      (⟨(readingDiscCocone hA O hO eB hone' hone φ eS hG).relabel,
        (readingDiscCocone hA O hO eB hone' hone φ eS hG).fuse,
        (readingDiscCocone hA O hO eB hone' hone φ eS hG).unit⟩ : DiscSystem.Ops
          (S := DiscSystem.disc o) (readingDiscCocone hA O hO eB hone' hone φ eS hG).value)
      φ (𝟭 _) :=
  valueComparison (familiesReading 𝔽) (P₀ := IsDiskFamily.{w}) (fun _ _ => trivial)
    isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    O.ofDisk (isUniversal_readingProducts hA O eB hone' hone) hO.ofDisk.laws_products φ
    (D := asPresentable D) trivial (singleEquiv eS) hG

include hA in
/-- The disc cocone is a factorization homology. -/
theorem isFactorizationHomology_readingDiscCocone [ConnectedSpace S] (hS : Small.{w} S)
    (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽) :
    (readingDiscCocone hA O hO eB hone' hone φ eS
      (isUniversal_readingRestricted hA eS hS hK).isLinearLeg).IsFactorizationHomology :=
  isFactorizationHomology_valueDiscCocone (familiesReading 𝔽) (P₀ := IsDiskFamily.{w})
    (fun _ _ => trivial) isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    O.ofDisk (isUniversal_readingProducts hA O eB hone' hone) hO.ofDisk.laws_products φ
    (D := asPresentable D) trivial (singleEquiv eS) (isUniversal_readingRestricted hA eS hS hK)

omit [BoundarylessManifold S.corners S] in
/-- The distinguished object is the value at no tame planes. -/
theorem nonempty_readingDiscCocone_distinguished_iso
    (y : (smoothModel S (K.ofDisk 𝔽).mem).system.Y 0) :
    Nonempty ((readingDiscCocone hA O hO eB hone' hone φ eS hG).distinguished ≅
      (O.ofDisk.surfaceValue (singleEquiv eS) (smoothModel S (K.ofDisk 𝔽).mem)).obj y
        Fin.elim0) :=
  nonempty_valueDiscCocone_distinguished_iso (familiesReading 𝔽) (P₀ := IsDiskFamily.{w})
    (fun _ _ => trivial) isDiskFamily_singleObj
    (fun X => Cat.of (unaryValue (diskData_proj hA) isDiskFamily_singleObj X).carrier)
    (fun X => oneIncl (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun X => oneEval (readObj_singlePart (diskData_proj hA) isDiskFamily_singleObj X))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    O.ofDisk (isUniversal_readingProducts hA O eB hone' hone) hO.ofDisk.laws_products φ
    (D := asPresentable D) trivial (singleEquiv eS) hG y

end FactorizationHomology.Bridge

end
