import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.SquareRootDet
import Canon.ClassicalLanglands.BunDeformation
import Canon.FurtherNotions.BorelBundle
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The square root of the determinant on `Bun_T` and `Bun_N`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra FurtherNotions.BorelBundle

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The square root of the determinant bundle on `Bun_T` and on `Bun_{N,F}`: `det_G` and `R` are
line bundles; the pullback of `det_G` along `Bun_B → Bun_G` is the pullback along `Bun_B → Bun_T` of
its restriction to `Bun_T`; this restriction is `R ⊗ R`; and on the fibre `Bun_{N,F}` of
`Bun_B → Bun_T` at a `T`-bundle `F` the pullback of `det_G` is the square of the constant line with
fibre `R_F`.

Catalogue: qt-thm-w-gl-square-root-of-determinant-on-bun-n
First proved or stated (we believe): Standard. -/
theorem squareRoot_determinant_bun (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (θ : C.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    (Bun.detAdjoint H C).IsLineBundle ∧ (P.radicalDet C θ).IsLineBundle ∧
      Nonempty ((Bun.detAdjoint H C).pullbackAlong (borelToGroup P C) rfl ≅
        ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl).pullbackAlong
          (borelToTorus P C hG) rfl) ∧
      Nonempty ((Bun.detAdjoint H C).pullbackAlong (torusToGroup P C) rfl ≅
        (P.radicalDet C θ).tensor (P.radicalDet C θ)) ∧
      ∀ F : SchemeTorsor
          ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C,
        Nonempty ((Bun.detAdjoint H C).pullback (fixedTorusToGroup P C F) ≅
          (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F))).tensor
            (StackModule.const _ ((P.radicalDet C θ).obj (Bun.ofTorsor F)))) :=
  sorry

end ClassicalLanglands

end
