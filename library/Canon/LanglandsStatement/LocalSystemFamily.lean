import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity
import Canon.LanglandsStatement.LocalSystemPoints.Restriction
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.LanglandsStatement.SpectralFamily

/-!
# Maps out of and into the family of sheaves on spectral spaces

Keeping the colours of the factorisation operad takes the spectral family to the representations,
keeping the scalar colours takes it to the modules, and the sheaves on the prestack of local
systems map to the fibre over the module without labels.

## Main definitions

* `LanglandsStatement.spectralFamily.keepColours`, `keepScalars`: the restrictions.
* `LanglandsStatement.spectralFamily.fromSheaves`: the sheaves on `localSystems X W` in the fibre
  over the module without labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points of the spaces of representations over colours of the factorisation operad among
those of the spectral spaces, with their dg algebras. -/
def spectralFamily.colourPoints :
    pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W) ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
        (pullback.condition.trans (Category.assoc _ _ _).symm) ≫
      representationPointsToLocalSystemPoints X W)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, representationPointsToLocalSystemPoints_toAlgebras,
        pullback.lift_snd_assoc, Category.assoc, pullback.condition, Category.assoc])

omit [CharZero k] in
/-- They lie over the operations. -/
theorem spectralFamily.colourPoints_toOperation :
    spectralFamily.colourPoints X W ≫
        pullback.fst _ _ ≫ localSystemPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding.{u + 1}) := by
  rw [spectralFamily.colourPoints, pullback.lift_fst_assoc, Category.assoc,
    representationPointsToLocalSystemPoints_toOperation, pullback.lift_fst_assoc]

/-- **Keeping the colours of the factorisation operad**: from the spectral family to the
representations, a sheaf over a tuple keeping its values at the operations among these colours,
read at the maps of formal neighbourhoods that the evaluations give.  `X` is any scheme over any
field `k` of characteristic zero and `W` any prestack; the source has a smooth and complete curve
over an algebraically closed field, and `pt/G`.

See more: gaitsgory-outline-gl2 p.33
Convention: auxiliary, the identity on the objects of QCoh(Y_Ran(X)), which are those of Rep(G)_Ran(X) for Y = pt/G: the library has them twice, as `representationFamily` and over the colours of `spectralFamily`, by which they act; no push-forward to the point is taken, and no functor of (4.2) is meant. -/
def spectralFamily.keepColours : spectralFamily X W ⟶ representationFamily X W :=
  correspondenceFamily.keep algebraEmbedding (moduleFamilyProj k)
    (spectralFamily.colourPoints X W) (spectralFamily.colourPoints_toOperation X W)
    (pullback.lift_snd _ _ _)

omit [CharZero k] in
/-- It lies over forgetting the module and the scalars. -/
theorem spectralFamily.keepColours_proj :
    spectralFamily.keepColours X W ≫ representationFamily.proj X W =
      spectralFamily.proj X W ≫ nerveMap algebraPart :=
  correspondenceFamily.keep_proj _ _ _ _ _

/-- The points over operations with scalar output among those of the spectral spaces, with their
dg algebras. -/
def spectralFamily.scalarColourPoints :
    pullback (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _) ⟶
      pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.lift
    (lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _) ≫
      scalarToLocalSystemPoints X W)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [localSystemPoints.toAlgebras, heckeTuples.toAlgebras, Category.assoc,
        reassoc_of% scalarToLocalSystemPoints_hom, reassoc_of% scalarTuples_hom,
        whiskerRight_snd, lift_snd, Category.assoc, pullback.condition])

omit [CharZero k] in
/-- They lie over the operations. -/
theorem spectralFamily.scalarColourPoints_toOperation :
    spectralFamily.scalarColourPoints X W ≫
        pullback.fst _ _ ≫ localSystemPoints.toOperation X W =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1}) := by
  rw [spectralFamily.scalarColourPoints, pullback.lift_fst_assoc, localSystemPoints.toOperation,
    Category.assoc, reassoc_of% scalarToLocalSystemPoints_hom, reassoc_of% scalarTuples_hom,
    whiskerRight_fst, lift_fst_assoc]

/-- **Keeping the scalar colours**: from the spectral family to the modules, which makes the
sheaves linear over complexes.  `X` is any scheme over any field `k` of characteristic zero and `W`
any prestack; the source has a smooth and complete curve over such a field, and `pt/G`.

See more: glc-i-construction-functor p.10
Convention: linearity over the ground field is carried by colours of scalars, and this map forgets every other colour. -/
def spectralFamily.keepScalars : spectralFamily X W ⟶ scalarFamily k :=
  correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k)
    (spectralFamily.scalarColourPoints X W) (spectralFamily.scalarColourPoints_toOperation X W)
    (pullback.lift_snd _ _ _)

omit [CharZero k] in
/-- It lies over forgetting the colours of the factorisation operad and the module. -/
theorem spectralFamily.keepScalars_proj :
    spectralFamily.keepScalars X W ≫ scalarFamily.proj k =
      spectralFamily.proj X W ≫ nerveMap scalarPart :=
  correspondenceFamily.keep_proj _ _ _ _ _

/-- **Sheaves on the prestack of local systems in the fibre over the module without labels**: a
sheaf gives at a point over the identity of the module its module at that point, by the map of
the point on the whole de Rham stack.  `X` is any scheme over any field `k` of characteristic zero;
the source has a smooth and complete curve over an algebraically closed field.

See more: gaitsgory-outline-gl2 p.33 ; glc-i-construction-functor p.10
Convention: auxiliary, the identity on the objects of QCoh(LocSys), for any prestack W in place of pt/G: the library has them twice, as QCoh of `localSystems` and over the module without labels in `spectralFamily`, where representations act on them; no adjoint is asserted, and no functor of (4.2) is meant. -/
def spectralFamily.fromSheaves : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶
    fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} 0)) :=
  correspondenceFamily.sectionsToFibre eq_moduleRoot _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (localSystems X W)) (identityPointsToDgPoints X W)
    (identityPointsToDgPoints_algebra X W)

end LanglandsStatement

end
