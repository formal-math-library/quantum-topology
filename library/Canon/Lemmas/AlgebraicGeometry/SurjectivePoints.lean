import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Points of surjective families of morphisms in fields

Along a jointly surjective family of morphisms of schemes over a ring every point with values in
a field lifts after an extension of the field: to the residue field of a point of the fibre.

## Main results

* `AlgebraicGeometry.Scheme.exists_schemePoints_extension`.
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- Along a jointly surjective family a point in a field lifts over an extension of the field. -/
theorem exists_schemePoints_extension {k : Type u} [CommRing k]
    {Y : Over (Spec (CommRingCat.of k))} {ι : Type*} {X : ι → Over (Spec (CommRingCat.of k))}
    (f : ∀ i, X i ⟶ Y) (hf : ∀ y : Y.left, ∃ i x, (f i).left x = y) (L : Type u) [Field L]
    [Algebra k L] (y : ((schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k L)) :
    ∃ (i : ι) (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L')
      (x : ((schemePoints (CommRingCat.of k)).obj (X i)).obj (CommAlgCat.of k L')),
      ((schemePoints (CommRingCat.of k)).map (f i)).app _ x =
        ((schemePoints (CommRingCat.of k)).obj Y).map (CommAlgCat.ofHom g) y := by
  let l : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L)) ⟶ Y := y
  obtain ⟨i, x, hx⟩ := hf (l.left (default : PrimeSpectrum L))
  let P := pullback (f i).left l.left
  obtain ⟨z, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := (f i).left) (g := l.left) x
      (default : PrimeSpectrum L) hx
  let m := P.fromSpecResidueField z
  let g₀ : CommRingCat.of L ⟶ P.residueField z :=
    Spec.preimage (m ≫ pullback.snd (f i).left l.left)
  let : Algebra k (P.residueField z) := (g₀.hom.comp (algebraMap k L)).toAlgebra
  let g : L →ₐ[k] P.residueField z := { g₀.hom with commutes' := fun _ => rfl }
  have hg : ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op).left =
      m ≫ pullback.snd (f i).left l.left := Spec.map_preimage _
  refine ⟨i, P.residueField z, inferInstance, inferInstance, g,
    Over.homMk (m ≫ pullback.fst (f i).left l.left) ?_, Over.OverMorphism.ext ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
      ((congrArg (_ ≫ ·) (Over.w (f i)).symm).trans ((pullback.condition_assoc _).trans
        (congrArg (_ ≫ ·) (Over.w l))))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hg.symm).trans
            (Over.w ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op)))))
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l.left) hg.symm)))

end AlgebraicGeometry.Scheme
