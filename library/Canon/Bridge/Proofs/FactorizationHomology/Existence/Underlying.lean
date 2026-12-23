/-
The factorization homology functor underlying a functor with a module at an interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Assembly
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor

/-!
# The underlying factorization homology functor

A symmetric monoidal functor of families of surfaces that is left Kan extended from disks gives
a factorization homology functor between the underlying ∞-categories. So a module at the marked
interval and a distinguished object of one functor are all that the surface of a gluing pattern
asks of the existence of factorization homology.

* `FactorizationHomology.Bridge.isSurfaceFactorizationHomology_underlyingMap`.
* `FactorizationHomology.Bridge.exists_moduleOfPattern`.
-/

universe w

open CategoryTheory MonoidalCategory PrTensor InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}

/-- The underlying map of a left Kan extension of a disk algebra is factorization homology. -/
theorem isSurfaceFactorizationHomology_underlyingMap
    (h : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
    (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
    (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽) :
    IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
      ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) (underlyingMap 𝔽 h) :=
  ⟨hA, preimage_ι_comp_underlyingMap 𝔽 h, (isLeftKanExtendedFromDisk2_iff false 𝔽 h).1 hK⟩

/-- A module at the marked interval and a distinguished object of one functor give the data
asked of the surface of a gluing pattern. -/
theorem exists_moduleOfPattern {k : Type w} [Field k]
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {A M : Pr.{w, w, w + 1} k}
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {n : ℕ} (P : Surface.GluingPattern n) (O : M.carrier)
    (hM : IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M)
    (hO : IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{w + 1} P).1 M O) :
    ∃ F, ModuleOfPattern θ P 𝔽 F M O :=
  ⟨underlyingMap 𝔽 hM.1.2.1.1, underlyingMap_ι _ _,
    isSurfaceFactorizationHomology_underlyingMap hM.1.2.1.1 hM.1.1.1 hM.1.2.2, hM.1.1, hM, hO⟩

end FactorizationHomology.Bridge

end
