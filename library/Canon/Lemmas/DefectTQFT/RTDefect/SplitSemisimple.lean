import Canon.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Modularization

/-!
# Examples of split semisimple categories

Fusion categories over algebraically closed fields, finite-dimensional vector spaces, graded
vector spaces and the pointed categories of bicharacters are semisimple with scalar
endomorphisms of their simple objects, and Schur's lemma holds in them.

## Main results

* `DefectTQFT.RTDefect.IsSplitSemisimple.of_isLocallyFinite`
* `DefectTQFT.RTDefect.IsSplitSemisimple.of_isFusion`
* `DefectTQFT.RTDefect.IsSplitSemisimple.fgModuleCat`
* `DefectTQFT.RTDefect.IsSplitSemisimple.vecG`
* `DefectTQFT.RTDefect.IsSplitSemisimple.pointed`
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace DefectTQFT.RTDefect.IsSplitSemisimple

/-- A semisimple category with kernels and scalar endomorphisms of its simple objects is split
semisimple, by Schur's lemma. -/
theorem of_hasKernels {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [Limits.HasKernels C] (h : IsSemisimple C)
    (h' : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) : IsSplitSemisimple k C :=
  ⟨h, h', fun _ _ _ _ _ => isIso_of_hom_simple⟩

/-- A locally finite semisimple category is split semisimple as soon as the endomorphisms of its
simple objects are scalars: being abelian, it satisfies Schur's lemma. -/
theorem of_isLocallyFinite {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [h : IsLocallyFinite k C] [hs : IsSemisimple C]
    (he : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsSplitSemisimple k C :=
  have := IsLocallyFinite.hasKernels k C
  of_hasKernels hs he

/-- A fusion category over an algebraically closed field is split semisimple. -/
theorem of_isFusion {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (h : IsFusion k C) :
    IsSplitSemisimple k C :=
  have := IsLocallyFinite.hasKernels k C
  of_hasKernels h.toIsSemisimple fun X _ => IsLocallyFinite.bijective_algebraMap_end k X

/-- Finite-dimensional vector spaces are split semisimple over any field. -/
theorem fgModuleCat (k : Type u) [Field k] : IsSplitSemisimple k (FGModuleCat.{u} k) :=
  of_hasKernels fgModuleCat_isSemisimple fun X _ =>
    (fgModuleCat_bijective_algebraMap_end_iff X).2 (fgModuleCat_finrank_eq_one_of_simple X)

/-- Graded vector spaces of a finite group are split semisimple. -/
theorem vecG {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : IsSplitSemisimple k (VecG k ω) :=
  have h := VecG.isFusion (k := k) (ω := ω)
  have := IsLocallyFinite.hasKernels k (VecG k ω)
  of_hasKernels h.toIsSemisimple fun X _ => VecG.bijective_algebraMap_end_of_simple X

/-- The pointed category of a bicharacter over a field is split semisimple. -/
theorem pointed {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (b : Bicharacter G k) :
    IsSplitSemisimple k (Pointed b) :=
  ⟨⟨fun X => IsSemisimpleObject.of_simple X⟩, fun X _ => Pointed.bijective_algebraMap_end X,
    fun _ _ f _ _ hf =>
      have hs : Pointed.scalar f ≠ 0 := fun h => hf (Pointed.hom_ext h)
      have : Mono f := ⟨fun _ _ h =>
        Pointed.hom_ext (mul_right_cancel₀ hs (congrArg Pointed.scalar h))⟩
      isIso_of_mono_of_nonzero hf⟩

end DefectTQFT.RTDefect.IsSplitSemisimple
