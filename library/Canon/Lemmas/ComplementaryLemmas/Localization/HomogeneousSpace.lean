import Canon.Lemmas.ComplementaryLemmas.Localization.EquivariantOperators
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient
import Canon.RepresentationTheory.Lie.Localization.HomogeneousSpace
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# The category of modules over twisted differential operators on a homogeneous space

The modules over the differential operators on an affine group `G` with a compatible action of a
subgroup `B` are modules over a ring. Those that belong to twisted differential operators on `G/B`
are closed under submodules, quotients and finite products, so they form an abelian category.

## Main results

* `ComplementaryLemmas.RegularFunctions.isTwisted_of_injective`,
  `ComplementaryLemmas.RegularFunctions.isTwisted_of_surjective`
* The instances that `ComplementaryLemmas.RegularFunctions.isTwisted` is closed under subobjects, quotients
  and finite products.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra Limits
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}
  {M N : ModuleCat.{u} (S.EquivariantOperators B)}
  {χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)}

/-- A module that embeds into one over twisted differential operators is one itself. -/
theorem isTwisted_of_injective (g : M ⟶ N) (hg : Function.Injective g.hom)
    (hN : S.isTwisted B χ N) : S.isTwisted B χ M :=
  IsAlgebraic.of_injective hN (toLinearMap g) hg (map_translation g) fun _ x ↦
    (map_add g.hom _ _).trans (congrArg₂ (· + ·) (map_operator g _ x) (map_scalar g _ x))

/-- A quotient of a module over twisted differential operators is one itself. -/
theorem isTwisted_of_surjective (g : M ⟶ N) (hg : Function.Surjective g.hom)
    (hM : S.isTwisted B χ M) : S.isTwisted B χ N :=
  IsAlgebraic.of_surjective hM (toLinearMap g) hg (map_translation g) fun _ x ↦
    (map_add g.hom _ _).trans (congrArg₂ (· + ·) (map_operator g _ x) (map_scalar g _ x))

instance : (S.isTwisted B χ).IsClosedUnderSubobjects where
  prop_of_mono g _ := isTwisted_of_injective g ((ModuleCat.mono_iff_injective g).1 inferInstance)

instance : (S.isTwisted B χ).IsClosedUnderQuotients where
  prop_of_epi g _ := isTwisted_of_surjective g ((ModuleCat.epi_iff_surjective g).1 inferInstance)

instance : (S.isTwisted B χ).ContainsZero where
  exists_zero := ⟨.of _ PUnit, ModuleCat.isZero_of_subsingleton _,
    isAlgebraic_of_forall_exists fun _ ↦ ⟨0, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

instance : (S.isTwisted B χ).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    classical
    have := Fintype.ofFinite J
    constructor
    rintro M ⟨p⟩
    let N (j : J) := p.diag.obj ⟨j⟩
    let e := DirectSum.linearEquivFunOnFintype k J fun j ↦ N j
    let f : M →ₗ[k] DirectSum J fun j ↦ N j :=
      e.symm.toLinearMap ∘ₗ LinearMap.pi fun j ↦ toLinearMap (p.π.app ⟨j⟩)
    have hf (x : M) (j : J) : f x j = (p.π.app ⟨j⟩).hom x := rfl
    refine IsAlgebraic.of_injective (IsAlgebraic.directSum fun j ↦ p.prop_diag_obj ⟨j⟩) f
      (fun x y h ↦ ?_) (fun b x ↦ DFinsupp.ext fun j ↦ ?_) fun η x ↦ DFinsupp.ext fun j ↦ ?_
    · exact Concrete.isLimit_ext _ p.isLimit x y fun j ↦ DFunLike.congr_fun h j.as
    · exact map_translation (p.π.app ⟨j⟩) b x
    · exact (map_add (p.π.app ⟨j⟩).hom _ _).trans
        (congrArg₂ (· + ·) (map_operator (p.π.app ⟨j⟩) _ x) (map_scalar (p.π.app ⟨j⟩) _ x))

end ComplementaryLemmas.RegularFunctions
