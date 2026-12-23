/-
The factorization algebra of a ribbon category on an oriented surface.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.PrTensor.IndCompletion
import Canon.PrTensor.OperadObject
import Canon.Published2.LinearPresheaf.RestrictedYoneda
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# The factorization algebra of a ribbon category

A `k`-linear ribbon category `C` gives its ind-completion the structure of a balanced braided
category in `Pr^L_k`, hence an algebra over the oriented disks.  Its factorization homology is a
left Kan extension to oriented surfaces: this functor is the factorization algebra of `C`, and its
restriction to the open subsets of one surface is the factorization algebra of `C` on that surface.
If the ind-completion of `C` has not all colimits, the free completion of `C` takes its place.

## Main definitions

* `ComplementaryLemmas.IsPresentableCompletion k I`: the functor `I : C ⥤ B` makes `B` the presentable
  category through which `C` enters `Pr^L_k`.
* `FactorizationHomology.Mfld2Op.opens M`: the open subsets of a surface `M` with their
  inclusions, as a diagram in the ∞-category of surfaces.
* `FactorizationHomology.IsRibbonFactorizationAlgebra k θ F`: the functor `F` on oriented
  surfaces is `M ↦ ∫_M C` for the ribbon category `(C, θ)`.
-/

universe u w

open CategoryTheory MonoidalCategory Simplicial TopologicalSpace

noncomputable section

/-- A linear functor `I : C ⥤ B` makes `B` the *presentable completion* of the `k`-linear category
`C`, through which `C` enters `Pr^L_k`:

* if the category `Ind C` of ind-objects has all small colimits, as it has when `C` has finite
  colimits, then `I` is an ind-completion;
* otherwise `I` is the free completion of `C` under colimits: the functor `Y ↦ Hom(I -, Y)` is an
  equivalence of `B` with the category of `k`-linear presheaves on `C`.

The first case alone would leave out the categories without finite colimits, such as the category
with one object and only the scalars as morphisms. -/
def ComplementaryLemmas.IsPresentableCompletion (k : Type w) [Field k] {C : Type (w + 1)} [Category.{w} C]
    [Preadditive C] [Linear k C] {B : Type (w + 1)} [Category.{w} B] [Preadditive B] [Linear k B]
    (I : C ⥤ B) [I.Additive] [I.Linear k] : Prop :=
  (Limits.HasColimitsOfSize.{w, w} (Ind C) → PrTensor.IsIndCompletion I) ∧
    (¬ Limits.HasColimitsOfSize.{w, w} (Ind C) →
      (Published2.LinearPresheaf.restrictedYoneda k I).IsEquivalence)

namespace FactorizationHomology

/-- The category of open subsets of a surface and their inclusions, with its objects in the
universe of the ∞-category of surfaces. -/
abbrev Surface.OpensCat {s : Bool} (M : Surface.{u} s) : Type (u + 1) :=
  InducedCategory (Opens M) (ULift.down : ULift.{u + 1} (Opens M) → Opens M)

namespace Mfld2Op

variable {s : Bool} (M : Surface.{u} s)

/-- The functor that sends an open subset `U` of the surface `M` to the one-member family of the
surface `U` and an inclusion to the inclusion of surfaces. -/
def opens.functor : M.OpensCat ⥤
    InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) where
  obj U := InfinityCat.OperadicNerve.Fam.singleObj _ _ (M.restrict U.down)
  map h := singleHom (M.homOfLE (leOfHom h.hom))
  map_id U := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun g => (Sum.inr ⟨(0 : Fin 1), g⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (M.restrict U.down ⟶ M.restrict U.down))))
      (M.homOfLE_refl U.down)
  map_comp {U V W} f g := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun g => (Sum.inr ⟨(0 : Fin 1), g⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (M.restrict U.down ⟶ M.restrict W.down))))
      (M.homOfLE_comp (leOfHom f.hom) (leOfHom g.hom)).symm

theorem opens.functor_comp_indexFunctor :
    opens.functor M ⋙ InfinityCat.OperadicNerve.Fam.indexFunctor _ _ =
      (Functor.const _).obj (InfinityCat.FinPtd.of.{u + 1} 1) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun U V f => heq_of_eq ?_
  funext (i : Fin 1)
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

theorem opens.map_comp_proj :
    (nerveMap (opens.functor M) ≫ Mfld2Op.ofNerve s) ≫ (Mfld2Op.{u} s).2 =
      SSet.const (InfinityCat.NFin.pt 1) := by
  ext d x
  refine (Mfld2Op.proj_ofNerve s d _).trans ?_
  refine (congrArg (fun F : M.OpensCat ⥤ InfinityCat.FinPtd.{u + 1} =>
    (show ComposableArrows M.OpensCat d.unop.len from x) ⋙ F)
    (opens.functor_comp_indexFunctor M)).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq rfl

/-- The open subsets of a surface `M`, ordered by inclusion, as a diagram in the ∞-category of
surfaces: an open subset goes to itself, with the restricted framing or orientation, and an
inclusion to the edge of that embedding. -/
def opens : nerve M.OpensCat ⟶
    (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (nerveMap (opens.functor M) ≫ Mfld2Op.ofNerve s)
    (InfinityCat.range_le_fibre _ _ _ (opens.map_comp_proj M))

end Mfld2Op

/-- The functor `F` from the ∞-category of oriented surfaces to the ∞-category `Pr^L_k` is the
*factorization algebra of the ribbon category* `(C, θ)`: the functor `M ↦ ∫_M C`.

That is, `C` is an essentially small `k`-linear ribbon category and there are

* a category `B` in `Pr^L_k` with the functor `I : C ⥤ B` that makes it the presentable completion
  of `C`: the ind-completion, or the free completion if the ind-completion has not all colimits;
* a braided monoidal structure and a twist `ϑ` on `B` that extend those of `C`: `I` is linear and
  braided monoidal and carries `θ` to `ϑ`;
* an algebra `𝔸` over the oriented disks that is the algebra of the balanced category `(B, ϑ)`,
  so that its tensor product is cocontinuous in each variable;

such that `F` is a left Kan extension of `𝔸` along the inclusion of disks in surfaces.

For a surface `M` the composite `Mfld2Op.opens M ≫ F` is the assignment `U ↦ ∫_U C` on the open
subsets of `M` with the maps of the inclusions, the factorization algebra of `C` on `M`.

The ind-completion of `C`, through which the source sends every `C`, lies in `Pr^L_k` only when it
has all colimits. For the category with one object and only the scalars as morphisms it has not.

A surface has its points in the universe `w + 1`. The colimit of the Kan extension is asked at the
surfaces with a `w`-small set of points.

See more: standard; korinman-stated-skein-survey p.53
Convention: a relation, met by every ind-completion, algebra and left Kan extension; where the ind-completion lacks colimits, and so is not presentable, the free completion of `C` takes its place; surfaces have points in universe `w + 1`, the colimit is asked at those with a `w`-small point set. -/
def IsRibbonFactorizationAlgebra (k : Type w) [Field k] {C : Type (w + 1)} [Category.{w} C]
    [EssentiallySmall.{w} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (θ : 𝟭 C ≅ 𝟭 C)
    (F : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k) : SSet.{w + 2})) : Prop :=
  TensorCat.IsRibbon θ ∧
    ∃ (B : CategoryTheory.Pr.{w, w, w + 1} k) (_ : MonoidalCategory B.carrier)
      (_ : BraidedCategory B.carrier) (ϑ : 𝟭 B.carrier ≅ 𝟭 B.carrier) (I : C ⥤ B.carrier)
      (_ : I.Additive) (_ : I.Linear k) (_ : I.Braided),
      ComplementaryLemmas.IsPresentableCompletion k I ∧
        (∀ X, ϑ.hom.app (I.obj X) = I.map (θ.hom.app X)) ∧
        ∃ 𝔸, IsDiskAlgebraOf 𝔸 B ϑ ∧
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrTensor.PrOp.proj k) 𝔸 F

end FactorizationHomology
