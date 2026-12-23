import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The functor tensor product of enriched functors

For a tensored `V`-category `M`, a contravariant `V`-functor `G` from `D` to `V` and a `V`-functor
`F : D → M`, the functor tensor product `G ⊗_D F` is a coequalizer in the underlying category of
`M` of the two actions of `D`, on `G` and on `F`.

## Main definitions

* `CategoryTheory.EnrichedTensor.homEquiv`: maps out of a tensor in the underlying category.
* `CategoryTheory.enrichedFunctorTensorProduct`: the object `G ⊗_D F`.
-/

universe w u u₁ u₂

open CategoryTheory MonoidalCategory Opposite Limits

namespace CategoryTheory

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

theorem EnrichedTensor.unit_comp_eq {v : V} {m : M} (T : EnrichedTensor V v m) (n : M)
    (g : 𝟙_ V ⟶ (T.obj ⟶[V] n)) :
    T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj n =
      (ρ_ v).inv ≫ MonoidalClosed.uncurry (g ≫ (T.homIso n).hom) := by
  change _ = (ρ_ v).inv ≫ MonoidalClosed.uncurry (g ≫ tensorComparison V T.unit n)
  rw [MonoidalClosed.uncurry_natural_left, tensorComparison, MonoidalClosed.uncurry_curry,
    whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- A map out of a tensor `v ⊗ m` in the underlying category is the same as a map `v ⟶ M(m, n)`:
the unit of the tensor followed by composition with the map. -/
noncomputable def EnrichedTensor.homEquiv {v : V} {m : M} (T : EnrichedTensor V v m) (n : M) :
    (ForgetEnrichment.of V T.obj ⟶ ForgetEnrichment.of V n) ≃ (v ⟶ (m ⟶[V] n)) where
  toFun f := T.unit ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V f ≫ eComp V m T.obj n
  invFun φ :=
    ForgetEnrichment.homOf V (MonoidalClosed.curry ((ρ_ v).hom ≫ φ) ≫ (T.homIso n).inv)
  left_inv f := by
    refine (congrArg (fun x => ForgetEnrichment.homOf V
      (MonoidalClosed.curry ((ρ_ v).hom ≫ x) ≫ (T.homIso n).inv))
      (T.unit_comp_eq n (ForgetEnrichment.homTo V f))).trans ?_
    rw [Iso.hom_inv_id_assoc, MonoidalClosed.curry_uncurry, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  right_inv φ := by
    refine (T.unit_comp_eq n
      (MonoidalClosed.curry ((ρ_ v).hom ≫ φ) ≫ (T.homIso n).inv)).trans ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry_curry,
      Iso.inv_hom_id_assoc]

section Product

variable [BraidedCategory V] {D : Type u₂} [EnrichedCategory V D]
  [EnrichedCategory.Tensored V M]

variable (V) in
/-- A chosen tensor `v ⊗ m`. -/
noncomputable def enrichedTensorChoice (v : V) (m : M) : EnrichedTensor V v m :=
  (EnrichedCategory.Tensored.nonempty_tensor v m).some

/-- The summand `G d ⊗ F d` at an object `d`. -/
noncomputable abbrev EnrichedFunctor.tensorSummand (G : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) (d : D) : ForgetEnrichment V M :=
  ForgetEnrichment.of V (enrichedTensorChoice V (G.obj (op d)) (F.obj d)).obj

/-- The summand `(D(d, d') ⊗ G d') ⊗ F d` at a pair of objects. -/
noncomputable abbrev EnrichedFunctor.tensorPairSummand (G : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) (p : D × D) : ForgetEnrichment V M :=
  ForgetEnrichment.of V
    (enrichedTensorChoice V ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1)).obj

/-- The action of `D(d, d')` on `G`, from the summand at `(d, d')` to the summand at `d`. -/
noncomputable def EnrichedFunctor.tensorContra (G : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) (p : D × D) :
    G.tensorPairSummand F p ⟶ G.tensorSummand F p.1 :=
  ((enrichedTensorChoice V _ _).homEquiv _).symm
    (G.contraAction p.1 p.2 ≫ (enrichedTensorChoice V (G.obj (op p.1)) (F.obj p.1)).unit)

/-- The action of `D(d, d')` on `F`, from the summand at `(d, d')` to the summand at `d'`. -/
noncomputable def EnrichedFunctor.tensorCo (G : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) (p : D × D) :
    G.tensorPairSummand F p ⟶ G.tensorSummand F p.2 :=
  ((enrichedTensorChoice V _ _).homEquiv _).symm
    ((F.map p.1 p.2 ⊗ₘ (enrichedTensorChoice V (G.obj (op p.2)) (F.obj p.2)).unit) ≫ eComp V _ _ _)

/-- The *functor tensor product* `G ⊗_D F` of a contravariant `V`-functor `G` from `D` to `V` and
a `V`-functor `F : D → M` with values in a tensored `V`-category: the coequalizer, in the
underlying category of `M`, of the two maps
`∐_{d, d'} (D(d, d') ⊗ G d') ⊗ F d ⇉ ∐_d G d ⊗ F d`, one acting on `G` and landing in the summand
at `d`, the other acting on `F` and landing in the summand at `d'`.

See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2); Mandell, May, Equivariant orthogonal spectra and S-modules; Loregian, This
is the (co)end, my only (co)friend, arXiv:1501.02503v4
Original citation: Riehl (2014), Categorical homotopy theory, p.106.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2); Mandell, May, Equivariant orthogonal spectra and S-modules; Loregian, This
is the (co)end, my only (co)friend, arXiv:1501.02503v4
Convention: the threefold tensor is written `(D(d, d') ⊗ G d') ⊗ F d`, canonically isomorphic to `D(d, d') ⊗ (G d' ⊗ F d)`; the tensors and the coequalizer are chosen, and other choices give a uniquely isomorphic object; `V` may be braided, `D(d, d')` passing `G d'` by the inverse braiding as in `EnrichedCowedge`. -/
noncomputable def enrichedFunctorTensorProduct (G : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) [HasCoproduct (G.tensorSummand F)]
    [HasCoproduct (G.tensorPairSummand F)]
    [HasCoequalizers (ForgetEnrichment V M)] : M :=
  ForgetEnrichment.to V (coequalizer
    (Sigma.desc fun p : D × D => G.tensorContra F p ≫ Sigma.ι (G.tensorSummand F) p.1)
    (Sigma.desc fun p : D × D => G.tensorCo F p ≫ Sigma.ι (G.tensorSummand F) p.2))

end Product

end CategoryTheory
