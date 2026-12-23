import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategory

/-!
# Left modules among infinity-categories as left-tensored infinity-categories

A coCartesian fibration over `K × Δ¹` amounts to a map between its restrictions to the two ends of
`Δ¹`, which sends an object over `(k, 0)` to the target of a coCartesian edge over `{k} × Δ¹`.  No
such edges need to be chosen: the coCartesian edges form an infinity-category, equivalent to the
first restriction by their sources, and the map takes the target.

A left module `M` over an algebra `A` among infinity-categories is a diagram on `N(Δᵒᵖ) × Δ¹`, with
the values `A × ⋯ × A × M` and `A × ⋯ × A` at the two ends.  The fibration that it classifies
amounts to an infinity-category left tensored over a monoidal one.  A left module in a symmetric
monoidal infinity-category over `Pr^L` gives such a diagram.

## Main definitions

* `InfinityCat.transportArrows P`: the coCartesian edges over the edges `{k} × Δ¹`, with their
  targets.
* `InfinityCat.IsAssociatedMap P q r`: the map `r` is the one that `P` amounts to.
* `InfinityCat.IsModuleCategory χ p r`: the left-tensored infinity-category `r` is the left module
  `χ`.
* `InfinityCat.moduleDiagram q U N`: the diagram of infinity-categories of a left module `N`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

section Cylinder

variable {K E X Y : SSet.{u}} (P : E ⟶ K ⊗ Δ[1])

/-- The part of `E` over the last end of `K × Δ¹`. -/
noncomputable abbrev lastPart : E.Subcomplex :=
  fibre (P ≫ snd K Δ[1]) (stdSimplex.obj₀Equiv.symm 1)

/-- The projection of the last part of `E` to `K`. -/
noncomputable abbrev lastPart.proj : (lastPart P : SSet.{u}) ⟶ K :=
  (lastPart P).ι ≫ P ≫ fst K Δ[1]

/-- The infinity-category of the coCartesian edges of `E` over the edges `{k} × Δ¹` of
`K × Δ¹`. -/
noncomputable abbrev transportArrows : SSet.{u} :=
  coCartesianArrowsOver P (MonoidalClosed.curry (β_ Δ[1] K).hom)

/-- The projection of the coCartesian edges over `{k} × Δ¹` to `k`. -/
noncomputable abbrev transportArrows.proj : transportArrows P ⟶ K :=
  coCartesianArrowsOver.proj _ _

/-- The map that sends a coCartesian edge over `{k} × Δ¹` to its target. -/
noncomputable def transportArrows.target : transportArrows P ⟶ lastPart P :=
  Subcomplex.lift (coCartesianArrowsOver.finish _ _) (range_le_fibre _ _ _ (by
    rw [← Category.assoc, coCartesianArrowsOver.finish_comp]
    rfl))

/-- A map `r : X ⟶ Y` over `K`, with `q : Y ⟶ K`, is *associated to* the coCartesian fibration `P`
over `K × Δ¹` if it is equivalent, over `K`, to the map that sends a coCartesian edge over
`{k} × Δ¹` to its target. -/
def IsAssociatedMap (q : Y ⟶ K) (r : X ⟶ Y) : Prop :=
  ∃ (m : transportArrows P ⟶ X) (t : (lastPart P : SSet.{u}) ⟶ Y),
    IsEquivalenceOver (transportArrows.proj P) (r ≫ q) m ∧
      IsEquivalenceOver (lastPart.proj P) q t ∧
        AreNaturallyEquivalentOver q (m ≫ r) (transportArrows.target P ≫ t)

end Cylinder

/-- Let `χ` be a left module among infinity-categories, as a diagram on `N(Δᵒᵖ) × Δ¹`.  The
infinity-category `r : M ⟶ T`, left tensored over the monoidal infinity-category `p`, *is the left
module* `χ` if it is classified by `χ`: it is the map that the coCartesian fibration of `χ` amounts
to.  So `T` is the algebra of `χ`, and it acts on the infinity-category of the module.  The diagrams
with such an `r` are exactly the left action objects, those with Segal's conditions
(`InfinityCat.exists_isModuleCategory_iff_isLeftAction`).  Up to equivalence there is only one such
`r` for each `χ` (`InfinityCat.IsModuleCategory.exists_isEquivalenceOver`).  If `χ` is the
restriction along `γ : N(Δᵒᵖ) × Δ¹ ⟶ LM^⊗` of the functor that classifies an infinity-category `q`
over `LM^⊗`, as in Remark 4.2.1.21, then the `r` for `χ` are the left-tensored infinity-categories
equivalent to the map from `M^⊛` of Notation 4.2.2.17.

See more: lurie-ha p.508 ; lurie-ha p.514 ; lurie-ha p.516 ; lurie-ha p.518
Convention: left modules are taken in the model over `N(Δᵒᵖ) × Δ¹`, and M^⊛ is formed of coCartesian edges as in Notation 4.2.2.17; that `χ` is a left action object is asked of the fibration, by Segal's conditions for `p` and `r`. -/
def IsModuleCategory (χ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u})
    {T M : SSet.{u}} (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T) : Prop :=
  IsLeftTensored p r ∧ IsAssociatedMap (catElements.proj χ) p r

/-- The diagram of infinity-categories on `N(Δᵒᵖ) × Δ¹` that a left module `N` in `q` gives through
a lax symmetric monoidal functor `U` to presentable infinity-categories.  For a module `M` over an
algebra `A` its values at `[n]` are the product of `n` copies of `A` and of `M` at the end `0`, and
the product of `n` copies of `A` at the end `1`. -/
noncomputable def moduleDiagram {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (N : NDelta.{u + 1} 1 ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})) :
    SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u} :=
  (LeftStraighten.Family.uliftTensorIso (NDelta.{u} 1) ⦋1⦌).inv ≫
    liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ (β_ _ _).hom ≫
      MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst _ _ ≫ U ≫
        PrLTensor.inclusion ≫ CatInftyTimes.product

end InfinityCat
