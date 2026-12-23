import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesPresheaf
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.FullEmbedding

/-!
# The values of right adjoint functors are a full embedding

If restriction along `i : J ⟶ C` embeds `RFun(Cᵒᵖ, D)` fully into `Fun(Jᵒᵖ, D)` and `ιD` embeds
`D` fully into presheaves on `J'`, the presheaves of values embed `RFun(Cᵒᵖ, D)` fully into the
presheaves on `J ⊗ J'`: they are the composite of the two followed by uncurrying.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.isFullEmbedding_valuesPresheaf`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

/-- **The presheaves of values embed fully.** -/
theorem isFullEmbedding_valuesPresheaf {C D J J' : SSet.{w + 1}}
    [Quasicategory J] [Quasicategory J'] {i : J ⟶ C}
    {ιD : D ⟶ presheaves.{w} J'}
    (hR : IsFullEmbedding
      ((rightAdjointFunctors C.op D).ι ≫ (MonoidalClosed.pre (opFunctor.map i)).app D))
    (hι : IsFullEmbedding ιD) : IsFullEmbedding (valuesPresheaf i ιD) := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory J.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory J'.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (J ⊗ J').op := SSet.JoyalHorn.quasicategory_op
  let p : (J ⊗ J').op ⟶ J.op ⊗ J'.op :=
    lift (opFunctor.map (fst J J')) (opFunctor.map (snd J J'))
  have hp : inv (opTensor J J') = p := IsIso.inv_eq_of_hom_inv_id (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, opTensor_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, opTensor_snd, Category.id_comp])
  have : IsIso p := hp ▸ inferInstance
  have : Quasicategory (presheaves.{w} J') :=
    inferInstanceAs (Quasicategory ((ihom J'.op).obj kanComplexNerve.{w}))
  let φ₀ := ((rightAdjointFunctors C.op D).ι ≫ (MonoidalClosed.pre (opFunctor.map i)).app D) ≫
    (ihom J.op).map ιD
  have h₀ : IsFullEmbedding φ₀ := hR.comp (hι.ihom_map J.op)
  have : IsIso (uncurryFunctors J.op J'.op kanComplexNerve.{w}) :=
    (curryFunctorsIso J.op J'.op kanComplexNerve.{w}).isIso_inv
  have : IsIso ((MonoidalClosed.pre p).app kanComplexNerve.{w}) :=
    ⟨(MonoidalClosed.pre (inv p)).app _, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
      rfl, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
      rfl⟩
  have h₁ : IsFullEmbedding (uncurryFunctors J.op J'.op kanComplexNerve.{w} ≫
      (MonoidalClosed.pre p).app kanComplexNerve.{w}) :=
    (IsEquivalence.isFullEmbedding (isEquivalence_of_isIso _)).1
  have e : valuesPresheaf i ιD = φ₀ ≫ uncurryFunctors J.op J'.op kanComplexNerve.{w} ≫
      (MonoidalClosed.pre p).app kanComplexNerve.{w} := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [valuesPresheaf, MonoidalClosed.uncurry_curry, ← Category.assoc φ₀,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, ← Category.assoc,
      whisker_exchange, Category.assoc, ← MonoidalClosed.uncurry_eq,
      uncurry_comp_uncurryFunctors, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left (f := _)
        (g := (MonoidalClosed.pre (opFunctor.map i)).app D), MonoidalClosed.uncurry_pre]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  rw [e]
  exact h₀.comp h₁

end InfinityCat
