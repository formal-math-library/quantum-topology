import Canon.Bridge.Proofs.InfinityCat.Rigid.DoublingTensor
import Canon.Bridge.Proofs.InfinityCat.Rigid.UniversalTensor
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal

/-!
# CoCartesian edges over the fold map are tensor products

An edge of the operad of presentable infinity-categories over the fold map of two points is a
functor of two variables.  If one of the factors is stable, the edge is coCartesian exactly when
this functor is a tensor product of presentable stable infinity-categories.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18.

## Main definitions

* `InfinityCat.PrLTensor.pairFunctor f`: the functor of two variables of a morphism of families.

## Main results

* `InfinityCat.PrLTensor.isCoCartesianEdge_fold_iff`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- Two functors out of a product that are equivalent to the projections followed by `E₀` and
`E₁` combine to the product of `E₀` and `E₁`. -/
theorem areNaturallyEquivalent_lift_comp {A A₀ A₁ B₀ B₁ T : SSet.{u}} {p : A₀ ⊗ A₁ ⟶ A}
    {π₀ : A ⟶ A₀} {π₁ : A ⟶ A₁} (h₀ : p ≫ π₀ = fst A₀ A₁) (h₁ : p ≫ π₁ = snd A₀ A₁)
    {F₀ : A ⟶ B₀} {F₁ : A ⟶ B₁} {E₀ : A₀ ⟶ B₀} {E₁ : A₁ ⟶ B₁}
    (e₀ : AreNaturallyEquivalent F₀ (π₀ ≫ E₀)) (e₁ : AreNaturallyEquivalent F₁ (π₁ ≫ E₁))
    (Q : B₀ ⊗ B₁ ⟶ T) : AreNaturallyEquivalent (p ≫ lift F₀ F₁ ≫ Q) ((E₀ ⊗ₘ E₁) ≫ Q) := by
  have a := ((e₀.comp_left p).prod_lift (e₁.comp_left p)).comp_right Q
  rwa [← comp_lift, ← Category.assoc p π₀, ← Category.assoc p π₁, h₀, h₁,
    lift_fst_comp_snd_comp, Category.assoc] at a

namespace PrLTensor

open PresentableFamily

attribute [local instance] quasicategory_catInfty_obj

variable {C₀ C₁ D : PresentableObj.{w, u}}

/-- The functor of two variables of a morphism of families from a pair to one member. -/
def pairFunctor (f : ofFn ![C₀, C₁] ⟶ single D) : C₀.carrier ⊗ C₁.carrier ⟶ D.carrier :=
  (ProductOperators.pairProduct C₀ C₁).hom ≫
    CatFamily.productHom (show toCatFamily (ofFn ![C₀, C₁]) ⟶ toCatFamily (single D) from f.1) ≫
      piSSetProj (X := fun _ : Fin 1 => D.carrier) 0

/-- An edge over the fold map is one of a morphism from a pair to one member. -/
theorem exists_eq_of_fold {x y : PrLTensor.{w, u} _⦋0⦌} (J : Edge x y)
    (hJ : proj.app _ J.edge = (NFin.fold.{u + 1} 2).edge) :
    ∃ (C₀ C₁ D : PresentableObj.{w, u}) (f : ofFn ![C₀, C₁] ⟶ single D),
      CatFamily.index f.1 = FinPtd.fold.{u} 2 ∧ J.edge = homEdge f := by
  obtain ⟨s, rfl, rfl⟩ := J
  obtain ⟨⟨n, C⟩, ⟨m, D⟩, f, rfl⟩ := exists_eq_homEdge s
  have h := (proj_app_edge_ofNerve _).symm.trans hJ
  obtain rfl : n = 2 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card) h
  obtain rfl : m = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 1).card) h
  have hidx : (CatFamily.index f.1 : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1) = FinPtd.fold.{u + 1} 2 :=
    Arrow.mk_injective (T := FinPtd.{u + 1}) _ _
      (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => Arrow.mk z.hom) h)
  obtain ⟨C₀, C₁, rfl⟩ : ∃ C₀ C₁, C = ![C₀, C₁] := ⟨C 0, C 1, by
    funext i
    fin_cases i <;> rfl⟩
  obtain ⟨D, rfl⟩ : ∃ D', D = fun _ => D' := ⟨D 0, by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl⟩
  exact ⟨C₀, C₁, D, f, hidx, rfl⟩

/-- A morphism from a pair to one member over the fold map is universal if its functor of two
variables is. -/
theorem isUniversalHom_of_restrictsToEquivalence (f : ofFn ![C₀, C₁] ⟶ single D)
    (hi : CatFamily.index f.1 = FinPtd.fold.{u} 2)
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence (pairFunctor f) (cocontinuousMaps.{w} D.carrier E)
          (separatelyCocontinuousMaps.{w} C₀.carrier C₁.carrier E)) :
    IsUniversalHom f := by
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let ι' := {i : Fin 2 // CatFamily.index f.1 i = some (0 : Fin 1)}
  have h := isUniversalMultilinear_pair.{w} (T := D.carrier)
    (X := fun i : ι' => (![C₀, C₁] i.1).carrier)
    (a := ⟨0, congrFun hi (0 : Fin 2)⟩) (b := ⟨1, congrFun hi (1 : Fin 2)⟩)
    (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
    (fun i => by
      obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl) (pairFunctor f) hu
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) h
  refine congrArg piSSetLift (funext fun _ => ?_)
  ext c x
  refine congrArg ((CatFamily.operation f.1 (0 : Fin 1)).app c) (funext fun i => ?_)
  obtain ⟨i, hi⟩ := i
  fin_cases i <;> rfl

/-- The operation of the morphism of a functor of two variables. -/
theorem pairFunctor_familyHom (b : C₀.carrier ⊗ C₁.carrier ⟶ D.carrier)
    (hb : PreservesColimitsInEachVariable.{w} b) :
    pairFunctor (show ofFn ![C₀, C₁] ⟶ single D from
      familyHom ![C₀, C₁] (fun _ : Fin 1 => D) (FinPtd.fold.{u} 2)
        (bilinearOperation C₀.isPresentable C₁.isPresentable b)
        (preservesColimitsSeparately_bilinearOperation C₀.isPresentable C₁.isPresentable hb)) =
      b := by
  ext c x
  exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk
    (X := toCatFamily ⟨2, ![C₀, C₁]⟩) (Y := toCatFamily ⟨1, fun _ => D⟩) (FinPtd.fold.{u} 2)
    (bilinearOperation C₀.isPresentable C₁.isPresentable b) (0 : Fin 1)) c) _

/-- **A morphism over the fold map is coCartesian exactly when its functor of two variables is
universal** among those to infinity-categories with small colimits. -/
theorem isCoCartesianEdge_homEdge_iff (hB : HasUniversalBilinearMaps.{w, u})
    (f : ofFn ![C₀, C₁] ⟶ single D) (hi : CatFamily.index f.1 = FinPtd.fold.{u} 2) :
    IsCoCartesianEdge proj.{w, u} (homEdge f) ↔ ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence (pairFunctor f) (cocontinuousMaps.{w} D.carrier E)
          (separatelyCocontinuousMaps.{w} C₀.carrier C₁.carrier E) := by
  refine ⟨fun hf => ?_, fun hu => isCoCartesianEdge_of_isUniversalHom f
    (isUniversalHom_of_restrictsToEquivalence f hi hu)⟩
  obtain ⟨T₀, b, hb⟩ := hB C₀ C₁
  have hbP := preservesColimitsInEachVariable_of_restrictsToEquivalence T₀.hasColimitsOfShape hb
  let g : ofFn ![C₀, C₁] ⟶ single T₀ := familyHom ![C₀, C₁] (fun _ : Fin 1 => T₀)
    (FinPtd.fold.{u} 2) (bilinearOperation C₀.isPresentable C₁.isPresentable b)
    (preservesColimitsSeparately_bilinearOperation C₀.isPresentable C₁.isPresentable hbP)
  have hgb : pairFunctor g = b := pairFunctor_familyHom b hbP
  have hg : IsCoCartesianEdge proj.{w, u} (homEdge g) :=
    isCoCartesianEdge_of_isUniversalHom g
      (isUniversalHom_of_restrictsToEquivalence g rfl (hgb.symm ▸ hb))
  let e₀ : Edge (X := PrLTensor.{w, u}) (PrLTensor.{w, u}.δ 1 (homEdge f))
      (PrLTensor.{w, u}.δ 0 (homEdge g)) :=
    Edge.mk (homEdge g) ((δ_one_homEdge g).trans (δ_one_homEdge f).symm) rfl
  obtain ⟨_, s, -, hs, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := proj.{w, u})
    (e := e₀) hg (e₁ := Edge.mk (homEdge f) rfl rfl) hf
    ((proj_app_edge_ofNerve g).trans ((congrArg (fun α => ComposableArrows.mk₁
      (X₀ := FinPtd.of.{u + 1} 2) (X₁ := FinPtd.of 1) α) hi.symm).trans
        (proj_app_edge_ofNerve f).symm))
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₀ s _).2 hs
  have hs' : IsInvertibleEdge (s.map toCatInfty) :=
    ((isInvertibleEdge_iff_edge s).2 ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso)).map
      toCatInfty
  have hc := CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map toCatInfty)
  let F := (CatInfty.functor (s.map toCatInfty)).hom
  let j : T₀.carrier ⟶ piSSet (toCatFamily (single T₀)).member := piSSetLift fun _ => 𝟙 _
  let q : piSSet (toCatFamily (single D)).member ⟶ D.carrier := piSSetProj (0 : Fin 1)
  have hj : IsIso j := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have hq : IsIso q := ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl, piSSetLift_proj _ _⟩
  have hF : IsEquivalence (j ≫ F ≫ q) :=
    (isEquivalence_of_isIso j).comp ((CatTransfer.isEquivalence_functor hs').comp
      (isEquivalence_of_isIso q))
  refine restrictsToEquivalence_comp_equivalence_of_areNaturallyEquivalent T₀.hasColimitsOfShape
    D.hasColimitsOfShape hb hF ?_
  have hgj : (ProductOperators.pairProduct C₀ C₁).hom ≫
      CatFamily.productHom (show toCatFamily (ofFn ![C₀, C₁]) ⟶ toCatFamily (single T₀) from g.1) =
        b ≫ j := piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hgb
  have h := (hc.comp_left (ProductOperators.pairProduct C₀ C₁).hom).comp_right q
  have e₁ : ((ProductOperators.pairProduct C₀ C₁).hom ≫
      (CatInfty.functor ((Edge.mk (homEdge f) rfl rfl).map toCatInfty)).hom) ≫ q = pairFunctor f :=
    (Category.assoc _ _ _).trans (congrArg (fun k => (ProductOperators.pairProduct C₀ C₁).hom ≫
      k ≫ q) (mapOf_toCatInfty_homEdge f))
  have e₂ : ((ProductOperators.pairProduct C₀ C₁).hom ≫
      (CatInfty.functor (e₀.map toCatInfty)).hom ≫ F) ≫ q = b ≫ j ≫ F ≫ q :=
    (congrArg (· ≫ q) ((Category.assoc _ _ F).symm.trans (congrArg (· ≫ F)
      ((congrArg ((ProductOperators.pairProduct C₀ C₁).hom ≫ ·)
        (mapOf_toCatInfty_homEdge g)).trans hgj)))).trans
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
  exact e₁ ▸ e₂ ▸ h

/-- **An edge over the fold map is coCartesian exactly when its functor of two variables is a tensor
product of presentable stable infinity-categories**, if one of the factors is stable.  The factors
are read off by two coCartesian edges `r₀` and `r₁` over the projections. -/
theorem isCoCartesianEdge_fold_iff (hB : HasUniversalBilinearMaps.{w, u})
    {x y z₀ z₁ : PrLTensor.{w, u} _⦋0⦌} (J : Edge x y)
    (hJ : proj.app _ J.edge = (NFin.fold.{u + 1} 2).edge) {r₀ : Edge x z₀} {r₁ : Edge x z₁}
    (h₀ : IsCoCartesianEdge proj.{w, u} r₀.edge)
    (hr₀ : proj.app _ r₀.edge = (NFin.rho.{u + 1} 2 0).edge)
    (h₁ : IsCoCartesianEdge proj.{w, u} r₁.edge)
    (hr₁ : proj.app _ r₁.edge = (NFin.rho.{u + 1} 2 1).edge)
    (hz₁ : IsStableCategory (CatInfty.obj (toCatInfty.app _ z₁)).obj)
    {Q : (CatInfty.obj (toCatInfty.app _ z₀)).obj ⊗ (CatInfty.obj (toCatInfty.app _ z₁)).obj ⟶
      (CatInfty.obj (toCatInfty.app _ y)).obj}
    (hQ : AreNaturallyEquivalent (lift (CatInfty.functor (r₀.map toCatInfty)).hom
      (CatInfty.functor (r₁.map toCatInfty)).hom ≫ Q) (CatInfty.functor (J.map toCatInfty)).hom) :
    IsCoCartesianEdge proj.{w, u} J.edge ↔ IsStableTensorProduct.{w} Q := by
  obtain ⟨C₀, C₁, D, f, hi, hf⟩ := exists_eq_of_fold J hJ
  obtain ⟨s, rfl, rfl⟩ := J
  obtain rfl : s = homEdge f := hf
  obtain ⟨E₀, hE₀, e₀⟩ := exists_isEquivalence_of_rho r₀ h₀ 0 hr₀ (0 : Fin 2) rfl
  obtain ⟨E₁, hE₁, e₁⟩ := exists_isEquivalence_of_rho r₁ h₁ 1 hr₁ (1 : Fin 2) rfl
  let p : C₀.carrier ⊗ C₁.carrier ⟶ piSSet (toCatFamily (ofFn ![C₀, C₁])).member :=
    (ProductOperators.pairProduct C₀ C₁).hom
  let q : piSSet (toCatFamily (single D)).member ⟶ D.carrier := piSSetProj (0 : Fin 1)
  have hq : IsIso q := ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl, piSSetLift_proj _ _⟩
  have key : AreNaturallyEquivalent ((E₀ ⊗ₘ E₁) ≫ Q ≫ q) (pairFunctor f) := by
    have e : (p ≫ (CatInfty.functor ((Edge.mk (homEdge f) rfl rfl).map toCatInfty)).hom) ≫ q =
        pairFunctor f := (Category.assoc _ _ _).trans
      (congrArg (fun k => p ≫ k ≫ q) (mapOf_toCatInfty_homEdge f))
    have a := areNaturallyEquivalent_lift_comp (p := p) rfl rfl e₀ e₁ (Q ≫ q)
    have b := (hQ.comp_left p).comp_right q
    have l := (Category.assoc p (lift (CatInfty.functor (r₀.map toCatInfty)).hom
      (CatInfty.functor (r₁.map toCatInfty)).hom ≫ Q) q).trans (congrArg (p ≫ ·)
        (Category.assoc _ Q q))
    exact a.symm.trans (l ▸ e ▸ b)
  refine Iff.trans ?_ (isStableTensorProduct_iff_of_isEquivalence hE₀ hE₁
    (isEquivalence_of_isIso q) key).symm
  have hC₁ : IsStableCategory C₁.carrier := by
    obtain ⟨hA, hB, e', k₁, k₂⟩ := hE₁
    exact isStableCategory_of_isEquivalence (F := e') ⟨hB, hA, E₁, k₂.symm, k₁.symm⟩ hz₁
  exact (isCoCartesianEdge_homEdge_iff hB f hi).trans
    (isStableTensorProduct_iff_restrictsToEquivalence hB hC₁ D.isPresentable).symm

end PrLTensor

end InfinityCat
