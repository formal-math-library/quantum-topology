import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Bridge.Proofs.InfinityCat.Rigid.StableTensor
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.InfinityCat.PresentableTensor
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# CoCartesian operators over the fold map are universal

The functor of two variables of a coCartesian operator from a pair of presentable
infinity-categories to one over the fold map differs from a universal one by an equivalence of
targets.  So it preserves colimits in each variable and is universal among such functors, and if
the factors are stable it is a tensor product in presentable stable infinity-categories.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.2.18.

## Main definitions

* `InfinityCat.ProductOperators.pairProduct C₀ C₁`: the product of a pair as the product family.
* `InfinityCat.ProductOperators.foldFunctor f`: the functor of two variables of an operator.

## Main results

* `InfinityCat.ProductOperators.preservesColimitsInEachVariable_foldFunctor`
* `InfinityCat.ProductOperators.restrictsToEquivalence_foldFunctor`: universality.
* `InfinityCat.ProductOperators.isStableTensorProduct_foldFunctor`: the stable case.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

section Universal

variable {A B T T' : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory T]
  [Quasicategory T']

omit [Quasicategory A] [Quasicategory B] in
/-- A map of two variables that is universal for all targets with small colimits preserves
colimits in each variable. -/
theorem preservesColimitsInEachVariable_of_restrictsToEquivalence {b : A ⊗ B ⟶ T}
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence b (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} A B E)) :
    PreservesColimitsInEachVariable.{w} b := by
  obtain ⟨R, hR, -⟩ := hu T hT
  let v := SSet.diagramVertex (𝟙 T)
  have hv : v ∈ cocontinuousMaps.{w} T T := by
    change PreservesSmallColimits.{w} (homOfVertex v)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact PresentableObj.preservesSmallColimits_id _
  have h : ((pre b).app T).app _ v ∈ separatelyCocontinuousMaps.{w} A B T := by
    refine (vertex_mem_fullSubcomplex_iff _).1 ?_
    have e := congrArg (fun f => f.app _ (⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩ :
      (fullSubcomplex _ (cocontinuousMaps.{w} T T) : SSet.{u}) _⦋0⦌)) hR
    exact e ▸ (R.app _ _).2
  simp only [separatelyCocontinuousMaps, Set.mem_ofPred_eq, homOfVertex_pre_app_vertex, v,
    SSet.homOfVertex_diagramVertex_eq, Category.comp_id] at h
  exact h

/-- A universal map of two variables followed by an equivalence stays universal, also up to
natural equivalence. -/
theorem restrictsToEquivalence_comp_equivalence_of_areNaturallyEquivalent {b : A ⊗ B ⟶ T}
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hT' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T')
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence b (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} A B E))
    {e : T ⟶ T'} (he : IsEquivalence e) {P : A ⊗ B ⟶ T'}
    (h : AreNaturallyEquivalent P (b ≫ e)) (E : SSet.{u}) [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence P (cocontinuousMaps.{w} T' E)
      (separatelyCocontinuousMaps.{w} A B E) := by
  have hP : PreservesColimitsInEachVariable.{w} P :=
    ((preservesColimitsInEachVariable_of_restrictsToEquivalence hT hu).comp
      he.preservesSmallColimits).of_areNaturallyEquivalent hT' h.symm
  obtain ⟨R, hRi, hRe⟩ := (restrictsToEquivalence_of_isEquivalence hE he).comp (hu E hE)
  obtain ⟨R', hR'⟩ : ∃ R' : (fullSubcomplex _ (cocontinuousMaps.{w} T' E) : SSet.{u}) ⟶
      fullSubcomplex _ (separatelyCocontinuousMaps.{w} A B E),
      R' ≫ (fullSubcomplex _ (separatelyCocontinuousMaps.{w} A B E)).ι =
        (fullSubcomplex _ (cocontinuousMaps.{w} T' E)).ι ≫ (pre P).app E :=
    exists_lift_fullSubcomplex (P := cocontinuousMaps.{w} T' E)
      (Q := separatelyCocontinuousMaps.{w} A B E) _ fun x hx => by
        change PreservesColimitsInEachVariable.{w} (homOfVertex _)
        rw [homOfVertex_pre]
        exact hP.comp hx
  refine ⟨R', hR', hRe.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_)⟩
  rw [hRi, hR']
  exact (h.symm.pre (E := E)).comp_left _

end Universal

namespace ProductOperators

variable {C₀ C₁ T : PresentableObj.{w, u}}

/-- The pair of two objects, as a family. -/
abbrev pairFamily (C₀ C₁ : PresentableObj.{w, u}) : ProductOperators.{w, u} :=
  ⟨2, ![C₀, C₁]⟩

/-- One object, as a family. -/
abbrev singleFamily (T : PresentableObj.{w, u}) : ProductOperators.{w, u} :=
  ⟨1, fun _ => T⟩

/-- The product of a pair as the product of the family of the two. -/
def pairProduct (C₀ C₁ : PresentableObj.{w, u}) :
    C₀.carrier ⊗ C₁.carrier ≅ product (pairFamily C₀ C₁) where
  hom := piSSetLift (Fin.cons (α := fun i => C₀.carrier ⊗ C₁.carrier ⟶ (![C₀, C₁] i).carrier)
    (fst _ _) (Fin.cons (snd _ _) fun i => i.elim0))
  inv := lift (piSSetProj (X := fun i => (![C₀, C₁] i).carrier) 0)
    (piSSetProj (X := fun i => (![C₀, C₁] i).carrier) 1)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  inv_hom_id := piSSet_hom_ext fun i => by
    rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _

/-- The functor of two variables of an operator from a pair to one object. -/
def foldFunctor (f : pairFamily C₀ C₁ ⟶ singleFamily T) : C₀.carrier ⊗ C₁.carrier ⟶ T.carrier :=
  (pairProduct C₀ C₁).hom ≫ functorOf f ≫ piSSetProj (X := fun _ : Fin 1 => T.carrier) 0

/-- A coCartesian operator over the fold map is a universal map of two variables followed by an
equivalence, up to natural equivalence. -/
theorem exists_universal_comp_equivalence (hB : HasUniversalBilinearMaps.{w, u})
    {f : pairFamily C₀ C₁ ⟶ singleFamily T} (hi : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) :
    ∃ (T₀ : PresentableObj.{w, u}) (b : C₀.carrier ⊗ C₁.carrier ⟶ T₀.carrier)
      (e : T₀.carrier ⟶ T.carrier),
      (∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
          RestrictsToEquivalence b (cocontinuousMaps.{w} T₀.carrier E)
            (separatelyCocontinuousMaps.{w} C₀.carrier C₁.carrier E)) ∧
      IsEquivalence e ∧ AreNaturallyEquivalent (foldFunctor f) (b ≫ e) := by
  obtain ⟨T₀, b, hb⟩ := hB C₀ C₁
  have hbP := preservesColimitsInEachVariable_of_restrictsToEquivalence T₀.hasColimitsOfShape hb
  let op₀ : ∀ j, piSSet (fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some j} =>
      (![C₀, C₁] i.1).carrier) ⟶ T₀.carrier := fun j =>
    PrLTensor.bilinearOperation C₀.isPresentable C₁.isPresentable b j
  let e₀ := PrLTensor.familyHom ![C₀, C₁] (fun _ : Fin 1 => T₀) (FinPtd.fold.{u} 2) op₀ fun j =>
    PrLTensor.preservesColimitsSeparately_bilinearOperation C₀.isPresentable C₁.isPresentable
      hbP j
  have he₀ : PresentableFamily.IsUniversalHom e₀ := fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hu' := isUniversalMultilinear_pair.{w} (T := T₀.carrier)
      (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some 0} =>
        (![C₀, C₁] i.1).carrier)
      (a := ⟨0, rfl⟩) (b := ⟨1, rfl⟩)
      (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
      (fun i => by
        obtain ⟨i, hi⟩ := i
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl) b hb
    refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) hu'
    exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily ⟨2, ![C₀, C₁]⟩)
      (Y := PresentableFamily.toCatFamily ⟨1, fun _ => T₀⟩)
      (FinPtd.fold.{u} 2) op₀ (0 : Fin 1)).symm)
  let g₀ : pairFamily C₀ C₁ ⟶ singleFamily T₀ :=
    operatorHom (X := pairFamily C₀ C₁) (Y := singleFamily T₀) e₀.1 (isMultilinear_val e₀)
  have hg₀ : IsCoCartesianEdge proj.{w, u} (edgeOf g₀).edge := isCoCartesianEdge_operatorHom e₀ he₀
  obtain ⟨-, s, -, hs, hiso⟩ := hg₀.exists_comparison hf
    ((proj_app_edge_ofNerve g₀).trans
      ((congrArg ComposableArrows.mk₁ hi.symm).trans (proj_app_edge_ofNerve f).symm))
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (edgeOf g₀) s (edgeOf f)).2 hs
  obtain ⟨g, rfl⟩ := exists_edgeOf_eq s
  have hge : IsEquivalence (functorOf g) := by
    rw [← functor_map_edgeOf g]
    exact CatTransfer.isEquivalence_functor
      (((isInvertibleEdge_iff_edge (edgeOf g)).2
        ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hiso)).map forget)
  let j : T₀.carrier ⟶ product (singleFamily T₀) := piSSetLift fun _ => 𝟙 _
  have hj : IsEquivalence j :=
    have : IsIso j := ⟨piSSetProj (X := fun _ : Fin 1 => T₀.carrier) 0, piSSetLift_proj _ _,
      piSSet_hom_ext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl⟩
    isEquivalence_of_isIso j
  have hq : IsEquivalence (piSSetProj (X := fun _ : Fin 1 => T.carrier) 0) :=
    have : IsIso (piSSetProj (X := fun _ : Fin 1 => T.carrier) 0) :=
      ⟨piSSetLift fun _ => 𝟙 _,
        piSSet_hom_ext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl,
        piSSetLift_proj _ _⟩
    isEquivalence_of_isIso _
  have hb₀ : (pairProduct C₀ C₁).hom ≫ functorOf g₀ = b ≫ j := by
    refine piSSet_hom_ext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    ext d x
    rfl
  refine ⟨T₀, b, j ≫ functorOf g ≫ piSSetProj (X := fun _ : Fin 1 => T.carrier) 0, hb,
    hj.comp (hge.comp hq), ?_⟩
  have h := ((areNaturallyEquivalent_of_compStruct c).comp_left (pairProduct C₀ C₁).hom).comp_right
    (piSSetProj (X := fun _ : Fin 1 => T.carrier) 0)
  rw [← reassoc_of% hb₀, foldFunctor]
  simpa only [Category.assoc] using h

/-- The functor of two variables of a coCartesian operator over the fold map preserves colimits
in each variable. -/
theorem preservesColimitsInEachVariable_foldFunctor (hB : HasUniversalBilinearMaps.{w, u})
    {f : pairFamily C₀ C₁ ⟶ singleFamily T} (hi : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) :
    PreservesColimitsInEachVariable.{w} (foldFunctor f) := by
  obtain ⟨T₀, b, e, hb, he, h⟩ := exists_universal_comp_equivalence hB hi hf
  exact ((preservesColimitsInEachVariable_of_restrictsToEquivalence T₀.hasColimitsOfShape hb).comp
    he.preservesSmallColimits).of_areNaturallyEquivalent T.hasColimitsOfShape h.symm

/-- **The functor of two variables of a coCartesian operator over the fold map is universal.** -/
theorem restrictsToEquivalence_foldFunctor (hB : HasUniversalBilinearMaps.{w, u})
    {f : pairFamily C₀ C₁ ⟶ singleFamily T} (hi : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) (E : SSet.{u}) [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    RestrictsToEquivalence (foldFunctor f) (cocontinuousMaps.{w} T.carrier E)
      (separatelyCocontinuousMaps.{w} C₀.carrier C₁.carrier E) := by
  obtain ⟨T₀, b, e, hb, he, h⟩ := exists_universal_comp_equivalence hB hi hf
  exact restrictsToEquivalence_comp_equivalence_of_areNaturallyEquivalent T₀.hasColimitsOfShape
    T.hasColimitsOfShape hb he h E hE

/-- The target of a coCartesian operator over the fold map out of a stable factor is stable. -/
theorem isStableCategory_of_fold (hB : HasUniversalBilinearMaps.{w, u})
    {f : pairFamily C₀ C₁ ⟶ singleFamily T} (hi : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) (h₁ : IsStableCategory C₁.carrier) :
    IsStableCategory T.carrier :=
  isStableCategory_of_restrictsToEquivalence C₁.isPresentable h₁ T.isPresentable
    (preservesColimitsInEachVariable_foldFunctor hB hi hf)
    (restrictsToEquivalence_foldFunctor hB hi hf)

/-- **A coCartesian operator over the fold map out of stable presentable infinity-categories is
a tensor product in presentable stable infinity-categories**, as is every map naturally
equivalent to its composite with an equivalence. -/
theorem isStableTensorProduct_foldFunctor (hB : HasUniversalBilinearMaps.{w, u})
    {f : pairFamily C₀ C₁ ⟶ singleFamily T} (hi : indexFunctor.map f = FinPtd.fold.{u + 1} 2)
    (hf : IsCoCartesianEdge proj.{w, u} (edgeOf f).edge) (h₁ : IsStableCategory C₁.carrier)
    {T' : SSet.{u}} {e : T.carrier ⟶ T'} (he : IsEquivalence e)
    {P : C₀.carrier ⊗ C₁.carrier ⟶ T'} (h : AreNaturallyEquivalent P (foldFunctor f ≫ e)) :
    IsStableTensorProduct.{w} P :=
  (isStableTensorProduct_of_restrictsToEquivalence C₁.isPresentable h₁ T.isPresentable
    (preservesColimitsInEachVariable_foldFunctor hB hi hf)
    (restrictsToEquivalence_foldFunctor hB hi hf)).comp_equivalence_of_areNaturallyEquivalent he h

end ProductOperators

end InfinityCat
