import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorSpaces

/-!
# Universal operators are coCartesian

A morphism of families with universal operations gives an operator between the products.
Composition with it is, over every map of pointed finite sets, a homotopy equivalence, because
the spaces of operators are equivalent to the products of spaces of multilinear maps.  So the
nerve of operators is a coCartesian fibration over pointed finite sets.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main definitions

* `InfinityCat.ProductOperators.operatorHom e`: the operator of a multilinear morphism.

## Main results

* `InfinityCat.ProductOperators.isCoCartesianEdge_operatorHom`
* `InfinityCat.ProductOperators.isCoCartesianFibration_proj`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

namespace ProductOperators

variable {X Y Z : ProductOperators.{w, u}}

/-- Maps between Kan complexes that are joined by a homotopy are naturally equivalent. -/
theorem areNaturallyEquivalent_of_homotopy {A B : SSet.{u}} [KanComplex B] {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : AreNaturallyEquivalent f g :=
  ⟨H, h₀, h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩

/-- The inclusion of the operators over `α` in the mapping object. -/
def spaceIncl (α : Fin X.1 → Option (Fin Y.1)) :
    (operatorSpace X Y α : SSet.{u}) ⟶ sHom X Y where
  app d := ↾fun s => ⟨(s.1, ⟨α⟩), fun v => s.2 v⟩
  naturality d d' g := by
    ext s
    rfl

theorem spaceIncl_app_injective (α : Fin X.1 → Option (Fin Y.1)) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((spaceIncl (X := X) (Y := Y) α).app d) :=
  fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h)

/-- The first vertex of a simplex over `α` has the index `α`. -/
theorem index_eq_of_over {α : Fin X.1 → Option (Fin Y.1)} {d : SimplexCategoryᵒᵖ}
    {x : (sHom X Y).obj d} (hx : CoherentNerve.Over indexFunctor.{w, u} α x) :
    x.1.2.down = α :=
  hx 0

/-- Maps to the mapping object over `α` factor through the operators over `α`. -/
theorem exists_lift_operatorSpace {K : SSet.{u}} (α : Fin X.1 → Option (Fin Y.1))
    (a : K ⟶ sHom X Y)
    (ha : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
      CoherentNerve.Over indexFunctor.{w, u} α (a.app d k)) :
    ∃ a', a' ≫ spaceIncl α = a := by
  have h : ∀ d (k : K.obj d), ∃ s, (spaceIncl α).app d s = a.app d k := fun d k => by
    have e := index_eq_of_over (ha d k)
    refine ⟨⟨(a.app d k).1.1, fun v => ?_⟩,
      Subtype.ext (Prod.ext rfl (ULift.ext _ _ e.symm))⟩
    have hv := (a.app d k).2 v
    change IsOperator X Y (a.app d k).1.2.down _ at hv
    rwa [e] at hv
  choose s hs using h
  refine ⟨{ app := fun d => ↾fun k => s d k, naturality := fun d d' g => ?_ }, ?_⟩
  · ext k
    refine spaceIncl_app_injective α d' ?_
    exact (hs d' (K.map g k)).trans ((NatTrans.naturality_apply a g k).trans
      ((congrArg ((sHom X Y).map g) (hs d k)).symm.trans
        (NatTrans.naturality_apply (spaceIncl α) g (s d k)).symm))
  · ext d k
    exact hs d k

/-- The vertex of a morphism of pairs. -/
theorem homEquiv'_pair {A B : CoherentNerve.Indexed CatObj.{u} FinPtd.{u + 1}} (p : A ⟶ B) :
    homEquiv' A B p = (homEquiv' A.fst B.fst p.1, (⟨p.2⟩ : ULift.{u} (A.snd ⟶ B.snd))) :=
  (SSet.unitHomEquiv (sHom A.fst B.fst ⊗
    CoherentNerve.Indexed.homSet.{u} A.snd B.snd : SSet.{u})).apply_symm_apply _

theorem over_spaceIncl (α : Fin X.1 → Option (Fin Y.1)) {d : SimplexCategoryᵒᵖ}
    (s : (operatorSpace X Y α : SSet.{u}).obj d) :
    CoherentNerve.Over indexFunctor.{w, u} α ((spaceIncl α).app d s) :=
  fun _ => rfl

/-- The operator of a multilinear morphism of families. -/
def operatorHom (f : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y)
    (hf : PresentableFamily.IsMultilinear.{w} f) : X ⟶ Y :=
  ⟨((homEquiv' (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y))).symm
        ((CatFamily.productMap _ _).app (op ⦋0⦌) f), CatFamily.index f),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change _ ∈ operators X Y
      erw [homEquiv'_pair]
      exact ⟨f, rfl, hf, ⟨(Edge.id _).ofEq rfl
        ((homEquiv' (CatFamily.productObj (PresentableFamily.toCatFamily X))
          (CatFamily.productObj (PresentableFamily.toCatFamily Y))).apply_symm_apply _).symm⟩⟩)⟩

/-- The operations of a morphism of the operad are multilinear. -/
theorem isMultilinear_val {X Y : PresentableFamily.subcategory.{w, u}.Obj} (e : X ⟶ Y) :
    PresentableFamily.IsMultilinear.{w} e.1 :=
  (vertex_mem_fullSubcomplex_iff _).1 e.2

section Universal

variable {X Y Z : PresentableFamily.subcategory.{w, u}.Obj}

/-- The functor of products takes composition of multilinear morphisms to composition of
operators. -/
theorem operatorMap_spaceIncl_sPrecomp (e : X ⟶ Y) (β : Fin Y.1 → Option (Fin Z.1))
    {d : SimplexCategoryᵒᵖ} (s : (PresentableFamily.overSpace Y Z β).obj d)
    (t : (PresentableFamily.overSpace X Z (CatFamily.compIndex (CatFamily.index e.1) β)).obj d)
    (h : (PresentableFamily.overSpaceIncl _).app d t =
      CoherentNerve.sComp (CoherentNerve.constSimplex e d)
        ((PresentableFamily.overSpaceIncl β).app d s)) :
    (spaceIncl (X := X) (Y := Z) _).app d ((operatorMap X Z _).app d t) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)) d)
        ((spaceIncl (X := Y) (Y := Z) β).app d ((operatorMap Y Z β).app d s)) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  refine (congrArg (fun z => (CatFamily.productMap _ _).app d z.1) h).trans ?_
  exact Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)

/-- **The operator of a morphism with universal operations is homotopy coCartesian.** -/
theorem isHomotopyCoCartesian_operatorHom {e : X ⟶ Y}
    (he : PresentableFamily.IsUniversalHom e) :
    CoherentNerve.IsHomotopyCoCartesian indexFunctor.{w, u} (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)) := by
  intro Z β K S a b₀ bS ha hb₀ hbS h0 h1
  let γ : Fin X.1 → Option (Fin Z.1) := CatFamily.compIndex (CatFamily.index e.1) β
  choose R hR hR' using fun k => he.isUniversalMultilinear_substitution β k
    ((PresentableFamily.toCatFamily Z).member k) fun _ hL => (Z.2 k).isPresentable.hasColimitsOfShape hL
  choose ψ H L hH₀ hH₁ hL₀ hL₁ using fun k => (hR' k).exists_homotopy_inverse_coreMap
  have : ∀ k, KanComplex (core (PresentableFamily.operations Y Z β k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core _
  have : ∀ k, KanComplex (core (PresentableFamily.operations X Z γ k : SSet.{u}) : SSet.{u}) :=
    fun k => kanComplex_core _
  have hkβ : KanComplex (PresentableFamily.overSpace Y Z β) := kanComplex_piSSet _
  have hkγ : KanComplex (PresentableFamily.overSpace X Z γ) := kanComplex_piSSet _
  let φ : PresentableFamily.overSpace Y Z β ⟶ PresentableFamily.overSpace X Z γ :=
    piSSetLift fun k => piSSetProj k ≫ coreMap (R k)
  have hφ : ∀ d s, (PresentableFamily.overSpaceIncl γ).app d (φ.app d s) =
      CoherentNerve.sComp (CoherentNerve.constSimplex e d)
        ((PresentableFamily.overSpaceIncl β).app d s) := by
    intro d s
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun j c f x => ?_)
    have hj := congrArg (fun g => g.app d (s j).1) (hR j)
    refine (congrArg (fun t => CatFamily.evalSimplex t c f x) hj).trans ?_
    refine (CatFamily.evalSimplex_pre (PresentableFamily.substitution e β j) (s j).1.1 c f x).trans ?_
    exact congrArg (CatFamily.evalSimplex (s j).1.1 c f) (funext fun p =>
      (PresentableFamily.evalSimplex_constSimplex e p.1 d c f _).symm)
  have hφ' : IsEquivalence φ := by
    refine ⟨inferInstance, inferInstance, piSSetLift fun k => piSSetProj k ≫ ψ k,
      @areNaturallyEquivalent_of_homotopy _ _ hkβ _ _
        (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ H k)
        (piSSet_hom_ext fun k => ?_) (piSSet_hom_ext fun k => ?_),
      AreNaturallyEquivalent.symm (X := PresentableFamily.overSpace X Z γ)
        (@areNaturallyEquivalent_of_homotopy _ _ hkγ _ _
          (piSSetLift fun k => piSSetProj k ▷ Δ[1] ≫ L k)
          (piSSet_hom_ext fun k => ?_) (piSSet_hom_ext fun k => ?_))⟩
    · ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₀ k)
    · ext d s
      exact congrArg (fun g => g.app d (s k)) (hH₁ k)
    · ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₀ k)
    · ext d s
      exact congrArg (fun g => g.app d (s k)) (hL₁ k)
  have hop : ∀ (A B : PresentableFamily.{w, u}) (α : Fin A.1 → Option (Fin B.1))
      [KanComplex (PresentableFamily.overSpace A B α)], IsEquivalence (operatorMap A B α) := by
    intro A B α _
    obtain ⟨ψ, M, hψ, hM₀, hM₁⟩ := exists_homotopy_inverse_operatorMap α
    refine ⟨inferInstance, inferInstance, ψ, ?_,
      (areNaturallyEquivalent_of_homotopy M hM₀ hM₁).symm⟩
    exact areNaturallyEquivalent_of_homotopy (fst _ Δ[1]) (ι₀_fst _) ((ι₁_fst _).trans hψ.symm)
  obtain ⟨P, hP⟩ := exists_lift_operatorSpace (X := X) (Y := Z) γ
    (spaceIncl (X := Y) (Y := Z) β ≫ CoherentNerve.sPrecomp (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)) Z) fun d s =>
      (CoherentNerve.over_constSimplex indexFunctor (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)) d).sComp (over_spaceIncl β s)
  have : ∀ d, Mono ((spaceIncl (X := X) (Y := Z) γ).app d) := fun d =>
    (mono_iff_injective _).2 (spaceIncl_app_injective γ d)
  have : Mono (spaceIncl (X := X) (Y := Z) γ) := NatTrans.mono_of_mono_app _
  have hsq : φ ≫ operatorMap X Z γ = operatorMap Y Z β ≫ P := by
    rw [← cancel_mono (spaceIncl (X := X) (Y := Z) γ), Category.assoc, Category.assoc, hP]
    ext d s
    exact operatorMap_spaceIncl_sPrecomp e β s _ (hφ d s)
  have hPe : IsEquivalence P := (hop Y Z β).of_comp_left (hsq ▸ hφ'.comp (hop X Z γ))
  obtain ⟨_, _, G, ⟨M, hM₀, hM₁, -⟩, h₂⟩ := hPe
  obtain ⟨N, hN₀, hN₁, -⟩ := h₂.symm
  obtain ⟨a', rfl⟩ := exists_lift_operatorSpace (X := Y) (Y := Z) β a ha
  obtain ⟨b₀', rfl⟩ := exists_lift_operatorSpace (X := X) (Y := Z) γ b₀ hb₀
  obtain ⟨bS', rfl⟩ := exists_lift_operatorSpace (X := X) (Y := Z) γ bS hbS
  have h0' : ι₀ ≫ bS' = S.ι ≫ b₀' := by
    rw [← cancel_mono (spaceIncl (X := X) (Y := Z) γ), Category.assoc, h0, Category.assoc]
  have h1' : ι₁ ≫ bS' = a' ≫ P := by
    rw [← cancel_mono (spaceIncl (X := X) (Y := Z) γ), Category.assoc, Category.assoc, hP]
    ext d s
    exact h1 d s
  obtain ⟨y, b, hy, hb₀', hbS', hb₁'⟩ :=
    @exists_extension_of_homotopyEquiv _ _ (kanComplex_operatorSpace Y Z β)
      (kanComplex_operatorSpace X Z γ) P G M hM₀ hM₁ N hN₀ hN₁ _ S a' b₀' bS' h0' h1'
  refine ⟨y ≫ spaceIncl β, b ≫ spaceIncl γ, fun d k => over_spaceIncl β (y.app d k), ?_, ?_, ?_,
    fun d k => ?_⟩
  · rw [reassoc_of% hy]
  · rw [reassoc_of% hb₀']
  · rw [reassoc_of% hbS']
  · refine (congrArg (fun g => g.app d k)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ spaceIncl γ) hb₁'))).trans ?_
    exact congrArg (fun g => g.app d k)
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) hP).trans (Category.assoc _ _ _).symm))

/-- **The edge of the operator of a morphism with universal operations is coCartesian.** -/
theorem isCoCartesianEdge_operatorHom (e : X ⟶ Y) (he : PresentableFamily.IsUniversalHom e) :
    IsCoCartesianEdge proj.{w, u}
      ((CoherentNerve.ofNerve ProductOperators.{w, u}).app _
        (ComposableArrows.mk₁ (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)))) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian
    indexFunctor.{w, u} isConstantOnEdges_indexFunctor proj.{w, u} (fun _ _ => rfl) (operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e))
    (isHomotopyCoCartesian_operatorHom he)

end Universal

/-- The vertex of a family. -/
abbrev object (X : ProductOperators.{w, u}) : (SimplicialNerve ProductOperators.{w, u}) _⦋0⦌ :=
  (CoherentNerve.ofNerve ProductOperators.{w, u}).app _ (nerveEquiv.symm X)

/-- The source of the edge of an operator. -/
theorem δ_one_edge_ofNerve (e : X ⟶ Y) :
    (SimplicialNerve ProductOperators.{w, u}).δ 1
        ((CoherentNerve.ofNerve ProductOperators.{w, u}).app _ (ComposableArrows.mk₁ e)) =
      object X :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve ProductOperators.{w, u})
    (1 : Fin 2) (ComposableArrows.mk₁ e)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The projection of the edge of an operator is its map of pointed finite sets. -/
theorem proj_app_edge_ofNerve (e : X ⟶ Y) :
    proj.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve ProductOperators.{w, u}).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) =
      ComposableArrows.mk₁ (indexFunctor.map e) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor.{w, u} 1
    (ComposableArrows.mk₁ e)).trans (CoherentNerve.mk₁_comp e indexFunctor.{w, u})

/-- **The nerve of operators is a coCartesian fibration over pointed finite sets.** -/
theorem isCoCartesianFibration_proj (hB : HasUniversalBilinearMaps.{w, u})
    (hS : HasUniversalObject.{w, u}) : IsCoCartesianFibration proj.{w, u} := by
  refine ⟨innerFibration_proj, fun x f hf => ?_⟩
  obtain ⟨⟨n, C⟩, rfl⟩ : ∃ X : ProductOperators.{w, u}, object X = x :=
    ⟨x.obj ⟨⟨0⟩⟩, CoherentNerve.vertex_ext rfl⟩
  have hf' : NFin.δ 1 f = NFin.pt n := hf.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose T g hg using fun j : Fin l =>
    exists_isUniversalMultilinear hB hS {i // α i = some j} (fun i => C i.1)
  let e := PrLTensor.familyHom C T α g
    fun j => (hg j).preservesColimitsSeparately (T j).hasColimitsOfShape
  have he : PresentableFamily.IsUniversalHom e := fun j => by
    refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) (hg j)
    exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily ⟨n, C⟩) (Y := PresentableFamily.toCatFamily ⟨l, T⟩)
        α g j).symm)
  exact ⟨_, δ_one_edge_ofNerve _, proj_app_edge_ofNerve _, isCoCartesianEdge_operatorHom e he⟩

end ProductOperators

end InfinityCat
