import Canon.Bridge.Proofs.HigherCat.Morita.PredicateFamily
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HigherCat.MoritaCell
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.NerveMapping

/-!
# The algebras at the vertices of a chain

A point of a level of the uple space of chains of maps has a map at each vertex of its last
parameter.  It is the map of a constant chain, commutes with composition, is an algebra with the
property for a chain of such algebras, and points in one component have naturally equivalent
maps over the base.

## Main definitions and results

* `HigherCat.Bridge.chainVertex`
* `HigherCat.Bridge.areNaturallyEquivalentOver_chainVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace InfinityCat

variable {A C C' : SSet.{u}}

/-- The two names of the vertex of a map. -/
theorem homVertexEquiv_eq_mapVertex (F : A ⟶ C) :
    InfinityCat.homVertexEquiv A C F = mapVertex F :=
  rfl

/-- Evaluation at a vertex of the source, on the simplicial set of maps. -/
noncomputable def valueAtVertex (b : A _⦋0⦌) (C : SSet.{u}) : (ihom A).obj C ⟶ C :=
  evAt ((unitHomEquiv A).symm b) C

/-- Evaluation at a vertex sends the vertex of a map to its value there. -/
theorem evalVertex_app_homVertexEquiv (b : A _⦋0⦌) (F : A ⟶ C) :
    (valueAtVertex b C).app _ (InfinityCat.homVertexEquiv A C F) = F.app _ b := by
  rw [valueAtVertex, evAt_app_zero, show ihomVertexEquiv A C (InfinityCat.homVertexEquiv A C F) = F
    from SSet.hom_ext (congrFun rfl), ← (unitHomEquiv C).eq_symm_apply, unitHomEquiv_symm_app]

/-- Evaluation at a vertex commutes with composition. -/
theorem map_valueAtVertex (b : A _⦋0⦌) (φ : C ⟶ C') :
    (ihom A).map φ ≫ valueAtVertex b C' = valueAtVertex b C ≫ φ := by
  simp only [valueAtVertex, evAt, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) ((ihom.ev A).naturality φ)

/-- The component at a vertex of the transformation of an edge of maps is its evaluation. -/
theorem yonedaEquiv_symm_evalVertex (b : A _⦋0⦌) (e : ((ihom A).obj C) _⦋1⦌) :
    SSet.yonedaEquiv.symm e ≫ valueAtVertex b C =
      lift (SSet.const b) (𝟙 Δ[1]) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e) := by
  rw [valueAtVertex, evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, whiskerRight_fst, lift_fst]
    exact SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · rw [Category.assoc, whiskerRight_snd, lift_snd, ← leftUnitor_hom, Iso.inv_hom_id]

end InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ} {C C' : SSet.{u}}

/-- The map at a vertex of a chain of maps. -/
noncomputable def chainVertex {K : Fin (n + 1) → SimplexCategory}
    (z : (((algAmbient n).obj C).obj (op K)) _⦋0⦌) (i : Fin ((K (Fin.last n)).len + 1)) :
    NDelta.over.{u} ((initFunctor n).obj K) ⟶ C :=
  (InfinityCat.homVertexEquiv _ C).symm
    ((valueAtVertex (stdSimplex.obj₀Equiv.symm i) _).app _ z)

variable {K : Fin (n + 1) → SimplexCategory}

/-- The map at a vertex commutes with composition. -/
theorem chainVertex_map (φ : C ⟶ C') (z : (((algAmbient n).obj C).obj (op K)) _⦋0⦌)
    (i : Fin ((K (Fin.last n)).len + 1)) :
    chainVertex ((((algAmbient n).map φ).app (op K)).app (op ⦋0⦌) z) i = chainVertex z i ≫ φ := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (map_valueAtVertex _
    ((ihom (NDelta.over.{u} ((initFunctor n).obj K))).map φ)) (op ⦋0⦌)) z).trans ?_
  show ((ihom _).map φ).app _ _ = _
  exact congrArg (fun w => ((ihom _).map φ).app (op ⦋0⦌) w)
    (Equiv.apply_symm_apply (InfinityCat.homVertexEquiv _ C) _).symm

variable {p : C ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}

variable (p P) in
/-- The algebra at a vertex, as a map of simplicial sets on the chains of algebras with a
property. -/
noncomputable def predVertex (K : Fin (n + 1) → SimplexCategory)
    (i : Fin ((K (Fin.last n)).len + 1)) :
    (InfinityCat.core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (predAlg p P ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}) ⟶
      (predAlg p P ((initFunctor n).obj K) : SSet.{u}) :=
  (InfinityCat.core _).ι ≫ valueAtVertex (stdSimplex.obj₀Equiv.symm i) _

/-- The map at a vertex of a chain of algebras is the vertex evaluated there. -/
theorem chainVertex_predIncl (z : (InfinityCat.core ((ihom (stdSimplex.{u}.obj
      (K (Fin.last n)))).obj (predAlg p P ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}) _⦋0⦌)
    (i : Fin ((K (Fin.last n)).len + 1)) :
    chainVertex ((predIncl p P K).app (op ⦋0⦌) z) i =
      (InfinityCat.homVertexEquiv _ C).symm ((predVertex p P K i).app _ z).1 :=
  congrArg (InfinityCat.homVertexEquiv _ C).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app (map_valueAtVertex _
      (predAlg p P ((initFunctor n).obj K)).ι) (op ⦋0⦌)) _)

/-- The map at a vertex of a chain of algebras with a property is one over the base. -/
theorem chainVertex_predIncl_mem (z : (InfinityCat.core ((ihom (stdSimplex.{u}.obj
      (K (Fin.last n)))).obj (predAlg p P ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}) _⦋0⦌)
    (i : Fin ((K (Fin.last n)).len + 1)) :
    chainVertex ((predIncl p P K).app (op ⦋0⦌) z) i ≫ p =
        NDelta.overProj.{u} ((initFunctor n).obj K) ∧
      P _ (chainVertex ((predIncl p P K).app (op ⦋0⦌) z) i) := by
  rw [chainVertex_predIncl]
  have h := (predAlg_le_over _ _ ((predVertex p P K i).app _ z).2).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- Two algebras joined by an invertible edge are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_edge [InnerFibration p] {I : Fin n → SimplexCategory}
    {x y : (predAlg p P I : SSet.{u}) _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e) :
    AreNaturallyEquivalentOver p ((InfinityCat.homVertexEquiv _ C).symm x.1)
      ((InfinityCat.homVertexEquiv _ C).symm y.1) := by
  let σ : ((ihom (NDelta.over.{u} I)).obj C) _⦋1⦌ := e.edge.1
  let H := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm σ)
  have hH : mapSimplex H = σ := by
    unfold mapSimplex
    rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  have hv : ∀ {F : NDelta.over.{u} I ⟶ C} {v : (predAlg p P I : SSet.{u}) _⦋0⦌},
      mapVertex F = v.1 → F = (InfinityCat.homVertexEquiv _ C).symm v.1 := fun {F v} hF =>
    (Equiv.eq_symm_apply _).2 hF
  refine areNaturallyEquivalentOver_of_transformation H ?_ ?_ ?_ fun b => ?_
  · refine hv ?_
    rw [← δ_one_mapSimplex, hH]
    exact congrArg Subtype.val e.src_eq
  · refine hv ?_
    rw [← δ_zero_mapSimplex, hH]
    exact congrArg Subtype.val e.tgt_eq
  · have hσ : ((ihom (NDelta.over.{u} I)).map p).app _ σ ∈
        (Subcomplex.ofSimplex (InfinityCat.homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj _ :=
      e.edge.2.1
    obtain ⟨f, hf⟩ := hσ
    have hm := (predAlg_le_over I _ x.2).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hm
    show H ≫ p = fst _ _ ≫ (InfinityCat.homVertexEquiv _ C).symm x.1 ≫ p
    rw [hm.1]
    refine mapSimplex_injective ?_
    have h₁ : mapSimplex (H ≫ p) = ((ihom (NDelta.over.{u} I)).map p).app _ σ := by
      rw [← hH]
      exact (congrArg SSet.yonedaEquiv (MonoidalClosed.curry_natural_right _ _)).trans
        (SSet.yonedaEquiv_comp _ _)
    rw [h₁, ← hf, homVertexEquiv_eq_mapVertex, ← σ_mapVertex]
    exact congrArg
      (fun g => ((ihom (NDelta.over.{u} I)).obj (NDelta.{u} n)).map g (mapVertex _))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext f.unop (SimplexCategory.σ 0)))
  · refine isInvertibleEdge_of_edge_eq (f := (e.map (predAlg p P I).ι).map (valueAtVertex b C)) ?_
      ((he.map _).map _)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (yonedaEquiv_symm_evalVertex b σ))

/-- Chains of algebras in one component have naturally equivalent algebras at each vertex. -/
theorem areNaturallyEquivalentOver_chainVertex [Quasicategory C] (h : PredStable p P)
    {z z' : ((predUple h).obj (op K)) _⦋0⦌} (hz : SSet.π₀.mk z = SSet.π₀.mk z')
    (i : Fin ((K (Fin.last n)).len + 1)) :
    AreNaturallyEquivalentOver p
      (chainVertex ((((predUpleIncl h).app (op K))).app (op ⦋0⦌) z) i)
      (chainVertex ((((predUpleIncl h).app (op K))).app (op ⦋0⦌) z') i) := by
  have : InnerFibration p := innerFibration_of_quasicategory_nerve p
  induction (SSet.π₀.mk_eq_mk_iff _ _).1 hz with
  | rel z z' h₁ =>
    obtain ⟨e⟩ := h₁
    have he : IsInvertibleEdge (e.map (InfinityCat.core _).ι) := by
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (e.edge.2 (𝟙 _))
      rw [op_id, Functor.map_id_apply]
      rfl
    have := areNaturallyEquivalentOver_of_edge _ (he.map (valueAtVertex (stdSimplex.obj₀Equiv.symm i)
      (predAlg p P ((initFunctor n).obj K) : SSet.{u})))
    show AreNaturallyEquivalentOver p (chainVertex ((predIncl p P K).app _ z) i)
      (chainVertex ((predIncl p P K).app _ z') i)
    exact (congrArg₂ (AreNaturallyEquivalentOver p) (chainVertex_predIncl z i)
      (chainVertex_predIncl z' i)).mpr this
  | refl z => exact AreNaturallyEquivalentOver.refl_of_quasicategory p _
  | symm z z' _ ih => exact AreNaturallyEquivalentOver.symm_of_nerve (π := p) (ih
      (SSet.π₀.mk_eq_mk_iff _ _ |>.2 (by assumption)))
  | trans z z' z'' _ _ ih ih' =>
    exact AreNaturallyEquivalentOver.trans_of_nerve (π := p)
      (ih ((SSet.π₀.mk_eq_mk_iff _ _).2 (by assumption)))
      (ih' ((SSet.π₀.mk_eq_mk_iff _ _).2 (by assumption)))

end HigherCat.Bridge
