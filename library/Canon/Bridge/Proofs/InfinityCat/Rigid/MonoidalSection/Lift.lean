import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorEdges
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# Diagrams of products and operators lift to the nerve of operators

A diagram of infinity-categories over the nerve of pointed finite sets whose values are the
products of given families and whose edges are operators, up to natural equivalence, is the
image of one diagram in the nerve of operators with these families as values: the spaces of
operators are unions of components of the spaces of functors, and every vertex of a space of
chains is joined by an edge to the path with two elements.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main results

* `InfinityCat.ProductOperators.exists_lift`: the lift.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat.ProductOperators

/-- A functor naturally equivalent to the functor of products under a multilinear morphism is an
operator. -/
theorem isOperator_homEquiv' {X Y : PresentableFamily.{w, u}}
    (o : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y)
    (ho : PresentableFamily.IsMultilinear.{w} o)
    {f : CatFamily.productObj (PresentableFamily.toCatFamily X) ⟶
      CatFamily.productObj (PresentableFamily.toCatFamily Y)}
    (h : AreNaturallyEquivalent (CatFamily.productHom o) f) :
    IsOperator X Y (CatFamily.index o) (homEquiv' _ _ f) := by
  obtain ⟨e⟩ := nonempty_edge_mappingSpace
    (A := CatFamily.productObj (PresentableFamily.toCatFamily X))
    (B := CatFamily.productObj (PresentableFamily.toCatFamily Y)) h
  have key : (homEquiv' (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y))).symm
        ((CatFamily.productMap _ _).app (op ⦋0⦌) o) = CatFamily.productHom o := by
    refine piSSet_hom_ext fun j => ?_
    ext d x
    rfl
  exact ⟨o, rfl, ho, ⟨e.ofEq ((homEquiv'_catObj _).symm.trans
    ((congrArg (homEquiv' (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y))) key.symm).trans
        (Equiv.apply_symm_apply _ _))) (homEquiv'_catObj f).symm⟩⟩

/-- Operators stay operators along edges of the mapping objects of pairs. -/
theorem mem_operators_of_edge {X Y : PresentableFamily.{w, u}}
    {x y : Indexed CatObj.{u} FinPtd.{u + 1}} (hx : x = base X) (hy : y = base Y)
    {v v' : (sHom x y) _⦋0⦌} (e : Edge v v') (h : sCast hx hy v ∈ operators X Y) :
    sCast hx hy v' ∈ operators X Y := by
  subst hx hy
  have h₁ : ((sHom (base X) (base Y)).δ 1 e.edge).2 = ((sHom (base X) (base Y)).δ 0 e.edge).2 :=
    rfl
  rw [e.src_eq, e.tgt_eq] at h₁
  change IsOperator X Y v'.2.down v'.1
  rw [← h₁]
  exact (show IsOperator X Y v.2.down v.1 from h).of_edge (e.map (fst _ _))

/-- A morphism of pairs with the arrows of an operator is one. -/
theorem mem_operators_of_arrow_eq {X Y : PresentableFamily.{w, u}}
    {x y : Indexed CatObj.{u} FinPtd.{u + 1}} (hx : x = base X) (hy : y = base Y) (p : x ⟶ y)
    {f : CatFamily.productObj (PresentableFamily.toCatFamily X) ⟶
      CatFamily.productObj (PresentableFamily.toCatFamily Y)}
    {o : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y}
    (ho : PresentableFamily.IsMultilinear.{w} o)
    (h : AreNaturallyEquivalent (CatFamily.productHom o) f)
    (h₁ : Arrow.mk p.1 = Arrow.mk f)
    (h₂ : Arrow.mk p.2 =
      Arrow.mk (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index o)) :
    sCast hx hy (homEquiv' x y p) ∈ operators X Y := by
  subst hx hy
  obtain ⟨p₁, p₂⟩ := p
  obtain rfl := Arrow.mk_injective _ _ h₁
  obtain rfl := Arrow.mk_injective _ _ h₂
  rw [homEquiv'_pair]
  exact isOperator_homEquiv' o ho h

/-- The morphism of pairs under an operator. -/
theorem underlying_inclusion_map {X Y : ProductOperators.{w, u}} (f : X ⟶ Y) :
    (CoherentNerve.underlying subcategory.{w, u}.inclusion).map f = f.1 := by
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  exact congrArg Subtype.val
    ((SSet.unitHomEquiv (subcategory.{w, u}.hom X Y : SSet.{u})).apply_symm_apply
      ⟨homEquiv' (base X) (base Y) f.1, f.2⟩)

/-- The map to pointed finite sets is the second component of the inclusion in pairs. -/
theorem toNerveApp_inclusion (n : ℕ)
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      ProductOperators.{w, u}) :
    toNerveApp isConstantOnEdges_indexFunctor n T =
      toNerveApp Indexed.isConstantOnEdges_sndFunctor n
        (T.comp SSet subcategory.{w, u}.inclusion) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change indexFunctor.map ((CoherentNerve.underlying T).map _) =
    (Indexed.sndFunctor CatObj.{u} FinPtd.{u + 1}).map
      ((CoherentNerve.underlying (T.comp SSet subcategory.{w, u}.inclusion)).map _)
  rw [underlying_comp_map, underlying_inclusion_map]
  rfl

/-- Diagrams of operators with the same families and the same images are equal. -/
theorem eq_of_app_eq {d : SimplexCategoryᵒᵖ}
    {T T' : (SimplicialNerve ProductOperators.{w, u}).obj d}
    (hobj : ∀ a, EnrichedFunctor.obj T ⟨a⟩ = EnrichedFunctor.obj T' ⟨a⟩)
    (h₁ : forget.app d T = forget.app d T') (h₂ : proj.app d T = proj.app d T') : T = T' := by
  have hS : EnrichedFunctor.comp SSet T subcategory.{w, u}.inclusion =
      EnrichedFunctor.comp SSet T' subcategory.{w, u}.inclusion := by
    refine (indexedComparison_app_bijective.{u, u + 1} CatObj.{u} FinPtd.{u + 1} d).1
      (Prod.ext h₁ ?_)
    exact (toNerveApp_inclusion _ T).symm.trans (h₂.trans (toNerveApp_inclusion _ T'))
  refine functor_ext_values hobj fun a b e v => Subtype.ext ?_
  rw [show Subtype.val (sCast (hobj a) (hobj b) ((EnrichedFunctor.map T ⟨a⟩ ⟨b⟩).app e v)) =
    (subcategory.{w, u}.inclusion.map _ _).app e
      (sCast (hobj a) (hobj b) ((EnrichedFunctor.map T ⟨a⟩ ⟨b⟩).app e v)) from rfl, map_app_sCast]
  have hv := (mk_sCast (congrArg (subcategory.{w, u}.inclusion).obj (hobj a))
    (congrArg (subcategory.{w, u}.inclusion).obj (hobj b))
    ((subcategory.{w, u}.inclusion.map _ _).app e
      ((EnrichedFunctor.map T ⟨a⟩ ⟨b⟩).app e v))).trans
    (congrArg (fun S : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
          (Indexed CatObj.{u} FinPtd.{u + 1}) =>
      (⟨S.obj ⟨a⟩, S.obj ⟨b⟩, (S.map ⟨a⟩ ⟨b⟩).app e v⟩ :
        Σ A B : Indexed CatObj.{u} FinPtd.{u + 1}, (sHom A B).obj e)) hS)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hv).2)).2

/-- The first component of a morphism of pairs under a diagram of pairs. -/
theorem fst_underlying_map {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Indexed CatObj.{u} FinPtd.{u + 1}))
    {i j : SimplicialThickening J} (p : i ⟶ j) :
    ((CoherentNerve.underlying S).map p).1 = (CoherentNerve.underlying (S.comp SSet
      (Indexed.fstFunctor CatObj.{u} FinPtd.{u + 1}))).map p := by
  rw [underlying_comp_map,
    CoherentNerve.underlying_map (Indexed.fstFunctor CatObj.{u} FinPtd.{u + 1})]
  refine (((homEquiv' _ _).symm_apply_eq).2 ?_).symm
  exact congrArg Prod.fst (homEquiv'_pair _)

/-- The arrow of an edge of a simplex of a coherent nerve. -/
theorem arrowOfEdge_map {C : Type*} [Category.{u} C] [SimplicialCategory C] {n : SimplexCategory}
    (φ : ⦋1⦌ ⟶ n)
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.len + 1)))) C) :
    Straightening.arrowOfEdge ((SimplicialNerve C).map φ.op S) =
      Arrow.mk ((CoherentNerve.underlying S).map
        (edgePath (⟨φ.toOrderHom 0⟩ : ULift.{u} (Fin (n.len + 1))) ⟨φ.toOrderHom 1⟩
          (φ.toOrderHom.monotone (Fin.zero_le 1)))) := by
  refine congrArg Arrow.mk ?_
  refine (underlying_comp_map (SimplicialThickening.functor φ.toOrderHom.uliftMap) S _).trans ?_
  exact congrArg (CoherentNerve.underlying S).map (underlying_functor_map_edgePath _ _ _ _)

variable {L : SSet.{u + 1}}

/-- The arrow of the image of an edge of a simplex. -/
theorem arrowOfEdge_app_map (G : L ⟶ CatInfty.{u}) {d : SimplexCategoryᵒᵖ} (φ : ⦋1⦌ ⟶ d.unop)
    (σ : L.obj d) :
    Straightening.arrowOfEdge (C := CatObj.{u}) (G.app (op ⦋1⦌) (L.map φ.op σ)) =
      Arrow.mk ((CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) CatObj.{u} from G.app d σ)).map
          (edgePath (⟨φ.toOrderHom 0⟩ : ULift.{u} (Fin (d.unop.len + 1))) ⟨φ.toOrderHom 1⟩
            (φ.toOrderHom.monotone (Fin.zero_le 1)))) := by
  induction d using Opposite.rec with | _ n => ?_
  have h : G.app (op ⦋1⦌) (L.map φ.op σ) = CatInfty.{u}.map φ.op (G.app (op n) σ) :=
    NatTrans.naturality_apply G φ.op σ
  rw [h]
  exact arrowOfEdge_map (C := CatObj.{u}) φ _

/-- The vertex of a simplex at a position. -/
abbrev vertexAt {d : SimplexCategoryᵒᵖ} (σ : L.obj d)
    (a : ULift.{u} (Fin (d.unop.len + 1))) : L _⦋0⦌ :=
  L.map (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ

/-- **A diagram whose values are products and whose edges are operators lifts.** -/
theorem exists_lift (G : L ⟶ CatInfty.{u}) (ν : L ⟶ NFin.{u + 1})
    (X : L _⦋0⦌ → PresentableFamily.{w, u})
    (hX : ∀ k, (EnrichedFunctor.obj (G.app (op ⦋0⦌) k) ⟨⟨0⟩⟩ : CatObj.{u}) =
      CatFamily.productObj (PresentableFamily.toCatFamily (X k)))
    (hν : ∀ k, ν.app (op ⦋0⦌) k = NFin.pt (X k).1)
    (hG : ∀ {k l : L _⦋0⦌} (e : Edge k l),
      ∃ (f : CatFamily.productObj (PresentableFamily.toCatFamily (X k)) ⟶
          CatFamily.productObj (PresentableFamily.toCatFamily (X l)))
        (o : PresentableFamily.toCatFamily (X k) ⟶ PresentableFamily.toCatFamily (X l)),
        PresentableFamily.IsMultilinear.{w} o ∧
          Straightening.arrowOfEdge (C := CatObj.{u}) (G.app (op ⦋1⦌) e.edge) = Arrow.mk f ∧
          ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
            (show FinPtd.of.{u + 1} (X k).1 ⟶ FinPtd.of (X l).1 from CatFamily.index o) ∧
          AreNaturallyEquivalent f (CatFamily.productHom o)) :
    ∃ s : L ⟶ SimplicialNerve ProductOperators.{w, u},
      s ≫ forget = G ∧ s ≫ proj = ν ∧ ∀ k, s.app (op ⦋0⦌) k = object (X k) := by
  have key : ∀ (d : SimplexCategoryᵒᵖ) (σ : L.obj d),
      ∃ T : (SimplicialNerve ProductOperators.{w, u}).obj d,
        (∀ a, EnrichedFunctor.obj T ⟨a⟩ = X (vertexAt σ a)) ∧
          forget.app d T = G.app d σ ∧ proj.app d T = ν.app d σ := by
    intro d σ
    obtain ⟨S, hS⟩ := (indexedComparison_app_bijective.{u, u + 1} CatObj.{u} FinPtd.{u + 1} d).2
      (G.app d σ, ν.app d σ)
    let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (Indexed CatObj.{u} FinPtd.{u + 1}) := S
    have hS₁ : S'.comp SSet (Indexed.fstFunctor CatObj.{u} FinPtd.{u + 1}) = G.app d σ :=
      congrArg Prod.fst hS
    have hS₂ : toNerveApp Indexed.isConstantOnEdges_sndFunctor d.unop.len S' = ν.app d σ :=
      congrArg Prod.snd hS
    have hobj : ∀ a, S'.obj ⟨a⟩ = base (X (vertexAt σ a)) := fun a => by
      have ha : (S'.obj ⟨a⟩).fst = (base (X (vertexAt σ a))).fst := by
        refine Eq.trans ?_ (hX (vertexAt σ a))
        refine (congrArg (fun T : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) CatObj.{u} => T.obj ⟨a⟩)
            hS₁).trans ?_
        exact (congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
          (NatTrans.naturality_apply G (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)).symm
      have hb : (S'.obj ⟨a⟩).snd = (base (X (vertexAt σ a))).snd := by
        refine Eq.trans ?_ (congrArg (fun v : ComposableArrows FinPtd.{u + 1} 0 => v.obj 0)
          (hν (vertexAt σ a)))
        refine (congrArg (fun x : ComposableArrows FinPtd.{u + 1} d.unop.len => x.obj a.down)
          hS₂).trans ?_
        exact (congrArg (fun v : ComposableArrows FinPtd.{u + 1} 0 => v.obj 0)
          (NatTrans.naturality_apply ν (SimplexCategory.const ⦋0⦌ d.unop a.down).op σ)).symm
      exact congrArg₂ Indexed.mk ha hb
    have hpath : ∀ a b (hab : a ≤ b),
        sCast (hobj a) (hobj b)
          (homEquiv' _ _ ((CoherentNerve.underlying S').map (edgePath a b hab))) ∈
          operators (X (vertexAt σ a)) (X (vertexAt σ b)) := by
      intro a b hab
      let φ : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe a.down b.down hab
      have hend : ∀ (i : Fin 2) (c : ULift.{u} (Fin (d.unop.len + 1))),
          SimplexCategory.δ i ≫ φ = SimplexCategory.const ⦋0⦌ d.unop c.down →
            L.δ i (L.map φ.op σ) = vertexAt σ c := fun i c h => by
        change L.map _ (L.map φ.op σ) = _
        rw [← Functor.map_comp_apply, ← op_comp, h]
      obtain ⟨f, o, ho, hf, hνe, hfo⟩ := hG (Edge.mk (L.map φ.op σ)
        (hend 1 a (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i; rfl))))
        (hend 0 b (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i; rfl)))))
      refine mem_operators_of_arrow_eq (hobj a) (hobj b) _ ho hfo.symm ?_ ?_
      · refine Eq.trans ?_ hf
        refine (congrArg Arrow.mk (fst_underlying_map S' (edgePath a b hab))).trans ?_
        refine Eq.trans ?_ (arrowOfEdge_app_map G φ σ).symm
        exact congrArg (fun Q : EnrichedFunctor SSet.{u}
          (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) CatObj.{u} =>
            Arrow.mk ((CoherentNerve.underlying Q).map (edgePath a b hab))) hS₁
      · have h₂ : Arrow.mk ((CoherentNerve.underlying S').map (edgePath a b hab)).2 =
            Arrow.mk ((show ComposableArrows FinPtd.{u + 1} d.unop.len from ν.app d σ).map
              (homOfLE (show a.down ≤ b.down from hab))) := by
          rw [← hS₂]
          rfl
        refine h₂.trans ?_
        refine (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 =>
          Arrow.mk (z.map (homOfLE (Fin.zero_le (1 : Fin 2)))))
            ((NatTrans.naturality_apply ν φ.op σ).symm.trans hνe))
    have hmem : ∀ a b (t : (Chains a b).obj (op ⦋0⦌)),
        sCast (hobj a) (hobj b) ((S'.map ⟨a⟩ ⟨b⟩).app _ t) ∈
          operators (X (vertexAt σ a)) (X (vertexAt σ b)) := by
      intro a b t
      have hab : a ≤ b := Chains.le_of_chain t
      have h : edgePath a b hab ⟶ t.obj 0 := by
        refine ⟨⟨⟨?_⟩⟩⟩
        intro c hc
        rcases hc with rfl | rfl
        · exact (t.obj 0).left
        · exact (t.obj 0).right
      refine mem_operators_of_edge (hobj a) (hobj b)
        (Edge.mk ((S'.map ⟨a⟩ ⟨b⟩).app _ (ComposableArrows.mk₁ h)) ?_ ?_) (hpath a b hab)
      · refine (SSet.δ_naturality_apply (S'.map ⟨a⟩ ⟨b⟩) (1 : Fin 2)
          (ComposableArrows.mk₁ h)).symm.trans ?_
        rw [CoherentNerve.underlying_map, Equiv.apply_symm_apply]
        exact congrArg _ (ComposableArrows.ext₀ rfl)
      · refine (SSet.δ_naturality_apply (S'.map ⟨a⟩ ⟨b⟩) (0 : Fin 2)
          (ComposableArrows.mk₁ h)).symm.trans ?_
        exact congrArg _ (ComposableArrows.ext₀ rfl)
    obtain ⟨T, hT, hTS⟩ := exists_comp_eq_with_obj (G := subcategory.{w, u}.inclusion)
      (fun _ _ _ _ _ h => Subtype.ext h) S' (fun a => X (vertexAt σ a)) hobj
      (fun a b e v => by
        refine ⟨⟨sCast (hobj a) (hobj b) ((S'.map ⟨a⟩ ⟨b⟩).app e v), fun θ => ?_⟩, rfl⟩
        rw [sCast_map, ← NatTrans.naturality_apply]
        exact hmem a b _)
    refine ⟨T, hT, ?_, ?_⟩
    · exact (congrArg (fun Q : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
          (Indexed CatObj.{u} FinPtd.{u + 1}) =>
        Q.comp SSet (Indexed.fstFunctor CatObj.{u} FinPtd.{u + 1})) hTS).trans hS₁
    · refine (toNerveApp_inclusion _ T).trans ?_
      rw [hTS]
      exact hS₂
  choose T hT h₁ h₂ using key
  refine ⟨{ app := fun d => ↾fun σ => T d σ, naturality := fun d d' θ => ?_ }, ?_, ?_, fun k => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun σ => eq_of_app_eq (fun a => ?_) ?_ ?_
    · refine (hT d' (L.map θ σ) a).trans (Eq.trans ?_ (hT d σ _).symm)
      refine congrArg X ?_
      change L.map _ (L.map θ σ) = L.map _ σ
      rw [← Functor.map_comp_apply]
      rfl
    · exact (h₁ _ _).trans ((NatTrans.naturality_apply G θ σ).trans
        (((congrArg _ (h₁ d σ)).symm.trans (NatTrans.naturality_apply forget θ (T d σ)).symm)))
    · exact (h₂ _ _).trans ((NatTrans.naturality_apply ν θ σ).trans
        (((congrArg _ (h₂ d σ)).symm.trans (NatTrans.naturality_apply proj θ (T d σ)).symm)))
  · ext d σ
    exact h₁ d σ
  · ext d σ
    exact h₂ d σ
  · refine CoherentNerve.vertex_ext ((hT _ k ⟨0⟩).trans (congrArg X ?_))
    change L.map _ k = k
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
    exact L.map_id_apply _ k

end InfinityCat.ProductOperators
