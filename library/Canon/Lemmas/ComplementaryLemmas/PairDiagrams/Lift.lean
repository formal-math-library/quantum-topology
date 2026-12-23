import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Ingressive
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport

/-!
# Diagrams of pairs from diagrams of infinity-categories

A diagram of infinity-categories whose values have pair structures that its functors preserve is a
diagram of pairs.

## Main results

* `ComplementaryLemmas.pairSimplex`: a simplex of pairs.
* `ComplementaryLemmas.exists_pairDiagram`: the diagram of pairs.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat CoherentNerve

noncomputable section

namespace ComplementaryLemmas

variable {J : Type u} [LinearOrder J]

/-- An infinity-category with a pair structure. -/
abbrev pairOfObj (X : CatObj.{u}) (I : PairStructure X.carrier) : Pair.{u} :=
  ⟨X.carrier, inferInstance, I⟩

/-- The map of infinity-categories that a simplex of `Cat∞` gives a path. -/
abbrev pathMap (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    {i j : SimplicialThickening J} (w : i ⟶ j) : (G.obj i).carrier ⟶ (G.obj j).carrier :=
  (underlying G).map w

/-- A simplex of infinity-categories whose values have pair structures that its functors preserve,
as a simplex of pairs. -/
def pairSimplex (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    (I : ∀ j, PairStructure (G.obj j).carrier)
    (h : ∀ (i j : SimplicialThickening J) (w : i ⟶ j) (a : (G.obj i).carrier _⦋1⦌),
      (I i).mem a → (I j).mem ((pathMap G w).app _ a)) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) pairCategory.{u}.Obj where
  obj j := pairOfObj (G.obj j) (I j)
  map i j := Subcomplex.lift (G.map i j) (by
    rintro d _ ⟨x, rfl⟩ v a ha
    have := h i j (x.obj (v.toOrderHom 0)) a ha
    rw [pathMap, underlying_map] at this
    have hx : homEquiv' i j (x.obj (v.toOrderHom 0)) =
        (i ⟶[SSet] j : SSet.{u}).map v.op x := ComposableArrows.ext₀ rfl
    rw [hx, NatTrans.naturality_apply] at this
    exact this)
  map_id i := by
    rw [← cancel_mono (pairCategory.hom _ _).ι]
    exact G.map_id i
  map_comp i j k := by
    rw [← cancel_mono (pairCategory.hom _ _).ι]
    exact G.map_comp i j k

/-- Equal simplices with equal pair structures give equal simplices of pairs. -/
theorem pairSimplex_congr {G G' : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u}}
    (hG : G = G') {I : ∀ j, PairStructure (G.obj j).carrier}
    {I' : ∀ j, PairStructure (G'.obj j).carrier} (hI : ∀ j, HEq (I j) (I' j)) (h h') :
    pairSimplex G I h = pairSimplex G' I' h' := by
  subst hG
  obtain rfl : I = I' := funext fun j => eq_of_heq (hI j)
  rfl

/-- The functors of comparable paths are naturally equivalent. -/
theorem areNaturallyEquivalent_pathMap
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u})
    {i j : SimplicialThickening J} {p q : i ⟶ j} (h : p ⟶ q) :
    AreNaturallyEquivalent (pathMap G p) (pathMap G q) := by
  have hv : ∀ v : i ⟶ j, (G.map i j).app _ (homEquiv' i j v) =
      homEquiv' (G.obj i) (G.obj j) ((underlying G).map v) := fun v => by
    rw [underlying_map, Equiv.apply_symm_apply]
  have h1 : (sHom (G.obj i) (G.obj j)).δ 1 ((G.map i j).app _ (ComposableArrows.mk₁ h)) =
      (G.map i j).app _ (homEquiv' i j p) :=
    (SSet.δ_naturality_apply (G.map i j) (n := 0) 1 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  have h0 : (sHom (G.obj i) (G.obj j)).δ 0 ((G.map i j).app _ (ComposableArrows.mk₁ h)) =
      (G.map i j).app _ (homEquiv' i j q) :=
    (SSet.δ_naturality_apply (G.map i j) (n := 0) 0 (ComposableArrows.mk₁ h)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  exact CatTransfer.areNaturallyEquivalent_of_edge _ (h1.trans (hv p)) (h0.trans (hv q))

/-- It is enough that the functors of paths without intermediate vertex preserve the pair
structures. -/
theorem mem_pathMap {G : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u}}
    {I : ∀ j, PairStructure (G.obj j).carrier}
    (h : ∀ (i j : J) (hij : i ≤ j) (a : (G.obj ⟨i⟩).carrier _⦋1⦌),
      (I ⟨i⟩).mem a → (I ⟨j⟩).mem ((pathMap G (edgePath i j hij)).app _ a))
    (i j : SimplicialThickening J) (w : i ⟶ j) (a : (G.obj i).carrier _⦋1⦌) (ha : (I i).mem a) :
    (I j).mem ((pathMap G w).app _ a) := by
  have hw : i.as ≤ j.as := SimplicialThickening.Path.le w
  let m : edgePath i.as j.as hw ⟶ w := ⟨⟨⟨by
    rintro _ (rfl | rfl)
    · exact w.left
    · exact w.right⟩⟩⟩
  exact (ingressive_app_iff (I j) (areNaturallyEquivalent_pathMap G m) a).1 (h i.as j.as hw a ha)

/-- A pair structure read on an equal infinity-category. -/
def castStructure {X Y : CatObj.{u}} (h : X = Y) (I : PairStructure X.carrier) :
    PairStructure Y.carrier :=
  h ▸ I

theorem castStructure_heq {X Y : CatObj.{u}} (h : X = Y) (I : PairStructure X.carrier) :
    HEq (castStructure h I) I := by
  subst h
  rfl

theorem mem_castStructure {X Y : CatObj.{u}} (h : X = Y) (I : PairStructure X.carrier)
    {a : X.carrier _⦋1⦌} {b : Y.carrier _⦋1⦌}
    (hab : (⟨Y, b⟩ : Σ Z : CatObj.{u}, Z.carrier _⦋1⦌) = ⟨X, a⟩) :
    (castStructure h I).mem b ↔ I.mem a := by
  subst h
  rw [CatObj.eq_of_sigma_eq hab]
  rfl

/-- The map of a path acts as the constant chain at it. -/
theorem pathMap_app (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u}) {i j : J}
    (h : i ≤ j) {d : SimplexCategoryᵒᵖ} (a : (G.obj ⟨i⟩).carrier.obj d) :
    (pathMap G (edgePath i j h)).app d a =
      CatObj.act ((G.map ⟨i⟩ ⟨j⟩).app d (Chains.edge i j h d)) a := by
  have hvert : ∀ {X Y : CatObj.{u}} (v : (sHom X Y : SSet.{u}) _⦋0⦌) (θ : op ⦋0⦌ ⟶ d)
      (w : X.carrier.obj d), CatObj.act ((sHom X Y).map θ v) w =
        ((homEquiv' X.carrier Y.carrier).symm v.1).app d w := by
    intro X Y v θ w
    change v.1.app d (θ ≫ 𝟙 d) w = _
    rw [Category.comp_id,
      show θ = (SimplexCategory.const d.unop ⦋0⦌ 0).op from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    rfl
  have he : Chains.edge i j h d = (Chains i j).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (homEquiv' _ _ (edgePath i j h)) := Chains.ext fun _ => rfl
  rw [he, NatTrans.naturality_apply, hvert, pathMap, underlying_map]
  rfl

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- A vertex of a simplex. -/
abbrev simplexVertexAt {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : Idx.{u} e) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ e.unop j.down).op σ

theorem vertexValue_simplexVertexAt {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : Idx.{u} e) :
    vertexValue p (simplexVertexAt σ j) = (simplexValue p σ).obj ⟨j⟩ := by
  rw [vertexValue, simplexValue_map]
  rfl

variable {p} in
theorem mem_vertexStructure (I : ∀ s : K _⦋0⦌, PairStructure (vertexValue p s).carrier)
    {s s' : K _⦋0⦌} (h : s = s') {a : (vertexValue p s).carrier _⦋1⦌}
    {b : (vertexValue p s').carrier _⦋1⦌}
    (hab : (⟨_, a⟩ : Σ Z : CatObj.{u}, Z.carrier _⦋1⦌) = ⟨_, b⟩) :
    (I s).mem a ↔ (I s').mem b := by
  subst h
  rw [CatObj.eq_of_sigma_eq hab]

variable {p} in
/-- If the functors of edges preserve the pair structures at vertices, those of the edges of a
simplex preserve the structures at its vertices. -/
theorem mem_pathMap_edgePath (I : ∀ s : K _⦋0⦌, PairStructure (vertexValue p s).carrier)
    (hI : ∀ (τ : K _⦋1⦌) (a : (vertexValue p (K.δ 1 τ)).carrier _⦋1⦌), (I (K.δ 1 τ)).mem a →
      (I (K.δ 0 τ)).mem ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
        (x₀ := ULift.up (K.δ 1 τ)) (x₁ := ULift.up (K.δ 0 τ)) (ULift.up τ) rfl rfl).map p)).hom.app
          _ a)) {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (i j : Idx.{u} e) (hij : i ≤ j)
    (a : ((simplexValue p σ).obj ⟨i⟩).carrier _⦋1⦌)
    (ha : (castStructure (vertexValue_simplexVertexAt p σ i) (I (simplexVertexAt σ i))).mem a) :
    (castStructure (vertexValue_simplexVertexAt p σ j) (I (simplexVertexAt σ j))).mem
      ((pathMap (simplexValue p σ) (edgePath i j hij)).app _ a) := by
  let φ : e ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe i.down j.down hij).op
  let τ : K _⦋1⦌ := K.map φ σ
  have h₁ : K.δ 1 τ = simplexVertexAt σ i := by
    refine (Functor.map_comp_apply K φ (SimplexCategory.δ 1).op σ).symm.trans ?_
    exact congrArg (fun ψ => K.map (Quiver.Hom.op ψ) σ)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl)))
  have h₀ : K.δ 0 τ = simplexVertexAt σ j := by
    refine (Functor.map_comp_apply K φ (SimplexCategory.δ 0).op σ).symm.trans ?_
    exact congrArg (fun ψ => K.map (Quiver.Hom.op ψ) σ)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl)))
  have hv : vertexValue p (K.δ 1 τ) = (simplexValue p σ).obj ⟨i⟩ :=
    (congrArg (vertexValue p) h₁).trans (vertexValue_simplexVertexAt p σ i)
  let z : (vertexValue p (K.δ 1 τ)).carrier _⦋1⦌ := CatObj.castPt hv.symm a
  let z' := CatObj.castPt (vertexValue_simplexVertexAt p σ i).symm a
  have hz : (⟨_, z⟩ : Σ Z : CatObj.{u}, Z.carrier _⦋1⦌) = ⟨_, a⟩ := CatObj.mk_castPt _ _
  have hz' : (⟨_, z'⟩ : Σ Z : CatObj.{u}, Z.carrier _⦋1⦌) = ⟨_, a⟩ := CatObj.mk_castPt _ _
  have key := hI τ z ((mem_vertexStructure I h₁ (hz.trans hz'.symm)).2
    ((mem_castStructure (vertexValue_simplexVertexAt p σ i) _ hz'.symm).1 ha))
  have hpush : Chains.push (idxMap φ) (Chains.edge edgeStartIdx edgeEndIdx (Fin.zero_le _)
      (op ⦋1⦌)) = Chains.edge i j hij (op ⦋1⦌) := Chains.ext fun _ => Set.image_pair _ _ _
  have hk := ((sigma_functor_app p τ z).trans (CatObj.act_congr
    (simplexValue_sigma_push (p := p) φ σ _) ((CatObj.mk_castPt _ z).trans hz))).trans
      (congrArg (fun c : (Chains i j).obj (op ⦋1⦌) => (⟨(simplexValue p σ).obj ⟨j⟩,
        CatObj.act (((simplexValue p σ).map ⟨i⟩ ⟨j⟩).app _ c) a⟩ :
          Σ Z : CatObj.{u}, Z.carrier _⦋1⦌)) hpush)
  rw [pathMap_app]
  let w : ((simplexValue p σ).obj ⟨j⟩).carrier _⦋1⦌ :=
    CatObj.act (((simplexValue p σ).map ⟨i⟩ ⟨j⟩).app _ (Chains.edge i j hij _)) a
  let b := CatObj.castPt (vertexValue_simplexVertexAt p σ j).symm w
  have hb : (⟨_, b⟩ : Σ Z : CatObj.{u}, Z.carrier _⦋1⦌) = ⟨_, w⟩ := CatObj.mk_castPt _ _
  exact (mem_castStructure (vertexValue_simplexVertexAt p σ j) _ hb.symm).2
    ((mem_vertexStructure I h₀ (hk.trans hb.symm)).1 key)

variable {p} in
/-- **A diagram of infinity-categories with pair structures on its values is a diagram of pairs** if
the functors of its edges preserve these structures. -/
theorem exists_pairDiagram (I : ∀ s : K _⦋0⦌, PairStructure (vertexValue p s).carrier)
    (hI : ∀ (τ : K _⦋1⦌) (a : (vertexValue p (K.δ 1 τ)).carrier _⦋1⦌), (I (K.δ 1 τ)).mem a →
      (I (K.δ 0 τ)).mem ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
        (x₀ := ULift.up (K.δ 1 τ)) (x₁ := ULift.up (K.δ 0 τ)) (ULift.up τ) rfl rfl).map p)).hom.app
          _ a)) :
    ∃ F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ PairInfty.{u}, F ≫ PairInfty.forget = p ∧
      ∀ s, HEq (PairInfty.obj (F.app _ ⟨s⟩)).ingressive (I s) := by
  let J {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : SimplicialThickening (Idx.{u} e)) :
      PairStructure ((simplexValue p σ).obj j).carrier :=
    castStructure (vertexValue_simplexVertexAt p σ j.as) (I (simplexVertexAt σ j.as))
  have hJ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : SimplicialThickening (Idx.{u} e)) :
      HEq (J σ j) (I (simplexVertexAt σ j.as)) := castStructure_heq _ _
  refine ⟨{ app := fun e => ↾fun x => pairSimplex (simplexValue p x.down) (J x.down)
              (mem_pathMap (mem_pathMap_edgePath I hI x.down))
            naturality := fun e e' φ => ConcreteCategory.hom_ext _ _ fun x => ?_ }, rfl,
    fun s => ?_⟩
  · have hc : ∀ (i j : SimplicialThickening (Idx.{u} e')) (w : i ⟶ j) a,
        (J x.down ⟨idxMap φ i.as⟩).mem a → (J x.down ⟨idxMap φ j.as⟩).mem
          ((pathMap ((SimplicialThickening.functor (idxMap φ)).comp SSet
            (simplexValue p x.down)) w).app _ a) := fun i j w a ha => by
      rw [pathMap, underlying_comp_map]
      exact mem_pathMap (mem_pathMap_edgePath I hI x.down) _ _ _ a ha
    refine pairSimplex_congr (simplexValue_map p φ x.down) (fun j => (hJ _ j).trans ?_)
      (mem_pathMap (mem_pathMap_edgePath I hI _)) hc
    refine HEq.trans (congr_arg_heq I ?_) (hJ x.down ⟨idxMap φ j.as⟩).symm
    refine
      (Functor.map_comp_apply K φ (SimplexCategory.const _ _ j.as.down).op x.down).symm.trans ?_
    exact congrArg (fun ψ => K.map (Quiver.Hom.op ψ) x.down)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => rfl)))
  · refine (hJ s ⟨⟨0⟩⟩).trans (congr_arg_heq I ?_)
    refine Eq.trans ?_ (Functor.map_id_apply K _ s)
    exact congrArg (fun ψ => K.map (Quiver.Hom.op ψ) s) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

end ComplementaryLemmas
