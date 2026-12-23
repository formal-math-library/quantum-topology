import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.SSet.RealizationComponents
import Canon.Lemmas.SSet.RealizationVertex
import Canon.Lemmas.Topology.TopCatCoend
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HomotopyColimitSanity

/-- Graph(∅) has exactly one object (degenerate case). -/
theorem graphOn_empty_subsingleton : Subsingleton (GraphOn.{0, u} PEmpty) :=
  ⟨fun _ _ ↦ funext fun p ↦ p.1.elim⟩

/-- A graph on `Bool` with an edge `false → true` has no morphism to a graph whose only edge
is `true → false`: morphisms of Graph(S) are the identity on vertices. -/
theorem graphOn_no_vertex_relabelling :
    IsEmpty ((fun p : Bool × Bool ↦ if p = (false, true) then PUnit else PEmpty) ⟶
      (fun p : Bool × Bool ↦ if p = (true, false) then PUnit else PEmpty : GraphOn.{0, 0} Bool)) :=
  ⟨fun f ↦ by
    have := f (false, true)
    simp only [ite_true, Prod.mk.injEq, Bool.false_eq_true, false_and, ite_false] at this
    exact (this PUnit.unit).elim⟩

/-- In Cat(Bool) there is no morphism from `false ≤ true` to the opposite order: morphisms of
Cat(S) are the identity on objects. -/
theorem categoryOn_identity_on_objects :
    IsEmpty (CategoryOn.mk (Preorder.smallCategory Bool) ⟶
      CategoryOn.mk (@Preorder.smallCategory Bool (inferInstance : Preorder (OrderDual Bool)))) :=
  ⟨fun F ↦ by
    have h := (show ULift (PLift (@LE.le (OrderDual Bool) _ false true)) from
      F.map (s := false) (t := true)
        (show ULift (PLift (false ≤ true)) from ⟨⟨by decide⟩⟩)).down.down
    exact absurd h (by decide)⟩

/-- Morphisms of Cat(S) into a thin category are unique. -/
theorem categoryOn_hom_thin_subsingleton (C : CategoryOn.{0} Bool) :
    Subsingleton (C ⟶ CategoryOn.mk (Preorder.smallCategory Bool)) :=
  ⟨fun F G ↦ by
    apply CategoryOn.Hom.ext
    funext s t f
    exact Subsingleton.elim (α := ULift (PLift (s ≤ t))) _ _⟩

/-- The identity of a simplicial set is a weak equivalence. -/
theorem isWeakEquivalence_id (X : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 X) := by
  intro K _
  refine ⟨fun g ↦ ⟨g, ?_⟩, fun h h' hh ↦ ?_⟩
  · rw [Category.id_comp]; exact .refl _
  · simpa only [Category.id_comp] using hh

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex: a horn has a vertex, so it has no map to `∅`. -/
instance : SSet.KanComplex emptySSet.{u} :=
  SSet.KanComplex.iff.2 fun n i f _ ↦
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))).elim

/-- `∅ → Δ[0]` is not a weak equivalence: testing against the Kan complex `K = ∅`, the class of
`𝟙 : ∅ → ∅` would have to come from a map `Δ[0] → ∅`, and there is none. So
`SSet.IsWeakEquivalence` is not the trivial predicate. -/
theorem not_isWeakEquivalence_empty_to_point (f : emptySSet.{u} ⟶ Δ[0]) :
    ¬ SSet.IsWeakEquivalence f := fun h ↦ by
  obtain ⟨g, -⟩ := (h emptySSet).1 (𝟙 _)
  exact (g.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).elim

/-- The horizontal faces of `ch X` are identities. -/
theorem horizontallyConstant_δ (X : SSet.{u}) (n : ℕ) (i : Fin (n + 2)) :
    (SSet.horizontallyConstant X).δ i = 𝟙 X :=
  rfl

/-- The diagonal of `ch X` is `X`. -/
theorem diagonal_horizontallyConstant (X : SSet.{u}) :
    SSet.diagonal (SSet.horizontallyConstant X) = X :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    simp only [SSet.diagonal, SSet.horizontallyConstant]
    simp only [Functor.comp_obj, Functor.diag_obj, Functor.uncurry_obj_obj,
      Functor.const_obj_obj, Functor.comp_map, Functor.diag_map, Functor.uncurry_obj_map,
      Functor.const_obj_map, NatTrans.id_app, Category.id_comp, eqToHom_naturality, eqToHom_refl]
    exact (Category.id_comp _).symm)

/-- The integrand `(ch X)_n ⊗ Δ[m]` of `|ch X|_h`. -/
abbrev chIntegrand (X : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ SSet.{u} :=
  SSet.horizontallyConstant X ⋙ curriedTensor SSet.{u} ⋙
    (Functor.whiskeringLeft SimplexCategory SSet.{u} SSet.{u}).obj SSet.stdSimplex

/-- `|ch X|_h ≅ X`: the projections `X × Δ[n] → X` induce the map out of the coend, and
`X ≅ X × Δ[0]` followed by the summand at `[0]` is its inverse. -/
noncomputable def realizationHHorizontallyConstantIso (X : SSet.{u}) :
    SSet.realizationH (SSet.horizontallyConstant X) ≅ X where
  hom := coend.desc (F := chIntegrand X) (fun n ↦ fst X Δ[n.len]) (fun _ _ _ ↦ by
    dsimp only [chIntegrand, Functor.comp_map, Functor.comp_obj]
    erw [whiskerLeft_fst]
    exact (whiskerRight_fst (X.horizontallyConstant.map _) _).trans (Category.comp_id _))
  inv := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫ coend.ι (chIntegrand X) ⦋0⦌
  hom_inv_id := coend.hom_ext fun n ↦ by
    have h := coend.condition (F := chIntegrand X) (SimplexCategory.const n ⦋0⦌ 0)
    have e : fst X Δ[n.len] ≫ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) =
        X ◁ SSet.stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) :=
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [SimplexCategory.mk_len, comp_lift, Category.comp_id, IsTerminal.comp_from,
          lift_fst, Fin.isValue, whiskerLeft_fst])
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact ((coend.ι_desc_assoc (F := chIntegrand X) _ _ _ _).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans
        (h.symm.trans (Category.id_comp _)))).trans (Category.comp_id _).symm
  inv_hom_id := (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (coend.ι_desc (F := chIntegrand X) _ _ _)).trans (lift_fst _ _))

/-- The horizontal realization of `ch X` is `X`. -/
theorem realizationH_horizontallyConstant (X : SSet.{u}) :
    Nonempty (SSet.realizationH (SSet.horizontallyConstant X) ≅ X) :=
  ⟨realizationHHorizontallyConstantIso X⟩

/-- The horizontal realization of the empty bisimplicial set has at most one map to any
simplicial set (it is initial). -/
theorem realizationH_empty_subsingleton (Y : SSet.{u}) :
    Subsingleton (SSet.realizationH ((Functor.const _).obj
      ((Functor.const _).obj PEmpty.{u + 1})) ⟶ Y) :=
  ⟨fun f g ↦ coend.hom_ext fun j ↦ by
    ext k x
    exact x.1.elim⟩

/-- The last vertex map sends the vertex `id : [1] → [1]` of `B(Δ↓[1])` to the vertex `1`. -/
theorem lastVertexMap_id_vertex :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋1⦌))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op (Under.mk (𝟙 (op ⦋1⦌)))))) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext i; fin_cases i; rfl

/-- The last vertex map sends the vertex `δ¹ : [0] → [1]` (image `{0}`) to the vertex `0`. -/
theorem lastVertexMap_δ_vertex :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋1⦌))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op (Under.mk (SimplexCategory.δ (1 : Fin 2)).op)))) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext i; fin_cases i; rfl

/-- On the summand `X_n × |B(Δ↓[n])|` of `hocolim X`, the Bousfield–Kan map is `X_n` times the
realized last vertex map `|B(Δ↓[n])| → |Δ[n]| ≅ Δⁿ`, followed by the summand `X_n × Δⁿ` of `|X|`. -/
theorem ι_bousfieldKanMap (X : SimplicialObject TopCat.{u}) (j : SimplexCategoryᵒᵖ) :
    coend.ι _ j ≫ TopCat.bousfieldKanMap X =
      X.obj j ◁ (SSet.toTop.map (SSet.uliftFunctor.map (SSet.lastVertexMap.app (op j))) ≫
        TopCat.stdSimplexToTop.app j.unop) ≫
        coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) j.unop := by
  rw [TopCat.bousfieldKanMap]
  erw [coend.ι_map_assoc, coend.ι_desc]
  exact (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm

/-- The Bousfield–Kan map is `coendTensorToRealization` at Dugger's data: the weight
`[n] ↦ |B(Δ↓[n])|` of `hocolim` and the realized last vertex map followed by `Δ[n] ≅ Δⁿ`. -/
theorem bousfieldKanMap_eq_coendTensorToRealization (X : SimplicialObject TopCat.{u}) :
    TopCat.bousfieldKanMap X =
      TopCat.coendTensorToRealization
        ((Under.mapFunctor SimplexCategoryᵒᵖ ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
          (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop))
        (Functor.whiskerRight SSet.lastVertexMap (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop) ≫
          Functor.whiskerLeft (unopUnop SimplexCategory) TopCat.stdSimplexToTop) X := by
  refine coend.hom_ext fun j ↦ ?_
  rw [ι_bousfieldKanMap]
  erw [coend.ι_desc]
  rfl

/-- The map `W ⊗_{Δᵒᵖ} X ⟶ |X|` induced by `φ : W ⟶ Δ^•` is natural in the simplicial space
`X`: for `g : X ⟶ Y`, `(g ⊗ W) ≫ φ_Y = φ_X ≫ |g|`. -/
theorem coendTensorToRealization_naturality (W : SimplexCategoryᵒᵖᵒᵖ ⥤ TopCat.{u})
    (φ : W ⟶ unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u})
    {X Y : SimplicialObject TopCat.{u}} (g : X ⟶ Y) :
    coend.map (Functor.whiskerLeft W (Functor.whiskerLeft (curriedTensor TopCat.{u}).flip
        ((Functor.whiskeringLeft _ _ _).map g))) ≫ TopCat.coendTensorToRealization W φ Y =
      TopCat.coendTensorToRealization W φ X ≫ SimplicialObject.geometricRealization.map g := by
  refine coend.hom_ext fun j ↦ ?_
  erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc, Category.assoc]
  change _ = _ ≫ _ ≫ coend.map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g)
  erw [coend.ι_map]
  exact (whisker_exchange_assoc _ _ _).symm

/-- Proposition 20.3's naturality: the Bousfield–Kan map `hocolim X → |X|` is natural in the
simplicial space `X`. -/
theorem bousfieldKanMap_naturality {X Y : SimplicialObject TopCat.{u}} (g : X ⟶ Y) :
    coend.map (Functor.whiskerLeft ((Under.mapFunctor SimplexCategoryᵒᵖ ⋙ Cat.opFunctor ⋙
        nerveFunctor) ⋙ (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop))
        (Functor.whiskerLeft (curriedTensor TopCat.{u}).flip
          ((Functor.whiskeringLeft _ _ _).map g))) ≫ TopCat.bousfieldKanMap Y =
      TopCat.bousfieldKanMap X ≫ SimplicialObject.geometricRealization.map g := by
  rw [bousfieldKanMap_eq_coendTensorToRealization, bousfieldKanMap_eq_coendTensorToRealization]
  exact coendTensorToRealization_naturality _ _ g

/-- `I((2), (3))` has `3 · 2 = 6` elements. -/
theorem finInj_card_hom_two_three :
    Nat.card ((⟨2, by norm_num⟩ : FinInj) ⟶ ⟨3, by norm_num⟩) = 6 := by
  change Nat.card (Fin 2 ↪ Fin 3) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rfl

/-- The endomorphisms of `(3)` in `I` are the `3! = 6` permutations. -/
theorem finInj_card_end_three :
    Nat.card ((⟨3, by norm_num⟩ : FinInj) ⟶ ⟨3, by norm_num⟩) = 6 := by
  change Nat.card (Fin 3 ↪ Fin 3) = 6
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rfl

/-- There is no morphism `(3) → (2)` in `I`. -/
theorem finInj_isEmpty_hom_three_two :
    IsEmpty ((⟨3, by norm_num⟩ : FinInj) ⟶ ⟨2, by norm_num⟩) :=
  ⟨fun f ↦ by
    have := Fintype.card_le_of_embedding (show Fin 3 ↪ Fin 2 from f)
    simp only [Fintype.card_fin, Nat.reduceLeDiff] at this⟩

/-- The pointed space `(ℝ, 5)`. -/
noncomputable def realsAtFive : PointedTopCat.{0} := PointedTopCat.of ℝ 5

/-- The injection `(1) → (2)` with image `{2}`. -/
def secondSlot : (⟨1, by norm_num⟩ : FinInj) ⟶ ⟨2, by norm_num⟩ :=
  (show Fin 1 ↪ Fin 2 from ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩)

/-- For `X = (ℝ, 5)` and `σ : (1) → (2)` hitting `2`, `σ*(2) = (5, 2)`: the basepoint fills the
missed coordinate. -/
theorem powerDiagram_secondSlot :
    (realsAtFive.powerDiagram.map secondSlot) ![(2 : ℝ)] = ![(5 : ℝ), 2] := by
  funext i
  fin_cases i
  · change Function.extend (fun _ : Fin 1 ↦ (1 : Fin 2)) ![(2 : ℝ)] (fun _ ↦ (5 : ℝ)) 0 = 5
    rw [Function.extend_apply']
    rintro ⟨j, hj⟩
    exact absurd hj (by decide)
  · change Function.extend (fun _ : Fin 1 ↦ (1 : Fin 2)) ![(2 : ℝ)] (fun _ ↦ (5 : ℝ))
      ((fun _ : Fin 1 ↦ (1 : Fin 2)) 0) = 2
    exact (show Function.Injective (fun _ : Fin 1 ↦ (1 : Fin 2)) from
      fun _ _ _ ↦ Subsingleton.elim _ _).extend_apply ![(2 : ℝ)] (fun _ ↦ (5 : ℝ)) 0

/-- An automorphism `e` of `(n)` acts on `Xⁿ` by permuting coordinates, `x ↦ x ∘ e⁻¹`. -/
theorem powerDiagram_perm (X : PointedTopCat.{u}) (a : FinInj) (e : Fin a.n ≃ Fin a.n)
    (x : Fin a.n → X.right) :
    (X.powerDiagram.map (show a ⟶ a from e.toEmbedding)) x = x ∘ e.symm := by
  funext j
  change Function.extend e x (fun _ ↦ X.pt) j = x (e.symm j)
  conv_lhs => rw [← e.apply_symm_apply j]
  exact e.injective.extend_apply x _ _

/-- The object `(1)` of `I`. -/
def finInjOne : FinInj := ⟨1, Nat.one_pos⟩

/-- `SPʰ(X)` is nonempty: the summand `X¹ × |N(((1)↓I)ᵒᵖ)|` contains the point (basepoint, vertex
`id : (1) → (1)`). -/
theorem homotopicalSymmetricProduct_nonempty (X : PointedTopCat.{u}) :
    Nonempty X.homotopicalSymmetricProduct := by
  obtain ⟨p⟩ : Nonempty (SimplexCategory.toTop.{u}.obj ⦋0⦌) := inferInstance
  let v : (SSet.uliftFunctor.{u, 0}.obj
      (nerve (Under finInjOne)ᵒᵖ)) _⦋0⦌ := ⟨ComposableArrows.mk₀ (op (Under.mk (𝟙 finInjOne)))⟩
  have key {J : Type} [SmallCategory J] (F : Jᵒᵖ ⥤ J ⥤ TopCat.{u}) [HasCoend F] (j : J)
      (h : Nonempty ((F.obj (op j)).obj j)) : Nonempty ((coend F : TopCat.{u}) : Type u) :=
    h.map (coend.ι F j)
  refine key _ finInjOne ⟨((fun _ ↦ X.pt : Fin 1 → X.right), ?_)⟩
  exact SSet.toTop.map (SSet.yonedaEquiv.symm v) (SSet.toTopSimplex.inv.app ⦋0⦌ p)

/-- The weight `(n) ↦ |N(((n)↓I)ᵒᵖ)|` of `SPʰ`. -/
noncomputable abbrev finInjWeight : FinInjᵒᵖ ⥤ TopCat.{u} :=
  (Under.mapFunctor FinInj ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
    (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop)

/-- The integrand `X* ⊗ |N((-↓I)ᵒᵖ)|` whose coend is `SPʰ(X)`. -/
noncomputable abbrev spIntegrand (X : PointedTopCat.{u}) : FinInjᵒᵖ ⥤ FinInj ⥤ TopCat.{u} :=
  finInjWeight ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft _ _ _).obj X.powerDiagram

/-- For any pointed `X`, `σ*` along `secondSlot : (1) → (2)` sends `(x)` to `(basepoint, x)`. -/
theorem powerDiagram_secondSlot_const (X : PointedTopCat.{u}) (x : X.right) :
    X.powerDiagram.map secondSlot (fun _ ↦ x) = ![X.pt, x] := by
  funext i
  fin_cases i
  · change Function.extend (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ ↦ x) (fun _ ↦ X.pt) 0 = X.pt
    rw [Function.extend_apply']
    rintro ⟨j, hj⟩
    exact absurd hj (by decide)
  · change Function.extend (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ ↦ x) (fun _ ↦ X.pt)
      ((fun _ : Fin 1 ↦ (1 : Fin 2)) 0) = x
    exact (show Function.Injective (fun _ : Fin 1 ↦ (1 : Fin 2)) from
      fun _ _ _ ↦ Subsingleton.elim _ _).extend_apply (fun _ ↦ x) (fun _ ↦ X.pt) 0

/-- In `SPʰ(X)`, along `σ = secondSlot : (1) → (2)`, the point `((x), σ^*w)` of the
`(1)`-summand is identified with `((basepoint, x), w)` of the `(2)`-summand: the coend glues
`X¹` into `X²` by inserting the basepoint in the coordinate `σ` misses. -/
theorem homotopicalSymmetricProduct_ι_secondSlot (X : PointedTopCat.{u}) (x : X.right)
    (w : finInjWeight.{u}.obj (op ⟨2, by norm_num⟩)) :
    (coend.ι (spIntegrand X) finInjOne (fun _ ↦ x, finInjWeight.map secondSlot.op w) :
      X.homotopicalSymmetricProduct) =
      coend.ι (spIntegrand X) ⟨2, by norm_num⟩ (![X.pt, x], w) := by
  have h := ConcreteCategory.congr_hom (coend.condition (F := spIntegrand X) secondSlot)
    ((fun _ ↦ x, w) : ((spIntegrand X).obj (op ⟨2, by norm_num⟩)).obj finInjOne)
  refine h.trans ?_
  rw [← powerDiagram_secondSlot_const]
  rfl

end HomotopyColimitSanity

universe uDK

namespace HomotopyColimitBasicModels

open TypeCat

namespace FreeCat

variable {S : Type uDK}

/-- The vertices of a graph `G` with object set `S`: the set `S` itself, carrying the quiver
`s ⟶ t := G(s, t)`. -/
def Vert (_ : GraphOn.{uDK} S) : Type uDK := S

/-- The quiver of a graph with object set `S`: arrows `s ⟶ t` are the elements of `G(s, t)`. -/
scoped instance (G : GraphOn.{uDK} S) : Quiver.{uDK} (Vert G) := ⟨fun s t ↦ G (s, t)⟩

/-- The free category `F G` on a graph `G` with object set `S`, an object of `Cat(S)`: morphisms
`s ⟶ t` are the paths from `s` to `t` in `G`, composed by concatenation. -/
def free (G : GraphOn.{uDK} S) : CategoryOn.{uDK} S :=
  ⟨(inferInstance : Category.{uDK} (Paths (Vert G)))⟩

/-- The underlying graph `U C` of `C : Cat(S)`: `(U C)(s, t) = C(s, t)`. -/
def forget (C : CategoryOn.{uDK} S) : GraphOn.{uDK} S :=
  fun p ↦ @Quiver.Hom C.Obj _ p.1 p.2

/-- Composition of a path of morphisms of `C`, a path in the underlying graph `U C`. -/
def compose (C : CategoryOn.{uDK} S) {s t : S}
    (p : @Quiver.Path (Vert (forget C)) _ s t) : @Quiver.Hom C.Obj _ s t :=
  Quiver.Path.rec (motive := fun t _ ↦ @Quiver.Hom C.Obj _ s t) (𝟙 (show C.Obj from s))
    (fun {_ _} _ e ih ↦ ih ≫ (e : @Quiver.Hom C.Obj _ _ _)) p

/-- Composing a concatenation of paths is composing the two composites. -/
theorem compose_comp (C : CategoryOn.{uDK} S) {s t r : S}
    (p : @Quiver.Path (Vert (forget C)) _ s t) (q : @Quiver.Path (Vert (forget C)) _ t r) :
    compose C (p.comp q) = compose C p ≫ compose C q := by
  induction q
  case nil => exact (Category.comp_id _).symm
  case cons q e ih =>
    change compose C (p.comp q) ≫ _ = compose C p ≫ (compose C q ≫ _)
    rw [ih]
    exact Category.assoc (obj := C.Obj) _ _ _

/-- The counit `ε_C : F U C ⟶ C` of the free/forgetful adjunction on graphs, composing paths; in
the unreduced free resolution `(F̃Ũ)^{•+1} C → C` (identities freed too) it is the augmentation in
degree `0`. -/
def counit (C : CategoryOn.{uDK} S) : CategoryOn.Hom (free (forget C)) C where
  map p := compose C p
  map_id _ := rfl
  map_comp f g := compose_comp C f g

/-- The prefunctor `G ⟶ U C` of quivers on `S` given by a graph map `φ : G ⟶ U C`. -/
def liftPre {G : GraphOn.{uDK} S} {C : CategoryOn.{uDK} S} (φ : G ⟶ forget C) :
    @Prefunctor (Vert G) _ (Vert (forget C)) _ where
  obj := id
  map {s t} e := (φ (s, t) e : forget C (s, t))

/-- The functor `F G ⟶ C` extending a graph map `φ : G ⟶ U C`: compose the images of the
edges of a path. -/
def lift {G : GraphOn.{uDK} S} {C : CategoryOn.{uDK} S} (φ : G ⟶ forget C) :
    CategoryOn.Hom (free G) C where
  map p := compose C ((liftPre φ).mapPath p)
  map_id _ := rfl
  map_comp f g :=
    (congrArg (compose C) ((liftPre φ).mapPath_comp f g)).trans (compose_comp C _ _)

end FreeCat

open scoped FreeCat

/-- The poset `0 < 1 < 2` as an object of `Cat(Fin 3)`. -/
def fin3Cat : CategoryOn.{0} (Fin 3) :=
  CategoryOn.mk (Preorder.smallCategory (Fin 3))

/-- The augmentation `ε_I : F̃ Ũ I ⟶ I` in degree `0` of the unreduced free resolution (identities
are free generators too) of the poset `I = (0 < 1 < 2)`, a morphism of `Cat(Fin 3)` from the free
category on the underlying
graph of `I` to `I`: it composes paths of morphisms of `I`.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered.
Witness: uncited. -/
def dwyerKanCounit : CategoryOn.Hom (FreeCat.free (FreeCat.forget fin3Cat)) fin3Cat :=
  FreeCat.counit fin3Cat

/-- The edge `0 ⟶ 1` of the underlying graph of `I = (0 < 1 < 2)`. -/
def e01 : FreeCat.forget fin3Cat (0, 1) := ⟨⟨by decide⟩⟩

/-- The edge `1 ⟶ 2` of the underlying graph of `I = (0 < 1 < 2)`. -/
def e12 : FreeCat.forget fin3Cat (1, 2) := ⟨⟨by decide⟩⟩

/-- The edge `0 ⟶ 2` of the underlying graph of `I = (0 < 1 < 2)`. -/
def e02 : FreeCat.forget fin3Cat (0, 2) := ⟨⟨by decide⟩⟩

/-- The free/forgetful adjunction `F̃ ⊣ Ũ` between `Cat(S)` and `Graph(S)` (Dugger, §16.7) at
the witness: the counit `ε_I` sends each generator `toPath f` to `f`, and (the universal property
of the unit, i.e. freeness of `F G`) for every graph `G` and graph map `φ : G ⟶ U I` there is
exactly one morphism `F G ⟶ I` of `Cat(Fin 3)` sending each generator `toPath e` to `φ e`. Since
`I` is thin, the uniqueness holds automatically here; `loopCounit_first` states the universal
property of the counit at a free target that is not thin. -/
theorem dwyerKanCounit_first :
    (∀ (s t : Fin 3) (f : FreeCat.forget fin3Cat (s, t)),
      dwyerKanCounit.map (s := s) (t := t)
        (Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget fin3Cat)) f) = f) ∧
    ∀ (G : GraphOn.{0} (Fin 3)) (φ : G ⟶ FreeCat.forget fin3Cat),
      ∃! Φ : CategoryOn.Hom (FreeCat.free G) fin3Cat, ∀ (s t : Fin 3) (e : G (s, t)),
        Φ.map (s := s) (t := t) (Quiver.Hom.toPath (V := FreeCat.Vert G) e) = φ (s, t) e := by
  refine ⟨fun s t f ↦ Category.id_comp (obj := fin3Cat.Obj) f, fun G φ ↦
    ⟨FreeCat.lift φ, fun s t e ↦ Category.id_comp (obj := fin3Cat.Obj) _, fun Φ hΦ ↦ ?_⟩⟩
  apply CategoryOn.Hom.ext
  funext s t p
  exact Subsingleton.elim (α := ULift (PLift (s ≤ t))) _ _

/-- The vertex `i` of the underlying graph of `I`. -/
def w (i : Fin 3) : FreeCat.Vert (FreeCat.forget fin3Cat) := i

/-- The object `i` of `I`. -/
def o (i : Fin 3) : fin3Cat.Obj := i

/-- The object `i` of the free category `F U I` on the underlying graph of `I`. -/
def v (i : Fin 3) : (FreeCat.free (FreeCat.forget fin3Cat)).Obj := i

/-- The path `(0 → 1 → 2)` of length `2` in `F U I`. -/
def path012 : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (v 0) (v 2) :=
  (Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget fin3Cat)) (a := w 0) (b := w 1) e01).cons
    (show w 1 ⟶ w 2 from e12)

/-- The path `(0 → 2)` of length `1` in `F U I`. -/
def path02 : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (v 0) (v 2) :=
  Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget fin3Cat)) (a := w 0) (b := w 2) e02

/-- Separation: `ε_I` is not injective on `(0, 2)`. The paths `(0 → 1 → 2)` (length `2`) and
`(0 → 2)` (length `1`) of `F U I` are distinct but have the same composite, so `ε_I` is not an
isomorphism of `Cat(Fin 3)`. -/
theorem dwyerKanCounit_sep_not_injective :
    path012 ≠ path02 ∧ dwyerKanCounit.map path012 = dwyerKanCounit.map path02 :=
  ⟨fun h ↦ absurd
    (congrArg (Quiver.Path.length (V := FreeCat.Vert (FreeCat.forget fin3Cat))) h : 2 = 1)
    (by decide), Subsingleton.elim (α := ULift (PLift ((0 : Fin 3) ≤ 2))) _ _⟩

/-- The loop at `0` of `F U I` made of `n` copies of the identity edge `𝟙 0` of `I`. -/
def idLoop (n : ℕ) : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (v 0) (v 0) :=
  Nat.rec (motive := fun _ ↦ @Quiver.Path (FreeCat.Vert (FreeCat.forget fin3Cat)) _ (w 0) (w 0))
    Quiver.Path.nil (fun _ p ↦ p.cons (show w 0 ⟶ w 0 from ⟨⟨le_rfl⟩⟩)) n

/-- The loop `idLoop n` has length `n`. -/
theorem idLoop_length (n : ℕ) :
    Quiver.Path.length (V := FreeCat.Vert (FreeCat.forget fin3Cat)) (idLoop n) = n := by
  induction n
  case zero => rfl
  case succ n ih => exact congrArg (· + 1) ih

/-- Separation: the source `F U I` of `ε_I` has infinitely many endomorphisms of `0` (the
identity of `I` is a free generator), while `I(0, 0)` is a point. -/
theorem dwyerKanCounit_sep_infinite :
    Infinite (@Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ (v 0) (v 0)) ∧
      Subsingleton (@Quiver.Hom fin3Cat.Obj _ (o 0) (o 0)) :=
  ⟨Infinite.of_injective idLoop fun m n h ↦ by
    rw [← idLoop_length m, ← idLoop_length n, h],
    inferInstanceAs (Subsingleton (ULift (PLift ((0 : Fin 3) ≤ 0))))⟩

end HomotopyColimitBasicModels

namespace HomotopyColimitBasicModels

open scoped FreeCat
open TypeCat

/-- The graph `G` on `Fin 2` with one loop `ℓ : 0 → 0`, one edge `e : 0 → 1` and no other
edges: `G(0, t)` is a point and `G(1, t)` is empty. -/
def loopEdge : GraphOn.{0} (Fin 2) := fun p ↦ if p.1 = 0 then PUnit else PEmpty

/-- The free category `F̃ G` on the graph `G = loopEdge`, an object of `Cat(Fin 2)`: its
morphisms `s ⟶ t` are the paths of edges of `G` from `s` to `t`, composed by concatenation.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered, printed page 73, pdf page 73.
The graph `loopEdge` is ours: the source describes the construction `F̃ (G)` for a general
graph, not this particular one. -/
def loopFreeCat : CategoryOn.{0} (Fin 2) :=
  FreeCat.free loopEdge

/-- The vertex `i` of the graph `loopEdge`. -/
def loopVert (i : Fin 2) : FreeCat.Vert loopEdge := i

/-- The object `i` of the free category `F̃ G`. -/
def loopObj (i : Fin 2) : loopFreeCat.Obj := i

/-- The generator `ℓ : 0 ⟶ 0` of `F̃ G`, the one-edge path along the loop. -/
def loopGen : @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0) :=
  Quiver.Hom.toPath (V := FreeCat.Vert loopEdge) (a := loopVert 0) (b := loopVert 0)
    (show loopVert 0 ⟶ loopVert 0 from PUnit.unit)

/-- The generator `e : 0 ⟶ 1` of `F̃ G`, the one-edge path along the edge. -/
def edgeGen : @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 1) :=
  Quiver.Hom.toPath (V := FreeCat.Vert loopEdge) (a := loopVert 0) (b := loopVert 1)
    (show loopVert 0 ⟶ loopVert 1 from PUnit.unit)

/-- The `n`-th power `ℓⁿ : 0 ⟶ 0` of the loop in `F̃ G`. -/
def loopPow (n : ℕ) : @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0) :=
  Nat.rec (motive := fun _ ↦ @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0)) (𝟙 (loopObj 0))
    (fun _ p ↦ p ≫ loopGen) n

/-- The number of edges of a morphism `0 ⟶ 0` of `F̃ G`. -/
def loopLength (p : @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0)) : ℕ :=
  Quiver.Path.length (V := FreeCat.Vert loopEdge) p

/-- Identification: `ℓⁿ` is the path of `n` edges. -/
theorem loopPow_length (n : ℕ) : loopLength (loopPow n) = n := by
  induction n
  case zero => rfl
  case succ n ih => exact congrArg (· + 1) ih

/-- Identification: `F̃ G` is not thin and composes in earnest. Its endomorphisms of `0` are
infinitely many (the powers `ℓⁿ` are pairwise distinct), `ℓ ≠ 𝟙`, `ℓ ≫ ℓ ≠ ℓ`, and
`ℓ ≫ e ≠ e`. -/
theorem loopFreeCat_ident :
    Infinite (@Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0)) ∧ loopGen ≠ 𝟙 (loopObj 0) ∧
      loopGen ≫ loopGen ≠ loopGen ∧ loopGen ≫ edgeGen ≠ edgeGen :=
  ⟨Infinite.of_injective loopPow fun m n h ↦ by
      rw [← loopPow_length m, ← loopPow_length n, h],
    fun h ↦ absurd (congrArg loopLength h : 1 = 0) (by decide),
    fun h ↦ absurd (congrArg loopLength h : 2 = 1) (by decide),
    fun h ↦ absurd (congrArg (Quiver.Path.length (V := FreeCat.Vert loopEdge)) h : 2 = 1)
      (by decide)⟩

/-- Two morphisms `F̃ G ⟶ C` of `Cat(S)` out of a free category agree if they agree on the
generators `toPath e`. -/
theorem freeCat_hom_ext {S : Type uDK} {G : GraphOn.{uDK} S} {C : CategoryOn.{uDK} S}
    (Φ Ψ : CategoryOn.Hom (FreeCat.free G) C)
    (h : ∀ (s t : S) (e : G (s, t)),
      Φ.map (s := s) (t := t) (Quiver.Hom.toPath (V := FreeCat.Vert G) e) =
        Ψ.map (Quiver.Hom.toPath (V := FreeCat.Vert G) e)) : Φ = Ψ := by
  apply CategoryOn.Hom.ext
  funext s t p
  induction p using Quiver.Path.rec with
  | nil => exact (Φ.map_id s).trans (Ψ.map_id s).symm
  | cons p e ih =>
    exact (Φ.map_comp p (Quiver.Hom.toPath (V := FreeCat.Vert G) e)).trans
      ((congrArg₂ (@CategoryStruct.comp C.Obj _ _ _ _) ih (h _ _ e)).trans
        (Ψ.map_comp p _).symm)

/-- The left adjoint `F̃` of `Ũ : Cat(S) → Graph(S)` (Dugger §16.7) as the universal property
of the free category: for every graph `G`, every `C : Cat(S)` and every graph map
`φ : G ⟶ Ũ C` there is exactly one morphism `F̃ G ⟶ C` of `Cat(S)` sending each generator
`toPath e` to `φ e`. -/
theorem freeCat_universal {S : Type uDK} (G : GraphOn.{uDK} S) (C : CategoryOn.{uDK} S)
    (φ : G ⟶ FreeCat.forget C) :
    ∃! Φ : CategoryOn.Hom (FreeCat.free G) C, ∀ (s t : S) (e : G (s, t)),
      Φ.map (s := s) (t := t) (Quiver.Hom.toPath (V := FreeCat.Vert G) e) = φ (s, t) e :=
  ⟨FreeCat.lift φ, fun _ _ _ ↦ Category.id_comp (obj := C.Obj) _, fun Φ hΦ ↦
    freeCat_hom_ext Φ (FreeCat.lift φ) fun s t e ↦
      (hΦ s t e).trans (Category.id_comp (obj := C.Obj) _).symm⟩

/-- First assertion at `F̃ G` (Dugger §16.7: `Ũ` has the left adjoint `F̃`): for every
`C : Cat(Fin 2)`, a graph map `φ : G ⟶ Ũ C` (a loop `φ(0,0)` at `0` and a morphism
`φ(0,1) : 0 ⟶ 1` of `C`) extends to exactly one morphism `F̃ G ⟶ C` of `Cat(Fin 2)` sending each
generator `toPath e` to `φ e`. The instance of `freeCat_universal` at `G`. -/
theorem loopFreeCat_first (C : CategoryOn.{0} (Fin 2)) (φ : loopEdge ⟶ FreeCat.forget C) :
    ∃! Φ : CategoryOn.Hom loopFreeCat C, ∀ (s t : Fin 2) (e : loopEdge (s, t)),
      Φ.map (s := s) (t := t) (Quiver.Hom.toPath (V := FreeCat.Vert loopEdge) e) =
        φ (s, t) e :=
  freeCat_universal loopEdge C φ

/-- Separation: the thin poset `fin3Cat` `(0 < 1 < 2)` has at most one morphism between
any two objects, while `F̃ G` has two distinct parallel morphisms `ℓ ≠ ℓ ≫ ℓ`. -/
theorem loopFreeCat_sep :
    (∀ (s t : Fin 3) (f g : @Quiver.Hom fin3Cat.Obj _ s t), f = g) ∧
      ∃ f g : @Quiver.Hom loopFreeCat.Obj _ (loopObj 0) (loopObj 0), f ≠ g :=
  ⟨fun s t _ _ ↦ Subsingleton.elim (α := ULift (PLift (s ≤ t))) _ _,
    ⟨loopGen, loopGen ≫ loopGen, fun h ↦ loopFreeCat_ident.2.2.1 h.symm⟩⟩

/-- The counit `ε : F̃ Ũ (F̃ G) ⟶ F̃ G` of `F̃ ⊣ Ũ` at the free category `F̃ G` on the loop and
the edge, a morphism of `Cat(Fin 2)`: it composes a path of morphisms of `F̃ G`. We read it as
the augmentation of the bar resolution at `I = F̃ G`.
See more: Dugger, A primer on homotopy colimits, §16.7, unnumbered, printed page 73, pdf page 73.
-/
def loopCounit : CategoryOn.Hom (FreeCat.free (FreeCat.forget loopFreeCat)) loopFreeCat :=
  FreeCat.counit loopFreeCat

/-- The generator `toPath f` of `F̃ Ũ (F̃ G)` given by a morphism `f` of `F̃ G`. -/
def counitGen {s t : Fin 2} (f : @Quiver.Hom loopFreeCat.Obj _ s t) :
    @Quiver.Hom (FreeCat.free (FreeCat.forget loopFreeCat)).Obj _ s t :=
  Quiver.Hom.toPath (V := FreeCat.Vert (FreeCat.forget loopFreeCat)) f

/-- Identification: `ε` sends each generator `toPath f` to `f`, and the two-edge path `(ℓ, ℓ)`
to the composite `ℓ ≫ ℓ`. -/
theorem loopCounit_ident :
    (∀ (s t : Fin 2) (f : @Quiver.Hom loopFreeCat.Obj _ s t), loopCounit.map (counitGen f) = f) ∧
      loopCounit.map (counitGen loopGen ≫ counitGen loopGen) = loopGen ≫ loopGen :=
  ⟨fun _ _ f ↦ Category.id_comp (obj := loopFreeCat.Obj) f,
    (loopCounit.map_comp _ _).trans (congrArg₂ (@CategoryStruct.comp loopFreeCat.Obj _ _ _ _)
      (Category.id_comp (obj := loopFreeCat.Obj) _) (Category.id_comp (obj := loopFreeCat.Obj) _))⟩

/-- First assertion at `ε` (Dugger §16.7: `Ũ` has a left adjoint `F̃`; the word counit and the
letter `ε` are ours): every morphism `Φ : F̃ H ⟶ F̃ G` of `Cat(Fin 2)` out of a free category is
`F̃ ψ ≫ ε` for exactly one graph map `ψ : H ⟶ Ũ (F̃ G)`, where `F̃ ψ` sends a generator
`toPath e` to `toPath (ψ e)`. The same statement holds for `FreeCat.counit C` at every `C`; at a
thin `C` both halves are automatic, at `F̃ G` neither is. -/
theorem loopCounit_first (H : GraphOn.{0} (Fin 2))
    (Φ : CategoryOn.Hom (FreeCat.free H) loopFreeCat) :
    ∃! ψ : H ⟶ FreeCat.forget loopFreeCat,
      @CategoryStruct.comp (CategoryOn.{0} (Fin 2)) _ _ _ _
        (FreeCat.lift (G := H) (C := FreeCat.free (FreeCat.forget loopFreeCat))
          (fun p ↦ ↾fun x ↦ counitGen (ψ p x))) loopCounit = Φ := by
  refine ⟨fun p ↦ ↾fun x ↦
      Φ.map (s := p.1) (t := p.2) (Quiver.Hom.toPath (V := FreeCat.Vert H) x),
    freeCat_hom_ext _ _ fun s t e ↦ ?_, fun ψ hψ ↦ ?_⟩
  · exact loopCounit_ident.1 s t
      (Φ.map (s := s) (t := t) (Quiver.Hom.toPath (V := FreeCat.Vert H) e))
  · funext p
    ext x
    rw [← hψ]
    exact (loopCounit_ident.1 p.1 p.2 (ψ p x)).symm

/-- Separation: the degenerate counit `ε_I` on record, whose target `I = (0 < 1 < 2)` is thin,
sends any two parallel morphisms to the same morphism; `ε` at `F̃ G` does not: it sends the
parallel generators `toPath ℓ` and `toPath (ℓ ≫ ℓ)` to `ℓ ≠ ℓ ≫ ℓ`. Moreover `ε` is not
injective: the path `(ℓ, ℓ)` and the generator `toPath (ℓ ≫ ℓ)` are distinct with one image, so
`ε` is not an isomorphism. -/
theorem loopCounit_sep :
    (∀ (s t : Fin 3) (f g : @Quiver.Hom (FreeCat.free (FreeCat.forget fin3Cat)).Obj _ s t),
      dwyerKanCounit.map f = dwyerKanCounit.map g) ∧
    loopCounit.map (counitGen loopGen) ≠ loopCounit.map (counitGen (loopGen ≫ loopGen)) ∧
    counitGen loopGen ≫ counitGen loopGen ≠ counitGen (loopGen ≫ loopGen) ∧
    loopCounit.map (counitGen loopGen ≫ counitGen loopGen) =
      loopCounit.map (counitGen (loopGen ≫ loopGen)) :=
  ⟨fun s t _ _ ↦ Subsingleton.elim (α := ULift (PLift (s ≤ t))) _ _, fun h ↦
    loopFreeCat_ident.2.2.1 ((loopCounit_ident.1 _ _ _).symm.trans
      (h.trans (loopCounit_ident.1 _ _ _))).symm,
    fun h ↦ absurd
      (congrArg (Quiver.Path.length (V := FreeCat.Vert (FreeCat.forget loopFreeCat))) h : 2 = 1)
      (by decide),
    loopCounit_ident.2.trans (loopCounit_ident.1 _ _ _).symm⟩

/-- The object `(2) = {1, 2}` of the category `I` of finite sets and injections.
See more: Dugger, A primer on homotopy colimits, §21.12, unnumbered, printed page 100,
pdf page 100. -/
def finInjTwo : FinInj := ⟨2, two_pos⟩

/-- The object `(3) = {1, 2, 3}` of `I`. -/
def finInjThree : FinInj := ⟨3, three_pos⟩

/-- The transposition of `(2)`, an automorphism in `I` (its own inverse, `finInjTwo_first`). -/
def finInjSwap : finInjTwo ⟶ finInjTwo :=
  (show Fin 2 ↪ Fin 2 from (Equiv.swap (0 : Fin 2) 1).toEmbedding)

/-- The inclusion `(2) → (3)` missing `3`. -/
def finInjIncl : finInjTwo ⟶ finInjThree :=
  (show Fin 2 ↪ Fin 3 from Fin.castSuccEmb)

/-- Identification: `(2)` has `2` elements, its endomorphisms in `I` are the `2! = 2`
permutations, and there are `3 · 2 = 6` morphisms `(2) → (3)`. -/
theorem finInjTwo_ident :
    finInjTwo.n = 2 ∧ Nat.card (finInjTwo ⟶ finInjTwo) = 2 ∧
      Nat.card (finInjTwo ⟶ finInjThree) = 6 := by
  refine ⟨rfl, ?_, ?_⟩
  · change Nat.card (Fin 2 ↪ Fin 2) = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
    rfl
  · change Nat.card (Fin 2 ↪ Fin 3) = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
    rfl

/-- Every morphism of `I` is a categorical monomorphism of `I`. This holds at every object and
tests no particular one; in Dugger the word monomorphisms defines the maps of `I`. -/
theorem finInj_mono (a b : FinInj) (f : a ⟶ b) : Mono f :=
  ⟨fun _ _ e ↦ Function.Embedding.ext fun x ↦
    (show Fin a.n ↪ Fin b.n from f).injective (congrArg (fun k : Fin _ ↪ Fin _ ↦ k x) e)⟩

/-- The transposition of `(2)` acts on `X²` by permuting the coordinates, `x ↦ x ∘ (0 1)`. -/
theorem powerDiagram_finInjSwap (X : PointedTopCat.{u}) (x : Fin 2 → X.right) :
    X.powerDiagram.map finInjSwap x = x ∘ Equiv.swap 0 1 :=
  (HomotopyColimitSanity.powerDiagram_perm X finInjTwo
      (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) x).trans
    (congrArg (fun e : Equiv.Perm (Fin 2) ↦ x ∘ e) (Equiv.symm_swap (0 : Fin 2) 1))

/-- The transposition of `(2)` sends `(x, y) ∈ X²` to `(y, x)`. -/
theorem powerDiagram_finInjSwap_pair (X : PointedTopCat.{u}) (x y : X.right) :
    X.powerDiagram.map finInjSwap ![x, y] = ![y, x] :=
  (powerDiagram_finInjSwap X ![x, y]).trans (funext fun i ↦ by fin_cases i <;> rfl)

/-- At `(2)` (Dugger §21.12 defines the maps of `I` to be monomorphisms, says the morphisms
include permutations, and gives an induced map for each map `σ` of `I`; the source gives a
construction and states no theorem; the name `σ∗` and the words powers of a pointed space are
ours; printed page 100, pdf page 100): the endomorphisms of `(2)` in `I` are exactly `𝟙` and
the transposition, which is its own inverse; for every pointed space `X` the transposition acts
on `X²` by exchanging the two coordinates, so at `(ℝ, 5)` it moves `(2, 5)`; and the
transposition is a morphism of `I` that is not order-preserving (false at `(1)`). That every
morphism out of `(2)` is a monomorphism holds at every object of `I` and is `finInj_mono`. -/
theorem finInjTwo_first :
    (∀ f : finInjTwo ⟶ finInjTwo, f = 𝟙 finInjTwo ∨ f = finInjSwap) ∧
      finInjSwap ≫ finInjSwap = 𝟙 finInjTwo ∧
      (∀ (X : PointedTopCat.{u}) (x : Fin 2 → X.right),
        X.powerDiagram.map finInjSwap x = x ∘ Equiv.swap 0 1) ∧
      (∀ (X : PointedTopCat.{u}) (x y : X.right),
        X.powerDiagram.map finInjSwap ![x, y] = ![y, x]) ∧
      HomotopyColimitSanity.realsAtFive.powerDiagram.map finInjSwap ![(2 : ℝ), (5 : ℝ)] ≠
        ![(2 : ℝ), (5 : ℝ)] ∧
      ¬ Monotone (show Fin 2 → Fin 2 from (show Fin 2 ↪ Fin 2 from finInjSwap)) := by
  refine ⟨fun f ↦ ?_, Function.Embedding.ext (α := Fin 2) (β := Fin 2) fun i ↦ by
      fin_cases i <;> rfl, powerDiagram_finInjSwap, powerDiagram_finInjSwap_pair, fun h ↦ ?_,
    fun h ↦ absurd (h (show (0 : Fin 2) ≤ 1 by decide)) (by decide)⟩
  · have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases key _ _ (fun h ↦ absurd ((show Fin 2 ↪ Fin 2 from f).injective h) (by decide) :
        (show Fin 2 ↪ Fin 2 from f) 0 ≠ (show Fin 2 ↪ Fin 2 from f) 1) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (Function.Embedding.ext (α := Fin 2) (β := Fin 2) fun i ↦ by
        fin_cases i
        exacts [h0, h1])
    · exact Or.inr (Function.Embedding.ext (α := Fin 2) (β := Fin 2) fun i ↦ by
        fin_cases i
        exacts [h0.trans (by decide), h1.trans (by decide)])
  · have e := (powerDiagram_finInjSwap_pair HomotopyColimitSanity.realsAtFive
      (2 : ℝ) (5 : ℝ)).symm.trans h
    exact absurd (congrFun e 0) (show (5 : ℝ) ≠ 2 by norm_num)

/-- Separation: the object `(1)` (`finInjOne`) has only the identity endomorphism; at
`(2)` the transposition is an endomorphism other than the identity. Moreover the inclusion
`(2) → (3)` is a morphism of `I` that is not surjective. (This clause does not separate:
`(1) → (2)` is not surjective either.) -/
theorem finInjTwo_sep :
    Subsingleton (HomotopyColimitSanity.finInjOne ⟶ HomotopyColimitSanity.finInjOne) ∧
      finInjSwap ≠ 𝟙 finInjTwo ∧
      ¬ Function.Surjective (show Fin 2 → Fin 3 from (show Fin 2 ↪ Fin 3 from finInjIncl)) :=
  ⟨⟨fun f g ↦ Function.Embedding.ext (α := Fin 1) (β := Fin 1) fun _ ↦ Subsingleton.elim _ _⟩,
    fun h ↦ absurd (congrArg (fun k : Fin 2 ↪ Fin 2 ↦ k 0) h) (by decide),
    fun h ↦ by
      obtain ⟨x, hx⟩ := h 2
      revert hx
      revert x
      decide⟩

end HomotopyColimitBasicModels

namespace HomotopyColimitSanity

universe v

section WeakEquivalence

variable {X Y Z : SSet.{u}}

/-- Two maps are related by the equivalence relation generated by simplicial homotopy exactly
when they have the same class in the set of homotopy classes of maps. -/
theorem homotopyClass_mk_eq_iff {A K : SSet.{u}} (a b : A ⟶ K) :
    HigherCat.HomotopyClass.mk a = HigherCat.HomotopyClass.mk b ↔
      Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b :=
  Quot.eq

/-- The weak equivalences of this file are the weak homotopy equivalences
`HigherCat.IsWeakEquivalence`: precomposition is a bijection on homotopy classes of maps into
every Kan complex. -/
theorem isWeakEquivalence_iff_higherCat (f : X ⟶ Y) :
    SSet.IsWeakEquivalence f ↔ HigherCat.IsWeakEquivalence f := by
  constructor
  · intro h K _
    obtain ⟨h₁, h₂⟩ := h K
    constructor
    · intro c c' hc
      induction c using Quot.inductionOn with | _ a => ?_
      induction c' using Quot.inductionOn with | _ b => ?_
      exact (homotopyClass_mk_eq_iff a b).2 (h₂ a b ((homotopyClass_mk_eq_iff _ _).1 hc))
    · intro c
      induction c using Quot.inductionOn with | _ g => ?_
      obtain ⟨h, hh⟩ := h₁ g
      exact ⟨HigherCat.HomotopyClass.mk h, (homotopyClass_mk_eq_iff _ _).2 hh⟩
  · intro h K _
    obtain ⟨h₁, h₂⟩ := h K
    refine ⟨fun g ↦ ?_, fun a b hab ↦
      (homotopyClass_mk_eq_iff a b).1 (h₁ ((homotopyClass_mk_eq_iff _ _).2 hab))⟩
    obtain ⟨c, hc⟩ := h₂ (HigherCat.HomotopyClass.mk g)
    induction c using Quot.inductionOn with | _ h => ?_
    exact ⟨h, (homotopyClass_mk_eq_iff _ _).1 hc⟩

/-- A weak equivalence is a map `f` such that, for every Kan complex `K`, precomposition with
`f` is a bijection between the sets of homotopy classes of maps into `K`. -/
theorem isWeakEquivalence_iff_bijective_precomp (f : X ⟶ Y) :
    SSet.IsWeakEquivalence f ↔ ∀ (K : SSet.{u}) [SSet.KanComplex K],
      Function.Bijective (HigherCat.HomotopyClass.precomp f K) :=
  isWeakEquivalence_iff_higherCat f

/-- A map with a two-sided inverse up to homotopy is a weak equivalence. -/
theorem isWeakEquivalence_of_homotopyInverse (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : Relation.EqvGen (fun a b : X ⟶ X ↦ Nonempty (SSet.Homotopy a b)) (f ≫ g) (𝟙 X))
    (hgf : Relation.EqvGen (fun a b : Y ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) (g ≫ f) (𝟙 Y)) :
    SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_higherCat f).2 (HigherCat.isWeakEquivalence_of_homotopyInverse f g
    ((homotopyClass_mk_eq_iff _ _).2 hfg) ((homotopyClass_mk_eq_iff _ _).2 hgf))

/-- An isomorphism of simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_higherCat f).2 (HigherCat.isWeakEquivalence_of_isIso f)

/-- Weak equivalences compose. -/
theorem isWeakEquivalence_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SSet.IsWeakEquivalence f)
    (hg : SSet.IsWeakEquivalence g) : SSet.IsWeakEquivalence (f ≫ g) :=
  (isWeakEquivalence_iff_higherCat _).2
    (((isWeakEquivalence_iff_higherCat f).1 hf).comp ((isWeakEquivalence_iff_higherCat g).1 hg))

/-- Two-out-of-three: if `f` and `f ≫ g` are weak equivalences, so is `g`. -/
theorem isWeakEquivalence_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SSet.IsWeakEquivalence f)
    (hfg : SSet.IsWeakEquivalence (f ≫ g)) : SSet.IsWeakEquivalence g :=
  (isWeakEquivalence_iff_higherCat _).2
    (((isWeakEquivalence_iff_higherCat f).1 hf).of_comp_left
      ((isWeakEquivalence_iff_higherCat _).1 hfg))

/-- Two-out-of-three: if `g` and `f ≫ g` are weak equivalences, so is `f`. -/
theorem isWeakEquivalence_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : SSet.IsWeakEquivalence g)
    (hfg : SSet.IsWeakEquivalence (f ≫ g)) : SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_higherCat _).2
    (((isWeakEquivalence_iff_higherCat g).1 hg).of_comp_right
      ((isWeakEquivalence_iff_higherCat _).1 hfg))

/-- A retract of a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_retractArrow {X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : RetractArrow f f') (hf' : SSet.IsWeakEquivalence f') : SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_higherCat _).2
    (HigherCat.IsWeakEquivalence.of_retractArrow h ((isWeakEquivalence_iff_higherCat _).1 hf'))

/-- A map in the homotopy class of a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_homotopic {f f' : X ⟶ Y} (hf : SSet.IsWeakEquivalence f)
    (h : Relation.EqvGen (fun a b : X ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) f f') :
    SSet.IsWeakEquivalence f' :=
  (isWeakEquivalence_iff_higherCat _).2
    (((isWeakEquivalence_iff_higherCat _).1 hf).of_homotopyClass_eq
      ((homotopyClass_mk_eq_iff _ _).2 h))

/-- The contraction of the standard simplex `Δ[n]` onto its last vertex: on a simplex of
`Δ[n] ⊗ Δ[1]` it keeps the vertices over `0` and moves those over `1` to the last vertex. -/
def simplexContraction (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app k := ↾fun z : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj k ↦ SSet.stdSimplex.objMk
    ⟨fun i ↦ if (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last n
      else (SSet.stdSimplex.objEquiv z.1).toOrderHom i, fun i j hij ↦ by
        have hb := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        have ha := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (hi.symm.trans_le hb)) hj
        · exact Fin.le_last _
        · exact ha⟩
  naturality _ _ _ := rfl

/-- The map from the standard simplex `Δ[n]` to the point is a weak equivalence, for every
`n`: the simplex contracts onto its last vertex. -/
theorem isWeakEquivalence_stdSimplex_to_point (n : ℕ) :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) := by
  refine isWeakEquivalence_of_homotopyInverse _
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) (.symm _ _ (.rel _ _ ⟨?_⟩))
    (by rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ _) (𝟙 _)]
        exact .refl _)
  exact SSet.RelativeMorphism.Homotopy.mk (simplexContraction n)
    (by
      ext k x
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rfl)
    (by
      ext k x
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rfl)
    (by
      ext k ⟨⟨x, hx⟩, _⟩
      exact absurd hx (by simp))

/-- Anodyne extensions are weak equivalences. -/
theorem isWeakEquivalence_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) :
    SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_of_anodyneExtensions hf)

/-- The horn inclusions `Λ[n + 1, i] ⟶ Δ[n + 1]` are weak equivalences. -/
theorem isWeakEquivalence_horn_ι (n : ℕ) (i : Fin (n + 2)) :
    SSet.IsWeakEquivalence (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι :=
  (isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_horn_ι n i)

/-- A trivial fibration, a map with the right lifting property against the boundary inclusions
`∂Δ[n] ⟶ Δ[n]`, is a weak equivalence. -/
theorem isWeakEquivalence_of_rlp_boundary_ι {p : X ⟶ Y}
    (hp : SSet.modelCategoryQuillen.I.rlp p) : SSet.IsWeakEquivalence p :=
  (isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_of_rlp_boundary_ι hp)

/-- The product of two weak equivalences is a weak equivalence. -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : SSet.IsWeakEquivalence f) (hg : SSet.IsWeakEquivalence g) :
    SSet.IsWeakEquivalence (f ⊗ₘ g) :=
  (isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_tensorHom
    ((isWeakEquivalence_iff_higherCat _).1 hf) ((isWeakEquivalence_iff_higherCat _).1 hg))

/-- A functor with a right adjoint induces a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_of_adjunction {C D : Type u} [Category.{v} C]
    [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    SSet.IsWeakEquivalence (nerveMap F) :=
  (isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_nerveMap_leftAdjoint adj)

/-- A weak equivalence induces a bijection on connected components. -/
theorem bijective_mapπ₀_of_isWeakEquivalence {f : X ⟶ Y} (hf : SSet.IsWeakEquivalence f) :
    Function.Bijective (SSet.mapπ₀ f) :=
  HigherCat.bijective_mapπ₀_of_isWeakEquivalence ((isWeakEquivalence_iff_higherCat _).1 hf)

/-- A map between discrete simplicial sets (constant simplicial objects on sets) is a weak
equivalence exactly when the function between the sets is bijective. -/
theorem isWeakEquivalence_const_map_iff {S T : Type u} (f : S → T) :
    SSet.IsWeakEquivalence ((SimplicialObject.const (Type u)).map (↾f)) ↔
      Function.Bijective f :=
  (isWeakEquivalence_iff_higherCat _).trans (HigherCat.isWeakEquivalence_const_map_iff f)

/-- The map from two points to one point is not a weak equivalence. -/
theorem not_isWeakEquivalence_two_points_to_point :
    ¬ SSet.IsWeakEquivalence ((SimplicialObject.const (Type u)).map
      (↾fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1})) := fun h ↦
  absurd (((isWeakEquivalence_const_map_iff _).1 h).1 (Subsingleton.elim _ _ :
    (fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1}) ⟨true⟩ = _) : ULift.up true = ⟨false⟩)
    (by simp)

/-- A weak equivalence between Kan complexes has a two-sided inverse up to homotopy. -/
theorem exists_homotopyInverse_of_isWeakEquivalence [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : SSet.IsWeakEquivalence f) :
    ∃ g : Y ⟶ X,
      Relation.EqvGen (fun a b : X ⟶ X ↦ Nonempty (SSet.Homotopy a b)) (f ≫ g) (𝟙 X) ∧
      Relation.EqvGen (fun a b : Y ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) (g ≫ f) (𝟙 Y) := by
  obtain ⟨g, h₁, h₂⟩ := ((isWeakEquivalence_iff_higherCat _).1 hf).exists_homotopyInverse
  exact ⟨g, (homotopyClass_mk_eq_iff _ _).1 h₁, (homotopyClass_mk_eq_iff _ _).1 h₂⟩

/-- A weak equivalence need not have an inverse up to homotopy, not even a one-sided one: the
inclusion of `∂Δ[2]` into `∂Δ[2]` with a `2`-simplex glued in along the horn `Λ[2, 1]` is a
weak equivalence, and no map back is a left inverse of it up to homotopy. So the Kan
complexes cannot be replaced by all simplicial sets as test objects. -/
theorem isWeakEquivalence_and_not_exists_left_inverse
    (h : (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex) ≤ ∂Δ[2]) :
    SSet.IsWeakEquivalence (pushout.inr (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
        (SSet.Subcomplex.homOfLE h)) ∧
      ¬ ∃ r : pushout (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι (SSet.Subcomplex.homOfLE h) ⟶
          (∂Δ[2] : SSet.{u}),
        Relation.EqvGen (fun a b : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2] ↦ Nonempty (SSet.Homotopy a b))
          (pushout.inr (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
            (SSet.Subcomplex.homOfLE h) ≫ r) (𝟙 (∂Δ[2] : SSet.{u})) := by
  obtain ⟨h₁, h₂⟩ := HigherCat.isWeakEquivalence_and_not_exists_homotopyClass_comp_eq h
  exact ⟨(isWeakEquivalence_iff_higherCat _).2 h₁, fun ⟨r, hr⟩ ↦
    h₂ ⟨r, (homotopyClass_mk_eq_iff _ _).2 hr⟩⟩

/-! ### Comparison with the geometric realization -/

/-- A weak equivalence realizes to a map that is a bijection on path components, the first
condition on a weak homotopy equivalence of spaces: the connected components of a simplicial set
are the path components of its geometric realization. -/
theorem bijective_zerothHomotopyMap_toTop_map_of_isWeakEquivalence {f : X ⟶ Y}
    (hf : SSet.IsWeakEquivalence f) :
    Function.Bijective (SSet.toTop.map f).hom.zerothHomotopyMap :=
  (SSet.bijective_zerothHomotopyMap_toTop_map_iff f).2 (bijective_mapπ₀_of_isWeakEquivalence hf)

/-- On discrete simplicial sets the two forms of the notion agree: a map between constant
simplicial sets is a weak equivalence exactly when its geometric realization is a weak homotopy
equivalence of topological spaces. -/
theorem isWeakEquivalence_const_map_iff_isWeakHomotopyEquiv_toTop_map {S T : Type u}
    (f : S → T) :
    SSet.IsWeakEquivalence ((SimplicialObject.const (Type u)).map (↾f)) ↔
      (SSet.toTop.map ((SimplicialObject.const (Type u)).map (↾f))).hom.IsWeakHomotopyEquiv := by
  rw [isWeakEquivalence_const_map_iff]
  constructor
  · intro hf
    have : IsIso (↾f : S ⟶ T) := (isIso_iff_bijective _).2 hf
    have h := Homeomorph.isWeakHomotopyEquiv (TopCat.homeoOfIso
      (asIso (SSet.toTop.map ((SimplicialObject.const (Type u)).map (↾f)))))
    exact h
  · intro hf
    have h₁ : Function.Bijective
        (SSet.toTop.map ((SimplicialObject.const (Type u)).map (↾f))).hom.zerothHomotopyMap :=
      hf.1
    have h₂ := (SSet.bijective_zerothHomotopyMap_toTop_map_iff _).1 h₁
    have h₃ : f = HigherCat.π₀DiscreteEquiv T ∘
        SSet.mapπ₀ ((SimplicialObject.const (Type u)).map (↾f)) ∘
          (HigherCat.π₀DiscreteEquiv S).symm := by
      funext s
      have h := HigherCat.π₀DiscreteEquiv_mapπ₀ f ((HigherCat.π₀DiscreteEquiv S).symm s)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    rw [h₃]
    exact (HigherCat.π₀DiscreteEquiv T).bijective.comp
      (h₂.comp (HigherCat.π₀DiscreteEquiv S).symm.bijective)

/-- The map from the standard simplex `Δ[n]` to the point is a weak equivalence, and its
geometric realization is a weak homotopy equivalence of topological spaces: the realization of
`Δ[n]` is the topological simplex, a contractible space. -/
theorem isWeakEquivalence_and_isWeakHomotopyEquiv_toTop_map_stdSimplex_to_point (n : ℕ) :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) ∧
      (SSet.toTop.map
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))).hom.IsWeakHomotopyEquiv := by
  have := SSet.contractibleSpace_toTop_stdSimplex.{u} n
  have := SSet.contractibleSpace_toTop_stdSimplex.{u} 0
  exact ⟨isWeakEquivalence_stdSimplex_to_point n,
    ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _⟩

/-- The map from two points to one point is not a weak equivalence, and its geometric
realization is not a weak homotopy equivalence of topological spaces. -/
theorem not_isWeakEquivalence_and_not_isWeakHomotopyEquiv_toTop_map_two_points_to_point :
    ¬ SSet.IsWeakEquivalence ((SimplicialObject.const (Type u)).map
        (↾fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1})) ∧
      ¬ (SSet.toTop.map ((SimplicialObject.const (Type u)).map
        (↾fun _ : ULift.{u} Bool ↦ PUnit.unit.{u + 1}))).hom.IsWeakHomotopyEquiv :=
  ⟨not_isWeakEquivalence_two_points_to_point, fun h ↦ not_isWeakEquivalence_two_points_to_point
    ((isWeakEquivalence_const_map_iff_isWeakHomotopyEquiv_toTop_map _).2 h)⟩

end WeakEquivalence

section GroupNerve

open HigherCat.GroupNerve

variable {G : Type u} [Group G]

/-- A homotopy between two maps from a simplicial set with a single vertex to the nerve of a
group `G` conjugates the elements of `G` carried by the images of the edges. -/
theorem exists_conj_of_homotopy {Y : SSet.{u}} [Subsingleton (Y _⦋0⦌)]
    {φ ψ : Y ⟶ nerve (SingleObj G)} (H : SSet.Homotopy φ ψ) :
    ∃ a : G, ∀ α : Y _⦋1⦌, elt (ψ.app _ α) * a = a * elt (φ.app _ α) := by
  have i₀ : HigherCat.pathSpace.incl Y 0 ≫ (β_ Δ[1] Y).hom = SSet.ι₀ := by
    ext : 1 <;> simp [HigherCat.pathSpace.incl, SSet.ι₀]
  have i₁ : HigherCat.pathSpace.incl Y 1 ≫ (β_ Δ[1] Y).hom = SSet.ι₁ := by
    ext : 1 <;> simp [HigherCat.pathSpace.incl, SSet.ι₁]
  have e₀ : HigherCat.pathSpace.incl Y 0 ≫ (β_ Δ[1] Y).hom ≫ H.h = φ := by
    rw [← Category.assoc, i₀]
    exact H.h₀
  have e₁ : HigherCat.pathSpace.incl Y 1 ≫ (β_ Δ[1] Y).hom ≫ H.h = ψ := by
    rw [← Category.assoc, i₁]
    exact H.h₁
  by_cases hY : Nonempty (Y _⦋0⦌)
  · obtain ⟨v⟩ := hY
    refine ⟨pathElt ((β_ Δ[1] Y).hom ≫ H.h) v, fun α ↦ ?_⟩
    have h := pathElt_mul_incl ((β_ Δ[1] Y).hom ≫ H.h) α
    rw [e₀, e₁, Subsingleton.elim (Y.δ 1 α) v, Subsingleton.elim (Y.δ 0 α) v] at h
    exact h
  · exact ⟨1, fun α ↦ absurd ⟨Y.δ 0 α⟩ hY⟩

/-- The nerve of a group `G` is weakly equivalent to the point only if `G` is trivial: the
nerve is a Kan complex, so its identity would be homotopic to a constant map, and a homotopy
conjugates the elements carried by the edges. Weak equivalences see more than connected
components: the nerve of a group has a single vertex. -/
theorem eq_one_of_isWeakEquivalence_nerve_singleObj
    (h : SSet.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (SingleObj G) : SSet.{u}))) (g : G) : g = 1 := by
  have : SSet.KanComplex (nerve (SingleObj G) : SSet.{u}) :=
    HigherCat.kanComplex_nerve_of_groupoid _
  have : Subsingleton ((nerve (SingleObj G) : SSet.{u}) _⦋0⦌) :=
    ⟨fun x y ↦ ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)⟩
  obtain ⟨c, hc⟩ := (h (nerve (SingleObj G))).1 (𝟙 _)
  have key : ∀ φ ψ : (nerve (SingleObj G) : SSet.{u}) ⟶ nerve (SingleObj G),
      Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) φ ψ →
        ∃ a : G, ∀ α, elt (ψ.app _ α) * a = a * elt (φ.app _ α) := by
    intro φ ψ hφψ
    induction hφψ with
    | rel φ ψ H => exact exists_conj_of_homotopy H.some
    | refl φ => exact ⟨1, fun α ↦ by rw [mul_one, one_mul]⟩
    | symm φ ψ _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a⁻¹, fun α ↦ by rw [mul_inv_eq_iff_eq_mul, mul_assoc, ha, inv_mul_cancel_left]⟩
    | trans φ ψ χ _ _ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁
      obtain ⟨b, hb⟩ := ih₂
      exact ⟨b * a, fun α ↦ by rw [← mul_assoc, hb, mul_assoc, ha, mul_assoc]⟩
  obtain ⟨a, ha⟩ := key _ _ hc
  let α₀ : (nerve (SingleObj G) : SSet.{u}) _⦋1⦌ :=
    ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g
  have h₁ : elt α₀ * a = a * elt ((SSet.stdSimplex.isTerminalObj₀.from _ ≫ c).app (op ⦋1⦌) α₀) :=
    ha α₀
  rw [elt_app_of_factors, mul_one, show elt α₀ = g from elt_mk₁ g] at h₁
  exact mul_right_cancel (h₁.trans (one_mul a).symm)

end GroupNerve

end HomotopyColimitSanity

namespace HomotopyColimitSanity

universe v

/-! ### The tensor product of a diagram with a weight -/

section CoendTensor

variable {J : Type v} [Category.{v} J] (W : Jᵒᵖ ⥤ TopCat.{max v u}) (D : J ⥤ TopCat.{max v u})

/-- The class map `D(j) × W(j) ⟶ D ⊗_J W`, `(d, w) ↦ |d, w|`. -/
noncomputable def coendTensorι (j : J) : D.obj j ⊗ W.obj (op j) ⟶ TopCat.coendTensor W D :=
  coend.ι (W ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft J _ _).obj D) j

/-- The identifications of the tensor product `D ⊗_J W`: for `f : i ⟶ j`, `d ∈ D(i)` and
`w ∈ W(j)` the classes `|D(f) d, w|` and `|d, W(f) w|` agree. -/
theorem coendTensorι_condition {i j : J} (f : i ⟶ j) (d : D.obj i) (w : W.obj (op j)) :
    coendTensorι W D j (D.map f d, w) = coendTensorι W D i (d, W.map f.op w) :=
  (ConcreteCategory.congr_hom (coend.condition
    (W ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft J _ _).obj D) f) (d, w)).symm

/-- Every point of the tensor product `D ⊗_J W` is the class `|d, w|` of a point `d` of some
`D(j)` and a point `w` of `W(j)`. -/
theorem exists_coendTensorι_eq (p : TopCat.coendTensor W D) :
    ∃ (j : J) (d : D.obj j) (w : W.obj (op j)), coendTensorι W D j (d, w) = p := by
  obtain ⟨j, y, hy⟩ := TopCat.exists_coend_ι_eq
    (W ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft J _ _).obj D) p
  exact ⟨j, y.1, y.2, hy⟩

/-- The tensor product `D ⊗_J W` has the quotient topology of the disjoint union of the
`D(j) × W(j)`: a subset is closed exactly when its preimage in every `D(j) × W(j)` is closed. -/
theorem coendTensor_isClosed_iff (Z : Set (TopCat.coendTensor W D)) :
    IsClosed Z ↔ ∀ j : J, IsClosed (coendTensorι W D j ⁻¹' Z) :=
  TopCat.isClosed_coend_iff
    (W ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft J _ _).obj D) Z

/-- The representable weight `i ↦ J(i, j)` at an object `j`: the hom-sets with the discrete
topology. -/
noncomputable def representableWeight.{w₁, w₂} {J : Type w₁} [Category.{w₁} J] (j : J) :
    Jᵒᵖ ⥤ TopCat.{max w₁ w₂} :=
  yoneda.obj j ⋙ uliftFunctor.{w₂, w₁} ⋙ TopCat.discrete

/-- Co-Yoneda: the tensor product of a diagram `D` with the representable weight `J(-, j)` is the
value `D(j)`, the class `|d, f|` of `d ∈ D(i)` and `f : i ⟶ j` corresponding to `D(f) d`. -/
theorem exists_coendTensor_representableWeight_iso (j : J) :
    ∃ e : TopCat.coendTensor (representableWeight.{v, u} j) D ≅ D.obj j,
      ∀ (i : J) (d : D.obj i) (f : i ⟶ j),
        e.hom (coendTensorι (representableWeight.{v, u} j) D i (d, ULift.up f)) = D.map f d := by
  let F := representableWeight.{v, u} j ⋙ (curriedTensor TopCat).flip ⋙
    (Functor.whiskeringLeft J _ _).obj D
  have hc : ∀ i : J, Continuous
      (fun p : D.obj i × TopCat.discrete.obj (ULift.{u} (i ⟶ j)) ↦ D.map p.2.down p.1) :=
    fun i ↦ continuous_prod_of_discrete_right.2 fun g ↦ (D.map g.down).hom.continuous
  let r : coend F ⟶ D.obj j := coend.desc (F := F)
    (fun i ↦ TopCat.ofHom ⟨fun p ↦ D.map p.2.down p.1, hc i⟩)
    (fun i i' f ↦ by
      ext p
      exact ConcreteCategory.congr_hom (D.map_comp f p.2.down) p.1)
  let c : D.obj j ⟶ (representableWeight.{v, u} j).obj (op j) :=
    TopCat.ofHom (X := D.obj j) (Y := (representableWeight.{v, u} j).obj (op j))
      ⟨fun _ ↦ ULift.up (𝟙 j), continuous_const⟩
  let s : D.obj j ⟶ coend F := CartesianMonoidalCategory.lift (𝟙 (D.obj j)) c ≫ coend.ι F j
  have hr : ∀ (i : J) (d : D.obj i) (f : i ⟶ j),
      r (coend.ι F i (d, ULift.up f)) = D.map f d := fun i d f ↦
    ConcreteCategory.congr_hom (coend.ι_desc (F := F) _ _ i) (d, ULift.up f)
  refine ⟨{ hom := r, inv := s, hom_inv_id := ?_, inv_hom_id := ?_ }, hr⟩
  · refine coend.hom_ext fun i ↦ ?_
    ext p
    obtain ⟨d, ⟨f⟩⟩ := p
    have h := coendTensorι_condition (representableWeight.{v, u} j) D f d (ULift.up (𝟙 j))
    have hf : (representableWeight.{v, u} j).map f.op (ULift.up (𝟙 j)) = ULift.up f :=
      congrArg ULift.up (Category.comp_id f)
    rw [hf] at h
    change coend.ι F j (r (coend.ι F i (d, ULift.up f)), ULift.up (𝟙 j)) =
      coend.ι F i (d, ULift.up f)
    rw [hr]
    exact h
  · ext x
    exact (hr j x (𝟙 j)).trans (ConcreteCategory.congr_hom (D.map_id j) x)

end CoendTensor

/-! ### The geometric realization as a tensor product -/

section Realization

/-- The map `X ⊗_{Δᵒᵖ} Δ^• ⟶ |X|` induced by the identity of the weight of the topological
simplices sends the class `|x, t|` to the class `|x, t|`. -/
theorem coendTensorι_coendTensorToRealization_id (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) :
    coendTensorι (unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u}) X n ≫
        TopCat.coendTensorToRealization _ (𝟙 _) X =
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) n.unop :=
  (coend.ι_desc (F := (unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u}) ⋙
    (curriedTensor TopCat.{u}).flip ⋙ (Functor.whiskeringLeft _ _ _).obj X) _ _ n).trans
      (by ext p; rfl)

/-- The tensor product of a simplicial space with the weight of the topological simplices is its
geometric realization: the map `X ⊗_{Δᵒᵖ} Δ^• ⟶ |X|` induced by the identity of the weight is a
homeomorphism. -/
theorem exists_coendTensor_toTop_iso (X : SimplicialObject TopCat.{u}) :
    ∃ e : TopCat.coendTensor (unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u}) X ≅
        SimplicialObject.geometricRealization.obj X,
      e.hom = TopCat.coendTensorToRealization _ (𝟙 _) X := by
  let W : SimplexCategoryᵒᵖᵒᵖ ⥤ TopCat.{u} := unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u}
  let F := W ⋙ (curriedTensor TopCat.{u}).flip ⋙ (Functor.whiskeringLeft _ _ _).obj X
  let R := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X
  let g : coend R ⟶ coend F := coend.desc (F := R) (fun n ↦ coend.ι F (op n))
    (fun i j f ↦ (coend.condition F f.op).symm)
  have hc : ∀ j : SimplexCategoryᵒᵖ,
      coend.ι F j ≫ TopCat.coendTensorToRealization W (𝟙 _) X = coend.ι R j.unop :=
    coendTensorι_coendTensorToRealization_id X
  refine ⟨{ hom := TopCat.coendTensorToRealization W (𝟙 _) X, inv := g
            hom_inv_id := ?_, inv_hom_id := ?_ }, rfl⟩
  · refine coend.hom_ext (F := F) fun j ↦ ?_
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hc j)).trans
      (coend.ι_desc (F := R) _ _ j.unop))).trans (Category.comp_id _).symm
  · refine coend.hom_ext (F := R) fun n ↦ ?_
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ TopCat.coendTensorToRealization W (𝟙 _) X)
        (coend.ι_desc (F := R) _ _ n)).trans (hc (op n)))).trans (Category.comp_id _).symm

/-- The tensor product of the constant simplicial space at a space `X` with the weight of the
topological simplices is `X`, the class `|x, t|` corresponding to `x`. -/
theorem exists_coendTensor_toTop_const_iso (X : TopCat.{u}) :
    ∃ e : TopCat.coendTensor (unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u})
        ((SimplicialObject.const TopCat.{u}).obj X) ≅ X,
      ∀ (n : SimplexCategoryᵒᵖ) (x : X) (t : SimplexCategory.toTop.{u}.obj n.unop),
        e.hom (coendTensorι (unopUnop SimplexCategory ⋙ SimplexCategory.toTop.{u})
          ((SimplicialObject.const TopCat.{u}).obj X) n (x, t)) = x := by
  obtain ⟨e₁, he₁⟩ := exists_coendTensor_toTop_iso ((SimplicialObject.const TopCat.{u}).obj X)
  obtain ⟨e₂, he₂⟩ := SimplicialObject.Sanity.exists_geometricRealization_const_iso X
  refine ⟨e₁ ≪≫ e₂, fun n x t ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (coendTensorι_coendTensorToRealization_id
    ((SimplicialObject.const TopCat.{u}).obj X) n) (x, t)
  rw [← he₁] at h
  exact (congrArg e₂.hom h).trans (he₂ n.unop (x, t))

end Realization

/-! ### The last vertex map and the Bousfield–Kan map on vertices -/

section LastVertex

/-- The last vertex map sends the edge `δ¹ ⟶ id` of `B(Δ↓[1])`, the chain `[0] → [1] → [1]`, to
the nondegenerate edge of `Δ[1]`: its first vertex goes to `0`, the image under `δ¹` of the last
vertex of `[0]`, and its second vertex to `1`. -/
theorem lastVertexMap_edge :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋1⦌))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Quiver.Hom.op (Under.homMk (U := Under.mk (𝟙 (op ⦋1⦌)))
        (V := Under.mk (SimplexCategory.δ (1 : Fin 2)).op) (SimplexCategory.δ (1 : Fin 2)).op
        (Category.id_comp _))))) = 𝟙 ⦋1⦌ := by
  ext i; fin_cases i <;> rfl

/-- The realized last vertex map `α_n : |B(Δ↓[n])| ⟶ Δ^n` sends the point of a vertex
`σ : [m] ⟶ [n]` of `B(Δ↓[n])` to the vertex `σ(m)` of the topological simplex. -/
theorem lastVertexMap_toTop_vertex {m n : ℕ} (σ : ⦋m⦌ ⟶ ⦋n⦌) :
    (SSet.toTop.map (SSet.uliftFunctor.{u, 0}.map (SSet.lastVertexMap.app (op (op ⦋n⦌)))) ≫
        TopCat.stdSimplexToTop.{u}.app ⦋n⦌)
      (SSet.toTopVertex _ (ULift.up (ComposableArrows.mk₀ (op (Under.mk σ.op))))) =
      ULift.up (stdSimplex.vertex (σ.toOrderHom (Fin.last m))) := by
  let κ : SSet.uliftFunctor.{u, 0}.obj (SSet.stdSimplex.{0}.obj ⦋n⦌) ⟶
      SSet.stdSimplex.{u}.obj ⦋n⦌ :=
    { app := fun _ ↦ ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down)
      naturality := fun _ _ _ ↦ rfl }
  have h1 := SSet.toTop_map_toTopVertex
    (SSet.uliftFunctor.{u, 0}.map (SSet.lastVertexMap.app (op (op ⦋n⦌))))
    (ULift.up (ComposableArrows.mk₀ (op (Under.mk σ.op))))
  have h2 := SSet.toTop_map_toTopVertex κ
    ((SSet.uliftFunctor.{u, 0}.map (SSet.lastVertexMap.app (op (op ⦋n⦌)))).app (op ⦋0⦌)
      (ULift.up (ComposableArrows.mk₀ (op (Under.mk σ.op)))))
  have h3 := SSet.toTopSimplex_hom_toTopVertex.{u} ⦋n⦌ (SSet.stdSimplex.objEquiv
    ((SSet.lastVertexMap.app (op (op ⦋n⦌))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (op (Under.mk σ.op)))))
  exact (congrArg (fun y ↦ SSet.toTopSimplex.{u}.hom.app ⦋n⦌ (SSet.toTop.map κ y)) h1).trans
    ((congrArg (SSet.toTopSimplex.{u}.hom.app ⦋n⦌) h2).trans h3)

/-- The Bousfield–Kan map on vertices: for `x ∈ X_n` and a vertex `σ : [m] ⟶ [n]` of
`B(Δ↓[n])` it sends the class `|x, σ|` of `hocolim X` to the class `|x, e|` of `|X|`, where `e`
is the vertex `σ(m)` of `Δ^n`, the image of the last vertex of `[m]`. -/
theorem bousfieldKanMap_vertex (X : SimplicialObject TopCat.{u}) {m n : ℕ} (σ : ⦋m⦌ ⟶ ⦋n⦌)
    (x : X _⦋n⦌) :
    TopCat.bousfieldKanMap X ((coend.ι _ (op ⦋n⦌) : (_ : TopCat.{u}) ⟶ TopCat.hocolim.{0, u} X)
        (x, SSet.toTopVertex _ (ULift.up (ComposableArrows.mk₀ (op (Under.mk σ.op)))))) =
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) ⦋n⦌
        (x, ULift.up (stdSimplex.vertex (σ.toOrderHom (Fin.last m)))) := by
  have h := ConcreteCategory.congr_hom (ι_bousfieldKanMap X (op ⦋n⦌))
    (x, SSet.toTopVertex _ (ULift.up (ComposableArrows.mk₀ (op (Under.mk σ.op)))))
  refine h.trans ?_
  exact congrArg (fun t ↦ coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj X) ⦋n⦌ (x, t)) (lastVertexMap_toTop_vertex σ)

end LastVertex

/-! ### The homotopy colimit -/

section Hocolim

/-- Every point of the homotopy colimit of a diagram `D` is the class `|d, b|` of a point `d` of
some `D(j)` and a point `b` of the classifying space `|B((j↓J)ᵒᵖ)|`. -/
theorem exists_hocolim_class_eq {J : Type v} [Category.{v} J] (D : J ⥤ TopCat.{max v u})
    (p : TopCat.hocolim.{v, u} D) :
    ∃ (j : J) (d : D.obj j) (b : SSet.toTop.obj (SSet.uliftFunctor.{u, v}.obj
        (nerve (Under j)ᵒᵖ))),
      coendTensorι ((Under.mapFunctor J ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
        (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)) D j (d, b) = p :=
  exists_coendTensorι_eq _ D p

/-- Over the category with one object and one morphism the homotopy colimit of a diagram is its
value, the class `|d, b|` corresponding to `d`: the classifying space `|B(∗↓∗)|` is a point. -/
theorem exists_hocolim_discretePUnit_iso (D : Discrete PUnit.{v + 1} ⥤ TopCat.{max v u}) :
    ∃ e : TopCat.hocolim.{v, u} D ≅ D.obj ⟨PUnit.unit⟩,
      ∀ (d : D.obj ⟨PUnit.unit⟩) (b : SSet.toTop.obj (SSet.uliftFunctor.{u, v}.obj
          (nerve (Under (⟨PUnit.unit⟩ : Discrete PUnit.{v + 1}))ᵒᵖ))),
        e.hom (coendTensorι ((Under.mapFunctor (Discrete PUnit.{v + 1}) ⋙ Cat.opFunctor ⋙
          nerveFunctor) ⋙ (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)) D ⟨PUnit.unit⟩ (d, b)) = d := by
  let pt : Discrete PUnit.{v + 1} := ⟨PUnit.unit⟩
  let W : (Discrete PUnit.{v + 1})ᵒᵖ ⥤ TopCat.{max v u} :=
    (Under.mapFunctor (Discrete PUnit.{v + 1}) ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
      (SSet.uliftFunctor.{u, v} ⋙ SSet.toTop)
  let F := W ⋙ (curriedTensor TopCat).flip ⋙ (Functor.whiskeringLeft _ _ _).obj D
  let c₀ : ComposableArrows (Under pt)ᵒᵖ 0 := ComposableArrows.mk₀ (op (Under.mk (𝟙 pt)))
  have hsub : Subsingleton (W.obj (op pt)) := by
    let N := SSet.uliftFunctor.{u, v}.obj (nerve.{v, v} (Under pt)ᵒᵖ)
    let e : N ≅ Δ[0] :=
      { hom := SSet.stdSimplex.isTerminalObj₀.from N
        inv := SSet.yonedaEquiv.symm (ULift.up c₀)
        hom_inv_id := by
          ext n x
          exact ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))
        inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    exact ⟨fun a b ↦ (TopCat.homeoOfIso (SSet.toTop.mapIso e ≪≫
      SSet.toTopSimplex.app ⦋0⦌)).injective (Subsingleton.elim _ _)⟩
  let w₀ : W.obj (op pt) := SSet.toTopVertex _ (ULift.up c₀)
  let r : coend F ⟶ D.obj pt := coend.desc (F := F) (fun j ↦ fst (D.obj j) _) (fun i j g ↦ by
    rcases i with ⟨⟨⟩⟩
    rcases j with ⟨⟨⟩⟩
    change (D.obj pt ◁ W.map g.op) ≫ fst _ _ = (D.map g ▷ _) ≫ fst _ _
    rw [whiskerLeft_fst, whiskerRight_fst, show D.map g = 𝟙 _ from D.map_id _,
      Category.comp_id])
  have hr : ∀ j : Discrete PUnit.{v + 1}, coend.ι F j ≫ r = fst (D.obj j) _ := fun j ↦
    coend.ι_desc _ _ j
  let e : coend F ≅ D.obj pt :=
    { hom := r
      inv := lift (𝟙 _) (TopCat.const w₀) ≫ coend.ι F pt
      hom_inv_id := coend.hom_ext fun j ↦ by
        rcases j with ⟨⟨⟩⟩
        rw [← Category.assoc, hr, Category.comp_id]
        ext ⟨x, w⟩
        exact congrArg (fun w ↦ (coend.ι F pt) (x, w)) (Subsingleton.elim _ _)
      inv_hom_id := by rw [Category.assoc, hr, lift_fst] }
  exact ⟨e, fun d b ↦ ConcreteCategory.congr_hom (hr pt) (d, b)⟩

end Hocolim

/-! ### The Bousfield–Kan map on the flag simplex and on constant simplicial spaces -/

section Flag

/-- The inclusion `[i] ⟶ [n]` of the initial segment `{0, …, i}`. -/
def initialSegment (n : ℕ) (i : Fin (n + 1)) : ⦋i.1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (Nat.succ_le_of_lt i.2)⟩, fun _ _ h ↦ h⟩

/-- The flag `[0] ⊂ [1] ⊂ ⋯ ⊂ [n]` of initial segments of `[n]`, an `n`-simplex of `B(Δ↓[n])`:
the chain of the inclusions `[i] ⟶ [n]`, `i = 0, …, n`. -/
def flag (n : ℕ) : ComposableArrows (Under (op ⦋n⦌))ᵒᵖ n where
  obj i := op (Under.mk (initialSegment n i).op)
  map {i j} h := (Under.homMk (U := Under.mk (initialSegment n j).op)
    (V := Under.mk (initialSegment n i).op)
    (SimplexCategory.mkHom ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 (Nat.succ_le_succ h.le)⟩,
      fun _ _ h ↦ h⟩ : ⦋i.1⦌ ⟶ ⦋j.1⦌).op rfl).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The last vertex map on a chain of length `n`: the flag `[0] ⊂ [1] ⊂ ⋯ ⊂ [n]` goes to the
simplex `i ↦ i` of `Δ[n]`, the identity of `[n]`, because the last vertex of `[i]` is `i`. -/
theorem lastVertexMap_flag (n : ℕ) :
    SSet.stdSimplex.objEquiv ((SSet.lastVertexMap.app (op (op ⦋n⦌))).app (op ⦋n⦌) (flag n)) =
      𝟙 ⦋n⦌ := by
  ext i
  rfl

/-- The weight `[n] ↦ |B(Δ↓[n])|` of the homotopy colimit of a simplicial space. -/
noncomputable abbrev bkWeight : SimplexCategoryᵒᵖᵒᵖ ⥤ TopCat.{u} :=
  (Under.mapFunctor SimplexCategoryᵒᵖ ⋙ Cat.opFunctor ⋙ nerveFunctor) ⋙
    (SSet.uliftFunctor.{u, 0} ⋙ SSet.toTop)

/-- The integrand `([m], [n]) ↦ X_n × |B(Δ↓[m])|` whose coend is `hocolim X`. -/
noncomputable abbrev bkIntegrand (X : SimplicialObject TopCat.{u}) :
    SimplexCategoryᵒᵖᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ TopCat.{u} :=
  bkWeight ⋙ (curriedTensor TopCat.{u}).flip ⋙ (Functor.whiskeringLeft _ _ _).obj X

/-- The realized last vertex map `αₙ : |B(Δ↓[n])| ⟶ Δⁿ`. -/
noncomputable abbrev lastVertexTop (n : ℕ) :
    bkWeight.{u}.obj (op (op ⦋n⦌)) ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  SSet.toTop.map (SSet.uliftFunctor.map (SSet.lastVertexMap.app (op (op ⦋n⦌)))) ≫
    TopCat.stdSimplexToTop.app ⦋n⦌

/-- The comparison of the standard simplices of two universes, `Δ[n]` lifted and `Δ[n]`. -/
def stdSimplexULift : SSet.stdSimplex.{0} ⋙ SSet.uliftFunctor.{u, 0} ⟶ SSet.stdSimplex.{u} where
  app _ :=
    { app _ := TypeCat.ofHom fun x ↦
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down)
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The map `|Δ[n]| ⟶ Δⁿ` of the module is the comparison of universes followed by Mathlib's
homeomorphism. -/
theorem stdSimplexToTop_eq :
    TopCat.stdSimplexToTop.{u} = Functor.whiskerRight stdSimplexULift SSet.toTop ≫
      SSet.toTopSimplex.hom :=
  rfl

/-- The flag `[0] ⊂ ⋯ ⊂ [n]` as a map of simplicial sets `Δ[n] ⟶ B(Δ↓[n])`. -/
def flagMap (n : ℕ) : (Δ[n] : SSet.{u}) ⟶
    SSet.uliftFunctor.{u, 0}.obj (nerve (Under (op ⦋n⦌))ᵒᵖ) :=
  SSet.yonedaEquiv.symm (ULift.up (flag n))

/-- The last vertex map `B(Δ↓[n]) ⟶ Δ[n]` is split by the flag: it sends the `n`-simplex
`[0] ⊂ ⋯ ⊂ [n]` isomorphically onto `Δ[n]`. -/
theorem flagMap_comp (n : ℕ) :
    flagMap.{u} n ≫ SSet.uliftFunctor.{u, 0}.map (SSet.lastVertexMap.app (op (op ⦋n⦌))) ≫
      stdSimplexULift.app ⦋n⦌ = 𝟙 _ := by
  refine (SSet.yonedaEquiv_symm_comp (X := SSet.uliftFunctor.{u, 0}.obj (nerve (Under (op ⦋n⦌))ᵒᵖ))
    (n := ⦋n⦌) (ULift.up (flag n)) _).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_stdSimplex_id ⦋n⦌)
  exact congrArg (fun x ↦ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm x))
    (lastVertexMap_flag n)

/-- The simplex of `|B(Δ↓[n])|` spanned by the flag `[0] ⊂ ⋯ ⊂ [n]`, as a map from `Δⁿ`. -/
noncomputable def flagSection (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ bkWeight.{u}.obj (op (op ⦋n⦌)) :=
  SSet.toTopSimplex.inv.app ⦋n⦌ ≫ SSet.toTop.map (flagMap n)

/-- The realized last vertex map `αₙ : |B(Δ↓[n])| ⟶ Δⁿ` restricts to the identity of `Δⁿ` on the
simplex spanned by the flag `[0] ⊂ ⋯ ⊂ [n]`. -/
theorem flagSection_lastVertexTop (n : ℕ) : flagSection.{u} n ≫ lastVertexTop n = 𝟙 _ := by
  have h : SSet.toTop.map (flagMap.{u} n) ≫
      SSet.toTop.map (SSet.uliftFunctor.map (SSet.lastVertexMap.app (op (op ⦋n⦌)))) ≫
        SSet.toTop.map (stdSimplexULift.app ⦋n⦌) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, flagMap_comp]
    exact CategoryTheory.Functor.map_id _ _
  rw [flagSection, lastVertexTop, stdSimplexToTop_eq, Category.assoc]
  change SSet.toTopSimplex.inv.app ⦋n⦌ ≫ SSet.toTop.map (flagMap n) ≫
    SSet.toTop.map (SSet.uliftFunctor.map (SSet.lastVertexMap.app (op (op ⦋n⦌)))) ≫
      SSet.toTop.map (stdSimplexULift.app ⦋n⦌) ≫ SSet.toTopSimplex.hom.app ⦋n⦌ = 𝟙 _
  rw [reassoc_of% h]
  exact SSet.toTopSimplex.inv_hom_id_app ⦋n⦌

/-- The Bousfield–Kan map on a chain: on the simplex of the summand `X_n × |B(Δ↓[n])|` spanned
by the flag `[0] ⊂ [1] ⊂ ⋯ ⊂ [n]` it is the identity of `X_n × Δⁿ`, the class of `(x, t)` in
`|X|`. -/
theorem bousfieldKanMap_ι_flagSection (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (x : X.obj (op ⦋n⦌)) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    TopCat.bousfieldKanMap X (coend.ι (bkIntegrand X) (op ⦋n⦌) (x, flagSection n t)) =
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) ⦋n⦌ (x, t) := by
  have h := ConcreteCategory.congr_hom (ι_bousfieldKanMap X (op ⦋n⦌))
    ((x, flagSection n t) : ((bkIntegrand X).obj (op (op ⦋n⦌))).obj (op ⦋n⦌))
  refine h.trans ?_
  have h2 : lastVertexTop n (flagSection n t) = t :=
    ConcreteCategory.congr_hom (flagSection_lastVertexTop.{u} n) t
  exact congrArg (fun y ↦ coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj X) ⦋n⦌ (x, y)) h2

/-- The Bousfield–Kan map `hocolim X ⟶ |X|` is surjective, for every simplicial space `X`: the
class of `(x, t)` in `|X|` is the image of `(x, t)` on the flag simplex. -/
theorem bousfieldKanMap_surjective (X : SimplicialObject TopCat.{u}) :
    Function.Surjective (TopCat.bousfieldKanMap X) := by
  intro y
  obtain ⟨q, p, hp⟩ := TopCat.exists_coend_ι_eq
    ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) y
  induction q using SimplexCategory.rec with | _ n => ?_
  obtain ⟨x, t⟩ := p
  exact ⟨coend.ι (bkIntegrand X) (op ⦋n⦌) (x, flagSection n t),
    (bousfieldKanMap_ι_flagSection X n x t).trans hp⟩

open CategoryTheory.SimplicialObject.Sanity in
/-- The Bousfield–Kan map of a constant simplicial space: under the homeomorphism
`|const A| ≅ A` it is the projection `[a, w] ↦ a` of `hocolim (const A)` onto `A`. -/
theorem exists_const_iso_bousfieldKanMap (A : TopCat.{u}) :
    ∃ e : SimplicialObject.geometricRealization.obj
        ((SimplicialObject.const TopCat.{u}).obj A) ≅ A,
      ∀ (n : ℕ) (a : A) (w : bkWeight.{u}.obj (op (op ⦋n⦌))),
        e.hom (TopCat.bousfieldKanMap ((SimplicialObject.const TopCat.{u}).obj A)
          (coend.ι (bkIntegrand ((SimplicialObject.const TopCat.{u}).obj A)) (op ⦋n⦌) (a, w))) =
            a := by
  obtain ⟨e, he⟩ := exists_geometricRealization_const_iso A
  refine ⟨e, fun n a w ↦ ?_⟩
  have h := ConcreteCategory.congr_hom
    (ι_bousfieldKanMap ((SimplicialObject.const TopCat.{u}).obj A) (op ⦋n⦌))
    ((a, w) : ((bkIntegrand ((SimplicialObject.const TopCat.{u}).obj A)).obj
      (op (op ⦋n⦌))).obj (op ⦋n⦌))
  exact (congrArg (fun y ↦ e.hom y) h).trans (he ⦋n⦌ (a, lastVertexTop n w))

end Flag

end HomotopyColimitSanity
