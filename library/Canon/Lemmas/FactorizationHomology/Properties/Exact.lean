import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Exact morphisms of families of pieces

A morphism of families is exact when every member of its target is the union of the members of
its source that are embedded in it.  Exact morphisms over every map of pointed sets exist out of
every family, and they are strictly coCartesian: morphisms out of their targets are the same as
morphisms out of their sources, continuously in a parameter.  So their edges are coCartesian.

## Main definitions and results

* `FactorizationHomology.FrFam.Hom.IsExact`, `exists_isExact`.
* `FactorizationHomology.FrFam.Hom.IsExact.exists_comp_eq`, `hom_ext`.
* `FactorizationHomology.FrOp.isCoCartesianEdge_of_isExact`.
-/

universe w

open CategoryTheory Simplicial Opposite Topology MonoidalCategory InfinityCat
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrFam

variable {X Y Z : FrFam.{w} n}

theorem Hom.exists_slot (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : Hom.index f i = some j) :
    ∃ e : Emb1 (X.piece i) (Y.piece j), f.1 i = Sum.inr ⟨j, e⟩ := by
  change (f.1 i).index = some j at h
  rcases hs : f.1 i with u | ⟨j', e⟩
  · rw [hs] at h
    exact (Option.some_ne_none _ h.symm).elim
  · rw [hs] at h
    obtain rfl : j' = j := Option.some_injective _ h
    exact ⟨e, rfl⟩

theorem Hom.index_of_eq_inr (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    {e : Emb1 (X.piece i) (Y.piece j)} (h : f.1 i = Sum.inr ⟨j, e⟩) :
    Hom.index f i = some j :=
  congrArg Slot.index h

theorem Hom.eq_inl_of_index (f : X ⟶ Y) {i : Fin X.card} (h : Hom.index f i = none) :
    f.1 i = Sum.inl PUnit.unit := by
  change (f.1 i).index = none at h
  rcases hs : f.1 i with u | s
  · rfl
  · rw [hs] at h
    exact (Option.some_ne_none _ h).elim

/-- The embedding of a member of the source in the member of the target with its index. -/
def Hom.emb (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card} (h : Hom.index f i = some j) :
    Emb1 (X.piece i) (Y.piece j) :=
  (Hom.exists_slot f h).choose

theorem Hom.emb_spec (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    (h : Hom.index f i = some j) : f.1 i = Sum.inr ⟨j, Hom.emb f h⟩ :=
  (Hom.exists_slot f h).choose_spec

theorem Hom.emb_eq (f : X ⟶ Y) {i : Fin X.card} {j : Fin Y.card}
    {e : Emb1 (X.piece i) (Y.piece j)} (h : f.1 i = Sum.inr ⟨j, e⟩) :
    Hom.emb f (Hom.index_of_eq_inr f h) = e :=
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj
    ((Hom.emb_spec f (Hom.index_of_eq_inr f h)).symm.trans h))).2

theorem Hom.disjoint_emb (f : X ⟶ Y) {j : Fin Y.card}
    (i i' : {i // Hom.index f i = some j}) (hne : i ≠ i') :
    Disjoint (Set.range (Hom.emb f i.2).map) (Set.range (Hom.emb f i'.2).map) :=
  f.2 _ _ j _ _ (fun h => hne (Subtype.ext h)) (Hom.emb_spec f i.2) (Hom.emb_spec f i'.2)

/-- A morphism of families is *exact* if every member of the target is the union of the members
of the source that are embedded in it. -/
def Hom.IsExact (f : X ⟶ Y) : Prop :=
  ∀ j : Fin Y.card,
    Emb1.IsUnion fun i : {i // Hom.index f i = some j} => Hom.emb f i.2

/-- An identity is exact. -/
theorem Hom.isExact_id (X : FrFam.{w} n) : Hom.IsExact (𝟙 X) := fun j =>
  { disjoint := Hom.disjoint_emb _
    exists_map_eq := fun q => ⟨⟨j, rfl⟩, q, by
      rw [Hom.emb_eq (𝟙 X) (e := Emb1.id _) (id_val X j)]
      rfl⟩
    hasSmoothInverse := fun i => by
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = j := Option.some_injective _ hi
      rw [Hom.emb_eq (𝟙 X) (e := Emb1.id _) (id_val X i)]
      exact Emb1.hasSmoothInverse_id _ }

/-- The morphism to a family given by a map of pointed sets and embeddings over it. -/
theorem exists_hom_of_emb (α : Fin X.card → Option (Fin Y.card))
    (e : ∀ i j, α i = some j → Emb1 (X.piece i) (Y.piece j))
    (hd : ∀ i i' j (h : α i = some j) (h' : α i' = some j), i ≠ i' →
      Disjoint (Set.range (e i j h).map) (Set.range (e i' j h').map)) :
    ∃ f : X ⟶ Y, Hom.index f = α ∧ ∀ i j (h : α i = some j), f.1 i = Sum.inr ⟨j, e i j h⟩ := by
  let E : ∀ i j, Option (Emb1 (X.piece i) (Y.piece j)) := fun i j =>
    if h : α i = some j then some (e i j h) else none
  refine ⟨⟨fun i => Slot.ofOption (α i) (E i), Slot.isDisjoint_ofOption α E ?_⟩,
    funext fun i => Slot.index_ofOption _ _ fun j h => ?_, fun i j h => ?_⟩
  · intro i i' j ε ε' hne h h' hε hε'
    simp only [E, dif_pos h, Option.some.injEq] at hε
    simp only [E, dif_pos h', Option.some.injEq] at hε'
    exact hε ▸ hε' ▸ hd i i' j h h' hne
  · simp only [E, dif_pos h]
    exact Option.some_ne_none _
  · change Slot.ofOption (α i) (E i) = _
    conv_lhs => arg 1; rw [h]
    exact Slot.ofOption_some_of_eq_some (dif_pos h)

/-- Embeddings that make the members of `Y` unions of the members of `X` over them give an exact
morphism. -/
theorem exists_isExact_of_isUnion (α : Fin X.card → Option (Fin Y.card))
    (e : ∀ j (i : {i // α i = some j}), Emb1 (X.piece i) (Y.piece j))
    (he : ∀ j, Emb1.IsUnion (e j)) :
    ∃ f : X ⟶ Y, Hom.index f = α ∧ Hom.IsExact f ∧
      ∀ j (i : {i // α i = some j}), f.1 i = Sum.inr ⟨j, e j i⟩ := by
  obtain ⟨f, hf, hfe⟩ := exists_hom_of_emb (X := X) (Y := Y) α (fun i j h => e j ⟨i, h⟩)
    fun i i' j h h' hne => (he j).disjoint ⟨i, h⟩ ⟨i', h'⟩ fun hii => hne (congrArg Subtype.val hii)
  subst hf
  refine ⟨f, rfl, fun j => ?_, fun j i => hfe i j i.2⟩
  convert he j using 1
  funext i
  exact Hom.emb_eq f (hfe i j i.2)

/-- Over every map of pointed sets there is an exact morphism out of every family, to a family
of framed manifolds. -/
theorem exists_isExact (X : FrFam.{w} n) {k : ℕ} (α : Fin X.card → Option (Fin k)) :
    ∃ (U : Fin k → FramedManifold n) (f : X ⟶ of fun j => Sum.inr (U j)),
      Hom.index f = α ∧ Hom.IsExact f := by
  choose U e he using fun j : Fin k => exists_isUnion fun i : {i // α i = some j} => X.piece i.1
  obtain ⟨f, hf, hfex, -⟩ := exists_isExact_of_isUnion (X := X)
    (Y := of fun j => (Sum.inr (U j) : Piece n)) α e he
  exact ⟨U, f, hf, hfex⟩

theorem continuous_slot (i : Fin X.card) : Continuous fun f : X ⟶ Y => f.1 i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_emb {T : Type*} [TopologicalSpace T] {x : T → (X ⟶ Y)} (hx : Continuous x)
    {i : Fin X.card} {j : Fin Y.card} (h : ∀ t, Hom.index (x t) i = some j) :
    Continuous fun t => Hom.emb (x t) (h t) := by
  refine (show IsEmbedding fun e : Emb1 (X.piece i) (Y.piece j) =>
    (Sum.inr ⟨j, e⟩ : Slot (X.piece i) Y) from
      IsEmbedding.inr.comp IsEmbedding.sigmaMk).continuous_iff.2 ?_
  exact ((continuous_slot i).comp hx).congr fun t => Hom.emb_spec (x t) (h t)

variable {f : X ⟶ Y}

/-- Morphisms out of the source of an exact morphism with index maps through its index map
factor through it, continuously in a parameter. -/
theorem Hom.IsExact.exists_comp_eq (hf : Hom.IsExact f) {T : Type*} [TopologicalSpace T]
    (x : T → (X ⟶ Z)) (hx : Continuous x) (β : Fin Y.card → Option (Fin Z.card))
    (hidx : ∀ t i, Hom.index (x t) i = (Hom.index f i).bind β) :
    ∃ y : T → (Y ⟶ Z), Continuous y ∧ (∀ t, Hom.index (y t) = β) ∧ ∀ t, f ≫ y t = x t := by
  have hxi : ∀ {j q}, β j = some q → ∀ (i : {i // Hom.index f i = some j}) t,
      Hom.index (x t) i.1 = some q := fun {j q} hq i t => by
    rw [hidx, i.2, Option.bind_some, hq]
  have hgd : ∀ {j q} (hq : β j = some q) (t : T) (i i' : {i // Hom.index f i = some j}),
      i ≠ i' → Disjoint (Set.range (Hom.emb (x t) (hxi hq i t)).map)
        (Set.range (Hom.emb (x t) (hxi hq i' t)).map) := fun {j q} hq t i i' hne =>
    (x t).2 _ _ q _ _ (fun h => hne (Subtype.ext h)) (Hom.emb_spec _ _) (Hom.emb_spec _ _)
  let E : T → ∀ j q, β j = some q → Emb1 (Y.piece j) (Z.piece q) := fun t j q hq =>
    (hf j).glue (fun i => Hom.emb (x t) (hxi hq i t)) (hgd hq t)
  choose y hyi hye using fun t => exists_hom_of_emb (X := Y) (Y := Z) β (E t)
    fun j j' q hq hq' hne => by
      rw [Emb1.IsUnion.range_glue, Emb1.IsUnion.range_glue]
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      intro i' i
      refine (x t).2 _ _ q _ _ (fun hii => hne ?_) (Hom.emb_spec _ _) (Hom.emb_spec _ _)
      exact Option.some_injective _ (i.2.symm.trans ((congrArg _ hii).trans i'.2))
  refine ⟨y, Continuous.subtype_mk (continuous_pi fun j => ?_) _, hyi, fun t => ?_⟩
  · rcases hq : β j with _ | q
    · exact (continuous_const (y := (Sum.inl PUnit.unit : Slot (Y.piece j) Z))).congr fun t =>
        (Hom.eq_inl_of_index (y t) (by rw [hyi]; exact hq)).symm
    · exact ((show Continuous fun e : Emb1 (Y.piece j) (Z.piece q) =>
        (Sum.inr ⟨q, e⟩ : Slot (Y.piece j) Z) from continuous_inr.comp continuous_sigmaMk).comp
          ((hf j).continuous_glue
        (fun t i => Hom.emb (x t) (hxi hq i t)) (hgd hq)
          fun i => continuous_emb hx fun t => hxi hq i t)).congr fun t => (hye t j q hq).symm
  · refine Subtype.ext (funext fun i => ?_)
    rw [comp_val]
    rcases hj : Hom.index f i with _ | j
    · rw [Hom.eq_inl_of_index f hj, Slot.comp_inl]
      exact (Hom.eq_inl_of_index (x t) (by rw [hidx, hj]; rfl)).symm
    · rw [Hom.emb_spec f hj]
      rcases hq : β j with _ | q
      · refine (Slot.comp_inr_inl _ j _ (Hom.eq_inl_of_index (y t) (by rw [hyi]; exact hq))).trans ?_
        exact (Hom.eq_inl_of_index (x t) (by rw [hidx, hj]; exact hq)).symm
      · refine (Slot.comp_inr_inr _ j _ (hye t j q hq)).trans ?_
        rw [Hom.emb_spec (x t) (hxi hq ⟨i, hj⟩ t)]
        exact congrArg (fun ε => (Sum.inr ⟨q, ε⟩ : Slot (X.piece i) Z))
          ((hf j).glue_comp (fun i => Hom.emb (x t) (hxi hq i t)) (hgd hq t) ⟨i, hj⟩)

/-- Two morphisms out of the target of an exact morphism with one index map are equal if their
composites with it are. -/
theorem Hom.IsExact.hom_ext (hf : Hom.IsExact f) {y y' : Y ⟶ Z}
    (hidx : Hom.index y = Hom.index y') (h : f ≫ y = f ≫ y') : y = y' := by
  refine Subtype.ext (funext fun j => ?_)
  rcases hq : Hom.index y j with _ | q
  · rw [Hom.eq_inl_of_index y hq, Hom.eq_inl_of_index y' (hidx ▸ hq)]
  · have hq' : Hom.index y' j = some q := hidx ▸ hq
    rw [Hom.emb_spec y hq, Hom.emb_spec y' hq']
    refine congrArg (fun ε => (Sum.inr ⟨q, ε⟩ : Slot (Y.piece j) Z)) ?_
    have key : ∀ i : {i // Hom.index f i = some j},
        (Hom.emb y hq).comp (Hom.emb f i.2) = (Hom.emb y' hq').comp (Hom.emb f i.2) := by
      intro i
      have e := congrArg (fun F : X ⟶ Z => F.1 i.1) h
      simp only [comp_val] at e
      rw [Hom.emb_spec f i.2, Slot.comp_inr_inr y.1 j _ (Hom.emb_spec y hq),
        Slot.comp_inr_inr y'.1 j _ (Hom.emb_spec y' hq')] at e
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2
    have hd : ∀ i i' : {i // Hom.index f i = some j}, i ≠ i' →
        Disjoint (Set.range ((Hom.emb y' hq').comp (Hom.emb f i.2)).map)
          (Set.range ((Hom.emb y' hq').comp (Hom.emb f i'.2)).map) := by
      intro i i' hne
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
      exact Set.disjoint_left.1 (Hom.disjoint_emb f i i' hne) ⟨p, rfl⟩
        ⟨p', (Hom.emb y' hq').injective_map hp⟩
    exact ((hf j).eq_glue _ hd _ key).trans ((hf j).eq_glue _ hd _ fun _ => rfl).symm

/-- The morphism at a point of a composite of simplices is the composite of the morphisms. -/
theorem simplexMap_sComp {d : SimplexCategoryᵒᵖ} (x : (SimplicialCategory.sHom X Y).obj d)
    (y : (SimplicialCategory.sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    simplexMap (CoherentNerve.sComp x y) t = simplexMap x t ≫ simplexMap y t := by
  have hc : SimplicialCategory.sHomComp X Y Z =
      Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)) ≫
        TopCat.toSSet.map (eComp TopCat X Y Z) := rfl
  set w' := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w' = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w' = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Z)) d
    ((SimplicialCategory.sHomComp X Y Z).app d (x, y)) t = _
  rw [hc]
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w' t) = _
  rw [← h1, ← h2]
  rfl

/-- A simplex of morphisms lies over `β` exactly when each of its morphisms has index map
`β`. -/
theorem over_indexFunctor_iff (β : (indexFunctor.{w} n).obj X ⟶ (indexFunctor.{w} n).obj Y)
    {d : SimplexCategoryᵒᵖ} (x : (SimplicialCategory.sHom X Y).obj d) :
    CoherentNerve.Over (indexFunctor.{w} n) β x ↔ ∀ t, Hom.index (simplexMap x t) = β := by
  have hv : ∀ i : Fin (d.unop.len + 1),
      (indexFunctor.{w} n).map ((SimplicialCategory.homEquiv' X Y).symm
        ((SimplicialCategory.sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
      Hom.index (simplexMap x (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) default)) :=
    fun i => by
      rw [homEquiv'_symm_eq]
      rfl
  constructor
  · intro h t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    refine (((isLocallyConstant_hom_index X Y).comp_continuous
        (simplexMap x).continuous).apply_eq_of_preconnectedSpace t
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default)).trans ?_
    exact (hv 0).symm.trans (h 0)
  · intro h i
    rw [hv i]
    exact h _

/-- An exact morphism is strictly coCartesian. -/
theorem Hom.IsExact.isStrictlyCoCartesian (hf : Hom.IsExact f) :
    CoherentNerve.IsStrictlyCoCartesian (indexFunctor.{w} n) f := by
  intro Z β d x hx
  obtain ⟨y, hy, hyi, hyc⟩ := hf.exists_comp_eq (fun t => simplexMap x t) (simplexMap x).continuous
    β fun t i => congrFun ((over_indexFunctor_iff _ x).1 hx t) i
  let Yx := (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d).symm ⟨y, hy⟩
  have hYx : ∀ t, simplexMap Yx t = y t := fun t => by
    change TopCat.toSSetObjEquiv _ d ((TopCat.toSSetObjEquiv _ d).symm _) t = _
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨Yx, ⟨(over_indexFunctor_iff β _).2 fun t => by rw [hYx]; exact hyi t, ?_⟩, ?_⟩
  · refine (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Z)) d).injective (ContinuousMap.ext fun t => ?_)
    change simplexMap (CoherentNerve.sComp _ _) t = simplexMap x t
    rw [simplexMap_sComp, simplexMap_constSimplex, hYx]
    exact hyc t
  · rintro y' ⟨h1, h2⟩
    refine (TopCat.toSSetObjEquiv (TopCat.of (Y ⟶ Z)) d).injective (ContinuousMap.ext fun t => ?_)
    change simplexMap y' t = simplexMap Yx t
    rw [hYx]
    refine hf.hom_ext (((over_indexFunctor_iff β y').1 h1 t).trans (hyi t).symm) ?_
    rw [hyc t, ← h2, simplexMap_sComp, simplexMap_constSimplex]

end FrFam

namespace FrOp

/-- The edge of an exact morphism is coCartesian: disjoint union is the tensor product of framed
manifolds. -/
theorem isCoCartesianEdge_of_isExact {X Y : FrFam.{w} n} {f : X ⟶ Y}
    (hf : FrFam.Hom.IsExact f) :
    IsCoCartesianEdge (proj.{w} n) ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  have : ∀ a b : FrFam.{w} n, SSet.KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (FrFam.indexFunctor n)
    (FrFam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) f
    hf.isStrictlyCoCartesian

end FrOp

end FactorizationHomology
