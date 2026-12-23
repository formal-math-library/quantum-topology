import Canon.InfinityCat.FinPointedSmash
import Canon.Lemmas.ChainFactorization.CubeProduct

/-!
# Products of little intervals with families of unions of cubes

The product of a little interval with a little `d`-cube is a little `(d + 1)`-cube.  For a grid
of intervals in `(-1, 1)` and a family of unions of `d`-cubes this gives a family of unions of
`(d + 1)`-cubes, one member for each pair of an interval and a member.

## Main definitions

* `ChainFactorization.consRect σ ρ`, `ChainFactorization.consEmb σ e he`: the product of an
  interval map with a rectilinear map of the cube and with an embedding of cubes in cubes.
* `ChainFactorization.prodPiece σ e he`: the product of an interval map with a rectilinear
  embedding of unions of cubes.
* `ChainFactorization.prodFam N X`, `ChainFactorization.prodHom γ f hf`: products of grids with
  families and of their morphisms.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology

noncomputable section

namespace ChainFactorization

variable {d : ℕ}

/-! ### Products of rectilinear maps -/

/-- The product of a rectilinear map of the interval with one of the `d`-cube, the interval in
the first coordinate. -/
def consRect (σ : RectMap 1) (ρ : RectMap d) : RectMap (d + 1) :=
  ⟨(Fin.cons (σ.scale 0) ρ.scale, Fin.cons (σ.shift 0) ρ.shift), fun i => by
    cases i using Fin.cases with
    | zero => exact σ.2 0
    | succ i => exact ρ.2 i⟩

/-- The product of two composites is the composite of the products. -/
theorem consRect_comp (σ σ' : RectMap 1) (ρ ρ' : RectMap d) :
    consRect (σ.comp σ') (ρ.comp ρ') = (consRect σ ρ).comp (consRect σ' ρ') :=
  RectMap.ext
    (funext fun i => by cases i using Fin.cases <;> simp [consRect, RectMap.scale, RectMap.comp])
    (funext fun i => by
      cases i using Fin.cases <;> simp [consRect, RectMap.scale, RectMap.shift, RectMap.comp])

/-- The product of the two identities is the identity. -/
theorem consRect_one : consRect (RectMap.one : RectMap 1) (RectMap.one : RectMap d) = RectMap.one :=
  RectMap.ext
    (funext fun i => by cases i using Fin.cases <;> simp [consRect, RectMap.scale, RectMap.one])
    (funext fun i => by cases i using Fin.cases <;> simp [consRect, RectMap.shift, RectMap.one])

/-- The product depends continuously on the map of the cube. -/
theorem continuous_consRect (σ : RectMap 1) :
    Continuous fun ρ : RectMap d => consRect σ ρ := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact Continuous.finCons continuous_const RectMap.continuous_scale
  · exact Continuous.finCons continuous_const RectMap.continuous_shift

/-- The first coordinate of a point of the `(d + 1)`-cube. -/
def headPt (y : Cube (d + 1)) : Cube 1 := ⟨fun _ => y.1 0, fun _ => y.2 0⟩

/-- The other coordinates of a point of the `(d + 1)`-cube. -/
def tailPt (y : Cube (d + 1)) : Cube d := ⟨Fin.tail y.1, fun i => y.2 i.succ⟩

/-- A point of the cube is determined by its first and its other coordinates. -/
theorem eq_of_headPt_tailPt {y y' : Cube (d + 1)} (h₀ : headPt y = headPt y')
    (h₁ : tailPt y = tailPt y') : y = y' :=
  Subtype.ext (funext fun i => by
    cases i using Fin.cases with
    | zero => exact congrFun (congrArg Subtype.val h₀) 0
    | succ i => exact congrFun (congrArg Subtype.val h₁) i)

/-- The first coordinate of the image under a product. -/
theorem headPt_consRect (σ : RectMap 1) (ρ : RectMap d) (y : Cube (d + 1)) :
    headPt ((consRect σ ρ).apply y) = σ.apply (headPt y) :=
  Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)

/-- The other coordinates of the image under a product. -/
theorem tailPt_consRect (σ : RectMap 1) (ρ : RectMap d) (y : Cube (d + 1)) :
    tailPt ((consRect σ ρ).apply y) = ρ.apply (tailPt y) :=
  Subtype.ext (funext fun _ => rfl)

variable {k l : ℕ}

/-! ### The product of an interval map with an embedding of pieces -/

/-- The product of an interval map with a rectilinear embedding is injective. -/
theorem injective_consRect (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (he : e.IsRect) :
    Function.Injective (rectMap (rectTarget e) fun c => consRect σ (rectPart e he c)) := by
  intro p q h
  obtain ⟨hc, hy⟩ := Prod.mk.inj h
  have h₁ := congrArg tailPt hy
  have h₀ := congrArg headPt hy
  simp only [tailPt_consRect, headPt_consRect] at h₀ h₁
  have key : e.map (p.1, tailPt p.2) = e.map (q.1, tailPt q.2) := by
    rw [map_eq_rectPart e he, map_eq_rectPart e he]
    exact Prod.ext hc h₁
  obtain ⟨hp, ht⟩ := Prod.mk.inj (e.injective_map key)
  exact Prod.ext hp (eq_of_headPt_tailPt (σ.apply_injective h₀) ht)

/-- The product of an interval map with a rectilinear embedding of cubes in cubes. -/
def consEmb (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l)) (he : e.IsRect) :
    Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l) :=
  ofRectData (rectTarget e) (fun c => consRect σ (rectPart e he c)) (injective_consRect σ e he)

/-- The product on points: the first coordinate is moved by the interval map and the others by
the embedding. -/
theorem consEmb_map_apply (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (he : e.IsRect) (p : Fin k × Cube (d + 1)) :
    (consEmb σ e he).map p = (rectTarget e p.1, (consRect σ (rectPart e he p.1)).apply p.2) :=
  rfl

/-- The product with a rectilinear embedding of cubes is rectilinear. -/
theorem isRect_consEmb (σ : RectMap 1) (e : Emb1 (Sum.inl k : Piece d) (Sum.inl l))
    (he : e.IsRect) : (consEmb σ e he).IsRect := by
  unfold consEmb
  exact isRect_ofRectData _ _ _

/-! ### The product with an embedding of pieces -/

/-- The number of cubes of a piece.  A manifold, which is no union of cubes, is given none; it
is not the source or target of a rectilinear embedding. -/
@[reducible] def cubeCount {n : ℕ} : Piece n → ℕ := Sum.elim id fun _ => 0

/-- The product of a little interval with a rectilinear embedding of pieces, which are unions
of cubes: the embedding of the unions of cubes of one dimension more, with the same numbers of
cubes, that sends the cube `c` into the cube into which the embedding sends `c`, by the map
`(t, y) ↦ (σ t, ρ y)`, `ρ` being the rectilinear map of the embedding on `c`, and that carries
the paths of diagonal matrices which these maps determine.

See more: lurie-ha p.768
Convention: the component f_j × f'_j' of ρ(α, β) in Construction 5.1.2.1 (2) for k = 1, with one interval in one and unions of cubes in unions, as in the envelope; the whole morphism is prodHom; the interval is the first coordinate; no rectilinear embedding touches a manifold, so only cubes occur. -/
def prodPiece (σ : RectMap 1) : ∀ {P Q : Piece d} (e : Emb1 P Q), e.IsRect →
    Emb1 (Sum.inl (cubeCount P) : Piece (d + 1)) (Sum.inl (cubeCount Q))
  | Sum.inl _, Sum.inl _, e, he => consEmb σ e he
  | Sum.inl _, Sum.inr _, _, he => he.elim
  | Sum.inr _, _, _, he => he.elim

/-! ### The interval maps of a morphism of grids -/

/-- The rectilinear map of the interval that describes the box of a cell inside that of
another. -/
def gridRel (g g' : CubeGrid.{w} 1) (i : Fin (DeltaN.numCells g.shape))
    (i' : Fin (DeltaN.numCells g'.shape)) : RectMap 1 :=
  RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i')

/-! ### Products of families -/

/-- The product of `N` intervals with a family: a union of cubes for every pair of an interval
and a member, the pairs in lexicographic order, as many cubes as the member has.  The product
is meant for families of unions of cubes; a member that is a manifold gives no cube. -/
abbrev prodFam (N : ℕ) (X : FrFam.{w} d) : FrFam.{w} (d + 1) :=
  FrFam.of fun z : Fin (N * X.card) => Sum.inl (cubeCount (X.piece (finProdFinEquiv.symm z).2))

variable {g g' g'' : CubeGrid.{w} 1} {X Y Z : FrFam.{w} d}

/-- The index map of a product morphism: the smash product of those of the factors. -/
def prodIndex (γ : g ⟶ g') (f : X ⟶ Y) :
    Fin (DeltaN.numCells g.shape * X.card) → Option (Fin (DeltaN.numCells g'.shape * Y.card)) :=
  FinPtd.smash.{w}.map ((Grid.cells.map γ, (FrFam.indexFunctor d).map f) :
    (Grid.cells.obj g, (FrFam.indexFunctor d).obj X) ⟶
      (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y))

/-- A pair goes to a pair exactly when both components go there. -/
theorem prodIndex_eq_some {γ : g ⟶ g'} {f : X ⟶ Y}
    {z : Fin (DeltaN.numCells g.shape * X.card)} {z' : Fin (DeltaN.numCells g'.shape * Y.card)}
    (h : prodIndex γ f z = some z') :
    Grid.cells.map γ (finProdFinEquiv.symm z).1 = some (finProdFinEquiv.symm z').1 ∧
      (f.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 := by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  have e := Equiv.symm_apply_apply finProdFinEquiv (a, b)
  exact ⟨ha.trans (congrArg some (congrArg Prod.fst e).symm),
    hb'.trans (congrArg some (congrArg Prod.snd e).symm)⟩

open Classical in
/-- The embedding of the pair `z` in the pair `z'` under a product morphism, where there is
one. -/
def prodData (g g' : CubeGrid.{w} 1) (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f)
    (z : Fin (DeltaN.numCells g.shape * X.card)) (z' : Fin (DeltaN.numCells g'.shape * Y.card)) :
    Option (Emb1 ((prodFam (DeltaN.numCells g.shape) X).piece z)
      ((prodFam (DeltaN.numCells g'.shape) Y).piece z')) :=
  if h : (f.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 then
    some (prodPiece (gridRel g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1)
      (slotEmb _ h) (isRect_slotEmb (hf _) h))
  else none

/-- The embedding of the pair `z` in the pair `z'`, where the member of `z` goes to that of
`z'`. -/
theorem prodData_eq (g g' : CubeGrid.{w} 1) {f : X ⟶ Y} (hf : FrFam.Hom.IsRectilinear f)
    {z : Fin (DeltaN.numCells g.shape * X.card)} {z' : Fin (DeltaN.numCells g'.shape * Y.card)}
    (h : (f.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2) :
    prodData g g' f hf z z' =
      some (prodPiece (gridRel g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1)
        (slotEmb _ h) (isRect_slotEmb (hf _) h)) :=
  dif_pos h

/-- The slots of a product morphism have disjoint images. -/
theorem isDisjoint_prodData (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    FrFam.Slot.IsDisjoint (X := prodFam (DeltaN.numCells g.shape) X)
      (Y := prodFam (DeltaN.numCells g'.shape) Y)
      fun z => FrFam.Slot.ofOption (prodIndex γ f z) (prodData g g' f hf z) := by
  refine FrFam.Slot.isDisjoint_ofOption (X := prodFam (DeltaN.numCells g.shape) X)
    (Y := prodFam (DeltaN.numCells g'.shape) Y) _ _ fun z₁ z₂ z' ε ε' hne h₁ h₂ he he' => ?_
  obtain ⟨ha₁, hb₁⟩ := prodIndex_eq_some h₁
  obtain ⟨ha₂, hb₂⟩ := prodIndex_eq_some h₂
  obtain rfl := Option.some_injective _ ((prodData_eq g g' hf hb₁).symm.trans he)
  obtain rfl := Option.some_injective _ ((prodData_eq g g' hf hb₂).symm.trans he')
  rw [Set.disjoint_left]
  rintro _ ⟨⟨c₁, y₁⟩, rfl⟩ ⟨⟨c₂, y₂⟩, hy⟩
  have hkey : ∀ {P Q R : Piece d} (σ σ' : RectMap 1) (e : Emb1 P R) (e' : Emb1 Q R)
      (he : e.IsRect) (he' : e'.IsRect) (p : Fin (cubeCount P) × Cube (d + 1))
      (q : Fin (cubeCount Q) × Cube (d + 1)),
      (prodPiece σ e he).map p = (prodPiece σ' e' he').map q →
        σ.apply (headPt p.2) = σ'.apply (headPt q.2) ∧
          ¬ Disjoint (Set.range e.map) (Set.range e'.map) := by
    intro P Q R σ σ' e e' he he' p q h
    match P, Q, R, e, e', he, he', p, q, h with
    | Sum.inr _, _, _, _, _, he, _, _, _, _ => exact he.elim
    | Sum.inl _, Sum.inr _, _, _, _, _, he', _, _, _ => exact he'.elim
    | Sum.inl _, Sum.inl _, Sum.inr _, _, _, he, _, _, _, _ => exact he.elim
    | Sum.inl _, Sum.inl _, Sum.inl _, e, e', he, he', p, q, h =>
      rw [show (prodPiece σ e he).map p = _ from consEmb_map_apply σ e he p,
        show (prodPiece σ' e' he').map q = _ from consEmb_map_apply σ' e' he' q] at h
      obtain ⟨hc, hy⟩ := Prod.mk.inj h
      have h₁ := congrArg tailPt hy
      have h₀ := congrArg headPt hy
      simp only [tailPt_consRect, headPt_consRect] at h₀ h₁
      refine ⟨h₀, fun hd => Set.disjoint_left.1 hd ⟨(p.1, tailPt p.2), rfl⟩
        ⟨(q.1, tailPt q.2), ?_⟩⟩
      have hm : (rectTarget e' q.1, (rectPart e' he' q.1).apply (tailPt q.2)) =
          (rectTarget e p.1, (rectPart e he p.1).apply (tailPt p.2)) := Prod.ext hc.symm h₁.symm
      exact ((map_eq_rectPart e' he' q.1 (tailPt q.2)).trans hm).trans
        (map_eq_rectPart e he p.1 (tailPt p.2)).symm
  obtain ⟨hσ, hd⟩ := hkey _ _ _ _ _ _ _ _ hy.symm
  by_cases hi : (finProdFinEquiv.symm z₁).1 = (finProdFinEquiv.symm z₂).1
  · have hm : (finProdFinEquiv.symm z₁).2 ≠ (finProdFinEquiv.symm z₂).2 := fun hm =>
      hne (finProdFinEquiv.symm.injective (Prod.ext hi hm))
    exact hd (f.2 _ _ _ _ _ hm (eq_slotEmb _ hb₁) (eq_slotEmb _ hb₂))
  · refine Set.disjoint_left.1 (CubeGrid.boxEmb_disjoint γ ha₁ ha₂ hi)
      ⟨(0, headPt y₁), rfl⟩ ⟨(0, headPt y₂), ?_⟩
    exact Prod.ext rfl hσ.symm

/-- The product of a morphism `γ : g ⟶ g'` of grids of intervals with a rectilinear morphism
`f : X ⟶ Y` of families of unions of cubes: from the family with a member for each pair
`(i, a)` of an interval of `g` and a member of `X` to that of `g'` and `Y`, sending `(i, a)` to
`(γ i, f a)` by the product of the map that describes the interval `i` inside `γ i` with the
embedding of `f`, and to the base point where `γ` or `f` does.  The morphisms of grids are the
planar form of the operad of little intervals; not every configuration of little intervals is
one of them.

See more: lurie-ha p.768
See more: lurie-ha p.759
See more: lurie-ha p.463
Convention: Construction 5.1.2.1 for k = 1, tE⊗_1 in planar form Δ^op (Ex. 5.1.0.7, Prop. 4.1.2.11): α is a morphism of grids of intervals in their order, with no common end, dropped only at the ends; unions of cubes for cubes; lexicographic pairs; outside the domain, pairs with a manifold get zero cubes. -/
def prodHom (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    prodFam (DeltaN.numCells g.shape) X ⟶ prodFam (DeltaN.numCells g'.shape) Y :=
  (⟨fun z => FrFam.Slot.ofOption (prodIndex γ f z) (prodData g g' f hf z),
    isDisjoint_prodData γ f hf⟩ : FrFam.Hom _ _)

end ChainFactorization
