import Canon.HigherFusion.Ribbon.Proofs.IsoNerveData
import Canon.HigherFusion.Ribbon.Proofs.PlaceClasses
import Canon.HigherFusion.Ribbon.Directions
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Tangle.FramedCategory

/-!
# The levels of the space of tangles read as framed tangles

At fixed numbers of intervals in the two horizontal directions the space of tangles is a
simplicial space.  At a vertex of a level, a vertex of the simplex and an interval of heights
select a vertex of the level `0`; each of these has a configuration and a straightening, and two
of them, the second not lower, are joined by one class of framed tangles.  These classes give
level data with values in the category of framed tangles.

## Main definitions

* `HigherFusion.Ribbon.tangleColumn`: the simplicial space.
* `HigherFusion.Ribbon.endWord`: the word of a vertex of the level `0`.
* `HigherFusion.Ribbon.IsPlaceHom`: the class between two of the selected vertices.
* `HigherFusion.Ribbon.tangleLevelData`: the level data.

## Main results

* `HigherFusion.Ribbon.IsPlaceHom.comp`, `HigherFusion.Ribbon.IsPlaceHom.eq_id`,
  `HigherFusion.Ribbon.IsPlaceHom.of_spatial`, `HigherFusion.Ribbon.IsPlaceHom.of_reindex`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.Ribbon

variable {a b n n' : SimplexCategory} {l m : ℕ}

/-- The multi-index of the levels of a column. -/
abbrev columnIndex (a b n : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (a, (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n))

/-- The numbers of intervals of the levels of a column. -/
abbrev columnLevel (a b n : SimplexCategory) : Fin 3 → ℕ := fun i => (columnIndex a b n i).len

/-- The tangles with fixed numbers of intervals in the horizontal directions, as a simplicial
space. -/
def tangleColumn (a b : SimplexCategory) : SimplicialObject SSet.{0} :=
  ((firstDirection OrientedTang b).obj (op a)).slice 0 (zeroIndex 1)

/-- The selection of intervals of an operator of heights. -/
abbrev heightSelect (a b : SimplexCategory) (g : n' ⟶ n) :
    ∀ i : Fin 3, Fin (columnLevel a b n' i + 1) →o Fin (columnLevel a b n i + 1) := fun i =>
  (((consFunctor 2).map ((𝟙 a, (consFunctor 1).map ((𝟙 b, (sliceFunctor 0 (zeroIndex 1)).map g) :
    (b, (sliceFunctor 0 (zeroIndex 1)).obj n') ⟶ (b, (sliceFunctor 0 (zeroIndex 1)).obj n))) :
    (a, (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n')) ⟶
      (a, (consFunctor 1).obj (b, (sliceFunctor 0 (zeroIndex 1)).obj n)))) i).toOrderHom

/-- An operator of heights keeps the frames. -/
theorem keepsFrame_heightSelect (g : n' ⟶ n) : KeepsFrame (heightSelect a b g) := fun j => by
  fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The place of a vertex and an interval of heights. -/
def placeVertex (σ : OrientedTangSimplex (columnLevel a b n) l) (v : Fin (l + 1))
    (i : Fin (n.len + 1)) : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0 :=
  (σ.spatial fun _ : Fin 1 => v).reindex (heightSelect a b (SimplexCategory.const ⦋0⦌ n i))

/-- Selections compose. -/
theorem reindex_heightSelect {n'' : SimplexCategory} (g : n' ⟶ n) (h : n'' ⟶ n')
    (σ : OrientedTangSimplex (columnLevel a b n) l) :
    (σ.reindex (heightSelect a b g)).reindex (heightSelect a b h) =
      σ.reindex (heightSelect a b (h ≫ g)) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((tangleColumn a b).map_comp g.op h.op) (op (SimplexCategory.mk l))) σ).symm

/-- Selecting all intervals changes nothing. -/
theorem reindex_heightSelect_id (σ : OrientedTangSimplex (columnLevel a b n) l) :
    σ.reindex (heightSelect a b (𝟙 n)) = σ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app ((tangleColumn a b).map_id (op n)) (op (SimplexCategory.mk l))) σ

/-- The places of a pullback. -/
theorem placeVertex_spatial (f : Fin (m + 1) → Fin (l + 1))
    (σ : OrientedTangSimplex (columnLevel a b n) l) (v : Fin (m + 1)) (i : Fin (n.len + 1)) :
    placeVertex (σ.spatial f) v i = placeVertex σ (f v) i := by
  rw [placeVertex, placeVertex, ← OrientedTangSimplex.spatial_comp]
  rfl

/-- The places of a selection. -/
theorem placeVertex_reindex (g : n' ⟶ n) (σ : OrientedTangSimplex (columnLevel a b n) l)
    (v : Fin (l + 1)) (i : Fin (n'.len + 1)) :
    placeVertex (σ.reindex (heightSelect a b g)) v i = placeVertex σ v (g.toOrderHom i) := by
  rw [placeVertex, placeVertex, OrientedTangSimplex.spatial_reindex, reindex_heightSelect,
    SimplexCategory.const_comp]

/-- A configuration and a straightening at a vertex of the level `0`. -/
structure EndData (x : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0) where
  /-- The number of points. -/
  card : ℕ
  /-- The configuration. -/
  config : PointConfig card
  hasConfig : HasConfig x (ExtSimplex.vertex 0) 0 config
  /-- The straightening. -/
  straightening : Straightening config

/-- Such data exist at every vertex. -/
theorem nonempty_endData (x : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0) :
    Nonempty (EndData x) := by
  obtain ⟨m, P, hP⟩ := exists_hasConfig x (ExtSimplex.vertex 0) 0
  obtain ⟨S⟩ := P.exists_straightening
  exact ⟨⟨m, P, hP, S⟩⟩

/-- The chosen data. -/
def endData (x : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0) : EndData x :=
  (nonempty_endData x).some

/-- The word of a vertex of the level `0`. -/
abbrev endWord (x : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0) : TangleB.FT :=
  (endData x).straightening.word

/-- The configuration at a place of a simplex. -/
theorem hasConfig_placeVertex (σ : OrientedTangSimplex (columnLevel a b n) l) (v : Fin (l + 1))
    (i : Fin (n.len + 1)) :
    HasConfig σ (ExtSimplex.vertex v) i (endData (placeVertex σ v i)).config := by
  have h := ((endData (placeVertex σ v i)).hasConfig.of_reindex
    (keepsFrame_heightSelect _)).of_spatial
  rw [ExtSimplex.map_vertex] at h
  exact h

/-- The class `f` joins the vertices `x` and `y` at two places of a simplex. -/
def IsPlaceHom (σ : OrientedTangSimplex (columnLevel a b n) l) (v w : Fin (l + 1))
    (i j : Fin (n.len + 1)) (x y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0)
    (f : endWord x ⟶ endWord y) : Prop :=
  placeVertex σ v i = x ∧ placeVertex σ w j = y ∧ i ≤ j ∧
    JoinsPlaces σ (ExtSimplex.vertex v) (ExtSimplex.vertex w) i j (endData x).straightening
      (endData y).straightening f

namespace IsPlaceHom

variable {σ : OrientedTangSimplex (columnLevel a b n) l} {v w z : Fin (l + 1)}
  {i j j' : Fin (n.len + 1)} {x y y' : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0}

/-- Two places are joined by a class. -/
theorem exists_of (hx : placeVertex σ v i = x) (hy : placeVertex σ w j = y) (hij : i ≤ j) :
    ∃ f, IsPlaceHom σ v w i j x y f := by
  subst hx hy
  obtain ⟨f, hf⟩ := (hasConfig_placeVertex σ v i).exists_joinsPlaces hij
    (hasConfig_placeVertex σ w j) (endData (placeVertex σ v i)).straightening
    (endData (placeVertex σ w j)).straightening
  exact ⟨f, rfl, rfl, hij, hf⟩

/-- They are joined by one class. -/
theorem unique {f f' : endWord x ⟶ endWord y} (h : IsPlaceHom σ v w i j x y f)
    (h' : IsPlaceHom σ v w i j x y f') : f = f' :=
  h.2.2.2.unique h'.2.2.2

/-- The classes compose. -/
theorem comp {f : endWord x ⟶ endWord y} (h : IsPlaceHom σ v w i j x y f)
    {g : endWord y ⟶ endWord y'} (h' : IsPlaceHom σ w z j j' y y' g) :
    IsPlaceHom σ v z i j' x y' (f ≫ g) :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.comp h.2.2.1 h'.2.2.1 h'.2.2.2⟩

/-- The class from a place to itself is the identity. -/
theorem eq_id {f : endWord x ⟶ endWord x} (h : IsPlaceHom σ v v i i x x f) : f = 𝟙 _ :=
  h.2.2.2.eq_strands

/-- The classes of a pullback. -/
theorem of_spatial {φ : Fin (m + 1) → Fin (l + 1)} {v w : Fin (m + 1)}
    {f : endWord x ⟶ endWord y} (h : IsPlaceHom (σ.spatial φ) v w i j x y f) :
    IsPlaceHom σ (φ v) (φ w) i j x y f := by
  refine ⟨(placeVertex_spatial φ σ v i).symm.trans h.1,
    (placeVertex_spatial φ σ w j).symm.trans h.2.1, h.2.2.1, ?_⟩
  have := JoinsPlaces.of_spatial h.2.2.2
  rwa [ExtSimplex.map_vertex, ExtSimplex.map_vertex] at this

/-- The classes of a selection. -/
theorem of_reindex {g : n' ⟶ n} {i j : Fin (n'.len + 1)} {f : endWord x ⟶ endWord y}
    (h : IsPlaceHom (σ.reindex (heightSelect a b g)) v w i j x y f) :
    IsPlaceHom σ v w (g.toOrderHom i) (g.toOrderHom j) x y f :=
  ⟨(placeVertex_reindex g σ v i).symm.trans h.1, (placeVertex_reindex g σ w j).symm.trans h.2.1,
    g.toOrderHom.monotone h.2.2.1,
    h.2.2.2.of_reindex (keepsFrame_heightSelect g) h.2.2.1⟩

end IsPlaceHom

section Data

variable {x y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0}

/-- The ends of an edge of the level `0` are its places. -/
theorem placeVertex_edge (e : SSet.Edge (X := (tangleColumn a b) _⦋0⦌) x y) :
    placeVertex e.edge 0 0 = x ∧ placeVertex e.edge 1 0 = y := by
  have hr : ∀ z : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0,
      z.reindex (heightSelect a b (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) = z := fun z => by
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _]
    exact reindex_heightSelect_id z
  have h : ∀ (v : Fin 2) (z) (k : ⦋0⦌ ⟶ ⦋1⦌), k = SimplexCategory.const ⦋0⦌ ⦋1⦌ v →
      ((tangleColumn a b) _⦋0⦌).map k.op e.edge = z → placeVertex e.edge v 0 = z := by
    rintro v z k rfl rfl
    exact hr _
  exact ⟨h 0 x _ SimplexCategory.δ_one_eq_const e.src_eq,
    h 1 y _ SimplexCategory.δ_zero_eq_const e.tgt_eq⟩

/-- The ends of a vertex of the level `1` are its places. -/
theorem placeVertex_arrow (f : OrientedTangSimplex (columnLevel a b ⦋1⦌) 0) :
    placeVertex f 0 0 = edgeSource (tangleColumn a b) f ∧
      placeVertex f 0 1 = edgeTarget (tangleColumn a b) f := by
  have e : (fun _ : Fin 1 => (0 : Fin 1)) = id := funext fun _ => (Subsingleton.elim _ _)
  rw [placeVertex, placeVertex, e, OrientedTangSimplex.spatial_id]
  exact ⟨rfl, rfl⟩

/-- The class between the ends of an edge, in either order, is unique and the two are inverse. -/
theorem exists_edgeIso (e : SSet.Edge (X := (tangleColumn a b) _⦋0⦌) x y) :
    ∃ φ : endWord x ≅ endWord y, IsPlaceHom e.edge 0 1 0 0 x y φ.hom ∧
      IsPlaceHom e.edge 1 0 0 0 y x φ.inv := by
  obtain ⟨hx, hy⟩ := placeVertex_edge e
  obtain ⟨f, hf⟩ := IsPlaceHom.exists_of hx hy (le_refl 0)
  obtain ⟨g, hg⟩ := IsPlaceHom.exists_of hy hx (le_refl 0)
  exact ⟨⟨f, g, (hf.comp hg).eq_id, (hg.comp hf).eq_id⟩, hf, hg⟩

/-- The isomorphism of an edge. -/
def edgeIso (e : SSet.Edge (X := (tangleColumn a b) _⦋0⦌) x y) : endWord x ≅ endWord y :=
  (exists_edgeIso e).choose

/-- The isomorphism of an edge is the class between its ends. -/
theorem isPlaceHom_edgeIso (e : SSet.Edge (X := (tangleColumn a b) _⦋0⦌) x y) :
    IsPlaceHom e.edge 0 1 0 0 x y (edgeIso e).hom :=
  (exists_edgeIso e).choose_spec.1

/-- The morphism of a vertex of the level `1`. -/
def arrowHom (f : OrientedTangSimplex (columnLevel a b ⦋1⦌) 0)
    (hs : edgeSource (tangleColumn a b) f = x) (ht : edgeTarget (tangleColumn a b) f = y) :
    endWord x ⟶ endWord y :=
  (IsPlaceHom.exists_of ((placeVertex_arrow f).1.trans hs) ((placeVertex_arrow f).2.trans ht)
    (Fin.zero_le _)).choose

/-- The morphism of an arrow is the class between its ends. -/
theorem isPlaceHom_arrowHom (f : OrientedTangSimplex (columnLevel a b ⦋1⦌) 0)
    (hs : edgeSource (tangleColumn a b) f = x) (ht : edgeTarget (tangleColumn a b) f = y) :
    IsPlaceHom f 0 0 0 1 x y (arrowHom f hs ht) :=
  (IsPlaceHom.exists_of ((placeVertex_arrow f).1.trans hs) ((placeVertex_arrow f).2.trans ht)
    (Fin.zero_le _)).choose_spec

end Data

/-- A selection whose operator is constant in vertices of the simplex. -/
theorem IsPlaceHom.of_simplex {σ : OrientedTangSimplex (columnLevel a b n) l}
    {τ : OrientedTangSimplex (columnLevel a b n) m} {φ : Fin (m + 1) → Fin (l + 1)}
    (h : σ.spatial φ = τ) {v w : Fin (m + 1)} {i j : Fin (n.len + 1)}
    {x y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} {f : endWord x ⟶ endWord y}
    (hf : IsPlaceHom τ v w i j x y f) : IsPlaceHom σ (φ v) (φ w) i j x y f := by
  subst h
  exact hf.of_spatial

/-- The class of a face selected from a simplex is a class of the simplex. -/
theorem IsPlaceHom.of_face {σ : OrientedTangSimplex (columnLevel a b n) l}
    {τ : OrientedTangSimplex (columnLevel a b n') l} {g : n' ⟶ n}
    (h : σ.reindex (heightSelect a b g) = τ) {v w : Fin (l + 1)} {i j : Fin (n'.len + 1)}
    {x y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} {f : endWord x ⟶ endWord y}
    (hf : IsPlaceHom τ v w i j x y f) :
    IsPlaceHom σ v w (g.toOrderHom i) (g.toOrderHom j) x y f := by
  subst h
  exact hf.of_reindex

/-- **The level data of tangles** with values in framed tangles. -/
def tangleLevelData (a b : SimplexCategory) : LevelData (tangleColumn a b) TangleB.FT where
  obj x := endWord x
  iso e := edgeIso e
  iso_comp {x y z e e' e''} h := by
    have h₂ := IsPlaceHom.of_simplex (σ := h.simplex)
      (φ := (SimplexCategory.δ (2 : Fin 3)).toOrderHom) h.d₂ (isPlaceHom_edgeIso e)
    have h₀ := IsPlaceHom.of_simplex (σ := h.simplex)
      (φ := (SimplexCategory.δ (0 : Fin 3)).toOrderHom) h.d₀ (isPlaceHom_edgeIso e')
    have h₁ := IsPlaceHom.of_simplex (σ := h.simplex)
      (φ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) h.d₁ (isPlaceHom_edgeIso e'')
    exact (h₂.comp h₀).unique h₁
  hom f hs ht := arrowHom f hs ht
  hom_natural {f f'} ε {x y x' y'} hs ht hs' ht' ex ey hex hey := by
    have h := IsPlaceHom.of_simplex (σ := ε.edge)
      (φ := (SimplexCategory.δ (1 : Fin 2)).toOrderHom) ε.src_eq (isPlaceHom_arrowHom f hs ht)
    have h' := IsPlaceHom.of_simplex (σ := ε.edge)
      (φ := (SimplexCategory.δ (0 : Fin 2)).toOrderHom) ε.tgt_eq (isPlaceHom_arrowHom f' hs' ht')
    have gx := IsPlaceHom.of_face (g := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) hex.symm
      (isPlaceHom_edgeIso ex)
    have gy := IsPlaceHom.of_face (g := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) hey.symm
      (isPlaceHom_edgeIso ey)
    exact (h.comp gy).unique (gx.comp h')
  hom_comp t {x y z} hs₂ ht₂ hs₀ ht₀ hs₁ ht₁ := by
    have h₂ := IsPlaceHom.of_face (σ := t) (g := SimplexCategory.δ (2 : Fin 3)) rfl
      (isPlaceHom_arrowHom _ hs₂ ht₂)
    have h₀ := IsPlaceHom.of_face (σ := t) (g := SimplexCategory.δ (0 : Fin 3)) rfl
      (isPlaceHom_arrowHom _ hs₀ ht₀)
    have h₁ := IsPlaceHom.of_face (σ := t) (g := SimplexCategory.δ (1 : Fin 3)) rfl
      (isPlaceHom_arrowHom _ hs₁ ht₁)
    exact (h₂.comp h₀).unique h₁
  hom_degenerate x hs ht :=
    (IsPlaceHom.of_face (σ := x) (g := SimplexCategory.σ (0 : Fin 1)) rfl
      (isPlaceHom_arrowHom _ hs ht)).eq_id

end HigherFusion.Ribbon
