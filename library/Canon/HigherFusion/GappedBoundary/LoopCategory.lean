/-
Monoidal categories of endomorphisms and braided categories of double loops in multiple simplicial
spaces.
-/
import Canon.HigherCat.HoCat
import Canon.HigherCat.NFold
import Canon.HigherFusion.GappedBoundary.ChainSpaces
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.PathArrow
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Endomorphism categories and categories of double loops

For an object `y` of a higher category the endomorphisms of `y` form a monoidal category under
composition, and for an object `x` the endomorphisms of the identity of `x` form a braided monoidal
category: composition along `x` and composition along the identity of `x` are two compatible
products, and the braiding is their interchange (Eckmann–Hilton). In a multiple simplicial space
composition is recorded by chains, so both structures are read off the spaces of chains of
endomorphisms.

## Main definitions

* `HigherFusion.endChainsMap y φ`: the map of spaces of chains given by a map of simplices.
* `HigherFusion.endChains Y y`: the simplicial object of chains of endomorphisms of `y`.
* `HigherFusion.gridMap X x φ ψ`: the map of grids given by a map of simplices in each index.
* `HigherFusion.EndComparisons Y y B`: the comparisons that exhibit the monoidal category `B` as
  the category of endomorphisms of `y` under composition.
* `HigherFusion.LoopComparisons X x B`: the comparisons that exhibit the braided monoidal category
  `B` as the category of endomorphisms of the identity of `x`.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Chains

variable {n : ℕ} {Y Y' Y'' : NUpleSimplicialSpace.{u} (n + 1)}

/-- The vertices of the image of a simplex under a structure map are vertices of the simplex. -/
theorem map_comp_chainVertices {a b : SimplexCategory} (φ : b ⟶ a) :
    Y.curry.map φ.op ≫ chainVertices Y b =
      chainVertices Y a ≫ Pi.lift fun i => Pi.π _ (φ.toOrderHom i) := by
  refine Pi.hom_ext _ _ fun i => ?_
  simp [chainVertices, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]

/-- The map of spaces of chains given by a map of simplices: the structure map of the
`a`-simplices in the first direction, with the paths of the vertices reindexed. The three faces of a
chain of two endomorphisms are the second one, the composite and the first one
(`HigherFusion.exists_iso_compSpace`). Faces compose two neighbouring endomorphisms or forget an
outer one, degeneracies insert identities. In general the arrow of the image at an edge is the arrow
of the chain at the image of this edge (`HigherFusion.endChainsMap_comp_chainEdge`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.27
See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: it fixes the base object `y`, all vertices of a chain being sent there. -/
def endChainsMap (y : Y.Obj) {a b : SimplexCategory} (φ : b ⟶ a) :
    endChainSpace Y y a ⟶ endChainSpace Y y b :=
  hoPullbackFunctor.map (Y.curry.map φ.op) (𝟙 _) (Pi.lift fun i => Pi.π _ (φ.toOrderHom i))
    (map_comp_chainVertices φ).symm (by refine Pi.hom_ext _ _ fun i => ?_; simp)

variable (Y) in
/-- The simplicial object of chains of endomorphisms of an object `y`: faces compose or forget
endomorphisms and degeneracies insert identities. -/
def endChains (y : Y.Obj) : SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n where
  obj a := endChainSpace Y y a.unop
  map φ := endChainsMap y φ.unop
  map_id a := by
    have h : (Pi.lift fun i => Pi.π (fun _ : Fin (a.unop.len + 1) => Y.curry.obj (op ⦋0⦌)) i) =
        𝟙 _ :=
      Pi.hom_ext _ _ fun i => by simp
    ext j : 2
    refine Eq.trans ?_ (hoPullback.map_id _ _)
    dsimp only [endChainsMap, hoPullbackFunctor.map, endChainSpace, hoPullbackFunctor]
    congr 1
    · simp
    · simp [h]
  map_comp φ ψ := by
    refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
    refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
    · simp
    · simp
    · refine Pi.hom_ext _ _ fun i => ?_
      simp

/-- Structure maps send chains of identities to chains of identities. -/
theorem objMap_endChainsMap_idChain (y : Y.Obj) {a b : SimplexCategory} (φ : b ⟶ a) :
    objMap (endChainsMap y φ) (idChain Y y a) = idChain Y y b := by
  unfold idChain
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((endChainsMap y φ).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [endChainsMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · have h : φ ≫ SimplexCategory.const a ⦋0⦌ 0 = SimplexCategory.const b ⦋0⦌ 0 :=
      Subsingleton.elim _ _
    rw [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, h]
  · exact Category.comp_id _

/-- A chain of length one is an arrow from `y` to `y`. -/
def endChainsOneToHom (y : Y.Obj) : endChainSpace Y y ⦋1⦌ ⟶ Y.homSpace y y :=
  hoPullbackFunctor.map (𝟙 _) (𝟙 _)
    (CartesianMonoidalCategory.lift (Pi.π _ 0) (Pi.π _ 1))
    (by ext : 1 <;> simp [chainVertices])
    (by ext : 1 <;> simp)

/-- The chain of length one of an identity is the identity arrow. -/
theorem objMap_endChainsOneToHom_idChain (y : Y.Obj) :
    objMap (endChainsOneToHom y) (idChain Y y ⦋1⦌) = Y.idHom y := by
  unfold idChain idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((endChainsOneToHom y).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [endChainsOneToHom, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    rw [h]
    exact Category.comp_id _
  · exact Category.comp_id _

/-- The arrow at an edge of a chain of endomorphisms: for `f = (i ≤ j)` the composite of the
endomorphisms from `i` to `j`, read off the face at these two vertices, with its paths to `y`.
In a fold Segal space the successive edges of a chain of length `a` are the Segal map, a levelwise
weak equivalence to the `a`-th power of the arrows (`HigherFusion.isWeakEquivalence_chainEdges`).
Chains of length one are arrows (`HigherFusion.isIso_endChainsOneToHom`), and chains of length two
are pairs of their two successive arrows (`HigherFusion.isPairSpan_chainEdges`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: the edge is given by a map `f` of simplices out of `⦋1⦌`; for an edge between successive vertices it is a component of the Segal map, for `⦋1⦌` itself it identifies chains of length one with arrows. -/
def chainEdge (y : Y.Obj) {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    endChainSpace Y y a ⟶ Y.homSpace y y :=
  endChainsMap y f ≫ endChainsOneToHom y

/-- Every edge of a chain of identities is the identity arrow. -/
theorem objMap_chainEdge_idChain (y : Y.Obj) {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    objMap (chainEdge y f) (idChain Y y a) = Y.idHom y :=
  (congrArg (objMap (endChainsOneToHom y)) (objMap_endChainsMap_idChain y f)).trans
    (objMap_endChainsOneToHom_idChain y)

/-- The edges of the image of a chain under a structure map are edges of the chain. -/
theorem endChainsMap_comp_chainEdge (y : Y.Obj) {a b : SimplexCategory} (φ : b ⟶ a)
    (f : ⦋1⦌ ⟶ b) : endChainsMap y φ ≫ chainEdge y f = chainEdge y (f ≫ φ) :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ endChainsOneToHom y) ((endChains Y y).map_comp φ.op f.op).symm)

/-- The map of spaces of chains induced by a map that carries `y` to `y'`. -/
def endChainsPush (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj} (h : objMap g y = y')
    (a : SimplexCategory) : endChainSpace Y y a ⟶ endChainSpace Y' y' a :=
  hoPullbackFunctor.map ((curryMap g).app (op a)) (𝟙 _)
    (Pi.lift fun i => Pi.π _ i ≫ (curryMap g).app (op ⦋0⦌))
    (by refine Pi.hom_ext _ _ fun i => ?_; simp [chainVertices])
    (by subst h; refine Pi.hom_ext _ _ fun i => ?_; simp [objPoint_comp_curryMap])

/-- The maps induced on spaces of chains commute with the structure maps. -/
theorem endChainsMap_comp_endChainsPush (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
    (h : objMap g y = y') {a b : SimplexCategory} (φ : b ⟶ a) :
    endChainsMap y φ ≫ endChainsPush g h b = endChainsPush g h a ≫ endChainsMap y' φ := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact curryMap_naturality g φ.op
  · refine Pi.hom_ext _ _ fun i => ?_
    simp

/-- The map induced on spaces of chains by a composite is the composite of the induced maps. -/
theorem endChainsPush_comp (g : Y ⟶ Y') (g' : Y' ⟶ Y'') {y : Y.Obj} {y' : Y'.Obj} {y'' : Y''.Obj}
    (h : objMap g y = y') (h' : objMap g' y' = y'') (a : SimplexCategory) :
    endChainsPush g h a ≫ endChainsPush g' h' a =
      endChainsPush (g ≫ g') (show objMap (g ≫ g') y = y'' by subst h h'; rfl) a := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
  · rw [curryMap_comp]; rfl
  · exact Category.comp_id _
  · refine Pi.hom_ext _ _ fun i => ?_
    simp [curryMap_comp]

end Chains

section Monoidal

variable {n : ℕ} (Y : NUpleSimplicialSpace.{u} (n + 2)) (y : Y.Obj)
variable {B : Type w} [Category.{v} B]

/-- For a functor out of the homotopy category of the arrows from `y` to `y`, its value at an edge
of a chain of endomorphisms. -/
def edgeFunctor (G : hoCat (Y.homSpace y y) ⥤ B) {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    hoCat (endChainSpace Y y a) ⥤ B :=
  hoCat.map (chainEdge y f) ⋙ G

/-- The value at an edge of the image of a chain is the value at the image edge. -/
def edgeCompIso (G : hoCat (Y.homSpace y y) ⥤ B) {a b : SimplexCategory} (φ : b ⟶ a)
    {f : ⦋1⦌ ⟶ b} {c : ⦋1⦌ ⟶ a} (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    (edgeFunctor Y y G c).obj T ≅
      (edgeFunctor Y y G f).obj ((hoCat.map (endChainsMap y φ)).obj T) :=
  eqToIso (by
    subst h
    rw [edgeFunctor, edgeFunctor, ← endChainsMap_comp_chainEdge, hoCat.map_comp]
    rfl)

variable [MonoidalCategory B]

/-- The comparison of the composite with the tensor product at the triangle `φ` of a chain. -/
def compositeIsoAt (G : hoCat (Y.homSpace y y) ⥤ B)
    (τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3)))
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (edgeFunctor Y y G p).obj T ⊗ (edgeFunctor Y y G q).obj T ≅
      (edgeFunctor Y y G r).obj T :=
  (edgeCompIso Y y G φ hp T ⊗ᵢ edgeCompIso Y y G φ hq T) ≪≫
    τ.app ((hoCat.map (endChainsMap y φ)).obj T) ≪≫ (edgeCompIso Y y G φ hr T).symm

variable (B) in
/-- The comparisons that exhibit a monoidal category `B` as the category of endomorphisms of an
object `y` under composition. In a complete fold Segal space `B` has them exactly when it is
monoidally equivalent to the endomorphisms of `y` in the homotopy bicategory
(`HigherFusion.nonempty_endComparisons_iff_homotopyBicategory`).

They are an equivalence with the homotopy category of the arrows from `y` to `y`, an isomorphism
from the tensor product of the two sides of a composition witness, the second-composed side first,
to its composite, natural in the witness, and one from the unit to the identity, such that the
associator at a chain of three endomorphisms and the unitors at a degenerate chain of two are the
composites of these comparisons. So `f ⊗ g` corresponds to `f ∘ g`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.27
See more: freed-teleman-gapped-boundary-3d p.7
Convention: recorded by an equivalence with the homotopy category of endomorphisms and by comparisons with their chains; `f ⊗ g = f ∘ g`, `g` first; the source's notion for complete Segal spaces, stated for any multiple simplicial space, of which, with more than two directions, only that category is compared. In full: being it is recorded by comparisons with chains of endomorphisms; `f ⊗ g = f ∘ g`, `g` first; the source's notion for complete Segal spaces, stated for any multiple simplicial space of two or more directions, with more of which only the homotopy category of endomorphisms is compared. -/
structure EndComparisons [MonoidalCategory B] where
  /-- The comparison with the arrows from `y` to `y`. -/
  realize : hoCat (Y.homSpace y y) ⥤ B
  /-- The comparison is an equivalence. -/
  isEquivalence : realize.IsEquivalence
  /-- The tensor product is composition, the first factor being composed last. -/
  tensorIso : (edgeFunctor Y y realize (SimplexCategory.δ (0 : Fin 3))).prod'
      (edgeFunctor Y y realize (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
    edgeFunctor Y y realize (SimplexCategory.δ (1 : Fin 3))
  /-- The unit is the identity of `y`. -/
  unitIso : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B) ≅
    edgeFunctor Y y realize (SimplexCategory.σ (0 : Fin 1))
  /-- The associator compares the two ways to compose a chain of three endomorphisms. -/
  associator_eq : ∀ T : hoCat (endChainSpace Y y ⦋3⦌),
    (α_ ((edgeFunctor Y y realize (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y realize (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T)
        ((edgeFunctor Y y realize (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T)).hom ≫
      ((edgeFunctor Y y realize (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))).obj T ◁
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (3 : Fin 4))
          (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (by ext i; fin_cases i <;> rfl) rfl rfl T).hom) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (1 : Fin 4))
          (p := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom =
    ((compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (0 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          rfl rfl rfl T).hom ▷
        (edgeFunctor Y y realize (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).obj T) ≫
      (compositeIsoAt Y y realize tensorIso (SimplexCategory.δ (2 : Fin 4))
          (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
          (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
          (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom
  /-- The left unitor comes from the witness that composes an endomorphism with the identity
  after it. -/
  leftUnitor_eq : ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (λ_ ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T)).hom =
      ((unitIso.hom.app ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T) ≫
          (edgeCompIso Y y realize (SimplexCategory.δ (0 : Fin 2)) rfl T).inv) ▷
            (edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.σ (1 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom
  /-- The right unitor comes from the witness that composes an endomorphism with the identity
  before it. -/
  rightUnitor_eq : ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
    (ρ_ ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T)).hom =
      ((edgeFunctor Y y realize (𝟙 ⦋1⦌)).obj T ◁
          (unitIso.hom.app ((hoCat.map (endChainsMap y (SimplexCategory.δ (1 : Fin 2)))).obj T) ≫
            (edgeCompIso Y y realize (SimplexCategory.δ (1 : Fin 2)) rfl T).inv)) ≫
        (compositeIsoAt Y y realize tensorIso (SimplexCategory.σ (0 : Fin 2))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom

end Monoidal

section Braided

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- The map of grids given by a map of simplices in each index: inner faces compose
neighbouring cells along `x` or along its identity, outer faces omit an outer row or column,
degeneracies insert identities. With these maps the grids are a bisimplicial object
(`HigherFusion.gridSpaces`) whose value at one cell is the twofold looping of `X` at `x`
(`HigherFusion.nonempty_gridSpaces_iso_iteratedLooping`). In both directions the inner face of two
neighbouring cells is the product of the two outer ones in the braided category of these
endomorphisms (`HigherFusion.nonempty_tensor_iso_gridMap`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: the map along `x` is applied first, carrying the chain of identities to the chain of identities, and then the map along the identity of `x`; they commute. -/
def gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    gridSpace X x a b ⟶ gridSpace X x a' b' :=
  endChainsPush (endChainsMap x φ) (objMap_endChainsMap_idChain x φ) b ≫
    endChainsMap (idChain X x a') ψ

/-- The chain along the identity of `x` in one column of a grid: at the edge `f` along `x`, the
chain of endomorphisms of the identity of `x` that the grid has there. A grid of one column is the
same as this chain (`HigherFusion.isIso_gridColumn_id`). In a fold Segal space the columns at the
successive edges along `x` are jointly the Segal map, a levelwise weak equivalence from the grids to
tuples of chains (`HigherFusion.isWeakEquivalence_gridColumns`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: the map induced on chains by the edge `f` of the chains along `x`, which sends the chain of identities to the identity arrow. -/
def gridColumn {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    gridSpace X x a b ⟶ endChainSpace (X.homSpace x x) (X.idHom x) b :=
  endChainsPush (chainEdge x f) (objMap_chainEdge_idChain x f) b

open SimplexCategory (δ σ)

variable {B : Type w} [Category.{v} B]

/-- For a functor out of the homotopy category of the endomorphisms of the identity of `x`, its
value at one cell of a grid. -/
def cellFunctor (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
    {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) : hoCat (gridSpace X x a b) ⥤ B :=
  hoCat.map (gridColumn X x f) ⋙ edgeFunctor (X.homSpace x x) (X.idHom x) G g

/-- The cells of the image of a grid are cells of the grid. -/
theorem gridMap_comp_gridColumn {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    (f : ⦋1⦌ ⟶ a') :
    gridMap X x φ ψ ≫ gridColumn X x f =
      gridColumn X x (f ≫ φ) ≫ endChainsMap (X.idHom x) ψ := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·)
    (endChainsMap_comp_endChainsPush (chainEdge x f) _ ψ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ endChainsMap (X.idHom x) ψ) ?_)
  refine (endChainsPush_comp _ _ _ _ b).trans ?_
  simp only [gridColumn, endChainsMap_comp_chainEdge]

/-- The value at a cell of the image of a grid is the value at the image cell. -/
def cellCompIso (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
    {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ b'}
    {c : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b} (hc : f ≫ φ = c) (hd : g ≫ ψ = d)
    (T : hoCat (gridSpace X x a b)) :
    (cellFunctor X x G c d).obj T ≅
      (cellFunctor X x G f g).obj ((hoCat.map (gridMap X x φ ψ)).obj T) :=
  eqToIso (by
    subst hc hd
    have h := congrArg (fun m => (hoCat.map m).obj T)
      (show gridColumn X x (f ≫ φ) ≫ chainEdge (X.idHom x) (g ≫ ψ) =
          gridMap X x φ ψ ≫ gridColumn X x f ≫ chainEdge (X.idHom x) g by
        rw [← Category.assoc (gridMap X x φ ψ), gridMap_comp_gridColumn, Category.assoc,
          endChainsMap_comp_chainEdge])
    simp only [hoCat.map_comp] at h
    exact congrArg G.obj h)

variable {X x}

/-- The rows of a grid of two rows and two columns: row `0` is composed last along the identity of
`x`, row `2` is composed first, and row `1` is their composite. -/
abbrev gridRow (i : Fin 3) :
    hoCat (gridSpace X x ⦋2⦌ ⦋2⦌) ⥤ hoCat (gridSpace X x ⦋2⦌ ⦋1⦌) :=
  hoCat.map (gridMap X x (𝟙 ⦋2⦌) (δ i))

namespace EndComparisons

variable [MonoidalCategory B] (c : EndComparisons (X.homSpace x x) (X.idHom x) B)

/-- The object of `B` at an edge `q` of a row of two cells: the first cell along `x` for `δ 2`, the
second for `δ 0`, and their composite along `x` for `δ 1`. -/
abbrev rowValue (q : ⦋1⦌ ⟶ ⦋2⦌) : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌) ⥤ B :=
  cellFunctor X x c.realize q (𝟙 ⦋1⦌)

/-- At every edge along `x` the tensor product of the two rows of a grid is their composite. -/
def rowIso (q : ⦋1⦌ ⟶ ⦋2⦌) (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    (c.rowValue q).obj ((gridRow 0).obj T) ⊗ (c.rowValue q).obj ((gridRow 2).obj T) ≅
      (c.rowValue q).obj ((gridRow 1).obj T) :=
  let e (i : Fin 3) := cellCompIso X x c.realize (𝟙 ⦋2⦌) (δ i) (Category.comp_id q)
    (Category.id_comp _) T
  ((e 0).symm ⊗ᵢ (e 2).symm) ≪≫ c.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T) ≪≫ e 1

end EndComparisons

/-- The comparison of the composite along `x` with the tensor product at the triangle `φ` of a row of
cells. -/
def _root_.Supplements.alongIsoAt [MonoidalCategory B]
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
    (η : (cellFunctor X x G (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G (δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a} (hp : δ (0 : Fin 3) ≫ φ = p)
    (hq : δ (2 : Fin 3) ≫ φ = q) (hr : δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (gridSpace X x a ⦋1⦌)) :
    (cellFunctor X x G p (𝟙 ⦋1⦌)).obj T ⊗ (cellFunctor X x G q (𝟙 ⦋1⦌)).obj T ≅
      (cellFunctor X x G r (𝟙 ⦋1⦌)).obj T :=
  let e {f : ⦋1⦌ ⟶ ⦋2⦌} {f' : ⦋1⦌ ⟶ a} (h : f ≫ φ = f') :=
    cellCompIso X x G φ (𝟙 ⦋1⦌) h (Category.id_comp _) T
  (e hp ⊗ᵢ e hq) ≪≫ η.app ((hoCat.map (gridMap X x φ (𝟙 ⦋1⦌))).obj T) ≪≫ (e hr).symm

open Supplements

variable (X x B) in
/-- The comparisons that exhibit a braided monoidal category `B` as the endomorphisms of the
identity of an object `x` of a fold Segal space, up to higher cells. In a complete one `B` has them
exactly when it is the monoidal category of these endomorphisms, with their interchange as braiding
(`HigherFusion.nonempty_loopComparisons_iff_isInterchange`); each `x` has such a `B`.

The tensor product is composition in both directions, along the identity of `x` and along `x`, the
first factor last, compatibly with units and associators. The braiding is the interchange: a grid
composed first in rows or first in columns differs by the braiding of its inner two cells.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.23
See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: freed-teleman-gapped-boundary-3d p.7
See more: lurie-ha p.769
See more: lurie-ha p.770
Convention: `B` is equivalent only to the homotopy category, higher cells forgotten; a fold Segal space, an equivalent form, stands for the Gray category (not complete: a default); E2-structure by data, whose laws make the units agree; braiding (3.5), left factor last in both directions: one reversed inverts it. In full: `B` is only the homotopy category, higher cells forgotten; a fold Segal space stands for the Gray category, an equivalent form (if not complete, a default); comparison data for the E2-structure; the braiding is that of (3.5), left factor last in both directions: one reversed would invert it. -/
structure LoopComparisons [MonoidalCategory B] [BraidedCategory B] extends
    EndComparisons (X.homSpace x x) (X.idHom x) B where
  /-- The ambient space is a fold Segal space. -/
  isNFoldSegal : IsNFoldSegal X
  /-- The tensor product is composition along `x`, the first factor being composed last. -/
  alongIso : (toEndComparisons.rowValue (δ 0)).prod' (toEndComparisons.rowValue (δ 2)) ⋙ tensor B ≅
    toEndComparisons.rowValue (δ 1)
  /-- The unit is the identity for composition along `x`. -/
  alongUnitIso : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
    cellFunctor X x realize (σ (0 : Fin 1)) (𝟙 ⦋1⦌)
  /-- The associator compares the two ways to compose three cells along `x`. -/
  alongAssociator_eq (T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌)) :
    (α_ ((cellFunctor X x realize (δ (0 : Fin 3) ≫ δ (0 : Fin 4)) (𝟙 ⦋1⦌)).obj T)
        ((cellFunctor X x realize (δ (2 : Fin 3) ≫ δ (0 : Fin 4)) (𝟙 ⦋1⦌)).obj T)
        ((cellFunctor X x realize (δ (2 : Fin 3) ≫ δ (3 : Fin 4)) (𝟙 ⦋1⦌)).obj T)).hom ≫
      (_ ◁ (alongIsoAt realize alongIso (δ (3 : Fin 4)) (p := δ (2 : Fin 3) ≫ δ (0 : Fin 4))
          (r := δ (1 : Fin 3) ≫ δ (3 : Fin 4)) (by ext i; fin_cases i <;> rfl) rfl rfl T).hom) ≫
        (alongIsoAt realize alongIso (δ (1 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (2 : Fin 4))
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom =
    ((alongIsoAt realize alongIso (δ (0 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (0 : Fin 4))
          rfl rfl rfl T).hom ▷ _) ≫
      (alongIsoAt realize alongIso (δ (2 : Fin 4))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom
  /-- The left unitor comes from the row that composes a cell with the identity after it. -/
  alongLeftUnitor_eq (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
    (λ_ ((cellFunctor X x realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      ((alongUnitIso.hom.app ((hoCat.map (gridMap X x (δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
          (cellCompIso X x realize (δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv) ▷ _) ≫
        (alongIsoAt realize alongIso (σ (1 : Fin 2)) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) T).hom
  /-- The right unitor comes from the row that composes a cell with the identity before it. -/
  alongRightUnitor_eq (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
    (ρ_ ((cellFunctor X x realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      (_ ◁ (alongUnitIso.hom.app ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
          (cellCompIso X x realize (δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv)) ≫
        (alongIsoAt realize alongIso (σ (0 : Fin 2)) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) T).hom
  /-- The braiding is the interchange: to compose the four cells of a grid along `x` first, in each
  row, is to compose them in each column first, after exchanging the inner two. -/
  interchange_eq (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    tensorμ ((toEndComparisons.rowValue (δ 0)).obj ((gridRow 0).obj T))
        ((toEndComparisons.rowValue (δ 0)).obj ((gridRow 2).obj T))
        ((toEndComparisons.rowValue (δ 2)).obj ((gridRow 0).obj T))
        ((toEndComparisons.rowValue (δ 2)).obj ((gridRow 2).obj T)) ≫
      ((alongIso.app ((gridRow 0).obj T)).hom ⊗ₘ (alongIso.app ((gridRow 2).obj T)).hom) ≫
        (toEndComparisons.rowIso (δ 1) T).hom =
    ((toEndComparisons.rowIso (δ 0) T).hom ⊗ₘ (toEndComparisons.rowIso (δ 2) T).hom) ≫
      (alongIso.app ((gridRow 1).obj T)).hom

end Braided

end HigherFusion
