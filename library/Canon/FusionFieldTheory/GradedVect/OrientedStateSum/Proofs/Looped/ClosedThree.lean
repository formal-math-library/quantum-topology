/-
Closed cells of dimension three as arrows with both ends in the source.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EndsTransport
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.UnitEndomorphisms

/-!
# Closed cells of dimension three and the arrows of those of dimension two

The closed cells of dimension three of a map of 3-uple simplicial spaces are the arrows, with
both ends in the source, of its closed cells of dimension two.  In these terms the map from the
3-fold loopings is the map of arrows of the twofold loopings followed by the comparison with
arrows with both ends in the source.  The two sides lie in spaces compared one dimension at a
time, so the maps and cells are compared by heterogeneous equalities.

## Main results

* `HigherCat.NUpleSimplicialSpace.loopToRel_three`, `relLoopingMap_three`: the loops and the
  induced maps in these terms.
* `HigherCat.NUpleSimplicialSpace.ofParallel_three`, `objMap_homSpaceToRelHom_point`: the closed
  cell on a cell is, in these terms, the point of its edge.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {V Y : NUpleSimplicialSpace.{w} 1}

/-- An arrow with the ends of an arrow of the source and constant paths, as an arrow with both
ends in the source. -/
noncomputable def relVertex {m : ℕ} {U X : NUpleSimplicialSpace.{w} (m + 1)} (u : U ⟶ X)
    (L : Fin m → SimplexCategory) (p : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌)
    (e : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌)
    (h : (X.ends.app (op L)).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        ((U.ends.app (op L)).app (op ⦋0⦌) e)) :
    ((relHom u).obj (op L)) _⦋0⦌ :=
  hoPullback.vertex p ((U.ends.app (op L)).app (op ⦋0⦌) e) h

/-- One step of the closed cell on a cell, valued in the arrows with both ends in the source. -/
theorem ofParallel_step (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    ∃ h' : HaveSameFaces k (relHom u) K
        (relVertex u (loopIndex k K) p e (h.ends_app_eq_tensorHom u))
        (((relUnit u).app (op (loopIndex k K))).app (op ⦋0⦌) e),
      relLooping.ofParallel (k + 1) u K p e h =
        relLooping.ofParallel k (relUnit u) K
          (relVertex u (loopIndex k K) p e (h.ends_app_eq_tensorHom u)) e h' :=
  ⟨h.relHom u, relLooping.ofParallel_succ k u K p e h⟩

/-- The arrow with both ends in the source given by an edge and two objects of the source with
constant paths. -/
noncomputable def endsVertex (v : V ⟶ Y) (f : ((Y.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌)
    (y : ((V.curry _⦋0⦌ ⊗ V.curry _⦋0⦌).obj (op (zeroIndex 0))) _⦋0⦌)
    (h : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) f =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app
        (op ⦋0⦌) y) :
    (relHom v).Obj :=
  hoPullback.vertex f y h

/-- An edge with constant paths, as an arrow with both ends in the source, is the edge with the
ends of a cell of the source and constant paths. -/
theorem objMap_homSpaceToRelHom_point (v : V ⟶ Y)
    (f : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (e : (V.zeroSlice _⦋1⦌) _⦋0⦌) (d₀ d₁ : V.Obj)
    (he₀ : edgeSource V.zeroSlice e = V.objZero d₀) (he₁ : edgeTarget V.zeroSlice e = V.objZero d₁)
    (hs : edgeSource Y.zeroSlice f = Y.objZero (objMap v d₀))
    (ht : edgeTarget Y.zeroSlice f = Y.objZero (objMap v d₁))
    (h : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) f =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app
        (op ⦋0⦌) ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e)) :
    objMap (homSpaceToRelHom v d₀ d₁) (hoCat.edgeArrow Y f hs ht) =
      endsVertex v f ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e) h := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  unfold endsVertex hoPullback.vertex
  congr 1
  dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · exact Category.comp_id _
  · refine (Category.id_comp _).trans ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (Prod.ext (he₀.trans (SSet.yonedaEquiv_const _).symm)
      (he₁.trans (SSet.yonedaEquiv_const _).symm)).symm

/-- Equal edges give equal arrows with both ends in the source. -/
theorem endsVertex_congr (v : V ⟶ Y) {f f' : ((Y.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌}
    {y : ((V.curry _⦋0⦌ ⊗ V.curry _⦋0⦌).obj (op (zeroIndex 0))) _⦋0⦌}
    (h : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) f =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app
        (op ⦋0⦌) y) (hf : f = f') :
    endsVertex v f y h = endsVertex v f' y (hf ▸ h) := by
  subst hf
  rfl

namespace ClosedThree

/-! ### Equal data -/

/-- Arrows with both ends in the source of equal maps. -/
theorem relHom_congr {n : ℕ} {A B A' B' : NUpleSimplicialSpace.{w} (n + 1)} (hA : A = A')
    (hB : B = B') {u : A ⟶ B} {u' : A' ⟶ B'} (hu : HEq u u') : relHom u = relHom u' := by
  subst hA hB
  cases hu
  rfl

/-- Maps induced by equal data on arrows with both ends in the source are equal. -/
theorem relHomMap_heq {n : ℕ} {A B A' B' A₁ B₁ A₁' B₁' : NUpleSimplicialSpace.{w} (n + 1)}
    (hA : A = A₁) (hB : B = B₁) (hA' : A' = A₁') (hB' : B' = B₁') {u : A ⟶ B} {v : A₁ ⟶ B₁}
    (hu : HEq u v) {u' : A' ⟶ B'} {v' : A₁' ⟶ B₁'} (hu' : HEq u' v') {a : A ⟶ A'}
    {a₁ : A₁ ⟶ A₁'} (ha : HEq a a₁) {b : B ⟶ B'} {b₁ : B₁ ⟶ B₁'} (hb : HEq b b₁)
    (h : u ≫ b = a ≫ u') (h₁ : v ≫ b₁ = a₁ ≫ v') :
    HEq (relHomMap a b h) (relHomMap a₁ b₁ h₁) := by
  subst hA hB hA' hB'
  cases hu
  cases hu'
  cases ha
  cases hb
  rfl

/-- Composites of equal maps are equal. -/
theorem comp_heq {n : ℕ} {A B C A' B' C' : NUpleSimplicialSpace.{w} n} (hA : A = A') (hB : B = B')
    (hC : C = C') {f : A ⟶ B} {f' : A' ⟶ B'} (hf : HEq f f') {g : B ⟶ C} {g' : B' ⟶ C'}
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hA hB hC
  cases hf
  cases hg
  rfl

/-- Arrows of equal spaces between equal objects. -/
theorem homSpace_congr_heq {n : ℕ} {A A' : NUpleSimplicialSpace.{w} (n + 1)} (hA : A = A')
    {x : A.Obj} {x' : A'.Obj} (hx : HEq x x') : A.homSpace x x = A'.homSpace x' x' := by
  subst hA
  cases hx
  rfl

/-- Equal maps induce equal maps of arrows. -/
theorem homSpaceMapOfEq_heq {n : ℕ} {A B A' B' : NUpleSimplicialSpace.{w} (n + 1)} (hA : A = A')
    (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'} (hf : HEq f f') {x : A.Obj} {x' : A'.Obj}
    (hx : HEq x x') {y : B.Obj} {y' : B'.Obj} (hy : HEq y y') (h : objMap f x = y)
    (h' : objMap f' x' = y') :
    HEq (homSpaceMapOfEq f h h) (homSpaceMapOfEq f' h' h') := by
  subst hA hB
  cases hf
  cases hx
  cases hy
  rfl

/-- Equal maps give equal comparisons with arrows with both ends in the source. -/
theorem homSpaceToRelHom_heq {n : ℕ} {A B A' B' : NUpleSimplicialSpace.{w} (n + 1)} (hA : A = A')
    (hB : B = B') {u : A ⟶ B} {u' : A' ⟶ B'} (hu : HEq u u') {d : A.Obj} {d' : A'.Obj}
    (hd : HEq d d') : HEq (homSpaceToRelHom u d d) (homSpaceToRelHom u' d' d') := by
  subst hA hB
  cases hu
  cases hd
  rfl

/-- Values of equal maps at equal objects are equal. -/
theorem heq_objMap {n : ℕ} {A B A' B' : NUpleSimplicialSpace.{w} n} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {f' : A' ⟶ B'} (hf : HEq f f') {x : A.Obj} {x' : A'.Obj} (hx : HEq x x') :
    HEq (objMap f x) (objMap f' x') := by
  subst hA hB
  cases hf
  cases hx
  rfl

/-- Vertices on equal data are equal. -/
theorem relVertex_heq {m : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (m + 1)} (hU : U = U')
    (hX : X = X') {u : U ⟶ X} {u' : U' ⟶ X'} (hu : HEq u u') {L L' : Fin m → SimplexCategory}
    (hL : L = L') {p : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌}
    {p' : ((X'.curry _⦋1⦌).obj (op L')) _⦋0⦌} (hp : HEq p p')
    {e : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌} {e' : ((U'.curry _⦋1⦌).obj (op L')) _⦋0⦌}
    (he : HEq e e')
    (h : (X.ends.app (op L)).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        ((U.ends.app (op L)).app (op ⦋0⦌) e))
    (h' : (X'.ends.app (op L')).app (op ⦋0⦌) p' =
      (((curryMap u').app (op ⦋0⦌) ⊗ₘ (curryMap u').app (op ⦋0⦌)).app (op L')).app (op ⦋0⦌)
        ((U'.ends.app (op L')).app (op ⦋0⦌) e')) :
    HEq (relVertex u L p e h) (relVertex u' L' p' e' h') := by
  subst hU hX hL
  cases hu
  cases hp
  cases he
  rfl

/-! ### One and two dimensions down, the dimension being a variable -/

/-- One step of the closed cells. -/
theorem relLooping_succ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k + 1)}
    (u : U ⟶ X) : relLooping (k + 1) (n := n) u = relLooping k (n := n) (relUnit (n := n + k) u) :=
  rfl

/-- The closed cells of dimension one are the arrows with both ends in the source. -/
theorem relLooping_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) :
    relLooping 1 (n := n) u = relHom (n := n) u :=
  rfl

/-- One step of the cells given by the source. -/
theorem heq_ofSource_succ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k + 1)}
    (u : U ⟶ X) : HEq (relLooping.ofSource (k + 1) (n := n) u)
      (relLooping.ofSource k (n := n) (relUnit (n := n + k) u)) :=
  HEq.rfl

/-- The cells of dimension one given by the source are the arrows of the source. -/
theorem heq_ofSource_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) :
    HEq (relLooping.ofSource 1 (n := n) u) (relUnit (n := n) u) :=
  HEq.rfl

/-- The induced map on the closed cells of dimension one. -/
theorem heq_relLoopingMap_one {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (n + 1)} {u : U ⟶ X}
    {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap 1 (n := n) a b h) (relHomMap (n := n) a b h) :=
  HEq.rfl

/-- One step of the iterated identities. -/
theorem heq_base_succ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + k + 1)} (x : X.Obj) :
    HEq (iteratedLooping.base (k + 1) (n := n) X x)
      (iteratedLooping.base k (n := n) (homSpace (n := n + k) X x x) (idHom (n := n + k) X x)) :=
  HEq.rfl

/-- The iterated identity of dimension one is the identity arrow. -/
theorem heq_base_one {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)} (x : X.Obj) :
    HEq (iteratedLooping.base 1 (n := n) X x) (idHom (n := n) X x) :=
  HEq.rfl

/-- The loops as closed cells of dimension one. -/
theorem heq_loopToRel_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (e : U.Obj) : HEq (loopToRel 1 (n := n) u e) (homSpaceToRelHom (n := n) u e e) :=
  heq_of_eq (Category.comp_id _)

/-- The map induced on loopings of dimension one, as a heterogeneous equality. -/
theorem heq_iteratedLoopingMap_one {n : ℕ} {X Z : NUpleSimplicialSpace.{w} (n + 1)}
    (f : X ⟶ Z) {x : X.Obj} {z : Z.Obj} (h : objMap f x = z) :
    HEq (iteratedLoopingMap 1 (n := n) f h) (homSpaceMapOfEq (n := n) f h h) :=
  HEq.rfl

/-- The closed cell of dimension one on a cell, with its last step. -/
theorem heq_ofParallel_last {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex 1 K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 1 K))) _⦋0⦌)
    (hp : HaveSameFaces 1 X K p ((u.app (op (loopIndex 1 K))).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel 1 u K p e hp)
      (relVertex u (loopIndex 0 K) p e (hp.ends_app_eq_tensorHom (k := 0) (n := n) u)) :=
  HEq.rfl

/-- One step of the closed cell on a cell. -/
theorem heq_ofParallel_succ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k + 1)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (hp : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel (k + 1) u K p e hp)
      (relLooping.ofParallel k (relUnit u) K
        (relVertex u (loopIndex k K) p e (hp.ends_app_eq_tensorHom u)) e (hp.relHom u)) :=
  HEq.rfl

/-- The closed cells of dimension two, two steps down. -/
theorem relLooping_two {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X) :
    relLooping (1 + 1) (n := n) u = relHom (n := n) (relUnit (n := n + 1) u) :=
  (relLooping_succ 1 u).trans (relLooping_one _)

/-- The cells of dimension two given by the source, two steps down. -/
theorem heq_ofSource_two {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X) :
    HEq (relLooping.ofSource (1 + 1) (n := n) u) (relUnit (n := n) (relUnit (n := n + 1) u)) :=
  (heq_ofSource_succ 1 u).trans (heq_ofSource_one _)

/-- One step of the induced map. -/
theorem heq_relLoopingMap_succ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (n + k + 1)}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap (k + 1) (n := n) a b h)
      (relLoopingMap k (n := n) ((curryMap a).app (op ⦋1⦌)) (relHomMap (n := n + k) a b h)
        (relUnit_comp_relHomMap a b h)) :=
  HEq.rfl

/-- The map induced on closed cells of dimension two, two steps down. -/
theorem heq_relLoopingMap_two {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (n + 1 + 1)}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap (1 + 1) (n := n) a b h)
      (relHomMap (n := n) ((curryMap a).app (op ⦋1⦌)) (relHomMap (n := n + 1) a b h)
        (relUnit_comp_relHomMap a b h)) :=
  (heq_relLoopingMap_succ 1 a b h).trans (heq_relLoopingMap_one _ _ _)

/-- One step of the loops as closed cells. -/
theorem heq_loopToRel_succ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + k + 1)}
    (u : U ⟶ X) (e : U.Obj) :
    HEq (loopToRel (k + 1) (n := n) u e)
      (iteratedLoopingMap k (homSpaceToRelHom u e e) (objMap_homSpaceToRelHom_idHom u e) ≫
        loopToRel k (relUnit u) (U.idArrow e)) :=
  HEq.rfl

/-- The twofold loopings, two steps down. -/
theorem iteratedLooping_two {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (x : X.Obj) :
    iteratedLooping (1 + 1) (n := n) X x =
      (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) :=
  rfl

/-- The iterated identity, two steps down. -/
theorem heq_base_two {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (x : X.Obj) :
    HEq (iteratedLooping.base (1 + 1) (n := n) X x) ((X.homSpace x x).idHom (X.idHom x)) :=
  (heq_base_succ 1 x).trans (heq_base_one _)

/-- The map induced on twofold loopings, two steps down. -/
theorem heq_iteratedLoopingMap_two {n : ℕ} {X Z : NUpleSimplicialSpace.{w} (n + 1 + 1)}
    (f : X ⟶ Z) {x : X.Obj} {z : Z.Obj} (h : objMap f x = z) :
    HEq (iteratedLoopingMap (1 + 1) (n := n) f h)
      (homSpaceMapOfEq (homSpaceMapOfEq f h h) (objMap_homSpaceMapOfEq_idHom f h)
        (objMap_homSpaceMapOfEq_idHom f h)) :=
  HEq.rfl

/-- The loops as closed cells of dimension two, two steps down. -/
theorem heq_loopToRel_two {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X)
    (e : U.Obj) :
    HEq (loopToRel (1 + 1) (n := n) u e)
      (homSpaceMapOfEq (homSpaceToRelHom (n := n + 1) u e e)
          (objMap_homSpaceToRelHom_idHom u e) (objMap_homSpaceToRelHom_idHom u e) ≫
        homSpaceToRelHom (n := n) (relUnit (n := n + 1) u) (U.idArrow e) (U.idArrow e)) :=
  (heq_loopToRel_succ 1 u e).trans
    (comp_heq rfl rfl (relLooping_one _) (heq_iteratedLoopingMap_one _ _) (heq_loopToRel_one _ _))

/-- The closed cell of dimension two on a cell, two steps down. -/
theorem heq_ofParallel_two {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex (1 + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (1 + 1) K))) _⦋0⦌)
    (hp : HaveSameFaces (1 + 1) X K p ((u.app (op (loopIndex (1 + 1) K))).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel (1 + 1) u K p e hp)
      (relVertex (relUnit (n := n + 1) u) (loopIndex 0 K)
        (relVertex u (loopIndex 1 K) p e (hp.ends_app_eq_tensorHom (k := 1) u)) e
        ((hp.relHom (k := 1) u).ends_app_eq_tensorHom (k := 0) (relUnit u))) :=
  (heq_ofParallel_succ 1 u K p e hp).trans
    (heq_ofParallel_last (relUnit (n := n + 1) u) K _ e (hp.relHom (k := 1) u))

/-! ### Three dimensions, the last one being a variable -/

/-- The closed cells of dimension three over any dimension are the arrows of those of dimension
two. -/
theorem relLooping_three_succ {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) :
    relLooping (1 + 1 + 1) (n := n) u =
      relHom (n := n) (relLooping.ofSource (1 + 1) (n := n + 1) u) :=
  (relLooping_succ (1 + 1) u).trans ((relLooping_two (relUnit (n := n + 1 + 1) u)).trans
    (relHom_congr rfl (relLooping_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u)).symm)

/-- The map induced in dimension three over any dimension. -/
theorem heq_relLoopingMap_three_succ {n : ℕ}
    {U X U' X' : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)} {u : U ⟶ X} {u' : U' ⟶ X'}
    (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap (1 + 1 + 1) (n := n) a b h)
      (relHomMap (n := n) (onesCellsMap (1 + 1) (n := n + 1) a)
        (relLoopingMap (1 + 1) (n := n + 1) a b h)
        (relLooping.ofSource_comp_relLoopingMap (1 + 1) (n := n + 1) a b h)) :=
  ((heq_relLoopingMap_succ (1 + 1) a b h).trans (heq_relLoopingMap_two (n := n) _ _ _)).trans
    (relHomMap_heq rfl (relLooping_two (n := n + 1) u) rfl (relLooping_two (n := n + 1) u')
      (heq_ofSource_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u') HEq.rfl
      (heq_relLoopingMap_two (n := n + 1) a b h) _ _).symm

/-- The loops in dimension three over any dimension. -/
theorem heq_loopToRel_three_succ {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) (e : U.Obj) :
    HEq (loopToRel (1 + 1 + 1) (n := n) u e)
      (homSpaceMapOfEq (loopToRel (1 + 1) (n := n + 1) u e)
          (objMap_loopToRel_base (1 + 1) (n := n + 1) u e)
          (objMap_loopToRel_base (1 + 1) (n := n + 1) u e) ≫
        homSpaceToRelHom (relLooping.ofSource (1 + 1) (n := n + 1) u)
          (degenerateCell (1 + 1) (n := n + 1) U e) (degenerateCell (1 + 1) (n := n + 1) U e)) := by
  have h₁ := objMap_homSpaceToRelHom_idHom (n := n + 1 + 1) u e
  have h₂ := objMap_homSpaceToRelHom_idHom (n := n + 1) (relUnit (n := n + 1 + 1) u) (U.idArrow e)
  have h₁' := objMap_homSpaceMapOfEq_idHom (homSpaceToRelHom (n := n + 1 + 1) u e e) h₁
  have hb := (congrArg
    (objMap (homSpaceToRelHom (n := n + 1) (relUnit (n := n + 1 + 1) u) (U.idArrow e)
      (U.idArrow e))) h₁').trans h₂
  refine ((heq_loopToRel_succ (1 + 1) u e).trans
    (comp_heq rfl (iteratedLooping_two _) (relLooping_two _)
      (heq_iteratedLoopingMap_two (n := n) _ h₁)
      (heq_loopToRel_two (n := n) (relUnit (n := n + 1 + 1) u) (U.idArrow e)))).trans
    (HEq.trans ?_ (comp_heq
      (homSpace_congr_heq (iteratedLooping_two (n := n + 1) _) (heq_base_two (n := n + 1) _))
      (homSpace_congr_heq (relLooping_two (n := n + 1) u)
        (heq_objMap rfl (relLooping_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u) HEq.rfl))
      (relHom_congr rfl (relLooping_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u))
      (homSpaceMapOfEq_heq (iteratedLooping_two (n := n + 1) _) (relLooping_two (n := n + 1) u)
        (heq_loopToRel_two (n := n + 1) u e) (heq_base_two (n := n + 1) _)
        (heq_objMap rfl (relLooping_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u) HEq.rfl)
        _ hb)
      (homSpaceToRelHom_heq rfl (relLooping_two (n := n + 1) u) (heq_ofSource_two (n := n + 1) u)
        HEq.rfl)).symm)
  refine heq_of_eq ?_
  rw [homSpaceMapOfEq_comp _ _ h₁' h₁' h₂ h₂ hb hb, Category.assoc]
  rfl

/-- The arrows with both ends in the source, the dimension written in two ways. -/
theorem relHom_add_one_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)} (u : U ⟶ X) :
    relHom (n := n + (1 + 1)) u = relHom (n := n + 1 + 1) u := rfl

/-- The arrows of the source, the dimension written in two ways. -/
theorem relUnit_add_one_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)} (u : U ⟶ X) :
    HEq (relUnit (n := n + (1 + 1)) u) (relUnit (n := n + 1 + 1) u) := HEq.rfl

/-- Equal maps have equal maps of arrows of the source. -/
theorem relUnit_congr {n : ℕ} {A B A' B' : NUpleSimplicialSpace.{w} (n + 1)} (hA : A = A')
    (hB : B = B') {u : A ⟶ B} {u' : A' ⟶ B'} (hu : HEq u u') : HEq (relUnit u) (relUnit u') := by
  subst hA hB
  cases hu
  rfl

/-- The arrows of the source twice, the dimension written in two ways. -/
theorem relUnit_relUnit_add_one_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) : HEq (relUnit (n := n + 1) (relUnit (n := n + (1 + 1)) u))
      (relUnit (n := n + 1) (relUnit (n := n + 1 + 1) u)) :=
  relUnit_congr rfl (relHom_add_one_one u) (relUnit_add_one_one u)

/-- Two steps of vertices, the dimension and the index written in two ways. -/
theorem relVertex_add_one_one {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory)
    (p : (X.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌) (h h' g g') :
    HEq (relVertex (m := n + 1) (relUnit (n := n + (1 + 1)) u) (loopIndex 1 K)
        (relVertex (m := n + (1 + 1)) u (loopIndex (1 + 1) K) p e h) e g)
      (relVertex (m := n + 1) (relUnit (n := n + 1 + 1) u)
        (loopIndex 0 ((consFunctor n).obj (⦋1⦌, K)))
        (relVertex (m := n + 1 + 1) u (loopIndex 1 ((consFunctor n).obj (⦋1⦌, K))) p e h')
        e g') :=
  relVertex_heq (m := n + 1) (U := U.curry _⦋1⦌) (U' := U.curry _⦋1⦌)
    (X := relHom (n := n + (1 + 1)) u) (X' := relHom (n := n + 1 + 1) u) rfl
    (relHom_add_one_one u)
    (u := relUnit (n := n + (1 + 1)) u) (u' := relUnit (n := n + 1 + 1) u) (relUnit_add_one_one u)
    (L := loopIndex 1 K) (L' := loopIndex 0 ((consFunctor n).obj (⦋1⦌, K))) rfl
    (relVertex_heq rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl h h') (e := e) (e' := e) HEq.rfl g g'

/-- The second and third steps of the closed cell on a cell, in two ways. -/
theorem heq_relVertex_relVertex {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory)
    (p : (X.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌)
    (h₂ : HaveSameFaces (1 + 1) (n := n + 1) X ((consFunctor n).obj (⦋1⦌, K)) p
      ((u.app (op (loopIndex (1 + 1 + 1) K))).app (op ⦋0⦌) e)) (hv hh) :
    HEq (relVertex (m := n + 1) (relUnit (n := n + (1 + 1)) u) (loopIndex 1 K)
      (relVertex (m := n + (1 + 1)) u (loopIndex (1 + 1) K) p e hv) e hh)
      (relLooping.ofParallel (1 + 1) (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₂) :=
  HEq.trans (relVertex_add_one_one u K p e hv (h₂.ends_app_eq_tensorHom (k := 1) u) hh
      ((h₂.relHom (k := 1) u).ends_app_eq_tensorHom (k := 0) (relUnit u)))
    (heq_ofParallel_two (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₂).symm

/-- The closed cell of dimension three on a cell, over any dimension. -/
theorem heq_ofParallel_three_succ {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1 + 1)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory)
    (p : (X.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (1 + 1 + 1) K))) _⦋0⦌)
    (h₃ : HaveSameFaces (1 + 1 + 1) X K p
      ((u.app (op (loopIndex (1 + 1 + 1) K))).app (op ⦋0⦌) e))
    (h₂ : HaveSameFaces (1 + 1) (n := n + 1) X ((consFunctor n).obj (⦋1⦌, K)) p
      ((u.app (op (loopIndex (1 + 1 + 1) K))).app (op ⦋0⦌) e))
    (h : ((relLooping (1 + 1) (n := n + 1) u).ends.app (op K)).app (op ⦋0⦌)
        (relLooping.ofParallel (1 + 1) (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₂) =
      (((curryMap (relLooping.ofSource (1 + 1) (n := n + 1) u)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (relLooping.ofSource (1 + 1) (n := n + 1) u)).app (op ⦋0⦌)).app
            (op K)).app (op ⦋0⦌)
        (((onesCells (1 + 1) (n := n + 1) U).ends.app (op K)).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel (1 + 1 + 1) u K p e h₃)
      (relVertex (relLooping.ofSource (1 + 1) (n := n + 1) u) K
        (relLooping.ofParallel (1 + 1) (n := n + 1) u ((consFunctor n).obj (⦋1⦌, K)) p e h₂) e
        h) := by
  have hA := (heq_ofParallel_succ (1 + 1) u K p e h₃).trans
    (heq_ofParallel_two (n := n) (relUnit (n := n + (1 + 1)) u) K
      (relVertex (m := n + (1 + 1)) u (loopIndex (1 + 1) K) p e (h₃.ends_app_eq_tensorHom u)) e
      (h₃.relHom u))
  refine hA.trans ?_
  exact relVertex_heq (m := n) (U := (U.curry _⦋1⦌).curry _⦋1⦌)
    (U' := onesCells (1 + 1) (n := n + 1) U)
    (X := relHom (n := n + 1) (relUnit (n := n + (1 + 1)) u))
    (X' := relLooping (1 + 1) (n := n + 1) u) rfl
    ((relHom_congr rfl (relHom_add_one_one u) (relUnit_add_one_one u)).trans
      (relLooping_two (n := n + 1) u).symm)
    (u := relUnit (n := n + 1) (relUnit (n := n + (1 + 1)) u))
    (u' := relLooping.ofSource (1 + 1) (n := n + 1) u)
    ((relUnit_relUnit_add_one_one u).trans (heq_ofSource_two (n := n + 1) u).symm)
    (L := loopIndex 0 K) (L' := K) rfl
    (heq_relVertex_relVertex u K p e h₂ _ _) (e := e) (e' := e) HEq.rfl _ h

/-- The loops in dimension three, the dimensions being variables. -/
theorem heq_loopToRel_three_of_eq {k j m : ℕ} (hk : k = 1 + 1 + 1) (hj : j = 1 + 1)
    (hm : m = 0 + 1) {U X : NUpleSimplicialSpace.{w} (0 + k)}
    {U' X' : NUpleSimplicialSpace.{w} (m + j)} (hU : HEq U U') (hX : HEq X X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (hu : HEq u u') {e : U.Obj} {e' : U'.Obj} (he : HEq e e')
    {S T V : NUpleSimplicialSpace.{w} 1}
    (hS : HEq S (iteratedLooping j (n := m) X' (objMap u' e')))
    (hT : HEq T (relLooping j (n := m) u')) (hV : HEq V (onesCells j (n := m) U')) {f : S ⟶ T}
    (hf : HEq f (loopToRel j (n := m) u' e')) {v : V ⟶ T}
    (hv : HEq v (relLooping.ofSource j (n := m) u')) {s : S.Obj}
    (hs : HEq s (iteratedLooping.base j (n := m) X' (objMap u' e'))) {d : V.Obj}
    (hd : HEq d (degenerateCell j (n := m) U' e')) (h : objMap f s = objMap v d) :
    HEq (loopToRel k (n := 0) u e) (homSpaceMapOfEq f h h ≫ homSpaceToRelHom v d d) := by
  subst hk hj hm
  cases hU
  cases hX
  cases hu
  cases he
  cases hS
  cases hT
  cases hV
  cases hf
  cases hv
  cases hs
  cases hd
  exact heq_loopToRel_three_succ u e

/-- The closed cell of dimension three on a cell, the dimensions being variables. -/
theorem heq_ofParallel_three_of_eq {k j m : ℕ} (hk : k = 1 + 1 + 1) (hj : j = 1 + 1)
    (hm : m = 0 + 1) {U X : NUpleSimplicialSpace.{w} (0 + k)}
    {U' X' : NUpleSimplicialSpace.{w} (m + j)} (hU : HEq U U') (hX : HEq X X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (hu : HEq u u') {K : Fin m → SimplexCategory}
    (hK : HEq K ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))
    {p : (X.obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    {e : (U.obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    {p' : (X'.obj (op (loopIndex j K))) _⦋0⦌} (hp : HEq p p')
    {e' : (U'.obj (op (loopIndex j K))) _⦋0⦌} (he : HEq e e')
    (h₃ : HaveSameFaces k X (zeroIndex 0) p
      ((u.app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) e))
    (h₂ : HaveSameFaces j X' K p' ((u'.app (op (loopIndex j K))).app (op ⦋0⦌) e'))
    {V Y : NUpleSimplicialSpace.{w} 1} (hV : HEq V (onesCells j (n := m) U'))
    (hY : HEq Y (relLooping j (n := m) u')) {v : V ⟶ Y}
    (hv : HEq v (relLooping.ofSource j (n := m) u'))
    {P : ((Y.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌}
    (hP : HEq P (relLooping.ofParallel j (n := m) u' K p' e' h₂))
    {e₁ : ((V.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌} (he₁ : HEq e₁ e')
    (h : (Y.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) P =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app
        (op ⦋0⦌) ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e₁)) :
    HEq (relLooping.ofParallel k (n := 0) u (zeroIndex 0) p e h₃)
      (endsVertex v P ((V.ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e₁) h) := by
  subst hk hj hm
  cases hU
  cases hX
  cases hu
  cases hK
  cases hp
  cases he
  cases hV
  cases hY
  cases hv
  cases hP
  cases he₁
  exact heq_ofParallel_three_succ u (zeroIndex 0) p e h₃ h₂ h

end ClosedThree

open ClosedThree

/-! ### Dimension three -/

variable {U X U' X' : NUpleSimplicialSpace.{w} 3}

/-- The closed cells of dimension three are the arrows of those of dimension two with both ends
in the source. -/
theorem relLooping_three (u : U ⟶ X) :
    relLooping 3 (n := 0) u = relHom (n := 0) (relLooping.ofSource 2 (n := 1) u) :=
  relLooping_three_succ (n := 0) u

/-- The map induced on closed cells of dimension three is induced from that on the cells of
dimension two. -/
theorem relLoopingMap_three (u : U ⟶ X) (u' : U' ⟶ X') (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap 3 (n := 0) a b h)
      (relHomMap (n := 0) (onesCellsMap 2 (n := 1) a) (relLoopingMap 2 (n := 1) a b h)
        (relLooping.ofSource_comp_relLoopingMap 2 (n := 1) a b h)) :=
  heq_relLoopingMap_three_succ (n := 0) a b h

/-- The 3-fold loops as closed cells are the arrows of the twofold loops as closed cells, with
both ends in the source. -/
theorem loopToRel_three (u : U ⟶ X) (e : U.Obj) :
    HEq (loopToRel 3 (n := 0) u e)
      (homSpaceMapOfEq (loopToRel 2 (n := 1) u e) (objMap_loopToRel_base 2 (n := 1) u e)
          (objMap_loopToRel_base 2 (n := 1) u e) ≫
        homSpaceToRelHom (relLooping.ofSource 2 (n := 1) u) (degenerateCell 2 (n := 1) U e)
          (degenerateCell 2 (n := 1) U e)) :=
  by
  exact heq_loopToRel_three_of_eq (k := 3) (j := 2) (m := 1) rfl rfl rfl (U := U) (U' := U)
    HEq.rfl (X := X) (X' := X) HEq.rfl (u := u) (u' := u) HEq.rfl (e := e) (e' := e) HEq.rfl
    (S := iteratedLooping 2 (n := 1) X (objMap u e)) (T := relLooping 2 (n := 1) u)
    (V := onesCells 2 (n := 1) U) HEq.rfl HEq.rfl HEq.rfl (f := loopToRel 2 (n := 1) u e) HEq.rfl
    (v := relLooping.ofSource 2 (n := 1) u) HEq.rfl
    (s := iteratedLooping.base 2 (n := 1) X (objMap u e)) HEq.rfl
    (d := degenerateCell 2 (n := 1) U e) HEq.rfl (objMap_loopToRel_base 2 (n := 1) u e)

/-- The closed cell of dimension three on a cell `p` is that of dimension two on it, as an edge,
with the ends of the cell of the source. -/
theorem ofParallel_three (u : U ⟶ X)
    (p : (X.obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌)
    (h₃ : HaveSameFaces 3 X (zeroIndex 0) p
      ((u.app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌) e))
    (h₂ : HaveSameFaces 2 (n := 1) X ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p
      ((u.app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌) e))
    (h : ((relLooping 2 (n := 1) u).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
        (relLooping.ofParallel 2 (n := 1) u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p e h₂) =
      (((curryMap (relLooping.ofSource 2 (n := 1) u)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (relLooping.ofSource 2 (n := 1) u)).app (op ⦋0⦌)).app
            (op (zeroIndex 0))).app (op ⦋0⦌)
        (((onesCells 2 (n := 1) U).ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e)) :
    HEq (relLooping.ofParallel 3 (n := 0) u (zeroIndex 0) p e h₃)
      (endsVertex (relLooping.ofSource 2 (n := 1) u)
        (relLooping.ofParallel 2 (n := 1) u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p e h₂)
        (((onesCells 2 (n := 1) U).ends.app (op (zeroIndex 0))).app (op ⦋0⦌) e) h) :=
  by
  exact heq_ofParallel_three_of_eq (k := 3) (j := 2) (m := 1) rfl rfl rfl (U := U) (U' := U)
    HEq.rfl (X := X) (X' := X) HEq.rfl (u := u) (u' := u) HEq.rfl
    (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) HEq.rfl (p := p) (p' := p) HEq.rfl
    (e := e) (e' := e) HEq.rfl h₃ h₂ (V := onesCells 2 (n := 1) U)
    (Y := relLooping 2 (n := 1) u) HEq.rfl HEq.rfl (v := relLooping.ofSource 2 (n := 1) u) HEq.rfl
    (P := relLooping.ofParallel 2 (n := 1) u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p e h₂)
    HEq.rfl (e₁ := e) HEq.rfl h

end NUpleSimplicialSpace

end HigherCat
