import Canon.Bordism.Higher.ClosedManifold.Sanity
import Canon.Bordism.Higher.HomBord.Sanity
import Canon.HigherCat.ClosedCellsValue
import Canon.HigherCat.ClosedValue
import Canon.HigherCat.ClosedValue.Witnesses.UnitEndomorphisms
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.Bordism.Higher.PointCountClosed
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.ClosedScalarFold
import Canon.Lemmas.HigherCat.ClosedValueFold
import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.HigherCat.UnitEndomorphismsPath

/-!
# Tests of the map of closed cells given by a field theory

* Natural transformations act by themselves, followed by the map to the resolution; restriction
  along a map of sources composes; for the identity the map is a weak homotopy equivalence.
* For a homotopy coherent map the cell under the image of a closed cell is, up to a path, the
  value of the map at the cell under it; in dimension zero this determines the map on
  components.
* On loops at the unit the map is the induced map of iterated loopings.
* For a symmetric monoidal target the image of a closed cell is a unique component of loops at
  the unit.
* Units go to units, and closed cells on cells with unit faces to those on their images.
* For bar constructions the map is the homomorphism on scalars, so doubling separates the
  closed cells of zero, one and two; in vector spaces it keeps the scalars apart.
* Disjoint unions go to products: the invariants of a family of closed manifolds and of their
  unions come from one closed cell of the target. With values in a commutative monoid this is an
  ordinary field theory: the invariant of a disjoint union is the sum of the invariants.
* The homotopies of a coherent map count: evaluation out of the cobar resolution of vector
  spaces has a closed cell at which its value is multiplication by `b` and whose image is the
  scalar `a`, for any two nonzero scalars; so it is given by no natural transformation when
  these differ.
* Field theories on bordisms: counting points with weight `a` sends a closed manifold of dimension
  zero to `a` times its number of points, so weight `3` gives the point `3` and the empty manifold
  `0`; the framed circle and closed oriented 4-manifolds are closed cells, at which every field
  theory has exactly one component of loops at the unit as its invariant.
* A closed cell is a value in the sense of `HigherCat.symmMonoidalFun.IsClosedValue` exactly
  when its image agrees with that of this map.
-/

namespace HigherCat

namespace ClosedCellsValueSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

section General

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The field theory of a natural transformation `α` acts on closed cells as `α`, followed by
the map of closed cells to the resolution. -/
theorem closedCellsValue_ofNatTrans (α : F ⟶ A) :
    symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans α) =
      closedCellsMap k α ≫ closedCellsMap k (symmMonoidalFun.resolutionUnit A) :=
  symmMonoidalFun.closedCellsMap_strictify_ofNatTrans k α

/-- The identity theory gives the map of closed cells to the resolution. -/
theorem closedCellsValue_id :
    symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans (𝟙 A)) =
      closedCellsMap k (symmMonoidalFun.resolutionUnit A) := by
  rw [closedCellsValue_ofNatTrans, closedCellsMap_id, Category.id_comp]

/-- For Kan levels the map of the identity theory is a weak homotopy equivalence in every
level. -/
theorem isWeakEquivalence_closedCellsValue_id
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans (𝟙 A))).app K) := by
  rw [closedCellsValue_id]
  exact isWeakEquivalence_closedCellsMap_app k _ kA
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
    (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) K

/-- In every dimension and level the cell under the image of a closed cell `c` lies in the path
component of the image in the resolution of the value of the coherent map `Z` at the cell
under `c`. -/
theorem π₀_mk_toCell_closedCellsValue (Z : (symmMonoidalFun F A).Obj)
    (K : Fin n → SimplexCategory) (c : ((closedCells k F).obj (op K)) _⦋0⦌) :
    SSet.π₀.mk ((closedCells.toCell k (symmMonoidalFun.resolution A) K).app (op ⦋0⦌)
        (((symmMonoidalFun.closedCellsValue k Z).app (op K)).app (op ⦋0⦌) c)) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex k K))).app (op ⦋0⦌)
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (n + k) → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj F) (G := Functor.uncurry.obj A)
          (((1 : ℕ), op (loopIndex k K)) : SegalGamma × _)
          ((closedCells.toCell k F K).app (op ⦋0⦌) c)).app (op ⦋0⦌) Z)) := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) c)
    (closedCellsMap_app_toCell k (symmMonoidalFun.strictify Z) K)
  exact (congrArg SSet.π₀.mk h).trans
    (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (loopIndex k K)) _)

/-- On the loops at an object of the unit part the map is the map of `k`-fold loopings induced
by `Z` through its strict model. -/
theorem ofLoop_comp_closedCellsValue (Z : (symmMonoidalFun F A).Obj) (e : (F.obj (0 : ℕ)).Obj) :
    closedCells.ofLoop k F e ≫ symmMonoidalFun.closedCellsValue k Z =
      iteratedLoopingMap k ((symmMonoidalFun.strictify Z).app (1 : ℕ))
          (objMap_app_gammaBase_of_eq (symmMonoidalFun.strictify Z)
            (rfl : objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e = _) (1 : ℕ)) ≫
        closedCells.ofLoop k (symmMonoidalFun.resolution A)
          (objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e) :=
  closedCells.ofLoop_comp_closedCellsMap k (symmMonoidalFun.strictify Z) rfl

/-- A closed cell `ω` of the target is a value of `Z` at `c` exactly when the images of `c`
and `ω` are equivalent objects of the closed cells of the resolution. -/
theorem isClosedValue_iff (Z : (symmMonoidalFun F A).Obj) (c : (closedCells k F).Obj)
    (ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k Z c ω ↔
      IsEquivalentObj (closedCells k (symmMonoidalFun.resolution A))
        (objMap (symmMonoidalFun.closedCellsValue k Z) c)
        (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) :=
  Iff.rfl

/-- The map of the restriction of `Z` along a natural transformation `ι` of the sources is the
map induced by `ι`, followed by that of `Z`. -/
theorem closedCellsValue_precomp {F' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (ι : F' ⟶ F) (Z : (symmMonoidalFun F A).Obj) :
    symmMonoidalFun.closedCellsValue k (objMap (symmMonoidalFun.precomp ι A) Z) =
      closedCellsMap k ι ≫ symmMonoidalFun.closedCellsValue k Z :=
  symmMonoidalFun.closedCellsMap_strictify_precomp k ι Z

/-- Units go to units: when the levels of `A⟨0⟩` are weakly contractible, a closed cell given
by a cell of `F⟨0⟩` goes into the component of the iterated identity of the unit of `A`. -/
theorem π₀_mk_closedCellsValue_ofZero (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (onesCells k (F.obj (0 : ℕ))).Obj) (a : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z)
        (objMap (closedCells.ofZero k F) e)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
        (objMap (closedCells.ofLoop k A a)
          (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A a (1 : ℕ))))) :=
  symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base k Z cA e a

/-- The closed cell on a cell `p` with unit faces goes to the closed cell of the resolution on
the image of `p` under the strict model. -/
theorem closedCellsValue_ofCell (Z : (symmMonoidalFun F A).Obj) (K : Fin n → SimplexCategory)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k F K p) :
    ((symmMonoidalFun.closedCellsValue k Z).app (op K)).app (op ⦋0⦌)
        (closedCells.ofCell k F K p h) =
      closedCells.ofCell k (symmMonoidalFun.resolution A) K
        ((((symmMonoidalFun.strictify Z).app (1 : ℕ)).app (op (loopIndex k K))).app (op ⦋0⦌) p)
        (h.app (symmMonoidalFun.strictify Z)) :=
  closedCellsMap_app_ofCell k _ K p h

end General

section Zero

/-- In dimension zero the closed cells are the cells of the value at `⟨1⟩`, and a cell goes
into the component of the image in the resolution of the value of `Z` at it. -/
theorem π₀_mk_closedCellsValue_zero {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 0)}
    (Z : (symmMonoidalFun F A).Obj) (K : Fin n → SimplexCategory)
    (x : ((F.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    SSet.π₀.mk (((symmMonoidalFun.closedCellsValue 0 Z).app (op K)).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app (op K)).app (op ⦋0⦌)
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj F) (G := Functor.uncurry.obj A)
          (((1 : ℕ), op K) : SegalGamma × _) x).app (op ⦋0⦌) Z)) :=
  symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op K) x

end Zero

/-- The sources' setting: for a symmetric monoidal target, top dimension and an object `e` of
the unit part, the image of a closed cell is, up to a path, the image of the loops at the unit
of exactly one component, the invariant in `Ωᵏ A`. -/
theorem existsUnique_π₀_loop_closedCellsValue {k : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + (k + 1))} (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun F A).Obj) (c : (closedCells (k + 1) F).Obj)
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃! w : SSet.π₀ ((iteratedLooping (k + 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).obj
        (op (zeroIndex 0))),
      SSet.mapπ₀ ((closedCellsMap (k + 1) (symmMonoidalFun.resolutionUnit A)).app
          (op (zeroIndex 0)))
        (SSet.mapπ₀ ((closedCells.ofLoop (k + 1) A e).app (op (zeroIndex 0))) w) =
      SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue (k + 1) Z) c) := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (hA.1 m).1.kanComplex_obj 0 M.unop
  have cA : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)) :=
    fun M => hA.isWeakEquivalence_toUnit_obj_zero M
  exact ((symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit (k + 1) A kA
    (op (zeroIndex 0))).comp
      (closedCells.bijective_mapπ₀_ofLoop (k + 1) A e kA cA (op (zeroIndex 0)))).existsUnique _

/-- The same in every positive dimension of the closed cells. -/
theorem existsUnique_π₀_loop_closedCellsValue_of_pos {k : ℕ} (hk : 0 < k)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)} (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun F A).Obj) (c : (closedCells k F).Obj) (e : (A.obj (0 : ℕ)).Obj) :
    ∃! w : SSet.π₀ ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).obj
        (op (zeroIndex 0))),
      SSet.mapπ₀ ((closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 0)))
        (SSet.mapπ₀ ((closedCells.ofLoop k A e).app (op (zeroIndex 0))) w) =
      SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z) c) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact existsUnique_π₀_loop_closedCellsValue hA Z c e

section Bar

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- For the iterated bar constructions and a homomorphism `φ`, the image of the closed cell of
scalar `x` lies in the component of the closed cells of scalar `φ x` and of no others. -/
theorem π₀_mk_closedCellsValue_barGamma_iff (φ : M →+ N)
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)))) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)))) ω) ↔
      barGamma.closedScalar k N ω = φ (barGamma.closedScalar k M c) :=
  barGamma.π₀_mk_closedCellsMap_strictify_eq_iff k φ c ω

end Bar

/-- Doubling on the natural numbers sends the closed cell of `1` to that of `2`, and not to
that of `1` or of `0`. -/
theorem closedCellsValue_double (k : ℕ) :
    ∃ (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj),
      barGamma.closedScalar k ℕ c = 1 ∧
      ∀ ω, SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans
          ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.id ℕ + AddMonoidHom.id ℕ))))) c) =
        SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
          ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)))) ω) ↔
        barGamma.closedScalar k ℕ ω = 2 := by
  obtain ⟨c, hc⟩ := (barGamma.closedScalar_bijective k ℕ).2 1
  refine ⟨c, hc, fun ω => (π₀_mk_closedCellsValue_barGamma_iff k _ c ω).trans ?_⟩
  rw [AddMonoidHom.add_apply, AddMonoidHom.id_apply, hc]

/-- In the vector spaces over a field the identity theory keeps the numbers apart: the closed
cell of the scalar `a` goes into the component of that of `b` only for `a = b`. -/
theorem π₀_mk_closedCellsValue_vectGamma_iff (K : Type u) [Field K] (E : TensorFamily K 0)
    (a b : K) :
    SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 1
        (symmMonoidalFun.ofNatTrans (𝟙 (vectGamma K)))) (vectGamma.scalarCell K E a)) =
      SSet.π₀.mk (objMap (closedCellsMap 1 (symmMonoidalFun.resolutionUnit (vectGamma K)))
        (vectGamma.scalarCell K E b)) ↔ a = b := by
  rw [closedCellsValue_id]
  refine ⟨fun h => (vectGamma.bijective_π₀_mk_scalarCell K E).1
    (closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq 1 (vectGamma K)
      (gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K)) h), fun h => by rw [h]⟩

/-! ### Disjoint unions -/

section Union

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The image under a map `⟨m⟩ ⟶ ⟨1⟩` of a closed cell over `⟨m⟩`, that is of a family of `m`
closed manifolds: one of them, or the disjoint union of some. -/
noncomputable def member (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)) {m : SegalGamma}
    (f : m ⟶ (1 : ℕ)) : relLooping k (F.map (SegalGamma.unitHom m)) ⟶ closedCells k F :=
  relLoopingMap k (𝟙 _) (F.map f) (symmMonoidalFun.map_unitHom_comp_map F f)

/-- Maps of closed cells commute with the images of families. -/
theorem relLoopingMap_comp_member (α : F ⟶ A) {m : SegalGamma} (f : m ⟶ (1 : ℕ)) :
    relLoopingMap k (α.app (0 : ℕ)) (α.app m) (α.naturality (SegalGamma.unitHom m)) ≫
      member A f = member F f ≫ closedCellsMap k α := by
  refine (relLoopingMap_comp k _ _ _ _ _ _ ?_).symm.trans
    ((relLoopingMap_congr k ?_ ?_ (α.naturality f).symm).trans
      (relLoopingMap_comp k _ _ _ _ _ (α.naturality _) _))
  · rw [Category.comp_id, ← α.naturality f, ← Category.assoc,
      symmMonoidalFun.map_unitHom_comp_map F f, Category.id_comp]
    exact α.naturality _
  · rw [Category.comp_id, ← α.naturality f, ← Category.assoc,
      symmMonoidalFun.map_unitHom_comp_map F f, Category.id_comp]
    exact α.naturality _
  · rw [Category.comp_id, Category.id_comp]

/-- Disjoint unions go to products: the invariants of the members of a family `c` of closed
manifolds and those of their unions are the images of one closed cell of the target. -/
theorem exists_member_closedCellsValue
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (Z : (symmMonoidalFun F A).Obj)
    {m : SegalGamma} (c : (relLooping k (F.map (SegalGamma.unitHom m))).Obj) :
    ∃ d : (relLooping k (A.map (SegalGamma.unitHom m))).Obj, ∀ f : m ⟶ (1 : ℕ),
      SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z) (objMap (member F f) c)) =
        SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
          (objMap (member A f) d)) := by
  let S := symmMonoidalFun.strictify Z
  let η := symmMonoidalFun.resolutionUnit A
  obtain ⟨q, hq⟩ := (isWeakEquivalence_relLoopingMap_app k (η.app (0 : ℕ)) (η.app m)
    (η.naturality (SegalGamma.unitHom m)) (kA _) (kA _)
    (symmMonoidalFun.kanComplex_resolution_obj_obj A _)
    (symmMonoidalFun.kanComplex_resolution_obj_obj A _)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _)
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _)
    (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk (objMap (relLoopingMap k (S.app (0 : ℕ))
      (S.app m) (S.naturality (SegalGamma.unitHom m))) c))
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  refine ⟨d, fun f => ?_⟩
  have h := congrArg (SSet.mapπ₀ ((member (symmMonoidalFun.resolution A) f).app
    (op (zeroIndex 0)))) hq.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (congrArg (fun t => objMap t c)
    (relLoopingMap_comp_member S f)).symm).trans (h.trans
      (congrArg SSet.π₀.mk (congrArg (fun t => objMap t d) (relLoopingMap_comp_member η f))))

end Union

section BarUnion

variable (k : ℕ) {N : Type u} [AddCommMonoid N]

/-- In the bar construction the union of two closed cells has the sum of their scalars. -/
theorem closedScalar_member_fold
    (d : (relLooping k (n := 0) (((barGamma (0 + k)).obj (AddCommMonCat.of N)).map
      (SegalGamma.unitHom (2 : ℕ)))).Obj) :
    barGamma.closedScalar k N (objMap (member _ SegalGamma.fold) d) =
      barGamma.closedScalar k N (objMap (member _ (SegalGamma.segalMorphism 2 0)) d) +
        barGamma.closedScalar k N (objMap (member _ (SegalGamma.segalMorphism 2 1)) d) := by
  let B := (barGamma (0 + k)).obj (AddCommMonCat.of N)
  let t : Fin 2 → boxSubmonoid N (loopIndex k (zeroIndex 0)) :=
    (relLooping.toCell k (B.map (SegalGamma.unitHom (2 : ℕ))) (zeroIndex 0)).app (op ⦋0⦌) d
  have h : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      barGamma.closedScalar k N (objMap (member B f) d) =
        boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (gammaPush f.hom.toFun t 0) := fun f =>
    congrArg (fun t : Fin 1 → boxSubmonoid N (loopIndex k (zeroIndex 0)) =>
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (t 0))
      (congrArg (fun s => s.app (op ⦋0⦌) d) (relLoopingMap_app_toCell k (𝟙 _) (B.map f)
        (symmMonoidalFun.map_unitHom_comp_map B f) (zeroIndex 0)))
  have h₀ : gammaPush SegalGamma.fold.hom.toFun t 0 = t 0 + t 1 := by
    simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]
  have h₁ : ∀ β : Fin 2, gammaPush (SegalGamma.segalMorphism 2 β).hom.toFun t 0 = t β := fun β => by
    fin_cases β <;> simp [gammaPush, Fin.sum_univ_two, SegalGamma.segalMorphism]
  rw [h, h, h, h₀, h₁, h₁]
  exact map_add _ _ _

/-- An ordinary field theory: where the closed cells of the target are the elements of a
commutative monoid `N`, the invariant of a disjoint union is the sum of the invariants. -/
theorem closedScalar_eq_add {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    (Z : (symmMonoidalFun F ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj)
    (c : (relLooping k (F.map (SegalGamma.unitHom (2 : ℕ)))).Obj)
    {x y s : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj}
    (hx : SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z)
        (objMap (member F (SegalGamma.segalMorphism 2 0)) c)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) x))
    (hy : SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z)
        (objMap (member F (SegalGamma.segalMorphism 2 1)) c)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) y))
    (hs : SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z)
        (objMap (member F SegalGamma.fold) c)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) s)) :
    barGamma.closedScalar k N s = barGamma.closedScalar k N x + barGamma.closedScalar k N y := by
  obtain ⟨d, hd⟩ := exists_member_closedCellsValue (barGamma.kanComplex_obj_obj (0 + k) N) Z c
  have key : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      {w : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj},
      SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k Z) (objMap (member F f) c)) =
        SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) w) →
      barGamma.closedScalar k N w = barGamma.closedScalar k N (objMap (member _ f) d) :=
    fun f w hw => ((barGamma.π₀_mk_closedCells_eq_iff k N _ _).1
      (closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq k _
        (barGamma.kanComplex_obj_obj (0 + k) N) (hw.symm.trans (hd f))))
  rw [key _ hx, key _ hy, key _ hs, closedScalar_member_fold]

end BarUnion

/-! ### A coherent map with nontrivial homotopies -/

/-- Evaluation out of the cobar resolution, through which every coherent map factors, acts on
closed cells as the map from the cobar resolution to the resolution. -/
theorem closedCellsValue_cobarEval {n k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    symmMonoidalFun.closedCellsValue k (symmMonoidalFun.cobarEval A) =
      closedCellsMap k (symmMonoidalFun.cobarToResolution A) :=
  congrArg (closedCellsMap k) (symmMonoidalFun.strictify_cobarEval A)

/-- For an edge from a cell `b` to a cell `a` with unit faces, evaluation out of the cobar
resolution has value `b` at some cell with unit faces, and the map sends the closed cell on
it into the component of the closed cell on `a`, not on its value `b`. -/
theorem exists_closedCellsValue_cobarEval {n k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    {a b : ((A.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex n)))) _⦋0⦌}
    (ha : closedCells.HasUnitFaces k A (zeroIndex n) a) (edge : SSet.Edge b a)
    {ω : (closedCells k A).Obj} (hω : closedCells.ofCell k A (zeroIndex n) a ha = ω) :
    ∃ (p : (((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).obj
        (op (loopIndex k (zeroIndex n)))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces k (symmMonoidalFun.cobarGamma A) (zeroIndex n) p),
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (n + k) → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj (symmMonoidalFun.cobarGamma A))
          (G := Functor.uncurry.obj A)
          (((1 : ℕ), op (loopIndex k (zeroIndex n))) : SegalGamma × _) p).app
            (op ⦋0⦌) (symmMonoidalFun.cobarEval A) = b ∧
        SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue k (symmMonoidalFun.cobarEval A))
            (closedCells.ofCell k (symmMonoidalFun.cobarGamma A) (zeroIndex n) p hp)) =
          SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) := by
  subst hω
  exact symmMonoidalFun.exists_hasUnitFaces_cobarEval A (zeroIndex n) ha edge

/-- In vector spaces the invariant is not read off the value at the cell alone: for nonzero
scalars `a` and `b` a coherent map has at some cell with unit faces the value multiplication
by `b`, while the invariant of the closed cell on it is `a` and no other scalar. -/
theorem exists_closedCellsValue_vectGamma_homotopies (K : Type u) [Field K] (E : TensorFamily K 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (p : (((symmMonoidalFun.cobarGamma (vectGamma K)).obj (1 : ℕ)).obj
        (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces (n := 0) 1 (symmMonoidalFun.cobarGamma (vectGamma K))
        (zeroIndex 0) p),
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj (symmMonoidalFun.cobarGamma (vectGamma K)))
          (G := Functor.uncurry.obj (vectGamma K))
          (((1 : ℕ), op (loopIndex 1 (zeroIndex 0))) : SegalGamma × _) p).app (op ⦋0⦌)
            (symmMonoidalFun.cobarEval (vectGamma K)) =
          isoNerveEdge (TensorFamily.scalarEnd E b) ∧
        ∀ c : K, SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue (n := 0) 1
              (symmMonoidalFun.cobarEval (vectGamma K)))
              (closedCells.ofCell 1 (symmMonoidalFun.cobarGamma (vectGamma K)) (zeroIndex 0) p hp)) =
            SSet.π₀.mk (objMap (closedCellsMap 1 (symmMonoidalFun.resolutionUnit (vectGamma K)))
              (vectGamma.scalarCell K E c)) ↔ a = c := by
  have : SSet.KanComplex (((vectGamma K).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) :=
    gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K) (1 : ℕ) (op (loopIndex 1 (zeroIndex 0)))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq
    (((vectGamma K).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0))))
    (x := isoNerveEdge (TensorFamily.scalarEnd E b)) (y := isoNerveEdge (TensorFamily.scalarEnd E a))
    (π₀_mk_isoNerveEdge_eq _ _ (TensorFamily.scalarEndArrowIso E hb ha))
  obtain ⟨p, hp, hv, hπ⟩ := exists_closedCellsValue_cobarEval (n := 0) (k := 1) (vectGamma K)
    (gammaNerve.hasUnitFaces_isoNerveEdge (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)) e
    (ω := vectGamma.scalarCell K E a)
    (gammaNerve.ofCell_isoNerveEdge (tensorFamilyGamma K) (TensorFamily.scalarEnd E a))
  refine ⟨p, hp, hv, fun c => ?_⟩
  have h := π₀_mk_closedCellsValue_vectGamma_iff K E a c
  rw [closedCellsValue_id] at h
  rw [hπ]
  exact h

/-- Over a field with two distinct nonzero scalars the coherent map of the last test is given by
no natural transformation: one would send the closed cell to its value `b`, not to `a`. -/
theorem cobarEval_vectGamma_ne_ofNatTrans (K : Type u) [Field K] (E : TensorFamily K 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (α : symmMonoidalFun.cobarGamma (vectGamma K) ⟶ vectGamma K) :
    symmMonoidalFun.cobarEval (vectGamma K) ≠ symmMonoidalFun.ofNatTrans α := by
  intro h
  obtain ⟨p, hp, hv, hπ⟩ := exists_closedCellsValue_vectGamma_homotopies K E ha hb
  refine hab ((hπ b).1 ?_)
  rw [h, closedCellsValue_ofNatTrans]
  rw [h] at hv
  refine congrArg SSet.π₀.mk (congrArg (objMap (closedCellsMap 1
    (symmMonoidalFun.resolutionUnit (vectGamma K)))) ?_)
  refine (closedCellsMap_app_ofCell (n := 0) 1 α (zeroIndex 0) p hp).trans ?_
  refine Eq.trans ?_ (gammaNerve.ofCell_isoNerveEdge (tensorFamilyGamma K)
    (TensorFamily.scalarEnd E b))
  congr 1
  exact (coherentNat.evalAt_ofNatTrans _ _ _).symm.trans hv

/-! ### Field theories on bordisms -/

section Bordism

open HigherBord Bundle
open scoped Manifold ContDiff

/-- The invariant of a closed manifold of dimension zero: the field theory on bordisms that
weights each point by `a` sends it into the component of `a` times its number of points, and of
no other element of the target. -/
theorem π₀_mk_closedCellsValue_countTrans_iff {M : Type} [AddCommMonoid M] (a : M)
    (c : (closedCells 0 (n := 0) (PBordGamma 0 0)).Obj)
    (v : (closedCells 0 (n := 0) ((gammaConst 0).obj (AddCommMonCat.of M))).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 0
        (symmMonoidalFun.ofNatTrans (PBordGamma.countTrans a))) c) =
      SSet.π₀.mk (objMap (closedCellsMap 0 (symmMonoidalFun.resolutionUnit
        ((gammaConst 0).obj (AddCommMonCat.of M)))) v) ↔
      gammaConst.toElement v = (PBordGamma.total c 0).ncard • a := by
  have kA : ∀ (m : SegalGamma) K,
      SSet.KanComplex ((((gammaConst 0).obj (AddCommMonCat.of M)).obj m).obj K) :=
    fun _ _ => discrete_kanComplex _
  have hs : TotalInf.vertexSlice (PBordGamma.total c 0) = PBordGamma.total c 0 :=
    Set.inter_eq_left.2 fun z _ => Subsingleton.elim (α := ExtSimplex 0) _ _
  rw [closedCellsValue_ofNatTrans, ← hs]
  have e : gammaConst.toElement (objMap (closedCellsMap 0 (PBordGamma.countTrans a)) c) =
      (TotalInf.vertexSlice (PBordGamma.total c 0)).ncard • a := rfl
  rw [← e]
  constructor
  · intro h
    have : SSet.KanComplex ((closedCells 0 (n := 0)
        ((gammaConst 0).obj (AddCommMonCat.of M))).obj (op (zeroIndex 0))) := kA _ _
    obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq _
      (closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq 0 _ kA h)
    exact congrArg gammaConst.toElement (d.src_eq.symm.trans d.tgt_eq).symm
  · intro h
    have h' : v = objMap (closedCellsMap 0 (PBordGamma.countTrans a)) c :=
      funext fun j => by rw [Subsingleton.elim j 0]; exact h
    rw [h']
    rfl

/-- With weight `3` the invariant of a point is `3` and that of the empty manifold is `0`: two
closed manifolds are told apart, and the point is not read as one. -/
theorem exists_closedCellsValue_point :
    ∃ c : (closedCells 0 (n := 0) (PBordGamma 0 0)).Obj,
      PBordGamma.total c 0 = {x | x.1 = 0} ∧
      ∀ v : (closedCells 0 (n := 0) ((gammaConst 0).obj (AddCommMonCat.of ℕ))).Obj,
        (SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 0
            (symmMonoidalFun.ofNatTrans (PBordGamma.countTrans (3 : ℕ)))) c) =
          SSet.π₀.mk (objMap (closedCellsMap 0 (symmMonoidalFun.resolutionUnit
            ((gammaConst 0).obj (AddCommMonCat.of ℕ)))) v) ↔
          gammaConst.toElement v = 3) ∧
        (SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 0
            (symmMonoidalFun.ofNatTrans (PBordGamma.countTrans (3 : ℕ))))
              (PBordGamma.empty 0 0 1)) =
          SSet.π₀.mk (objMap (closedCellsMap 0 (symmMonoidalFun.resolutionUnit
            ((gammaConst 0).obj (AddCommMonCat.of ℕ)))) v) ↔
          gammaConst.toElement v = 0) := by
  obtain ⟨c, hc⟩ := (PBordGammaSanity.exists_point_iff 0 (op (zeroIndex 0))).2 rfl
  refine ⟨c, hc, fun v => ⟨(π₀_mk_closedCellsValue_countTrans_iff 3 c v).trans ?_,
    (π₀_mk_closedCellsValue_countTrans_iff 3 _ v).trans ?_⟩⟩
  · have h : PBordGamma.total c 0 =
        {((0 : ℕ → ℝ), (fun i => i.elim0), ExtSimplex.vertex 0)} := by
      rw [hc]
      ext x
      exact ⟨fun hx => Prod.ext hx
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := ExtSimplex 0) _ _)),
        fun hx => hx ▸ rfl⟩
    rw [h, Set.ncard_singleton, one_smul]
  · have h : PBordGamma.total (PBordGamma.empty 0 0 1) 0 = ∅ := rfl
    rw [h, Set.ncard_empty, zero_smul]

/-- The setting of the sources in dimension one: the framed circle is a closed cell, and at it
every field theory with values in a symmetric monoidal category has as invariant exactly one
component of loops at the unit. -/
theorem exists_closedCell_circle :
    ∃ c : (closedCells 1 (n := 0) (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (0 + 1))).Obj,
      (closedCells.toCell 1 _ (zeroIndex 0)).app (op ⦋0⦌) c =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).map
            (eqToHom (loopIndex_zeroIndex 1)).op).app (op ⦋0⦌) PBordStrGamma.circle ∧
      ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + (0 + 1))}, IsSymmetricMonoidal A →
        ∀ (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (0 + (0 + 1))) A).Obj)
          (e : (A.obj (0 : ℕ)).Obj),
        ∃! w : SSet.π₀ ((iteratedLooping 1 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).obj
            (op (zeroIndex 0))),
          SSet.mapπ₀ ((closedCellsMap 1 (symmMonoidalFun.resolutionUnit A)).app
              (op (zeroIndex 0)))
            (SSet.mapπ₀ ((closedCells.ofLoop 1 A e).app (op (zeroIndex 0))) w) =
          SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 1 Z) c) := by
  have hs := PBordStrGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 (zeroIndex 0)
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 1)).op).app (op ⦋0⦌) PBordStrGamma.circle)
    fun L φ i _ hφ => by
      have h := ClosedManifoldSanity.reindex_eq_empty
        (ClosedManifoldSanity.isClosedOrientedManifold_circle)
        (k' := fun i => (L i).len)
        (fun i => ((φ ≫ eqToHom (loopIndex_zeroIndex 1)) i).toOrderHom) i
        (((φ ≫ eqToHom (loopIndex_zeroIndex 1)) i).toOrderHom 0)
        (fun a => congrArg (eqToHom (loopIndex_zeroIndex 1) i).toOrderHom (hφ a 0))
      have h2 : (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
            ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).map
              (eqToHom (loopIndex_zeroIndex 1)).op).app (op ⦋0⦌) PBordStrGamma.circle) =
          (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).map
            (φ ≫ eqToHom (loopIndex_zeroIndex 1)).op).app (op ⦋0⦌) PBordStrGamma.circle := by
        rw [op_comp, Functor.map_comp]
        rfl
      exact (congrArg (fun q : StableStrTuple _ _ 1 1 1 (fun i => (L i).len) 0 => q.1.2 0) h2).trans h
  exact ⟨closedCells.ofParallel 1 _ (zeroIndex 0) _ _ hs,
    closedCells.toCell_ofParallel 1 _ (zeroIndex 0) _ _ hs,
    fun hA Z e => existsUnique_π₀_loop_closedCellsValue hA Z _ e⟩

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle 4 E).TotalSpace}
  {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 4) M] {o : Manifold.Orientation (𝓡∂ 4) M}

/-- The setting of the sources in top dimension four: a closed oriented 4-manifold is a closed
cell of the bordisms, at which a field theory has exactly one component of loops at the unit of
the target as its invariant. -/
theorem existsUnique_π₀_loop_closedCellsValue_closedFourManifold
    (hM : PBordStrGamma.IsClosedOrientedManifold pr φ p M o)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)} (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun (n := 0 + 4) (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj)
    (e : (A.obj (0 : ℕ)).Obj) :
    ∃ c : (closedCells 4 (n := 0)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)).Obj,
      (closedCells.toCell 4 (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
          (zeroIndex 0)).app (op ⦋0⦌) c =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
          (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p ∧
      ∃! w : SSet.π₀ ((iteratedLooping 4 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).obj
          (op (zeroIndex 0))),
        SSet.mapπ₀ ((closedCellsMap 4 (symmMonoidalFun.resolutionUnit A)).app
            (op (zeroIndex 0)))
          (SSet.mapπ₀ ((closedCells.ofLoop 4 A e).app (op (zeroIndex 0))) w) =
        SSet.π₀.mk (objMap (symmMonoidalFun.closedCellsValue 4 Z) c) := by
  obtain ⟨c, hc⟩ := hM.exists_toCell_app_eq
  exact ⟨c, hc, existsUnique_π₀_loop_closedCellsValue_of_pos (by norm_num) hA Z c e⟩

end Bordism

end ClosedCellsValueSanity

end HigherCat
