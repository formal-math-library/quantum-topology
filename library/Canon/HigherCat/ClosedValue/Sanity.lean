import Canon.HigherCat.ClosedValue
import Canon.HigherCat.ClosedValue.Witnesses.UnitEndomorphisms
import Canon.HigherCat.DwyerKan.Sanity
import Canon.Lemmas.Bordism.Higher.ClosedManifoldCell
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedCellsConst
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.HigherCat.UnitEndomorphismsPath
import Canon.TensorCat.TC.Presentation

/-!
# Tests for the value of a field theory on a closed cell

The value of a natural transformation is tested in every dimension. The other tests are stated
for closed cells of top dimension, where the closed cells form one space and the relation
compares path components in it.
-/

namespace HigherCat

namespace ClosedValueSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

/-! ### The value is one path component of closed cells -/

section Component

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The value is determined up to path components: if the levels of `A` are Kan complexes, two
closed cells of `A` that are both values of `Z` on the closed cell `c` lie in one path
component of the closed cells of `A`. -/
theorem π₀_mk_eq_of_isClosedValue
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    {Z : (symmMonoidalFun F A).Obj} {c : (closedCells k F).Obj} {ω ω' : (closedCells k A).Obj}
    (h : symmMonoidalFun.IsClosedValue k Z c ω) (h' : symmMonoidalFun.IsClosedValue k Z c ω') :
    SSet.π₀.mk ω = SSet.π₀.mk ω' := by
  have h₁ : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) := h
  have h₂ : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω') := h'
  apply (symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k A kA
    (op (zeroIndex 0))).1
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact h₁.symm.trans h₂

/-- Every field theory has a value on every closed cell: if the levels of `A` are Kan
complexes, some closed cell of `A` is the value of `Z` on `c`. -/
theorem exists_isClosedValue (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (Z : (symmMonoidalFun F A).Obj) (c : (closedCells k F).Obj) :
    ∃ ω : (closedCells k A).Obj, symmMonoidalFun.IsClosedValue k Z c ω := by
  obtain ⟨w, hw⟩ := (symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k A kA
    (op (zeroIndex 0))).2
    (SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c))
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective w
  rw [SSet.mapπ₀_mk] at hw
  exact ⟨ω, hw.symm⟩

/-- The values of `Z` on `c` are the closed cells of exactly one path component. -/
theorem existsUnique_π₀_forall_isClosedValue_iff
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (Z : (symmMonoidalFun F A).Obj) (c : (closedCells k F).Obj) :
    ∃! w : SSet.π₀ ((closedCells k A).obj (op (zeroIndex 0))),
      ∀ ω : (closedCells k A).Obj, symmMonoidalFun.IsClosedValue k Z c ω ↔ SSet.π₀.mk ω = w := by
  obtain ⟨ω₀, h₀⟩ := exists_isClosedValue kA Z c
  have hb := symmMonoidalFun.bijective_mapπ₀_closedCellsMap_resolutionUnit k A kA
    (op (zeroIndex 0))
  have h₁ : SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω₀) := h₀
  refine ⟨SSet.π₀.mk ω₀, fun ω => ⟨fun h => π₀_mk_eq_of_isClosedValue kA h h₀, fun h => ?_⟩,
    fun w hw => ((hw ω₀).1 h₀).symm⟩
  have h₂ := congrArg (SSet.mapπ₀ ((closedCellsMap k
    (symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 0)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
  exact h₁.trans h₂.symm

/-- The relation depends only on the path components of the two closed cells. -/
theorem isClosedValue_congr {Z : (symmMonoidalFun F A).Obj} {c c' : (closedCells k F).Obj}
    {ω ω' : (closedCells k A).Obj} (hc : SSet.π₀.mk c = SSet.π₀.mk c')
    (hω : SSet.π₀.mk ω = SSet.π₀.mk ω') :
    symmMonoidalFun.IsClosedValue k Z c ω ↔ symmMonoidalFun.IsClosedValue k Z c' ω' := by
  have h₁ := congrArg (SSet.mapπ₀ ((closedCellsMap k
    (symmMonoidalFun.strictify Z)).app (op (zeroIndex 0)))) hc
  have h₂ := congrArg (SSet.mapπ₀ ((closedCellsMap k
    (symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 0)))) hω
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁ h₂
  exact ⟨fun h => h₁.symm.trans (Eq.trans h h₂), fun h => h₁.trans (Eq.trans h h₂.symm)⟩

/-- For a symmetric monoidal target the value is an endomorphism of the unit, as in the sources:
at an object `e` of the unit part, the `(k + 1)`-fold loops whose closed cells are the values of `Z`
on `c` form exactly one path component of the loops at the unit. -/
theorem existsUnique_π₀_loop_isClosedValue {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + (k + 1))}
    (hA : IsSymmetricMonoidal A) (Z : (symmMonoidalFun F A).Obj)
    (c : (closedCells (k + 1) F).Obj) (e : (A.obj (0 : ℕ)).Obj) :
    ∃! w : SSet.π₀ ((iteratedLooping (k + 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).obj
        (op (zeroIndex 0))),
      ∀ ℓ : (iteratedLooping (k + 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
        symmMonoidalFun.IsClosedValue (k + 1) Z c (objMap (closedCells.ofLoop (k + 1) A e) ℓ) ↔
          SSet.π₀.mk ℓ = w := by
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (hA.1 m).1.kanComplex_obj 0 M.unop
  have cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)) :=
    fun M => hA.isWeakEquivalence_toUnit_obj_zero M
  have hb := closedCells.bijective_mapπ₀_ofLoop (k + 1) A e kA cA (op (zeroIndex 0))
  obtain ⟨ω, hω⟩ := exists_isClosedValue kA Z c
  obtain ⟨w, hw⟩ := hb.2 (SSet.π₀.mk ω)
  obtain ⟨ℓ₀, rfl⟩ := SSet.π₀.mk_surjective w
  rw [SSet.mapπ₀_mk] at hw
  refine ⟨SSet.π₀.mk ℓ₀, fun ℓ => ⟨fun h => hb.1 ?_, fun h => ?_⟩, fun w' hw' => ?_⟩
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (π₀_mk_eq_of_isClosedValue kA h hω).trans hw.symm
  · refine (isClosedValue_congr rfl ?_).1 hω
    exact hw.symm.trans ((SSet.mapπ₀_mk _ ℓ₀).symm.trans
      ((congrArg (SSet.mapπ₀ ((closedCells.ofLoop (k + 1) A e).app (op (zeroIndex 0)))) h.symm).trans
        (SSet.mapπ₀_mk _ ℓ)))
  · exact ((hw' ℓ₀).1 ((isClosedValue_congr rfl hw.symm).1 hω)).symm

end Component

/-! ### Strict functors -/

section Strict

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The value of the field theory of a natural transformation `α` on a closed cell is the
image of the closed cell under `α`, for closed cells of every dimension in functors to
multi-simplicial spaces of every dimension. -/
theorem isClosedValue_ofNatTrans (α : F ⟶ A) (c : (closedCells k F).Obj) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans α) c
      (objMap (closedCellsMap k α) c) := by
  unfold symmMonoidalFun.IsClosedValue
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans]
  exact IsEquivalentObj.refl _ _

/-- Every closed cell that is equivalent, as an object of the closed cells of `A`, to the
image of a closed cell under a natural transformation `α` is a value of the field theory of
`α` on it. -/
theorem isClosedValue_ofNatTrans_of_isEquivalentObj (α : F ⟶ A) (c : (closedCells k F).Obj)
    (ω : (closedCells k A).Obj)
    (h : IsEquivalentObj (closedCells k A) (objMap (closedCellsMap k α) c) ω) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans α) c ω := by
  unfold symmMonoidalFun.IsClosedValue
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans]
  exact IsEquivalentObj.map (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) h

/-- The identity field theory takes every closed cell to itself. -/
theorem isClosedValue_id (c : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans (𝟙 A)) c c := by
  have h := isClosedValue_ofNatTrans (𝟙 A) c
  rwa [closedCellsMap_id] at h

end Strict

section StrictSpace

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- For a natural transformation `α` into a functor with Kan levels, the values on a closed
cell are the closed cells in the path component of its image under `α`. -/
theorem isClosedValue_ofNatTrans_iff
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (α : F ⟶ A)
    (c : (closedCells k F).Obj) (ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans α) c ω ↔
      SSet.π₀.mk (objMap (closedCellsMap k α) c) = SSet.π₀.mk ω :=
  ⟨fun h => π₀_mk_eq_of_isClosedValue kA (isClosedValue_ofNatTrans α c) h,
    fun h => (isClosedValue_congr rfl h).1 (isClosedValue_ofNatTrans α c)⟩

/-- The identity field theory of a functor with Kan levels takes a closed cell to the closed
cells of its path component, and to no others. -/
theorem isClosedValue_id_iff (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (c ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans (𝟙 A)) c ω ↔
      SSet.π₀.mk c = SSet.π₀.mk ω := by
  have h := isClosedValue_ofNatTrans_iff kA (𝟙 A) c ω
  rwa [closedCellsMap_id] at h

end StrictSpace

/-! ### The unit -/

section Unit

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- Every field theory takes the closed cells that come from the value at `⟨0⟩` of its
source to the closed cells that come from the value at `⟨0⟩` of its target, when the levels
of the latter are weakly contractible: for bordisms, the empty manifold goes to the identity
of the unit. -/
theorem isClosedValue_ofZero (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (onesCells k (F.obj (0 : ℕ))).Obj) (e' : (onesCells k (A.obj (0 : ℕ))).Obj) :
    symmMonoidalFun.IsClosedValue k Z (objMap (closedCells.ofZero k F) e)
      (objMap (closedCells.ofZero k A) e') :=
  symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero k Z cA (op (zeroIndex 0)) e e'

/-- Every field theory takes the closed cells that come from the value at `⟨0⟩` of its
source to the iterated identity of the image in `A⟨1⟩` of any object of `A⟨0⟩`, the unit, as
a closed cell, when the levels of `A⟨0⟩` are weakly contractible. -/
theorem isClosedValue_ofZero_ofLoop_base (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (onesCells k (F.obj (0 : ℕ))).Obj) (a : (A.obj (0 : ℕ)).Obj) :
    symmMonoidalFun.IsClosedValue k Z (objMap (closedCells.ofZero k F) e)
      (objMap (closedCells.ofLoop k A a)
        (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A a (1 : ℕ)))) :=
  symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base k Z cA e a

/-- The cell of `A⟨1⟩` under the closed cell that comes from a cell of `A⟨0⟩` is the image of
that cell under the map of `⟨0⟩ ⟶ ⟨1⟩`. -/
theorem toCell_ofZero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k))
    (e : (onesCells k (A.obj (0 : ℕ))).Obj) :
    (closedCells.toCell k A (zeroIndex 0)).app (op ⦋0⦌) (objMap (closedCells.ofZero k A) e) =
      ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌)
        ((onesCells.toCell k (A.obj (0 : ℕ)) (zeroIndex 0)).app (op ⦋0⦌) e) :=
  congrArg (fun t => t.app (op ⦋0⦌) e) (closedCells.ofZero_app_toCell k A (zeroIndex 0))

end Unit

/-! ### Iterated bar constructions of commutative monoids -/

section Bar

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The closed cells of dimension `k` of the `k`-fold bar construction of a commutative monoid
`M` are the elements of `M`. -/
theorem closedScalar_bijective (M : Type u) [AddCommMonoid M] :
    Function.Bijective (barGamma.closedScalar k M) :=
  barGamma.closedScalar_bijective k M

/-- Two closed cells of the bar construction lie in one path component only if they are
equal. -/
theorem π₀_mk_closedCells_barGamma_injective (M : Type u) [AddCommMonoid M] :
    Function.Injective (SSet.π₀.mk
      (X := (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj
        (op (zeroIndex 0)))) :=
  fun _ _ h => (barGamma.closedScalar_bijective k M).1
    ((barGamma.π₀_mk_closedCells_eq_iff k M _ _).1 h)

/-- The field theory between `k`-fold bar constructions induced by a homomorphism `φ` of
commutative monoids takes the closed cell of scalar `x` to the closed cell of scalar `φ x`,
and to no other closed cell. -/
theorem isClosedValue_barGamma_iff (φ : M →+ N)
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj) :
    symmMonoidalFun.IsClosedValue k
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ))) c ω ↔
      barGamma.closedScalar k N ω = φ (barGamma.closedScalar k M c) :=
  barGamma.π₀_mk_closedCellsMap_strictify_eq_iff k φ c ω

/-- Doubling the natural numbers: the closed cell of scalar `3` has the closed cell of scalar
`6` as its value. -/
theorem isClosedValue_barGamma_double_three_six
    (c ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj)
    (hc : barGamma.closedScalar k ℕ c = 3) (hω : barGamma.closedScalar k ℕ ω = 6) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans
      ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ))))) c ω := by
  rw [isClosedValue_barGamma_iff, hc, hω]
  rfl

/-- Doubling the natural numbers: the closed cell of scalar `5` is not the value of the closed
cell of scalar `3`. -/
theorem not_isClosedValue_barGamma_double_three_five
    (c ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj)
    (hc : barGamma.closedScalar k ℕ c = 3) (hω : barGamma.closedScalar k ℕ ω = 5) :
    ¬ symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans
      ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ))))) c ω := by
  rw [isClosedValue_barGamma_iff, hc, hω]
  decide

/-- There are closed cells of the bar construction of the natural numbers with scalars `3`
and `5`, so the two tests above are about existing cells, and the relation fails for some
field theory and closed cells. -/
theorem exists_not_isClosedValue :
    ∃ (c ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj),
      ¬ symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans
        ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ))))) c ω := by
  obtain ⟨c, hc⟩ := (barGamma.closedScalar_bijective k ℕ).2 3
  obtain ⟨ω, hω⟩ := (barGamma.closedScalar_bijective k ℕ).2 5
  exact ⟨c, ω, not_isClosedValue_barGamma_double_three_five k c ω hc hω⟩

/-- The zero homomorphism takes every closed cell to the closed cell of scalar `0`, the
identity of the unit. -/
theorem isClosedValue_barGamma_zero_iff
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj) :
    symmMonoidalFun.IsClosedValue k (symmMonoidalFun.ofNatTrans
        ((barGamma (0 + k)).map (AddCommMonCat.ofHom (0 : M →+ N)))) c ω ↔
      barGamma.closedScalar k N ω = 0 :=
  isClosedValue_barGamma_iff k (0 : M →+ N) c ω

end Bar

/-! ### Vector spaces: a field theory assigns a number to a closed cell -/

section Vect

variable (K : Type u) [Field K]

/-- A field theory with values in the vector spaces over a field `K` under the tensor product
assigns a number to every closed cell of dimension one of its source: exactly one scalar `a`
has the closed cell of multiplication by `a` on the unit object as a value. -/
theorem existsUnique_isClosedValue_vectGamma_scalarCell
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (0 + 1)}
    (Z : (symmMonoidalFun F (vectGamma K)).Obj) (c : (closedCells 1 F).Obj)
    (E : TensorFamily K 0) :
    ∃! a : K, symmMonoidalFun.IsClosedValue 1 Z c (vectGamma.scalarCell K E a) := by
  obtain ⟨w, hw, -⟩ := existsUnique_π₀_forall_isClosedValue_iff
    (gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K)) Z c
  obtain ⟨a, ha⟩ := (vectGamma.bijective_π₀_mk_scalarCell K E).2 w
  exact ⟨a, (hw _).2 ha, fun b hb =>
    (vectGamma.bijective_π₀_mk_scalarCell K E).1 (((hw _).1 hb).trans ha.symm)⟩

/-- The identity field theory of the vector spaces takes the closed cell of a scalar to the
closed cell of the same scalar and of no other. -/
theorem isClosedValue_id_vectGamma_scalarCell_iff (E : TensorFamily K 0) (a b : K) :
    symmMonoidalFun.IsClosedValue 1 (symmMonoidalFun.ofNatTrans (𝟙 (vectGamma K)))
        (vectGamma.scalarCell K E a) (vectGamma.scalarCell K E b) ↔ a = b :=
  (isClosedValue_id_iff (gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K)) _ _).trans
    (vectGamma.bijective_π₀_mk_scalarCell K E).1.eq_iff

/-- The value at a closed cell is not decided by the cell under it up to paths of cells. The
closed cells of two different nonzero scalars have their cells in one path component of the
space of arrows of the vector spaces, multiplication by `a` and multiplication by `b` being
isomorphic as arrows, and yet the identity field theory does not take the one to the other:
a path of arrows may move the two ends, which a path of closed cells keeps in the unit
part. -/
theorem π₀_mk_toCell_eq_and_not_isClosedValue_id_vectGamma (E : TensorFamily K 0) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (vectGamma K) (zeroIndex 0)).app (op ⦋0⦌)
        (vectGamma.scalarCell K E a)) =
      SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (vectGamma K) (zeroIndex 0)).app (op ⦋0⦌)
        (vectGamma.scalarCell K E b)) ∧
      ¬ symmMonoidalFun.IsClosedValue 1 (symmMonoidalFun.ofNatTrans (𝟙 (vectGamma K)))
        (vectGamma.scalarCell K E a) (vectGamma.scalarCell K E b) :=
  ⟨vectGamma.π₀_mk_toCell_scalarCell_eq K E ha hb,
    fun h => hab ((isClosedValue_id_vectGamma_scalarCell_iff K E a b).1 h)⟩

/-- Every closed cell of dimension one of the vector spaces is the closed cell of exactly one
scalar, up to a path of closed cells. -/
theorem existsUnique_π₀_mk_eq_vectGamma_scalarCell (E : TensorFamily K 0)
    (ω : (closedCells (n := 0) 1 (vectGamma K)).Obj) :
    ∃! a : K, SSet.π₀.mk (vectGamma.scalarCell K E a) = SSet.π₀.mk ω :=
  (vectGamma.bijective_π₀_mk_scalarCell K E).existsUnique _

/-- The cell under the closed cell of a scalar `a` is the arrow of the classification diagram
of the category of vector spaces given by the endomorphism of the unit object that multiplies
the unit line by `a`. -/
theorem toCell_vectGamma_scalarCell (E : TensorFamily K 0) (a : K) :
    (closedCells.toCell (n := 0) 1 (vectGamma K) (zeroIndex 0)).app (op ⦋0⦌)
        (vectGamma.scalarCell K E a) =
      isoNerveEdge (TensorFamily.scalarEnd E a) :=
  gammaNerve.toCell_closedCell (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)

/-- The endomorphism under the closed cell of a scalar `a` sends the unit of the ambient
algebra, which spans the unit line, to `a` times the unit. -/
theorem scalarEnd_app_one (E : TensorFamily K 0) (a : K) :
    (((TensorFamily.scalarEnd E a).app {1} ⟨1, TensorFamily.one_mem_V_unitObj E⟩ :
      (TensorFamily.unitObj E).V {1}) : (TensorFamily.unitObj E).R) = a • 1 := by
  rw [TensorFamily.scalarEnd_app]
  rfl

end Vect

/-! ### Values that are loops at the unit -/

section Loop

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
  (Z : (symmMonoidalFun F A).Obj)
  (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) {e : (A.obj (0 : ℕ)).Obj}

variable {Z p} in
/-- A cell whose value is a loop is closed: in each of its `k` directions it has the faces of
the unit cell under it. -/
theorem hasUnitFaces_of_isLoopValue
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : symmMonoidalFun.IsLoopValue k Z p e ℓ) : closedCells.HasUnitFaces k F (zeroIndex 0) p :=
  h.hasUnitFaces

/-- No loop is the value at a cell that is not closed. -/
theorem not_isLoopValue_of_not_hasUnitFaces
    (hp : ¬ closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ¬ symmMonoidalFun.IsLoopValue k Z p e ℓ :=
  symmMonoidalFun.not_isLoopValue_of_not_hasUnitFaces Z p hp ℓ

/-- A closed cell `p` is the cell under the closed cell on it, the one whose value is
taken. -/
theorem toCell_ofCell (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p) :
    (closedCells.toCell k F (zeroIndex 0)).app (op ⦋0⦌)
      (closedCells.ofCell k F (zeroIndex 0) p hp) = p :=
  closedCells.toCell_ofCell k F (zeroIndex 0) p hp

/-- For a closed cell `p`, a loop is the value at `p` exactly when its closed cell is the
value at the closed cell on `p`, which is `p` with the cells of the unit part on its faces and
constant paths. -/
theorem isLoopValue_iff_isClosedValue (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔
      symmMonoidalFun.IsClosedValue k Z (closedCells.ofCell k F (zeroIndex 0) p hp)
        (objMap (closedCells.ofLoop k A e) ℓ) :=
  symmMonoidalFun.isLoopValue_iff Z p hp ℓ

/-- No choice enters the closed cell on `p`: if `p` has the faces of the image of any cell
`e₁` of the unit part `F⟨0⟩`, then a loop is the value at `p` exactly when its closed cell is
the value at `p` with the faces of `e₁` and constant paths. -/
theorem isLoopValue_iff_isClosedValue_ofParallel
    (e₁ : ((F.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
    (h₁ : HaveSameFaces k (F.obj (1 : ℕ)) (zeroIndex 0) p
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app
        (op ⦋0⦌) e₁))
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔
      symmMonoidalFun.IsClosedValue k Z (closedCells.ofParallel k F (zeroIndex 0) p e₁ h₁)
        (objMap (closedCells.ofLoop k A e) ℓ) := by
  rw [closedCells.ofParallel_eq_ofCell k F (zeroIndex 0) p e₁ h₁]
  exact symmMonoidalFun.isLoopValue_iff Z p _ ℓ

variable {Z p} in
/-- The loop that is the value at a cell is determined up to path components, when the levels
of `A` are Kan complexes and those of `A⟨0⟩` are weakly contractible: the value of a closed
manifold is one endomorphism of the unit. -/
theorem π₀_mk_eq_of_isLoopValue
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : symmMonoidalFun.IsLoopValue k Z p e ℓ) (h' : symmMonoidalFun.IsLoopValue k Z p e ℓ') :
    SSet.π₀.mk ℓ = SSet.π₀.mk ℓ' :=
  h.π₀_mk_eq kA cA h'

/-- Being the value at a cell depends only on the path component of the loop. -/
theorem isLoopValue_congr
    {ℓ ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : SSet.π₀.mk ℓ = SSet.π₀.mk ℓ') :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔ symmMonoidalFun.IsLoopValue k Z p e ℓ' :=
  symmMonoidalFun.isLoopValue_congr Z p hℓ

/-- The value at a closed cell exists as a loop at any unit: if the levels of `A` are Kan
complexes and those of `A⟨0⟩` are weakly contractible, some `k`-fold loop at the image of `e`
is the value of `Z` at the closed cell `p`. -/
theorem exists_isLoopValue (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (A.obj (0 : ℕ)).Obj) (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p) :
    ∃ ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      symmMonoidalFun.IsLoopValue k Z p e ℓ :=
  symmMonoidalFun.exists_isLoopValue Z p kA cA e hp

/-- The field theory of a natural transformation `α` takes a closed cell `p` to the loops
whose closed cell lies in the path component of the closed cell on the image of `p`, and to
no others, when the levels of `A` are Kan complexes. -/
theorem isLoopValue_ofNatTrans_iff
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) (α : F ⟶ A)
    (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k (symmMonoidalFun.ofNatTrans α) p e ℓ ↔
      SSet.π₀.mk (closedCells.ofCell k A (zeroIndex 0)
          (((α.app (1 : ℕ)).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) p) (hp.app α)) =
        SSet.π₀.mk (objMap (closedCells.ofLoop k A e) ℓ) := by
  rw [← closedCellsMap_app_ofCell k α (zeroIndex 0) p hp]
  exact (symmMonoidalFun.isLoopValue_iff _ p hp ℓ).trans
    (isClosedValue_ofNatTrans_iff kA α _ _)

/-- The image in `F⟨1⟩` of a cell of the unit part `F⟨0⟩` is closed. -/
theorem hasUnitFaces_unit (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k))
    (e₀ : ((F.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) :
    closedCells.HasUnitFaces k F (zeroIndex 0)
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app
        (op ⦋0⦌) e₀) :=
  closedCells.hasUnitFaces_unit k F (zeroIndex 0) e₀

/-- Every field theory takes the image in `F⟨1⟩` of a cell of the unit part `F⟨0⟩` to the
iterated identity of the image in `A⟨1⟩` of any object of `A⟨0⟩`, when the levels of `A⟨0⟩`
are weakly contractible: for bordisms, the value at the empty manifold is the identity of the
unit, the scalar `1`. -/
theorem isLoopValue_unit_base (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e₀ : ((F.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌) (a : (A.obj (0 : ℕ)).Obj) :
    symmMonoidalFun.IsLoopValue k Z
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app
        (op ⦋0⦌) e₀) a
      (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A a (1 : ℕ))) := by
  have he : (onesCells.toCell k (F.obj (0 : ℕ)) (zeroIndex 0)).app (op ⦋0⦌)
      ((onesCells.ofCell k (F.obj (0 : ℕ)) (zeroIndex 0)).app (op ⦋0⦌) e₀) = e₀ :=
    congrArg (fun t => t.app (op ⦋0⦌) e₀) (onesCells.ofCell_toCell k (F.obj (0 : ℕ)) (zeroIndex 0))
  refine ⟨closedCells.hasUnitFaces_unit k F (zeroIndex 0) e₀, ?_⟩
  rw [closedCells.ofCell_congr k F (zeroIndex 0) _
    (closedCells.hasUnitFaces_unit k F (zeroIndex 0) _) (congrArg _ he.symm),
    ← closedCells.ofZero_app_app k F (zeroIndex 0)]
  exact symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base k Z cA _ a

end Loop

/-! ### The object at which the loops are taken -/

section MonoidalUnit

/-- The loops are taken at the monoidal unit: for a symmetric monoidal `A` and any object `e` of
`A⟨0⟩` the image of `e` in `A⟨1⟩` is a unit object, and every object `x` of `A⟨1⟩` is the monoidal
product of `x` and this image. -/
theorem isUnitObj_and_isTensorObj_gammaBase {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj) :
    TensorCat.IsUnitObj A (gammaBase A e (1 : ℕ)) ∧
      ∀ x : (A.obj (1 : ℕ)).Obj, TensorCat.IsTensorObj A x (gammaBase A e (1 : ℕ)) x := by
  refine ⟨⟨hA, e, IsEquivalentObj.refl _ _⟩, fun x => ?_⟩
  let i : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1]
  have key (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      objMap (A.map g) (objMap (A.map i) x) = objMap (A.map (i ≫ g)) x :=
    congrArg (fun t => objMap t x) (A.map_comp i g).symm
  have hid (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (hg : i ≫ g = 𝟙 _) :
      IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map g) (objMap (A.map i) x)) x := by
    rw [key, hg, A.map_id]
    exact IsEquivalentObj.refl _ _
  refine ⟨objMap (A.map i) x, hid _ (SegalGamma.hom_ext (by decide)), ?_,
    hid _ (SegalGamma.hom_ext (by decide))⟩
  have : SSet.KanComplex ((A.obj (0 : ℕ)).obj (op (zeroIndex (n + 1)))) :=
    (hA.1 (0 : ℕ)).1.kanComplex_obj 0 (zeroIndex (n + 1))
  obtain ⟨s⟩ := nonempty_edge_of_π₀_mk_eq _ (π₀_mk_eq_of_isWeakEquivalence_toUnit
    (hA.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex (n + 1))))
    (objMap (A.map (SegalGamma.zeroHom (1 : ℕ))) x) e)
  rw [key, show i ≫ SegalGamma.segalMorphism 2 1 =
      SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ) from
    SegalGamma.hom_ext (by decide), A.map_comp]
  exact IsEquivalentObj.map (A.map (SegalGamma.unitHom (1 : ℕ))) (isEquivalentObj_of_edge _ s)

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The choice of the object `e` of `A⟨0⟩` is harmless: loops at the images of two such objects
that are both values of `Z` at `p` have one closed cell, up to a path. -/
theorem π₀_mk_ofLoop_eq_of_isLoopValue
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) {Z : (symmMonoidalFun F A).Obj}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌} {e e' : (A.obj (0 : ℕ)).Obj}
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {ℓ' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj}
    (h : symmMonoidalFun.IsLoopValue k Z p e ℓ) (h' : symmMonoidalFun.IsLoopValue k Z p e' ℓ') :
    SSet.π₀.mk (objMap (closedCells.ofLoop k A e) ℓ) =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e') ℓ') :=
  π₀_mk_eq_of_isClosedValue kA (h.isClosedValue h.hasUnitFaces) (h'.isClosedValue h.hasUnitFaces)

end MonoidalUnit

/-! ### Loops of iterated bar constructions -/

section BarLoop

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- For the `k`-fold bar construction of a commutative monoid `N`, every element of `N` is
the scalar of the closed cell of a `k`-fold loop at the unit: the `k`-fold loops at the unit
are the elements of `N`, up to paths. -/
theorem exists_closedScalar_ofLoop_eq
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj) (y : N) :
    ∃ ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
        (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj,
      barGamma.closedScalar k N (objMap (closedCells.ofLoop k
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ) = y := by
  obtain ⟨ω, hω⟩ := (barGamma.closedScalar_bijective k N).2 y
  obtain ⟨a, ha⟩ := (closedCells.bijective_mapπ₀_ofLoop k (n := 0)
    ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (barGamma.kanComplex_obj_obj (0 + k) N)
    (fun K => (isSymmetricMonoidal_barGamma (k := 0 + k) N).isWeakEquivalence_toUnit_obj_zero K)
    (op (zeroIndex 0))).2 (SSet.π₀.mk ω)
  obtain ⟨ℓ, rfl⟩ := SSet.π₀.mk_surjective a
  exact ⟨ℓ, ((barGamma.π₀_mk_closedCells_eq_iff k N _ _).1
    ((SSet.mapπ₀_mk _ _).symm.trans ha)).trans hω⟩

/-- In the `k`-fold bar construction of a commutative monoid every cell of the shape
`(1, …, 1)` is closed, its faces being points, and a closed cell is the closed cell on the
cell under it. -/
theorem ofCell_toCell_barGamma
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    closedCells.ofCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M)) (zeroIndex 0)
        ((closedCells.toCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0)).app (op ⦋0⦌) c) (barGamma.hasUnitFaces k M _) = c :=
  barGamma.ofCell_toCell k M c

/-- The field theory between `k`-fold bar constructions induced by a homomorphism `φ` of
commutative monoids takes the cell under the closed cell of scalar `x` to the loops whose
closed cell has scalar `φ x`, and to no other loop. -/
theorem isLoopValue_barGamma_iff (φ : M →+ N)
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of N)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k
        (symmMonoidalFun.ofNatTrans ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)))
        ((closedCells.toCell k ((barGamma (0 + k)).obj (AddCommMonCat.of M))
          (zeroIndex 0)).app (op ⦋0⦌) c) e ℓ ↔
      barGamma.closedScalar k N (objMap (closedCells.ofLoop k
        ((barGamma (0 + k)).obj (AddCommMonCat.of N)) e) ℓ) = φ (barGamma.closedScalar k M c) := by
  refine (isLoopValue_iff_isClosedValue _ _ (barGamma.hasUnitFaces k M _) ℓ).trans ?_
  rw [barGamma.ofCell_toCell k M c]
  exact isClosedValue_barGamma_iff k φ c _

/-- Doubling the natural numbers: a loop of scalar `5` is not the value at the cell of scalar
`3`, and loops of scalar `6` and of scalar `5` exist. -/
theorem exists_isLoopValue_barGamma_double_and_not
    (c : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj)
    (hc : barGamma.closedScalar k ℕ c = 3)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    ∃ ℓ ℓ' : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ))
        (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)) e (1 : ℕ))).Obj,
      symmMonoidalFun.IsLoopValue k (symmMonoidalFun.ofNatTrans
          ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ)))))
          ((closedCells.toCell k ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))
            (zeroIndex 0)).app (op ⦋0⦌) c) e ℓ ∧
        ¬ symmMonoidalFun.IsLoopValue k (symmMonoidalFun.ofNatTrans
          ((barGamma (0 + k)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ)))))
          ((closedCells.toCell k ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))
            (zeroIndex 0)).app (op ⦋0⦌) c) e ℓ' := by
  obtain ⟨ℓ, hℓ⟩ := exists_closedScalar_ofLoop_eq k e (6 : ℕ)
  obtain ⟨ℓ', hℓ'⟩ := exists_closedScalar_ofLoop_eq k e (5 : ℕ)
  refine ⟨ℓ, ℓ', ?_, ?_⟩
  · rw [isLoopValue_barGamma_iff, hc, hℓ]
    rfl
  · rw [isLoopValue_barGamma_iff, hc, hℓ']
    decide

end BarLoop

/-! ### The cell under a value -/

section Cell

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- For every field theory `Z`, strict or not, the cell under a value of `Z` at a closed cell
`c` is the value of `Z` at the cell under `c`, the image of `Z` under the evaluation of field
theories at that cell, up to a path in the space of cells of `A⟨1⟩`. -/
theorem π₀_mk_toCell_eq_evalAt_of_isClosedValue {Z : (symmMonoidalFun F A).Obj}
    {c : (closedCells k F).Obj} {ω : (closedCells k A).Obj}
    (h : symmMonoidalFun.IsClosedValue k Z c ω) :
    SSet.π₀.mk ((closedCells.toCell k A (zeroIndex 0)).app (op ⦋0⦌) ω) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A (op (loopIndex k (zeroIndex 0)))
        ((closedCells.toCell k F (zeroIndex 0)).app (op ⦋0⦌) c)).app (op ⦋0⦌) Z) := by
  have h₁ := (symmMonoidalFun.isClosedValue_iff Z c ω).1 h
  have h₂ := congrArg (SSet.mapπ₀ (closedCells.toCell k (symmMonoidalFun.resolution A)
    (zeroIndex 0))) h₁
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
  have n₁ : (closedCells.toCell k (symmMonoidalFun.resolution A) (zeroIndex 0)).app (op ⦋0⦌)
      (objMap (closedCellsMap k (symmMonoidalFun.strictify Z)) c) =
      (((symmMonoidalFun.strictify Z).app (1 : ℕ)).app (op (loopIndex k (zeroIndex 0)))).app
        (op ⦋0⦌) ((closedCells.toCell k F (zeroIndex 0)).app (op ⦋0⦌) c) :=
    congrArg (fun t => t.app (op ⦋0⦌) c)
      (closedCellsMap_app_toCell k (symmMonoidalFun.strictify Z) (zeroIndex 0))
  have n₂ : (closedCells.toCell k (symmMonoidalFun.resolution A) (zeroIndex 0)).app (op ⦋0⦌)
      (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) ω) =
      (((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
        (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌)
          ((closedCells.toCell k A (zeroIndex 0)).app (op ⦋0⦌) ω) :=
    congrArg (fun t => t.app (op ⦋0⦌) ω)
      (closedCellsMap_app_toCell k (symmMonoidalFun.resolutionUnit A) (zeroIndex 0))
  rw [n₁, n₂, symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (loopIndex k (zeroIndex 0)))] at h₂
  refine ((symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A (1 : ℕ)
    (op (loopIndex k (zeroIndex 0)))).bijective_mapπ₀.1 ?_).symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact h₂

/-- For every field theory `Z`, strict or not, the cell under a loop that is the value of `Z`
at a cell `p` is the value of `Z` at `p`, its image under the evaluation of field theories at
`p`, up to a path in the space of cells of `A⟨1⟩`. -/
theorem π₀_mk_toCell_ofLoop_eq_evalAt_of_isLoopValue {Z : (symmMonoidalFun F A).Obj}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌} {e : (A.obj (0 : ℕ)).Obj}
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (h : symmMonoidalFun.IsLoopValue k Z p e ℓ) :
    SSet.π₀.mk ((closedCells.toCell k A (zeroIndex 0)).app (op ⦋0⦌)
        (objMap (closedCells.ofLoop k A e) ℓ)) =
      SSet.π₀.mk
        ((symmMonoidalFun.evalAt A (op (loopIndex k (zeroIndex 0))) p).app (op ⦋0⦌) Z) := by
  have h' := π₀_mk_toCell_eq_evalAt_of_isClosedValue (h.isClosedValue h.hasUnitFaces)
  rwa [closedCells.toCell_ofCell] at h'

end Cell

/-! ### Vector spaces: the value of a scalar -/

section VectLoop

variable (K : Type u) [Field K]

/-- In the vector spaces over a field `K` the 1-morphism that multiplies the unit line by a
scalar is closed on the nose: its source and its target are the unit object, the image of
the cell of the unit part under it. -/
theorem hasUnitFaces_vectGamma_scalarEnd (E : TensorFamily K 0) (a : K) :
    closedCells.HasUnitFaces 1 (vectGamma K) (zeroIndex 0)
      (isoNerveEdge (TensorFamily.scalarEnd E a)) :=
  gammaNerve.hasUnitFaces_isoNerveEdge (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)

/-- The closed cell of the loop of a scalar is the closed cell of the scalar. -/
theorem objMap_ofLoop_scalarLoop (E : TensorFamily K 0) (a : K) :
    objMap (closedCells.ofLoop 1 (vectGamma K) (isoNervePoint E)) (vectGamma.scalarLoop K E a) =
      vectGamma.scalarCell K E a :=
  gammaNerve.objMap_ofLoop_unitLoop (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)

/-- The identity field theory of the vector spaces takes the 1-morphism that multiplies the
unit line by the scalar `a` to the loop of the scalar `b` exactly when `a = b`: the value of
the identity theory at multiplication by `a` is the number `a`, and no other number. -/
theorem isLoopValue_id_vectGamma_iff (E : TensorFamily K 0) (a b : K) :
    symmMonoidalFun.IsLoopValue 1 (symmMonoidalFun.ofNatTrans (𝟙 (vectGamma K)))
        (isoNerveEdge (TensorFamily.scalarEnd E a)) (isoNervePoint E)
        (vectGamma.scalarLoop K E b) ↔ a = b := by
  refine (isLoopValue_iff_isClosedValue _ _ (hasUnitFaces_vectGamma_scalarEnd K E a) _).trans ?_
  rw [objMap_ofLoop_scalarLoop]
  refine Iff.trans ?_ (isClosedValue_id_vectGamma_scalarCell_iff K E a b)
  exact iff_of_eq (congrArg (fun c => symmMonoidalFun.IsClosedValue 1
    (symmMonoidalFun.ofNatTrans (𝟙 (vectGamma K))) c (vectGamma.scalarCell K E b))
    (gammaNerve.ofCell_isoNerveEdge (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)))

/-- A field theory with values in the vector spaces over a field `K` assigns a number to
every closed 1-morphism of its source: exactly one scalar has its loop as the value at the
cell. -/
theorem existsUnique_isLoopValue_vectGamma_scalarLoop
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (0 + 1)}
    (Z : (symmMonoidalFun F (vectGamma K)).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p) (E : TensorFamily K 0) :
    ∃! a : K, symmMonoidalFun.IsLoopValue 1 Z p (isoNervePoint E)
      (vectGamma.scalarLoop K E a) := by
  obtain ⟨a, ha, huniq⟩ := existsUnique_isClosedValue_vectGamma_scalarCell K Z
    (closedCells.ofCell 1 F (zeroIndex 0) p hp) E
  have key : ∀ b : K, symmMonoidalFun.IsLoopValue 1 Z p (isoNervePoint E)
      (vectGamma.scalarLoop K E b) ↔ symmMonoidalFun.IsClosedValue 1 Z
        (closedCells.ofCell 1 F (zeroIndex 0) p hp) (vectGamma.scalarCell K E b) := fun b => by
    rw [← objMap_ofLoop_scalarLoop]
    exact isLoopValue_iff_isClosedValue Z p hp _
  exact ⟨a, (key a).2 ha, fun b hb => huniq b ((key b).1 hb)⟩

end VectLoop

/-! ### Closed manifolds -/

section Bordism

open scoped Manifold ContDiff

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 4) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : Q → X}
  {φ : Q → (Bundle.orthonormalFrameBundle 4 E).TotalSpace}
  {p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 4) M] {o : Manifold.Orientation (𝓡∂ 4) M}

/-- A closed oriented 4-manifold, a 4-morphism of the bordisms with an orientation, is closed
on the nose: its faces are empty bordisms, the faces of the unit cell under it. -/
theorem hasUnitFaces_of_isClosedOrientedManifold
    (hM : HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) :
    closedCells.HasUnitFaces (n := 0) 4
      (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 0)
      ((((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p) :=
  hM.haveSameFaces (SegalGamma.zeroHom (1 : ℕ))

end Bordism

section ClosedManifold

open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]

/-- The bordisms of dimension four with an `(X, E)`-structure, all four dimensions being
directions of composition, as a functor from Segal's category `Γ` to 4-uple simplicial
spaces. -/
noncomputable def bordFour : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4) :=
  HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4

/-- The 4-morphism `q` of the bordisms with an `(X, E)`-structure is a closed oriented
4-manifold: for some classifying pair `pr`, `φ` of the rotation group it is the vertex `p` of
a compact smooth 4-manifold `M` without boundary with an orientation `o`, carried to the
multi-index of four entries `⦋1⦌` in front of the empty multi-index. -/
def IsClosedManifoldCell
    (q : (((bordFour E).obj (1 : ℕ)).obj (op (loopIndex 4 (zeroIndex 0)))) _⦋0⦌) : Prop :=
  ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction (Matrix.rotationGroup 4) Q) (pr : Q → X)
    (φ : Q → (Bundle.orthonormalFrameBundle 4 E).TotalSpace)
    (p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌)
    (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : ChartedSpace (EuclideanHalfSpace 4) M) (_ : IsManifold (𝓡∂ 4) ∞ M) (_ : CompactSpace M)
    (_ : BoundarylessManifold (𝓡∂ 4) M) (o : Manifold.Orientation (𝓡∂ 4) M),
    HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o ∧
      q = (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
        (eqToHom (loopIndex_zeroIndex 4)).op).app (op ⦋0⦌) p

variable {E}

/-- The notion of the sources: a field theory on the oriented bordisms of dimension four with
values in a symmetric monoidal 4-fold Segal space `A` has a value at every closed oriented
4-manifold, a 4-fold loop at the unit of `A`, and its values there are the loops of exactly
one path component. -/
theorem exists_isLoopValue_iff_of_isClosedOrientedManifold
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 4)} (hA : IsSymmetricMonoidal A)
    (Z : (symmMonoidalFun (bordFour E) A).Obj) (e : (A.obj (0 : ℕ)).Obj)
    {q : (((bordFour E).obj (1 : ℕ)).obj (op (loopIndex 4 (zeroIndex 0)))) _⦋0⦌}
    (hq : IsClosedManifoldCell E q) :
    ∃ ℓ : (iteratedLooping 4 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
      ∀ ℓ' : (iteratedLooping 4 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj,
        symmMonoidalFun.IsLoopValue 4 Z q e ℓ' ↔ SSet.π₀.mk ℓ' = SSet.π₀.mk ℓ := by
  obtain ⟨Q, _, _, pr, φ, p, M, _, _, _, _, _, _, _, o, hM, rfl⟩ := hq
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (hA.1 m).1.kanComplex_obj 0 M.unop
  have cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)) :=
    fun M => hA.isWeakEquivalence_toUnit_obj_zero M
  obtain ⟨ℓ, hℓ⟩ := exists_isLoopValue (k := 4) Z _ kA cA e
    (hasUnitFaces_of_isClosedOrientedManifold hM)
  exact ⟨ℓ, fun ℓ' => ⟨fun h => π₀_mk_eq_of_isLoopValue (k := 4) kA cA h hℓ,
    fun h => (isLoopValue_congr (k := 4) Z _ h).2 hℓ⟩⟩

end ClosedManifold

/-! ### Restriction of a field theory along a map of the sources -/

section Restriction

variable {n k : ℕ} {F' F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- For every field theory `Z`, strict or not, the values of the restriction of `Z` along a
map `ι` of the sources are those of `Z`: a closed cell of `A` is the value of the restriction
on a closed cell `c` exactly when it is the value of `Z` on the image of `c` under `ι`. -/
theorem isClosedValue_precomp_iff (ι : F' ⟶ F) (Z : (symmMonoidalFun F A).Obj)
    (c : (closedCells k F').Obj) (ω : (closedCells k A).Obj) :
    symmMonoidalFun.IsClosedValue k (objMap (symmMonoidalFun.precomp ι A) Z) c ω ↔
      symmMonoidalFun.IsClosedValue k Z (objMap (closedCellsMap k ι) c) ω := by
  unfold symmMonoidalFun.IsClosedValue
  rw [symmMonoidalFun.closedCellsMap_strictify_precomp]
  rfl

/-- The restriction of the field theory of a natural transformation `α` along `ι` has the
values of the field theory of `ι ≫ α`: both take a closed cell to its image under `ι` and
then `α`. -/
theorem isClosedValue_precomp_ofNatTrans (ι : F' ⟶ F) (α : F ⟶ A)
    (c : (closedCells k F').Obj) :
    symmMonoidalFun.IsClosedValue k
      (objMap (symmMonoidalFun.precomp ι A) (symmMonoidalFun.ofNatTrans α)) c
      (objMap (closedCellsMap k (ι ≫ α)) c) := by
  rw [isClosedValue_precomp_iff, closedCellsMap_comp]
  exact isClosedValue_ofNatTrans α _

end Restriction

section RestrictionLoop

variable {k : ℕ} {F' F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- For every field theory `Z`, strict or not, and every closed cell `p` of the source of a
map `ι`, the loops that are values of the restriction of `Z` along `ι` at `p` are the loops
that are values of `Z` at the image of `p`. -/
theorem isLoopValue_precomp_iff (ι : F' ⟶ F) (Z : (symmMonoidalFun F A).Obj)
    {p : ((F'.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F' (zeroIndex 0) p) {e : (A.obj (0 : ℕ)).Obj}
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k (objMap (symmMonoidalFun.precomp ι A) Z) p e ℓ ↔
      symmMonoidalFun.IsLoopValue k Z
        (((ι.app (1 : ℕ)).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) p) e ℓ := by
  rw [symmMonoidalFun.isLoopValue_iff _ p hp ℓ, symmMonoidalFun.isLoopValue_iff Z _ (hp.app ι) ℓ,
    isClosedValue_precomp_iff, ← closedCellsMap_app_ofCell k ι (zeroIndex 0) p hp]

end RestrictionLoop

/-! ### Boundary theories -/

section Boundary

open Bundle

variable {X : Type} [TopologicalSpace X] {F₀ : Type} [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F₀ E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F₀ E]
  [VectorBundle ℝ F₀ E] {n m k : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + k)}

/-- A boundary theory `Zb` of a field theory `Z` has the values of `Z` on the closed bordisms
without coloured boundary: a closed cell of the target is the value of `Z` on a closed cell
`c` of the bordisms with an `(X, E)`-structure exactly when it is the value of `Zb` on `c`
as a closed cell of the bordisms with coloured boundary. -/
theorem isClosedValue_iff_of_isBoundaryTheory
    {Zb : (symmMonoidalFun (HigherBord.PBordStrBdryGamma F₀ E n (m + k)) B).Obj}
    {Z : (symmMonoidalFun (HigherBord.PBordStrGamma F₀ E n (m + k)) B).Obj}
    (h : HigherBord.IsBoundaryTheory Zb Z)
    (c : (closedCells k (HigherBord.PBordStrGamma F₀ E n (m + k))).Obj)
    (ω : (closedCells k B).Obj) :
    symmMonoidalFun.IsClosedValue k Z c ω ↔
      symmMonoidalFun.IsClosedValue k Zb
        (objMap (closedCellsMap k (HigherBord.PBordStrBdryGamma.inclusion F₀ E n (m + k))) c)
        ω := by
  have e : objMap (symmMonoidalFun.precomp
      (HigherBord.PBordStrBdryGamma.inclusion F₀ E n (m + k)) B) Zb = Z := h
  rw [← e]
  exact isClosedValue_precomp_iff _ Zb c ω

end Boundary

/-! ### A cell that is not closed -/

section NotClosed

variable {M : Type u} [AddCommMonoid M]

/-- In the constant functor at a commutative monoid, whose unit part has the element `0`
alone, the cell of an element `a ≠ 0` is not closed: it does not have the faces of the unit
cell under it. -/
theorem not_hasUnitFaces_gammaConst_ofElement {a : M} (ha : a ≠ 0) :
    ¬ closedCells.HasUnitFaces 1 ((gammaConst (0 + 1)).obj (AddCommMonCat.of M)) (zeroIndex 0)
      (gammaConst.ofElement (0 + 1) (op (loopIndex 1 (zeroIndex 0))) a) :=
  fun h => gammaConst.toCell_app_ne_ofElement ha _
    (closedCells.toCell_ofCell 1 _ (zeroIndex 0) _ h)

/-- No field theory has a value at that cell: no loop is the value at the cell of an element
`a ≠ 0` of the constant functor at a commutative monoid. -/
theorem not_isLoopValue_gammaConst_ofElement {a : M} (ha : a ≠ 0)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (Z : (symmMonoidalFun ((gammaConst (0 + 1)).obj (AddCommMonCat.of M)) A).Obj)
    (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping 1 (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    ¬ symmMonoidalFun.IsLoopValue 1 Z
      (gammaConst.ofElement (0 + 1) (op (loopIndex 1 (zeroIndex 0))) a) e ℓ :=
  not_isLoopValue_of_not_hasUnitFaces Z _ (not_hasUnitFaces_gammaConst_ofElement ha) ℓ

end NotClosed

end ClosedValueSanity

end HigherCat
