/-
Tests of the functor on endomorphisms of the unit that a symmetric monoidal functor induces.
-/
import Canon.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.StrictificationPrecomp
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Braided
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Comp
import Canon.FurtherNotions.LoopedFunctor
import Canon.FurtherNotions.UnitEndomorphisms.Sanity

/-!
# Tests of the functor on endomorphisms of the unit

* The underlying functor is the map of closed cells (`app_one`).  Without looped directions it is
  the functor itself (`app_zero`).
* A natural transformation gives the map of loopings that it induces (`ofNatTrans`), and the
  restriction of a functor the restriction (`precomp`).  The identity gives an equivalence
  (`isWeakEquivalence_id`).
* On homotopy categories it is a symmetric monoidal functor (`nonempty_braided`).
* The `k`-fold looping of the `k`-fold bar construction of a commutative monoid is the monoid, and a
  homomorphism acts on it as itself: a family of elements and its sums go to their images
  (`π₀_mk_map_iff`).  So doubling sends the pair of `1` and `2`, whose sum is `3`, to that of `2`
  and `4`, whose sum is `6` (`exists_double`).
-/

namespace FurtherNotions.LoopedFunctorSanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe u

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The functor between the underlying categories is the map of closed cells. -/
theorem app_one (Z : (symmMonoidalFun F A).Obj) :
    (loopedFunctor k Z).app (1 : ℕ) = symmMonoidalFun.closedCellsValue k Z :=
  rfl

/-- Without looped directions it is the strict model of the functor. -/
theorem app_zero {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 0)}
    (Z : (symmMonoidalFun F A).Obj) (m : SegalGamma) :
    (loopedFunctor 0 Z).app m = (symmMonoidalFun.strictify Z).app m :=
  rfl

/-- A natural transformation acts on the loopings as itself, followed by the map to the
resolution. -/
theorem ofNatTrans (α : F ⟶ A) :
    loopedFunctor k (symmMonoidalFun.ofNatTrans α) =
      closedCellsGammaMap k α ≫ closedCellsGammaMap k (symmMonoidalFun.resolutionUnit A) :=
  (congrArg _ (symmMonoidalFun.strictify_ofNatTrans α)).trans (closedCellsGammaMap_comp k _ _)

/-- The restriction of a functor along a map of sources induces the restriction. -/
theorem precomp {F' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (ι : F' ⟶ F)
    (Z : (symmMonoidalFun F A).Obj) :
    loopedFunctor k (objMap (symmMonoidalFun.precomp ι A) Z) =
      closedCellsGammaMap k ι ≫ loopedFunctor k Z :=
  (congrArg _ (symmMonoidalFun.strictify_precomp ι Z)).trans (closedCellsGammaMap_comp k _ _)

/-- The identity induces an equivalence of loopings. -/
theorem isWeakEquivalence_id (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (((loopedFunctor k (symmMonoidalFun.ofNatTrans (𝟙 A))).app m).app K) := by
  rw [ofNatTrans, closedCellsGammaMap_id, Category.id_comp]
  exact UnitEndomorphismsSanity.isWeakEquivalence kA m K

/-- **The ordinary field theory.**  On homotopy categories, with the symmetric monoidal structures
of the loopings, the functor is symmetric monoidal. -/
theorem nonempty_braided {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + k)}
    (Z : (symmMonoidalFun F A).Obj)
    [MonoidalCategory (hoCat ((closedCellsGamma k F).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((closedCellsGamma k F).obj (1 : ℕ)))]
    (I : InducedComparisons (closedCellsGamma k F))
    [MonoidalCategory (hoCat ((unitEndomorphisms k A).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((unitEndomorphisms k A).obj (1 : ℕ)))]
    (I' : InducedComparisons (unitEndomorphisms k A)) :
    Nonempty (hoCat.map ((loopedFunctor k Z).app (1 : ℕ))).Braided :=
  ⟨((HoTensorStructure.bijective_ofBraided I fun m =>
    I.isSymmetricMonoidal.isEquivalence_hoSegalFunctor m).2
      ((HoTensorStructure.ofBraided I' (𝟭 _)).comp (loopedFunctor k Z))).choose⟩

section Bar

variable (k : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- The functor that a homomorphism `φ` induces on the loopings of the bar constructions sends a
family of closed cells to the family of their images: each member, and each sum of members, of
scalar `x` goes to the component of the closed cells of scalar `φ x`. -/
theorem π₀_mk_map_iff (φ : M →+ N) {m : SegalGamma} (f : m ⟶ (1 : ℕ))
    (c : ((closedCellsGamma k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj m).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of N))).Obj) :
    SSet.π₀.mk (objMap ((unitEndomorphisms k _).map f)
        (objMap ((loopedFunctor k (symmMonoidalFun.ofNatTrans
          ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)))).app m) c)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) ω) ↔
      barGamma.closedScalar k N ω =
        φ (barGamma.closedScalar k M (objMap ((closedCellsGamma k _).map f) c)) := by
  refine Iff.trans (Eq.congr_left (congrArg SSet.π₀.mk ?_))
    (barGamma.π₀_mk_closedCellsMap_strictify_eq_iff k φ (objMap ((closedCellsGamma k _).map f) c) ω)
  exact congrArg (fun a => objMap a c) ((loopedFunctor k (symmMonoidalFun.ofNatTrans
    ((barGamma (0 + k)).map (AddCommMonCat.ofHom φ)))).naturality f).symm

/-- There are families of closed cells with any scalars. -/
theorem exists_closedScalar_eq {m : ℕ} (v : Fin m → M) :
    ∃ c : ((closedCellsGamma k (n := 0)
      ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj m).Obj,
      ∀ β, barGamma.closedScalar k M
        (objMap ((closedCellsGamma k _).map (SegalGamma.segalMorphism m β)) c) = v β := by
  choose x hx using fun β => (barGamma.closedScalar_bijective k M).2 (v β)
  have hM := ClosedCellsGammaSanity.isSymmetricMonoidal_closedCellsGamma (i := k)
    (isSymmetricMonoidal_barGamma (k := 0 + k) M)
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift _ (hM.2 m (op (zeroIndex 0)))).2
    fun β => SSet.π₀.mk (x β)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨c, fun β => ((barGamma.π₀_mk_closedCells_eq_iff k M _ _).1
    ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc β))).trans (hx β)⟩

end Bar

/-- Doubling sends a pair of closed cells of scalars `1` and `2`, whose sum has scalar `3`, to the
pair of `2` and `4`, whose sum has scalar `6`. -/
theorem exists_double (k : ℕ) :
    ∃ c : ((closedCellsGamma k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).obj (2 : ℕ)).Obj,
      ∀ ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).Obj,
      let value := fun f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) =>
        SSet.π₀.mk (objMap ((unitEndomorphisms k _).map f)
          (objMap ((loopedFunctor k (symmMonoidalFun.ofNatTrans
            ((barGamma (0 + k)).map (AddCommMonCat.ofHom
              (AddMonoidHom.id ℕ + AddMonoidHom.id ℕ))))).app (2 : ℕ)) c))
      let image := SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit _)) ω)
      (value (SegalGamma.segalMorphism 2 0) = image ↔ barGamma.closedScalar k ℕ ω = 2) ∧
        (value (SegalGamma.segalMorphism 2 1) = image ↔ barGamma.closedScalar k ℕ ω = 4) ∧
          (value SegalGamma.fold = image ↔ barGamma.closedScalar k ℕ ω = 6) := by
  obtain ⟨c, hc⟩ := exists_closedScalar_eq k ![1, 2]
  refine ⟨c, fun ω => ⟨(π₀_mk_map_iff k _ _ c ω).trans ?_, (π₀_mk_map_iff k _ _ c ω).trans ?_,
    (π₀_mk_map_iff k _ _ c ω).trans ?_⟩⟩
  · rw [hc 0]
    rfl
  · rw [hc 1]
    rfl
  · rw [UnitEndomorphismsSanity.closedScalar_map_fold, hc 0, hc 1]
    rfl

end FurtherNotions.LoopedFunctorSanity
