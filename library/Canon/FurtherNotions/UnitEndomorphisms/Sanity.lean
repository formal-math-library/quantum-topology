/-
Tests of the looping at the unit.
-/
import Canon.HigherCat.ClosedCellsGamma.Sanity
import Canon.HigherCat.ClosedValue.Witnesses.UnitEndomorphisms
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.FurtherNotions.UnitEndomorphisms

/-!
# Tests of the looping at the unit

* The looping is equivalent to the looping of `A` itself (`exists_hom`) and, if `A` is symmetric
  monoidal, to the loopings at any object of the unit part (`exists_loopGamma_hom`).  Without looped
  directions it is equivalent to `A` (`exists_hom_zero`).
* The looping of a symmetric monoidal higher category is symmetric monoidal (`isSymmetricMonoidal`).
* For a symmetric monoidal category it consists of the endomorphisms of the unit object
  (`existsUnique_endomorphism`), for vector spaces of the scalars (`existsUnique_scalar`).
* The `k`-fold looping of the `k`-fold bar construction of a commutative monoid is the monoid, with
  its addition (`exists_equiv`).  That of the natural numbers is not trivial (`exists_π₀_ne`).
* In a commutative monoid whose only morphisms are identities the unit has no other endomorphisms
  (`subsingleton_π₀`).
* Every level of the looping is a Kan complex, even if those of `A` are not (`kanComplex_obj_obj`).
-/

namespace FurtherNotions.UnitEndomorphismsSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

universe v u

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The map from the looping of `A` itself is a weak equivalence in every level of every value. -/
theorem isWeakEquivalence (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (((closedCellsGammaMap k (symmMonoidalFun.resolutionUnit A)).app m).app K) :=
  isWeakEquivalence_relLoopingMap_app k _ _
    ((symmMonoidalFun.resolutionUnit A).naturality (SegalGamma.unitHom m)) (kA _) (kA _)
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _)
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _) K

/-- If the levels of `A` are Kan complexes, the looping of `A` itself is equivalent. -/
theorem exists_hom (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M)) :
    ∃ φ : closedCellsGamma k A ⟶ unitEndomorphisms k A,
      ∀ m K, IsWeakEquivalence ((φ.app m).app K) :=
  ⟨_, isWeakEquivalence kA⟩

/-- Without looped directions the looping is equivalent to `A`. -/
theorem exists_hom_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 0)) :
    ∃ φ : A ⟶ unitEndomorphisms 0 A, ∀ m K, IsWeakEquivalence ((φ.app m).app K) :=
  ⟨symmMonoidalFun.resolutionUnit A, symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A⟩

/-- The levels of the looping are Kan complexes, also when those of `A` are not. -/
theorem kanComplex_obj_obj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex (((unitEndomorphisms k A).obj m).obj K) :=
  kanComplex_relLooping_obj k ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom m))
    (symmMonoidalFun.kanComplex_resolution_obj_obj A _)
    (symmMonoidalFun.kanComplex_resolution_obj_obj A m) K

section SymmetricMonoidal

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + (k + 1))} (hA : IsSymmetricMonoidal A)
include hA

/-- The levels of a symmetric monoidal higher category with a direction are Kan complexes. -/
private theorem kanComplex (m : SegalGamma) (M) : SSet.KanComplex ((A.obj m).obj M) :=
  (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop

/-- For a symmetric monoidal `A` the loopings at the images of an object of the unit part are
equivalent. -/
theorem exists_loopGamma_hom (e : (A.obj (0 : ℕ)).Obj) :
    ∃ φ : loopGamma (k + 1) A e ⟶ unitEndomorphisms (k + 1) A,
      ∀ m K, IsWeakEquivalence ((φ.app m).app K) := by
  obtain ⟨φ, hφ⟩ := ClosedCellsGammaSanity.exists_loopGamma_hom hA e
  exact ⟨φ ≫ closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A),
    fun m K => (hφ m K).comp (isWeakEquivalence (kanComplex hA) m K)⟩

/-- The looping of a symmetric monoidal higher category is symmetric monoidal. -/
theorem isSymmetricMonoidal : IsSymmetricMonoidal (unitEndomorphisms (k + 1) A) :=
  (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise
    (closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A))
    (fun m => kanComplex_relLooping_obj (k + 1) (A.map (SegalGamma.unitHom m))
      (kanComplex hA _) (kanComplex hA m))
    (kanComplex_obj_obj A)
    (isWeakEquivalence (kanComplex hA))).1
      (ClosedCellsGammaSanity.isSymmetricMonoidal_closedCellsGamma hA)

end SymmetricMonoidal

/-- **The endomorphisms of the unit.**  For a symmetric monoidal category, given by a functor `G` to
categories, every component of the looping contains exactly one endomorphism of the unit object. -/
theorem existsUnique_endomorphism (G : SegalGamma ⥤ Cat.{v, u})
    (hG : IsSymmetricMonoidal (gammaNerve G)) (e : G.obj (0 : ℕ))
    (c : ((unitEndomorphisms 1 (n := 0) (gammaNerve G)).obj (1 : ℕ)).Obj) :
    ∃! f : (gammaNerve.unitFunctor G).obj e ⟶ (gammaNerve.unitFunctor G).obj e,
      SSet.π₀.mk (objMap ((closedCellsGammaMap 1 (symmMonoidalFun.resolutionUnit _)).app (1 : ℕ))
        (gammaNerve.closedCell G f)) = SSet.π₀.mk c :=
  (((isWeakEquivalence (k := 1) (gammaNerve.kanComplex_obj_obj G) (1 : ℕ)
    (op (zeroIndex 0))).bijective_mapπ₀.comp
      (gammaNerve.bijective_π₀_mk_closedCell G hG e e)).existsUnique (SSet.π₀.mk c)).imp
        fun _ h => h

/-- For the vector spaces over a field the endomorphisms of the unit are the scalars. -/
theorem existsUnique_scalar (K : Type u) [Field K] (E : TensorFamily K 0)
    (c : ((unitEndomorphisms 1 (n := 0) (vectGamma K)).obj (1 : ℕ)).Obj) :
    ∃! a : K,
      SSet.π₀.mk (objMap ((closedCellsGammaMap 1 (symmMonoidalFun.resolutionUnit _)).app (1 : ℕ))
        (vectGamma.scalarCell K E a)) = SSet.π₀.mk c :=
  ((isWeakEquivalence (k := 1) (gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K)) (1 : ℕ)
    (op (zeroIndex 0))).bijective_mapπ₀.comp
      (vectGamma.bijective_π₀_mk_scalarCell K E)).existsUnique (SSet.π₀.mk c)

/-- In a commutative monoid, as a symmetric monoidal category whose only morphisms are identities,
the unit has only one endomorphism.  The other elements of the monoid do not count. -/
theorem subsingleton_π₀ (M : Type u) [AddCommMonoid M] :
    Subsingleton (SSet.π₀ (((unitEndomorphisms 1 (n := 0)
      ((gammaConst (0 + 1)).obj (AddCommMonCat.of M))).obj (1 : ℕ)).obj (op (zeroIndex 0)))) := by
  have h := (isWeakEquivalence (k := 1) (A := (gammaConst (0 + 1)).obj (AddCommMonCat.of M))
    (fun _ _ => discrete_kanComplex _) (1 : ℕ) (op (zeroIndex 0))).bijective_mapπ₀
  have := ClosedCellsGammaSanity.subsingleton_obj_gammaConst M
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := h.2 x
  obtain ⟨y, rfl⟩ := h.2 y
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  exact congrArg _ (congrArg _ (Subsingleton.elim x y))

section Bar

variable (k : ℕ) {M : Type u} [AddCommMonoid M]

/-- The sum of two closed cells of a bar construction has the sum of their scalars. -/
theorem closedScalar_map_fold
    (c : ((closedCellsGamma k (n := 0)
      ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj (2 : ℕ)).Obj) :
    barGamma.closedScalar k M (objMap ((closedCellsGamma k _).map SegalGamma.fold) c) =
      barGamma.closedScalar k M
          (objMap ((closedCellsGamma k _).map (SegalGamma.segalMorphism 2 0)) c) +
        barGamma.closedScalar k M
          (objMap ((closedCellsGamma k _).map (SegalGamma.segalMorphism 2 1)) c) := by
  let B := (barGamma (0 + k)).obj (AddCommMonCat.of M)
  let t : Fin 2 → boxSubmonoid M (loopIndex k (zeroIndex 0)) :=
    (relLooping.toCell k (B.map (SegalGamma.unitHom (2 : ℕ))) (zeroIndex 0)).app (op ⦋0⦌) c
  have h : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      barGamma.closedScalar k M (objMap ((closedCellsGamma k B).map f) c) =
        boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (gammaPush f.hom.toFun t 0) := fun f =>
    congrArg (fun t : Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) =>
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (t 0))
      (congrArg (fun s => s.app (op ⦋0⦌) c) (relLoopingMap_app_toCell k (𝟙 _) (B.map f)
        (by rw [← B.map_comp, Category.id_comp]; exact congrArg B.map (SegalGamma.hom_zero_ext _ _))
        (zeroIndex 0)))
  have h₀ : gammaPush SegalGamma.fold.hom.toFun t 0 = t 0 + t 1 := by
    simp [gammaPush, Fin.sum_univ_two, SegalGamma.fold]
  have h₁ : ∀ β : Fin 2, gammaPush (SegalGamma.segalMorphism 2 β).hom.toFun t 0 = t β := fun β => by
    fin_cases β <;> simp [gammaPush, Fin.sum_univ_two, SegalGamma.segalMorphism]
  rw [h, h, h, h₀, h₁, h₁]
  exact map_add _ _ _

/-- The components of the objects of the `k`-fold looping of the `k`-fold bar construction of a
commutative monoid are the elements of the monoid, with its addition. -/
theorem exists_equiv (M : Type u) [AddCommMonoid M] :
    ∃ v : SSet.π₀ (((unitEndomorphisms k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj (1 : ℕ)).obj (op (zeroIndex 0))) ≃ M,
      ∀ c : ((unitEndomorphisms k (n := 0)
          ((barGamma (0 + k)).obj (AddCommMonCat.of M))).obj (2 : ℕ)).Obj,
        v (SSet.π₀.mk (objMap ((unitEndomorphisms k _).map SegalGamma.fold) c)) =
          v (SSet.π₀.mk (objMap ((unitEndomorphisms k _).map (SegalGamma.segalMorphism 2 0)) c)) +
            v (SSet.π₀.mk
              (objMap ((unitEndomorphisms k _).map (SegalGamma.segalMorphism 2 1)) c)) := by
  let B := (barGamma (0 + k)).obj (AddCommMonCat.of M)
  let φ := closedCellsGammaMap k (n := 0) (symmMonoidalFun.resolutionUnit B)
  have bφ := fun m => (isWeakEquivalence (k := k) (barGamma.kanComplex_obj_obj (0 + k) M) m
    (op (zeroIndex 0))).bijective_mapπ₀
  let s := Equiv.ofBijective _ (barGamma.closedScalar_bijective k M)
  have bs : Function.Bijective fun x => SSet.π₀.mk (s.symm x) := by
    refine ⟨fun x y h => ?_, fun w => ?_⟩
    · have h' := (barGamma.π₀_mk_closedCells_eq_iff k M _ _).1 h
      exact (s.apply_symm_apply x).symm.trans (h'.trans (s.apply_symm_apply y))
    · obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective w
      exact ⟨s c, congrArg _ (s.symm_apply_apply c)⟩
  let v := (Equiv.ofBijective _ ((bφ (1 : ℕ)).comp bs)).symm
  have hv : ∀ c, v (SSet.π₀.mk (objMap (φ.app (1 : ℕ)) c)) = s c := fun c => by
    refine (Equiv.symm_apply_eq _).2 ?_
    exact ((congrArg (fun c => SSet.mapπ₀ _ (SSet.π₀.mk c)) (s.symm_apply_apply c)).trans
      (SSet.mapπ₀_mk _ _)).symm
  refine ⟨v, fun c => ?_⟩
  obtain ⟨d, hd⟩ := (bφ (2 : ℕ)).2 (SSet.π₀.mk c)
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
  have key : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      v (SSet.π₀.mk (objMap ((unitEndomorphisms k B).map f) c)) =
        s (objMap ((closedCellsGamma k B).map f) d) := fun f => by
    refine Eq.trans (congrArg v ?_) (hv _)
    have h := (hd.symm.trans (SSet.mapπ₀_mk _ d) :)
    exact (SSet.mapπ₀_mk (((unitEndomorphisms k B).map f).app (op (zeroIndex 0))) c).symm.trans
      ((congrArg (SSet.mapπ₀ _) h).trans ((SSet.mapπ₀_mk _ _).trans
        (congrArg (fun a => SSet.π₀.mk (objMap a d)) (φ.naturality f).symm)))
  exact (key _).trans ((closedScalar_map_fold k d).trans
    (congrArg₂ (· + ·) (key _).symm (key _).symm))

end Bar

/-- The looping of the bar construction of the natural numbers has objects in different
components. -/
theorem exists_π₀_ne (k : ℕ) :
    ∃ c c' : ((unitEndomorphisms k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ))).obj (1 : ℕ)).Obj,
      SSet.π₀.mk c ≠ SSet.π₀.mk c' := by
  obtain ⟨v, -⟩ := exists_equiv k ℕ
  obtain ⟨c, hc⟩ := SSet.π₀.mk_surjective (v.symm 0)
  obtain ⟨c', hc'⟩ := SSet.π₀.mk_surjective (v.symm 1)
  exact ⟨c, c', by rw [hc, hc']; exact v.symm.injective.ne Nat.zero_ne_one⟩

end FurtherNotions.UnitEndomorphismsSanity
