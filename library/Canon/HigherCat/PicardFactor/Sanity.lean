import Canon.Bordism.Higher.DBrane.Sanity
import Canon.HigherCat.PicardFactor
import Canon.HigherCat.PicardSubgroupoid.Sanity
import Canon.Lemmas.HigherCat.CarryTheory
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.LaxArrowOrdered
import Canon.Lemmas.HigherCat.OneObjectTheories

/-!
# Tests of factorisation through the maximal Picard subgroupoid

* The universal property gives the examples: the theory of a natural transformation with
  invertible values factors, so every strict theory with values in an abelian group factors, and
  the inclusion of the maximal Picard subgroupoid factors.
* With values in a commutative monoid, the strict theories that factor are exactly the invertible
  ones; the theory of a homomorphism factors exactly when its values have additive inverses, and
  the identity theory of the natural numbers does not.
* Morphisms count, not only objects: in the integers with their order every object is invertible,
  and the identity theory does not factor, because of the morphism `0 ≤ 1`.
* The values at objects do not decide: the natural numbers, regarded as a category with one object,
  have one object, the unit, and their identity theory does not factor.
* Theories need not be strict: when the whole target is invertible every theory factors, and the
  integers modulo 4, an extension of the integers modulo 2 by themselves, give such a theory that is
  equivalent to no strict one.
-/

namespace HigherCat

namespace PicardFactorSanity

open CategoryTheory Simplicial MonoidalCategory Opposite NUpleSimplicialSpace InvertibleTheorySanity
open PicardSubgroupoidSanity HigherBord.DBraneSanity

universe u

variable {n : ℕ}

/-- A strict theory that passes through the inclusion of the maximal Picard subgroupoid
factors. -/
theorem factorsThroughPicard_comp_inclusion {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (G : A ⟶ picardSubgroupoid B) :
    symmMonoidalFun.FactorsThroughPicard
      (symmMonoidalFun.ofNatTrans (G ≫ picardSubgroupoid.inclusion B)) := by
  refine ⟨symmMonoidalFun.ofNatTrans G, ?_⟩
  rw [symmMonoidalFun.postcompObj_ofNatTrans]
  exact IsEquivalentObj.refl _ _

/-- A strict theory all of whose values are invertible factors. -/
theorem factorsThroughPicard_of_isInvertibleTheory {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ B) (h : symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F)) :
    symmMonoidalFun.FactorsThroughPicard (symmMonoidalFun.ofNatTrans F) :=
  factor_inclusion B F h ▸ factorsThroughPicard_comp_inclusion (factor B F h)

/-- The inclusion of the maximal Picard subgroupoid factors through it. -/
theorem factorsThroughPicard_inclusion (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.FactorsThroughPicard
      (symmMonoidalFun.ofNatTrans (picardSubgroupoid.inclusion B)) :=
  factorsThroughPicard_of_isInvertibleTheory _ (isInvertibleTheory_inclusion B)

/-- Every strict theory with values in an abelian group factors, whatever its source. -/
theorem factorsThroughPicard_gammaConst_of_addCommGroup (G : Type u) [AddCommGroup G]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ (gammaConst n).obj (AddCommMonCat.of G)) :
    symmMonoidalFun.FactorsThroughPicard (symmMonoidalFun.ofNatTrans F) :=
  factorsThroughPicard_of_isInvertibleTheory F
    (isInvertibleTheory_gammaConst_of_addCommGroup n G A _)

/-- A theory that factors is equivalent to an invertible theory. -/
theorem exists_isInvertibleTheory_of_factorsThroughPicard
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {Z : (symmMonoidalFun A B).Obj}
    (h : symmMonoidalFun.FactorsThroughPicard Z) :
    ∃ P : (symmMonoidalFun A B).Obj, symmMonoidalFun.IsInvertibleTheory P ∧
      IsEquivalentObj (symmMonoidalFun A B) P Z :=
  let ⟨W, hW⟩ := h
  ⟨_, isInvertibleTheory_postcomp_inclusion B W, hW⟩

/-- With values in a commutative monoid, a theory that factors has invertible values at all
objects. -/
theorem isInvertibleObj_evalObj_of_factorsThroughPicard {M : Type u} [AddCommMonoid M]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj}
    (h : symmMonoidalFun.FactorsThroughPicard Z) (x : (A.obj (1 : ℕ)).Obj) :
    IsInvertibleObj ((gammaConst n).obj (AddCommMonCat.of M))
      ((symmMonoidalFun.evalObj _ x).app (op ⦋0⦌) Z) := by
  obtain ⟨P, hP, hPZ⟩ := exists_isInvertibleTheory_of_factorsThroughPicard h
  have e := eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M)
    (isEquivalentObj_evalObj_of_hasConstantPaths (fun _ => hasConstantPaths_discrete _) hPZ x)
  exact e ▸ isInvertibleObj_evalObj hP x

/-- With values in a commutative monoid a strict theory factors exactly when it is invertible:
the factorisation up to equivalence says no more and no less. -/
theorem factorsThroughPicard_gammaConst_iff {M : Type u} [AddCommMonoid M]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ (gammaConst n).obj (AddCommMonCat.of M)) :
    symmMonoidalFun.FactorsThroughPicard (symmMonoidalFun.ofNatTrans F) ↔
      symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans F) := by
  refine ⟨fun h => ⟨fun x => ?_, fun j _ _ _ => isInvertible_cellLine_gammaConst M j _⟩,
    factorsThroughPicard_of_isInvertibleTheory F⟩
  have hx := isInvertibleObj_evalObj_of_factorsThroughPicard h x
  rwa [MonoidalFunSanity.evalObj_eq_evalAt] at hx

/-- The theory of a homomorphism of commutative monoids factors exactly when all its values have
additive inverses. -/
theorem factorsThroughPicard_gammaConst_map_iff {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) :
    symmMonoidalFun.FactorsThroughPicard
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom f))) ↔
      ∀ a : M, IsAddUnit (f a) :=
  (factorsThroughPicard_gammaConst_iff _).trans (isInvertibleTheory_gammaConst_map_iff M f)

/-- The inclusion of the natural numbers in the integers factors and the identity theory of the
natural numbers does not: the object `1` has no inverse. -/
theorem factorsThroughPicard_natCast_and_not_id (n : ℕ) :
    symmMonoidalFun.FactorsThroughPicard (symmMonoidalFun.ofNatTrans
        ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))) ∧
      ¬ symmMonoidalFun.FactorsThroughPicard
        (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ)))) :=
  ⟨factorsThroughPicard_gammaConst_of_addCommGroup ℤ _, fun h =>
    not_isInvertibleTheory_id_gammaConst_nat n ((factorsThroughPicard_gammaConst_iff _).1 h)⟩

/-! ### Morphisms count -/

/-- Evaluation at the cells of `A⟨1⟩` commutes with the maps of multi-indices when the
cells of the target have only constant paths. -/
theorem evalAt_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k)) {k k' : (Fin n → SimplexCategory)ᵒᵖ}
    (f : k ⟶ k') (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) (P : (symmMonoidalFun A B).Obj) :
    (symmMonoidalFun.evalAt B k' (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) p)).app (op ⦋0⦌) P =
      ((B.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) P) := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) P) (coherentNat.evalAt_map
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B)
    (d := (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    (d' := (((1 : ℕ), k') : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ))
    ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((1 : ℕ), k'))
    (hB k') (p, ULift.up (Quot.mk _ (toZero k.unop))))
  have e1 : ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))).map
      ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
        ((1 : ℕ), k'))).app (op ⦋0⦌) (p, ULift.up (Quot.mk _ (toZero k.unop))) =
      (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) p, ULift.up (Quot.mk _ (toZero k'.unop))) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj A).map
        ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), k'))).app (op ⦋0⦌) p) = _
      simp only [Functor.uncurry_obj_map]
      erw [CategoryTheory.Functor.map_id]
      rfl
    · exact ULift.ext _ _ ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n k').elim _ _)
  rw [e1] at h
  refine h.trans ?_
  have e2 : ∀ v : ((B.obj (1 : ℕ)).obj k) _⦋0⦌,
      ((Functor.uncurry.obj B).map
        ((𝟙 _, f) : (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶
          ((1 : ℕ), k'))).app (op ⦋0⦌) v = ((B.obj (1 : ℕ)).map f).app (op ⦋0⦌) v := fun v => by
    simp only [Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id]
    rfl
  exact e2 _

/-- The vertex `ε` of the index of 1-morphisms in one direction. -/
def endIndex (ε : Fin 2) : zeroIndex 1 ⟶ (cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌) := fun i => by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact SimplexCategory.const ⦋0⦌ ⦋1⦌ ε

/-- The identity theory of the integers with their order does not factor, although all objects
are invertible: the morphism `0 ≤ 1` has no inverse. -/
theorem not_factorsThroughPicard_id_orderedGamma_int :
    ¬ symmMonoidalFun.FactorsThroughPicard
      (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ)))) := by
  intro h
  obtain ⟨P, hP, hPZ⟩ := exists_isInvertibleTheory_of_factorsThroughPicard h
  have hle : MonoidChain.ofList [Multiplicative.ofAdd (0 : ℤ)] 1 ≤
      MonoidChain.ofList [Multiplicative.ofAdd (1 : ℤ)] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact Multiplicative.ofAdd_le.2 zero_le_one
  let e : (((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ := orderNerve.edge _ _ hle
  let v := (symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) _ e).app (op ⦋0⦌) P
  -- the value of `P` at the morphism is invertible
  have hv := (isInvertible_orderSpace_iff (P := MonoidChain (Multiplicative ℤ) 1) v).1
    (hP.2 1 Nat.one_pos le_rfl e)
  -- its ends are equivalent to the values of the identity theory at the ends
  have hend : ∀ ε : Fin 2,
      IsEquivalentObj ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ))
        ((((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).map (endIndex ε).op).app (op ⦋0⦌) v)
        ((((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).map (endIndex ε).op).app (op ⦋0⦌) e) := by
    intro ε
    let x := (((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).map (endIndex ε).op).app (op ⦋0⦌) e
    have hx : IsEquivalentObj ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ))
        ((symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) (op (zeroIndex 1)) x).app
          (op ⦋0⦌) P) x := by
      have h0 := isEquivalentObj_evalObj_of_hasConstantPaths
        (fun _ => hasConstantPaths_discrete _) hPZ x
      rw [MonoidalFunSanity.evalObj_eq_evalAt] at h0
      exact (congrArg (IsEquivalentObj ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)) _)
        (MonoidalFunSanity.evalAt_ofNatTrans_id (orderedGamma (Multiplicative ℤ))
          (op (zeroIndex 1)) x)).mp h0
    have hnat' := evalAt_map (fun _ => hasConstantPaths_discrete _) (endIndex ε).op e P
    rw [hnat'] at hx
    exact hx
  have h0 := ((InvertibleObjSanity.isEquivalentObj_orderedGamma_iff _ _).1 (hend 0)).1
  have h1 := ((InvertibleObjSanity.isEquivalentObj_orderedGamma_iff _ _).1 (hend 1)).2
  have h10 : Multiplicative.ofAdd (1 : ℤ) ≤ Multiplicative.ofAdd (0 : ℤ) :=
    le_trans h1 (le_trans ((MonoidChain.le_iff_one _ _).1 hv) h0)
  exact absurd (Multiplicative.ofAdd_le.1 h10) (by decide)

/-- The identity theory of the natural numbers, regarded as a category with one object, does not
factor: its value at the one object is the unit, but an equivalence to a theory with invertible
values would make the morphism `1` invertible. -/
theorem not_factorsThroughPicard_id_deloopGamma_nat :
    ¬ symmMonoidalFun.FactorsThroughPicard
      (symmMonoidalFun.ofNatTrans (𝟙 (deloopGamma.obj (AddCommMonCat.of ℕ)))) := by
  intro h
  obtain ⟨P, hP, hPZ⟩ := exists_isInvertibleTheory_of_factorsThroughPicard h
  obtain ⟨η, hη⟩ := symmMonoidalFun.exists_arrowElt_mul_eq_of_isEquivalentObj hPZ
  let B := deloopGamma.obj (AddCommMonCat.of ℕ)
  let g : Multiplicative (Fin 1 → ℕ) := Multiplicative.ofAdd fun _ => 1
  let f : ((B.obj (1 : ℕ)).obj (op (singleLine.obj ⦋1⦌))) _⦋0⦌ :=
    ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative (Fin 1 → ℕ)))
      (X₁ := SingleObj.star (Multiplicative (Fin 1 → ℕ))) g
  have h1 := hη f
  rw [Subsingleton.elim (((B.obj (1 : ℕ)).map (singleEnd 0).op).app (op ⦋0⦌) f)
    (((B.obj (1 : ℕ)).map (singleEnd 1).op).app (op ⦋0⦌) f), mul_comm] at h1
  have h2 := mul_left_cancel h1
  rw [MonoidalFunSanity.evalAt_ofNatTrans_id] at h2
  have hf : symmMonoidalFun.arrowElt f = g := GroupNerve.elt_mk₁ g
  rw [hf] at h2
  have hk : (cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌) = singleLine.obj ⦋1⦌ := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have hv : ∀ (k : Fin 1 → SimplexCategory) (_ : k = singleLine.obj ⦋1⦌)
      (p : ((B.obj (1 : ℕ)).obj (op k)) _⦋0⦌)
      (q : ((B.obj (1 : ℕ)).obj (op (singleLine.obj ⦋1⦌))) _⦋0⦌),
      HEq p q → HEq ((symmMonoidalFun.evalAt B (op k) p).app (op ⦋0⦌) P)
        ((symmMonoidalFun.evalAt B (op (singleLine.obj ⦋1⦌)) q).app (op ⦋0⦌) P) := by
    rintro k rfl p q h
    rw [eq_of_heq h]
  have hp : (symmMonoidalFun.evalAt B (op ((cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌))) f).app
      (op ⦋0⦌) P = (symmMonoidalFun.evalAt B (op (singleLine.obj ⦋1⦌)) f).app (op ⦋0⦌) P :=
    eq_of_heq (hv _ hk f f HEq.rfl)
  let e : ComposableArrows (SingleObj (Multiplicative (Fin 1 → ℕ))) 1 :=
    (symmMonoidalFun.evalAt B (op (singleLine.obj ⦋1⦌)) f).app (op ⦋0⦌) P
  have hi : IsInvertible (nerve (SingleObj (Multiplicative (Fin 1 → ℕ))) ⋙ discrete)
      (ComposableArrows.mk₁ e.hom) := by
    rw [ComposableArrows.mk₁_hom]
    exact (congrArg (fun q => IsInvertible (nerve (SingleObj (Multiplicative (Fin 1 → ℕ))) ⋙
      discrete) q) hp).mp (hP.2 1 Nat.one_pos le_rfl f)
  have := (isInvertible_nerve_comp_discrete_iff _ e.hom).1 hi
  have hu : (show Multiplicative (Fin 1 → ℕ) from inv e.hom) * g = 1 :=
    (congrArg (_ * ·) h2).trans (IsIso.hom_inv_id e.hom)
  exact absurd (congrFun (congrArg Multiplicative.toAdd hu) 0) (Nat.succ_ne_zero _)

/-! ### Theories that are not strict -/

/-- When the whole target is invertible every theory factors, strict or not. -/
theorem factorsThroughPicard_of_isIso_inclusion {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    [IsIso (picardSubgroupoid.inclusion B)] (Z : (symmMonoidalFun A B).Obj) :
    symmMonoidalFun.FactorsThroughPicard Z := by
  refine ⟨symmMonoidalFun.postcompObj (inv (picardSubgroupoid.inclusion B)) Z, ?_⟩
  have h : symmMonoidalFun.postcompObj (picardSubgroupoid.inclusion B)
      (symmMonoidalFun.postcompObj (inv (picardSubgroupoid.inclusion B)) Z) = Z := by
    have e := coherentNat.postcomp_comp (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
      (Functor.uncurry.map (inv (picardSubgroupoid.inclusion B)))
      (Functor.uncurry.map (picardSubgroupoid.inclusion B))
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      coherentNat.postcomp_id] at e
    exact congrArg (fun f => f.app (op ⦋0⦌) Z) e.symm
  exact h.symm ▸ IsEquivalentObj.refl _ _

/-- A theory that factors need not be strict, not even up to equivalence: the one that the
extension of the integers modulo 2 by themselves in the integers modulo 4 gives, with values in
the groupoid with one object whose automorphisms are the integers modulo 2, factors and is
equivalent to no natural transformation. -/
theorem exists_factorsThroughPicard_ne_ofNatTrans :
    ∃ (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0) (Z : (symmMonoidalFun A B).Obj),
      symmMonoidalFun.FactorsThroughPicard Z ∧ ∀ F : A ⟶ B,
        ¬ IsEquivalentObj (symmMonoidalFun A B) (symmMonoidalFun.ofNatTrans F) Z := by
  obtain ⟨Z, hZ⟩ := CarryTheory.exists_ne_ofNatTrans
  have hu : ∀ m : ℕ, Unique (CarryTheory.parityLoops.obj m).Obj := fun m =>
    (nerveEquiv (C := SingleObj (Multiplicative (Fin m → ZMod 2)))).unique
  have key : ∀ a b : (CarryTheory.parityLoops.obj (1 : ℕ)).Obj,
      IsEquivalentObj (CarryTheory.parityLoops.obj (1 : ℕ)) a b := fun a b =>
    congrArg SSet.π₀.mk (Subsingleton.elim a b)
  have : IsIso (picardSubgroupoid.inclusion CarryTheory.parityLoops) :=
    (isIso_inclusion_zero_iff _).2 fun x =>
      ⟨x, (hu 2).default, (hu 0).default, key _ _, key _ _, key _ _⟩
  exact ⟨_, _, Z, factorsThroughPicard_of_isIso_inclusion Z, hZ⟩

end PicardFactorSanity

end HigherCat
