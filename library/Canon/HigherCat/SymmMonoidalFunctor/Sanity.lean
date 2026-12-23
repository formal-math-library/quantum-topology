import Canon.HigherCat.SymmMonoidalFunctor
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Mathlib.Data.ZMod.Basic

/-!
# Tests for symmetric monoidal functors

* The `Γ`-object of a commutative monoid is a symmetric monoidal complete n-fold Segal space,
  so the functors between two of them are functors of the kind the source speaks of.
* A symmetric monoidal functor has a value at every object. Between the `Γ`-objects of two
  commutative monoids `M` and `N`, which are symmetric monoidal categories with only identity
  morphisms, the value is additive and sends `0` to `0`; every homomorphism of monoids is the
  value of a functor; the map `a ↦ a + 1` of the natural numbers is not.
* Between the `Γ`-objects of two commutative monoids the symmetric monoidal functors are the
  homomorphisms of monoids, a functor being determined by its values: there is one from the
  integers modulo 2 to the natural numbers and there are two in the other direction.
* A natural transformation of `Γ`-objects is a symmetric monoidal functor, with the expected
  values, and the identity functor has the value `a` at `a`. Not every symmetric monoidal
  functor is a natural transformation.
* A symmetric monoidal functor has values on the morphisms of every degree, not only on the
  objects. The bar construction of a commutative monoid has one object and the elements of the
  monoid as its morphisms of the top degree: two homomorphisms of monoids that differ give
  different functors between bar constructions, although these agree on the one object.
* There is no symmetric monoidal functor from a source with an object to a target without
  objects, while there is one from the `Γ`-object without objects to every target: the notion
  is not symmetric in its two arguments.
* Out of the `Γ`-object corepresented by `⟨1⟩`, the free symmetric monoidal ∞-groupoid on one
  object, every object of the target is up to a path the value of a functor at the generator.
-/

namespace HigherCat

namespace SymmMonoidalFunctorSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-- The symmetric monoidal functor given by a natural transformation of `Γ`-objects. -/
def ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    SymmMonoidalFunctor A B :=
  symmMonoidalFun.ofNatTrans F

/-- The value of a symmetric monoidal functor `Z` at an object `p` of the source. -/
def value {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : SymmMonoidalFunctor A B)
    (p : (A.obj (1 : ℕ)).Obj) : (B.obj (1 : ℕ)).Obj :=
  (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z

/-! ### Natural transformations -/

/-- The functor of a natural transformation `F` has the value `F p` at an object `p`. -/
theorem value_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (p : (A.obj (1 : ℕ)).Obj) :
    value (ofNatTrans F) p = ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) p :=
  MonoidalFunSanity.evalObj_ofNatTrans F p

/-- The identity functor has the value `p` at `p`. -/
theorem value_ofNatTrans_id (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) : value (ofNatTrans (𝟙 A)) p = p :=
  value_ofNatTrans (𝟙 A) p

/-! ### Commutative monoids -/

/-- The `Γ`-object of a commutative monoid is a symmetric monoidal complete n-fold Segal space:
the functors between such objects are symmetric monoidal functors of `(∞, n)`-categories in the
sense of the source. -/
theorem isSymmetricMonoidalComplete_gammaConst (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) :=
  ⟨⟨fun m => show IsNFoldSegal ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (discrete.obj (Fin m → M))) from
      ⟨fun _ _ => (isSegalSpace_const_iff _).2 (discrete_kanComplex _),
        fun _ _ _ => isWeakEquivalence_id _⟩,
    fun m l => isWeakEquivalence_pi_lift_gammaMonoid _ m l⟩,
    fun m => isCompleteNFoldSegal_const_discrete n (Fin m → M)⟩

section Monoid

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids is additive
on objects. -/
theorem value_add
    (Z : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))) (a b : M) :
    gammaConst.toElement (value Z (gammaConst.ofElement n (op (zeroIndex n)) (a + b))) =
      gammaConst.toElement (value Z (gammaConst.ofElement n (op (zeroIndex n)) a)) +
        gammaConst.toElement (value Z (gammaConst.ofElement n (op (zeroIndex n)) b)) :=
  MonoidalFunSanity.evalObj_add Z a b

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids sends the
unit object `0` to the unit object `0`. -/
theorem value_zero
    (Z : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))) :
    gammaConst.toElement (value Z (gammaConst.ofElement n (op (zeroIndex n)) (0 : M))) = 0 :=
  MonoidalFunSanity.evalObj_zero Z

/-- Every homomorphism of commutative monoids is the value on objects of a symmetric monoidal
functor between their `Γ`-objects. -/
theorem exists_value_eq (f : M →+ N) :
    ∃ Z : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N)),
      ∀ a : M, gammaConst.toElement
        (value Z (gammaConst.ofElement n (op (zeroIndex n)) a)) = f a :=
  MonoidalFunSanity.exists_evalObj_eq f

/-- No symmetric monoidal functor from the natural numbers to themselves has the values
`a ↦ a + 1`: this map does not preserve the unit object. -/
theorem not_exists_value_succ :
    ¬ ∃ Z : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((gammaConst n).obj (AddCommMonCat.of ℕ)),
      ∀ a : ℕ, gammaConst.toElement
        (value Z (gammaConst.ofElement n (op (zeroIndex n)) a)) = a + 1 :=
  MonoidalFunSanity.not_exists_evalObj_succ

/-- No symmetric monoidal functor from the integers modulo 2 to the natural numbers has the
value `1` at the object `1`: twice that object is the unit, and twice `1` is not `0`. -/
theorem not_exists_value_one_eq_one :
    ¬ ∃ Z : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of (ZMod 2)))
      ((gammaConst n).obj (AddCommMonCat.of ℕ)),
      gammaConst.toElement
        (value Z (gammaConst.ofElement n (op (zeroIndex n)) (1 : ZMod 2))) = 1 := by
  rintro ⟨Z, hZ⟩
  have h := value_add Z (1 : ZMod 2) 1
  have h0 := value_zero Z
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  rw [e, h0, hZ] at h
  exact absurd h (by decide)

/-- The `Γ`-objects of two commutative monoids are symmetric monoidal complete n-fold Segal
spaces, and the symmetric monoidal functors between them are the homomorphisms of monoids:
there is a bijection that sends a functor to its values. -/
theorem exists_equiv_addMonoidHom :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) ∧
      IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of N)) ∧
      ∃ e : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of M))
          ((gammaConst n).obj (AddCommMonCat.of N)) ≃ (M →+ N),
        ∀ Z a, e Z a = gammaConst.toElement
          (value Z (gammaConst.ofElement n (op (zeroIndex n)) a)) :=
  ⟨isSymmetricMonoidalComplete_gammaConst n M, isSymmetricMonoidalComplete_gammaConst n N,
    gammaConst.functorEquiv, fun _ _ => rfl⟩

/-- Two symmetric monoidal functors between the `Γ`-objects of two commutative monoids with the
same values at all objects are equal. -/
theorem eq_of_value_eq
    {Z Z' : SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))}
    (h : ∀ a : M, value Z (gammaConst.ofElement n (op (zeroIndex n)) a) =
      value Z' (gammaConst.ofElement n (op (zeroIndex n)) a)) : Z = Z' :=
  gammaConst.functorValue_injective (funext fun a => congrArg gammaConst.toElement (h a))

/-- From the integers modulo 2 to the natural numbers there is exactly one symmetric monoidal
functor, as there is exactly one homomorphism of monoids, the zero map. -/
theorem subsingleton_symmMonoidalFunctor_zmod_two_nat (n : ℕ) :
    Subsingleton (SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of (ZMod 2)))
      ((gammaConst n).obj (AddCommMonCat.of ℕ))) := by
  have : Subsingleton (ZMod 2 →+ ℕ) := ⟨fun f g => by
    have key : ∀ h : ZMod 2 →+ ℕ, ∀ x : ZMod 2, h x = 0 := by
      intro h x
      have h2 : h x + h x = 0 := by
        rw [← map_add, show x + x = 0 from by revert x; decide, map_zero]
      omega
    ext x
    rw [key f x, key g x]⟩
  exact (gammaConst.functorEquiv (n := n) (M := ZMod 2) (N := ℕ)).subsingleton

/-- From the natural numbers to the integers modulo 2 there are exactly two symmetric monoidal
functors, one for each value at the object `1`. -/
theorem card_symmMonoidalFunctor_nat_zmod_two (n : ℕ) :
    Nat.card (SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((gammaConst n).obj (AddCommMonCat.of (ZMod 2)))) = 2 := by
  refine (Nat.card_congr (gammaConst.functorEquiv (n := n) (M := ℕ) (N := ZMod 2))).trans ?_
  rw [Nat.card_congr (multiplesHom (ZMod 2)).symm, Nat.card_zmod]

end Monoid

/-! ### Bar constructions: the values on the morphisms -/

section Bar

/-- The `Γ`-object of the k-fold bar construction of the natural numbers, the symmetric
monoidal category with one object, one `j`-morphism for `j < k` and the natural numbers as
`k`-morphisms, is a symmetric monoidal complete k-fold Segal space: its only invertible
`k`-morphism is `0`. -/
theorem isSymmetricMonoidalComplete_barGamma_nat (k : ℕ) :
    IsSymmetricMonoidalComplete ((barGamma k).obj (AddCommMonCat.of ℕ)) :=
  ⟨isSymmetricMonoidal_barGamma ℕ, fun m =>
    (bar_isCompleteNFoldSegal (k := k) (A := Fin m → ℕ) fun _ _ h => funext fun i =>
      Nat.eq_zero_of_add_eq_zero_right (congrFun h i)).of_iso (barGammaObjIso ℕ m).symm⟩

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

/-- A symmetric monoidal functor is not determined by its values on objects: between the
bar constructions of two commutative monoids, which have one object each, two homomorphisms
that differ give different functors. They are told apart by their values on the morphisms of
the top degree, the cells of multi-index `(1, …, 1)`, which are the elements of the monoid. -/
theorem ofNatTrans_barGamma_map_injective (k : ℕ) :
    Function.Injective fun φ : M →+ N =>
      (ofNatTrans ((barGamma (k + 1)).map (AddCommMonCat.ofHom φ)) :
        SymmMonoidalFunctor ((barGamma (k + 1)).obj (AddCommMonCat.of M))
          ((barGamma (k + 1)).obj (AddCommMonCat.of N))) := by
  intro φ ψ h
  ext a
  obtain ⟨f, rfl⟩ := (boxSubmonoid.eval_corner_bijective (A := M) (k := k + 1) rfl).2 a
  let l : (Fin (k + 1) → SimplexCategory)ᵒᵖ := op fun _ => ⦋1⦌
  let p : ((((barGamma (k + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).obj l) _⦋0⦌ :=
    fun _ : Fin 1 => f
  have e := congrArg (fun Z : SymmMonoidalFunctor ((barGamma (k + 1)).obj (AddCommMonCat.of M))
      ((barGamma (k + 1)).obj (AddCommMonCat.of N)) =>
    (symmMonoidalFun.evalAt ((barGamma (k + 1)).obj (AddCommMonCat.of N)) l p).app (op ⦋0⦌) Z) h
  have e' := ((MonoidalFunSanity.evalAt_ofNatTrans
    ((barGamma (k + 1)).map (AddCommMonCat.ofHom φ)) l p).symm.trans e).trans
      (MonoidalFunSanity.evalAt_ofNatTrans ((barGamma (k + 1)).map (AddCommMonCat.ofHom ψ)) l p)
  exact congrArg (fun g : boxSubmonoid N _ =>
    boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) g) (congrFun e' 0)

/-- The bar constructions of the natural numbers are symmetric monoidal complete Segal spaces
with one object, and the endomorphisms of the monoid of natural numbers give pairwise different
symmetric monoidal functors from such a bar construction to itself. -/
theorem isSymmetricMonoidalComplete_barGamma_nat_and_ofNatTrans_injective (k : ℕ) :
    IsSymmetricMonoidalComplete ((barGamma (k + 1)).obj (AddCommMonCat.of ℕ)) ∧
      Function.Injective fun φ : ℕ →+ ℕ =>
        (ofNatTrans ((barGamma (k + 1)).map (AddCommMonCat.ofHom φ)) :
          SymmMonoidalFunctor ((barGamma (k + 1)).obj (AddCommMonCat.of ℕ))
            ((barGamma (k + 1)).obj (AddCommMonCat.of ℕ))) :=
  ⟨isSymmetricMonoidalComplete_barGamma_nat (k + 1), ofNatTrans_barGamma_map_injective k⟩

/-- The symmetric monoidal category with one object whose endomorphisms are the natural
numbers, a symmetric monoidal `(∞, 1)`-category, has more than one symmetric monoidal functor
to itself, although it has only one object: the functors of the zero map and of the identity
map differ on the morphism `1`. -/
theorem nontrivial_symmMonoidalFunctor_barGamma_nat :
    Nontrivial (SymmMonoidalFunctor ((barGamma 1).obj (AddCommMonCat.of ℕ))
      ((barGamma 1).obj (AddCommMonCat.of ℕ))) :=
  ⟨⟨_, _, fun h => absurd (DFunLike.congr_fun
    (ofNatTrans_barGamma_map_injective 0 (M := ℕ) (N := ℕ) (a₁ := 0) (a₂ := AddMonoidHom.id ℕ) h)
    1) (by decide)⟩⟩

end Bar

/-! ### Sources and targets without objects -/

/-- There is no symmetric monoidal functor from a source with an object to a target without
objects. -/
theorem isEmpty_of_isEmpty {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (p : (A.obj (1 : ℕ)).Obj) [h : IsEmpty (B.obj (1 : ℕ)).Obj] :
    IsEmpty (SymmMonoidalFunctor A B) :=
  ⟨fun Z => h.false (value Z p)⟩

/-- There is no symmetric monoidal functor from the natural numbers to the `Γ`-object without
objects. -/
theorem isEmpty_symmMonoidalFunctor_nat_empty (n : ℕ) :
    IsEmpty (SymmMonoidalFunctor ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discrete.obj PEmpty)))) :=
  haveI : IsEmpty (((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PEmpty.{1}))).obj (1 : ℕ)).Obj :=
    ⟨fun x => PEmpty.elim x⟩
  isEmpty_of_isEmpty (gammaConst.ofElement n (op (zeroIndex n)) (0 : ℕ))

/-- There is a symmetric monoidal functor from the `Γ`-object without objects to the natural
numbers: the two arguments of the notion cannot be exchanged. -/
theorem nonempty_symmMonoidalFunctor_empty_nat (n : ℕ) :
    Nonempty (SymmMonoidalFunctor
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (discrete.obj PEmpty)))
      ((gammaConst n).obj (AddCommMonCat.of ℕ))) :=
  ⟨ofNatTrans
    { app := fun m =>
        { app := fun k =>
            { app := fun q => ↾fun x => PEmpty.elim x
              naturality := fun _ _ _ => by
                ext x
                exact PEmpty.elim x }
          naturality := fun _ _ _ => by
            ext q x
            exact PEmpty.elim x }
      naturality := fun _ _ _ => by
        ext k q x
        exact PEmpty.elim x }⟩

/-! ### Functors that are not natural transformations -/

/-- A symmetric monoidal functor need not be a natural transformation of `Γ`-objects: out of the
`Γ`-object corepresented by `⟨1⟩`, into the `Γ`-object constant at the contractible groupoid on
two objects, there is one that preserves the unit object only up to an isomorphism. -/
theorem exists_ne_ofNatTrans (n : ℕ) :
    ∃ Z : SymmMonoidalFunctor (MonoidalFunSanity.freeGamma n) (MonoidalFunSanity.pairGamma n),
      ∀ F : MonoidalFunSanity.freeGamma n ⟶ MonoidalFunSanity.pairGamma n, Z ≠ ofNatTrans F :=
  MonoidalFunSanity.exists_obj_ne_ofNatTrans n

/-! ### The free symmetric monoidal ∞-groupoid on one object -/

/-- Out of the `Γ`-object corepresented by `⟨1⟩`, every object of a target `B` is joined by a
path to the value at the generating object of some symmetric monoidal functor. -/
theorem exists_value_generator (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (b : (B.obj (1 : ℕ)).Obj) :
    ∃ Z : SymmMonoidalFunctor (MonoidalFunSanity.freeGamma n) B,
      SSet.π₀.mk (value Z (MonoidalFunSanity.freeGamma.generator n)) = SSet.π₀.mk b := by
  obtain ⟨c, hc⟩ := (MonoidalFunSanity.bijective_mapπ₀_evalObj_freeGamma B).2 (SSet.π₀.mk b)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨Z, hc⟩

end SymmMonoidalFunctorSanity

end HigherCat
