/-
The homotopy category of a commutative monoid as a constant 3-fold Segal space.
-/
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HoCatMonoid

/-!
# The homotopy category of a commutative monoid

The constant `Γ`-object of a commutative monoid `M` in 3-uple simplicial spaces has only identity
cells. Its homotopy category is discrete on the elements, and addition makes it symmetric monoidal
as the `Γ`-object does.

## Main results

* `FieldTheoryResults.ConformalNets.ConstantMonoidal.exists_inducedComparisons`
* `FieldTheoryResults.ConformalNets.ConstantMonoidal.eq_of_hom`: morphisms join only equal elements.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets.ConstantMonoidal

variable (M : Type) [AddCommMonoid M]

/-- The constant `Γ`-object of `M` in 3-uple simplicial spaces. -/
abbrev functor : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (gammaConst 3).obj (AddCommMonCat.of M)

/-- The constant space on a set. -/
abbrev constSpace (S : Type) : NUpleSimplicialSpace.{0} (2 + 1) :=
  NUpleSimplicialSpace.const (2 + 1) (discrete.obj S)

variable {S : Type}

/-- There is at most one arrow between two objects of a constant discrete space. -/
theorem subsingleton_arrow (x y : (constSpace S).Obj) :
    Subsingleton ((constSpace S).homSpace x y).Obj := by
  refine ⟨fun u v => hoPullback.fst_app_injective
    ((hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)) _ _ ?_⟩
  have key : ∀ w : ((constSpace S).homSpace x y).Obj,
      (hoPullback.fst _ _).app (op ⦋0⦌) w = x := fun w => by
    have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
      (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) w) (hZ.hoPullback_condition
      ((lift ((constSpace S).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((constSpace S).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
      ((lift ((constSpace S).objPoint x) ((constSpace S).objPoint y)).app (op (zeroIndex 2))))
    exact congrArg Prod.fst h
  exact (key u).trans (key v).symm

/-- Every morphism of the homotopy category of a constant discrete space is an identity. -/
theorem exists_eq_eqToHom {p q : hoCat (constSpace S)} (f : p ⟶ q) :
    ∃ h : p = q, f = eqToHom h := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  refine hoCat.hom_induction (X := constSpace S)
    (P := fun {x y} g => ∃ h : hoCat.mk x = hoCat.mk y, g = eqToHom h) (fun x => ⟨rfl, rfl⟩) ?_ f
  rintro x y z g a ⟨h, rfl⟩
  obtain rfl : y = z := eq_of_homSpace_const_discrete a
  obtain rfl : a = _ := (subsingleton_arrow y y).elim _ ((constSpace S).idHom y)
  exact ⟨h, by rw [hoCat.homMk_idHom, Category.comp_id]⟩

/-- The homotopy category of a constant discrete space is thin. -/
theorem subsingleton_hom (p q : hoCat (constSpace S)) : Subsingleton (p ⟶ q) :=
  ⟨fun f g => by
    obtain ⟨h, rfl⟩ := exists_eq_eqToHom f
    obtain ⟨-, rfl⟩ := exists_eq_eqToHom g
    rfl⟩

variable {M}

/-- The element of an object of the homotopy category. -/
def el (p : hoCat ((functor M).obj (1 : ℕ))) : Fin 1 → M := p.as

/-- Morphisms join only equal elements. -/
theorem eq_of_hom {p q : hoCat ((functor M).obj (1 : ℕ))} (f : p ⟶ q) : el p = el q := by
  obtain ⟨rfl, -⟩ := exists_eq_eqToHom (S := Fin 1 → M) f
  rfl

/-- Objects with one element are equal. -/
theorem obj_ext {p q : hoCat ((functor M).obj (1 : ℕ))} (h : el p = el q) : p = q :=
  congrArg (hoCat.mk (X := (functor M).obj (1 : ℕ))) h

/-- The element of the object of an element. -/
theorem el_mk (x : Fin 1 → M) : el (hoCat.mk (X := (functor M).obj (1 : ℕ)) x) = x := rfl

variable (M)

/-- Addition as a monoidal structure on the homotopy category. -/
@[instance_reducible]
def monoidal : MonoidalCategory (hoCat ((functor M).obj (1 : ℕ))) :=
  thinMonoidal (subsingleton_hom (S := Fin 1 → M))
    (fun p q => hoCat.mk (X := (functor M).obj (1 : ℕ)) (el p + el q))
    (hoCat.mk (X := (functor M).obj (1 : ℕ)) (0 : Fin 1 → M))
    (fun {p p' q q'} f g => eqToHom (by rw [eq_of_hom f, eq_of_hom g]))
    (fun p q r => eqToIso (obj_ext (by simp only [el_mk, add_assoc])))
    (fun p => eqToIso (obj_ext (by simp only [el_mk, zero_add])))
    (fun p => eqToIso (obj_ext (by simp only [el_mk, add_zero])))

/-- The element of a product is the sum. -/
theorem el_tensor (p q : hoCat ((functor M).obj (1 : ℕ))) :
    letI := monoidal M
    el (p ⊗ q) = el p + el q :=
  rfl

/-- The element of the image of a tuple. -/
theorem el_map {m : SegalGamma} (f : m ⟶ (1 : ℕ)) (T : hoCat ((functor M).obj m)) :
    el ((hoCat.map ((functor M).map f)).obj T) =
      gammaPush f.hom.toFun (show Fin (show ℕ from m) → M from T.as) :=
  rfl

/-- It is symmetric. -/
@[instance_reducible]
def symmetric : @SymmetricCategory (hoCat ((functor M).obj (1 : ℕ))) _ (monoidal M) :=
  letI := monoidal M
  thinSymmetric (C := hoCat ((functor M).obj (1 : ℕ))) (subsingleton_hom (S := Fin 1 → M))
    (fun p q => eqToIso (obj_ext
      ((el_tensor M p q).trans ((add_comm _ _).trans (el_tensor M q p).symm))))

/-- It is the structure of the `Γ`-object. -/
theorem exists_inducedComparisons :
    Nonempty (@InducedComparisons 2 (functor M) (monoidal M) (symmetric M)) := by
  let := monoidal M
  let := symmetric M
  have hh : ∀ p q : hoCat ((functor M).obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    subsingleton_hom (S := Fin 1 → M)
  have hpair : ∀ t : Fin 2 → M,
      gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 0).hom.toFun t +
          gammaPush (m := 2) (k := 1) (SegalGamma.segalMorphism 2 1).hom.toFun t =
        gammaPush (m := 2) (k := 1) (SegalGamma.ofFun ![1, 1]).hom.toFun t := fun t =>
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [gammaPush, Fin.sum_univ_two, SegalGamma.segalMorphism, SegalGamma.ofFun]
  refine ⟨{
    isSymmetricMonoidal := (isSymmetricMonoidalComplete_gammaConst 3 M).1
    tensorIso := NatIso.ofComponents (fun T => eqToIso (obj_ext
      ((el_tensor M _ _).trans ((congrArg₂ (· + ·) (el_map M _ T) (el_map M _ T)).trans
        ((hpair _).trans (el_map M _ T).symm))))) fun _ => (hh _ _).elim _ _
    unitIso := NatIso.ofComponents (fun T => eqToIso (obj_ext (by
      refine Eq.trans ?_ (el_map M _ T).symm
      change (0 : Fin 1 → M) = _
      funext j
      simp [gammaPush]))) fun _ => (hh _ _).elim _ _
    associator_eq := fun _ => (hh _ _).elim _ _
    braiding_eq := fun _ => (hh _ _).elim _ _
    leftUnitor_eq := fun _ => (hh _ _).elim _ _ }⟩

end FieldTheoryResults.ConformalNets.ConstantMonoidal

end
