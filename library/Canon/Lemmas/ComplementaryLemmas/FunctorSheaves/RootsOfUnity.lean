/-
Equivariance for the fourth and the second roots of unity over the real numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.DoubleCover
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Equivariant
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.GroupFunctor
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Equivariance depends on more than the orbits

The finite étale schemes over the real numbers are the finite sets with an action of the group `ℤˣ`
(complex conjugation).  The fourth roots of unity act on the second roots of unity by their squares,
and the second roots of unity act on themselves.  Both actions are transitive.  The direct image of
a constant sheaf along the squares is equivariant for the fourth roots of unity, by
`nonempty_equivariant_push`, but not for the second roots of unity.  In characteristic two it is an
extension of constant sheaves, which are equivariant for both.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.roots`: the roots of unity over the real numbers.
* `ComplementaryLemmas.FunctorSheaves.squareMap`: the squares of the fourth roots of unity.

## Main results

* `ComplementaryLemmas.FunctorSheaves.isEmpty_equivariant`: the direct image is not equivariant for the
  second roots of unity.
* `ComplementaryLemmas.FunctorSheaves.exists_shortExact_squareMap`: it is an extension of constant sheaves.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

section Automorphism

universe w v₁ u₁

variable {J : Type u₁} [Category.{v₁} J] {V : Type u} [Category.{v} V] [HasZeroMorphisms V]
  [HasCoproducts.{w} V] {X Y : J ⥤ Type w}

/-- If an automorphism of a point acts trivially on the direct image of a constant sheaf, it acts
trivially on the fibre. -/
theorem map_eq_of_pushObj_map_eq_id (f : X ⟶ Y) {W : V} (hW : 𝟙 W ≠ 0) {y : Y.Elements} {φ : y ⟶ y}
    (h : (pushObj f (constant W X)).map φ = 𝟙 _) (x : Fiber f y) : x.map f φ = x := by
  classical
  by_contra hx
  have h1 := inclConstant_map f W φ x
  rw [h, Category.comp_id] at h1
  have h2 := congrArg (· ≫ descConstant f y fun x' => if x' = x then 𝟙 W else 0) h1
  rw [inclConstant_desc, inclConstant_desc, if_pos rfl, if_neg hx] at h2
  exact hW h2

omit [HasZeroMorphisms V] in
/-- If an automorphism of a point acts trivially on the fibre, it acts trivially on the direct image
of a constant sheaf. -/
theorem pushObj_map_eq_id (f : X ⟶ Y) (W : V) {y : Y.Elements} {φ : y ⟶ y}
    (h : ∀ x : Fiber f y, x.map f φ = x) : (pushObj f (constant W X)).map φ = 𝟙 _ :=
  hom_ext fun x => (inclConstant_map f W φ x).trans
    ((congrArg (inclConstant f W y) (h x)).trans (Category.comp_id _).symm)

end Automorphism

/-- The group `ℤ / n` with the inversion: the `n`-th roots of unity over the real numbers. -/
def roots (n : ℕ) : SingleObj ℤˣ ⥤ GrpCat.{0} :=
  SingleObj.functor (X := GrpCat.of (Multiplicative (ZMod n)))
    { toFun u := GrpCat.ofHom (zpowGroupHom (u : ℤ))
      map_one' := GrpCat.hom_ext (MonoidHom.ext fun a => zpow_one a)
      map_mul' u v := GrpCat.hom_ext (MonoidHom.ext fun a => by
        exact (congrArg (a ^ ·) (mul_comm (u : ℤ) v)).trans (zpow_mul a v u)) }

/-- The conjugation of the roots of unity, as a map of the category with one object. -/
abbrev conj : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ :=
  (-1 : ℤˣ)

theorem roots_conj (n : ℕ) (a : Multiplicative (ZMod n)) : (toSets (roots n)).map conj a = a⁻¹ :=
  zpow_neg_one a

/-- The squares of the fourth roots of unity. -/
def square : roots 4 ⟶ roots 2 :=
  SingleObj.natTrans (F := roots 4) (G := roots 2)
    (GrpCat.ofHom (AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4)
      (ZMod 2)).toAddMonoidHom))
    fun u => GrpCat.hom_ext (MonoidHom.ext fun a => map_zpow (AddMonoidHom.toMultiplicative
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom) a (u : ℤ))

/-- The squares of the fourth roots of unity, as a map of functors of sets. -/
abbrev squareMap : toSets (roots 4) ⟶ toSets (roots 2) :=
  Functor.whiskerRight square (forget GrpCat)

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V] [HasCoproducts.{0} V]

/-- The direct image of a constant sheaf from the fourth to the second roots of unity is not
equivariant for the second roots of unity. -/
theorem isEmpty_equivariant {W : V} (hW : 𝟙 W ≠ 0) :
    IsEmpty ((pull V μ[toSets (roots 2)]).obj (pushObj squareMap (constant W _)) ≅
      (pull V (snd (toSets (roots 2)) (toSets (roots 2)))).obj
        (pushObj squareMap (constant W _))) := by
  refine ⟨fun e => ?_⟩
  let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let z : (toSets (roots 2) ⊗ toSets (roots 2)).Elements := ⟨SingleObj.star ℤˣ, (b, 1)⟩
  have hz : ∀ a : ZMod 2, -a = a := by decide
  let ψ : z ⟶ z := ⟨conj, Prod.ext ((roots_conj 2 b).trans (hz b)) ((roots_conj 2 1).trans (hz 0))⟩
  have h1 := e.hom.naturality ψ
  have h2 : ((pull V (snd (toSets (roots 2)) (toSets (roots 2)))).obj
      (pushObj squareMap (constant W _))).map ψ = 𝟙 _ := by
    refine pushObj_map_eq_id squareMap W (φ := (CategoryOfElements.map _).map ψ) fun x => ?_
    have h : ∀ a : ZMod 4, (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) a = 0 → -a = a := by decide
    exact Subtype.ext ((roots_conj 4 x.1).trans (h x.1 x.2))
  rw [h2, Category.comp_id] at h1
  have h3 := (cancel_mono (e.hom.app z)).1 (h1.trans (Category.id_comp _).symm)
  have h4 := map_eq_of_pushObj_map_eq_id squareMap hW (φ := (CategoryOfElements.map _).map ψ) h3
    ⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩
  have h5 : (-1 : ZMod 4) = 1 := (roots_conj 4 _).symm.trans (congrArg Subtype.val h4)
  exact absurd h5 (by decide)

/-- Every second root of unity is the square of two fourth roots of unity. -/
theorem card_fiber_squareMap (y : (toSets (roots 2)).Elements) :
    Nat.card (Fiber squareMap y) = 2 := by
  have h (c : ZMod 2) : Nat.card {a : ZMod 4 //
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = c} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide +revert
  exact h y.2

/-- The transport of the fibres is bijective. -/
theorem bijective_fiber_map {y y' : (toSets (roots 2)).Elements} (φ : y ⟶ y') :
    Function.Bijective (Fiber.map squareMap φ) := by
  have := Nat.finite_of_card_ne_zero ((card_fiber_squareMap y).trans_ne two_ne_zero)
  have := Nat.finite_of_card_ne_zero ((card_fiber_squareMap y').trans_ne two_ne_zero)
  refine (Nat.bijective_iff_injective_and_card _).2
    ⟨fun a b h => Subtype.ext ?_, (card_fiber_squareMap y).trans (card_fiber_squareMap y').symm⟩
  exact ((isIso_iff_bijective ((toSets (roots 4)).map φ.1)).1 inferInstance).1
    (congrArg Subtype.val h)

/-- In characteristic two the direct image of a constant sheaf from the fourth to the second roots
of unity is an extension of the constant sheaf by itself. -/
theorem exists_shortExact_squareMap {V : Type u} [Category.{v} V] [Abelian V] [HasCoproducts.{0} V]
    {W : V} (hW : 𝟙 W + 𝟙 W = 0) :
    ∃ (i : constant W _ ⟶ pushObj squareMap (constant W _))
      (p : pushObj squareMap (constant W _) ⟶ constant W _) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  have hfin (y : (toSets (roots 2)).Elements) : Finite (Fiber squareMap y) :=
    Nat.finite_of_card_ne_zero ((card_fiber_squareMap y).trans_ne two_ne_zero)
  let (y : (toSets (roots 2)).Elements) : Fintype (Fiber squareMap y) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := shortExact_doubleCover squareMap W bijective_fiber_map
    (fun y => Nat.card_eq_fintype_card.symm.trans (card_fiber_squareMap y)) hW
  exact ⟨_, _, w, hw⟩

end ComplementaryLemmas.FunctorSheaves
