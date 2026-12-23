/-
The symmetric monoidal category of stratified bordisms.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.OrientedStratified.DisjointUnion
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of stratified bordisms

For `n` fixed the objects are the closed stratified manifolds of dimension `n` and the morphisms
the classes of stratified bordisms of dimension `n + 1`. Composition glues collars, the identity
is the class of the cylinder, and disjoint union makes the category symmetric monoidal.

## Main definitions

* `OrientedStratified.stratifiedCategory`: the category.
* `OrientedStratified.stratifiedSymmetricCategory`: its symmetric monoidal structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace OrientedStratified

variable {n : ℕ}

namespace Bord.Class

variable {M N P M' N' : Closed.{0} n}

/-- The class of a bordism. -/
def mk (W : Bord M N) : Class M N := Quot.mk _ W

theorem sound {W W' : Bord M N} (h : Equiv W W') : mk W = mk W' := Quot.sound h

theorem mk_eq_mk {W W' : Bord M N} : mk W = mk W' ↔ Equiv W W' :=
  ⟨fun h => by
    simpa [equiv_equivalence.eqvGen_iff] using Quot.eqvGen_exact h, sound⟩

theorem exists_mk (f : Class M N) : ∃ W, mk W = f := Quot.exists_rep f

/-- Gluing of classes. -/
def comp (f : Class M N) (g : Class N P) : Class M P :=
  Quot.liftOn₂ f g (fun W W' => mk (W.comp W'))
    (fun W _ _ h => sound (comp_congr (equiv_equivalence.refl W) h))
    fun _ _ W' h => sound (comp_congr h (equiv_equivalence.refl W'))

/-- Disjoint union of classes. -/
def sum (f : Class M N) (g : Class M' N') : Class (M.sum M') (N.sum N') :=
  Quot.liftOn₂ f g (fun W W' => mk (W.sum W'))
    (fun W _ _ h => sound (sum_congr (equiv_equivalence.refl W) h))
    fun _ _ W' h => sound (sum_congr h (equiv_equivalence.refl W'))

end Bord.Class

open Bord

/-- The category of stratified bordisms of dimension `n + 1`: its objects are the closed
stratified manifolds of dimension `n`, a morphism is a class of bordisms under stratified
isomorphisms compatible with the boundary parametrisations, composition glues representatives
along the collars of their common end, and the identity is the class of the cylinder. With
`OrientedStratified.stratifiedSymmetricCategory` it is symmetric monoidal.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7

Convention: the source's n is n + 1. -/
instance stratifiedCategory : Category (Closed.{0} n) where
  Hom M N := Bord.Class M N
  id M := Class.mk (cylinder M)
  comp f g := Class.comp f g
  id_comp := by
    rintro M N f
    obtain ⟨W, rfl⟩ := Class.exists_mk f
    exact Class.sound (cylinder_comp W)
  comp_id := by
    rintro M N f
    obtain ⟨W, rfl⟩ := Class.exists_mk f
    exact Class.sound (comp_cylinder W)
  assoc := by
    rintro M N P Q f g h
    obtain ⟨W₁, rfl⟩ := Class.exists_mk f
    obtain ⟨W₂, rfl⟩ := Class.exists_mk g
    obtain ⟨W₃, rfl⟩ := Class.exists_mk h
    exact Class.sound (comp_assoc W₁ W₂ W₃)

/-- The morphism given by an isomorphism: the class of its cylinder. -/
def homeoHom {M N : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e) : M ⟶ N :=
  Class.mk (ofHomeo e he)

theorem homeoHom_comp {M N P : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e)
    (e' : N.carrier ≃ₜ P.carrier) (he' : Closed.IsIso e') :
    homeoHom e he ≫ homeoHom e' he' = homeoHom (e.trans e') (he.trans he') :=
  Class.sound (ofHomeo_trans e he e' he')

theorem homeoHom_eq {M N : Closed.{0} n} {e e' : M.carrier ≃ₜ N.carrier} {he : Closed.IsIso e}
    {he' : Closed.IsIso e'} (h : ∀ x, e x = e' x) : homeoHom e he = homeoHom e' he' :=
  Class.sound (mapOut_ext _ he he' (Homeomorph.ext h))

theorem homeoHom_eq_id {M : Closed.{0} n} {e : M.carrier ≃ₜ M.carrier} {he : Closed.IsIso e}
    (h : ∀ x, e x = x) : homeoHom e he = 𝟙 M :=
  Class.sound (equiv_equivalence.trans
    (mapOut_ext _ he (Closed.isIso_refl M) (Homeomorph.ext h)) (mapOut_refl _))

/-- The isomorphism in the category given by an isomorphism of manifolds. -/
def homeoIso {M N : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e) : M ≅ N where
  hom := homeoHom e he
  inv := homeoHom e.symm he.symm
  hom_inv_id := by rw [homeoHom_comp]; exact homeoHom_eq_id e.symm_apply_apply
  inv_hom_id := by rw [homeoHom_comp]; exact homeoHom_eq_id e.apply_symm_apply

theorem mk_comp_homeoHom {M N N' : Closed.{0} n} (W : Bord M N) (e : N.carrier ≃ₜ N'.carrier)
    (he : Closed.IsIso e) :
    (Class.mk W : M ⟶ N) ≫ homeoHom e he = Class.mk (W.mapOut e he) :=
  Class.sound (comp_ofHomeo W e he)

theorem homeoHom_comp_mk {M N P : Closed.{0} n} (W : Bord N P) (e : M.carrier ≃ₜ N.carrier)
    (he : Closed.IsIso e) :
    homeoHom e he ≫ (Class.mk W : N ⟶ P) = Class.mk (W.mapIn e he) :=
  Class.sound (ofHomeo_comp W e he)

/-- The rebracketing of a disjoint union of three objects. -/
def assocHomeo (M N P : Closed.{0} n) : ((M.sum N).sum P).carrier ≃ₜ (M.sum (N.sum P)).carrier :=
  Homeomorph.sumAssoc M.carrier N.carrier P.carrier

/-- The exchange of the two parts of a disjoint union. -/
def commHomeo (M N : Closed.{0} n) : (M.sum N).carrier ≃ₜ (N.sum M).carrier :=
  Homeomorph.sumComm M.carrier N.carrier

/-- The removal of an empty first part. -/
def leftHomeo (M : Closed.{0} n) : ((Closed.empty n).sum M).carrier ≃ₜ M.carrier :=
  Homeomorph.emptySum M.carrier (Closed.empty n).carrier

/-- The removal of an empty second part. -/
def rightHomeo (M : Closed.{0} n) : (M.sum (Closed.empty n)).carrier ≃ₜ M.carrier :=
  Homeomorph.sumEmpty M.carrier (Closed.empty n).carrier

/-- Two isomorphisms side by side. -/
def sumHomeo {M N M' N' : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier)
    (e' : M'.carrier ≃ₜ N'.carrier) : (M.sum M').carrier ≃ₜ (N.sum N').carrier :=
  e.sumCongr e'

instance stratifiedMonoidalStruct : MonoidalCategoryStruct (Closed.{0} n) where
  tensorObj M N := M.sum N
  whiskerLeft M _ _ f := Class.sum (𝟙 M) f
  whiskerRight f N := Class.sum f (𝟙 N)
  tensorHom f g := Class.sum f g
  tensorUnit := Closed.empty n
  associator M N P := homeoIso (assocHomeo M N P) (Closed.isIso_sumAssoc M N P)
  leftUnitor M := homeoIso (leftHomeo M) (Closed.isIso_emptySum M)
  rightUnitor M := homeoIso (rightHomeo M) (Closed.isIso_sumEmpty M)

theorem sum_homeoHom {M N M' N' : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier) (he : Closed.IsIso e)
    (e' : M'.carrier ≃ₜ N'.carrier) (he' : Closed.IsIso e') :
    homeoHom e he ⊗ₘ homeoHom e' he' =
      (homeoHom (sumHomeo e e') (he.sumCongr he') : M.sum M' ⟶ N.sum N') :=
  Class.sound (sum_ofHomeo e he e' he')

theorem id_eq_homeoHom (M : Closed.{0} n) :
    𝟙 M = homeoHom _ (Closed.isIso_refl M) :=
  (homeoHom_eq_id fun _ => rfl).symm

/-- Disjoint union and the empty manifold, with the cylinders of the evident isomorphisms as
coherence morphisms, form a monoidal structure on stratified bordisms. -/
instance stratifiedMonoidalCategory : MonoidalCategory (Closed.{0} n) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun M N => Class.sound (sum_cylinder M N))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := by
      intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂
      obtain ⟨A, rfl⟩ := Class.exists_mk f₁
      obtain ⟨B, rfl⟩ := Class.exists_mk f₂
      obtain ⟨C, rfl⟩ := Class.exists_mk g₁
      obtain ⟨D, rfl⟩ := Class.exists_mk g₂
      exact Class.sound (sum_comp A C B D))
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      obtain ⟨A, rfl⟩ := Class.exists_mk f₁
      obtain ⟨B, rfl⟩ := Class.exists_mk f₂
      obtain ⟨C, rfl⟩ := Class.exists_mk f₃
      exact ((mk_comp_homeoHom ((A.sum B).sum C) _ _).trans (Class.sound (sum_assoc A B C))).trans
        (homeoHom_comp_mk (A.sum (B.sum C)) _ _).symm)
    (leftUnitor_naturality := by
      intro X Y f
      obtain ⟨A, rfl⟩ := Class.exists_mk f
      exact ((mk_comp_homeoHom ((cylinder (Closed.empty n)).sum A) _ _).trans
        (Class.sound (empty_sum A))).trans (homeoHom_comp_mk A _ _).symm)
    (rightUnitor_naturality := by
      intro X Y f
      obtain ⟨A, rfl⟩ := Class.exists_mk f
      exact ((mk_comp_homeoHom (A.sum (cylinder (Closed.empty n))) _ _).trans
        (Class.sound (sum_empty A))).trans (homeoHom_comp_mk A _ _).symm)
    (pentagon := by
      intro W X Y Z
      show (homeoHom _ _ ⊗ₘ 𝟙 Z) ≫ homeoHom _ _ ≫ (𝟙 W ⊗ₘ homeoHom _ _) =
        homeoHom _ _ ≫ homeoHom _ _
      rw [id_eq_homeoHom W, id_eq_homeoHom Z]
      erw [sum_homeoHom, sum_homeoHom]
      erw [homeoHom_comp, homeoHom_comp, homeoHom_comp]
      exact homeoHom_eq fun p => by rcases p with ((x | x) | x) | x <;> rfl)
    (triangle := by
      intro X Y
      show homeoHom _ _ ≫ (𝟙 X ⊗ₘ homeoHom _ _) = homeoHom _ _ ⊗ₘ 𝟙 Y
      rw [id_eq_homeoHom X, id_eq_homeoHom Y]
      erw [sum_homeoHom, sum_homeoHom]
      erw [homeoHom_comp]
      exact homeoHom_eq fun p => by rcases p with (x | x) | x <;> first | rfl | exact (show PEmpty from x).elim)

/-- The category of stratified bordisms is symmetric monoidal under disjoint union.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9

Convention: the source's n is n + 1; the structure is carried by the category of closed stratified manifolds of dimension n and classes of bordisms, with the empty manifold as unit. -/
instance stratifiedSymmetricCategory : SymmetricCategory (Closed.{0} n) where
  braiding M N := homeoIso (commHomeo M N) (Closed.isIso_sumComm M N)
  braiding_naturality_left := by
    intro M N f P
    obtain ⟨A, rfl⟩ := Class.exists_mk f
    exact ((mk_comp_homeoHom (A.sum (cylinder P)) _ _).trans
      (Class.sound (sum_comm A (cylinder P)))).trans (homeoHom_comp_mk ((cylinder P).sum A) _ _).symm
  braiding_naturality_right := by
    intro M N P f
    obtain ⟨A, rfl⟩ := Class.exists_mk f
    exact ((mk_comp_homeoHom ((cylinder M).sum A) _ _).trans
      (Class.sound (sum_comm (cylinder M) A))).trans (homeoHom_comp_mk (A.sum (cylinder M)) _ _).symm
  hexagon_forward := by
    intro X Y Z
    show homeoHom _ _ ≫ homeoHom _ _ ≫ homeoHom _ _ =
      (homeoHom _ _ ⊗ₘ 𝟙 Z) ≫ homeoHom _ _ ≫ (𝟙 Y ⊗ₘ homeoHom _ _)
    rw [id_eq_homeoHom Y, id_eq_homeoHom Z]
    erw [sum_homeoHom, sum_homeoHom]
    erw [homeoHom_comp, homeoHom_comp, homeoHom_comp, homeoHom_comp]
    exact homeoHom_eq fun p => by rcases p with (x | x) | x <;> rfl
  hexagon_reverse := by
    intro X Y Z
    show homeoHom _ _ ≫ homeoHom _ _ ≫ homeoHom _ _ =
      (𝟙 X ⊗ₘ homeoHom _ _) ≫ homeoHom _ _ ≫ (homeoHom _ _ ⊗ₘ 𝟙 Y)
    rw [id_eq_homeoHom X, id_eq_homeoHom Y]
    erw [sum_homeoHom, sum_homeoHom]
    erw [homeoHom_comp, homeoHom_comp, homeoHom_comp, homeoHom_comp]
    exact homeoHom_eq fun p => by rcases p with x | (x | x) <;> rfl
  symmetry := by
    intro X Y
    show homeoHom _ _ ≫ homeoHom _ _ = 𝟙 _
    erw [homeoHom_comp]
    exact homeoHom_eq_id fun p => by rcases p with x | x <;> rfl

end OrientedStratified

end
