import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Operations
import Mathlib.Algebra.Group.Prod

/-!
# Families over a product

The tensor product of two families is a family over the product of the index monoids, and a
commutative family over a product is the tensor product of its two restrictions.

* `CategoryTheory.MulFamily.prod`: the product family, commutative when the factors are
  (`IsComm.prod`).
* `CategoryTheory.MulFamily.interchange`: exchanging the middle factors of four members.
* `CategoryTheory.MulFamily.IsComm.splitEquiv`: a commutative family over a product splits, so
  isomorphisms on the factors combine (`IsComm.exists_equiv_prod`).
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace CategoryTheory.MulFamily

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] {A : Type w} {B : Type w'} [AddMonoid A] [AddMonoid B]

/-- The exchange of the middle factors, as an isomorphism. -/
def tensorμIso (W X Y Z : C) : (W ⊗ X) ⊗ Y ⊗ Z ≅ (W ⊗ Y) ⊗ X ⊗ Z where
  hom := tensorμ W X Y Z
  inv := tensorδ W X Y Z

omit [BraidedCategory C] in
theorem eqToHom_tensor_obj (F : MulFamily A C) (G : MulFamily B C) {p q : A × B} (h : p = q) :
    eqToHom (congrArg (fun x : A × B => F.obj x.1 ⊗ G.obj x.2) h) =
      eqToHom (congrArg (fun x : A × B => F.obj x.1) h) ⊗ₘ
        eqToHom (congrArg (fun x : A × B => G.obj x.2) h) := by
  subst h; simp

/-- The product of two families. -/
@[simps obj]
def prod (F : MulFamily A C) (G : MulFamily B C) : MulFamily (A × B) C where
  obj p := F.obj p.1 ⊗ G.obj p.2
  unitIso := (λ_ (𝟙_ C)).symm ≪≫ MonoidalCategory.tensorIso F.unitIso G.unitIso
  mulIso p q := tensorμIso _ _ _ _ ≪≫
    MonoidalCategory.tensorIso (F.mulIso p.1 q.1) (G.mulIso p.2 q.2)
  assoc p q r := by
    simp only [tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [eqToHom_tensor_obj F G (add_assoc p q r), tensorμ_natural_left_assoc,
      tensorμ_natural_right_assoc, ← tensor_associativity_assoc]
    simp only [tensorHom_comp_tensorHom]
    congr 3
    · exact F.assoc p.1 q.1 r.1
    · exact G.assoc p.2 q.2 r.2
  left_unit p := by
    simp only [tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom, comp_whiskerRight,
      Iso.symm_hom, Category.assoc]
    rw [eqToHom_tensor_obj F G (zero_add p), tensorμ_natural_left_assoc]
    simp only [tensorHom_comp_tensorHom]
    rw [tensor_left_unitality (F.obj p.1) (G.obj p.2)]
    congr 3
    · exact F.left_unit p.1
    · exact G.left_unit p.2
  right_unit p := by
    simp only [tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      MonoidalCategory.whiskerLeft_comp, Iso.symm_hom, Category.assoc]
    rw [eqToHom_tensor_obj F G (add_zero p), tensorμ_natural_right_assoc]
    simp only [tensorHom_comp_tensorHom]
    rw [tensor_right_unitality (F.obj p.1) (G.obj p.2)]
    congr 3
    · exact F.right_unit p.1
    · exact G.right_unit p.2

/-- Isomorphisms of families multiply. -/
def Equiv.prod {F F' : MulFamily A C} {G G' : MulFamily B C} (e : F.Equiv F') (f : G.Equiv G') :
    (F.prod G).Equiv (F'.prod G') where
  app p := MonoidalCategory.tensorIso (e.app p.1) (f.app p.2)
  unit := by simp [MulFamily.prod, tensorHom_comp_tensorHom, e.unit, f.unit]
  mul p q := by
    simp only [MulFamily.prod, tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      Category.assoc, tensorHom_comp_tensorHom]
    rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom]
    congr 2
    · exact e.mul p.1 q.1
    · exact f.mul p.2 q.2

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- The braiding of two tensor products is computed factorwise after exchanging the middle. -/
theorem braiding_comp_tensorμ (W X Y Z : C) :
    (β_ (W ⊗ X) (Y ⊗ Z)).hom ≫ tensorμ Y Z W X =
      tensorμ W X Y Z ≫ ((β_ W Y).hom ⊗ₘ (β_ X Z).hom) := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Z W, tensorHom_def]

variable {A : Type w} {B : Type w'} [AddCommMonoid A] [AddCommMonoid B]

/-- The product of commutative families is commutative. -/
theorem IsComm.prod {F : MulFamily A C} {G : MulFamily B C} (hF : F.IsComm) (hG : G.IsComm) :
    (F.prod G).IsComm := fun p q => by
  simp only [MulFamily.prod, tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
    Category.assoc]
  rw [eqToHom_tensor_obj F G (add_comm q p), reassoc_of% braiding_comp_tensorμ]
  simp only [tensorHom_comp_tensorHom]
  congr 2
  · exact hF p.1 q.1
  · exact hG p.2 q.2

/-- In a commutative family the middle two of four factors may be exchanged. -/
theorem interchange {F : MulFamily A C} (hF : F.IsComm) (w x y z : A) {p q r t s : A}
    (hp : w + x = p) (hq : y + z = q) (hr : w + y = r) (ht : x + z = t) (hs : p + q = s)
    (hs' : r + t = s) :
    ((F.mulTo w x hp).hom ⊗ₘ (F.mulTo y z hq).hom) ≫ (F.mulTo p q hs).hom =
      tensorμ _ _ _ _ ≫ ((F.mulTo w y hr).hom ⊗ₘ (F.mulTo x z ht).hom) ≫
        (F.mulTo r t hs').hom := by
  subst hp hq hr ht hs
  let _ := hF.braided
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ F.functor ⟨Multiplicative.ofAdd w⟩
    ⟨Multiplicative.ofAdd x⟩ ⟨Multiplicative.ofAdd y⟩ ⟨Multiplicative.ofAdd z⟩
  rw [show F.functor.map _ = _ from congrArg F.functor.map (Subsingleton.elim _
    (eqToHom (Discrete.ext (show Multiplicative.ofAdd (w + x + (y + z)) =
      Multiplicative.ofAdd (w + y + (x + z)) from by rw [add_add_add_comm])))), eqToHom_map] at h
  simp only [mulTo, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  change tensorμ _ _ _ _ ≫ ((F.mulIso w y).hom ⊗ₘ (F.mulIso x z).hom) ≫
      (F.mulIso (w + y) (x + z)).hom =
    ((F.mulIso w x).hom ⊗ₘ (F.mulIso y z).hom) ≫ (F.mulIso (w + x) (y + z)).hom ≫ _ at h
  rw [reassoc_of% h]
  erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Symmetric

section Split

variable [SymmetricCategory C] {A : Type w} {B : Type w} [AddCommMonoid A] [AddCommMonoid B]

/-- A commutative family over a product is the product of its restrictions to the factors. -/
def IsComm.splitEquiv {F : MulFamily (A × B) C} (hF : F.IsComm) :
    ((F.comap (AddMonoidHom.inl A B)).prod (F.comap (AddMonoidHom.inr A B))).Equiv F where
  app p := F.mulTo (p.1, 0) (0, p.2) (by simp)
  unit := by
    have h := F.unit_mulTo 0 (zero_add 0)
    simp only [MulFamily.prod, MulFamily.comap, Iso.trans_hom, Iso.symm_hom,
      MonoidalCategory.tensorIso_hom, eqToIso.hom, Category.assoc]
    erw [Category.comp_id, tensorHom_def', Category.assoc, h, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  mul p q := by
    simp only [MulFamily.prod, tensorμIso, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      Category.assoc]
    rw [← mulTo_rfl F]
    refine Eq.trans ?_ (F.interchange hF (p.1, 0) (0, p.2) (q.1, 0) (0, q.2) (p := p) (q := q)
      (r := ((p + q).1, 0)) (t := (0, (p + q).2)) (by simp) (by simp) (by simp) (by simp) rfl
      (Prod.ext (by simp) (by simp))).symm
    rfl

omit [SymmetricCategory C] in
/-- Combining with the unit in the second factor changes nothing. -/
theorem mulTo_inv_tensorHom_unit_right {D : Type*} [AddMonoid D] {F G : MulFamily D C} (p : D)
    (x : F.obj p ⟶ G.obj p) (y : F.obj 0 ⟶ G.obj 0) (hy : F.unitIso.hom ≫ y = G.unitIso.hom) :
    ((F.mulTo p 0 (add_zero p)).inv ≫ (x ⊗ₘ y)) ≫ (G.mulTo p 0 (add_zero p)).hom = x := by
  rw [Category.assoc, Iso.inv_comp_eq, ← cancel_epi (F.obj p ◁ F.unitIso.hom), ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, hy, Category.id_comp, tensorHom_def, Category.assoc,
    G.mulTo_unit, rightUnitor_naturality, id_tensorHom, reassoc_of% F.mulTo_unit p (add_zero p)]

omit [SymmetricCategory C] in
/-- Combining with the unit in the first factor changes nothing. -/
theorem mulTo_inv_tensorHom_unit_left {D : Type*} [AddMonoid D] {F G : MulFamily D C} (p : D)
    (x : F.obj 0 ⟶ G.obj 0) (y : F.obj p ⟶ G.obj p) (hx : F.unitIso.hom ≫ x = G.unitIso.hom) :
    ((F.mulTo 0 p (zero_add p)).inv ≫ (x ⊗ₘ y)) ≫ (G.mulTo 0 p (zero_add p)).hom = y := by
  rw [Category.assoc, Iso.inv_comp_eq, ← cancel_epi (F.unitIso.hom ▷ F.obj p), ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, hx, Category.id_comp, tensorHom_def', Category.assoc,
    G.unit_mulTo, leftUnitor_naturality, tensorHom_id, reassoc_of% F.unit_mulTo p (zero_add p)]

/-- Isomorphisms on the two factors combine to an isomorphism on the product restricting to
them. -/
theorem IsComm.exists_equiv_prod {F G : MulFamily (A × B) C} (hF : F.IsComm) (hG : G.IsComm)
    (e₁ : (F.comap (AddMonoidHom.inl A B)).Equiv (G.comap (AddMonoidHom.inl A B)))
    (e₂ : (F.comap (AddMonoidHom.inr A B)).Equiv (G.comap (AddMonoidHom.inr A B))) :
    ∃ e : F.Equiv G, (∀ a, e.app (a, 0) = e₁.app a) ∧ ∀ b, e.app (0, b) = e₂.app b := by
  refine ⟨(hF.splitEquiv.symm.trans (e₁.prod e₂)).trans hG.splitEquiv, fun a => ?_, fun b => ?_⟩
  · have h := e₂.unit
    simp only [MulFamily.comap, Iso.trans_hom, eqToIso.hom] at h
    erw [Category.comp_id, Category.comp_id] at h
    exact Iso.ext (mulTo_inv_tensorHom_unit_right (F := F) (G := G) (a, 0) (e₁.app a).hom
      (e₂.app 0).hom h)
  · have h := e₁.unit
    simp only [MulFamily.comap, Iso.trans_hom, eqToIso.hom] at h
    erw [Category.comp_id, Category.comp_id] at h
    exact Iso.ext (mulTo_inv_tensorHom_unit_left (F := F) (G := G) (0, b) (e₁.app 0).hom
      (e₂.app b).hom h)

end Split

end CategoryTheory.MulFamily
