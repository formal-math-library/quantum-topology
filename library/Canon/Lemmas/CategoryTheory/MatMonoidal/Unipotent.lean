import Canon.Lemmas.CategoryTheory.MatMonoidal.ListTensor
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.StringNet.ListMap
import Canon.Lemmas.Autonomous.LetterMap

/-!
# Elementary unipotent automorphisms of a family, and tensor products of lists of matrices

Let `C` be a monoidal preadditive category with duals and `U` a finite family of objects of `C`,
an object of the additive envelope `Mat_ C`.

* `Mat_.rightAdjointMate_apply`: the entries of the dual of a matrix are the duals of the entries
  of its transpose.
* `Mat_.unipotent U hxy g`: for two distinct members `x`, `y` of `U` and a morphism `g` from the
  object of `x` to the object of `y`, the automorphism of `U` with the identities on the diagonal
  and the one further entry `g` at `(x, y)`; its inverse has the entry `-g`.
* `Mat_.listMap_cons_apply`, `Mat_.listMap_apply_self`, `Mat_.listMap_apply_join_heq`: the
  entries of a tensor product of a list of matrices; between two members that differ in one
  letter, when the diagonal entries of the matrices are identities, the entry is the entry at
  that letter between the passive letters.
-/

universe v u w

open CategoryTheory MonoidalCategory Autonomous
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-! ### Duals of matrices -/

section Mate

variable [RightRigidCategory C]

/-- The entries of the dual of a matrix are the duals of the entries of its transpose. -/
theorem rightAdjointMate_apply {M N : Mat_ C} (a : M ⟶ N) (j : N.ι) (i : M.ι) :
    (aᘁ : (Nᘁ : Mat_ C) ⟶ (Mᘁ : Mat_ C)) j i = (a i j)ᘁ := by
  obtain ⟨g, hg⟩ : ∃ g : dual N ⟶ dual M, ∀ j i, g j i = (a i j)ᘁ :=
    ⟨fun j i => (a i j)ᘁ, fun _ _ => rfl⟩
  have key : g = aᘁ := by
    refine eq_rightAdjointMate_of_whiskerRight_comp_evaluation a g ?_
    ext ⟨j, i⟩ ⟨⟩
    have e₁ : (g ▷ M ≫ ε_ M (Mᘁ)) (j, i) PUnit.unit =
        (a i j)ᘁ ▷ M.X i ≫ ε_ (M.X i) (M.X i)ᘁ := by
      refine (comp_apply_eq_of_forall_ne (N := tensorObj (dual M) M) _ _ _ _ (i, i) ?_).trans
        (congrArg₂ (· ≫ ·) ((whiskerRight_apply_self g M j i i).trans
          (congrArg (· ▷ M.X i) (hg j i))) (evaluation_apply_self M i))
      rintro ⟨p₁, p₂⟩ hp
      by_cases h : i = p₂
      · have h' : p₁ ≠ p₂ := fun e => hp (Prod.ext (e.trans h.symm) h.symm)
        exact (congrArg (_ ≫ ·) (evaluation_apply_of_ne M h')).trans Limits.comp_zero
      · exact (congrArg (· ≫ _) (whiskerRight_apply_of_ne g M j p₁ h)).trans Limits.zero_comp
    have e₂ : ((Nᘁ : Mat_ C) ◁ a ≫ ε_ N (Nᘁ)) (j, i) PUnit.unit =
        (N.X j)ᘁ ◁ a i j ≫ ε_ (N.X j) (N.X j)ᘁ := by
      refine (comp_apply_eq_of_forall_ne (N := tensorObj (dual N) N) _ _ _ _ (j, j) ?_).trans
        (congrArg₂ (· ≫ ·) (whiskerLeft_apply_self (dual N) a j i j) (evaluation_apply_self N j))
      rintro ⟨p₁, p₂⟩ hp
      by_cases h : j = p₁
      · have h' : p₁ ≠ p₂ := fun e => hp (Prod.ext h.symm (e.symm.trans h.symm))
        exact (congrArg (_ ≫ ·) (evaluation_apply_of_ne N h')).trans Limits.comp_zero
      · exact (congrArg (· ≫ _) (whiskerLeft_apply_of_ne (dual N) a h i p₂)).trans
          Limits.zero_comp
    exact e₁.trans ((rightAdjointMate_comp_evaluation (a i j)).trans e₂.symm)
  rw [← key, hg]

end Mate

/-! ### Elementary unipotent automorphisms -/

section Unipotent

omit [MonoidalCategory C] [MonoidalPreadditive C]

variable (U : Mat_ C) {x y : U.ι}

open Classical in
/-- The matrix on a family with the single entry `g` at `(x, y)`. -/
noncomputable def elementary (g : U.X x ⟶ U.X y) : U ⟶ U := fun i j =>
  if h : i = x ∧ j = y then eqToHom (congrArg U.X h.1) ≫ g ≫ eqToHom (congrArg U.X h.2.symm)
  else 0

/-- The entry of an elementary matrix at its position. -/
theorem elementary_apply_self (g : U.X x ⟶ U.X y) : elementary U g x y = g := by
  unfold elementary
  rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The entries of an elementary matrix away from its position vanish. -/
theorem elementary_apply_of_ne (g : U.X x ⟶ U.X y) {i j : U.ι} (h : ¬(i = x ∧ j = y)) :
    elementary U g i j = 0 := by
  unfold elementary
  rw [dif_neg h]

/-- An elementary matrix off the diagonal squares to zero. -/
theorem elementary_comp_elementary (hxy : x ≠ y) (g : U.X x ⟶ U.X y) :
    elementary U g ≫ elementary U g = 0 := by
  ext i k
  rw [comp_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h₁ : i = x ∧ j = y
  · have h₂ : ¬(j = x ∧ k = y) := fun h => hxy (h.1.symm.trans h₁.2)
    rw [elementary_apply_of_ne U g h₂, Limits.comp_zero]
  · rw [elementary_apply_of_ne U g h₁, Limits.zero_comp]

/-- The elementary unipotent automorphism of a family for two distinct members `x`, `y` and a
morphism `g` from the object of `x` to the object of `y`: the identity with the further entry
`g` at `(x, y)`. -/
noncomputable def unipotent (hxy : x ≠ y) (g : U.X x ⟶ U.X y) : U ≅ U where
  hom := 𝟙 U + elementary U g
  inv := 𝟙 U - elementary U g
  hom_inv_id := by
    rw [Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, elementary_comp_elementary U hxy g]
    abel
  inv_hom_id := by
    rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, Category.id_comp,
      Category.id_comp, Category.comp_id, elementary_comp_elementary U hxy g]
    abel

variable (hxy : x ≠ y) (g : U.X x ⟶ U.X y)

/-- The diagonal entries of an elementary unipotent automorphism are identities. -/
theorem unipotent_hom_apply_self (c : U.ι) : (unipotent U hxy g).hom c c = 𝟙 (U.X c) := by
  change (𝟙 U : U ⟶ U) c c + elementary U g c c = _
  rw [id_apply_self, elementary_apply_of_ne U g fun h => hxy (h.1.symm.trans h.2), add_zero]

/-- The entry of an elementary unipotent automorphism at its position. -/
theorem unipotent_hom_apply : (unipotent U hxy g).hom x y = g := by
  change (𝟙 U : U ⟶ U) x y + elementary U g x y = _
  rw [id_apply_of_ne U x y hxy, elementary_apply_self, zero_add]

/-- The entries of an elementary unipotent automorphism off the diagonal and away from its
position vanish. -/
theorem unipotent_hom_apply_of_ne {i j : U.ι} (h : i ≠ j) (h' : ¬(i = x ∧ j = y)) :
    (unipotent U hxy g).hom i j = 0 := by
  change (𝟙 U : U ⟶ U) i j + elementary U g i j = _
  rw [id_apply_of_ne U i j h, elementary_apply_of_ne U g h', add_zero]

/-- The diagonal entries of the inverse of an elementary unipotent automorphism are
identities. -/
theorem unipotent_inv_apply_self (c : U.ι) : (unipotent U hxy g).inv c c = 𝟙 (U.X c) := by
  change (𝟙 U : U ⟶ U) c c - elementary U g c c = _
  rw [id_apply_self, elementary_apply_of_ne U g fun h => hxy (h.1.symm.trans h.2), sub_zero]

/-- The entries of the inverse of an elementary unipotent automorphism off the diagonal and away
from its position vanish. -/
theorem unipotent_inv_apply_of_ne {i j : U.ι} (h : i ≠ j) (h' : ¬(i = x ∧ j = y)) :
    (unipotent U hxy g).inv i j = 0 := by
  change (𝟙 U : U ⟶ U) i j - elementary U g i j = _
  rw [id_apply_of_ne U i j h, elementary_apply_of_ne U g h', sub_zero]

end Unipotent

/-! ### Tensor products of lists of matrices -/

section ListMap

variable {L : Type w} (o : L → Mat_ C) (E : ∀ z, o z ⟶ o z)

/-- The entries of the tensor product of a list of matrices with a first matrix. -/
theorem listMap_cons_apply (z : L) (w : List L) (a b : (o z).ι) (j k : (listObj o w).ι) :
    listMap E (z :: w) (a, j) (b, k) = E z a b ⊗ₘ listMap E w j k := rfl

/-- The diagonal entries of a tensor product of matrices with identities on the diagonal are
identities. -/
theorem listMap_apply_self (hE : ∀ z c, E z c c = 𝟙 ((o z).X c)) (w : List L)
    (k : (listObj o w).ι) : listMap E w k k = 𝟙 ((listObj o w).X k) := by
  induction w with
  | nil => exact id_apply_self (unitSingle : Mat_ C) k
  | cons z w ih =>
    obtain ⟨a, k⟩ := k
    rw [listMap_cons_apply, hE, ih]
    exact MonoidalCategory.id_tensorHom_id _ _

/-- A nonzero entry of the tensor product of a list of matrices with a first matrix lies over
nonzero entries of the first matrix and of the tensor product of the others. -/
theorem listMap_cons_apply_ne_zero (z : L) (w : List L) {a b : (o z).ι}
    {j k : (listObj o w).ι} (h : listMap E (z :: w) (a, j) (b, k) ≠ 0) :
    E z a b ≠ 0 ∧ listMap E w j k ≠ 0 := by
  rw [listMap_cons_apply] at h
  exact ⟨fun e => h (by rw [e, MonoidalPreadditive.zero_tensor]),
    fun e => h (by rw [e, MonoidalPreadditive.tensor_zero])⟩

/-- The entry of a tensor product of matrices with identities on the diagonal, between two
members that differ in one letter, is the entry of the matrix of that letter between the passive
letters. -/
theorem listMap_apply_join_heq (hE : ∀ z c, E z c c = 𝟙 ((o z).X c)) (a : List L) (z : L)
    (r : List L) (p : (listObj o a).ι) (s t : (o z).ι) (q : (listObj o r).ι) :
    HEq (listMap E (a ++ z :: r) (join o a (z :: r) (p, (s, q))) (join o a (z :: r) (p, (t, q))))
      (letterMap (letterObj o) (lab o a p) (x := ⟨z, s⟩) (y := ⟨z, t⟩) (E z s t)
        (lab o r q)) := by
  induction a with
  | nil =>
    have e : listMap E (z :: r) (s, q) (t, q) = E z s t ▷ (listObj o r).X q := by
      rw [listMap_cons_apply, listMap_apply_self o E hE]
      exact MonoidalCategory.tensorHom_id _ _
    change HEq (listMap E (z :: r) (s, q) (t, q)) _
    rw [e]
    exact whiskerRight_heq rfl rfl (listObj_X o r q) HEq.rfl
  | cons c a ih =>
    obtain ⟨p₀, p⟩ := p
    have e : listMap E (c :: (a ++ z :: r)) (p₀, join o a (z :: r) (p, (s, q)))
        (p₀, join o a (z :: r) (p, (t, q))) =
        (o c).X p₀ ◁ listMap E (a ++ z :: r) (join o a (z :: r) (p, (s, q)))
          (join o a (z :: r) (p, (t, q))) := by
      rw [listMap_cons_apply, hE]
      exact MonoidalCategory.id_tensorHom _ _
    change HEq (listMap E (c :: (a ++ z :: r)) (p₀, join o a (z :: r) (p, (s, q)))
      (p₀, join o a (z :: r) (p, (t, q)))) _
    rw [e]
    exact whiskerLeft_heq rfl ((listObj_X_join o a (z :: r) (p, (s, q))).trans rfl)
      ((listObj_X_join o a (z :: r) (p, (t, q))).trans rfl) (ih p)

end ListMap

end CategoryTheory.Mat_
