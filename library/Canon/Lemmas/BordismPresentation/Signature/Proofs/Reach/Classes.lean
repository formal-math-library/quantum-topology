/-
The classes of the 1-cells of a bicategory of bordisms.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.MonoidalCells
import Canon.Lemmas.Bordism.ProductLines

/-!
# Classes of the 1-cells of a bicategory of bordisms

Where the cells of a symmetric monoidal bicategory are bordisms, the bordism of a 1-cell has a
class in the category of closed oriented manifolds, read between manifolds equal to those of its
ends.  This class takes composition, identities, tensor products and the structure 1-cells to
those of that category.

* `BordismPresentation.Signature.readClass`: the class of the bordism of a 1-cell.
* `readClass_comp`, `readClass_id`, `readClass_tensorHom` and the structure 1-cells.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory MonoidalCategory BordismB
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.Signature

variable {m : ℕ}

section Products

variable {M N : ClosedOrientedManifold m} {S T : BordismB M N} {f : M.carrier → N.carrier}
  {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
  {c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ T.carrier}

/-- Two products over one map are equivalent bordisms. -/
theorem equiv_of_isProduct (h : IsProduct S f c) (h' : IsProduct T f c') : S.Equiv T := by
  refine ⟨c.symm.trans c', h.1.diffeomorph_symm.diffeomorph_trans h'.1,
    ⟨1, one_pos, fun p _ => ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · rw [h.collars_eq.1 p, h'.collars_eq.1 p]
    exact congrArg c' (c.symm_apply_apply _)
  · rintro ⟨t, y⟩ -
    obtain ⟨x, rfl⟩ := (productChart_bijective h.collars_eq.1 h.collars_eq.2).2 y
    rw [h.collars_eq.2 t x, h'.collars_eq.2 t x]
    exact congrArg c' (c.symm_apply_apply _)

/-- A product whose outgoing end is read through a diffeomorphism has the class of that
diffeomorphism, whatever equal names the ends carry. -/
theorem eqToHom_mk_eq_ofDiffeo {M' N' : ClosedOrientedManifold m} (hM : M = M') (hN : N = N')
    {α β : Type} {e : α → β} (h : IsProductOver S e)
    (d : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hd : M'.orientation.Preserves N'.orientation d) (he : e ≍ (d : M'.carrier → N'.carrier)) :
    eqToHom hM.symm ≫ (BordismB.Hom.mk S : M ⟶ N) ≫ eqToHom hN = BordismB.Hom.ofDiffeo d hd := by
  subst hM hN
  obtain ⟨g, k, hg, hk⟩ := h
  obtain rfl : g = d := eq_of_heq (hg.trans he)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Quotient.sound (equiv_of_isProduct hk (isProduct_ofDiffeoChart d hd))

/-- The class of a bordism with renamed ends. -/
theorem eqToHom_mk_eq_mk_cast {M' N' : ClosedOrientedManifold m} (hM : M = M') (hN : N = N')
    (S : BordismB M N) :
    eqToHom hM.symm ≫ (BordismB.Hom.mk S : M ⟶ N) ≫ eqToHom hN =
      BordismB.Hom.mk (cast (congrArg₂ BordismB hM hN) S) := by
  subst hM hN
  simp

end Products

section Cells

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂)

/-- The class of the bordism of the 1-cell `f`, read between `A` and `B`. -/
def readClass (_ : MonoidalCells m M obj hom hom₂) {a b : M.carrier}
    {A B : ClosedOrientedManifold m} (hA : obj a = A) (hB : obj b = B) (f : a ⟶ b) : A ⟶ B :=
  eqToHom hA.symm ≫ (BordismB.Hom.mk (hom f) : obj a ⟶ obj b) ≫ eqToHom hB

variable {a b c a' b' : M.carrier} {A B C A' B' : ClosedOrientedManifold m}
  (hA : obj a = A) (hB : obj b = B) (hC : obj c = C) (hA' : obj a' = A') (hB' : obj b' = B')

/-- A class which agrees with that of `f` up to the names of the ends is the class read there. -/
theorem readClass_eq_of_heq {f : a ⟶ b} {w : A ⟶ B}
    (h : (BordismB.Hom.mk (hom f) : obj a ⟶ obj b) ≍ w) : readClass K hA hB f = w := by
  subst hA hB
  simpa [readClass] using eq_of_heq h

/-- 1-cells with one class have equivalent bordisms. -/
theorem equiv_of_readClass_eq {f g : a ⟶ b} (h : readClass K hA hB f = readClass K hA hB g) :
    (hom f).Equiv (hom g) := by
  subst hA hB
  simp only [readClass, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact Quotient.exact h

/-- The class of a composite is the composite of the classes. -/
theorem readClass_comp (f : a ⟶ b) (g : b ⟶ c) :
    readClass K hA hC (f ≫ g) = readClass K hA hB f ≫ readClass K hB hC g := by
  subst hA hB hC
  simp only [readClass, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (BordismB.Hom.mk_comp_mk_eq_of_isGluing (K.isGluing f g)).symm

/-- The class of an identity is the identity. -/
theorem readClass_id : readClass K hA hA (𝟙 a) = 𝟙 A := by
  subst hA
  obtain ⟨k, hk⟩ := K.hom_id a
  simp only [readClass, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Quotient.sound (equiv_of_isProduct hk (isProduct_cylinderChart (obj a)))

/-- The class of a product over a diffeomorphism is the class of the diffeomorphism. -/
theorem readClass_eq_ofDiffeo {f : a ⟶ b} {α β : Type} {e : α → β}
    (h : IsProductOver (hom f) e) (d : A.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ B.carrier)
    (hd : A.orientation.Preserves B.orientation d) (he : e ≍ (d : A.carrier → B.carrier)) :
    readClass K hA hB f = BordismB.Hom.ofDiffeo d hd :=
  eqToHom_mk_eq_ofDiffeo hA hB h d hd he

/-- The manifold of a tensor product of objects with the manifolds `A` and `B`. -/
theorem obj_tensor_eq (h : MonoidalCells m M obj hom hom₂) (hA : obj a = A) (hB : obj b = B) :
    obj (M.monoidal.tensorObj a b) = A.sum B := by
  rw [h.obj_tensor, hA, hB]

/-- The class of a tensor product is the tensor product of the classes. -/
theorem readClass_tensorHom (f : a ⟶ b) (g : a' ⟶ b') :
    readClass K (obj_tensor_eq K hA hA') (obj_tensor_eq K hB hB') (M.monoidal.tensorHom f g) =
      readClass K hA hB f ⊗ₘ readClass K hA' hB' g := by
  subst hA hB hA' hB'
  simp only [readClass, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (eqToHom_mk_eq_mk_cast (K.obj_tensor a a') (K.obj_tensor b b') _).trans
    (congrArg BordismB.Hom.mk (K.hom_monoidal f g).1)

/-- The class of the associator. -/
theorem readClass_assocApp :
    readClass K (obj_tensor_eq K (obj_tensor_eq K hA hB) hC)
        (obj_tensor_eq K hA (obj_tensor_eq K hB hC)) (M.monoidal.assocApp a b c) =
      (α_ A B C).hom := by
  subst hA hB hC
  exact readClass_eq_ofDiffeo K _ _ (K.hom_assoc a b c).1 _ _ HEq.rfl

/-- The class of the inverse associator. -/
theorem readClass_assocInvApp :
    readClass K (obj_tensor_eq K hA (obj_tensor_eq K hB hC))
        (obj_tensor_eq K (obj_tensor_eq K hA hB) hC) (M.monoidal.assocInvApp a b c) =
      (α_ A B C).inv := by
  subst hA hB hC
  exact readClass_eq_ofDiffeo K _ _ (K.hom_assoc a b c).2 _ _ HEq.rfl

/-- The class of the left unitor. -/
theorem readClass_lApp :
    readClass K (obj_tensor_eq K K.obj_unit hA) hA (M.monoidal.tensorUnit.lApp a) =
      (λ_ A).hom := by
  subst hA
  exact readClass_eq_ofDiffeo K _ _ (K.hom_leftUnitor a).1 _ _ HEq.rfl

/-- The class of the inverse left unitor. -/
theorem readClass_lInvApp :
    readClass K hA (obj_tensor_eq K K.obj_unit hA) (M.monoidal.tensorUnit.leftUnitor.inv.app a) =
      (λ_ A).inv := by
  subst hA
  exact readClass_eq_ofDiffeo K _ _ (K.hom_leftUnitor a).2 _ _ HEq.rfl

/-- The class of the right unitor. -/
theorem readClass_rApp :
    readClass K (obj_tensor_eq K hA K.obj_unit) hA (M.monoidal.tensorUnit.rApp a) =
      (ρ_ A).hom := by
  subst hA
  exact readClass_eq_ofDiffeo K _ _ (K.hom_rightUnitor a).1 _ _ HEq.rfl

/-- The class of the inverse right unitor. -/
theorem readClass_rightUnitorInvApp :
    readClass K hA (obj_tensor_eq K hA K.obj_unit) (M.rightUnitorInvApp a) = (ρ_ A).inv := by
  subst hA
  exact readClass_eq_ofDiffeo K _ _ (K.hom_rightUnitor a).2 _ _ HEq.rfl

/-- The class of the braiding. -/
theorem readClass_bApp :
    readClass K (obj_tensor_eq K hA hB) (obj_tensor_eq K hB hA)
        (M.symmetric.braiding.bApp a b) = (β_ A B).hom := by
  subst hA hB
  exact readClass_eq_ofDiffeo K _ _ (K.hom_braiding a b).1 _ _ HEq.rfl

end Cells

end BordismPresentation.Signature

end
