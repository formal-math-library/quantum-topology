/-
Copies of the 2-category of finite-dimensional vector spaces: presemisimplicity, components,
squared norms and dimension.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PresemisimpleVect
import Canon.Lemmas.Bicategory.Presemisimple.VecCopiesLinear
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopiesAdditive

/-!
# Copies of the 2-category of vector spaces: a presemisimple 2-category with several components

For the bicategory `VecCopies k r` of copies of the one-object 2-category of finite-dimensional
vector spaces over a field `k`, glued along an equivalence relation `r` on a type `I`:

* `CategoryTheory.VecCopies.isPresemisimple`: it is a presemisimple 2-category;
* `CategoryTheory.VecCopies.isFinitePresemisimple_iff`: it is finite exactly when `r` has finitely
  many classes;
* `CategoryTheory.VecCopies.sameComponent_iff`, `CategoryTheory.VecCopies.simpleComponentsEquiv`:
  two objects lie in the same component exactly when they are related, so the components are the
  classes of `r`;
* `CategoryTheory.VecCopies.squaredNorm_eq_one`: a simple 1-morphism has squared norm `1`;
* `CategoryTheory.VecCopies.homDim_eq_one`, `CategoryTheory.VecCopies.homDim_eq_zero`: the
  category of 1-morphisms between two objects has dimension `1` if they are related and `0`
  otherwise;
* `CategoryTheory.VecCopies.dim_eq`: the dimension of the bicategory is the number of classes of
  `r`, as an element of `k`.
-/

namespace CategoryTheory.VecCopies

open Bicategory Limits

variable {k : Type} [Field k] {I : Type} {r : Setoid I}

attribute [local instance] locallyLinear

/-- The bicategory `VecCopies k r` is a presemisimple 2-category. -/
theorem isPresemisimple : Bicategory.Presemisimple k (VecCopies k r) :=
  have := isLocallyAdditive (k := k) (r := r)
  Presemisimple.mk_of_isLocallySemisimple isLocallySemisimple
    (fun f => isLeftAdjoint f) (fun f => isRightAdjoint f)
    (fun i => exists_isDirectSum_of_isSimple (isSimple i)) fun _ => inferInstance

/-- The bicategory `VecCopies k r` is a finite presemisimple 2-category exactly when `r` has
finitely many classes. -/
theorem isFinitePresemisimple_iff :
    Bicategory.IsFinitePresemisimple k (VecCopies k r) ↔ Finite (Quotient r) :=
  ⟨fun h =>
    have := h.finite_equivalenceClasses
    Finite.of_equiv _ (simpleClassEquiv (k := k) (r := r)),
   fun _ =>
    { presemisimple := isPresemisimple
      isFiniteSemisimple := fun i j =>
        Linear.IsFiniteSemisimple.mk_of_finite_simpleClasses (isSemisimpleCategory_hom i j)
          ((locallyLinear r).homFinite i j).finiteDimensional_hom
          (isLocallyFiniteSemisimple.finite_simpleClasses i j)
      finite_equivalenceClasses := Finite.of_equiv _ (simpleClassEquiv (k := k) (r := r)).symm }⟩

/-- Two objects of `VecCopies k r` are joined by a non-zero 1-morphism exactly when they are
related. -/
theorem sameComponent_iff (X Y : {X : VecCopies k r // IsSimple X}) :
    SameComponent X Y ↔ r X.1.as Y.1.as :=
  exists_not_isZero_iff

/-- The components of `VecCopies k r` are the classes of `r`. -/
noncomputable def simpleComponentsEquiv : SimpleComponents (VecCopies k r) ≃ Quotient r where
  toFun := Quot.lift (fun X => Quotient.mk r X.1.as)
    fun X Y h => Quotient.sound ((sameComponent_iff X Y).1 h)
  invFun := Quotient.lift (fun a => Quot.mk _ ⟨⟨a⟩, isSimple _⟩)
    fun a b h => Quot.sound ((sameComponent_iff ⟨⟨a⟩, isSimple _⟩ ⟨⟨b⟩, isSimple _⟩).2 h)
  left_inv := by rintro ⟨X⟩; rfl
  right_inv := by rintro ⟨a⟩; rfl

section Norm

variable {i j : VecCopies k r}

/-- The line between two related objects has squared norm `1`. -/
theorem squaredNorm_line (h : r i.as j.as) : squaredNorm k (line (k := k) h) = 1 := by
  have hi : 𝟙 (𝟙 i) ≠ 0 := fun h0 => not_isZero_id i ((IsZero.iff_id_eq_zero _).2 h0)
  have hj : 𝟙 (𝟙 j) ≠ 0 := fun h0 => not_isZero_id j ((IsZero.iff_id_eq_zero _).2 h0)
  rw [squaredNorm_eq_squaredNormWith k (fun p _ _ t η => whiskerLeft_smul p t η)
    (fun t η q => smul_whiskerRight t η q)
    (adjunctionOfExactPairing (line h) (line (r.symm h)))
    (adjunctionOfExactPairing (line (r.symm h)) (line h)) (Iso.refl _)
    (fun φ => ⟨_, end_unit_eq_smul k φ⟩), squaredNormWith]
  have e₁ : (adjunctionOfExactPairing (line h) (line (r.symm h))).unit ≫
      (Iso.refl (line (k := k) h)).hom ▷ line (r.symm h) ≫
        (adjunctionOfExactPairing (line (r.symm h)) (line h)).counit = 𝟙 (𝟙 i) := by
    rw [Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
    exact (MonoidalCategory.rightUnitor
      (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))).inv_hom_id
  have e₂ : (adjunctionOfExactPairing (line (r.symm h)) (line h)).unit ≫
      line (r.symm h) ◁ (Iso.refl (line (k := k) h)).inv ≫
        (adjunctionOfExactPairing (line h) (line (r.symm h))).counit = 𝟙 (𝟙 j) := by
    rw [Iso.refl_inv, Bicategory.whiskerLeft_id, Category.id_comp]
    exact (MonoidalCategory.rightUnitor
      (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k))).inv_hom_id
  rw [e₁, e₂, endScalar_id k hi, endScalar_id k hj, mul_one]

/-- A simple 1-morphism of `VecCopies k r` has squared norm `1`. -/
theorem squaredNorm_eq_one {V : i ⟶ j} (hV : Simple V) : squaredNorm k V = 1 := by
  obtain ⟨e⟩ := nonempty_iso_line hV
  rw [squaredNorm_eq_of_iso k (fun p _ _ t η => whiskerLeft_smul p t η)
    (fun t η q => smul_whiskerRight t η q) e.symm (fun φ => ⟨_, end_unit_eq_smul k φ⟩)]
  exact squaredNorm_line _

/-- The category of 1-morphisms between two related objects has dimension `1`: its simple objects
are the lines, all isomorphic, of squared norm `1`. -/
theorem homDim_eq_one (h : r i.as j.as) : homDim k i j = 1 := by
  rw [homDim_eq_sum k (fun p _ _ t η => whiskerLeft_smul p t η)
    (fun t η q => smul_whiskerRight t η q) (ι := Unit) (fun _ => line (k := k) h)
    (fun _ => simple_line h) (fun _ _ _ => rfl)
    (fun _ hg => ⟨(), nonempty_iso_of_simple hg (simple_line h)⟩)
    (fun _ φ => ⟨_, end_unit_eq_smul k φ⟩)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  exact squaredNorm_line h

/-- The category of 1-morphisms between two unrelated objects has dimension `0`: it has no simple
object. -/
theorem homDim_eq_zero (h : ¬r i.as j.as) : homDim k i j = 0 :=
  homDim_eq_zero_of_forall_not_simple k fun g _ => h (rel_of_not_isZero (Simple.not_isZero g))

end Norm

variable (k r) in
/-- The dimension of `VecCopies k r` is the number of classes of `r`, as an element of `k` (zero
if there are infinitely many). -/
theorem dim_eq : dim (VecCopies k r) k = (Nat.card (Quotient r) : k) := by
  have h1 : ∀ x : SimpleComponents (VecCopies k r), (componentDim k x)⁻¹ = (1 : k) :=
    fun x => by rw [componentDim_eq k fun X _ => homDim_eq_one (r.refl _), inv_one]
  rw [dim, finsum_congr h1, finsum_eq_of_bijective (simpleComponentsEquiv (k := k) (r := r))
    (simpleComponentsEquiv (k := k) (r := r)).bijective (g := fun _ => (1 : k)) fun _ => rfl]
  by_cases hfin : Finite (Quotient r)
  · have := Fintype.ofFinite (Quotient r)
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
      Nat.card_eq_fintype_card]
  · rw [not_finite_iff_infinite] at hfin
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
    refine finsum_of_infinite_support ?_
    have : Function.support (fun _ : Quotient r => (1 : k)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => one_ne_zero
    rw [this]
    exact Set.infinite_univ

end CategoryTheory.VecCopies
