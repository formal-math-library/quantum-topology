import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.Dimension
import Canon.Lemmas.Bicategory.GradedWords.Simple
import Canon.Lemmas.Bicategory.GradedWords.Spherical
import Canon.Lemmas.Bicategory.GradedWords.Trace

/-!
# The prefusion 2-category of words of graded finite sets

For a finite group `G` and a bicharacter `c`, the semistrict monoidal 2-category of words of
graded finite sets is a prefusion 2-category: it is linear and presemisimple, its only object
is simple and is its own dual, and its category of 1-morphisms is finite semisimple.  Over an
algebraically closed field the scalar of a 2-endomorphism of the empty word is its only entry,
so with the pivotal structure of the 2-category of words the dimension of a word is the number
of its multi-indices and the trace pairing is the trace of the product of two matrices.

## Main results

* `GradedWords.isPrefusion`: the 2-category of words is a prefusion 2-category.
* `GradedWords.endUnitEquiv_apply`: the scalar of a 2-endomorphism of the empty word.
* `GradedWords.dim_eq_card`: the dimension of a word.
* `GradedWords.simpleDim_eq_card`: the abbreviated dimension of the object.
* `GradedWords.tracePairing_apply`: the trace pairing of two morphisms of words.
* `GradedWords.eq_zero_of_tracePairing_eq_zero`: the trace pairing is nondegenerate.
-/

universe u v

open CategoryTheory Bicategory Limits SemistrictMonoidal

namespace GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

variable (c : Bichar G k)

/-- The 2-category of words of graded finite sets over a finite group, with the semistrict
monoidal structure of a bicharacter, is a prefusion 2-category. -/
theorem isPrefusion [Fintype G] : (semistrict c).IsPrefusion k where
  locallyLinear := locallyLinear_deloop G k
  isPresemisimple := isPresemisimple_deloop G k
  isFiniteSemisimpleCategory := isFiniteSemisimpleCategory_deloop G k
  finite_simple := finite_simple_deloop G k
  tensorLeft_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorLeft_map_smul := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_add := fun _ _ _ _ _ _ _ => rfl
  tensorRight_map_smul := fun _ _ _ _ _ _ _ => rfl
  exists_isRightDual := fun A => ⟨A, (Word.nil : Word G k), (Word.nil : Word G k),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  exists_isLeftDual := fun A => ⟨A, (Word.nil : Word G k), (Word.nil : Word G k),
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  isSimple_tensorUnit := isSimple_deloop _

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- The identification of the 2-endomorphisms of the identity of the unit object of the
2-category of words with the field takes the only entry of the matrix. -/
theorem endUnitEquiv_apply (φ : End (𝟙 (semistrict c).tensorUnit)) :
    h.endUnitEquiv φ = φ.toFun [] [] := by
  change (AlgEquiv.ofBijective (Algebra.ofId k _) h.bijective_algebraMap).symm φ = _
  rw [AlgEquiv.symm_apply_eq]
  change φ = algebraMap k _ (φ.toFun [] [])
  rw [Algebra.algebraMap_eq_smul_one]
  exact (eq_trace_smul_id φ).trans (by rw [trace_nil]; rfl)

/-- The scalar of the back 2-spherical trace of a 2-endomorphism of a word is the trace of its
matrix. -/
theorem endUnitEquiv_backTrace {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    h.endUnitEquiv ((pivotal c).backTrace α) = Hom.trace (l := f) α := by
  rw [endUnitEquiv_apply]
  exact toFun_backTrace_apply c α

/-- The dimension of a word is the number of its multi-indices. -/
theorem dim_eq_card {A X : Deloop G k} (f : A ⟶ X) :
    h.dim (pivotal c) f = ((Ix (Word.letters f)).card : k) := by
  change h.endUnitEquiv ((pivotal c).backTrace (𝟙 f)) = _
  rw [endUnitEquiv_backTrace]
  exact trace_id _

/-- The abbreviated dimension of the only object of the 2-category of words of finite sets
graded by a finite group `G` is `|G|`: the object has dimension `1`, its category of
1-endomorphisms has dimension `|G|`, and its component contains one class of simple
objects. -/
theorem simpleDim_eq_card [Fintype G] (X : {X : Deloop G k // IsSimple X}) :
    h.simpleDim (pivotal c) X = (Fintype.card G : k) := by
  have h1 : h.objDim (pivotal c) X.1 = 1 := by
    change h.dim (pivotal c) (𝟙 X.1) = 1
    rw [dim_eq_card]
    change ((Ix ([] : List (Finset (G × ℕ)))).card : k) = 1
    rw [Ix_nil_eq, Finset.card_singleton, Nat.cast_one]
  change h.objDim (pivotal c) X.1 * homDim k X.1 X.1 * (numSimpleClassesInComponent X : k) = _
  rw [h1, homDim_deloop, numSimpleClassesInComponent_deloop, Nat.cast_one, one_mul, mul_one]

/-- The trace pairing of two morphisms of words in opposite directions is the trace of the
product of their matrices. -/
theorem tracePairing_apply {A X : Deloop G k} (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing (pivotal c) f g α β =
      ∑ x ∈ Ix (Word.letters g), ∑ y ∈ Ix (Word.letters f), β.toFun x y * α.toFun y x := by
  change h.endUnitEquiv ((pivotal c).backTrace (β ≫ α)) = _
  rw [endUnitEquiv_backTrace]
  rfl

/-- The trace pairing of words is nondegenerate: a morphism of words whose trace pairing with
every morphism in the opposite direction vanishes is zero. -/
theorem eq_zero_of_tracePairing_eq_zero {A X : Deloop G k} (f g : A ⟶ X) (β : g ⟶ f)
    (hβ : ∀ α : f ⟶ g, h.tracePairing (pivotal c) f g α β = 0) : β = 0 := by
  apply hom_ext_valid
  intro x hx y hy
  rw [zero_toFun]
  by_cases hdeg : deg x = deg y
  · have h0 := hβ (unitHom (f : Word G k) g hy hx hdeg.symm)
    rw [tracePairing_apply, Finset.sum_eq_single x, Finset.sum_eq_single y] at h0
    · change β.toFun x y * (if y = y ∧ x = x then (1 : k) else 0) = 0 at h0
      rwa [if_pos ⟨rfl, rfl⟩, mul_one] at h0
    · intro y' _ hne
      change β.toFun x y' * (if y' = y ∧ x = x then (1 : k) else 0) = 0
      rw [if_neg fun h' => hne h'.1, mul_zero]
    · exact fun h' => absurd hy h'
    · intro x' _ hne
      refine Finset.sum_eq_zero fun y' _ => ?_
      change β.toFun x' y' * (if y' = y ∧ x' = x then (1 : k) else 0) = 0
      rw [if_neg fun h' => hne h'.2, mul_zero]
    · exact fun h' => absurd hx h'
  · exact Hom.eq_zero_of_deg_ne β hdeg

end GradedWords
