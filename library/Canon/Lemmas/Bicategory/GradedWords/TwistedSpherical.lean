import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.TwistedPivotal

/-!
# The 2-spherical traces of the 2-category of words twisted by a character

In the 2-category of words of graded finite sets with the pivotal structure twisted by a
character `χ`, the back and the front 2-spherical trace of a 2-endomorphism of a word are both
the sum of the diagonal entries of its matrix, the entry at a multi-index `x` weighted by
`χ (-deg x) ^ 2`.  So the pivotal structure is spherical, the dimension of a word is the sum
of these weights over its multi-indices, which can be negative, and the trace pairing is the
weighted trace of the product of two matrices.

## Main results

* `GradedWords.toFun_backTraceT_apply`, `GradedWords.toFun_frontTraceT_apply`: the 2-spherical
  traces.
* `GradedWords.isSpherical_pivotalT`: the twisted pivotal structure is spherical.
* `GradedWords.dimT_eq_sum`: the dimension of a word.
* `GradedWords.simpleDimT_eq_card`: the abbreviated dimension of the object.
* `GradedWords.tracePairingT_apply`: the trace pairing of two morphisms of words.
-/

universe u v

open CategoryTheory Bicategory Limits SemistrictMonoidal

namespace GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The row of the right planar trace of a 2-endomorphism of a word for the planar pivotal
structure twisted by a character `χ`, as a sum over the multi-indices of the word: the diagonal
entry at a multi-index `x` is weighted by `χ (-deg x)`, twice. -/
theorem toFun_rightTraceT_eq_sum (χ : AddChar G k) {a b : Deloop G k} {f : a ⟶ b} (α : f ⟶ f) :
    Hom.toFun ((planarT χ).rightTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  rw [toFun_rightTraceT]
  exact congrArg (· • (Pi.single [] 1 : List (G × ℕ) → k))
    (Finset.sum_coe_sort (Ix (Word.letters f))
      fun x => χ (-deg x) * χ (-deg x) * Hom.toFun α x x)

variable (c : Bichar G k) (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)

/-- The row of the back 2-spherical trace of a 2-endomorphism of a word for the pivotal
structure twisted by a character `χ`: the sum of the diagonal entries of its matrix, weighted
by `χ (-deg x)` twice, times the basis vector of the empty multi-index. -/
theorem toFun_backTraceT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).backTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have h := toFun_rightTraceT_eq_sum χ
    (((semistrict c).tensorRight X).map α ▷
      fold ((semistrict c).tensorObj X X) (semistrict c).tensorUnit)
  rw [toFun_whiskerRight_of_letters_eq_nil _ _ (letters_fold _ _), toFun_tensorRight_map,
    letters_comp, letters_tensorRight_obj, letters_fold, List.append_nil] at h
  exact h

/-- The row of the front 2-spherical trace of a 2-endomorphism of a word for the pivotal
structure twisted by a character `χ`: the sum of the diagonal entries of its matrix, weighted
by `χ (-deg x)` twice, times the basis vector of the empty multi-index. -/
theorem toFun_frontTraceT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).frontTrace α) [] =
      (∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have h := toFun_rightTraceT_eq_sum χ
    (((semistrict c).tensorLeft ((pivotalT c χ hχ).dualObj X)).map α ▷
      (pivotalT c χ hχ).evDual X)
  have he : Word.letters ((pivotalT c χ hχ).evDual X) = [] := rfl
  rw [toFun_whiskerRight_of_letters_eq_nil _ ((pivotalT c χ hχ).evDual X) he,
    toFun_tensorLeft_map, letters_comp, letters_tensorLeft_obj, he, List.append_nil] at h
  exact h

/-- The back 2-spherical trace of a 2-endomorphism of a word for the pivotal structure twisted
by a character `χ` is the sum of the diagonal entries of its matrix, weighted by `χ (-deg x)`
twice. -/
theorem toFun_backTraceT_apply {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).backTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x := by
  rw [toFun_backTraceT, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- The front 2-spherical trace of a 2-endomorphism of a word for the pivotal structure twisted
by a character `χ` is the sum of the diagonal entries of its matrix, weighted by `χ (-deg x)`
twice. -/
theorem toFun_frontTraceT_apply {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).frontTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x := by
  rw [toFun_frontTraceT, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- In the 2-category of words with the pivotal structure twisted by a character the front and
the back 2-spherical trace of every 2-endomorphism agree. -/
theorem frontTraceT_eq_backTraceT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    (pivotalT c χ hχ).frontTrace α = (pivotalT c χ hχ).backTrace α := by
  apply hom_ext_row
  intro x hx
  obtain rfl : x = [] := mem_Ix_nil.1 hx
  rw [toFun_frontTraceT, toFun_backTraceT]

/-- The 2-category of words with the pivotal structure twisted by a character is spherical. -/
theorem isSpherical_pivotalT : (pivotalT c χ hχ).IsSpherical :=
  fun _ α => frontTraceT_eq_backTraceT c χ hχ α

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- The scalar of the back 2-spherical trace of a 2-endomorphism of a word for the pivotal
structure twisted by a character `χ`: the sum of the diagonal entries of its matrix, weighted
by `χ (-deg x)` twice. -/
theorem endUnitEquiv_backTraceT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    h.endUnitEquiv ((pivotalT c χ hχ).backTrace α) =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) * Hom.toFun α x x := by
  rw [endUnitEquiv_apply]
  exact toFun_backTraceT_apply c χ hχ α

/-- The dimension of a word for the pivotal structure twisted by a character `χ`: the sum over
its multi-indices `x` of `χ (-deg x)`, twice. -/
theorem dimT_eq_sum {A X : Deloop G k} (f : A ⟶ X) :
    h.dim (pivotalT c χ hχ) f = ∑ x ∈ Ix (Word.letters f), χ (-deg x) * χ (-deg x) := by
  change h.endUnitEquiv ((pivotalT c χ hχ).backTrace (𝟙 f)) = _
  rw [endUnitEquiv_backTraceT]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [show Hom.toFun (𝟙 f) x x = 1 from by
    rw [show (𝟙 f : f ⟶ f) = 𝟙 (f : Word G k) from rfl, id_toFun, if_pos ⟨rfl, hx⟩], mul_one]

/-- The abbreviated dimension of the only object of the 2-category of words of finite sets
graded by a finite group `G`, for the pivotal structure twisted by a character, is `|G|`. -/
theorem simpleDimT_eq_card [Fintype G] (X : {X : Deloop G k // IsSimple X}) :
    h.simpleDim (pivotalT c χ hχ) X = (Fintype.card G : k) := by
  have h1 : h.objDim (pivotalT c χ hχ) X.1 = 1 := by
    change h.dim (pivotalT c χ hχ) (𝟙 X.1) = 1
    rw [dimT_eq_sum]
    change ∑ x ∈ Ix ([] : List (Finset (G × ℕ))), χ (-deg x) * χ (-deg x) = 1
    rw [Ix_nil_eq, Finset.sum_singleton, deg_nil, neg_zero, AddChar.map_zero_eq_one, mul_one]
  change h.objDim (pivotalT c χ hχ) X.1 * homDim k X.1 X.1 *
    (numSimpleClassesInComponent X : k) = _
  rw [h1, homDim_deloop, numSimpleClassesInComponent_deloop, Nat.cast_one, one_mul, mul_one]

/-- The trace pairing of two morphisms of words in opposite directions for the pivotal
structure twisted by a character `χ`: the trace of the product of their matrices, with the
diagonal entry at a multi-index `x` weighted by `χ (-deg x)` twice. -/
theorem tracePairingT_apply {A X : Deloop G k} (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing (pivotalT c χ hχ) f g α β =
      ∑ x ∈ Ix (Word.letters g), χ (-deg x) * χ (-deg x) *
        ∑ y ∈ Ix (Word.letters f), β.toFun x y * α.toFun y x := by
  change h.endUnitEquiv ((pivotalT c χ hχ).backTrace (β ≫ α)) = _
  rw [endUnitEquiv_backTraceT]
  rfl

end GradedWords
