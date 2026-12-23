import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.ActionDeloopPivotal
import Canon.Lemmas.Bicategory.GradedFoldSemistrict
import Canon.Lemmas.Bicategory.GradedWords.Semisimple
import Canon.Lemmas.Bicategory.GradedWords.TwistedPivotal
import Canon.Lemmas.Bicategory.GradedWords.TwistedTrace
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for the 2-spherical traces and for spherical 2-categories

The tests use three families of pivotal 2-categories.

The first are the pivotal structures `ActionDeloop.pivotalOfCusp D C hC` on the semistrict
monoidal 2-categories `ActionDeloop.monoidal D` of a group `Q`: the objects are the elements of
`Q`, the 1-morphisms from an object to itself are the elements of a commutative group `A`, the
2-morphisms from a 1-morphism to itself are the elements of a commutative monoid `K`, and
tensoring a 2-morphism `k` with an object `y` on the right gives `D.twist y k`, while tensoring
on the left gives `k`.  The dual object of `x` is `x⁻¹`, and the folds and the chosen units are
identities.  There the front trace of a 2-endomorphism `k` of a 1-morphism at the object `x` is
`k`, and its back trace is `D.twist x⁻¹ k`.  The structure is spherical exactly when the
objects act trivially on the 2-morphisms: it is when the tensor data are trivial, and it is not
for the two signs acting on the rational numbers by `k ↦ k ^ u`.

The second are the pivotal structures `GradedWords.pivotalT c χ hχ` on the 2-category of words
of finite sets graded by a commutative group `G`: there is one object, a 1-morphism is a word,
which stands for a graded vector space with a basis of multi-indices, and a 2-morphism is a
matrix.  The chosen unit and counit of a word are the coevaluation and the evaluation twisted
by a character `χ` of `G` whose fourth power is `1`.  There the two traces of a matrix are not
the matrix: both are the sum of its diagonal entries, the entry at a multi-index `x` multiplied
by `χ (-deg x) ^ 2`.  For the character `j ↦ 2 ^ j` of `ℤ/4` with values in `𝔽₅` the two traces
of the identity of the line of degree `1` are `4`, and for the trivial character the two traces
of the identity of a two-dimensional word are `2`.

The third is the pivotal structure `GradedFold.semistrictPivotal` on the `ℤ/4`-graded lines over
`𝔽₅` spread over four objects, the elements of `ℤ/4`: a 1-morphism is an element of `ℤ/4`
between objects of the same parity, a 2-morphism is a scalar, the tensor product adds objects,
and the chosen unit and counit of a 1-morphism `g` are `χ(g)` and `χ(g)⁻¹` for `χ(g) = 2 ^ g`.
Every object is its own dual, and the fold `e_x` of the object `x` is the 1-morphism `x`: the
folds of the odd objects are not identities.  There the two traces of a 2-endomorphism `α` of a
1-morphism `f` into `x` are `χ(f + e_x)² α`.  The two traces of the identity 2-morphism of the
identity 1-morphism of the object `1` are `4`, although its right planar trace is `1`: the
value is that of the fold.

In every pivotal 2-category each of the two traces of a 2-endomorphism of a 1-morphism with
target `X` is the same trace of its right planar trace, a 2-endomorphism of the identity of
`X`.  So in a spherical 2-category the two traces agree on the 2-endomorphisms of all
1-morphisms, although the definition asks this for identity 1-morphisms only.

The source adds to its definitions that the back trace of `α` is also the left planar trace of
`(α ⊠ A#) ∘ i_{A#}`, and the front trace that of `(A# ⊠ α) ∘ i_A`; this is its Proposition
2.2.9, a property of pivotal 2-categories, which is not proved here in general.  The section
`Left` defines these left planar traces, and they are computed, and are equal to the two
traces, in the three families of models.
-/

namespace CategoryTheory.Bicategory.SemistrictSphericalSanity

open ActionDeloop SemistrictMonoidal

section General

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The back 2-spherical trace of a 2-endomorphism of a 1-morphism with target `X` is the back
2-spherical trace of its right planar trace, a 2-endomorphism of the identity 1-morphism of
`X`. -/
theorem backTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.backTrace (P.rightTrace α) = V.backTrace α :=
  P.rightTrace_tensorRight_whiskerRight (V.dualObj X) α (V.ev X)

/-- The front 2-spherical trace of a 2-endomorphism of a 1-morphism with target `X` is the
front 2-spherical trace of its right planar trace. -/
theorem frontTrace_rightTrace {A X : B} {f : A ⟶ X} (α : f ⟶ f) :
    V.frontTrace (P.rightTrace α) = V.frontTrace α :=
  P.rightTrace_tensorLeft_whiskerRight (V.dualObj X) α (V.evDual X)

/-- In a spherical 2-category the front and the back 2-spherical trace of a 2-endomorphism of
any 1-morphism are equal. -/
theorem frontTrace_eq_backTrace_of_isSpherical (hV : V.IsSpherical) {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) : V.frontTrace α = V.backTrace α := by
  rw [← frontTrace_rightTrace V α, ← backTrace_rightTrace V α]
  exact hV X _

/-- A pivotal 2-category is spherical exactly when its two 2-spherical traces agree on the
2-endomorphisms of all 1-morphisms. -/
theorem isSpherical_iff_forall_frontTrace_eq_backTrace :
    V.IsSpherical ↔ ∀ {A X : B} {f : A ⟶ X} (α : f ⟶ f), V.frontTrace α = V.backTrace α :=
  ⟨fun hV _ _ _ α => frontTrace_eq_backTrace_of_isSpherical V hV α, fun h _ α => h α⟩

end General

section Left

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The fold `i_{A#}` of the dual object, as a 1-morphism from `I` to `A ⊠ A#` along
`A## = A`. -/
def coevDual (A : B) : M.tensorUnit ⟶ M.tensorObj A (V.dualObj A) :=
  V.coev (V.dualObj A) ≫
    eqToHom (congrArg (fun Z => M.tensorObj Z (V.dualObj A)) (V.dualObj_dualObj A))

/-- The left planar trace `tr_L[(α ⊠ A#) ∘ i_{A#}]` of the 2-endomorphism `(α ⊠ A#) ∘ i_{A#}`
of the 1-morphism `(f ⊠ A#) ∘ i_{A#}` from `I` to `X ⊠ A#`, for a 2-endomorphism `α` of a
1-morphism `f : A ⟶ X`.  It is a 2-endomorphism of the identity 1-morphism of `I`. -/
def backTraceLeft {A X : B} {f : A ⟶ X} (α : f ⟶ f) : 𝟙 M.tensorUnit ⟶ 𝟙 M.tensorUnit :=
  P.leftTrace (coevDual V A ◁ (M.tensorRight (V.dualObj A)).map α)

/-- The left planar trace `tr_L[(A# ⊠ α) ∘ i_A]` of the 2-endomorphism `(A# ⊠ α) ∘ i_A` of the
1-morphism `(A# ⊠ f) ∘ i_A` from `I` to `A# ⊠ X`, for a 2-endomorphism `α` of a 1-morphism
`f : A ⟶ X`.  It is a 2-endomorphism of the identity 1-morphism of `I`. -/
def frontTraceLeft {A X : B} {f : A ⟶ X} (α : f ⟶ f) : 𝟙 M.tensorUnit ⟶ 𝟙 M.tensorUnit :=
  P.leftTrace (V.coev A ◁ (M.tensorLeft (V.dualObj A)).map α)

end Left

section Cusp

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)
  (C : Q → Kˣ) (hC : ∀ x y, C (x * y) = C y * Units.map (D.twist y) (C x))

/-- The fold `e_{x#}` of the dual object in `pivotalOfCusp D C hC` is `0`. -/
theorem evDual_pivotalOfCusp_elt (x : Obj Q A K) :
    Hom.elt ((pivotalOfCusp D C hC).evDual x) = 0 := by
  simp [Pivotal.evDual]

/-- The back trace of a 2-endomorphism `k` of a 1-morphism with target `y` is
`D.twist y⁻¹ k`. -/
theorem backTrace_pivotalOfCusp_elt {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    Hom₂.elt ((pivotalOfCusp D C hC).backTrace α) = D.twist y.as⁻¹ (Hom₂.elt α) := by
  simp [Pivotal.backTrace, rightTrace_elt]

/-- The front trace of a 2-endomorphism `k` of a 1-morphism is `k`. -/
theorem frontTrace_pivotalOfCusp_elt {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    Hom₂.elt ((pivotalOfCusp D C hC).frontTrace α) = Hom₂.elt α := by
  simp [Pivotal.frontTrace, rightTrace_elt]

/-- The left planar trace `tr_L[(α ⊠ x#) ∘ i_{x#}]` of a 2-endomorphism `k` of a 1-morphism
with source `x` is `D.twist x⁻¹ k`. -/
theorem backTraceLeft_pivotalOfCusp_elt {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    Hom₂.elt (backTraceLeft (pivotalOfCusp D C hC) α) = D.twist x.as⁻¹ (Hom₂.elt α) := by
  simp [backTraceLeft, PlanarPivotal.leftTrace]

/-- The left planar trace `tr_L[(x# ⊠ α) ∘ i_x]` of a 2-endomorphism `k` of a 1-morphism is
`k`. -/
theorem frontTraceLeft_pivotalOfCusp_elt {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    Hom₂.elt (frontTraceLeft (pivotalOfCusp D C hC) α) = Hom₂.elt α := by
  simp [frontTraceLeft, PlanarPivotal.leftTrace]

/-- In `pivotalOfCusp D C hC` the back trace of a 2-endomorphism `α` is the left planar trace
of `(α ⊠ x#) ∘ i_{x#}`. -/
theorem backTrace_pivotalOfCusp_eq_backTraceLeft {x y : Obj Q A K} {f : x ⟶ y} (α : f ⟶ f) :
    (pivotalOfCusp D C hC).backTrace α = backTraceLeft (pivotalOfCusp D C hC) α := by
  refine elt_injective ?_
  rw [backTrace_pivotalOfCusp_elt, backTraceLeft_pivotalOfCusp_elt, f.eq]

/-- In `pivotalOfCusp D C hC` the front trace of a 2-endomorphism `α` is the left planar trace
of `(x# ⊠ α) ∘ i_x`. -/
theorem frontTrace_pivotalOfCusp_eq_frontTraceLeft {x y : Obj Q A K} {f : x ⟶ y}
    (α : f ⟶ f) :
    (pivotalOfCusp D C hC).frontTrace α = frontTraceLeft (pivotalOfCusp D C hC) α := by
  refine elt_injective ?_
  rw [frontTrace_pivotalOfCusp_elt, frontTraceLeft_pivotalOfCusp_elt]

/-- The pivotal structure `pivotalOfCusp D C hC` is spherical if and only if the objects act
trivially on the 2-morphisms. -/
theorem isSpherical_pivotalOfCusp_iff :
    (pivotalOfCusp D C hC).IsSpherical ↔ ∀ (x : Q) (k : K), D.twist x k = k := by
  constructor
  · intro h x k
    have e := congrArg Hom₂.elt (h ⟨x⁻¹⟩ (cell k rfl))
    rw [frontTrace_pivotalOfCusp_elt, backTrace_pivotalOfCusp_elt] at e
    simpa using e.symm
  · intro h x α
    refine elt_injective ?_
    rw [frontTrace_pivotalOfCusp_elt, backTrace_pivotalOfCusp_elt, h]

end Cusp

section Words

open GradedWords

universe v u

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)
  (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)

/-- In the 2-category of words with the pivotal structure twisted by a character `χ`, the back
trace of a 2-endomorphism of a word is the sum of the diagonal entries of its matrix, the
entry at a multi-index `x` multiplied by `χ (-deg x) ^ 2`. -/
theorem toFun_backTrace_pivotalT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).backTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) ^ 2 * Hom.toFun α x x := by
  have h := toFun_rightTraceT_apply χ
    (((semistrict c).tensorRight X).map α ▷
      fold ((semistrict c).tensorObj X X) (semistrict c).tensorUnit)
  rw [toFun_whiskerRight_of_letters_eq_nil _ _ (letters_fold _ _), toFun_tensorRight_map,
    letters_comp, letters_tensorRight_obj, letters_fold, List.append_nil] at h
  exact h

/-- In the 2-category of words with the pivotal structure twisted by a character `χ`, the
front trace of a 2-endomorphism of a word is the sum of the diagonal entries of its matrix,
the entry at a multi-index `x` multiplied by `χ (-deg x) ^ 2`. -/
theorem toFun_frontTrace_pivotalT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun ((pivotalT c χ hχ).frontTrace α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (-deg x) ^ 2 * Hom.toFun α x x := by
  have h := toFun_rightTraceT_apply χ
    (((semistrict c).tensorLeft ((pivotalT c χ hχ).dualObj X)).map α ▷
      (pivotalT c χ hχ).evDual X)
  have he : Word.letters ((pivotalT c χ hχ).evDual X) = [] := rfl
  rw [toFun_whiskerRight_of_letters_eq_nil _ ((pivotalT c χ hχ).evDual X) he,
    toFun_tensorLeft_map, letters_comp, letters_tensorLeft_obj, he, List.append_nil] at h
  exact h

/-- In the 2-category of words with the pivotal structure twisted by a character `χ`, the left
planar trace `tr_L[(α ⊠ A#) ∘ i_{A#}]` of a 2-endomorphism of a word is the sum of the
diagonal entries of its matrix, the entry at a multi-index `x` multiplied by
`χ (deg x) ^ 2`. -/
theorem toFun_backTraceLeft_pivotalT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun (backTraceLeft (pivotalT c χ hχ) α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (deg x) ^ 2 * Hom.toFun α x x := by
  have h := toFun_leftTraceT_apply χ (coevDual (pivotalT c χ hχ) A ◁
    ((semistrict c).tensorRight ((pivotalT c χ hχ).dualObj A)).map α)
  have he : Word.letters (coevDual (pivotalT c χ hχ) A) = [] := rfl
  rw [toFun_whiskerLeft, he, List.length_nil, kronMat_idMat_nil, toFun_tensorRight_map,
    letters_comp, he, letters_tensorRight_obj, List.nil_append] at h
  exact h

/-- In the 2-category of words with the pivotal structure twisted by a character `χ`, the left
planar trace `tr_L[(A# ⊠ α) ∘ i_A]` of a 2-endomorphism of a word is the sum of the diagonal
entries of its matrix, the entry at a multi-index `x` multiplied by `χ (deg x) ^ 2`. -/
theorem toFun_frontTraceLeft_pivotalT {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    Hom.toFun (frontTraceLeft (pivotalT c χ hχ) α) [] [] =
      ∑ x ∈ Ix (Word.letters f), χ (deg x) ^ 2 * Hom.toFun α x x := by
  have h := toFun_leftTraceT_apply χ ((pivotalT c χ hχ).coev A ◁
    ((semistrict c).tensorLeft ((pivotalT c χ hχ).dualObj A)).map α)
  have he : Word.letters ((pivotalT c χ hχ).coev A) = [] := rfl
  rw [toFun_whiskerLeft, he, List.length_nil, kronMat_idMat_nil, toFun_tensorLeft_map,
    letters_comp, he, letters_tensorLeft_obj, List.nil_append] at h
  exact h

/-- Two matrices of the empty word with the same entry are equal. -/
theorem hom_ext_nil {φ ψ : (Word.nil : Word G k) ⟶ Word.nil}
    (h : φ.toFun [] [] = ψ.toFun [] []) : φ = ψ := by
  apply hom_ext_valid
  intro x hx y hy
  obtain rfl : x = [] := mem_Ix_nil.1 hx
  obtain rfl : y = [] := mem_Ix_nil.1 hy
  exact h

include hχ in
omit [DecidableEq G] in
/-- A character with fourth power `1` has the same square at an element and at its
negative. -/
theorem char_neg_sq (g : G) : χ (-g) ^ 2 = χ g ^ 2 := by
  rw [sq, sq, char_neg_mul_char_neg_of_pow_four hχ]

/-- In the 2-category of words with the pivotal structure twisted by a character, the back
trace of a 2-endomorphism `α` is the left planar trace of `(α ⊠ A#) ∘ i_{A#}`. -/
theorem backTrace_pivotalT_eq_backTraceLeft {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    (pivotalT c χ hχ).backTrace α = backTraceLeft (pivotalT c χ hχ) α := by
  apply hom_ext_nil
  rw [toFun_backTrace_pivotalT, toFun_backTraceLeft_pivotalT]
  exact Finset.sum_congr rfl fun x _ => by rw [char_neg_sq χ hχ]

/-- In the 2-category of words with the pivotal structure twisted by a character, the front
trace of a 2-endomorphism `α` is the left planar trace of `(A# ⊠ α) ∘ i_A`. -/
theorem frontTrace_pivotalT_eq_frontTraceLeft {A X : Deloop G k} {f : A ⟶ X} (α : f ⟶ f) :
    (pivotalT c χ hχ).frontTrace α = frontTraceLeft (pivotalT c χ hχ) α := by
  apply hom_ext_nil
  rw [toFun_frontTrace_pivotalT, toFun_frontTraceLeft_pivotalT]
  exact Finset.sum_congr rfl fun x _ => by rw [char_neg_sq χ hχ]

/-- The 2-category of words with the pivotal structure twisted by a character is spherical. -/
theorem isSpherical_pivotalT : (pivotalT c χ hχ).IsSpherical := by
  intro A α
  apply hom_ext_nil
  rw [toFun_frontTrace_pivotalT, toFun_backTrace_pivotalT]

end Words

section Values

open GradedWords

/-- A word, as a 1-morphism from the object of the 2-category of words to itself. -/
abbrev wordHom {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k]
    (l : Word G k) : MonoidalSingleObj.star (Word G k) ⟶ MonoidalSingleObj.star (Word G k) :=
  l

/-- The trivial character has fourth power `1`. -/
theorem one_pow_four {G : Type} [AddCommGroup G] {k : Type} [Field k] (g : G) :
    (1 : AddChar G k) g ^ 4 = 1 := by
  rw [AddChar.one_apply, one_pow]

/-- For the trivial character, the back trace of the identity 2-morphism of the word of one
letter with the two elements `(0, 0)` and `(0, 1)`, a two-dimensional space of degree `0`, is
`2`. -/
theorem toFun_backTrace_id_pair :
    Hom.toFun ((pivotalT (Bichar.trivial ℤ ℚ) 1 one_pow_four).backTrace
      (𝟙 (wordHom (Word.of [{(0, 0), (0, 1)}])))) [] [] = 2 := by
  rw [toFun_backTrace_pivotalT]
  refine (sum_Ix_singleton ({(0, 0), (0, 1)} : Finset (ℤ × ℕ)) _).trans ?_
  have hm : ∀ p ∈ ({(0, 0), (0, 1)} : Finset (ℤ × ℕ)),
      [p] ∈ Ix (Word.of [{(0, 0), (0, 1)}] : Word ℤ ℚ).letters := fun p hp =>
    cons_mem_Ix_cons.2 ⟨hp, mem_Ix_nil.2 rfl⟩
  rw [Finset.sum_pair (by decide), AddChar.one_apply, AddChar.one_apply,
    show (𝟙 (wordHom (Word.of [{(0, 0), (0, 1)}] : Word ℤ ℚ))) =
      𝟙 (Word.of [{(0, 0), (0, 1)}] : Word ℤ ℚ) from rfl, id_toFun, id_toFun,
    if_pos ⟨rfl, hm _ (by decide)⟩, if_pos ⟨rfl, hm _ (by decide)⟩]
  norm_num

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The character `j ↦ 2 ^ j` of `ℤ/4` with values in `𝔽₅`. -/
def chi : AddChar (ZMod 4) (ZMod 5) where
  toFun a := 2 ^ a.val
  map_zero_eq_one' := by decide
  map_add_eq_mul' := by decide

/-- The fourth power of the character `j ↦ 2 ^ j` of `ℤ/4` is `1`. -/
theorem chi_pow_four : ∀ g, chi g ^ 4 = 1 := by decide

/-- For the `ℤ/4`-graded words over `𝔽₅` with the pivotal structure twisted by the character
`j ↦ 2 ^ j`, the back trace of the identity 2-morphism of the line of degree `1` is `4`. -/
theorem toFun_backTrace_id_line_one :
    Hom.toFun ((pivotalT (Bichar.trivial (ZMod 4) (ZMod 5)) chi chi_pow_four).backTrace
      (𝟙 (wordHom (line 1)))) [] [] = 4 := by
  rw [toFun_backTrace_pivotalT]
  refine (sum_Ix_line (1 : ZMod 4) _).trans ?_
  rw [deg_singleton, show (𝟙 (wordHom (line (1 : ZMod 4) : Word (ZMod 4) (ZMod 5)))) =
    𝟙 (line (1 : ZMod 4) : Word (ZMod 4) (ZMod 5)) from rfl, id_toFun,
    if_pos ⟨rfl, mem_Ix_line.2 rfl⟩, mul_one]
  decide

/-- For the `ℤ/4`-graded words over `𝔽₅` with the pivotal structure twisted by the character
`j ↦ 2 ^ j`, the front trace of the identity 2-morphism of the line of degree `1` is `4`. -/
theorem toFun_frontTrace_id_line_one :
    Hom.toFun ((pivotalT (Bichar.trivial (ZMod 4) (ZMod 5)) chi chi_pow_four).frontTrace
      (𝟙 (wordHom (line 1)))) [] [] = 4 := by
  rw [toFun_frontTrace_pivotalT]
  refine (sum_Ix_line (1 : ZMod 4) _).trans ?_
  rw [deg_singleton, show (𝟙 (wordHom (line (1 : ZMod 4) : Word (ZMod 4) (ZMod 5)))) =
    𝟙 (line (1 : ZMod 4) : Word (ZMod 4) (ZMod 5)) from rfl, id_toFun,
    if_pos ⟨rfl, mem_Ix_line.2 rfl⟩, mul_one]
  decide

end Values

section Folds

open GradedFold

/-- The fold `e_x` of the object `x` of the graded lines with folds is the 1-morphism `x`. -/
theorem ev_gradedFold_c (X : Ob) : Hom₁.c (semistrictPivotal.ev X) = X.pt :=
  rfl

/-- In the pivotal 2-category of graded lines with folds, the back trace of a 2-endomorphism
`α` of a 1-morphism `f` into the object `x` is `χ(f + e_x)² α`, where `χ(g) = 2 ^ g`. -/
theorem backTrace_gradedFold_val {A X : Ob} {f : A ⟶ X} (α : f ⟶ f) :
    DRCopairingExample.Cell2.val (semistrictPivotal.backTrace α) =
      DRCopairingExample.chi (Hom₁.c f + Hom₁.c (semistrictPivotal.ev X)) ^ 2 *
        DRCopairingExample.Cell2.val α :=
  val_piv_rightTrace _

/-- In the pivotal 2-category of graded lines with folds, the front trace of a 2-endomorphism
`α` of a 1-morphism `f` into the object `x` is `χ(f + e_x)² α`. -/
theorem frontTrace_gradedFold_val {A X : Ob} {f : A ⟶ X} (α : f ⟶ f) :
    DRCopairingExample.Cell2.val (semistrictPivotal.frontTrace α) =
      DRCopairingExample.chi (Hom₁.c f + Hom₁.c (semistrictPivotal.ev X)) ^ 2 *
        DRCopairingExample.Cell2.val α := by
  refine (val_piv_rightTrace _).trans ?_
  have hc : Hom₁.c ((GradedFold.semistrict.tensorLeft (semistrictPivotal.dualObj X)).obj f ≫
      semistrictPivotal.evDual X) = Hom₁.c f + Hom₁.c (semistrictPivotal.ev X) := by
    rw [c_comp, Pivotal.evDual, c_comp, c_eqToHom, zero_add]
    rfl
  exact congrArg₂ (fun c v => DRCopairingExample.chi c ^ 2 * v) hc rfl

/-- The back trace of the identity 2-morphism of the identity 1-morphism of the odd object `1`
is `4`: the fold of the object `1` is the 1-morphism `1`, whose chosen unit and counit are
`χ(1) = 2`. -/
theorem backTrace_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.backTrace (𝟙 (𝟙 (⟨1⟩ : Ob)))) = 4 := by
  decide

/-- The front trace of the identity 2-morphism of the identity 1-morphism of the odd object
`1` is `4`. -/
theorem frontTrace_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.frontTrace (𝟙 (𝟙 (⟨1⟩ : Ob)))) = 4 := by
  decide

/-- The right planar trace of the identity 2-morphism of the identity 1-morphism of the object
`1` is `1`: the value `4` of its two traces comes from the fold. -/
theorem rightTrace_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPlanar.rightTrace (𝟙 (𝟙 (⟨1⟩ : Ob)))) = 1 := by
  decide

/-- The back trace of the identity 2-morphism of the identity 1-morphism of the even object
`2` is `1`. -/
theorem backTrace_gradedFold_two :
    DRCopairingExample.Cell2.val (semistrictPivotal.backTrace (𝟙 (𝟙 (⟨2⟩ : Ob)))) = 1 := by
  decide

/-- In the pivotal 2-category of graded lines with folds the back trace of a 2-endomorphism
`α` is the left planar trace of `(α ⊠ A#) ∘ i_{A#}`. -/
theorem backTrace_gradedFold_eq_backTraceLeft {A X : Ob} {f : A ⟶ X} (α : f ⟶ f) :
    semistrictPivotal.backTrace α = backTraceLeft semistrictPivotal α := by
  apply DRCopairingExample.Cell2.ext
  refine (backTrace_gradedFold_val α).trans ?_
  refine Eq.trans ?_ (val_piv_leftTrace _).symm
  have hc : Hom₁.c (coevDual semistrictPivotal A ≫
      (GradedFold.semistrict.tensorRight (semistrictPivotal.dualObj A)).obj f) =
      Hom₁.c (coevS A) + Hom₁.c f := by
    rw [c_comp, coevDual, c_comp, c_eqToHom, add_zero]
    rfl
  exact (congrArg (fun r => r * DRCopairingExample.Cell2.val α)
    (chi_sq_add_evS A.pt X.pt f)).trans
      (congrArg₂ (fun c v => DRCopairingExample.chi c ^ 2 * v) hc rfl).symm

/-- In the pivotal 2-category of graded lines with folds the front trace of a 2-endomorphism
`α` is the left planar trace of `(A# ⊠ α) ∘ i_A`. -/
theorem frontTrace_gradedFold_eq_frontTraceLeft {A X : Ob} {f : A ⟶ X} (α : f ⟶ f) :
    semistrictPivotal.frontTrace α = frontTraceLeft semistrictPivotal α := by
  apply DRCopairingExample.Cell2.ext
  refine (frontTrace_gradedFold_val α).trans ?_
  refine Eq.trans ?_ (val_piv_leftTrace _).symm
  have hc : Hom₁.c (semistrictPivotal.coev A ≫
      (GradedFold.semistrict.tensorLeft (semistrictPivotal.dualObj A)).obj f) =
      Hom₁.c (coevS A) + Hom₁.c f :=
    c_comp _ _
  exact (congrArg (fun r => r * DRCopairingExample.Cell2.val α)
    (chi_sq_add_evS A.pt X.pt f)).trans
      (congrArg₂ (fun c v => DRCopairingExample.chi c ^ 2 * v) hc rfl).symm

/-- The pivotal 2-category of graded lines with folds is spherical, although the folds of its
odd objects are not identities. -/
theorem isSpherical_gradedFold : semistrictPivotal.IsSpherical := fun _ α =>
  DRCopairingExample.Cell2.ext
    ((frontTrace_gradedFold_val α).trans (backTrace_gradedFold_val α).symm)

end Folds

section Examples

/-- For the trivial tensor data every pivotal structure `pivotalOfCusp` is spherical. -/
theorem isSpherical_trivialData {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q]
    (C : Q → Kˣ)
    (hC : ∀ x y, C (x * y) = C y * Units.map ((trivialData Q A K).twist y) (C x)) :
    (pivotalOfCusp (trivialData Q A K) C hC).IsSpherical :=
  (isSpherical_pivotalOfCusp_iff _ C hC).2 fun _ _ => rfl

/-- On the two signs with the trivial tensor data, the pivotal structure whose cusp at the
object `-1` is `-1` is spherical: a spherical structure need not have identity cusps. -/
theorem isSpherical_sign :
    (pivotalOfCusp (trivialData ℤˣ ℤ ℚ) (Units.map (Int.castRingHom ℚ : ℤ →* ℚ))
      (trivialData_cusp _)).IsSpherical :=
  isSpherical_trivialData _ _

/-- The cusp `C` at the object `-1` of the spherical structure `isSpherical_sign` is `-1`. -/
theorem cuspC_sign_elt :
    Hom₂.elt ((pivotalOfCusp (trivialData ℤˣ ℤ ℚ) (Units.map (Int.castRingHom ℚ : ℤ →* ℚ))
      (trivialData_cusp _)).cuspC ⟨-1⟩).hom = -1 := by
  simp

/-- For the two signs acting on the rational numbers by `k ↦ k ^ u`, the back trace of the
2-endomorphism `2` of the identity of the object `-1` is `1 / 2`. -/
theorem backTrace_zpowData_elt :
    Hom₂.elt ((onePivotal zpowData).backTrace
      (cell 2 rfl : 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ) ⟶ 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ))) = 1 / 2 := by
  rw [onePivotal, backTrace_pivotalOfCusp_elt]
  norm_num

/-- For the two signs acting on the rational numbers by `k ↦ k ^ u`, the front trace of the
2-endomorphism `2` of the identity of the object `-1` is `2`. -/
theorem frontTrace_zpowData_elt :
    Hom₂.elt ((onePivotal zpowData).frontTrace
      (cell 2 rfl : 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ) ⟶ 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ))) = 2 := by
  rw [onePivotal, frontTrace_pivotalOfCusp_elt]
  rfl

/-- The pivotal structure with identity folds and cusps on the two signs acting on the rational
numbers by `k ↦ k ^ u` is not spherical. -/
theorem not_isSpherical_zpowData : ¬ (onePivotal zpowData).IsSpherical := by
  intro h
  have e := congrArg Hom₂.elt
    (h ⟨-1⟩ (cell 2 rfl : 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ) ⟶ 𝟙 (⟨-1⟩ : Obj ℤˣ ℤ ℚ)))
  rw [frontTrace_zpowData_elt, backTrace_zpowData_elt] at e
  norm_num at e

end Examples

end CategoryTheory.Bicategory.SemistrictSphericalSanity
