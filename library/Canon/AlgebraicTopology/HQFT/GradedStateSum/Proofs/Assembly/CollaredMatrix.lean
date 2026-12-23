/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.HQFT.StateSum.Sandwich

/-!
# The matrix of an X-cobordism between marked bases

Let `C` be the value of the collar of a mark and `e = C ^ 5`.  The matrix of an X-cobordism
between marked bases is the value of a filling between the two `e`s.  From the laws of fillings
collected in `HQFT.StateSum.CollarLaws` it follows that `e` is idempotent, that the matrix does
not depend on the filling, and that it absorbs the matrices of cylinders at both ends, which
compose.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

open Classical in
/-- The projection of a mark: the fifth power of the value of its collar. -/
def Mark.idem {M : XManifold.{u} X x 2} (m : Mark x M) : Matrix (m.Col φ R) (m.Col φ R) k :=
  m.collarValue φ R ^ 5

open Classical in
/-- The matrix of an X-cobordism between marked bases: the value of a filling between the
projections of the marks, and zero if there is no filling. -/
def cobMatrix (W : XCobordism.{u} X x 2) (a : Mark x W.xBase₀) (b : Mark x W.xBase₁) :
    Matrix (b.Col φ R) (a.Col φ R) k :=
  if h : Nonempty (Filling W a b) then b.idem φ R * h.some.value φ R * a.idem φ R else 0

/-- The matrix of the cylinder over an X-surface between two of its marks. -/
def cylMatrix {M : XManifold.{u} X x 2} (a b : Mark x M) : Matrix (b.Col φ R) (a.Col φ R) k :=
  cobMatrix φ R M.cylinderCobordism a b

/-- The value of a filling of a cylinder, as a matrix between the colourings of two marks of the
surface. -/
def cylValue {M : XManifold.{u} X x 2} {a b : Mark x M} (F : Filling M.cylinderCobordism a b) :
    Matrix (b.Col φ R) (a.Col φ R) k :=
  F.value φ R

open Classical in
/-- The laws of the values of fillings from which the state sum theory is built: fillings exist,
two of them agree between the squares of the collars, the collar fills the cylinder, a collar
is added at either end of a filling, and fillings of cylinders stack on the two ends through
double collars. -/
structure CollarLaws : Prop where
  nonempty : ∀ (W : XCobordism.{u} X x 2) (a : Mark x W.xBase₀) (b : Mark x W.xBase₁),
    Nonempty (Filling W a b)
  collared_eq : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F F' : Filling W a b),
    b.collarValue φ R ^ 2 * F.value φ R * a.collarValue φ R ^ 2 =
      b.collarValue φ R ^ 2 * F'.value φ R * a.collarValue φ R ^ 2
  collar : ∀ {M : XManifold.{u} X x 2} (m : Mark x M),
    ∃ F : Filling M.cylinderCobordism m m, cylValue φ R F = m.collarValue φ R
  addCollar₀ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b), ∃ F' : Filling W a b, F'.value φ R = F.value φ R * a.collarValue φ R
  addCollar₁ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b), ∃ F' : Filling W a b, F'.value φ R = b.collarValue φ R * F.value φ R
  stack₀ : ∀ {W : XCobordism.{u} X x 2} {a a' : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b) (A : Filling W.xBase₀.cylinderCobordism a' a),
    ∃ F' : Filling W a' b,
      F'.value φ R = F.value φ R * a.collarValue φ R ^ 2 * cylValue φ R A
  stack₁ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b b' : Mark x W.xBase₁}
    (F : Filling W a b) (B : Filling W.xBase₁.cylinderCobordism b b'),
    ∃ F' : Filling W a b',
      F'.value φ R = cylValue φ R B * b.collarValue φ R ^ 2 * F.value φ R

variable {φ R} (L : CollarLaws.{u} φ R) {M : XManifold.{u} X x 2}
include L

namespace CollarLaws

open Classical in
/-- The fifth and the sixth power of a collar agree. -/
theorem collar_pow (m : Mark x M) : m.collarValue φ R ^ 5 = m.collarValue φ R ^ 6 := by
  obtain ⟨F, hF⟩ := L.collar m
  obtain ⟨F', hF'⟩ := L.addCollar₀ F
  have h : m.collarValue φ R ^ 2 * cylValue φ R F * m.collarValue φ R ^ 2 =
      m.collarValue φ R ^ 2 * (cylValue φ R F * m.collarValue φ R) * m.collarValue φ R ^ 2 :=
    (L.collared_eq F F').trans (by rw [hF']; rfl)
  rw [hF, ← sq] at h
  exact pow_five_eq_pow_six h

open Classical in
/-- Any number of collars may be added at the incoming end of a filling. -/
theorem exists_value_eq_mul_pow {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} (F : Filling W a b) (j : ℕ) :
    ∃ F' : Filling W a b, F'.value φ R = F.value φ R * a.collarValue φ R ^ j := by
  induction j with
  | zero => exact ⟨F, by rw [pow_zero, Matrix.mul_one]⟩
  | succ j ih =>
    obtain ⟨F₁, h₁⟩ := ih
    exact (L.addCollar₀ F₁).imp fun F' h => by rw [h, h₁, Matrix.mul_assoc, ← pow_succ]

open Classical in
/-- Any number of collars may be added at the outgoing end of a filling. -/
theorem exists_value_eq_pow_mul {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} (F : Filling W a b) (j : ℕ) :
    ∃ F' : Filling W a b, F'.value φ R = b.collarValue φ R ^ j * F.value φ R := by
  induction j with
  | zero => exact ⟨F, by rw [pow_zero, Matrix.one_mul]⟩
  | succ j ih =>
    obtain ⟨F₁, h₁⟩ := ih
    exact (L.addCollar₁ F₁).imp fun F' h => by rw [h, h₁, ← Matrix.mul_assoc, ← pow_succ']

/-- The projection of a mark is idempotent. -/
theorem idem_mul_idem (m : Mark x M) : m.idem φ R * m.idem φ R = m.idem φ R := by
  classical exact pow_five_mul_pow_five (L.collar_pow m)

variable {W : XCobordism.{u} X x 2} {a a' a'' : Mark x W.xBase₀} {b b' : Mark x W.xBase₁}

/-- The matrix of an X-cobordism is computed by every filling. -/
theorem cobMatrix_eq (F : Filling W a b) :
    cobMatrix φ R W a b = b.idem φ R * F.value φ R * a.idem φ R := by
  classical
  rw [cobMatrix, dif_pos (L.nonempty W a b)]
  exact sandwich_five (L.collared_eq _ F)

/-- The matrix of a cylinder is computed by every filling of it. -/
theorem cylMatrix_eq {a b : Mark x M} (A : Filling M.cylinderCobordism a b) :
    cylMatrix φ R a b = b.idem φ R * cylValue φ R A * a.idem φ R :=
  L.cobMatrix_eq A

/-- Fillings that meet at a projection compose to the matrix, as soon as their product through
it is the value of a filling. -/
theorem idem_mul_mul_idem (F : Filling W a' b) (A : Filling W.xBase₀.cylinderCobordism a a') :
    b.idem φ R * (F.value φ R * a'.idem φ R * cylValue φ R A) * a.idem φ R =
      cobMatrix φ R W a b := by
  classical
  obtain ⟨F', hF'⟩ := L.exists_value_eq_mul_pow F 3
  obtain ⟨F'', hF''⟩ := L.stack₀ F' A
  rw [L.cobMatrix_eq F'', hF'', hF', Mark.idem, Mark.idem, Mark.idem]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (a'.collarValue φ R ^ 3), ← pow_add]

/-- The matrix of a cylinder at the incoming end is absorbed. -/
theorem cobMatrix_mul_cylMatrix (a : Mark x W.xBase₀) (a' : Mark x W.xBase₀)
    (b : Mark x W.xBase₁) :
    cobMatrix φ R W a' b * cylMatrix φ R a a' = cobMatrix φ R W a b := by
  classical
  obtain ⟨F⟩ := L.nonempty W a' b
  obtain ⟨A⟩ := L.nonempty W.xBase₀.cylinderCobordism a a'
  rw [← L.idem_mul_mul_idem F A, L.cobMatrix_eq F, L.cylMatrix_eq A]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (a'.idem φ R), L.idem_mul_idem]

/-- The matrix of a cylinder at the outgoing end is absorbed. -/
theorem cylMatrix_mul_cobMatrix (a : Mark x W.xBase₀) (b : Mark x W.xBase₁)
    (b' : Mark x W.xBase₁) :
    cylMatrix φ R b b' * cobMatrix φ R W a b = cobMatrix φ R W a b' := by
  classical
  obtain ⟨F⟩ := L.nonempty W a b
  obtain ⟨B⟩ := L.nonempty W.xBase₁.cylinderCobordism b b'
  obtain ⟨F', hF'⟩ := L.exists_value_eq_pow_mul F 3
  obtain ⟨F'', hF''⟩ := L.stack₁ F' B
  rw [L.cobMatrix_eq F'', hF'', hF', L.cylMatrix_eq B, L.cobMatrix_eq F]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (b.idem φ R), L.idem_mul_idem, Mark.idem,
    ← Matrix.mul_assoc (b.collarValue φ R ^ 2), ← pow_add]

/-- The matrices of cylinders compose. -/
theorem cylMatrix_mul (a b c : Mark x M) :
    cylMatrix φ R b c * cylMatrix φ R a b = cylMatrix φ R a c :=
  L.cobMatrix_mul_cylMatrix (W := M.cylinderCobordism) a b c

/-- The matrix of the cylinder between a mark and itself is its projection. -/
theorem cylMatrix_self (m : Mark x M) : cylMatrix φ R m m = m.idem φ R := by
  classical
  obtain ⟨F, hF⟩ := L.collar m
  rw [L.cylMatrix_eq F, hF, Mark.idem,
    ← pow_succ, ← pow_add, add_assoc, pow_five_add (L.collar_pow m)]

end CollarLaws

end HQFT.StateSum

end
