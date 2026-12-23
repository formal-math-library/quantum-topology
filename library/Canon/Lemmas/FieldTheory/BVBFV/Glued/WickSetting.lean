/-
The data of a contraction of two Gaussians along common fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# Two quadratic functionals joined along common fields

Two even quadratic functionals `S₁`, `S₂` are given, on spaces that contain the two kinds of
fields `A q`, `B q` of a common part, with a pairing `P q`.  Each vanishes on two such fields, and
the dependence of `S₁` on a field of the first kind is the pairing with a vector of the second
kind.

## Main definitions

* `BVBFV.SeamData`: these data.
* `BVBFV.SeamData.cross`: the quadratic term which joins the two functionals.
* `BVBFV.SeamData.glued`: the glued quadratic functional.
-/

open Finset

universe u

noncomputable section

namespace BVBFV

/-- The entry of the first factor as an entry of the product. -/
def leftEntry {W₁ : GradedSpace.{u}} (W₂ : GradedSpace.{u}) (x : W₁.Point) :
    (W₁.prod W₂).Point :=
  ⟨Sum.inl x.1, x.2⟩

/-- The entry of the second factor as an entry of the product. -/
def rightEntry (W₁ : GradedSpace.{u}) {W₂ : GradedSpace.{u}} (x : W₂.Point) :
    (W₁.prod W₂).Point :=
  ⟨Sum.inr x.1, x.2⟩

/-- The data for contracting `exp S₁` and `exp S₂` along common fields of the types `D`, in which
`lam` is the scale of `S₁`, `ν` the two-point value and `ε` the sign of a pair. -/
structure SeamData (W₁ W₂ : GradedSpace.{u}) (D : Type) [Fintype D] where
  /-- The parity of the fields of a type. -/
  parity : D → ℤ
  /-- The fields of the first kind. -/
  A : D → Type u
  [addA : ∀ q, AddCommGroup (A q)]
  [modA : ∀ q, Module ℝ (A q)]
  /-- The fields of the second kind. -/
  B : D → Type u
  [addB : ∀ q, AddCommGroup (B q)]
  [modB : ∀ q, Module ℝ (B q)]
  /-- The pairing of the two kinds. -/
  P : ∀ q, A q →ₗ[ℝ] B q →ₗ[ℝ] ℝ
  /-- Only zero pairs to zero with all fields of the first kind. -/
  nondegenerate : ∀ q w, (∀ a, P q a w = 0) → w = 0
  /-- The fields of the first kind among the entries of the first space. -/
  first : ∀ q, A q → W₁.Point
  /-- They have the parity of their type. -/
  degree_first : ∀ q a b, koszulSign ℂ b (W₁.degree (first q a).1) = koszulSign ℂ b (parity q)
  /-- The part of the second space with the fields of a type. -/
  secondIndex : D → W₂.Index
  /-- The fields of the second kind in the second space. -/
  second : ∀ q, B q →ₗ[ℝ] W₂.space (secondIndex q)
  /-- They have the parity of their type. -/
  degree_second : ∀ q b, koszulSign ℂ b (W₂.degree (secondIndex q)) = koszulSign ℂ b (parity q)
  /-- The functional of the first space. -/
  S₁ : List W₁.Point → ℂ
  /-- It is quadratic. -/
  quadratic₁ : IsQuadratic W₁ ℂ S₁
  /-- It vanishes on two fields of the first kind. -/
  isotropic₁ : ∀ q q' a a', S₁ [first q a, first q' a'] = 0
  /-- The functional of the second space. -/
  S₂ : List W₂.Point → ℂ
  /-- It is quadratic. -/
  quadratic₂ : IsQuadratic W₂ ℂ S₂
  /-- It vanishes on two fields of the second kind. -/
  isotropic₂ : ∀ q q' a a', S₂ [⟨secondIndex q, second q a⟩, ⟨secondIndex q', second q' a'⟩] = 0
  /-- The scale of the first functional. -/
  lam : ℂ
  /-- It is not zero. -/
  lam_ne_zero : lam ≠ 0
  /-- The two-point value. -/
  ν : ℂ
  /-- The sign of a pair. -/
  ε : D → ℂ
  /-- The vector which represents `S₁` on fields of the first kind against an entry. -/
  partner : W₁.Point → ∀ q, B q
  /-- It represents it. -/
  partner_spec : ∀ y q a, S₁ [first q a, y] = lam * (P q a (partner y q) : ℂ)

instance SeamData.instAddCommGroupA {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D]
    (S : SeamData W₁ W₂ D) (q : D) : AddCommGroup (S.A q) :=
  S.addA q

instance SeamData.instModuleA {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D]
    (S : SeamData W₁ W₂ D) (q : D) : Module ℝ (S.A q) :=
  S.modA q

instance SeamData.instAddCommGroupB {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D]
    (S : SeamData W₁ W₂ D) (q : D) : AddCommGroup (S.B q) :=
  S.addB q

instance SeamData.instModuleB {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D]
    (S : SeamData W₁ W₂ D) (q : D) : Module ℝ (S.B q) :=
  S.modB q

namespace SeamData

variable {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- A field of the second kind as an entry of the second space. -/
def secondPoint (q : D) (J : d.B q) : W₂.Point :=
  ⟨d.secondIndex q, d.second q J⟩

/-- The constant in front of the joining term of a type. -/
def crossCoefficient (q : D) : ℂ :=
  d.ν * d.ε q * koszulSign ℂ (d.parity q) (d.parity q) * d.lam

/-- The joining term of two entries. -/
def cross (x : W₁.Point) (y : W₂.Point) : ℂ :=
  ∑ q, d.crossCoefficient q * d.S₂ [d.secondPoint q (d.partner x q), y]

/-- The vectors which represent are additive and homogeneous in the entry. -/
theorem partner_linear (i : W₁.Index) (v v' : W₁.space i) (r : ℝ) (q : D) :
    d.partner ⟨i, v + v'⟩ q = d.partner ⟨i, v⟩ q + d.partner ⟨i, v'⟩ q ∧
      d.partner ⟨i, r • v⟩ q = r • d.partner ⟨i, v⟩ q := by
  refine ⟨sub_eq_zero.1 (d.nondegenerate q _ fun a => ?_),
    sub_eq_zero.1 (d.nondegenerate q _ fun a => ?_)⟩ <;>
    refine Complex.ofReal_injective (mul_left_cancel₀ d.lam_ne_zero ?_)
  · have h := d.quadratic₁.1.1 [d.first q a] [] i v v'
    simp only [List.singleton_append, d.partner_spec] at h
    simp only [map_sub, map_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_zero]
    linear_combination h
  · have h := d.quadratic₁.1.2.1 [d.first q a] [] i r v
    simp only [List.singleton_append, d.partner_spec, Complex.real_smul] at h
    simp only [map_sub, map_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_zero]
    linear_combination h

/-- A vector which represents has the parity of its entry. -/
theorem partner_eq_zero_or_parity (y : W₁.Point) (q : D) :
    d.partner y q = 0 ∨ ∀ b, koszulSign ℂ b (W₁.degree y.1) = koszulSign ℂ b (d.parity q) := by
  by_cases h : ∀ a, d.P q a (d.partner y q) = 0
  · exact Or.inl (d.nondegenerate q _ h)
  · obtain ⟨a, ha⟩ := not_forall.1 h
    refine Or.inr fun b => ?_
    have hne : d.S₁ [d.first q a, y] ≠ 0 := by
      rw [d.partner_spec]
      exact mul_ne_zero d.lam_ne_zero (by exact_mod_cast ha)
    have hb := congrFun (d.quadratic₁.2.1 b) [d.first q a, y]
    simp only [twist, listDegree_cons, koszulSign_add_right, d.degree_first] at hb
    have h1 : koszulSign ℂ b (d.parity q) * koszulSign ℂ b (W₁.degree y.1) = 1 := by
      refine mul_right_cancel₀ hne ?_
      rw [one_mul]
      simpa [GradedSpace.listDegree] using hb
    linear_combination (koszulSign ℂ b (d.parity q)) * h1 -
      koszulSign ℂ b (W₁.degree y.1) * koszulSign_mul_self (R := ℂ) b (d.parity q)

/-- An entry which is zero makes a formal functional vanish. -/
theorem apply_second_zero {f : List W₂.Point → ℂ} (hf : f ∈ formalFunctionals W₂ ℂ) (q : D)
    (l : List W₂.Point) : f (d.secondPoint q 0 :: l) = 0 := by
  rw [secondPoint, map_zero, ← zero_smul ℝ (0 : W₂.space (d.secondIndex q))]
  exact (hf.2.1 [] l _ 0 0).trans (zero_smul ℝ _)

/-- The glued quadratic functional: `S₁`, `S₂` and the joining term. -/
def glued : List (W₁.prod W₂).Point → ℂ
  | [⟨Sum.inl i, v⟩, ⟨Sum.inl j, w⟩] => d.S₁ [⟨i, v⟩, ⟨j, w⟩]
  | [⟨Sum.inl i, v⟩, ⟨Sum.inr j, w⟩] => d.cross ⟨i, v⟩ ⟨j, w⟩
  | [⟨Sum.inr i, v⟩, ⟨Sum.inl j, w⟩] =>
      koszulSign ℂ (W₂.degree i) (W₁.degree j) * d.cross ⟨j, w⟩ ⟨i, v⟩
  | [⟨Sum.inr i, v⟩, ⟨Sum.inr j, w⟩] => d.S₂ [⟨i, v⟩, ⟨j, w⟩]
  | _ => 0

/-- The glued functional on two entries of the first space. -/
theorem glued_left_left (x y : W₁.Point) :
    d.glued [leftEntry W₂ x, leftEntry W₂ y] = d.S₁ [x, y] := rfl

/-- The glued functional on entries of the two spaces. -/
theorem glued_left_right (x : W₁.Point) (y : W₂.Point) :
    d.glued [leftEntry W₂ x, rightEntry W₁ y] = d.cross x y := rfl

/-- The glued functional on entries of the two spaces, exchanged. -/
theorem glued_right_left (x : W₁.Point) (y : W₂.Point) :
    d.glued [rightEntry W₁ y, leftEntry W₂ x] =
      koszulSign ℂ (W₂.degree y.1) (W₁.degree x.1) * d.cross x y := rfl

/-- The glued functional on two entries of the second space. -/
theorem glued_right_right (x y : W₂.Point) :
    d.glued [rightEntry W₁ x, rightEntry W₁ y] = d.S₂ [x, y] := rfl

/-- The joining term is linear in its first entry. -/
theorem cross_linear_left (i : W₁.Index) (v v' : W₁.space i) (r : ℝ) (y : W₂.Point) :
    d.cross ⟨i, v + v'⟩ y = d.cross ⟨i, v⟩ y + d.cross ⟨i, v'⟩ y ∧
      d.cross ⟨i, r • v⟩ y = r • d.cross ⟨i, v⟩ y := by
  simp only [cross, secondPoint, fun q => (d.partner_linear i v v' r q).1,
    fun q => (d.partner_linear i v v' r q).2, map_add, map_smul, smul_sum, ← sum_add_distrib]
  refine ⟨sum_congr rfl fun q _ => ?_, sum_congr rfl fun q _ => ?_⟩
  · rw [← mul_add]
    exact congrArg _ (d.quadratic₂.1.1 [] [y] _ _ _)
  · rw [← mul_smul_comm]
    exact congrArg _ (d.quadratic₂.1.2.1 [] [y] _ _ _)

/-- The joining term is linear in its second entry. -/
theorem cross_linear_right (x : W₁.Point) (i : W₂.Index) (v v' : W₂.space i) (r : ℝ) :
    d.cross x ⟨i, v + v'⟩ = d.cross x ⟨i, v⟩ + d.cross x ⟨i, v'⟩ ∧
      d.cross x ⟨i, r • v⟩ = r • d.cross x ⟨i, v⟩ := by
  simp only [cross, smul_sum, ← sum_add_distrib]
  refine ⟨sum_congr rfl fun q _ => ?_, sum_congr rfl fun q _ => ?_⟩
  · rw [← mul_add]
    exact congrArg _ (d.quadratic₂.1.1 [d.secondPoint q _] [] i v v')
  · rw [← mul_smul_comm]
    exact congrArg _ (d.quadratic₂.1.2.1 [d.secondPoint q _] [] i r v)

/-- The joining term is even. -/
theorem cross_parity (x : W₁.Point) (y : W₂.Point) (b : ℤ) :
    koszulSign ℂ b (W₁.degree x.1) * koszulSign ℂ b (W₂.degree y.1) * d.cross x y =
      d.cross x y := by
  rw [cross, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rcases d.partner_eq_zero_or_parity x q with h | h
  · have h0 : d.S₂ [d.secondPoint q (0 : d.B q), y] = 0 := d.apply_second_zero d.quadratic₂.1 q _
    simp [h, h0]
  · have hb := congrFun (d.quadratic₂.2.1 b) [d.secondPoint q (d.partner x q), y]
    simp only [twist, listDegree_cons, koszulSign_add_right, secondPoint, d.degree_second] at hb
    rw [h b]
    simp only [GradedSpace.listDegree, List.map_nil, List.sum_nil, koszulSign_zero_right,
      mul_one] at hb
    simp only [secondPoint]
    linear_combination d.crossCoefficient q * hb

end SeamData

end BVBFV
