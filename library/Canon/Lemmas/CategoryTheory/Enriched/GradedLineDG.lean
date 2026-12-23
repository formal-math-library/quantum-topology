import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The differential graded category of graded lines

Let `k` be a commutative ring and let `deg : M → ℤ` be a map. The graded lines `k[deg a]`, for
`a : M`, form a differential graded category with zero differentials: the morphisms from `a` to
`b` are the scalars, placed in degree `deg b - deg a`, and they compose by multiplication. When
`M` is a commutative additive semigroup and `deg` is additive, the tensor product
`k[m] ⊗ k[n] = k[m + n]` makes them a differential graded symmetric monoidal category: the tensor
product of morphisms carries the Koszul sign `(f ⊗ g) = (-1) ^ (|g| deg a) f g`, for `f` with
source `a`, and the symmetry of `a` and `b` is the sign `(-1) ^ (deg a deg b)`.
-/

universe u

namespace CategoryTheory

namespace EnrichedDGCategory

/-- The objects of the differential graded category of the graded lines `k[deg a]`, `a : M`. -/
def GradedLineObj {M : Type u} (_deg : M → ℤ) : Type u := M

variable (k : Type u) [CommRing k] {M : Type u} (deg : M → ℤ)

/-- The part of degree `n` of the morphisms from the line `a` to the line `b`: all scalars for
`n = deg b - deg a`, and zero otherwise. -/
def gradedLineDeg (a b : M) (n : ℤ) : Submodule k k where
  carrier := {x | n ≠ deg b - deg a → x = 0}
  add_mem' := fun hx hy h ↦ by rw [hx h, hy h, add_zero]
  zero_mem' := fun _ ↦ rfl
  smul_mem' := fun c x hx h ↦ by rw [hx h, smul_zero]

variable {k deg}

/-- Membership in the part of degree `n` of the morphisms of graded lines. -/
theorem mem_gradedLineDeg {a b : M} {n : ℤ} {x : k} :
    x ∈ gradedLineDeg k deg a b n ↔ (n ≠ deg b - deg a → x = 0) :=
  Iff.rfl

/-- A morphism of graded lines of the wrong degree is zero. -/
theorem gradedLineDeg_eq_zero {a b : M} {n : ℤ} (h : n ≠ deg b - deg a)
    (x : gradedLineDeg k deg a b n) : x = 0 :=
  Subtype.ext (x.2 h)

variable (k deg)

/-- The complex of morphisms from the line `a` to the line `b`, with zero differential. -/
noncomputable def gradedLineComplex (a b : M) : ChainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (gradedLineDeg k deg a b n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

variable {k deg}

/-- The composition of morphisms of graded lines: the product of scalars. -/
def gradedLineComp {a b c : M} {p q n : ℤ} (h : p + q = n) :
    gradedLineDeg k deg b c p →ₗ[k] gradedLineDeg k deg a b q →ₗ[k] gradedLineDeg k deg a c n :=
  LinearMap.mk₂ k (fun g f ↦ ⟨(g : k) * f, fun hn ↦ by
      by_cases hp : p = deg c - deg b
      · rw [f.2 (by omega), mul_zero]
      · rw [g.2 hp, zero_mul]⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

/-- The identity of a graded line: the scalar `1`, of degree `0`. -/
def gradedLineId (a : M) : gradedLineDeg k deg a a 0 :=
  ⟨1, fun h ↦ absurd (sub_self _).symm h⟩

/-- The scalar `1` as a morphism of graded lines, in its degree `deg b - deg a`. -/
def gradedLineOne (a b : M) (n : ℤ) (h : n = deg b - deg a) : gradedLineDeg k deg a b n :=
  ⟨1, fun h' ↦ absurd h h'⟩

/-- The Leibniz rule for the zero differentials of the graded lines. -/
theorem gradedLineComp_zero {a b c : M} {p q p' q' n' : ℤ} (h₁ : p' + q = n') (h₂ : p + q' = n')
    (g : gradedLineDeg k deg b c p) (f : gradedLineDeg k deg a b q) :
    (0 : gradedLineDeg k deg a c n') =
      gradedLineComp h₁ (0 : gradedLineDeg k deg b c p') f +
        p.negOnePow • gradedLineComp h₂ g (0 : gradedLineDeg k deg a b q') := by
  rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The differential graded category of the graded lines: zero differentials, and composition the
product of scalars. -/
noncomputable instance : EnrichedDGCategory.{u} k (GradedLineObj deg) where
  hom (a b : M) := gradedLineComplex k deg a b
  comp _ _ _ h := gradedLineComp h
  id (a : M) := gradedLineId a
  leibniz _ _ _ _ _ _ _ _ _ _ g f := gradedLineComp_zero (by omega) (by omega) g f
  id_comp _ _ := Subtype.ext (one_mul _)
  comp_id _ _ := Subtype.ext (mul_one _)
  assoc _ _ _ _ _ _ _ _ _ _ _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The underlying scalar of a composite of morphisms of graded lines. -/
@[simp]
theorem coe_gradedLineComp {a b c : M} {p q n : ℤ} (h : p + q = n)
    (g : gradedLineDeg k deg b c p) (f : gradedLineDeg k deg a b q) :
    (gradedLineComp h g f : k) = g * f :=
  rfl

/-- The underlying scalar of the identity of a graded line. -/
@[simp]
theorem coe_gradedLineId (a : M) : (gradedLineId (k := k) (deg := deg) a : k) = 1 :=
  rfl

/-- The underlying scalar of `gradedLineOne`. -/
@[simp]
theorem coe_gradedLineOne (a b : M) (n : ℤ) (h : n = deg b - deg a) :
    (gradedLineOne (k := k) a b n h : k) = 1 :=
  rfl

variable (k) in
/-- The sign `(-1) ^ n` as an element of `k`. -/
def gradedLineSign (n : ℤ) : k :=
  ((n.negOnePow : ℤ) : k)

/-- `(-1) ^ (m + n) = (-1) ^ m (-1) ^ n`. -/
theorem gradedLineSign_add (m n : ℤ) :
    gradedLineSign k (m + n) = gradedLineSign k m * gradedLineSign k n := by
  simp [gradedLineSign, Int.negOnePow_add]

/-- `(-1) ^ n = 1` for even `n`. -/
theorem gradedLineSign_of_even {n : ℤ} (h : Even n) : gradedLineSign k n = 1 := by
  simp [gradedLineSign, Int.negOnePow_even n h]

/-- `(-1) ^ n = -1` for odd `n`. -/
theorem gradedLineSign_of_odd {n : ℤ} (h : Odd n) : gradedLineSign k n = -1 := by
  simp [gradedLineSign, Int.negOnePow_odd n h]

/-- `(-1) ^ 0 = 1`. -/
@[simp]
theorem gradedLineSign_zero : gradedLineSign k 0 = 1 :=
  gradedLineSign_of_even ⟨0, rfl⟩

/-- The sign depends on the parity only. -/
theorem gradedLineSign_congr {m n : ℤ} (h : Even (m - n)) :
    gradedLineSign k m = gradedLineSign k n := by
  simp [gradedLineSign, (Int.negOnePow_eq_iff m n).2 h]

/-- The underlying scalar of a multiple by a sign. -/
theorem coe_negOnePow_smul {a b : M} {m : ℤ} (n : ℤ) (x : gradedLineDeg k deg a b m) :
    ((n.negOnePow • x : gradedLineDeg k deg a b m) : k) = gradedLineSign k n * x := by
  rw [Units.smul_def, Submodule.coe_smul_of_tower, zsmul_eq_mul]
  rfl

section Tensor

variable [AddCommSemigroup M] {deg : AddHom M ℤ}

/-- The tensor product of morphisms of graded lines, with the Koszul sign: for `f` with source
`a` and `g` of degree `q`, `f ⊗ g = (-1) ^ (q deg a) f g`. -/
def gradedLineTensorHom {a a' b b' : M} {p q n : ℤ} (h : p + q = n) :
    gradedLineDeg k deg a a' p →ₗ[k] gradedLineDeg k deg b b' q →ₗ[k]
      gradedLineDeg k deg (a + b) (a' + b') n :=
  LinearMap.mk₂ k (fun f g ↦ ⟨gradedLineSign k (q * deg a) * ((f : k) * g), fun hn ↦ by
      by_cases hp : p = deg a' - deg a
      · rw [g.2 (by rw [map_add, map_add] at hn; omega), mul_zero, mul_zero]
      · rw [f.2 hp, zero_mul, mul_zero]⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add]; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add]; ring))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_smul, smul_eq_mul]; ring))

/-- The underlying scalar of a tensor product of morphisms of graded lines. -/
@[simp]
theorem coe_gradedLineTensorHom {a a' b b' : M} {p q n : ℤ} (h : p + q = n)
    (f : gradedLineDeg k deg a a' p) (g : gradedLineDeg k deg b b' q) :
    (gradedLineTensorHom h f g : k) = gradedLineSign k (q * deg a) * (f * g) :=
  rfl

/-- The associativity isomorphism of the graded lines: the scalar `1`. -/
def gradedLineAssociator (a b c : M) : gradedLineDeg k deg (a + b + c) (a + (b + c)) 0 :=
  ⟨1, fun h ↦ absurd (by rw [add_assoc, sub_self]) h⟩

/-- The inverse of the associativity isomorphism of the graded lines: the scalar `1`. -/
def gradedLineAssociatorInv (a b c : M) : gradedLineDeg k deg (a + (b + c)) (a + b + c) 0 :=
  ⟨1, fun h ↦ absurd (by rw [add_assoc, sub_self]) h⟩

/-- The symmetry isomorphism of the graded lines `a` and `b`: the sign `(-1) ^ (deg a deg b)`. -/
def gradedLineBraiding (a b : M) : gradedLineDeg k deg (a + b) (b + a) 0 :=
  ⟨gradedLineSign k (deg a * deg b), fun h ↦ absurd (by rw [add_comm, sub_self]) h⟩

/-- The underlying scalar of the associativity isomorphism. -/
@[simp]
theorem coe_gradedLineAssociator (a b c : M) :
    (gradedLineAssociator (k := k) (deg := deg) a b c : k) = 1 :=
  rfl

/-- The underlying scalar of the inverse of the associativity isomorphism. -/
@[simp]
theorem coe_gradedLineAssociatorInv (a b c : M) :
    (gradedLineAssociatorInv (k := k) (deg := deg) a b c : k) = 1 :=
  rfl

/-- The underlying scalar of the symmetry isomorphism. -/
@[simp]
theorem coe_gradedLineBraiding (a b : M) :
    (gradedLineBraiding (k := k) (deg := deg) a b : k) = gradedLineSign k (deg a * deg b) :=
  rfl

/-- The tensor product of morphisms is a chain map, the differentials being zero. -/
theorem gradedLineTensorHom_zero {a a' b b' : M} {p q p' q' n' : ℤ} (h₁ : p' + q = n')
    (h₂ : p + q' = n') (f : gradedLineDeg k deg a a' p) (g : gradedLineDeg k deg b b' q) :
    (0 : gradedLineDeg k deg (a + b) (a' + b') n') =
      gradedLineTensorHom h₁ (0 : gradedLineDeg k deg a a' p') g +
        p.negOnePow • gradedLineTensorHom h₂ f (0 : gradedLineDeg k deg b b' q') := by
  rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The tensor product of identities of graded lines is the identity. -/
theorem gradedLineTensorHom_id (a b : M) :
    gradedLineTensorHom (zero_add 0) (gradedLineId a) (gradedLineId b) =
      gradedLineId (k := k) (deg := deg) (a + b) :=
  Subtype.ext (by simp)

/-- The interchange law of the graded lines, with the Koszul sign. -/
theorem gradedLineTensorHom_comp {a a' a'' b b' b'' : M} {p q p' q' m m' n₁ n₂ n : ℤ}
    (hm : p + p' = m) (hm' : q + q' = m') (h₁ : p + q = n₁) (h₂ : p' + q' = n₂)
    (h : n₁ + n₂ = n) (h' : m + m' = n) (f : gradedLineDeg k deg a' a'' p)
    (g : gradedLineDeg k deg b' b'' q) (f' : gradedLineDeg k deg a a' p')
    (g' : gradedLineDeg k deg b b' q') :
    gradedLineComp h (gradedLineTensorHom h₁ f g) (gradedLineTensorHom h₂ f' g') =
      (q * p').negOnePow •
        gradedLineTensorHom h' (gradedLineComp hm f f') (gradedLineComp hm' g g') := by
  refine Subtype.ext ?_
  rw [coe_negOnePow_smul]
  simp only [coe_gradedLineComp, coe_gradedLineTensorHom]
  by_cases hp' : p' = deg a' - deg a
  · have key : gradedLineSign k (q * deg a') * gradedLineSign k (q' * deg a) =
        gradedLineSign k (q * p') * gradedLineSign k (m' * deg a) := by
      rw [← gradedLineSign_add, ← gradedLineSign_add]
      congr 1
      subst hp' hm'
      ring
    linear_combination (f * g * f' * g' : k) * key
  · rw [f'.2 hp']
    ring

/-- The associativity isomorphism composed with its inverse. -/
theorem gradedLineAssociatorInv_comp_associator (a b c : M) :
    gradedLineComp (zero_add 0) (gradedLineAssociatorInv a b c) (gradedLineAssociator a b c) =
      gradedLineId (k := k) (deg := deg) (a + b + c) :=
  Subtype.ext (by simp)

/-- The inverse of the associativity isomorphism composed with it. -/
theorem gradedLineAssociator_comp_associatorInv (a b c : M) :
    gradedLineComp (zero_add 0) (gradedLineAssociator a b c) (gradedLineAssociatorInv a b c) =
      gradedLineId (k := k) (deg := deg) (a + (b + c)) :=
  Subtype.ext (by simp)

/-- The associativity isomorphisms of the graded lines are natural. -/
theorem gradedLineAssociator_naturality {a a' b b' c c' : M} {p q r m m' n : ℤ} (hm : p + q = m)
    (hm' : q + r = m') (h : m + r = n) (h' : p + m' = n) (f : gradedLineDeg k deg a a' p)
    (g : gradedLineDeg k deg b b' q) (e : gradedLineDeg k deg c c' r) :
    gradedLineComp (zero_add n) (gradedLineAssociator a' b' c')
        (gradedLineTensorHom h (gradedLineTensorHom hm f g) e) =
      gradedLineComp (add_zero n) (gradedLineTensorHom h' f (gradedLineTensorHom hm' g e))
        (gradedLineAssociator a b c) := by
  refine Subtype.ext ?_
  simp only [coe_gradedLineComp, coe_gradedLineTensorHom, coe_gradedLineAssociator, one_mul,
    mul_one]
  have key : gradedLineSign k (r * deg (a + b)) * gradedLineSign k (q * deg a) =
      gradedLineSign k (m' * deg a) * gradedLineSign k (r * deg b) := by
    rw [← gradedLineSign_add, ← gradedLineSign_add, map_add]
    congr 1
    subst hm'
    ring
  linear_combination (f * g * e : k) * key

/-- The symmetry axiom for the graded lines. -/
theorem gradedLineBraiding_comp_braiding (a b : M) :
    gradedLineComp (zero_add 0) (gradedLineBraiding b a) (gradedLineBraiding a b) =
      gradedLineId (k := k) (deg := deg) (a + b) := by
  refine Subtype.ext ?_
  simp only [coe_gradedLineComp, coe_gradedLineBraiding, coe_gradedLineId]
  rw [← gradedLineSign_add]
  exact gradedLineSign_of_even ⟨deg a * deg b, by ring⟩

/-- The symmetry isomorphisms of the graded lines are natural up to the Koszul sign. -/
theorem gradedLineBraiding_naturality {a a' b b' : M} {p q n : ℤ} (h : p + q = n)
    (h' : q + p = n) (f : gradedLineDeg k deg a a' p) (g : gradedLineDeg k deg b b' q) :
    gradedLineComp (zero_add n) (gradedLineBraiding a' b') (gradedLineTensorHom h f g) =
      (p * q).negOnePow •
        gradedLineComp (add_zero n) (gradedLineTensorHom h' g f) (gradedLineBraiding a b) := by
  refine Subtype.ext ?_
  rw [coe_negOnePow_smul]
  simp only [coe_gradedLineComp, coe_gradedLineTensorHom, coe_gradedLineBraiding]
  by_cases hp : p = deg a' - deg a
  · by_cases hq : q = deg b' - deg b
    · have key : gradedLineSign k (deg a' * deg b') * gradedLineSign k (q * deg a) =
          gradedLineSign k (p * q) *
            (gradedLineSign k (p * deg b) * gradedLineSign k (deg a * deg b)) := by
        rw [← gradedLineSign_add, ← gradedLineSign_add, ← gradedLineSign_add]
        refine gradedLineSign_congr ⟨q * deg a, ?_⟩
        subst hp hq
        ring
      linear_combination (f * g : k) * key
    · rw [g.2 hq]
      ring
  · rw [f.2 hp]
    ring

/-- The pentagon axiom for the graded lines. -/
theorem gradedLine_pentagon (a b c e : M) :
    gradedLineComp (zero_add 0) (gradedLineAssociator a b (c + e))
        (gradedLineAssociator (a + b) c e) =
      gradedLineComp (zero_add 0)
        (gradedLineTensorHom (zero_add 0) (gradedLineId a) (gradedLineAssociator b c e))
        (gradedLineComp (zero_add 0) (gradedLineAssociator (k := k) (deg := deg) a (b + c) e)
          (gradedLineTensorHom (zero_add 0) (gradedLineAssociator a b c) (gradedLineId e))) :=
  Subtype.ext (by simp)

/-- The hexagon axiom for the graded lines. -/
theorem gradedLine_hexagon (a b c : M) :
    gradedLineComp (zero_add 0) (gradedLineAssociator b c a)
        (gradedLineComp (zero_add 0) (gradedLineBraiding a (b + c))
          (gradedLineAssociator a b c)) =
      gradedLineComp (zero_add 0)
        (gradedLineTensorHom (zero_add 0) (gradedLineId b) (gradedLineBraiding a c))
        (gradedLineComp (zero_add 0) (gradedLineAssociator (k := k) (deg := deg) b a c)
          (gradedLineTensorHom (zero_add 0) (gradedLineBraiding a b) (gradedLineId c))) := by
  refine Subtype.ext ?_
  simp only [coe_gradedLineComp, coe_gradedLineTensorHom, coe_gradedLineAssociator,
    coe_gradedLineBraiding, coe_gradedLineId, one_mul, mul_one, zero_mul, gradedLineSign_zero]
  rw [← gradedLineSign_add, map_add]
  congr 1
  ring

end Tensor

end EnrichedDGCategory

end CategoryTheory
