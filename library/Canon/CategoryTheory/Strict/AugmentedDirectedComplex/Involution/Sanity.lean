import Canon.CategoryTheory.Strict.AugmentedDirectedComplex.Involution
import Mathlib.Algebra.Ring.Parity

open CategoryTheory

namespace AugmentedDirectedComplex.Sanity

/-- The groups of `λ(D⁰)`: `ℤ` in degree 0, zero above. -/
def pointX : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of ℤ
  | _ + 1 => AddCommGrpCat.of PUnit

/-- `ℕ ⊆ ℤ` as an additive submonoid: the basis monoid of `λ(D⁰)`. -/
def natSubmonoid : AddSubmonoid ℤ where
  carrier := {k : ℤ | 0 ≤ k}
  add_mem' {a b} ha hb := show (0 : ℤ) ≤ a + b from add_nonneg ha hb
  zero_mem' := show (0 : ℤ) ≤ 0 from le_rfl

/-- `λ(D⁰)`: `ℤ` in degree 0 with `ε = id` and `B_0 = ℕ`. -/
def point : AugmentedDirectedComplex where
  complex :=
    { X := pointX
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.comp_zero }
  augmentation := 𝟙 (AddCommGrpCat.of ℤ)
  d_comp_augmentation := Limits.zero_comp
  submonoid
    | 0 => natSubmonoid
    | _ + 1 => ⊥
  augmentation_nonneg := fun (_ : ℤ) hx => hx

/-- `λ(D¹) = S(λD⁰)`: two 0-cells `⊥, ⊤` and one 1-cell, the source's own `λ(D¹)` of
Definition A.3.1; `ℤ × ℤ` in degree 0 and `ℤ` in degree 1, so not the zero complex. -/
def diskOne : AugmentedDirectedComplex := point.suspension

/-- `λ(D²) = S(λD¹)`: two 0-cells, two parallel 1-cells, one 2-cell. -/
def diskTwo : AugmentedDirectedComplex := diskOne.suspension

/-- The zero augmented directed complex: `0` in every degree, `ε = 0`, `B = 0`. -/
def zeroComplex : AugmentedDirectedComplex where
  complex :=
    { X := fun _ => AddCommGrpCat.of PUnit
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.comp_zero }
  augmentation := 0
  d_comp_augmentation := Limits.comp_zero
  submonoid := fun _ => ⊥
  augmentation_nonneg := fun _ _ => show (0 : ℤ) ≤ 0 from le_rfl

/-- `op` reverses the 1-cell of `D¹`: in `(λD¹)^op` the generator has boundary `⊥ - ⊤`.
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
theorem op_diskOne_d_one : (diskOne.op.complex.d 1 0).hom (1 : ℤ) = ((1 : ℤ), (-1 : ℤ)) := by
  rfl

/-- `op` keeps the 2-cell of `D²`: in `(λD²)^op` the 2-cell has boundary `e₊ - e₋` as in `λD²`.
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
theorem op_diskTwo_d_two : (diskTwo.op.complex.d 2 1).hom (1 : ℤ) = ((-1 : ℤ), (1 : ℤ)) := by
  rfl

/-- `op` is an involution: `(A^op)^op` has the differentials of `A`.
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
theorem op_op_d (A : AugmentedDirectedComplex) (i j : ℕ) :
    A.op.op.complex.d i j = A.complex.d i j := by
  change ((-1 : ℤ) ^ i) • (((-1 : ℤ) ^ i) • A.complex.d i j) = _
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- `co` keeps the 1-cell of `D¹`: in `(λD¹)^co` the generator still has boundary `⊤ - ⊥`.
Catalogue: ht-con-co-involution-on-augmented-directed-complexes. -/
theorem co_diskOne_d_one : (diskOne.co.complex.d 1 0).hom (1 : ℤ) = ((-1 : ℤ), (1 : ℤ)) := by
  rfl

/-- `co` reverses the 2-cell of `D²`: in `(λD²)^co` the 2-cell has boundary `e₋ - e₊`.
Catalogue: ht-con-co-involution-on-augmented-directed-complexes. -/
theorem co_diskTwo_d_two : (diskTwo.co.complex.d 2 1).hom (1 : ℤ) = ((1 : ℤ), (-1 : ℤ)) := by
  rfl

/-- `op` keeps the augmentation and the submonoids of `λD¹`: `ε(⊥) = ε(⊤) = 1`, `⊥, ⊤ ∈ B_0`,
and the 1-cell (not its negative) is still the basis element of `B_1`.
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
theorem op_diskOne_data_unchanged :
    diskOne.op.augmentation.hom ((1 : ℤ), (0 : ℤ)) = 1 ∧
      diskOne.op.augmentation.hom ((0 : ℤ), (1 : ℤ)) = 1 ∧
      ((1 : ℤ), (0 : ℤ)) ∈ diskOne.op.submonoid 0 ∧
      ((0 : ℤ), (1 : ℤ)) ∈ diskOne.op.submonoid 0 ∧
      (1 : ℤ) ∈ diskOne.op.submonoid 1 ∧ (-1 : ℤ) ∉ diskOne.op.submonoid 1 :=
  ⟨rfl, rfl, show (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 from ⟨zero_le_one, le_rfl⟩,
    show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩,
    show (0 : ℤ) ≤ 1 from zero_le_one, fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by decide)⟩

/-- `co` keeps the augmentation and the submonoids of `λD¹`. In degree 0 this is the module's
decision that `ε` is not `∂_0`: `ε` is not negated (`ε(⊥) = ε(⊤) = 1`) and `B_0` still contains
`⊥` and `⊤`; in degree 1 the 1-cell (not its negative) is still the basis element of `B_1`.
Catalogue: ht-con-co-involution-on-augmented-directed-complexes. -/
theorem co_diskOne_data_unchanged :
    diskOne.co.augmentation.hom ((1 : ℤ), (0 : ℤ)) = 1 ∧
      diskOne.co.augmentation.hom ((0 : ℤ), (1 : ℤ)) = 1 ∧
      ((1 : ℤ), (0 : ℤ)) ∈ diskOne.co.submonoid 0 ∧
      ((0 : ℤ), (1 : ℤ)) ∈ diskOne.co.submonoid 0 ∧
      (1 : ℤ) ∈ diskOne.co.submonoid 1 ∧ (-1 : ℤ) ∉ diskOne.co.submonoid 1 :=
  ⟨rfl, rfl, show (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 from ⟨zero_le_one, le_rfl⟩,
    show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩,
    show (0 : ℤ) ≤ 1 from zero_le_one, fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by decide)⟩

/-- `S(λD⁰) = λD¹`: the 1-cell goes from `⊥` to `⊤`, and both 0-cells have augmentation 1.
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
theorem suspension_point :
    (point.suspension.complex.d 1 0).hom (1 : ℤ) = ((-1 : ℤ), (1 : ℤ)) ∧
      point.suspension.augmentation.hom ((1 : ℤ), (0 : ℤ)) = 1 ∧
      point.suspension.augmentation.hom ((0 : ℤ), (1 : ℤ)) = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The higher differentials of `S(A)` are those of `A`, with no sign: `∂_{n+2} = ∂_{n+1}`.
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
theorem suspension_d_succ_succ (A : AugmentedDirectedComplex) (n : ℕ) :
    A.suspension.complex.d (n + 2) (n + 1) = A.complex.d (n + 1) n :=
  rfl

/-- `B_0` of `S(A)` is `ℕ⊥ + ℕ⊤`: it contains `⊤` but not `⊤ - ⊥`, although `ε(⊤ - ⊥) = 0`.
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
theorem suspension_submonoid_zero (A : AugmentedDirectedComplex) :
    ((0 : ℤ), (1 : ℤ)) ∈ A.suspension.submonoid 0 ∧
      ((-1 : ℤ), (1 : ℤ)) ∉ A.suspension.submonoid 0 :=
  ⟨show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩,
    fun h => absurd (show (0 : ℤ) ≤ -1 ∧ (0 : ℤ) ≤ 1 from h).1 (by decide)⟩

/-- In `S(λD¹) = λD²` the 2-cell has boundary `e₊ - e₋`: the higher differential of `S(A)` is
that of `A` with no sign, so the 1-cell `e` of `λD¹` keeps its boundary `⊤ - ⊥ = (-1, 1)`.
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
theorem suspension_diskOne_d_two :
    (diskTwo.complex.d 2 1).hom (1 : ℤ) = ((-1 : ℤ), (1 : ℤ)) := by
  rfl

/-- The degenerate case `S(0) = λ(∂D¹)`: `ℤ⊥ ⊕ ℤ⊤` in degree 0 and `0` above, no 1-cell,
`ε(⊥) = ε(⊤) = 1`, and `B_0 = ℕ⊥ + ℕ⊤` (it contains `⊥` and `⊤` but not `⊤ - ⊥`).
Catalogue: ht-con-suspension-complex-of-an-augmented-directed-complex. -/
theorem suspension_zero :
    zeroComplex.suspension.complex.X 0 = AddCommGrpCat.of (ℤ × ℤ) ∧
      (∀ n, Subsingleton (zeroComplex.suspension.complex.X (n + 1))) ∧
      zeroComplex.suspension.complex.d 1 0 = 0 ∧
      zeroComplex.suspension.augmentation.hom ((1 : ℤ), (0 : ℤ)) = 1 ∧
      zeroComplex.suspension.augmentation.hom ((0 : ℤ), (1 : ℤ)) = 1 ∧
      ((1 : ℤ), (0 : ℤ)) ∈ zeroComplex.suspension.submonoid 0 ∧
      ((0 : ℤ), (1 : ℤ)) ∈ zeroComplex.suspension.submonoid 0 ∧
      ((-1 : ℤ), (1 : ℤ)) ∉ zeroComplex.suspension.submonoid 0 :=
  ⟨rfl, fun _ => show Subsingleton PUnit from inferInstance,
    AddCommGrpCat.ext fun (_ : PUnit) => rfl, rfl, rfl,
    show (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 from ⟨zero_le_one, le_rfl⟩,
    show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩,
    fun h => absurd (show (0 : ℤ) ≤ -1 ∧ (0 : ℤ) ≤ 1 from h).1 (by decide)⟩

/-- In `S̄(λD⁰)` the 1-cell still goes from `⊥` to `⊤`.
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_point_d_one :
    (point.coSuspension.complex.d 1 0).hom (1 : ℤ) = ((-1 : ℤ), (1 : ℤ)) := by
  rfl

/-- `S̄(A)` reverses every cell coming from `A`: `∂_{n+2} = -∂_{n+1}`.
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_d_succ_succ (A : AugmentedDirectedComplex) (n : ℕ) :
    A.coSuspension.complex.d (n + 2) (n + 1) = -A.complex.d (n + 1) n := by
  change ((-1 : ℤ) ^ (n + 2 + 1)) • (((-1 : ℤ) ^ (n + 1 + 1)) • A.complex.d (n + 1) n) = _
  rw [smul_smul, ← pow_add, Odd.neg_one_pow ⟨n + 2, by omega⟩, neg_one_smul]

/-- In `S̄(λD¹)` the 2-cell coming from the 1-cell of `λD¹` is reversed: its boundary is
`e₋ - e₊ = (1, -1)`, where in `S(λD¹) = λD²` it is `e₊ - e₋`.
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_diskOne_d_two :
    (diskOne.coSuspension.complex.d 2 1).hom (1 : ℤ) = ((1 : ℤ), (-1 : ℤ)) := by
  rfl

/-- In `S̄(λD¹)` the two 1-cells still run from `⊥` to `⊤`: each has boundary `⊤ - ⊥`.
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_diskOne_d_one :
    (diskOne.coSuspension.complex.d 1 0).hom ((1 : ℤ), (0 : ℤ)) = ((-1 : ℤ), (1 : ℤ)) ∧
      (diskOne.coSuspension.complex.d 1 0).hom ((0 : ℤ), (1 : ℤ)) = ((-1 : ℤ), (1 : ℤ)) := by
  exact ⟨rfl, rfl⟩

/-- The degenerate case `S̄(0) = λ(∂D¹)`: `ℤ⊥ ⊕ ℤ⊤` in degree 0 and `0` above, no 1-cell,
`ε(⊥) = ε(⊤) = 1`, and `B_0 = ℕ⊥ + ℕ⊤` (it contains `⊥` and `⊤` but not `⊤ - ⊥`).
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_zero :
    zeroComplex.coSuspension.complex.X 0 = AddCommGrpCat.of (ℤ × ℤ) ∧
      (∀ n, Subsingleton (zeroComplex.coSuspension.complex.X (n + 1))) ∧
      zeroComplex.coSuspension.complex.d 1 0 = 0 ∧
      zeroComplex.coSuspension.augmentation.hom ((1 : ℤ), (0 : ℤ)) = 1 ∧
      zeroComplex.coSuspension.augmentation.hom ((0 : ℤ), (1 : ℤ)) = 1 ∧
      ((1 : ℤ), (0 : ℤ)) ∈ zeroComplex.coSuspension.submonoid 0 ∧
      ((0 : ℤ), (1 : ℤ)) ∈ zeroComplex.coSuspension.submonoid 0 ∧
      ((-1 : ℤ), (1 : ℤ)) ∉ zeroComplex.coSuspension.submonoid 0 :=
  ⟨rfl, fun _ => show Subsingleton PUnit from inferInstance,
    AddCommGrpCat.ext fun (_ : PUnit) => rfl, rfl, rfl,
    show (0 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0 from ⟨zero_le_one, le_rfl⟩,
    show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 from ⟨le_rfl, zero_le_one⟩,
    fun h => absurd (show (0 : ℤ) ≤ -1 ∧ (0 : ℤ) ≤ 1 from h).1 (by decide)⟩

/-- Degree-wise components of the source-face inclusion `λD¹ → λD²`: the identity on the
0-cells `ℤ⊥ ⊕ ℤ⊤`, the 1-cell `e` of `λD¹` onto the source 1-cell `e₋ = (1, 0)` of `λD²`, zero
above (where `λD¹` vanishes). -/
def sourceFaceF : ∀ n, diskOne.complex.X n ⟶ diskTwo.complex.X n
  | 0 => 𝟙 (AddCommGrpCat.of (ℤ × ℤ))
  | 1 => AddCommGrpCat.ofHom (AddMonoidHom.inl ℤ ℤ)
  | _ + 2 => 0

/-- The source-face inclusion `λD¹ → λD²` of the globes, a map of augmented directed complexes
that is injective and nonzero in degrees 0 and 1. -/
def inhabitant_Hom : AugmentedDirectedComplex.Hom diskOne diskTwo where
  hom :=
    { f := sourceFaceF
      comm' := by
        rintro i j (rfl : j + 1 = i)
        rcases j with _ | j
        · refine AddCommGrpCat.ext fun (k : ℤ) => ?_
          show ((-(k + 0), k + 0) : ℤ × ℤ) = (-k, k)
          rw [add_zero]
        · exact AddCommGrpCat.ext fun (x : PUnit) => (map_zero _).trans (map_zero _).symm }
  comp_augmentation := Category.id_comp _
  map_submonoid
    | 0, _, hx => hx
    | 1, (k : ℤ), hk => show 0 ≤ k ∧ (0 : ℤ) ≤ 0 from ⟨hk, le_rfl⟩
    | _ + 2, _, _ => zero_mem _

/-- The basis submonoid of `λD¹` in degree 1 is `ℕ`, not a subgroup: it contains the 1-cell but
not its negative.
Catalogue: ht-def-augmented-directed-complex. -/
theorem diskOne_submonoid_one :
    (1 : ℤ) ∈ diskOne.submonoid 1 ∧ (-1 : ℤ) ∉ diskOne.submonoid 1 :=
  ⟨show (0 : ℤ) ≤ 1 from zero_le_one, fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by decide)⟩

/-- Degree-wise components of the reversal of `λD¹`: the swap `⊥ ↔ ⊤` on the 0-cells and
`k ↦ -k` on the 1-cell. -/
def reverseF : ∀ n, diskOne.complex.X n ⟶ diskOne.complex.X n
  | 0 => AddCommGrpCat.ofHom ((AddMonoidHom.snd ℤ ℤ).prod (AddMonoidHom.fst ℤ ℤ))
  | 1 => AddCommGrpCat.ofHom (-AddMonoidHom.id ℤ)
  | _ + 2 => 0

/-- The reversal of `λD¹` is a chain map commuting with `ε` that sends the 1-cell to its
negative, yet no map of augmented directed complexes `λD¹ ⟶ λD¹` does so: preserving `B` is a
genuine constraint beyond being a map of augmented chain complexes.
Catalogue: ht-def-augmented-directed-complex. -/
theorem reverse_not_hom :
    (∃ g : diskOne.complex ⟶ diskOne.complex,
        g.f 0 ≫ diskOne.augmentation = diskOne.augmentation ∧ (g.f 1).hom (1 : ℤ) = (-1 : ℤ)) ∧
      ¬ ∃ f : diskOne ⟶ diskOne, (f.hom.f 1).hom (1 : ℤ) = (-1 : ℤ) := by
  refine ⟨⟨{ f := reverseF, comm' := ?_ }, ?_, rfl⟩, ?_⟩
  · rintro i j (rfl : j + 1 = i)
    rcases j with _ | j
    · refine AddCommGrpCat.ext fun (k : ℤ) => ?_
      show ((-(-k), -k) : ℤ × ℤ) = (k, -k)
      simp
    · exact AddCommGrpCat.ext fun (x : PUnit) => (map_zero _).trans (map_zero _).symm
  · refine AddCommGrpCat.ext fun (p : ℤ × ℤ) => ?_
    show p.2 + p.1 = p.1 + p.2
    exact add_comm _ _
  · rintro ⟨f, hf⟩
    have h := f.map_submonoid 1 (1 : ℤ) (show (0 : ℤ) ≤ 1 from zero_le_one)
    rw [hf] at h
    exact absurd (show (0 : ℤ) ≤ -1 from h) (by decide)

end AugmentedDirectedComplex.Sanity

namespace AugmentedDirectedComplex.Sanity

/-- `op` keeps every 2-cell: `∂_2` of `A^op` is `∂_2` of `A` (the sign `(-1)^2` is `1`); the
general form of `op_diskTwo_d_two`, stated over all `A`.
Catalogue: ht-con-op-involution-on-augmented-directed-complexes. -/
theorem op_d_two (A : AugmentedDirectedComplex) : A.op.complex.d 2 1 = A.complex.d 2 1 := by
  change ((-1 : ℤ) ^ 2) • A.complex.d 2 1 = _
  rw [neg_one_sq, one_smul]

/-- In `S̄(A)` the 1-cells coming from the 0-cells of `A` still run from `⊥` to `⊤`:
`∂_1 a = ε(a)(⊤ - ⊥)`, as in `S(A)`; the general form of `coSuspension_point_d_one`, stated over
all `A`.
Catalogue: ht-con-co-suspension-complex-of-an-augmented-directed-complex. -/
theorem coSuspension_d_one (A : AugmentedDirectedComplex) :
    A.coSuspension.complex.d 1 0 = A.augmentation ≫ suspensionBoundary := by
  change ((-1 : ℤ) ^ (1 + 1)) • (A.augmentation ≫ suspensionBoundary) = _
  rw [neg_one_sq, one_smul]

end AugmentedDirectedComplex.Sanity
