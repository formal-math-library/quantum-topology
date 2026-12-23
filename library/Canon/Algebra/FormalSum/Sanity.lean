import Canon.Algebra.FormalSum
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Abel

/-!
# Tests for formal sums over a set

Freeness of `ℤ{L}` and `ℤ₊{L}` on the generators `{l}`, their comparison with Mathlib's free
abelian group `FreeAbelianGroup L` and with the sums `L →₀ ℕ` with natural coefficients, and
computed values.
-/

namespace IntFormalSum

variable {L : Type*}

/-- Sums are added coefficientwise. -/
theorem add_apply (x y : IntFormalSum L) (l : L) : (x + y) l = x l + y l :=
  rfl

/-- The coefficients of a generator: `1` at its own symbol, `0` elsewhere. -/
theorem gen_apply [DecidableEq L] (l m : L) : gen l m = if l = m then 1 else 0 := by
  simp [gen, Finsupp.single_apply]

/-- A formal sum has only finitely many non-zero coefficients. -/
theorem exists_finset_apply_eq_zero (x : IntFormalSum L) :
    ∃ s : Finset L, ∀ l, l ∉ s → x l = 0 :=
  ⟨x.support, fun _ hl => Finsupp.notMem_support_iff.1 hl⟩

/-- The multiple `n{l}` has coefficient `n` at `l` and `0` elsewhere. -/
theorem zsmul_gen (n : ℤ) (l : L) : n • gen l = Finsupp.single l n := by
  rw [gen, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every element is the finite sum of its coefficients times the generators. -/
theorem eq_sum_gen (x : IntFormalSum L) : x = ∑ l ∈ x.support, x l • gen l := by
  simp only [zsmul_gen]
  exact (Finsupp.sum_single x).symm

/-- Distinct symbols give distinct generators. -/
theorem gen_injective : Function.Injective (gen : L → IntFormalSum L) :=
  fun _ _ h => Finsupp.single_left_injective one_ne_zero h

/-- Every element has a negative: `ℤ{L}` is a group. -/
theorem exists_add_eq_zero (x : IntFormalSum L) : ∃ y : IntFormalSum L, x + y = 0 :=
  ⟨-x, add_neg_cancel x⟩

/-- A value: `{a} - {b} + {b} = {a}`. -/
theorem gen_sub_gen_add_gen (a b : L) : gen a - gen b + gen b = gen a :=
  sub_add_cancel _ _

/-- A value: `{a} + {b} + {a} = 2{a} + {b}`. -/
theorem gen_add_gen_add_gen (a b : L) : gen a + gen b + gen a = 2 • gen a + gen b := by
  rw [two_nsmul]
  abel

/-- A multiple `n{l}` of a generator is zero only for `n = 0`: the generators have infinite
order. -/
theorem zsmul_gen_eq_zero_iff (n : ℤ) (l : L) : n • gen l = 0 ↔ n = 0 := by
  rw [zsmul_gen, Finsupp.single_eq_zero]

/-- Freeness: every map from `L` to an abelian group extends in exactly one way to an additive
map on `ℤ{L}`. -/
theorem existsUnique_lift {G : Type*} [AddCommGroup G] (f : L → G) :
    ∃! φ : IntFormalSum L →+ G, ∀ l, φ (gen l) = f l := by
  refine ⟨Finsupp.liftAddHom fun l => (zmultiplesHom G) (f l), fun l => by simp [gen], ?_⟩
  intro φ hφ
  refine Finsupp.addHom_ext fun l n => ?_
  rw [← zsmul_gen, map_zsmul, map_zsmul, hφ]
  simp [gen]

/-- Comparison with Mathlib's free abelian group: under the standard isomorphism the generator
of `FreeAbelianGroup L` at `l` is `{l}`. -/
theorem equivFinsupp_of (l : L) :
    FreeAbelianGroup.equivFinsupp L (FreeAbelianGroup.of l) = gen l := by
  simp [gen]

/-- On the empty set the only formal sum is the empty one. -/
theorem subsingleton_of_isEmpty [IsEmpty L] : Subsingleton (IntFormalSum L) :=
  inferInstance

/-- On a one-element set, formal sums are the integers: `n ↦ n{∗}` is a bijection. -/
theorem bijective_zsmul_gen_unit : Function.Bijective fun n : ℤ => n • gen () := by
  refine ⟨fun m n h => ?_, fun x => ⟨x (), ?_⟩⟩
  · simp only [zsmul_gen] at h
    exact Finsupp.single_injective () h
  · simp only [zsmul_gen]
    ext
    simp

end IntFormalSum

namespace PosFormalSum

open IntFormalSum

variable {L : Type*}

/-- The generators lie in `ℤ₊{L}`. -/
theorem gen_mem (l : L) : gen l ∈ PosFormalSum L :=
  AddSubmonoid.subset_closure ⟨l, rfl⟩

/-- The elements of `ℤ₊{L}` are the formal sums all of whose coefficients are non-negative. -/
theorem mem_iff (x : IntFormalSum L) : x ∈ PosFormalSum L ↔ ∀ l, 0 ≤ x l := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      intro l
      classical
      rw [gen, Finsupp.single_apply]
      split_ifs <;> decide
    | zero => intro l; exact le_rfl
    | add y z _ _ hy hz => intro l; exact add_nonneg (hy l) (hz l)
  · intro hx
    rw [eq_sum_gen x]
    refine AddSubmonoid.sum_mem _ fun l _ => ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx l)
    rw [hn, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (gen_mem l) n

/-- The negative of a generator is not in `ℤ₊{L}`: it is a monoid and not a group. -/
theorem neg_gen_notMem (l : L) : -gen l ∉ PosFormalSum L := fun h => by
  have h1 := (mem_iff _).1 h l
  simp [gen] at h1

/-- A difference such as `{a} - 2{b}` with `a ≠ b` is not in `ℤ₊{L}`. -/
theorem gen_sub_two_gen_notMem {a b : L} (hab : a ≠ b) : gen a - 2 • gen b ∉ PosFormalSum L :=
  fun h => by
    have h1 := (mem_iff _).1 h b
    simp [gen, hab] at h1

/-- In `ℤ₊{L}` a sum of two elements vanishes only when both do. -/
theorem add_eq_zero_iff (x y : PosFormalSum L) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have key : ∀ l, (x : IntFormalSum L) l = 0 ∧ (y : IntFormalSum L) l = 0 := fun l => by
      have h1 : (x : IntFormalSum L) l + (y : IntFormalSum L) l = 0 :=
        DFunLike.congr_fun (congrArg Subtype.val h) l
      have hx := (mem_iff _).1 x.2 l
      have hy := (mem_iff _).1 y.2 l
      omega
    exact ⟨Subtype.ext (Finsupp.ext fun l => (key l).1),
      Subtype.ext (Finsupp.ext fun l => (key l).2)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The sums with natural coefficients, as elements of `ℤ₊{L}`. -/
noncomputable def ofNat : (L →₀ ℕ) →+ PosFormalSum L where
  toFun x := ⟨x.mapRange Nat.cast Nat.cast_zero, (mem_iff _).2 fun l => by simp⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by ext l; simp)

/-- Reading a natural coefficient as an integer is a bijection from the sums with natural
coefficients onto `ℤ₊{L}`: the latter is Mathlib's `L →₀ ℕ`. -/
theorem ofNat_bijective : Function.Bijective (ofNat : (L →₀ ℕ) → PosFormalSum L) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · ext l
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) l
    simpa [ofNat] using h1
  · refine ⟨(y : IntFormalSum L).mapRange Int.toNat rfl, Subtype.ext ?_⟩
    ext l
    have hy := (mem_iff _).1 y.2 l
    simp [ofNat, hy]

/-- Under this bijection the sum with coefficient `1` at `l` goes to the generator `{l}`. -/
theorem ofNat_single (l : L) : (ofNat (Finsupp.single l 1) : IntFormalSum L) = gen l := by
  simp [ofNat, gen]

/-- Freeness: every map from `L` to a commutative monoid extends in exactly one way to an
additive map on `ℤ₊{L}`. -/
theorem existsUnique_lift {M : Type*} [AddCommMonoid M] (f : L → M) :
    ∃! φ : PosFormalSum L →+ M, ∀ l, φ ⟨gen l, gen_mem l⟩ = f l := by
  have hgen : ∀ l, (⟨gen l, gen_mem l⟩ : PosFormalSum L) = ofNat (Finsupp.single l 1) :=
    fun l => Subtype.ext (ofNat_single l).symm
  let e : (L →₀ ℕ) ≃+ PosFormalSum L := AddEquiv.ofBijective ofNat ofNat_bijective
  refine ⟨(Finsupp.liftAddHom fun l => (multiplesHom M) (f l)).comp e.symm.toAddMonoidHom,
    fun l => ?_, fun φ hφ => ?_⟩
  · have h1 : e.symm ⟨gen l, gen_mem l⟩ = Finsupp.single l 1 := by
      rw [hgen l]
      exact e.symm_apply_apply _
    simp [h1]
  · have h2 : φ.comp e.toAddMonoidHom = Finsupp.liftAddHom fun l => (multiplesHom M) (f l) := by
      refine Finsupp.addHom_ext fun l n => ?_
      have hn : Finsupp.single l n = n • Finsupp.single l 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hn, map_nsmul, map_nsmul]
      have h3 : (φ.comp e.toAddMonoidHom) (Finsupp.single l 1) = f l := by
        rw [← hφ l, hgen l]
        rfl
      rw [h3]
      simp
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have h4 := DFunLike.congr_fun h2 x
    simpa using h4

/-- The total of the coefficients at `2{a} + 3{b}`: a value of the additive map on `ℤ₊{L}` with
`{l} ↦ 1`. -/
theorem degree_two_three (a b : L) (φ : PosFormalSum L →+ ℕ)
    (hφ : ∀ l, φ ⟨gen l, gen_mem l⟩ = 1) :
    φ (2 • ⟨gen a, gen_mem a⟩ + 3 • ⟨gen b, gen_mem b⟩) = 5 := by
  rw [map_add, map_nsmul, map_nsmul, hφ, hφ]
  rfl

end PosFormalSum
