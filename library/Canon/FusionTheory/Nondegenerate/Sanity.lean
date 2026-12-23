/-
Tests for nondegenerate braidings of fusion theories.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.FusionTheory.Braiding.Sanity
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.FusionTheory.PointedBraiding
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for nondegenerate braidings

The semions and the Fibonacci anyons are modular, and so is the trivial theory. The group of
order two with trivial associativity relations and the fermionic exchange `-1` is a unitary
premodular theory that is degenerate: the fermion has trivial monodromy with everything,
although its exchange with itself is not trivial. The toric code is modular, although a charge
has trivial monodromy with itself: what detects it is a flux. With one more boson, which nothing
detects, it is degenerate.

A braiding is nondegenerate exactly when its S-matrix is unitary, and the order of the two
exchanges in a monodromy does not matter.
-/

namespace FusionTheory

open Matrix Complex

namespace NondegenerateTest

/-- The trivial theory is modular for every braiding. -/
theorem isNondegenerate_trivial (B : trivial.Braiding) : B.IsNondegenerate :=
  fun x hx => absurd (Subsingleton.elim x _) hx

/-- Every braiding of the semions is nondegenerate: two semions have monodromy `-1`. -/
theorem isNondegenerate_semion (B : semion.Braiding) : B.IsNondegenerate := by
  intro x hx
  obtain rfl : x = -1 := (Int.units_eq_one_or x).resolve_left hx
  refine ⟨-1, 1, fun h => ?_⟩
  have e := congrFun (congrFun h (BraidingTest.semionVertex (by decide)))
    (BraidingTest.semionVertex (by decide))
  have : Unique (semion.V (-1) (-1) 1) :=
    ⟨⟨BraidingTest.semionVertex (by decide)⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at e
  change B.R (-1) (-1) 1 (BraidingTest.semionVertex (by decide))
      (BraidingTest.semionVertex (by decide)) *
    B.R (-1) (-1) 1 (BraidingTest.semionVertex (by decide))
      (BraidingTest.semionVertex (by decide)) = 1 at e
  rcases BraidingTest.exchange_semion B with hR | hR <;> rw [hR] at e <;>
    norm_num [Complex.ext_iff] at e

/-- The Fibonacci anyons with their standard braiding are modular. -/
theorem exists_isNondegenerate_fibonacci :
    ∃ B : fibonacci.Braiding, (∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) ∧
      B.IsNondegenerate := by
  obtain ⟨B, hB, -⟩ := BraidingTest.exists_braiding_fibonacci
  refine ⟨B, hB, fun x hx => ?_⟩
  obtain rfl : x = true := by
    cases x
    · exact absurd rfl hx
    · rfl
  refine ⟨true, false, fun h => ?_⟩
  let v : fibonacci.V true true false := ⟨show Anyon.fibN true true false by decide⟩
  have e := congrFun (congrFun h v) v
  have : Unique (fibonacci.V true true false) := ⟨⟨v⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq, hB, hB, Anyon.fibR,
    if_pos (by decide), if_pos (by decide), if_pos rfl, ← Complex.exp_add,
    Complex.exp_eq_one_iff] at e
  obtain ⟨n, hn⟩ := e
  have h2 := congrArg Complex.im hn
  simp at h2
  have h3 : (n : ℝ) * 5 = -4 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have h4 : n * 5 = -4 := by exact_mod_cast h3
  omega

/-- The phase with which two labels of the group of order two are exchanged in the theory of a
fermion: `-1` for two fermions and `1` otherwise. -/
def fermionPhase (a b : ℤˣ) : ℂ :=
  if a = -1 ∧ b = -1 then -1 else 1

theorem fermionPhase_mul (x y z : ℤˣ) :
    fermionPhase x y * fermionPhase x z = fermionPhase x (y * z) ∧
      star (fermionPhase y x) * star (fermionPhase z x) = star (fermionPhase (y * z) x) := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num +decide [fermionPhase]

theorem sum_pointed {a b c : ℤˣ} (h : a * b = c) (f : (pointed ℤˣ).V a b c → ℂ) :
    ∑ i, f i = f ⟨h⟩ :=
  Fintype.sum_eq_single _ fun i hi => absurd (Subsingleton.elim (α := PLift _) i _) hi

/-- The fermion: the group of order two with trivial associativity relations has a braiding in
which two fermions are exchanged with the phase `-1`. It is degenerate. -/
theorem exists_fermion_not_isNondegenerate :
    ∃ B : (pointed ℤˣ).Braiding,
      (∀ a b c i j, B.R a b c i j = fermionPhase a b) ∧ ¬ B.IsNondegenerate := by
  have hone : ∀ a b, fermionPhase a b * star (fermionPhase a b) = 1 ∧
      fermionPhase a b * fermionPhase b a = 1 := by
    intro a b
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> norm_num +decide [fermionPhase]
  let B : (pointed ℤˣ).Braiding :=
    { R := fun a b _ => Matrix.of fun _ _ => fermionPhase a b
      R_mul_conjTranspose := fun a b c => Matrix.ext fun i j => by
        obtain ⟨h⟩ := i
        obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
        refine Matrix.mul_apply.trans ?_
        rw [sum_pointed ((mul_comm b a).trans h)]
        exact (hone a b).1.trans (Matrix.one_apply_eq _).symm
      conjTranspose_mul_R := fun a b c => Matrix.ext fun i j => by
        obtain ⟨h⟩ := i
        obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
        refine Matrix.mul_apply.trans ?_
        rw [sum_pointed ((mul_comm a b).trans h)]
        exact ((mul_comm _ _).trans (hone a b).1).trans (Matrix.one_apply_eq _).symm
      hexagon := by
        rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
        rw [sum_pointed ((mul_comm y x).trans h1), sum_pointed ((mul_comm x z).trans h4),
          Fintype.sum_eq_single (y * z) fun r hr => ?_]
        · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
          rw [sum_pointed hx, sum_pointed rfl, sum_pointed ((mul_comm _ x).trans hx)]
          change fermionPhase x y * 1 * fermionPhase x z = 1 * fermionPhase x (y * z) * 1
          simp only [mul_one, one_mul, (fermionPhase_mul x y z).1]
        · exact Finset.sum_eq_zero fun _ _ => by
            have : IsEmpty ((pointed ℤˣ).V y z r) := ⟨fun g => hr g.down.symm⟩
            exact Fintype.sum_empty _
      hexagon_clockwise := by
        rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
        rw [sum_pointed ((mul_comm y x).trans h1), sum_pointed ((mul_comm x z).trans h4),
          Fintype.sum_eq_single (y * z) fun r hr => ?_]
        · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
          rw [sum_pointed hx, sum_pointed rfl, sum_pointed ((mul_comm _ x).trans hx)]
          change star (fermionPhase y x) * 1 * star (fermionPhase z x) =
            1 * star (fermionPhase (y * z) x) * 1
          simp only [mul_one, one_mul, (fermionPhase_mul x y z).2]
        · exact Finset.sum_eq_zero fun _ _ => by
            have : IsEmpty ((pointed ℤˣ).V y z r) := ⟨fun g => hr g.down.symm⟩
            exact Fintype.sum_empty _ }
  refine ⟨B, fun _ _ _ _ _ => rfl, fun h => ?_⟩
  obtain ⟨a, c, hac⟩ := h (-1) (by decide)
  refine hac (Matrix.ext fun i j => ?_)
  obtain ⟨h⟩ := i
  obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
  refine Matrix.mul_apply.trans ?_
  rw [sum_pointed ((mul_comm a _).trans h)]
  exact (hone (-1) a).2.trans (Matrix.one_apply_eq _).symm

/-- The phase of the toric code on `e ^ a₁ m ^ a₂` and `e ^ b₁ m ^ b₂`: `-1` when the first
holds a flux and the second a charge. -/
def toricPhase (a b : ℤˣ × ℤˣ) : ℂ :=
  if a.2 = -1 ∧ b.1 = -1 then -1 else 1

theorem toricPhase_mul_star (a b : ℤˣ × ℤˣ) : toricPhase a b * star (toricPhase a b) = 1 := by
  unfold toricPhase; split_ifs <;> norm_num

theorem toricPhase_mul_right (x y z : ℤˣ × ℤˣ) :
    toricPhase x y * toricPhase x z = toricPhase x (y * z) := by
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ := x, y, z
  rcases Int.units_eq_one_or x₂ with rfl | rfl <;> rcases Int.units_eq_one_or y₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or z₁ with rfl | rfl <;> norm_num +decide [toricPhase]

theorem toricPhase_mul_left (x y z : ℤˣ × ℤˣ) :
    toricPhase y x * toricPhase z x = toricPhase (y * z) x := by
  obtain ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩ := x, y, z
  rcases Int.units_eq_one_or x₁ with rfl | rfl <;> rcases Int.units_eq_one_or y₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or z₂ with rfl | rfl <;> norm_num +decide [toricPhase]

/-- The toric code is modular, and a charge has trivial monodromy with itself. -/
theorem exists_isNondegenerate_toricCode :
    ∃ B : (pointed (ℤˣ × ℤˣ)).Braiding,
      (∀ a b c i j, B.R a b c i j = toricPhase a b) ∧
        (∀ c, B.R (-1, 1) (-1, 1) c * B.R (-1, 1) (-1, 1) c = 1) ∧ B.IsNondegenerate := by
  refine ⟨pointedBraiding toricPhase toricPhase_mul_star toricPhase_mul_right toricPhase_mul_left,
    fun _ _ _ _ _ => rfl, fun c => Matrix.ext fun i j => ?_, fun x hx => ?_⟩
  · obtain ⟨h⟩ := i
    obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
    refine Matrix.mul_apply.trans ?_
    rw [sum_V_pointed h]
    refine Eq.trans ?_ (Matrix.one_apply_eq _).symm
    change toricPhase (-1, 1) (-1, 1) * toricPhase (-1, 1) (-1, 1) = 1
    norm_num +decide [toricPhase]
  · obtain ⟨x₁, x₂⟩ := x
    rcases Int.units_eq_one_or x₁ with rfl | rfl
    · rcases Int.units_eq_one_or x₂ with rfl | rfl
      · exact absurd rfl hx
      · exact ⟨(-1, 1), _, monodromy_pointedBraiding_ne_one (by norm_num +decide [toricPhase])⟩
    · exact ⟨(1, -1), _, monodromy_pointedBraiding_ne_one (by
        rcases Int.units_eq_one_or x₂ with rfl | rfl <;> norm_num +decide [toricPhase])⟩

/-- The toric code with one more boson, which nothing detects, is not modular, although a flux has a
nontrivial monodromy with a charge. -/
theorem exists_monodromy_ne_one_not_isNondegenerate :
    ∃ B : (pointed (ℤˣ × ℤˣ × ℤˣ)).Braiding,
      (∀ a b c i j, B.R a b c i j = toricPhase (a.1, a.2.1) (b.1, b.2.1)) ∧
        (∃ a b c, B.R a b c * B.R b a c ≠ 1) ∧ ¬ B.IsNondegenerate := by
  refine ⟨pointedBraiding (fun a b => toricPhase (a.1, a.2.1) (b.1, b.2.1))
    (fun _ _ => toricPhase_mul_star _ _) (fun _ _ _ => toricPhase_mul_right _ _ _)
    (fun _ _ _ => toricPhase_mul_left _ _ _), fun _ _ _ _ _ => rfl, ⟨(1, -1, 1), (-1, 1, 1), _,
      monodromy_pointedBraiding_ne_one (by norm_num +decide [toricPhase])⟩, fun h => ?_⟩
  obtain ⟨a, c, hac⟩ := h (1, 1, -1) (fun h => absurd (congrArg (·.2.2) h) (by decide))
  refine hac (Matrix.ext fun i j => ?_)
  obtain ⟨h⟩ := i
  obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
  refine Matrix.mul_apply.trans ?_
  rw [sum_V_pointed ((mul_comm a _).trans h)]
  refine Eq.trans ?_ (Matrix.one_apply_eq _).symm
  change toricPhase (1, 1) (a.1, a.2.1) * toricPhase (a.1, a.2.1) (1, 1) = 1
  norm_num +decide [toricPhase]

section SMatrix

open LatticeConjectures

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The order of the two exchanges does not matter. -/
theorem isNondegenerate_iff_exchanges (B : T.Braiding) :
    B.IsNondegenerate ↔ ∀ x, x ≠ T.one → ∃ a c, B.R a x c * B.R x a c ≠ 1 := by
  have h : ∀ a b c, B.R a b c * B.R b a c = 1 → B.R b a c * B.R a b c = 1 := fun a b c e => by
    have e' : B.R b a c = (B.R a b c)ᴴ := by
      rw [← Matrix.one_mul (B.R b a c), ← B.conjTranspose_mul_R a b c, Matrix.mul_assoc, e,
        Matrix.mul_one]
    rw [e', B.conjTranspose_mul_R]
  exact forall₂_congr fun x _ => exists₂_congr fun a c => not_congr ⟨h x a c, h a x c⟩

/-- The S-matrix of a braiding: the trace of the monodromy of `a` and the antiparticle of `b`,
each channel weighted by its dimension, over the total dimension. -/
noncomputable def sMatrix (B : T.Braiding) : Matrix M M ℂ :=
  Matrix.of fun a b => ((√(∑ x, T.qdim x ^ 2) : ℝ) : ℂ)⁻¹ *
    ∑ c, (T.qdim c : ℂ) * (B.R a (T.dual b) c * B.R (T.dual b) a c).trace

/-- The entries of the S-matrix in terms of the characters of the fusion rules. -/
theorem sMatrix_apply (B : T.Braiding) (a b : M) :
    sMatrix B a b = ((√(∑ x, T.qdim x ^ 2) : ℝ) : ℂ)⁻¹ * (T.qdim a * hopfChar B a (T.dual b)) := by
  have ha : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  rw [sMatrix, Matrix.of_apply, hopfChar, mul_inv_cancel_left₀ ha]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [B.R_mul_R, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, monodromyPhase]
  ring

/-- The value of the Hopf link of two labels does not depend on their order. -/
theorem qdim_mul_hopfChar_comm (B : T.Braiding) (a b : M) :
    (T.qdim a : ℂ) * hopfChar B a b = T.qdim b * hopfChar B b a := by
  have ha : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  have hb : (T.qdim b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos b).ne'
  rw [hopfChar, hopfChar, mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ hb]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_V_comm B a b c, monodromyPhase, monodromyPhase, mul_comm (T.topologicalSpin B a)]

/-- A character of the fusion rules takes conjugate values on a label and on its antiparticle. -/
theorem hopfChar_dual (B : T.Braiding) (x a : M) :
    hopfChar B x (T.dual a) = star (hopfChar B x a) := by
  have h1 : hopfChar B x T.one = 1 := by
    have hx : (T.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos x).ne'
    refine mul_left_cancel₀ hx ?_
    rw [qdim_mul_hopfChar_comm, hopfChar_one, BraidingTest.qdim_vacuum, Complex.ofReal_one,
      one_mul, mul_one]
  have hpos : ∑ b, hopfChar B x b * star (hopfChar B x b) ≠ 0 := by
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum]
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one ?_))
    calc (1 : ℝ) = Complex.normSq (hopfChar B x T.one) := by rw [h1, map_one]
      _ ≤ _ := Finset.single_le_sum (f := fun b => Complex.normSq (hopfChar B x b))
        (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ T.one)
  refine mul_right_cancel₀ hpos ?_
  calc hopfChar B x (T.dual a) * ∑ b, hopfChar B x b * star (hopfChar B x b)
      = ∑ b, ∑ r, (Fintype.card (T.V a r b) : ℂ) * hopfChar B x r * star (hopfChar B x b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, hopfChar_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [T.card_V_dual_left a r b]
    _ = ∑ r, hopfChar B x r * star (hopfChar B x a * hopfChar B x r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hopfChar_mul, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', star_natCast]
        ring
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [star_mul']; ring

/-- Kitaev's Theorem E.12 for the vacuum, and its converse: a braiding is nondegenerate exactly
when its S-matrix is unitary. -/
theorem isNondegenerate_iff_sMatrix (B : T.Braiding) :
    B.IsNondegenerate ↔ sMatrix B ∈ unitaryGroup M ℂ := by
  have hD : 0 < ∑ a, T.qdim a ^ 2 :=
    Finset.sum_pos (fun a _ => pow_pos (T.qdim_pos a) 2) ⟨T.one, Finset.mem_univ _⟩
  set D : ℂ := ((√(∑ x, T.qdim x ^ 2) : ℝ) : ℂ)
  have hD2 : D * D = ((∑ x, T.qdim x ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD.le]
  have hD0 : D ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hD)
  have hsD : star D = D := Complex.conj_ofReal _
  have hmul : ∀ x y, (sMatrix B * star (sMatrix B)) x y = (D * D)⁻¹ *
      ∑ b, T.qdim x * hopfChar B x b * star (T.qdim y * hopfChar B y b) := by
    intro x y
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.ofBijective T.dual (Function.Involutive.bijective T.dual_dual))
      _ _ fun b => ?_
    rw [Matrix.star_apply, sMatrix_apply, sMatrix_apply, star_mul', star_inv₀, hsD, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  rw [mem_unitaryGroup_iff]
  constructor
  · intro h
    ext x y
    rw [hmul, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hD0 hD0), hD2]
    have hcard : (Fintype.card (T.V x (T.dual y) T.one) : ℂ) = (1 : Matrix M M ℂ) x y := by
      rw [T.card_V_dual_left]
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.one_apply_eq, Fintype.card_eq_one_iff.mpr ⟨T.unitL _, T.unitL_unique _⟩,
          Nat.cast_one]
      · have : IsEmpty (T.V (T.dual x) T.one (T.dual y)) := ⟨fun v => hxy (by
          rw [← T.dual_dual x, T.vacuum_right _ _ v, T.dual_dual])⟩
        rw [Matrix.one_apply_ne hxy, Fintype.card_eq_zero, Nat.cast_zero]
    calc ∑ b, T.qdim x * hopfChar B x b * star (T.qdim y * hopfChar B y b)
        = ∑ b, ∑ r, (Fintype.card (T.V x (T.dual y) r) : ℂ) *
            (T.qdim r * (T.qdim b * hopfChar B r b)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [qdim_mul_hopfChar_comm B x, qdim_mul_hopfChar_comm B y, star_mul',
            ← hopfChar_dual, show star (T.qdim b : ℂ) = T.qdim b from Complex.conj_ofReal _,
            mul_mul_mul_comm, hopfChar_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have e := qdim_mul_hopfChar_comm B b r
          linear_combination (T.qdim b : ℂ) * (Fintype.card (T.V x (T.dual y) r) : ℂ) * e
      _ = ∑ r, (Fintype.card (T.V x (T.dual y) r) : ℂ) * (T.qdim r *
            if r = T.one then ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => by
            rw [← sum_qdim_mul_hopfChar B h, Finset.mul_sum, Finset.mul_sum]
      _ = _ := by
          rw [Fintype.sum_eq_single T.one fun r hr => by rw [if_neg hr, mul_zero, mul_zero],
            if_pos rfl, BraidingTest.qdim_vacuum, Complex.ofReal_one, one_mul, hcard, mul_comm]
          simp only [sq]
  · intro h x hx
    by_contra! hc
    have hx1 : ∀ b, (T.qdim x : ℂ) * hopfChar B x b = T.qdim x * T.qdim b := fun b => by
      have hx0 : (T.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos x).ne'
      rw [hopfChar, mul_inv_cancel_left₀ hx0, ← Complex.ofReal_mul, ← T.sum_card_V_mul_qdim,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases isEmpty_or_nonempty (T.V x b c) with
      | inl he => simp
      | inr hne =>
        obtain ⟨v⟩ := hne
        have e := congrFun (congrFun ((B.R_mul_R x b c).symm.trans (hc b c)) v) v
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
        rw [monodromyPhase, e, mul_one, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h0 := congrFun (congrFun h x) T.one
    rw [hmul, Matrix.one_apply_ne hx] at h0
    have hone : (T.qdim T.one : ℂ) = 1 := by
      rw [BraidingTest.qdim_vacuum, Complex.ofReal_one]
    simp only [hx1, hopfChar_one, hone, one_mul, Complex.star_def, Complex.conj_ofReal, mul_assoc,
      ← Finset.mul_sum] at h0
    refine (mul_ne_zero (inv_ne_zero (mul_ne_zero hD0 hD0))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (T.qdim_pos x).ne') ?_)) h0
    have e : ∑ i, (T.qdim i : ℂ) * T.qdim i = D * D := by
      rw [hD2]
      push_cast
      simp only [sq]
    exact e ▸ mul_ne_zero hD0 hD0

end SMatrix

end NondegenerateTest

end FusionTheory
