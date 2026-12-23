import Canon.Lemmas.BMW.Family
import Canon.Lemmas.BMW.SiteMatrix
import Mathlib.Data.Complex.Basic

/-!
# Symmetric braiding data over the complex numbers

A braiding datum of Birman–Murakami–Wenzl type over the complex numbers is *symmetric* for a
positive weight `w` on its index type when its parameters and charges are positive real
numbers, its braiding, cup and cap have real entries, the braiding is self-adjoint for the
weights `w c * w e` on the tensor square, and the cap is the cup with its indices lowered by
the weights. For such a datum the braiding operators and the cup–cap operators on the tensor
powers are self-adjoint for the positive definite Hermitian form in which the tensor basis is
orthogonal and a basis tensor has the product of the weights of its letters as its square norm.

* `BMW.Datum.IsSymmetric`: the property;
* `BMW.Datum.IsSymmetric.extend`, `BMW.Datum.IsSymmetric.iter`: it passes to the one-step
  extension, the new lowest index getting the weight `a q` and the new highest the weight `1`,
  and hence to the iterated extensions;
* `BMW.Datum.exists_isSymmetric_unit_iter`: the iterated extensions of the trivial datum with a
  positive real parameter, the data of the vector representations of the odd orthogonal
  quantum groups, are symmetric;
* `BMW.Datum.IsSymmetric.matX_symm`: the self-adjointness of the matrix of the braiding.
-/

namespace BMW

namespace Datum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A braiding datum over the complex numbers is symmetric for a weight `w` on its index type
when its parameters `q`, `a` and its charges are positive real numbers, the weights are
positive, the entries of the braiding, of the cup and of the cap are real, the braiding is
self-adjoint for the form on the tensor square with the weights `w c * w e`, and the cap is
the cup with the indices lowered by the weights. -/
structure IsSymmetric (d : Datum ℂ ℂ ι) (w : ι → ℝ) : Prop where
  /-- The quantum parameter is a positive real number. -/
  q_pos : ∃ r : ℝ, 0 < r ∧ d.q = (r : ℂ)
  /-- The twist parameter is a positive real number. -/
  a_pos : ∃ r : ℝ, 0 < r ∧ d.a = (r : ℂ)
  /-- The weights are positive. -/
  w_pos : ∀ i, 0 < w i
  /-- The charges are positive real numbers. -/
  μ_pos : ∀ i, ∃ r : ℝ, 0 < r ∧ d.μ i = (r : ℂ)
  /-- The entries of the braiding are real. -/
  conj_X : ∀ c e a b, starRingEnd ℂ (d.X c e a b) = d.X c e a b
  /-- The entries of the cup are real. -/
  conj_C : ∀ i j, starRingEnd ℂ (d.C i j) = d.C i j
  /-- The entries of the cap are real. -/
  conj_D : ∀ i j, starRingEnd ℂ (d.D i j) = d.D i j
  /-- The braiding is self-adjoint for the weights. -/
  X_symm : ∀ c e a b,
    ((w c * w e : ℝ) : ℂ) * d.X c e a b = ((w a * w b : ℝ) : ℂ) * d.X a b c e
  /-- The cap is the cup with its indices lowered by the weights. -/
  C_eq : ∀ i j, ((w i * w j : ℝ) : ℂ) * d.C i j = d.D i j

/-- The weight on the index type of the one-step extension: the new lowest index has the weight
`a q`, the new highest index the weight `1`. -/
noncomputable def extWeight (d : Datum ℂ ℂ ι) (w : ι → ℝ) : Ext3 ι → ℝ
  | Ext3.lo => (d.a * d.q).re
  | Ext3.mid i => w i
  | Ext3.hi => 1

open Ext3 in
/-- The one-step extension of a symmetric datum is symmetric. -/
theorem IsSymmetric.extend {d : Datum ℂ ℂ ι} {w : ι → ℝ} (h : d.IsSymmetric w) :
    d.extend.IsSymmetric (extWeight d w) := by
  obtain ⟨q, hq, hdq⟩ := h.q_pos
  obtain ⟨a, ha, hda⟩ := h.a_pos
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hlo : extWeight d w lo = a * q := by
    simp [extWeight, hdq, hda]
  have hmid : ∀ i, extWeight d w (mid i) = w i := fun _ => rfl
  have hhi : extWeight d w hi = 1 := rfl
  refine ⟨⟨q, hq, hdq⟩, ⟨a * q ^ 2, by positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change d.a * d.q ^ 2 = _
    rw [hdq, hda]
    push_cast
    ring
  · rintro (_ | i | _)
    · rw [hlo]
      positivity
    · exact h.w_pos i
    · rw [hhi]
      exact one_pos
  · rintro (_ | i | _)
    · refine ⟨(a * q)⁻¹, by positivity, ?_⟩
      change (d.a * d.q)⁻¹ = _
      rw [hdq, hda]
      push_cast
      ring
    · exact h.μ_pos i
    · refine ⟨a * q, by positivity, ?_⟩
      change d.a * d.q = _
      rw [hdq, hda]
      push_cast
      ring
  · intro c e a' b
    change starRingEnd ℂ (extX d c e a' b) = extX d c e a' b
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a' with _ | a' | _ <;>
      rcases b with _ | b | _ <;>
      simp [extX, hdq, hda, h.conj_X, h.conj_C, h.conj_D, apply_ite (starRingEnd ℂ)]
  · intro i j
    change starRingEnd ℂ (extC d i j) = extC d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extC, hdq, hda, h.conj_C]
  · intro i j
    change starRingEnd ℂ (extD d i j) = extD d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extD, hdq, hda, h.conj_D]
  · intro c e a' b
    change _ * extX d c e a' b = _ * extX d a' b c e
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a' with _ | a' | _ <;>
      rcases b with _ | b | _ <;>
      first
      | exact h.X_symm _ _ _ _
      | simp only [hlo, hmid, hhi, extX, Complex.ofReal_mul, Complex.ofReal_one, smul_eq_mul]
    all_goals first
      | rfl
      | exact h.X_symm _ _ _ _
      | simp only [mul_zero]
      | (split_ifs with h1 h2 <;>
          first
          | rfl
          | (subst h1; ring1)
          | (exact absurd h1.symm h2)
          | (exfalso; apply h1; symm; assumption)
          | (simp only [mul_zero]))
      | ring1
      | (rw [← h.C_eq, hdq, hda]; push_cast; field_simp)
  · intro i j
    change _ * extC d i j = extD d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp only [hlo, hmid, hhi, extC, extD, smul_eq_mul]
    all_goals first
      | exact h.C_eq _ _
      | simp only [mul_zero]
      | (rw [hdq, hda]; push_cast; field_simp)

/-- The weight on the index type of the iterated extension of a datum with the weight `w`. -/
noncomputable def iterWeight (d : Datum ℂ ℂ ι) (w : ι → ℝ) : ∀ m, Idx ι m → ℝ
  | 0 => w
  | m + 1 => extWeight (d.iter m) (iterWeight d w m)

/-- The iterated extensions of a symmetric datum are symmetric. -/
theorem IsSymmetric.iter {d : Datum ℂ ℂ ι} {w : ι → ℝ} (h : d.IsSymmetric w) :
    ∀ m, (d.iter m).IsSymmetric (iterWeight d w m)
  | 0 => h
  | m + 1 => (IsSymmetric.iter h m).extend

/-- The trivial datum on a one-element index type with a positive real parameter is symmetric
for the weight `1`. -/
theorem unit_isSymmetric (q : ℝ) (hq : 0 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) : (Datum.unit ℂ ℂ (q : ℂ) hqC hzC).IsSymmetric fun _ => 1 where
  q_pos := ⟨q, hq, rfl⟩
  a_pos := ⟨1, one_pos, Complex.ofReal_one.symm⟩
  w_pos _ := one_pos
  μ_pos _ := ⟨1, one_pos, Complex.ofReal_one.symm⟩
  conj_X _ _ _ _ := map_one _
  conj_C _ _ := map_one _
  conj_D _ _ := map_one _
  X_symm _ _ _ _ := rfl
  C_eq _ _ := by
    change ((1 * 1 : ℝ) : ℂ) * 1 = 1
    push_cast
    ring

/-- The iterated extensions of the trivial datum with a positive real parameter are symmetric
for some weight. -/
theorem exists_isSymmetric_unit_iter (q : ℝ) (hq : 0 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ) :
    ∃ w : Idx Unit m → ℝ, ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).IsSymmetric w :=
  ⟨_, (unit_isSymmetric q hq hqC hzC).iter m⟩

variable {d : Datum ℂ ℂ ι} {w : ι → ℝ}

/-- The matrix of the braiding of a symmetric datum is self-adjoint for the weights
`w c * w e` on the pairs of indices. -/
theorem IsSymmetric.matX_symm (h : d.IsSymmetric w) (c e a b : ι) :
    ((w c * w e : ℝ) : ℂ) * d.matX (c, e) (a, b) =
      ((w a * w b : ℝ) : ℂ) * starRingEnd ℂ (d.matX (a, b) (c, e)) := by
  change _ * d.X c e a b = _ * starRingEnd ℂ (d.X a b c e)
  rw [h.conj_X, h.X_symm]

end Datum

end BMW
