/-
Tests for the inhomogeneous cochains of a group, their differential, cocycles and coboundaries.
-/
import Canon.GroupCohomology.InhomogeneousCochains
import Canon.Lemmas.GroupCohomology.InhomogeneousDifferential
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for the inhomogeneous differential, cocycles and coboundaries

The differential is the one of Mathlib's complex of inhomogeneous cochains, and two differentials
compose to zero, so that coboundaries are cocycles.  In degrees `0`, `1` and `2` it is given by
the formulas `g • m - m`, `g • φ h - φ (g h) + φ g` and
`g • φ (h, k) - φ (g h, k) + φ (g, h k) - φ (g, h)`.  The cocycles of degree `0` are the invariant
elements, those of degree `1` the crossed homomorphisms (the homomorphisms when the action is
trivial), and the coboundaries of degree `1` are the principal crossed homomorphisms; there are
no coboundaries of degree `0` but zero.

For the group `ℤˣ` acting on `ℤ` by multiplication, the function sending `1` to `0` and `-1` to
`1` is a cocycle of degree `1` and not a coboundary, and a non-zero constant function is not a
cocycle of degree `1`.  A cocycle of degree `2` is determined on the pairs with an entry `1` by
its value at `(1, 1)`; the carry of the extension of the group of order `2` by itself with
cyclic middle group is a normalized cocycle of degree `2` which is not a coboundary.
-/

namespace groupCohomology

namespace Inhomogeneous

section General

variable (G : Type*) [Group G] (M : Type*) [AddCommGroup M] [DistribMulAction G M]

/-- Value. The differential as a single sum: with `Fin.contractNth j` for `j = 0, …, r`, the last
of which forgets the last entry of the tuple. -/
theorem inhomogeneousDifferential_eq_sum (r : ℕ) (φ : (Fin r → G) → M) (g : Fin (r + 1) → G) :
    inhomogeneousDifferential G M r φ g = g 0 • φ (fun i => g i.succ) +
      ∑ j : Fin (r + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j (· * ·) g) :=
  inhomogeneousDifferential_apply_eq_sum_contractNth G M r φ g

/-- Value. In degree `0`, where a cochain is an element of `M`: `(d m) (g) = g • m - m`. -/
theorem inhomogeneousDifferential_zero_apply (φ : (Fin 0 → G) → M) (g : Fin 1 → G) :
    inhomogeneousDifferential G M 0 φ g = g 0 • φ default - φ default := by
  have h1 : Fin.tail g = default := Subsingleton.elim _ _
  have h2 : Fin.init g = default := Subsingleton.elim _ _
  show g 0 • φ (Fin.tail g) + ∑ j : Fin 0, _ + (-1 : ℤ) ^ (0 + 1) • φ (Fin.init g) = _
  rw [h1, h2]
  simp [sub_eq_add_neg]

/-- Value. In degree `1`: `(d φ) (g, h) = g • φ (h) - φ (g h) + φ (g)`. -/
theorem inhomogeneousDifferential_one_apply (φ : (Fin 1 → G) → M) (g h : G) :
    inhomogeneousDifferential G M 1 φ ![g, h] = g • φ ![h] - φ ![g * h] + φ ![g] := by
  have h1 : Fin.tail ![g, h] = ![h] := by
    funext i
    fin_cases i
    rfl
  have h2 : Fin.contractNth (0 : Fin 2) (· * ·) ![g, h] = ![g * h] := by
    funext i
    fin_cases i
    rfl
  have h3 : Fin.init ![g, h] = ![g] := by
    funext i
    fin_cases i
    rfl
  show (![g, h] : Fin 2 → G) 0 • φ (Fin.tail ![g, h]) + ∑ j : Fin 1,
    (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j.castSucc (· * ·) ![g, h]) +
      (-1 : ℤ) ^ (1 + 1) • φ (Fin.init ![g, h]) = _
  rw [Fin.sum_univ_one, h1, h3]
  simp [h2, sub_eq_add_neg]

/-- Value. In degree `2`:
`(d φ) (g, h, k) = g • φ (h, k) - φ (g h, k) + φ (g, h k) - φ (g, h)`. -/
theorem inhomogeneousDifferential_two_apply (φ : (Fin 2 → G) → M) (g h k : G) :
    inhomogeneousDifferential G M 2 φ ![g, h, k] =
      g • φ ![h, k] - φ ![g * h, k] + φ ![g, h * k] - φ ![g, h] := by
  have h1 : Fin.tail ![g, h, k] = ![h, k] := by
    funext i
    fin_cases i <;> rfl
  have h2 : Fin.contractNth (0 : Fin 3) (· * ·) ![g, h, k] = ![g * h, k] := by
    funext i
    fin_cases i <;> rfl
  have h3 : Fin.contractNth (1 : Fin 3) (· * ·) ![g, h, k] = ![g, h * k] := by
    funext i
    fin_cases i <;> rfl
  have h4 : Fin.init ![g, h, k] = ![g, h] := by
    funext i
    fin_cases i <;> rfl
  show (![g, h, k] : Fin 3 → G) 0 • φ (Fin.tail ![g, h, k]) + ∑ j : Fin 2,
    (-1 : ℤ) ^ ((j : ℕ) + 1) • φ (Fin.contractNth j.castSucc (· * ·) ![g, h, k]) +
      (-1 : ℤ) ^ (2 + 1) • φ (Fin.init ![g, h, k]) = _
  rw [Fin.sum_univ_two, h1, h4]
  simp [h2, h3, sub_eq_add_neg]
  abel

/-- Property. The cocycles of degree `0` are the elements of `M` fixed by the group. -/
theorem mem_inhomogeneousCocycles_zero_iff (φ : (Fin 0 → G) → M) :
    φ ∈ inhomogeneousCocycles G M 0 ↔ ∀ g : G, g • φ default = φ default := by
  rw [inhomogeneousCocycles, AddMonoidHom.mem_ker]
  constructor
  · intro h g
    have h1 := congrFun h ![g]
    rw [inhomogeneousDifferential_zero_apply] at h1
    exact sub_eq_zero.1 h1
  · intro h
    funext g
    rw [inhomogeneousDifferential_zero_apply, h]
    exact sub_self _

/-- Property. The cocycles of degree `1` are the crossed homomorphisms: the functions `φ` with
`φ (g h) = g • φ (h) + φ (g)`. -/
theorem mem_inhomogeneousCocycles_one_iff (φ : (Fin 1 → G) → M) :
    φ ∈ inhomogeneousCocycles G M 1 ↔ ∀ g h : G, φ ![g * h] = g • φ ![h] + φ ![g] := by
  rw [inhomogeneousCocycles, AddMonoidHom.mem_ker]
  constructor
  · intro h0 g h
    have h1 := congrFun h0 ![g, h]
    rw [inhomogeneousDifferential_one_apply, Pi.zero_apply] at h1
    rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
    abel
  · intro h0
    funext x
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hx, inhomogeneousDifferential_one_apply, h0]
    simp

/-- Property. The cocycles of degree `2` are the functions `φ` with
`g • φ (h, k) + φ (g, h k) = φ (g h, k) + φ (g, h)`. -/
theorem mem_inhomogeneousCocycles_two_iff (φ : (Fin 2 → G) → M) :
    φ ∈ inhomogeneousCocycles G M 2 ↔
      ∀ g h k : G, g • φ ![h, k] + φ ![g, h * k] = φ ![g * h, k] + φ ![g, h] := by
  rw [inhomogeneousCocycles, AddMonoidHom.mem_ker]
  constructor
  · intro h0 g h k
    have h1 := congrFun h0 ![g, h, k]
    rw [inhomogeneousDifferential_two_apply, Pi.zero_apply] at h1
    rw [← sub_eq_zero, ← h1]
    abel
  · intro h0
    funext x
    have hx : x = ![x 0, x 1, x 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx, inhomogeneousDifferential_two_apply]
    have h1 := h0 (x 0) (x 1) (x 2)
    simp only [Pi.zero_apply]
    rw [← sub_eq_zero] at h1
    rw [← h1]
    abel

/-- Property. A cocycle `φ` of degree `2` takes the values `φ (1, g) = φ (1, 1)` and
`φ (g, 1) = g • φ (1, 1)`; in particular a normalized one, with `φ (1, 1) = 0`, vanishes as soon
as one of its two arguments is `1`. -/
theorem inhomogeneousCocycles_two_apply_one (φ : (Fin 2 → G) → M)
    (h : φ ∈ inhomogeneousCocycles G M 2) (g : G) :
    φ ![1, g] = φ ![1, 1] ∧ φ ![g, 1] = g • φ ![1, 1] := by
  rw [mem_inhomogeneousCocycles_two_iff] at h
  constructor
  · have h1 := h 1 1 g
    simp only [one_smul, one_mul] at h1
    exact add_left_cancel h1
  · have h1 := h g 1 1
    simp only [mul_one] at h1
    exact (add_right_cancel h1).symm

/-- Value. There is no coboundary of degree `0` but zero. -/
theorem inhomogeneousCoboundaries_zero : inhomogeneousCoboundaries G M 0 = ⊥ :=
  rfl

/-- Property. The coboundaries of degree `1` are the principal crossed homomorphisms
`g ↦ g • m - m`. -/
theorem mem_inhomogeneousCoboundaries_one_iff (φ : (Fin 1 → G) → M) :
    φ ∈ inhomogeneousCoboundaries G M 1 ↔ ∃ m : M, ∀ g : G, φ ![g] = g • m - m := by
  show φ ∈ (inhomogeneousDifferential G M 0).range ↔ _
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ default, fun g => inhomogeneousDifferential_zero_apply G M ψ ![g]⟩
  · rintro ⟨m, hm⟩
    refine ⟨fun _ => m, ?_⟩
    funext x
    have hx : x = ![x 0] := by
      funext i
      fin_cases i
      rfl
    rw [inhomogeneousDifferential_zero_apply, hx, hm]
    rfl

/-- Property. When the group acts trivially, the cocycles of degree `1` are the homomorphisms
from `G` to `M`, and zero is the only coboundary of degree `1`. -/
theorem mem_inhomogeneousCocycles_one_iff_of_trivial (htriv : ∀ (g : G) (m : M), g • m = m)
    (φ : (Fin 1 → G) → M) :
    (φ ∈ inhomogeneousCocycles G M 1 ↔ ∀ g h : G, φ ![g * h] = φ ![g] + φ ![h]) ∧
      (φ ∈ inhomogeneousCoboundaries G M 1 ↔ φ = 0) := by
  constructor
  · rw [mem_inhomogeneousCocycles_one_iff]
    simp only [htriv, add_comm]
  · rw [mem_inhomogeneousCoboundaries_one_iff]
    simp only [htriv, sub_self, exists_const]
    constructor
    · intro h
      funext x
      have hx : x = ![x 0] := by
        funext i
        fin_cases i
        rfl
      rw [hx, h]
      rfl
    · rintro rfl g
      rfl

end General

section Mathlib

variable (G : Type) [Group G] (M : Type) [AddCommGroup M] [DistribMulAction G M]

/-- Link. The differential is the differential of Mathlib's complex of inhomogeneous cochains of
the representation of `G` on `M`. -/
theorem d_hom_apply_eq (r : ℕ) (φ : (Fin r → G) → M) :
    (inhomogeneousCochains.d (Rep.ofDistribMulAction ℤ G M) r).hom φ =
      inhomogeneousDifferential G M r φ :=
  inhomogeneousCochains_d_hom_apply G M r φ

/-- Law. Two consecutive differentials compose to zero. -/
theorem inhomogeneousDifferential_comp (r : ℕ) (φ : (Fin r → G) → M) :
    inhomogeneousDifferential G M (r + 1) (inhomogeneousDifferential G M r φ) = 0 :=
  inhomogeneousDifferential_inhomogeneousDifferential G M r φ

/-- Property. Every coboundary is a cocycle. -/
theorem inhomogeneousCoboundaries_le (r : ℕ) :
    inhomogeneousCoboundaries G M r ≤ inhomogeneousCocycles G M r := by
  cases r with
  | zero => exact bot_le
  | succ r =>
    rintro _ ⟨φ, rfl⟩
    exact inhomogeneousDifferential_comp G M r φ

end Mathlib

section Units

/-- Example. For the group `ℤˣ` acting on `ℤ` by multiplication, the function that sends `1` to
`0` and `-1` to `1` is a cocycle of degree `1`, a crossed homomorphism. -/
theorem mem_inhomogeneousCocycles_units :
    (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (0 : ℤ) else 1) ∈ inhomogeneousCocycles ℤˣ ℤ 1 := by
  rw [mem_inhomogeneousCocycles_one_iff]
  intro g h
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [Units.smul_def]

/-- Non-example. This crossed homomorphism is not principal: it is not a coboundary, as its
value `1` at `-1` is not of the form `-m - m`. -/
theorem notMem_inhomogeneousCoboundaries_units :
    (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (0 : ℤ) else 1) ∉
      inhomogeneousCoboundaries ℤˣ ℤ 1 := by
  rw [mem_inhomogeneousCoboundaries_one_iff]
  rintro ⟨m, hm⟩
  have h := hm (-1)
  simp [Units.smul_def] at h
  omega

/-- Non-example. For the group `ℤˣ` acting on `ℤ` by multiplication, the constant function `1`
is not a cocycle of degree `1`. -/
theorem notMem_inhomogeneousCocycles_units_const :
    (fun _ : Fin 1 → ℤˣ => (1 : ℤ)) ∉ inhomogeneousCocycles ℤˣ ℤ 1 := by
  rw [mem_inhomogeneousCocycles_one_iff]
  intro h
  have h1 := h 1 1
  simp at h1

/-- Non-example. The element `1` of `ℤ`, as a cochain of degree `0`, is neither a cocycle for
the action of `ℤˣ` by multiplication, not being fixed by `-1`, nor a coboundary. -/
theorem notMem_inhomogeneousCocycles_units_zero :
    (fun _ : Fin 0 → ℤˣ => (1 : ℤ)) ∉ inhomogeneousCocycles ℤˣ ℤ 0 ∧
      (fun _ : Fin 0 → ℤˣ => (1 : ℤ)) ∉ inhomogeneousCoboundaries ℤˣ ℤ 0 := by
  constructor
  · rw [mem_inhomogeneousCocycles_zero_iff]
    intro h
    have h1 := h (-1)
    simp [Units.smul_def] at h1
  · rw [inhomogeneousCoboundaries_zero, AddSubgroup.mem_bot]
    intro h
    have h1 := congrFun h default
    simp at h1

/-- Example. The cocycle of the extension of the group with two elements by itself whose middle
group is cyclic of order `4`: for `ℤˣ` acting on `ZMod 2`, where the action is trivial, the
function with value `1` at `(-1, -1)` and `0` elsewhere, which records the carry of the addition
of the chosen lifts, is a normalized cocycle of degree `2`.  It is not a coboundary: a
coboundary takes the same value at `(-1, -1)` and at `(1, 1)`. -/
theorem mem_inhomogeneousCocycles_units_two :
    (fun g : Fin 2 → ℤˣ => if g 0 = -1 ∧ g 1 = -1 then (1 : ZMod 2) else 0) ∈
        inhomogeneousCocycles ℤˣ (ZMod 2) 2 ∧
      (fun g : Fin 2 → ℤˣ => if g 0 = -1 ∧ g 1 = -1 then (1 : ZMod 2) else 0) ∉
        inhomogeneousCoboundaries ℤˣ (ZMod 2) 2 := by
  have htriv : ∀ (u : ℤˣ) (m : ZMod 2), u • m = m := by
    intro u m
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul _ _
    · rw [Units.smul_def]
      revert m
      decide
  constructor
  · rw [mem_inhomogeneousCocycles_two_iff]
    intro g h k
    rw [htriv]
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or h with rfl | rfl <;>
        rcases Int.units_eq_one_or k with rfl | rfl <;> decide
  · rintro ⟨ψ, hψ⟩
    have h1 := congrFun hψ ![-1, -1]
    have h2 := congrFun hψ ![1, 1]
    rw [inhomogeneousDifferential_one_apply, htriv] at h1 h2
    have e1 : (-1 : ℤˣ) * -1 = 1 := by decide
    have e2 : (1 : ℤˣ) * 1 = 1 := by decide
    rw [e1] at h1
    rw [e2] at h2
    have h3 : ψ ![-1] - ψ ![1] + ψ ![-1] = ψ ![1] - ψ ![1] + ψ ![1] := by
      generalize ψ ![-1] = a
      generalize ψ ![1] = b
      revert a b
      decide
    rw [h1, h2] at h3
    revert h3
    decide

end Units

end Inhomogeneous

end groupCohomology
