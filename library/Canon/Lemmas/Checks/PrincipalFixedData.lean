import Canon.Cluster.Scattering.PrincipalCoefficients
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Principal coefficients as a form on `N ⊕ M°`

The page introduces the fixed data with principal coefficients without coordinates. For a lattice
`N` with a basis `e i`, a rational form on it and multipliers `d i`, let `N°` be spanned by the
vectors `d i • e i` and let `M°` be its dual. The new lattice is `N ⊕ M°`, its form is

  `{(n, m), (n', m')} = {n, n'} + ⟨n, m'⟩ - ⟨n', m⟩`,

and its seed consists of the pairs `(e i, 0)` and `(0, f i)` with `f i = e i ^* / d i`. We build
these data and compare them with the matrix of the library.

* `principalCoefficientMatrix_eq_form`: the entries of the matrix are the values of the form above
  on the seed above, times the least common multiple of the multipliers.
* `span_smul_seed`: the multiples `d i • (e i, 0)` and `d i • (0, f i)` span `N° ⊕ M`, as on the
  page, so that both copies of an index have the multiplier `d i`.
-/

namespace Checks.PrincipalFixedData

open Cluster Module

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (e : Basis ι ℤ N) (d : ι → ℕ+)

/-- The lattice `N°` spanned by the multiples `d i • e i`. -/
def sublattice : Submodule ℤ N :=
  Submodule.span ℤ (Set.range fun i => ((d i : ℕ) : ℤ) • e i)

/-- The coordinates of the points of `N°` are divisible by the multipliers. -/
theorem mem_sublattice {n : N} : n ∈ sublattice e d ↔ ∀ i, ((d i : ℕ) : ℤ) ∣ e.repr n i := by
  classical
  constructor
  · intro h i
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij]
    | zero => simp
    | add x y _ _ hx hy => simpa using dvd_add hx hy
    | smul a x _ hx => simpa using hx.mul_left a
  · intro h
    choose c hc using h
    rw [← e.sum_repr n]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hc i, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The element `f i = e i ^* / d i` of `M°`. -/
noncomputable def dualPoint (i : ι) : Dual ℤ (sublattice e d) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun n => e.repr n i / (d i : ℕ)
      map_zero' := by simp
      map_add' := fun x y => by
        simp [Int.add_ediv_of_dvd_left ((mem_sublattice e d).1 x.2 i)] }

/-- The multiple `d i • f i` is the coordinate `e i ^*`, restricted to `N°`. -/
theorem smul_dualPoint (i : ι) :
    ((d i : ℕ) : ℤ) • dualPoint e d i = (e.coord i).domRestrict (sublattice e d) := by
  ext n
  exact Int.mul_ediv_cancel' ((mem_sublattice e d).1 n.2 i)

/-- The multiples by the least common multiple `D` of the multipliers lie in `N°`. -/
theorem multiplierLcm_smul_mem (n : N) : (multiplierLcm d : ℤ) • n ∈ sublattice e d := by
  refine (mem_sublattice e d).2 fun i => ?_
  have h : (d i : ℕ) ∣ multiplierLcm d := Finset.dvd_lcm (Finset.mem_univ i)
  simpa using (Int.natCast_dvd_natCast.2 h).mul_right (e.repr n i)

/-- The pairing of `N` and `M°`, with rational values. -/
noncomputable def pairing (n : N) (m : Dual ℤ (sublattice e d)) : ℚ :=
  m ⟨(multiplierLcm d : ℤ) • n, multiplierLcm_smul_mem e d n⟩ / multiplierLcm d

/-- The least common multiple of the multipliers is not zero. -/
theorem multiplierLcm_ne_zero : (multiplierLcm d : ℚ) ≠ 0 := by
  simp [multiplierLcm, Finset.lcm_eq_zero_iff]

/-- The pairing extends the evaluation of the elements of `M°` on `N°`: this determines it, as a
multiple of every point of `N` lies in `N°`. -/
theorem mul_pairing (k : ℤ) (n : N) (h : k • n ∈ sublattice e d) (m : Dual ℤ (sublattice e d)) :
    k * pairing e d n m = m ⟨k • n, h⟩ := by
  have h1 : k • (⟨(multiplierLcm d : ℤ) • n, multiplierLcm_smul_mem e d n⟩ : sublattice e d) =
      (multiplierLcm d : ℤ) • ⟨k • n, h⟩ := Subtype.ext (smul_comm _ _ _)
  have h2 := congrArg m h1
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  rw [pairing, ← mul_div_assoc, div_eq_iff (multiplierLcm_ne_zero d), mul_comm (m _ : ℚ)]
  exact_mod_cast h2

/-- The form of the page on `N ⊕ M°`. -/
noncomputable def form (ω : N →ₗ[ℤ] N →ₗ[ℤ] ℚ) (x y : N × Dual ℤ (sublattice e d)) : ℚ :=
  ω x.1 y.1 + pairing e d x.1 y.2 - pairing e d y.1 x.2

/-- The seed of the page: the pairs `(e i, 0)` and `(0, f i)`. -/
noncomputable def seed : ι ⊕ ι → N × Dual ℤ (sublattice e d) :=
  Sum.elim (fun i => (e i, 0)) fun i => (0, dualPoint e d i)

/-- The entries of the matrix of the fixed data with principal coefficients are `D` times the
values of the form on `N ⊕ M°` at the pairs `(e i, 0)` and `(0, f i)`, if the entries of the given
matrix are `D` times the values of the form on `N`. -/
theorem principalCoefficientMatrix_eq_form [DecidableEq ι] {ex : Finset ι}
    (ω : N →ₗ[ℤ] N →ₗ[ℤ] ℚ) (B : Matrix ι ex ℤ)
    (hB : ∀ (i : ι) (j : ex), (B i j : ℚ) = multiplierLcm d * ω (e j) (e i)) (x : ι ⊕ ι) (j : ex) :
    (principalCoefficientMatrix B d x ⟨Sum.inl j, Finset.mem_map_of_mem _ j.2⟩ : ℚ) =
      multiplierLcm d * form e d ω (seed e d (Sum.inl j)) (seed e d x) := by
  rcases x with i | i
  · simp [principalCoefficientMatrix, form, seed, pairing, hB]
  · have h : (d i : ℕ) ∣ multiplierLcm d := Finset.dvd_lcm (Finset.mem_univ i)
    have h1 : (multiplierLcm d : ℚ) * pairing e d (e j) (dualPoint e d i) =
        ((e.repr ((multiplierLcm d : ℤ) • e j) i / (d i : ℕ) : ℤ) : ℚ) :=
      mul_pairing e d (multiplierLcm d) (e j) (multiplierLcm_smul_mem e d _) (dualPoint e d i)
    have h2 : pairing e d 0 0 = 0 := by simp [pairing]
    simp only [form, seed, Sum.elim_inl, Sum.elim_inr, map_zero, zero_add, h2, sub_zero, h1]
    by_cases hij : i = j
    · subst hij
      simp [principalCoefficientMatrix]
    · simp [principalCoefficientMatrix, hij]

/-- The multiples of the seed by the multipliers, taken twice, span `N° ⊕ M`, where `M` is the dual
of `N`, restricted to `N°`. -/
theorem span_smul_seed :
    Submodule.span ℤ (Set.range fun x => ((Sum.elim d d x : ℕ+) : ℤ) • seed e d x) =
      (sublattice e d).prod (LinearMap.range (sublattice e d).dualRestrict) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro - ⟨i | i, rfl⟩
    · have h : ((d i : ℕ) : ℤ) • e i ∈ sublattice e d := Submodule.subset_span ⟨i, rfl⟩
      exact ⟨by simpa [seed] using h, by simp [seed]⟩
    · refine ⟨by simp [seed], e.coord i, ?_⟩
      exact (smul_dualPoint e d i).symm
  · rintro ⟨n, m⟩ ⟨hn, φ, hφ : (sublattice e d).dualRestrict φ = m⟩
    set L := Submodule.span ℤ (Set.range fun x => ((Sum.elim d d x : ℕ+) : ℤ) • seed e d x)
    have h1 : (n, 0) ∈ L := by
      have h : sublattice e d ≤ L.comap (LinearMap.inl ℤ N _) := by
        refine Submodule.span_le.2 ?_
        rintro - ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl i, by simp [seed]⟩
      exact h hn
    have h2 : (0, m) ∈ L := by
      have h : m = ∑ i, φ (e i) • ((d i : ℕ) : ℤ) • dualPoint e d i := by
        rw [← hφ]
        ext x
        simp only [smul_dualPoint]
        have hx := congrArg φ (e.sum_repr (x : N))
        simp only [map_sum, map_smul, smul_eq_mul] at hx
        simp [← hx, mul_comm]
      have h3 : (0, m) = ∑ i, φ (e i) • ((Sum.elim d d (Sum.inr i) : ℕ+) : ℤ) •
          seed e d (Sum.inr i) := by
        rw [h]
        ext <;> simp [seed, Prod.fst_sum, Prod.snd_sum]
      rw [h3]
      exact L.sum_mem fun i _ => L.smul_mem _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
    simpa using L.add_mem h1 h2

end Checks.PrincipalFixedData
