/-
Homomorphisms of graded matrix factorizations as pairs of maps of degree zero.
-/
import Canon.MatrixFactorization.Basic

/-!
# Homomorphisms of graded factorizations, as pairs

A graded factorization has two free graded modules `M⁰` and `M¹`, and a homomorphism `M → N` is a
pair of linear maps `M⁰ → N⁰`, `M¹ → N¹` of degree zero that commute with the differentials.  The
library stores `M⁰ ⊕ M¹` with a homogeneous basis, and its homomorphisms are the linear maps whose
matrix is graded.

* `Checks.GradedHoms.part M ε`: the module `M^ε`.
* `Checks.GradedHoms.degreePart M k`: the elements of degree `k`.
* `Checks.GradedHoms.mem_homs_iff`: the homomorphisms are the linear maps that take `M⁰` to `N⁰` and
  `M¹` to `N¹`, preserve the degree and commute with the differentials.
* `Checks.GradedHoms.existsUnique_homs`: every pair of such maps on `M⁰` and `M¹` is given by one
  homomorphism.
-/

open MatrixFactorization MvPolynomial

namespace Checks.GradedHoms

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
  (M N : GradedFactorization ι n w wt)

/-- The free module `M^ε` of a graded factorization: the span of the basis elements of parity
`ε`. -/
noncomputable def part (ε : ZMod 2) : Submodule (MvPolynomial ι ℚ) M.carrier :=
  Submodule.span _ (M.basis '' {g | M.parity g = ε})

/-- The elements of degree `k` of a graded factorization: the coefficient of a basis element of
degree `j` is homogeneous of degree `k - j`. -/
def degreePart (k : ℤ) : AddSubgroup M.carrier where
  carrier := {m | ∀ g, HasDegree (M.basis.repr m g) (k - M.deg g) wt}
  add_mem' hx hy g := by
    rw [map_add, Finsupp.add_apply]
    exact (hx g).add (hy g)
  zero_mem' g := by
    rw [map_zero]
    exact .zero _
  neg_mem' hx g := by
    rw [map_neg, Finsupp.neg_apply]
    exact (hx g).neg

variable {M N}

/-- An element lies in `M^ε` when its coordinates at the basis elements of the other parity
vanish. -/
theorem mem_part_iff {ε : ZMod 2} {m : M.carrier} :
    m ∈ part M ε ↔ ∀ g, M.parity g ≠ ε → M.basis.repr m g = 0 := by
  rw [part, M.basis.mem_span_image]
  refine ⟨fun h g hg => by_contra fun h0 => hg (h (Finsupp.mem_support_iff.2 h0)),
    fun h g hg => by_contra fun h0 => Finsupp.mem_support_iff.1 hg (h g h0)⟩

/-- A basis element lies in the module of its parity. -/
theorem basis_mem_part (g : M.Gen) : M.basis g ∈ part M (M.parity g) :=
  Submodule.subset_span ⟨g, rfl, rfl⟩

/-- A basis element has its degree. -/
theorem basis_mem_degreePart (g : M.Gen) : M.basis g ∈ degreePart M (M.deg g) := by
  classical
  intro h
  rw [M.basis.repr_self, Finsupp.single_apply]
  split_ifs with hg
  · subst hg
    rw [sub_self]
    exact .one
  · exact .zero _

/-- The coordinates of the image of an element under a linear map. -/
theorem repr_map (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (m : M.carrier) (h : N.Gen) :
    N.basis.repr (f m) h =
      (M.basis.repr m).sum fun g a => a * N.basis.repr (f (M.basis g)) h := by
  conv_lhs => rw [← M.basis.linearCombination_repr m]
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
  simp

/-- A linear map whose matrix is graded shifts parity and degree. -/
theorem map_mem_of_isGradedMap {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {δ : ZMod 2} {l : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f δ l wt) :
    (∀ ε, ∀ m ∈ part M ε, f m ∈ part N (ε + δ)) ∧
      ∀ k, ∀ m ∈ degreePart M k, f m ∈ degreePart N (k + l) := by
  refine ⟨fun ε m hm => mem_part_iff.2 fun h hh => ?_, fun k m hm h => ?_⟩
  · rw [repr_map]
    refine Finset.sum_eq_zero fun g _ => ?_
    change M.basis.repr m g * N.basis.repr (f (M.basis g)) h = 0
    by_cases hg : M.parity g = ε
    · rw [(hf g h).1 (hg ▸ hh), mul_zero]
    · rw [mem_part_iff.1 hm g hg, zero_mul]
  · rw [repr_map]
    refine HasDegree.finsupp_sum _ _ _ fun g _ => ?_
    have := (hm g).mul (hf g h).2
    rwa [show k - M.deg g + (M.deg g + l - N.deg h) = k + l - N.deg h by ring] at this

/-- **The homomorphisms of graded factorizations** are the linear maps that take `M⁰` to `N⁰` and
`M¹` to `N¹`, preserve the degree and commute with the differentials. -/
theorem mem_homs_iff {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} :
    f ∈ GradedFactorization.homs M N ↔ (∀ ε, ∀ m ∈ part M ε, f m ∈ part N ε) ∧
      (∀ k, ∀ m ∈ degreePart M k, f m ∈ degreePart N k) ∧ ∀ m, f (M.d m) = N.d (f m) := by
  constructor
  · rintro ⟨hf, hd⟩
    obtain ⟨h1, h2⟩ := map_mem_of_isGradedMap hf
    exact ⟨fun ε m hm => by simpa using h1 ε m hm, fun k m hm => by simpa using h2 k m hm,
      LinearMap.congr_fun hd⟩
  · rintro ⟨h1, h2, hd⟩
    refine ⟨fun g h => ⟨fun hh => ?_, ?_⟩, LinearMap.ext hd⟩
    · exact mem_part_iff.1 (h1 _ _ (basis_mem_part g)) h (by simpa using hh)
    · simpa using h2 _ _ (basis_mem_degreePart g) h

/-- The differential takes `M⁰` to `M¹` and `M¹` to `M⁰`. -/
theorem d_mem_part {ε : ZMod 2} {m : M.carrier} (hm : m ∈ part M ε) : M.d m ∈ part M (ε + 1) :=
  (map_mem_of_isGradedMap M.d_graded).1 ε m hm

/-- **Homomorphisms are pairs.**  Two linear maps `f⁰ : M⁰ → N⁰` and `f¹ : M¹ → N¹` of degree zero
that commute with the differentials are the restrictions of one homomorphism. -/
theorem existsUnique_homs (f : ∀ ε, part M ε →ₗ[MvPolynomial ι ℚ] part N ε)
    (hdeg : ∀ ε k (m : part M ε), (m : M.carrier) ∈ degreePart M k →
      (f ε m : N.carrier) ∈ degreePart N k)
    (hd : ∀ ε (m : part M ε), (f (ε + 1) ⟨M.d m, d_mem_part m.2⟩ : N.carrier) = N.d (f ε m)) :
    ∃! F : GradedFactorization.homs M N, ∀ ε (m : part M ε), F.1 m = f ε m := by
  let F : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier :=
    M.basis.constr ℕ fun g => (f (M.parity g) ⟨M.basis g, basis_mem_part g⟩ : N.carrier)
  have hF (ε : ZMod 2) (m : part M ε) : F m = f ε m := by
    obtain ⟨m, hm⟩ := m
    refine Submodule.span_induction (p := fun m hm => F m = f ε ⟨m, hm⟩) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨g, rfl, rfl⟩
      exact M.basis.constr_basis _ _ _
    · exact (map_zero F).trans (congrArg Subtype.val (map_zero (f ε))).symm
    · intro x y hx hy h1 h2
      rw [map_add, h1, h2]
      exact (congrArg Subtype.val (map_add (f ε) ⟨x, hx⟩ ⟨y, hy⟩)).symm
    · intro a x hx h1
      rw [map_smul, h1]
      exact (congrArg Subtype.val (map_smul (f ε) a ⟨x, hx⟩)).symm
  have hb (g : M.Gen) : F (M.basis g) = f (M.parity g) ⟨M.basis g, basis_mem_part g⟩ :=
    hF _ ⟨M.basis g, basis_mem_part g⟩
  have hhom : F ∈ GradedFactorization.homs M N := by
    refine ⟨fun g h => ⟨fun hh => ?_, ?_⟩, M.basis.ext fun g => ?_⟩
    · rw [hb]
      exact mem_part_iff.1 (f (M.parity g) _).2 h (by simpa using hh)
    · rw [hb]
      simpa using hdeg _ _ ⟨M.basis g, basis_mem_part g⟩ (basis_mem_degreePart g) h
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, ← hd]
      exact hF _ ⟨M.d (M.basis g), d_mem_part (basis_mem_part g)⟩
  refine ⟨⟨F, hhom⟩, hF, fun G hG => Subtype.ext (M.basis.ext fun g => ?_)⟩
  exact (hG _ ⟨M.basis g, basis_mem_part g⟩).trans (hb g).symm

end Checks.GradedHoms
