import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Chart
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Ideal.Span

/-!
# Local frames of a bundle on a chart

A bundle of rank `n` on a chart is a submodule of its sections on the overlap with finitely many
local frames: elements with linear forms on the overlap, the identities holding after multiplication
by functions that generate the unit ideal of the chart. Everything is stated by equations, so it is
carried by every change of base.

## Main statements

* `DetCohomology.Weil.Cover.exists_extend`: a map of the chart ring extends to the bundle.
* `DetCohomology.Weil.Cover.eq_zero_of_forall`: separatedness.
* `DetCohomology.Weil.Cover.projective`, `DetCohomology.Weil.Cover.projective_carrier`.
-/

universe u

namespace DetCohomology.Weil

variable {R P M : Type u} [CommRing R] [CommRing P] [Algebra R P] [AddCommGroup M] [Module R M]
  [Module P M] [IsScalarTower R P M]

/-- Local frames of rank `n` of the submodule `S` over the subring `A`, by elements and forms. -/
structure Cover (A : Subalgebra R P) (S : Submodule A M) (n : ℕ) where
  /-- The number of pieces. -/
  size : ℕ
  /-- The functions whose non-vanishing loci are the pieces. -/
  f : Fin size → A
  span_f : Ideal.span (Set.range f) = ⊤
  /-- The frame on a piece. -/
  e : Fin size → Fin n → M
  e_mem : ∀ k j, e k j ∈ S
  /-- The coordinates in the frame, times the function of the piece. -/
  φ : Fin size → Fin n → M →ₗ[P] P
  φ_mem : ∀ k j, ∀ x ∈ S, φ k j x ∈ A
  φ_e : ∀ k i j, φ k i (e k j) = if i = j then (f k : P) else 0
  smul_eq : ∀ k x, (f k : P) • x = ∑ j, φ k j x • e k j

namespace Cover

variable {A : Subalgebra R P} {S : Submodule A M} {n : ℕ} (K : Cover A S n)

omit [Module R M] [IsScalarTower R P M] in
theorem exists_coeff : ∃ c : Fin K.size → A, ∑ k, c k * K.f k = 1 :=
  (Submodule.mem_span_range_iff_exists_fun A).1
    (show (1 : A) ∈ Ideal.span (Set.range K.f) by rw [K.span_f]; trivial)

omit [Module R M] [IsScalarTower R P M] in
theorem smul_mem_of_mem {a : P} (ha : a ∈ A) {x : M} (hx : x ∈ S) : a • x ∈ S :=
  S.smul_mem ⟨a, ha⟩ hx

omit [Module R M] [IsScalarTower R P M] in
theorem sum_smul_eq (c : Fin K.size → A) (hc : ∑ k, c k * K.f k = 1) (x : M) :
    ∑ k, (c k : P) • ∑ j, K.φ k j x • K.e k j = x := by
  have h : ∑ k, (c k : P) * K.f k = 1 := by
    simpa using congrArg (Subtype.val : A → P) hc
  conv_rhs => rw [← one_smul P x, ← h, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← K.smul_eq, mul_smul]

omit [Module R M] [IsScalarTower R P M] in
/-- An element is a section on the chart when all its coordinates are. -/
theorem mem_of_forall {x : M} (h : ∀ k j, K.φ k j x ∈ A) : x ∈ S := by
  obtain ⟨c, hc⟩ := K.exists_coeff
  rw [← K.sum_smul_eq c hc x]
  exact S.sum_mem fun k _ ↦ smul_mem_of_mem (c k).2
    (S.sum_mem fun j _ ↦ smul_mem_of_mem (h k j) (K.e_mem k j))

omit [Module R M] [IsScalarTower R P M] in
theorem eq_zero_of_coords {x : M} (h : ∀ k j, K.φ k j x = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := K.exists_coeff
  rw [← K.sum_smul_eq c hc x]
  simp [h]

include K in
/-- A linear map of the ring of the overlap into the chart that inverts multiplication by `a` on
the chart extends to the bundle. -/
theorem exists_extend {ρ : P →ₗ[R] P} (hρ : ∀ p, ρ p ∈ A) (a : P)
    (ha : ∀ p ∈ A, ρ (a * p) = p) :
    ∃ T : M →ₗ[R] M, (∀ x, T x ∈ S) ∧ ∀ x ∈ S, T (a • x) = x := by
  obtain ⟨c, hc⟩ := K.exists_coeff
  refine ⟨∑ k, ∑ j, (c k : P) • ((LinearMap.toSpanSingleton P M (K.e k j)).restrictScalars R ∘ₗ
      ρ ∘ₗ (K.φ k j).restrictScalars R), fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
    exact S.sum_mem fun k _ ↦ S.sum_mem fun j _ ↦
      smul_mem_of_mem (c k).2 (smul_mem_of_mem (hρ _) (K.e_mem k j))
  · simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
    conv_rhs => rw [← K.sum_smul_eq c hc x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ha _ (K.φ_mem k j x hx)]

include K in
/-- A projection to the sections on the chart. -/
theorem exists_projection {u : Pˣ} (C : Chart R u) (hA : C.ring = A) :
    ∃ T : M →ₗ[R] M, (∀ x, T x ∈ S) ∧ ∀ x ∈ S, T x = x := by
  obtain ⟨r, hr, hr'⟩ := C.exists_projection
  subst hA
  simpa using K.exists_extend hr 1 fun p hp ↦ by rw [one_mul, hr' p hp]

omit [Module R M] [IsScalarTower R P M] in
include K in
/-- Every element becomes a section on the chart after multiplying by a power of the
coordinate. -/
theorem exists_pow_smul_mem {u : Pˣ} (C : Chart R u) (hA : C.ring = A) (x : M) :
    ∃ N : ℕ, (u : P) ^ N • x ∈ S := by
  subst hA
  choose N hN using fun k j ↦ C.exists_pow_mul_mem (K.φ k j x)
  refine ⟨Finset.univ.sup fun kj : Fin K.size × Fin n ↦ N kj.1 kj.2,
    K.mem_of_forall fun k j ↦ ?_⟩
  have hle : N k j ≤ Finset.univ.sup fun kj : Fin K.size × Fin n ↦ N kj.1 kj.2 :=
    Finset.le_sup (f := fun kj : Fin K.size × Fin n ↦ N kj.1 kj.2) (Finset.mem_univ (k, j))
  obtain ⟨d, hd⟩ := Nat.le.dest hle
  rw [map_smul, smul_eq_mul, ← hd, add_comm, pow_add, mul_assoc]
  exact mul_mem (C.pow_mem d) (hN k j)

omit [Module R M] [IsScalarTower R P M] in
include K in
/-- Only `0` is, on the chart, divisible by every power of the coordinate. -/
theorem eq_zero_of_forall {u : Pˣ} (C : Chart R u) (hA : C.ring = A) {x : M}
    (h : ∀ N : ℕ, ∃ y ∈ S, x = (u : P) ^ N • y) : x = 0 := by
  subst hA
  refine K.eq_zero_of_coords fun k j ↦ C.eq_zero_of_forall fun N ↦ ?_
  obtain ⟨y, hy, rfl⟩ := h N
  exact ⟨K.φ k j y, K.φ_mem k j y hy, by rw [map_smul, smul_eq_mul]⟩

include K in
/-- A bundle is projective over the base. -/
theorem projective [Module.Free R P] : Module.Projective R M := by
  classical
  obtain ⟨c, hc⟩ := K.exists_coeff
  let s : M →ₗ[R] (Fin K.size × Fin n) →₀ P :=
    ((Finsupp.linearEquivFunOnFinite R P _).symm.toLinearMap).comp
      (LinearMap.pi fun kj ↦ (K.φ kj.1 kj.2).restrictScalars R)
  let π : ((Fin K.size × Fin n) →₀ P) →ₗ[R] M :=
    Finsupp.lsum R fun kj ↦ (LinearMap.toSpanSingleton P M
      ((c kj.1 : P) • K.e kj.1 kj.2)).restrictScalars R
  refine Module.Projective.of_split s π (LinearMap.ext fun x ↦ ?_)
  conv_rhs => rw [LinearMap.id_apply, ← K.sum_smul_eq c hc x]
  simp only [π, LinearMap.comp_apply, Finsupp.lsum_apply]
  rw [Finsupp.sum_fintype _ _ fun _ ↦ map_zero _, Fintype.sum_prod_type]
  simp [s, Finset.smul_sum, smul_comm (c _ : P)]

include K in
/-- The sections on the chart are projective over the base. -/
theorem projective_carrier [Module.Free R P] {u : Pˣ} (C : Chart R u) (hA : C.ring = A) :
    Module.Projective R (S.restrictScalars R) := by
  have := K.projective
  obtain ⟨T, hT, hT'⟩ := K.exists_projection C hA
  exact Module.Projective.of_split (S.restrictScalars R).subtype
    (T.codRestrict (S.restrictScalars R) hT) (LinearMap.ext fun x ↦ Subtype.ext (hT' x x.2))

omit [Module R M] [IsScalarTower R P M] in
include K in
/-- The sections on the chart are finitely generated over its ring. -/
theorem fg : S.FG := by
  classical
  refine ⟨Finset.univ.image fun kj : Fin K.size × Fin n ↦ K.e kj.1 kj.2, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro x hx
    obtain ⟨kj, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact K.e_mem _ _
  · intro x hx
    obtain ⟨c, hc⟩ := K.exists_coeff
    rw [← K.sum_smul_eq c hc x]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (c k) (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ (⟨K.φ k j x, K.φ_mem k j x hx⟩ : A)
      (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))

end Cover

end DetCohomology.Weil
