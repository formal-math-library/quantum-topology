/-
Tests for the spectral flow of a family of partially defined operators.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.Checks.SpectralFlow.CrossingDefinition
import Canon.Lemmas.SpectralFlow.Diagonal
import Canon.Lemmas.SpectralFlow.Flow
import Canon.Lemmas.SpectralFlow.Crossing
import Canon.Lemmas.SpectralFlow.DirectSum
import Canon.Lemmas.SpectralFlow.Hilbert
import Canon.Lemmas.SpectralFlow.Phillips
import Canon.Lemmas.SpectralFlow.RestrictScalars
import Canon.Lemmas.SpectralFlow.SelfAdjoint
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

namespace SpectralFlow

open Module Filter Topology

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Membership in the eigenspace of a partially defined operator in a vector space over `𝕜`:
the operator multiplies the vector by the real number `μ`, taken as a scalar of `𝕜`. -/
theorem mem_eigenspace_iff_coe {T : V →ₗ.[𝕜] V} {μ : ℝ} {x : V} :
    x ∈ eigenspace T μ ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = (μ : 𝕜) • x :=
  mem_eigenspace_iff_ofReal

/-- Membership in the eigenspace of a partially defined operator, the real number `μ` acting
through the real structure of the space; for `𝕜 = ℝ` this is the plain condition
`T x = μ • x`. -/
theorem mem_eigenspace_iff [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {T : V →ₗ.[𝕜] V} {μ : ℝ}
    {x : V} : x ∈ eigenspace T μ ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = μ • x :=
  mem_eigenspace

/-- For an operator defined on the whole space the eigenspaces are Mathlib's, for the real
number `μ` as a scalar of `𝕜`. -/
theorem eigenspace_toPMap_top_coe (T : End 𝕜 V) (μ : ℝ) :
    eigenspace (T.toPMap ⊤) μ = T.eigenspace (μ : 𝕜) := by
  ext x
  rw [mem_eigenspace_iff_coe, End.mem_eigenspace_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact h
  · intro h
    exact ⟨Submodule.mem_top, h⟩

/-- For an operator defined on the whole of a real vector space the eigenspaces are
Mathlib's. -/
theorem eigenspace_toPMap_top {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V) (μ : ℝ) :
    eigenspace (T.toPMap ⊤) μ = T.eigenspace μ :=
  eigenspace_toPMap_top_coe T μ

/-- An eigenvector lies in the domain. -/
theorem eigenspace_le_domain (T : V →ₗ.[𝕜] V) (μ : ℝ) : eigenspace T μ ≤ T.domain := by
  intro x hx
  exact (mem_eigenspace_iff_coe.mp hx).1

/-- The number of eigenvalues in `s` of an operator defined on the whole space is the dimension
over `𝕜` of the span of Mathlib's eigenspaces for the numbers of `s`. -/
theorem eigenCount_toPMap_top (T : End 𝕜 V) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s = finrank 𝕜 ↥(⨆ μ ∈ s, End.eigenspace T ((μ : ℝ) : 𝕜)) :=
  eigenCount_toPMap_eq_finrank T s

end Basic
section Structure

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D : ℝ → (V →ₗ.[𝕜] V)} {α β γ : ℝ} {n m : ℤ}

/-- **The spectral flow is a number**: a family has at most one spectral flow over an
interval.  Two partitions of the interval with gap levels count the same integer, whatever the
partition points and the levels are. -/
theorem IsSpectralFlow.eq (hn : IsSpectralFlow D α β n) (hm : IsSpectralFlow D α β m) : n = m :=
  hn.unique hm

/-- Over a degenerate interval the empty partition gives spectral flow zero. -/
theorem isSpectralFlow_refl (D : ℝ → (V →ₗ.[𝕜] V)) (α : ℝ) : IsSpectralFlow D α α 0 :=
  IsSpectralFlow.refl D α

/-- The partition points of a spectral flow increase, so the interval is not reversed. -/
theorem IsSpectralFlow.le (h : IsSpectralFlow D α β n) : α ≤ β :=
  h.left_le

/-- One piece: a gap level over the whole interval gives the difference of the numbers of
eigenvalues in `[0, a]` at the two ends. -/
theorem isSpectralFlow_of_isGapLevel {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a) :
    IsSpectralFlow D α β
      ((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) :=
  ha.isSpectralFlow hαβ

/-- Over an interval with a gap level `a` the spectral flow is the change of the number of
eigenvalues in `[0, a]`, and nothing else. -/
theorem isSpectralFlow_iff_of_isGapLevel {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a) :
    IsSpectralFlow D α β n ↔
      n = (eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ) :=
  ⟨fun h => h.eq_of_isGapLevel ha, fun h => h ▸ ha.isSpectralFlow hαβ⟩

/-- Along an interval with a gap level `a` the number of eigenvalues in the window `[-a, a]`
does not change. -/
theorem IsGapLevel.eigenCount_eq {σ τ a t : ℝ} (h : IsGapLevel D σ τ a) (ht : t ∈ Set.Icc σ τ) :
    eigenCount (D t) (Set.Icc (-a) a) = eigenCount (D σ) (Set.Icc (-a) a) :=
  h.eigenCount_window_eq ht ⟨le_rfl, ht.1.trans ht.2⟩

/-- Appending one more piece to a spectral flow. -/
theorem IsSpectralFlow.step {a : ℝ} (h : IsSpectralFlow D α β n) (hβγ : β ≤ γ)
    (ha : IsGapLevel D β γ a) :
    IsSpectralFlow D α γ
      (n + ((eigenCount (D γ) (Set.Icc 0 a) : ℤ) - (eigenCount (D β) (Set.Icc 0 a) : ℤ))) :=
  h.snoc hβγ ha

/-- Spectral flows over adjacent intervals add up (concatenation of paths). -/
theorem IsSpectralFlow.trans (h₁ : IsSpectralFlow D α β n) (h₂ : IsSpectralFlow D β γ m) :
    IsSpectralFlow D α γ (n + m) :=
  h₁.append h₂

/-- A spectral flow over `[α, γ]` restricts to spectral flows over `[α, β]` and `[β, γ]`, which
add up to it. -/
theorem IsSpectralFlow.exists_add (h : IsSpectralFlow D α γ n) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    ∃ n₁ n₂ : ℤ, IsSpectralFlow D α β n₁ ∧ IsSpectralFlow D β γ n₂ ∧ n = n₁ + n₂ :=
  h.split hαβ hβγ

/-- Over a degenerate interval the only spectral flow is zero. -/
theorem isSpectralFlow_self_iff : IsSpectralFlow D α α n ↔ n = 0 :=
  isSpectralFlow_same_iff

end Structure

section Properties

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D D' : ℝ → (V →ₗ.[𝕜] V)} {α β γ : ℝ} {n m : ℤ}

/-- A family with a spectral flow over a non-degenerate interval has a gap level at the initial
point; in particular some window `[-a, a]` around zero holds only finitely many eigenvalues
there, each of finite multiplicity. -/
theorem IsSpectralFlow.exists_gap_left (h : IsSpectralFlow D α β n) (hlt : α < β) :
    ∃ a, 0 < a ∧ eigenspace (D α) a = ⊥ ∧ eigenspace (D α) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D α) (Set.Icc (-a) a)) :=
  h.exists_isGapLevel_left hlt

/-- Putting a piece in front of a spectral flow. -/
theorem IsSpectralFlow.cons {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a)
    (h : IsSpectralFlow D β γ n) :
    IsSpectralFlow D α γ
      (((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) + n) :=
  h.prepend hαβ ha

/-- A gap level stays a gap level for a family that agrees with the given one on the
interval. -/
theorem IsGapLevel.congr {σ τ a : ℝ} (h : ∀ t ∈ Set.Icc σ τ, D t = D' t)
    (ha : IsGapLevel D σ τ a) : IsGapLevel D' σ τ a :=
  ha.congr_family h

/-- The spectral flow over `[α, β]` only depends on the operators `D t` with `t` in `[α, β]`. -/
theorem IsSpectralFlow.congr (h : ∀ t ∈ Set.Icc α β, D t = D' t) (hD : IsSpectralFlow D α β n) :
    IsSpectralFlow D' α β n :=
  hD.congr_family h

/-- The spectral flow of a constant family is zero. -/
theorem IsSpectralFlow.eq_zero_of_const {T : V →ₗ.[𝕜] V}
    (h : IsSpectralFlow (fun _ => T) α β n) : n = 0 :=
  h.eq_zero_of_constant

/-- A constant family has spectral flow zero as soon as the operator has a gap level. -/
theorem isSpectralFlow_const {T : V →ₗ.[𝕜] V} {a : ℝ} (hαβ : α ≤ β) (ha : 0 < a)
    (h1 : eigenspace T a = ⊥) (h2 : eigenspace T (-a) = ⊥)
    (h3 : FiniteDimensional 𝕜 (spectralSubspace T (Set.Icc (-a) a))) :
    IsSpectralFlow (fun _ => T) α β 0 :=
  isSpectralFlow_constant hαβ ha h1 h2 h3

/-- Gap levels of a family and of its translate in the parameter. -/
theorem IsGapLevel.translate {σ τ a : ℝ} (c : ℝ) (h : IsGapLevel (fun t => D (t + c)) σ τ a) :
    IsGapLevel D (σ + c) (τ + c) a :=
  h.shift c

/-- Spectral flow is unchanged by a translation of the parameter. -/
theorem IsSpectralFlow.translate (c : ℝ) (h : IsSpectralFlow (fun t => D (t + c)) α β n) :
    IsSpectralFlow D (α + c) (β + c) n :=
  h.shift c

/-- Gap levels of a family and of the family run backwards. -/
theorem IsGapLevel.reverse {σ τ a : ℝ} (h : IsGapLevel D σ τ a) :
    IsGapLevel (fun t => D (-t)) (-τ) (-σ) a :=
  h.neg

/-- Running a family backwards changes the sign of the spectral flow. -/
theorem IsSpectralFlow.reverse (h : IsSpectralFlow D α β n) :
    IsSpectralFlow (fun t => D (-t)) (-β) (-α) (-n) :=
  h.neg

end Properties

section Diagonal

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- For an operator defined everywhere and diagonal in a basis, the number of eigenvalues in `s`
is the number of diagonal entries in `s`. -/
theorem eigenCount_of_diag (b : Basis ι ℝ V) (T : End ℝ V) (d : ι → ℝ)
    (h : ∀ i, T (b i) = d i • b i) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s = Set.ncard {i | d i ∈ s} :=
  eigenCount_diagonal b T d h s

/-- For a family of operators defined everywhere and diagonal in a fixed basis, with eigenvalue
functions `lam i` that are continuous on the interval, a gap level is a positive number that no
`lam i` attains up to sign on the interval and whose window `[-a, a]` holds finitely many of the
values `lam i t` for each `t`. -/
theorem isGapLevel_iff_of_diag (b : Basis ι ℝ V) (D : ℝ → End ℝ V) (lam : ι → ℝ → ℝ)
    (h : ∀ t i, D t (b i) = lam i t • b i) {σ τ : ℝ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc σ τ)) (a : ℝ) :
    IsGapLevel (fun t => (D t).toPMap ⊤) σ τ a ↔ 0 < a ∧ ∀ t ∈ Set.Icc σ τ,
      (∀ i, lam i t ≠ a) ∧ (∀ i, lam i t ≠ -a) ∧ {i | lam i t ∈ Set.Icc (-a) a}.Finite :=
  isGapLevel_diagonal_iff b D lam h hc a

/-- For a family that is diagonal in a fixed basis with continuous eigenvalue functions
`lam i`, the spectral flow equals the number of `lam i` that are negative at `α` and
non-negative at `β`, minus the number that are non-negative at `α` and negative at `β`. -/
theorem IsSpectralFlow.eq_finsum_of_diag (b : Basis ι ℝ V) {D : ℝ → End ℝ V} (lam : ι → ℝ → ℝ)
    (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} {n : ℤ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β))
    (h : IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n) :
    n = ∑ᶠ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) :=
  h.eq_finsum_diagonal b lam hD hc

/-- A family that is diagonal in a finite basis with continuous eigenvalue functions has a
spectral flow, given by a single piece: the number of eigenvalue functions that are non-negative
at `β` minus the number that are non-negative at `α`. -/
theorem isSpectralFlow_of_diag_fintype [Fintype ι] (b : Basis ι ℝ V) {D : ℝ → End ℝ V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β
      (∑ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ)) :=
  isSpectralFlow_diagonal b lam hD hαβ hc

/-- The spectral flow of a family that is diagonal in a finite basis with continuous eigenvalue
functions is the net number of eigenvalue functions that pass from negative to non-negative
values. -/
theorem isSpectralFlow_iff_of_diag_fintype [Fintype ι] (b : Basis ι ℝ V) {D : ℝ → End ℝ V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = ∑ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) :=
  isSpectralFlow_diagonal_iff b lam hD hαβ hc n

end Diagonal

section Scalar

/-- The number of eigenvalues in `s` of multiplication by `c` on the real line: one if `c`
lies in `s`, zero otherwise. -/
theorem eigenCount_smul_one (c : ℝ) (s : Set ℝ) :
    eigenCount ((c • (1 : End ℝ ℝ)).toPMap ⊤) s = Set.indicator s 1 c :=
  eigenCount_scalar c s

/-- Multiplication by `c` on the real line has the single eigenvalue `c`. -/
theorem eigenspace_smul_one_eq_bot_iff (c μ : ℝ) :
    eigenspace ((c • (1 : End ℝ ℝ)).toPMap ⊤) μ = ⊥ ↔ c ≠ μ :=
  eigenspace_scalar_eq_bot_iff c μ

/-- Gap levels of a family of multiplication operators on the real line, continuous or not:
the multiplier `c` avoids `a` and `-a`, and near every `t` it enters or leaves no part `[x, y]`
of the window `[-a, a]` whose ends differ from `c t`. -/
theorem isGapLevel_smul_one_iff (c : ℝ → ℝ) (σ τ a : ℝ) :
    IsGapLevel (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) σ τ a ↔ 0 < a ∧ ∀ t ∈ Set.Icc σ τ,
      c t ≠ a ∧ c t ≠ -a ∧ ∀ x ∈ Set.Icc (-a) a, ∀ y ∈ Set.Icc (-a) a, c t ≠ x → c t ≠ y →
        ∀ᶠ s in 𝓝[Set.Icc σ τ] t, (c s ∈ Set.Icc x y ↔ c t ∈ Set.Icc x y) := by
  unfold IsGapLevel
  refine and_congr Iff.rfl (forall₂_congr fun t _ => ?_)
  rw [eigenspace_smul_one_eq_bot_iff, eigenspace_smul_one_eq_bot_iff]
  have hfd : FiniteDimensional ℝ
      (spectralSubspace ((c t • (1 : End ℝ ℝ)).toPMap ⊤) (Set.Icc (-a) a)) := inferInstance
  simp only [hfd, true_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₄_congr fun x _ y _ => ?_))
  rw [eigenspace_smul_one_eq_bot_iff, eigenspace_smul_one_eq_bot_iff]
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (eventually_congr (Eventually.of_forall fun s => ?_)))
  rw [eigenCount_smul_one, eigenCount_smul_one]
  by_cases h1 : c s ∈ Set.Icc x y <;> by_cases h2 : c t ∈ Set.Icc x y <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]

/-- Gap levels of a continuous family of multiplication operators on the real line: the
positive numbers that the multiplier does not attain up to sign on the interval. -/
theorem isGapLevel_smul_one_iff_of_continuousOn {c : ℝ → ℝ} {σ τ : ℝ}
    (hc : ContinuousOn c (Set.Icc σ τ)) (a : ℝ) :
    IsGapLevel (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) σ τ a ↔
      0 < a ∧ ∀ t ∈ Set.Icc σ τ, c t ≠ a ∧ c t ≠ -a :=
  isGapLevel_scalar_iff hc a

/-- The spectral flow of a continuous family of multiplication operators on the real line is
`1` if the multiplier passes from negative to non-negative, `-1` if it passes from non-negative
to negative, and `0` otherwise. -/
theorem isSpectralFlow_smul_one_iff {c : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) α β n ↔
      n = (if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0) :=
  isSpectralFlow_scalar_iff hαβ hc n

/-- An eigenvalue rising through zero gives spectral flow one. -/
theorem isSpectralFlow_rising (n : ℤ) :
    IsSpectralFlow (fun t => ((t - 1 / 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = 1 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => t - 1 / 2) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue falling through zero gives spectral flow minus one. -/
theorem isSpectralFlow_falling (n : ℤ) :
    IsSpectralFlow (fun t => ((1 / 2 - t) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = -1 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => 1 / 2 - t) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue that starts at zero and becomes positive does not contribute: a zero
eigenvalue at the initial point counts as non-negative. -/
theorem isSpectralFlow_from_zero_up (n : ℤ) :
    IsSpectralFlow (fun t => (t • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = 0 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => t) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue that starts negative and ends at zero contributes one: a zero eigenvalue at
the final point counts as non-negative. -/
theorem isSpectralFlow_up_to_zero (n : ℤ) :
    IsSpectralFlow (fun t => ((t - 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = 1 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => t - 1) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue that starts at zero and becomes negative contributes minus one. -/
theorem isSpectralFlow_from_zero_down (n : ℤ) :
    IsSpectralFlow (fun t => ((-t) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = -1 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => -t) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue that starts positive and ends at zero does not contribute. -/
theorem isSpectralFlow_down_to_zero (n : ℤ) :
    IsSpectralFlow (fun t => ((1 - t) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔ n = 0 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => 1 - t) zero_le_one (by fun_prop)]
  norm_num

/-- The level `1` is a gap level of the constant family with eigenvalue `1 / 2`. -/
theorem isGapLevel_half :
    IsGapLevel (fun _ => ((1 / 2 : ℝ) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 1 := by
  rw [isGapLevel_smul_one_iff_of_continuousOn (c := fun _ => (1 / 2 : ℝ)) continuousOn_const]
  norm_num

/-- A level that is an eigenvalue is not a gap level. -/
theorem not_isGapLevel_of_eigenvalue :
    ¬ IsGapLevel (fun _ => ((1 : ℝ) • (1 : End ℝ ℝ)).toPMap ⊤) 0 0 1 := by
  rw [isGapLevel_smul_one_iff_of_continuousOn (c := fun _ => (1 : ℝ)) continuousOn_const]
  norm_num

/-- A level whose negative is an eigenvalue is not a gap level. -/
theorem not_isGapLevel_of_neg_eigenvalue :
    ¬ IsGapLevel (fun _ => ((-1 : ℝ) • (1 : End ℝ ℝ)).toPMap ⊤) 0 0 1 := by
  rw [isGapLevel_smul_one_iff_of_continuousOn (c := fun _ => (-1 : ℝ)) continuousOn_const]
  norm_num

/-- Zero is never a gap level. -/
theorem not_isGapLevel_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (D : ℝ → (V →ₗ.[ℝ] V))
    (σ τ : ℝ) : ¬ IsGapLevel D σ τ 0 := fun h => lt_irrefl _ h.1

/-- Points of an interval to the left of an interior point `t₀`, as close as we please, occur
in every neighbourhood of `t₀` within the interval. -/
theorem exists_lt_of_eventually_nhdsWithin_Icc {σ τ t₀ : ℝ} (h1 : σ < t₀) (h2 : t₀ ≤ τ)
    {p : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[Set.Icc σ τ] t₀, p s) : ∃ s ∈ Set.Ico σ t₀, p s := by
  obtain ⟨U, hU, hUp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  refine ⟨max σ ((l + t₀) / 2), ⟨le_max_left _ _, max_lt h1 (by linarith [hlu.1])⟩, ?_⟩
  refine hUp ⟨hsub ⟨?_, ?_⟩, le_max_left _ _, ?_⟩
  · exact lt_of_lt_of_le (by linarith [hlu.1]) (le_max_right _ _)
  · exact lt_trans (max_lt h1 (by linarith [hlu.1])) hlu.2
  · exact (max_lt h1 (by linarith [hlu.1])).le.trans h2

/-- A level is not a gap level if an eigenvalue jumps out of its window. -/
theorem not_isGapLevel_of_jump :
    ¬ IsGapLevel (fun t => ((if t < 1 then (0 : ℝ) else 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 2 1 := by
  rw [isGapLevel_smul_one_iff (fun t => if t < 1 then (0 : ℝ) else 2)]
  intro h
  have key := (h.2 1 ⟨by norm_num, by norm_num⟩).2.2 (-1) (by norm_num) 1 (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨s, hs, hps⟩ := exists_lt_of_eventually_nhdsWithin_Icc (by norm_num) (by norm_num) key
  have hs1 : s < 1 := hs.2
  norm_num [hs1] at hps

/-- A level is not a gap level if an eigenvalue jumps inside its window, even though the number
of eigenvalues in the window does not change: the eigenvalue `0` for `t < 1`, which is `1 / 2`
from `t = 1` on, does not move continuously in the window `[-1, 1]`. -/
theorem not_isGapLevel_of_jump_inside :
    ¬ IsGapLevel (fun t => ((if t < 1 then (0 : ℝ) else 1 / 2) • (1 : End ℝ ℝ)).toPMap ⊤)
      0 2 1 := by
  rw [isGapLevel_smul_one_iff (fun t => if t < 1 then (0 : ℝ) else 1 / 2)]
  intro h
  have key := (h.2 1 ⟨by norm_num, by norm_num⟩).2.2 (1 / 4) (by norm_num) 1 (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨s, hs, hps⟩ := exists_lt_of_eventually_nhdsWithin_Icc (by norm_num) (by norm_num) key
  have hs1 : s < 1 := hs.2
  norm_num [hs1] at hps

/-- A gap level of a family that is not symmetric in the parameter: the multiplier `t + 1` stays
above the level `1 / 2` on `[0, 1]`. -/
theorem isGapLevel_offset :
    IsGapLevel (fun t => ((t + 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 (1 / 2) := by
  rw [isGapLevel_smul_one_iff_of_continuousOn (c := fun t => t + 1) (by fun_prop)]
  refine ⟨by norm_num, fun t ht => ?_⟩
  obtain ⟨h0, h1⟩ := ht
  exact ⟨by intro h; linarith, by intro h; linarith⟩

/-- The spectral flow over `[1, 2]` does not see the family at other parameters: the multiplier
is `t` for `t ≥ 0`, with no eigenvalue crossing zero on `[1, 2]`, while for `t < 0` it is `1 / t`,
which sweeps all negative levels. -/
theorem isSpectralFlow_local :
    IsSpectralFlow (fun t => ((if t < 0 then 1 / t else t) • (1 : End ℝ ℝ)).toPMap ⊤) 1 2 0 := by
  have h := (isSpectralFlow_smul_one_iff (c := fun t => t) (α := 1) (β := 2) (by norm_num)
    (by fun_prop) 0).mpr (by norm_num)
  refine h.congr fun t ht => ?_
  have : ¬ t < 0 := by have := ht.1; intro h0; linarith
  simp [this]

end Scalar

section Crossing

/-- **The source's count of crossings, for one eigenvalue** (Definition (C, 1.9)).  For the
path `T t = c t` of operators on the real line, with `c` continuous on `[α, β]`, take `ε > 0`
such that `T α + ε'` and `T β + ε'` are invertible for all `0 < ε' ≤ ε` and the path `T + ε` is
transversal: where `c t + ε = 0`, so that the kernel of `T t + ε` is the line, the derivative
`c' t`, the crossing operator there, is not zero.  Then the crossings are finite in number and
the spectral flow is the sum over the crossings `t` in the open interval of the signatures
`sign (c' t)` of the crossing operators. -/
theorem isSpectralFlow_smul_one_iff_finsum_sign_deriv {c : ℝ → ℝ} {α β ε : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (hε : 0 < ε)
    (hα : ∀ ε' ∈ Set.Ioc 0 ε, c α + ε' ≠ 0) (hβ : ∀ ε' ∈ Set.Ioc 0 ε, c β + ε' ≠ 0)
    (htrans : ∀ t ∈ Set.Icc α β, c t + ε = 0 → deriv c t ≠ 0) (n : ℤ) :
    {t ∈ Set.Ioo α β | c t + ε = 0}.Finite ∧
      (IsSpectralFlow (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) α β n ↔
        n = ∑ᶠ t ∈ {t ∈ Set.Ioo α β | c t + ε = 0}, (SignType.sign (deriv c t) : ℤ)) := by
  refine ⟨(finite_zeros_of_deriv_ne_zero (f := fun t => c t + ε) (hc.add continuousOn_const)
    (fun t ht h0 => by rw [deriv_add_const]; exact htrans t ht h0)).subset
    fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2⟩, ?_⟩
  rw [isSpectralFlow_smul_one_iff hαβ hc, finsum_sign_deriv_add_eq hαβ hc hε hα hβ htrans]

/-- **The source's count of crossings, for a diagonal family** (Definition (C, 1.9)).  For a
path of operators that are diagonal in a fixed finite basis, with eigenvalue functions `lam i`
continuous on `[α, β]`, take `ε > 0` such that no `lam i α + ε'` and no `lam i β + ε'` with
`0 < ε' ≤ ε` vanishes and the derivative of `lam i` does not vanish where `lam i t + ε = 0`.
At a crossing `t` the kernel of `D t + ε` is spanned by the basis vectors with
`lam i t + ε = 0`, the crossing operator is diagonal there with entries the derivatives of these
`lam i` at `t`, and its signature is the sum of their signs.  The spectral flow is the sum of
these signatures over all crossings, here summed eigenvalue function by eigenvalue function. -/
theorem isSpectralFlow_iff_finsum_sign_deriv_of_diag {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] (b : Basis ι ℝ V) {D : ℝ → End ℝ V} (lam : ι → ℝ → ℝ)
    (hD : ∀ t i, D t (b i) = lam i t • b i) {α β ε : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (hε : 0 < ε)
    (hα : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i α + ε' ≠ 0)
    (hβ : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i β + ε' ≠ 0)
    (htrans : ∀ i, ∀ t ∈ Set.Icc α β, lam i t + ε = 0 → deriv (lam i) t ≠ 0) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = ∑ i, ∑ᶠ t ∈ {t ∈ Set.Ioo α β | lam i t + ε = 0},
        (SignType.sign (deriv (lam i) t) : ℤ) := by
  rw [isSpectralFlow_iff_of_diag_fintype b lam hD hαβ hc]
  refine Eq.congr_right (Finset.sum_congr rfl fun i _ => ?_)
  exact (finsum_sign_deriv_add_eq hαβ (hc i) hε (hα i) (hβ i) (htrans i)).symm

/-- An eigenvalue that rises above zero and falls below it again contributes nothing: for
`1 / 4 - (t - 1) ^ 2` on `[0, 2]` the spectral flow is zero. -/
theorem isSpectralFlow_arch_iff (n : ℤ) :
    IsSpectralFlow (fun t => ((1 / 4 - (t - 1) ^ 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 2 n ↔
      n = 0 := by
  rw [isSpectralFlow_smul_one_iff (c := fun t => 1 / 4 - (t - 1) ^ 2) (by norm_num)
    (by fun_prop)]
  norm_num

end Crossing

section Multiplicity

variable {𝕜 : Type*} [RCLike 𝕜] {V ι : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- **Diagonal families over `𝕜`.**  For a family of operators in a vector space over `𝕜` that
is diagonal in a fixed finite basis, with continuous real eigenvalue functions `lam i`, the
spectral flow is the net number of eigenvalue functions that pass from negative to non-negative
values: every basis vector counts once, whether `𝕜` is `ℝ` or `ℂ`. -/
theorem isSpectralFlow_iff_of_diag_coe [Fintype ι] (b : Basis ι 𝕜 V) {D : ℝ → End 𝕜 V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = (lam i t : 𝕜) • b i) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = ∑ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) := by
  let : Module ℝ V := Module.compHom V (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact isSpectralFlow_diagonal_iff b lam (fun t i => by rw [hD, ofReal_smul_eq]) hαβ hc n

/-- **Multiplicity is the dimension over `𝕜`.**  On a finite-dimensional vector space `V` over
`𝕜`, the family of the multiplications by a continuous real function `c` has the spectral flow
`dim_𝕜 V` if `c` passes from negative to non-negative, `-dim_𝕜 V` if it passes from non-negative
to negative, and `0` otherwise. -/
theorem isSpectralFlow_coe_smul_one_iff [FiniteDimensional 𝕜 V] {c : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hc : ContinuousOn c (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => ((c t : 𝕜) • (1 : End 𝕜 V)).toPMap ⊤) α β n ↔
      n = finrank 𝕜 V * ((if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0)) := by
  rw [isSpectralFlow_iff_of_diag_coe (Module.finBasis 𝕜 V) (fun _ => c) (fun t i => by simp) hαβ
    (fun _ => hc)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The source's count of crossings, for a diagonal family over `𝕜`** (Definition (C, 1.9)).
For a path of operators in a vector space over `𝕜` that are diagonal in a fixed finite basis,
with real eigenvalue functions `lam i` continuous on `[α, β]`, take `ε > 0` such that no
`lam i α + ε'` and no `lam i β + ε'` with `0 < ε' ≤ ε` vanishes and the derivative of `lam i`
does not vanish where `lam i t + ε = 0`.  At a crossing `t` the kernel of `D t + ε` is spanned
over `𝕜` by the basis vectors with `lam i t + ε = 0`, the crossing operator is diagonal there
with entries the derivatives of these `lam i` at `t`, and its signature is the sum of their
signs.  The spectral flow is the sum of these signatures over all crossings, here summed
eigenvalue function by eigenvalue function. -/
theorem isSpectralFlow_iff_finsum_sign_deriv_of_diag_coe [Fintype ι] (b : Basis ι 𝕜 V)
    {D : ℝ → End 𝕜 V} (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = (lam i t : 𝕜) • b i)
    {α β ε : ℝ} (hαβ : α ≤ β) (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (hε : 0 < ε)
    (hα : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i α + ε' ≠ 0)
    (hβ : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i β + ε' ≠ 0)
    (htrans : ∀ i, ∀ t ∈ Set.Icc α β, lam i t + ε = 0 → deriv (lam i) t ≠ 0) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = ∑ i, ∑ᶠ t ∈ {t ∈ Set.Ioo α β | lam i t + ε = 0},
        (SignType.sign (deriv (lam i) t) : ℤ) := by
  rw [isSpectralFlow_iff_of_diag_coe b lam hD hαβ hc]
  refine Eq.congr_right (Finset.sum_congr rfl fun i _ => ?_)
  exact (finsum_sign_deriv_add_eq hαβ (hc i) hε (hα i) (hβ i) (htrans i)).symm

/-- **A complex line counts once.**  On the complex line, a complex vector space of dimension
one, the eigenvalue `t - 1 / 2` rising through zero gives spectral flow one, not two. -/
theorem isSpectralFlow_complex_rising (n : ℤ) :
    IsSpectralFlow (fun t : ℝ => (((t - 1 / 2 : ℝ) : ℂ) • (1 : End ℂ ℂ)).toPMap ⊤) 0 1 n ↔
      n = 1 := by
  have h := isSpectralFlow_coe_smul_one_iff (𝕜 := ℂ) (V := ℂ) (c := fun t => t - 1 / 2)
    zero_le_one (by fun_prop) n
  rw [Module.finrank_self] at h
  exact h.trans (by norm_num)

end Multiplicity

section UnderlyingReal

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
  [IsScalarTower ℝ 𝕜 V]

/-- The real operator underlying an operator over `𝕜` has the same real eigenvalues, with the
real dimension of `𝕜` times the multiplicity. -/
theorem eigenCount_underlying_real (T : End 𝕜 V) (s : Set ℝ) :
    eigenCount ((T.restrictScalars ℝ).toPMap ⊤) s = finrank ℝ 𝕜 * eigenCount (T.toPMap ⊤) s :=
  eigenCount_toPMap_restrictScalars T s

/-- **The underlying real family.**  The spectral flows of the family of real operators
underlying a family of operators over `𝕜` are the products of the real dimension of `𝕜` with
the spectral flows of the family. -/
theorem isSpectralFlow_underlying_real_iff (D : ℝ → End 𝕜 V) (α β : ℝ) (m : ℤ) :
    IsSpectralFlow (fun t => ((D t).restrictScalars ℝ).toPMap ⊤) α β m ↔
      ∃ n : ℤ, IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ∧ m = finrank ℝ 𝕜 * n :=
  isSpectralFlow_restrictScalars_iff_exists D α β m

/-- **Complex operators viewed as real have twice the spectral flow.**  For a family of
operators in a complex vector space, `n` is its spectral flow exactly when `2 * n` is the
spectral flow of the family of the underlying real operators. -/
theorem isSpectralFlow_complex_underlying_real_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ℝ → End ℂ V) (α β : ℝ) (n : ℤ) :
    IsSpectralFlow (fun t => ((D t).restrictScalars ℝ).toPMap ⊤) α β (2 * n) ↔
      IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n := by
  have h := isSpectralFlow_restrictScalars_iff D α β n
  rw [Complex.finrank_real_complex] at h
  exact_mod_cast h

/-- The eigenvalue `t - 1 / 2` on the complex line, viewed as a family of real operators on
the real plane, has spectral flow two: there the eigenspace has real dimension two. -/
theorem isSpectralFlow_complex_rising_underlying_real (n : ℤ) :
    IsSpectralFlow (fun t : ℝ =>
      ((((t - 1 / 2 : ℝ) : ℂ) • (1 : End ℂ ℂ)).restrictScalars ℝ).toPMap ⊤) 0 1 n ↔ n = 2 := by
  rw [isSpectralFlow_underlying_real_iff (fun t : ℝ => ((t - 1 / 2 : ℝ) : ℂ) • (1 : End ℂ ℂ)),
    Complex.finrank_real_complex]
  simp only [isSpectralFlow_complex_rising]
  constructor
  · rintro ⟨n', rfl, rfl⟩
    norm_num
  · rintro rfl
    exact ⟨1, rfl, by norm_num⟩

end UnderlyingReal

section Shift

/-- The family of diagonal operators on finitely supported sequences indexed by the integers,
with eigenvalues `i + t`, `i ∈ ℤ`.  In Fourier coefficients this is the operator
`-√-1 d/dθ + t` on the circle. -/
noncomputable def shiftFamily (t : ℝ) : End ℝ (ℤ →₀ ℝ) :=
  (Finsupp.basisSingleOne (R := ℝ) (ι := ℤ)).constr ℝ
    fun i => ((i : ℝ) + t) • Finsupp.single i (1 : ℝ)

/-- The operator `shiftFamily t` multiplies the `i`-th basis vector by `i + t`. -/
theorem shiftFamily_apply_single (t : ℝ) (i : ℤ) :
    shiftFamily t (Finsupp.basisSingleOne (R := ℝ) i)
      = ((i : ℝ) + t) • Finsupp.basisSingleOne (R := ℝ) i := by
  unfold shiftFamily
  rw [Basis.constr_basis]
  simp

/-- Integers `i` with `i + t` in a window that contains exactly one such integer. -/
theorem setOf_int_add_mem_Icc_eq_singleton {t lo hi : ℝ} (j : ℤ) (h1 : (j : ℝ) - 1 < lo - t)
    (h2 : lo - t ≤ j) (h3 : (j : ℝ) ≤ hi - t) (h4 : hi - t < j + 1) :
    {i : ℤ | (i : ℝ) + t ∈ Set.Icc lo hi} = {j} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hh⟩
    have e1 : (j : ℝ) - 1 < i := by linarith
    have e2 : (i : ℝ) < j + 1 := by linarith
    have e1' : j - 1 < i := by exact_mod_cast e1
    have e2' : i < j + 1 := by exact_mod_cast e2
    omega
  · rintro rfl
    constructor <;> linarith

/-- Integers `i` with `i + t` in a window that contains no such integer. -/
theorem setOf_int_add_mem_Icc_eq_empty {t lo hi : ℝ} (j : ℤ) (h1 : (j : ℝ) < lo - t)
    (h4 : hi - t < j + 1) : {i : ℤ | (i : ℝ) + t ∈ Set.Icc lo hi} = ∅ := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
  intro hl hh
  have e1 : (j : ℝ) < i := by linarith
  have e2 : (i : ℝ) < j + 1 := by linarith
  have e1' : j < i := by exact_mod_cast e1
  have e2' : i < j + 1 := by exact_mod_cast e2
  omega

/-- No integer `i` has `i + t = c` when `c - t` lies strictly between two consecutive
integers. -/
theorem int_add_ne_of_between {t c : ℝ} (j : ℤ) (h1 : (j : ℝ) < c - t) (h2 : c - t < j + 1)
    (i : ℤ) : (i : ℝ) + t ≠ c := by
  intro h
  have e1 : (j : ℝ) < i := by linarith
  have e2 : (i : ℝ) < j + 1 := by linarith
  have e1' : j < i := by exact_mod_cast e1
  have e2' : i < j + 1 := by exact_mod_cast e2
  omega

/-- The family with eigenvalues `i + t`, `i ∈ ℤ`, has spectral flow one over `[0, 1]`: the
eigenvalue `-1 + t` arrives at zero, and all other eigenvalues keep their sign.  The space is
infinite-dimensional and three pieces are needed, since no level is a gap level over an interval
of length one half. -/
theorem isSpectralFlow_shiftFamily :
    IsSpectralFlow (fun t => (shiftFamily t).toPMap ⊤) 0 1 1 := by
  have hD : ∀ (t : ℝ) (i : ℤ), shiftFamily t (Finsupp.basisSingleOne (R := ℝ) i)
      = (fun (i : ℤ) (t : ℝ) => (i : ℝ) + t) i t • Finsupp.basisSingleOne (R := ℝ) i :=
    shiftFamily_apply_single
  have count : ∀ (t a : ℝ), eigenCount ((shiftFamily t).toPMap ⊤) (Set.Icc 0 a)
      = Set.ncard {i : ℤ | (i : ℝ) + t ∈ Set.Icc 0 a} := fun t a =>
    eigenCount_of_diag Finsupp.basisSingleOne (shiftFamily t) (fun i => (i : ℝ) + t) (hD t) _
  -- first piece: `[0, 1/3]` with level `1/2`; the window holds the eigenvalue `t` only
  have g1 : IsGapLevel (fun t => (shiftFamily t).toPMap ⊤) 0 (1 / 3) (1 / 2) := by
    rw [isGapLevel_iff_of_diag Finsupp.basisSingleOne shiftFamily _ hD
      (fun i => (continuous_const.add continuous_id).continuousOn)]
    refine ⟨by norm_num, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    have hw : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 3 →
        {i : ℤ | (i : ℝ) + s ∈ Set.Icc (-(1 / 2)) (1 / 2)} = {0} := fun s hs0 hs1 =>
      setOf_int_add_mem_Icc_eq_singleton 0 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨int_add_ne_of_between 0 (by norm_num; linarith) (by norm_num; linarith),
      int_add_ne_of_between (-1) (by norm_num; linarith) (by norm_num; linarith), ?_⟩
    rw [hw t ht0 ht1]; exact Set.finite_singleton _
  -- second piece: `[1/3, 2/3]` with level `1/6`; the window is empty
  have g2 : IsGapLevel (fun t => (shiftFamily t).toPMap ⊤) (1 / 3) (2 / 3) (1 / 6) := by
    rw [isGapLevel_iff_of_diag Finsupp.basisSingleOne shiftFamily _ hD
      (fun i => (continuous_const.add continuous_id).continuousOn)]
    refine ⟨by norm_num, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    have hw : ∀ s : ℝ, 1 / 3 ≤ s → s ≤ 2 / 3 →
        {i : ℤ | (i : ℝ) + s ∈ Set.Icc (-(1 / 6)) (1 / 6)} = ∅ := fun s hs0 hs1 =>
      setOf_int_add_mem_Icc_eq_empty (-1) (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨int_add_ne_of_between (-1) (by norm_num; linarith) (by norm_num; linarith),
      int_add_ne_of_between (-1) (by norm_num; linarith) (by norm_num; linarith), ?_⟩
    rw [hw t ht0 ht1]; exact Set.finite_empty
  -- third piece: `[2/3, 1]` with level `1/2`; the window holds the eigenvalue `-1 + t` only
  have g3 : IsGapLevel (fun t => (shiftFamily t).toPMap ⊤) (2 / 3) 1 (1 / 2) := by
    rw [isGapLevel_iff_of_diag Finsupp.basisSingleOne shiftFamily _ hD
      (fun i => (continuous_const.add continuous_id).continuousOn)]
    refine ⟨by norm_num, fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    have hw : ∀ s : ℝ, 2 / 3 ≤ s → s ≤ 1 →
        {i : ℤ | (i : ℝ) + s ∈ Set.Icc (-(1 / 2)) (1 / 2)} = {-1} := fun s hs0 hs1 =>
      setOf_int_add_mem_Icc_eq_singleton (-1) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨int_add_ne_of_between (-1) (by norm_num; linarith) (by norm_num; linarith),
      int_add_ne_of_between (-2) (by norm_num; linarith) (by norm_num; linarith), ?_⟩
    rw [hw t ht0 ht1]; exact Set.finite_singleton _
  have f1 := isSpectralFlow_of_isGapLevel (by norm_num) g1
  have f2 := isSpectralFlow_of_isGapLevel (by norm_num) g2
  have f3 := isSpectralFlow_of_isGapLevel (by norm_num) g3
  have c1 : {i : ℤ | (i : ℝ) + 0 ∈ Set.Icc 0 (1 / 2 : ℝ)} = {0} :=
    setOf_int_add_mem_Icc_eq_singleton 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : {i : ℤ | (i : ℝ) + 1 / 3 ∈ Set.Icc 0 (1 / 2 : ℝ)} = {0} :=
    setOf_int_add_mem_Icc_eq_singleton 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3 : {i : ℤ | (i : ℝ) + 1 / 3 ∈ Set.Icc 0 (1 / 6 : ℝ)} = ∅ :=
    setOf_int_add_mem_Icc_eq_empty (-1) (by norm_num) (by norm_num)
  have c4 : {i : ℤ | (i : ℝ) + 2 / 3 ∈ Set.Icc 0 (1 / 6 : ℝ)} = ∅ :=
    setOf_int_add_mem_Icc_eq_empty (-1) (by norm_num) (by norm_num)
  have c5 : {i : ℤ | (i : ℝ) + 2 / 3 ∈ Set.Icc 0 (1 / 2 : ℝ)} = ∅ :=
    setOf_int_add_mem_Icc_eq_empty (-1) (by norm_num) (by norm_num)
  have c6 : {i : ℤ | (i : ℝ) + 1 ∈ Set.Icc 0 (1 / 2 : ℝ)} = {-1} :=
    setOf_int_add_mem_Icc_eq_singleton (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  simp only [count] at f1 f2 f3
  rw [c1, c2] at f1
  rw [c3, c4] at f2
  rw [c5, c6] at f3
  simpa using (f1.trans f2).trans f3

/-- The spectral flow of the family with eigenvalues `i + t`, `i ∈ ℤ`, over `[0, 1]` is one and
no other integer. -/
theorem isSpectralFlow_shiftFamily_iff (n : ℤ) :
    IsSpectralFlow (fun t => (shiftFamily t).toPMap ⊤) 0 1 n ↔ n = 1 := by
  constructor
  · intro h
    rw [h.eq_finsum_of_diag Finsupp.basisSingleOne (fun (i : ℤ) (t : ℝ) => (i : ℝ) + t)
      shiftFamily_apply_single (fun i => by fun_prop)]
    rw [finsum_eq_single _ (-1 : ℤ)]
    · norm_num
    · intro i hi
      by_cases h0 : 0 ≤ i
      · have e1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h0
          linarith
        simp [e1, h0]
      · have hi' : i ≤ -2 := by omega
        have hr : (i : ℝ) ≤ -2 := by exact_mod_cast hi'
        have e1 : ¬ (0 : ℝ) ≤ (i : ℝ) + 1 := by intro h; linarith
        simp [e1]
        omega
  · rintro rfl
    exact isSpectralFlow_shiftFamily

end Shift

section NonExamples

/-- For an operator defined everywhere and diagonal in a basis, the spectral subspace of `s` is
finite-dimensional exactly when finitely many diagonal entries lie in `s`. -/
theorem finiteDimensional_spectralSubspace_iff_of_diag {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] (b : Basis ι ℝ V) (T : End ℝ V) (d : ι → ℝ) (h : ∀ i, T (b i) = d i • b i)
    (s : Set ℝ) :
    FiniteDimensional ℝ (spectralSubspace (T.toPMap ⊤) s) ↔ {i | d i ∈ s}.Finite := by
  have hS : spectralSubspace (T.toPMap ⊤) s = ⨆ μ ∈ s, T.eigenspace μ := by
    unfold spectralSubspace
    simp_rw [eigenspace_toPMap_top]
  rw [hS, finiteDimensional_iSup_eigenspace_iff_of_diag b T d h]

/-- There is no spectral flow in the reversed direction. -/
theorem not_isSpectralFlow_of_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ℝ → (V →ₗ.[ℝ] V)) {α β : ℝ} (h : β < α) (n : ℤ) : ¬ IsSpectralFlow D α β n :=
  fun hD => absurd hD.le (not_le.mpr h)

/-- The zero operator on an infinite-dimensional space has no spectral flow over `[0, 1]`: its
kernel is not finite-dimensional, so there is no gap level. -/
theorem not_isSpectralFlow_zero (n : ℤ) :
    ¬ IsSpectralFlow (fun _ => (0 : End ℝ (ℕ →₀ ℝ)).toPMap ⊤) 0 1 n := by
  intro h
  obtain ⟨a, ha, -, -, hfd⟩ := h.exists_gap_left zero_lt_one
  rw [finiteDimensional_spectralSubspace_iff_of_diag Finsupp.basisSingleOne (0 : End ℝ (ℕ →₀ ℝ))
    (fun _ => 0) (by intro i; simp)] at hfd
  have huniv : {_i : ℕ | (0 : ℝ) ∈ Set.Icc (-a) a} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_univ, iff_true]
    constructor <;> linarith
  rw [huniv] at hfd
  exact Set.infinite_univ hfd

/-- The diagonal operator on finitely supported sequences with eigenvalues `1 / (i + 1)`,
`i ∈ ℕ`, which accumulate at zero. -/
noncomputable def accumulating : End ℝ (ℕ →₀ ℝ) :=
  (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)).constr ℝ
    fun i => (1 / ((i : ℝ) + 1)) • Finsupp.single i (1 : ℝ)

/-- The operator `accumulating` multiplies the `i`-th basis vector by `1 / (i + 1)`. -/
theorem accumulating_apply_single (i : ℕ) :
    accumulating (Finsupp.basisSingleOne (R := ℝ) i)
      = (1 / ((i : ℝ) + 1)) • Finsupp.basisSingleOne (R := ℝ) i := by
  unfold accumulating
  rw [Basis.constr_basis]
  simp

/-- Zero is not an eigenvalue of the operator `accumulating`. -/
theorem eigenspace_accumulating_zero : eigenspace (accumulating.toPMap ⊤) 0 = ⊥ := by
  rw [eigenspace_toPMap_top, ← not_not (a := _ = ⊥), ← Ne, ← End.hasEigenvalue_iff,
    hasEigenvalue_iff_of_diag (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)) accumulating
      (fun i : ℕ => 1 / ((i : ℝ) + 1)) accumulating_apply_single]
  rintro ⟨i, hi⟩
  have : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have := one_div_pos.mpr this
  linarith

/-- An operator whose eigenvalues accumulate at zero has no spectral flow, even as a constant
family and although zero is not an eigenvalue: every window around zero holds infinitely many
eigenvalues. -/
theorem not_isSpectralFlow_accumulating (n : ℤ) :
    ¬ IsSpectralFlow (fun _ => accumulating.toPMap ⊤) 0 1 n := by
  intro h
  obtain ⟨a, ha, -, -, hfd⟩ := h.exists_gap_left zero_lt_one
  rw [finiteDimensional_spectralSubspace_iff_of_diag (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ))
    accumulating (fun i : ℕ => 1 / ((i : ℝ) + 1)) accumulating_apply_single] at hfd
  refine Set.infinite_of_not_bddAbove ?_ hfd
  rintro ⟨N, hN⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (1 / a))
  have hMN : (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hMa : 1 / a < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hmem : M ∈ {i : ℕ | 1 / ((i : ℝ) + 1) ∈ Set.Icc (-a) a} := by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    constructor
    · have := one_div_pos.mpr hpos
      linarith
    · rw [div_le_iff₀ hpos]
      have h1 : 1 < a * (M : ℝ) := by
        have := mul_lt_mul_of_pos_left hMa ha
        rwa [mul_one_div_cancel ha.ne'] at this
      nlinarith
  have := hN hmem
  have : (M : ℝ) ≤ N := by exact_mod_cast this
  linarith

/-- A family whose eigenvalue jumps away from zero has no spectral flow: for the multiplier that
is `0` before `t = 1 / 2` and `1` from then on, no level is a gap level over an interval that
reaches `1 / 2` from the left, since the eigenvalue does not move continuously in any window. -/
theorem not_isSpectralFlow_jump (n : ℤ) :
    ¬ IsSpectralFlow
      (fun t => ((if t < 1 / 2 then (0 : ℝ) else 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n := by
  intro h
  obtain ⟨n₁, n₂, h1, -, -⟩ := h.exists_add (β := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨a, σ, -, hσ, ha⟩ := h1.exists_isGapLevel_right (by norm_num)
  rw [isGapLevel_smul_one_iff (fun t => if t < 1 / 2 then (0 : ℝ) else 1)] at ha
  obtain ⟨ha0, hall⟩ := ha
  obtain ⟨e1, -, e3⟩ := hall (1 / 2) ⟨hσ.le, le_rfl⟩
  norm_num at e1
  rcases lt_or_gt_of_ne e1 with hlt | hgt
  · -- the level is above the eigenvalue `1`: the part `[1 / 2, a]` of the window gains it
    have key := e3 (1 / 2) ⟨by linarith, by linarith⟩ a ⟨by linarith, le_rfl⟩ (by norm_num)
      (by norm_num; exact hlt.ne)
    obtain ⟨s, hs, hps⟩ := exists_lt_of_eventually_nhdsWithin_Icc hσ le_rfl key
    have hs1 : s < 1 / 2 := hs.2
    simp only [hs1, if_true, lt_irrefl, if_false, Set.mem_Icc] at hps
    have := hps.mpr ⟨by norm_num, hlt.le⟩
    linarith [this.1]
  · -- the level is below the eigenvalue `1`: the window loses the eigenvalue `0`
    have key := e3 (-a) ⟨le_rfl, by linarith⟩ a ⟨by linarith, le_rfl⟩
      (by norm_num; linarith) (by norm_num; exact hgt.ne')
    obtain ⟨s, hs, hps⟩ := exists_lt_of_eventually_nhdsWithin_Icc hσ le_rfl key
    have hs1 : s < 1 / 2 := hs.2
    simp only [hs1, if_true, lt_irrefl, if_false, Set.mem_Icc] at hps
    have := hps.mp ⟨by linarith, ha0.le⟩
    linarith [this.2]

/-- The level `2` is no gap level of the multiplier that jumps from `-1` to `1`: its window sees
the jump. -/
theorem not_isGapLevel_jump_two :
    ¬ IsGapLevel
      (fun t => ((if t < 1 / 2 then (-1 : ℝ) else 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 2 := by
  rw [isGapLevel_smul_one_iff (fun t => if t < 1 / 2 then (-1 : ℝ) else 1)]
  intro h
  have key := (h.2 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2 0 (by norm_num) 2 (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨s, hs, hps⟩ := exists_lt_of_eventually_nhdsWithin_Icc (by norm_num) (by norm_num) key
  have hs1 : s < 1 / 2 := hs.2
  norm_num [hs1] at hps

/-- An eigenvalue that jumps over a window is not seen by it: the multiplier that jumps from
`-1` to `1` at `t = 1 / 2` has the gap level `1 / 2` over `[0, 1]`, whose window holds no
eigenvalue at any time, and its spectral flow is zero, not one.  The continuity asked of a family
concerns the eigenvalues inside the windows used and nothing else. -/
theorem isSpectralFlow_jump_iff (n : ℤ) :
    IsSpectralFlow
      (fun t => ((if t < 1 / 2 then (-1 : ℝ) else 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 n ↔
      n = 0 := by
  have g : IsGapLevel
      (fun t => ((if t < 1 / 2 then (-1 : ℝ) else 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 (1 / 2) := by
    rw [isGapLevel_smul_one_iff (fun t => if t < 1 / 2 then (-1 : ℝ) else 1)]
    refine ⟨by norm_num, fun t _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num, ?_⟩⟩
    intro x hx y hy _ _
    refine Eventually.of_forall fun s => ?_
    have hout : ∀ u : ℝ, (if u < 1 / 2 then (-1 : ℝ) else 1) ∉ Set.Icc x y := by
      intro u hu
      split_ifs at hu
      · linarith [hu.1, hx.1]
      · linarith [hu.2, hy.2]
    exact iff_of_false (hout s) (hout t)
  rw [isSpectralFlow_iff_of_isGapLevel zero_le_one g]
  simp only [eigenCount_smul_one]
  norm_num

end NonExamples

section Domain

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Only eigenvectors in the domain count: the identity of the plane, with the first coordinate
axis as its domain, has the eigenvalue one with multiplicity one. -/
theorem eigenCount_id_on_line :
    eigenCount ((LinearMap.id : End ℝ (ℝ × ℝ)).toPMap (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) {1}
      = 1 := by
  have hS : spectralSubspace
      ((LinearMap.id : End ℝ (ℝ × ℝ)).toPMap (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))) {1}
      = LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    unfold spectralSubspace
    rw [iSup_singleton]
    ext x
    rw [mem_eigenspace_iff]
    constructor
    · rintro ⟨hx, -⟩
      exact hx
    · intro hx
      exact ⟨hx, by simp⟩
  unfold eigenCount
  rw [hS, LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  simp

/-- The identity of the plane, defined everywhere, has the eigenvalue one with multiplicity
two. -/
theorem eigenCount_id_plane :
    eigenCount ((LinearMap.id : End ℝ (ℝ × ℝ)).toPMap ⊤) {1} = 2 := by
  have hS : spectralSubspace ((LinearMap.id : End ℝ (ℝ × ℝ)).toPMap ⊤) {1} = ⊤ := by
    unfold spectralSubspace
    rw [iSup_singleton, eigenspace_toPMap_top]
    ext x
    simp
  unfold eigenCount
  rw [hS, finrank_top]
  simp

/-- Two families on possibly different spaces whose eigenspaces correspond under an injective
linear map have the same spectral flows.  This covers conjugation by a linear isomorphism and
the enlargement of the ambient space of a partially defined operator. -/
theorem isSpectralFlow_iff_of_map_eigenspace {D : ℝ → (V →ₗ.[ℝ] V)} {D' : ℝ → (W →ₗ.[ℝ] W)}
    (j : V →ₗ[ℝ] W) (hj : Function.Injective j)
    (h : ∀ t μ, eigenspace (D' t) μ = (eigenspace (D t) μ).map j) (α β : ℝ) (n : ℤ) :
    IsSpectralFlow D' α β n ↔ IsSpectralFlow D α β n := by
  have hS : ∀ t s, spectralSubspace (D' t) s = (spectralSubspace (D t) s).map j := by
    intro t s
    unfold spectralSubspace
    simp_rw [h, Submodule.map_iSup]
  have hcount : ∀ t s, eigenCount (D' t) s = eigenCount (D t) s := by
    intro t s
    unfold eigenCount
    rw [hS]
    exact (Submodule.equivMapOfInjective j hj _).finrank_eq.symm
  have hfd : ∀ t s, FiniteDimensional ℝ (spectralSubspace (D' t) s) ↔
      FiniteDimensional ℝ (spectralSubspace (D t) s) := by
    intro t s
    rw [hS]
    exact ⟨fun hfin => LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective j hj _).symm,
      fun hfin => LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective j hj _)⟩
  have hbot : ∀ t μ, eigenspace (D' t) μ = ⊥ ↔ eigenspace (D t) μ = ⊥ := by
    intro t μ
    rw [h]
    exact (Submodule.map_injective_of_injective hj).eq_iff' (Submodule.map_bot j)
  have hgap : ∀ σ τ a, IsGapLevel D' σ τ a ↔ IsGapLevel D σ τ a := by
    intro σ τ a
    unfold IsGapLevel
    simp_rw [hbot, hcount, hfd]
  unfold IsSpectralFlow IsPartitionCount
  simp_rw [hgap, hcount]

/-- Conjugating every operator of a family by one linear isomorphism does not change the
spectral flows. -/
theorem isSpectralFlow_conj_iff (e : V ≃ₗ[ℝ] W) (D : ℝ → End ℝ V) (α β : ℝ) (n : ℤ) :
    IsSpectralFlow (fun t => (e.conj (D t)).toPMap ⊤) α β n ↔
      IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n := by
  apply isSpectralFlow_iff_of_map_eigenspace e.toLinearMap e.injective
  intro t μ
  rw [eigenspace_toPMap_top, eigenspace_toPMap_top]
  ext x
  rw [End.mem_eigenspace_iff, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, by simp⟩
    rw [End.mem_eigenspace_iff]
    apply e.injective
    simpa [LinearEquiv.conj_apply] using hx
  · rintro ⟨y, hy, rfl⟩
    rw [End.mem_eigenspace_iff] at hy
    simp [LinearEquiv.conj_apply, hy]

end Domain

section DirectSum

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The direct sum of two operators defined everywhere is Mathlib's product of linear maps,
defined on the whole product space. -/
theorem directSum_toPMap_top (S : End ℝ V) (T : End ℝ W) :
    directSum (S.toPMap ⊤) (T.toPMap ⊤) = (S.prodMap T).toPMap ⊤ :=
  directSum_toPMap S T

/-- The eigenvalues of a direct sum are those of the summands, with the multiplicities added:
the direct sum of the multiplications by `c` and by `d` on the real line has in `s` as many
eigenvalues as there are numbers among `c` and `d` that lie in `s`. -/
theorem eigenCount_directSum_smul_one (c d : ℝ) (s : Set ℝ) :
    eigenCount (directSum ((c • (1 : End ℝ ℝ)).toPMap ⊤) ((d • (1 : End ℝ ℝ)).toPMap ⊤)) s =
      Set.indicator s 1 c + Set.indicator s 1 d := by
  rw [eigenCount_directSum, eigenCount_smul_one, eigenCount_smul_one]

/-- **The spectral flow is additive under direct sums**: if the family `D₁` has spectral flow
`n` and the family `D₂` has spectral flow `m` over `[α, β]`, then the family of the direct sums
`D₁ t ⊕ D₂ t` has spectral flow `n + m`.  The partitions and levels that count `n` and `m` need
not agree. -/
theorem isSpectralFlow_directSum {D₁ : ℝ → (V →ₗ.[ℝ] V)} {D₂ : ℝ → (W →ₗ.[ℝ] W)} {α β : ℝ}
    {n m : ℤ} (h₁ : IsSpectralFlow D₁ α β n) (h₂ : IsSpectralFlow D₂ α β m) :
    IsSpectralFlow (fun t => directSum (D₁ t) (D₂ t)) α β (n + m) :=
  h₁.directSum h₂

/-- An eigenvalue of multiplicity two that rises through zero gives spectral flow two: the
direct sum of the rising eigenvalue `t - 1 / 2` with itself. -/
theorem isSpectralFlow_directSum_rising_iff (n : ℤ) :
    IsSpectralFlow (fun t => directSum (((t - 1 / 2) • (1 : End ℝ ℝ)).toPMap ⊤)
      (((t - 1 / 2) • (1 : End ℝ ℝ)).toPMap ⊤)) 0 1 n ↔ n = 2 := by
  have h := isSpectralFlow_directSum ((isSpectralFlow_rising 1).mpr rfl)
    ((isSpectralFlow_rising 1).mpr rfl)
  exact ⟨fun hn => hn.eq h, fun hn => hn ▸ h⟩

/-- A rising and a falling eigenvalue cancel: the direct sum of the eigenvalues `t - 1 / 2` and
`1 / 2 - t` has spectral flow zero over `[0, 1]`. -/
theorem isSpectralFlow_directSum_rising_falling_iff (n : ℤ) :
    IsSpectralFlow (fun t => directSum (((t - 1 / 2) • (1 : End ℝ ℝ)).toPMap ⊤)
      (((1 / 2 - t) • (1 : End ℝ ℝ)).toPMap ⊤)) 0 1 n ↔ n = 0 := by
  have h := isSpectralFlow_directSum ((isSpectralFlow_rising 1).mpr rfl)
    ((isSpectralFlow_falling (-1)).mpr rfl)
  exact ⟨fun hn => hn.eq h, fun hn => hn ▸ h⟩

end DirectSum

section Uniqueness

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D : ℝ → (V →ₗ.[𝕜] V)} {α β : ℝ} {n m : ℤ}

/-- The family `D` has locally constant eigenvalue counts over `[α, β]`: whenever `x` and `y`
are not eigenvalues of `D t₀` and the spectral subspace of `D t₀` for `[x, y]` is
finite-dimensional, then for `t` in `[α, β]` near `t₀` the spectral subspace of `D t` for
`[x, y]` is finite-dimensional of the same dimension.  So the eigenvalues in a window move
without jumping over its ends.  Continuous families of symmetric operators on a
finite-dimensional inner product space have this property
(`hasLocallyConstantEigenCount_of_isSymmetric`); the family that jumps from `-1` to `1` does
not (`not_hasLocallyConstantEigenCount_jump`). -/
def HasLocallyConstantEigenCount (D : ℝ → (V →ₗ.[𝕜] V)) (α β : ℝ) : Prop :=
  ∀ t₀ ∈ Set.Icc α β, ∀ x y : ℝ, eigenspace (D t₀) x = ⊥ → eigenspace (D t₀) y = ⊥ →
    FiniteDimensional 𝕜 (spectralSubspace (D t₀) (Set.Icc x y)) →
    ∀ᶠ t in 𝓝[Set.Icc α β] t₀, FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc x y)) ∧
      eigenCount (D t) (Set.Icc x y) = eigenCount (D t₀) (Set.Icc x y)

/-- For a family with locally constant eigenvalue counts over `[α, β]`, a positive number `a`
is a gap level over a part `[σ, τ]` of `[α, β]` as soon as, for every `t` in `[σ, τ]`, neither
`a` nor `-a` is an eigenvalue of `D t` and finitely many eigenvalues of `D t` lie in
`[-a, a]`: the eigenvalues in the window then move continuously. -/
theorem HasLocallyConstantEigenCount.isGapLevel (hD : HasLocallyConstantEigenCount D α β)
    {σ τ a : ℝ} (hsub : Set.Icc σ τ ⊆ Set.Icc α β) (ha : 0 < a)
    (h : ∀ t ∈ Set.Icc σ τ, eigenspace (D t) a = ⊥ ∧ eigenspace (D t) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a))) :
    IsGapLevel D σ τ a := by
  refine ⟨ha, fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2, fun x hx y hy hxe hye => ?_⟩⟩
  have := (h t ht).2.2
  have hfin : FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc x y)) :=
    Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (D t) (Set.Icc_subset_Icc hx.1 hy.2))
  exact ((hD t (hsub ht) x y hxe hye hfin).mono fun _ hs => hs.2).filter_mono
    (nhdsWithin_mono t hsub)

/-- For a family with locally constant eigenvalue counts, the gap levels over `[α, β]` are the
positive numbers `a` such that `a` and `-a` are never eigenvalues and the windows `[-a, a]` hold
finitely many eigenvalues. -/
theorem HasLocallyConstantEigenCount.isGapLevel_iff (hD : HasLocallyConstantEigenCount D α β)
    {a : ℝ} :
    IsGapLevel D α β a ↔ 0 < a ∧ ∀ t ∈ Set.Icc α β, eigenspace (D t) a = ⊥ ∧
      eigenspace (D t) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a)) :=
  ⟨fun h => ⟨h.1, fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.1, (h.2 t ht).2.2.1⟩⟩,
    fun h => hD.isGapLevel subset_rfl h.1 h.2⟩

/-- For a family with locally constant eigenvalue counts, a number that is not an eigenvalue of
`D t₀` is not an eigenvalue of `D t` for `t` near `t₀`. -/
theorem HasLocallyConstantEigenCount.eventually_eigenspace_eq_bot
    (hD : HasLocallyConstantEigenCount D α β) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc α β) {μ : ℝ}
    (hμ : eigenspace (D t₀) μ = ⊥) : ∀ᶠ t in 𝓝[Set.Icc α β] t₀, eigenspace (D t) μ = ⊥ := by
  have hfin : FiniteDimensional 𝕜 (spectralSubspace (D t₀) (Set.Icc μ μ)) := by
    rw [spectralSubspace_Icc_self, hμ]
    infer_instance
  filter_upwards [hD t₀ ht₀ μ μ hμ hμ hfin] with t ht
  obtain ⟨h1, h2⟩ := ht
  unfold eigenCount at h2
  rw [spectralSubspace_Icc_self] at h1 h2
  rw [spectralSubspace_Icc_self, hμ, finrank_bot] at h2
  exact Submodule.finrank_eq_zero.mp h2

/-- For a family with locally constant eigenvalue counts, a positive number `a` such that
neither `a` nor `-a` is an eigenvalue of `D t₀` and finitely many eigenvalues of `D t₀` lie in
`[-a, a]` is a gap level over all short intervals near `t₀`. -/
theorem HasLocallyConstantEigenCount.exists_isOpen_forall_isGapLevel
    (hD : HasLocallyConstantEigenCount D α β) {t₀ a : ℝ} (ht₀ : t₀ ∈ Set.Icc α β) (ha : 0 < a)
    (h1 : eigenspace (D t₀) a = ⊥) (h2 : eigenspace (D t₀) (-a) = ⊥)
    (h3 : FiniteDimensional 𝕜 (spectralSubspace (D t₀) (Set.Icc (-a) a))) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
      ∀ σ τ, Set.Icc σ τ ⊆ U ∩ Set.Icc α β → IsGapLevel D σ τ a := by
  have hev : ∀ᶠ t in 𝓝[Set.Icc α β] t₀, eigenspace (D t) a = ⊥ ∧ eigenspace (D t) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a)) := by
    filter_upwards [hD.eventually_eigenspace_eq_bot ht₀ h1,
      hD.eventually_eigenspace_eq_bot ht₀ h2, hD t₀ ht₀ (-a) a h2 h1 h3] with t e1 e2 e3
    exact ⟨e1, e2, e3.1⟩
  obtain ⟨U, hUo, hUt, hU⟩ := mem_nhdsWithin.mp hev
  exact ⟨U, hUo, hUt, fun σ τ hsub =>
    hD.isGapLevel (hsub.trans Set.inter_subset_right) ha fun t ht => hU (hsub ht)⟩

/-- **Existence of the spectral flow.**  A family with locally constant eigenvalue counts, each
of whose operators has finitely many eigenvalues in some window `[-a, a]` with `a` and `-a`
not eigenvalues, has a spectral flow over `[α, β]`. -/
theorem exists_isSpectralFlow_of_hasLocallyConstantEigenCount (hαβ : α ≤ β)
    (hD : HasLocallyConstantEigenCount D α β)
    (hdisc : ∀ t ∈ Set.Icc α β, ∃ a : ℝ, 0 < a ∧ eigenspace (D t) a = ⊥ ∧
      eigenspace (D t) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a))) :
    ∃ n, IsSpectralFlow D α β n := by
  choose! a ha0 ha1 ha2 ha3 using hdisc
  choose U hUo hUt hUg using fun t₀ : Set.Icc α β =>
    hD.exists_isOpen_forall_isGapLevel t₀.2 (ha0 t₀ t₀.2) (ha1 t₀ t₀.2) (ha2 t₀ t₀.2)
      (ha3 t₀ t₀.2)
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hUo i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUt x⟩)
  choose i hi using hc
  refine ⟨_, (isSpectralFlow_iff_isPartitionCount.mpr ⟨m, fun n => (t n : ℝ),
    fun n => a (i n), ht0, hm m le_rfl,
    fun n _ => ⟨htm (Nat.le_succ n), hUg (i n) _ _ ?_⟩, rfl⟩)⟩
  intro s hs
  have hsI : s ∈ Set.Icc α β := ⟨(t n).2.1.trans hs.1, hs.2.trans (t (n + 1)).2.2⟩
  exact ⟨hi n (show (⟨s, hsI⟩ : Set.Icc α β) ∈ Set.Icc (t n) (t (n + 1)) from ⟨hs.1, hs.2⟩),
    hsI⟩

/-- **The spectral flow is well defined** for a family with locally constant eigenvalue counts
each of whose operators has finitely many eigenvalues in some window `[-a, a]` with `a` and
`-a` not eigenvalues: there is exactly one spectral flow over `[α, β]`. -/
theorem existsUnique_isSpectralFlow (hαβ : α ≤ β) (hD : HasLocallyConstantEigenCount D α β)
    (hdisc : ∀ t ∈ Set.Icc α β, ∃ a : ℝ, 0 < a ∧ eigenspace (D t) a = ⊥ ∧
      eigenspace (D t) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D t) (Set.Icc (-a) a))) :
    ∃! n, IsSpectralFlow D α β n := by
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_of_hasLocallyConstantEigenCount hαβ hD hdisc
  exact ⟨n, hn, fun m hm => hm.eq hn⟩

end Uniqueness

section LocallyConstant

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- A family that is diagonal in a fixed basis, with continuous eigenvalue functions `lam i` of
which only finitely many come near any window, has locally constant eigenvalue counts. -/
theorem hasLocallyConstantEigenCount_of_diag (b : Basis ι ℝ V) {D : ℝ → End ℝ V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β))
    (hfin : ∀ t₀ ∈ Set.Icc α β, ∀ x y : ℝ, ∃ s : Set ι, s.Finite ∧
      ∀ᶠ t in 𝓝[Set.Icc α β] t₀, ∀ i, lam i t ∈ Set.Icc x y → i ∈ s) :
    HasLocallyConstantEigenCount (fun t => (D t).toPMap ⊤) α β := by
  intro t₀ ht₀ x y hx hy hfd
  have hne : ∀ μ : ℝ, eigenspace ((D t₀).toPMap ⊤) μ = ⊥ → ∀ i, lam i t₀ ≠ μ := by
    intro μ hμ i hi
    have hmem : b i ∈ eigenspace ((D t₀).toPMap ⊤) μ := by
      rw [eigenspace_toPMap_top, End.mem_eigenspace_iff, hD, hi]
    rw [hμ] at hmem
    exact b.ne_zero i hmem
  obtain ⟨s, hs, hev⟩ := hfin t₀ ht₀ x y
  have hi : ∀ i ∈ s, ∀ᶠ t in 𝓝[Set.Icc α β] t₀,
      (lam i t ∈ Set.Icc x y ↔ lam i t₀ ∈ Set.Icc x y) := by
    intro i _
    have hct : Tendsto (lam i) (𝓝[Set.Icc α β] t₀) (𝓝 (lam i t₀)) := hc i t₀ ht₀
    by_cases hmem : lam i t₀ ∈ Set.Icc x y
    · have hmem' : lam i t₀ ∈ Set.Ioo x y :=
        ⟨lt_of_le_of_ne hmem.1 (hne x hx i).symm, lt_of_le_of_ne hmem.2 (hne y hy i)⟩
      filter_upwards [hct (isOpen_Ioo.mem_nhds hmem')] with t ht
      exact iff_of_true (Set.Ioo_subset_Icc_self ht) hmem
    · rcases not_and_or.mp hmem with h | h
      · filter_upwards [hct (isOpen_Iio.mem_nhds (not_le.mp h))] with t ht
        exact iff_of_false (fun h' => absurd h'.1 (not_le.mpr ht)) hmem
      · filter_upwards [hct (isOpen_Ioi.mem_nhds (not_le.mp h))] with t ht
        exact iff_of_false (fun h' => absurd h'.2 (not_le.mpr ht)) hmem
  filter_upwards [(Filter.eventually_all_finite hs).mpr hi, hev] with t ht1 ht2
  have hset : {i | lam i t ∈ Set.Icc x y} = {i | lam i t₀ ∈ Set.Icc x y} := by
    ext i
    by_cases his : i ∈ s
    · exact ht1 i his
    · exact iff_of_false (fun h => his (ht2 i h))
        (fun h => his (hev.self_of_nhdsWithin ht₀ i h))
  rw [finiteDimensional_spectralSubspace_iff_of_diag b (D t₀) (fun i => lam i t₀) (hD t₀)] at hfd
  rw [finiteDimensional_spectralSubspace_iff_of_diag b (D t) (fun i => lam i t) (hD t),
    eigenCount_of_diag b (D t) (fun i => lam i t) (hD t),
    eigenCount_of_diag b (D t₀) (fun i => lam i t₀) (hD t₀), hset]
  exact ⟨hfd, rfl⟩

/-- A family that is diagonal in a finite basis with continuous eigenvalue functions has
locally constant eigenvalue counts. -/
theorem hasLocallyConstantEigenCount_of_diag_finite [Finite ι] (b : Basis ι ℝ V)
    {D : ℝ → End ℝ V} (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) :
    HasLocallyConstantEigenCount (fun t => (D t).toPMap ⊤) α β :=
  hasLocallyConstantEigenCount_of_diag b lam hD hc fun _ _ _ _ =>
    ⟨Set.univ, Set.finite_univ, Filter.Eventually.of_forall fun _ i _ => Set.mem_univ i⟩

/-- The family with eigenvalues `i + t`, `i ∈ ℤ`, on an infinite-dimensional space has locally
constant eigenvalue counts over every interval. -/
theorem hasLocallyConstantEigenCount_shiftFamily (α β : ℝ) :
    HasLocallyConstantEigenCount (fun t => (shiftFamily t).toPMap ⊤) α β := by
  refine hasLocallyConstantEigenCount_of_diag Finsupp.basisSingleOne
    (fun (i : ℤ) (t : ℝ) => (i : ℝ) + t) shiftFamily_apply_single (fun i => by fun_prop) ?_
  intro t₀ _ x y
  refine ⟨Set.Icc ⌊x - t₀ - 1⌋ ⌈y - t₀ + 1⌉, Set.finite_Icc _ _, ?_⟩
  have hmem : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝[Set.Icc α β] t₀ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hmem] with t ht i hi
  have h1 : ((⌊x - t₀ - 1⌋ : ℤ) : ℝ) ≤ x - t₀ - 1 := Int.floor_le _
  have h2 : y - t₀ + 1 ≤ ((⌈y - t₀ + 1⌉ : ℤ) : ℝ) := Int.le_ceil _
  have h3 : ((⌊x - t₀ - 1⌋ : ℤ) : ℝ) ≤ i := by linarith [hi.1, ht.2]
  have h4 : (i : ℝ) ≤ ((⌈y - t₀ + 1⌉ : ℤ) : ℝ) := by linarith [hi.2, ht.1]
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- The multiplier that jumps from `-1` to `1` does not have locally constant eigenvalue counts:
at the jump the part `[0, 2]` of the line gains an eigenvalue. -/
theorem not_hasLocallyConstantEigenCount_jump :
    ¬ HasLocallyConstantEigenCount
      (fun t => ((if t < 1 / 2 then (-1 : ℝ) else 1) • (1 : End ℝ ℝ)).toPMap ⊤) 0 1 := by
  intro h
  have key := h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 2
    ((eigenspace_smul_one_eq_bot_iff _ _).mpr (by norm_num))
    ((eigenspace_smul_one_eq_bot_iff _ _).mpr (by norm_num)) inferInstance
  obtain ⟨s, hs, -, hps⟩ :=
    exists_lt_of_eventually_nhdsWithin_Icc (by norm_num) (by norm_num) key
  have hs1 : s < 1 / 2 := hs.2
  simp only [eigenCount_smul_one] at hps
  norm_num [hs1] at hps

end LocallyConstant

section Symmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- On a finite-dimensional space a real number that is not an eigenvalue of an operator is not
in its spectrum. -/
theorem notMem_spectrum_toContinuousLinearMap [CompleteSpace E] (T : E →ₗ[𝕜] E) {μ : ℝ}
    (h : eigenspace (T.toPMap ⊤) μ = ⊥) :
    (μ : 𝕜) ∉ spectrum 𝕜 (LinearMap.toContinuousLinearMap T) := by
  rw [eigenspace_toPMap_top_coe, End.eigenspace_def, LinearMap.ker_eq_bot] at h
  rw [spectrum.notMem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective
      (algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - LinearMap.toContinuousLinearMap T) := by
    intro v w hvw
    apply h
    have := congrArg Neg.neg hvw
    simpa [Algebra.algebraMap_eq_smul_one] using this
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f :=
    ((algebraMap 𝕜 (E →L[𝕜] E) (μ : 𝕜) - LinearMap.toContinuousLinearMap T : E →L[𝕜] E) :
      E →ₗ[𝕜] E))).mp hinj⟩

/-- A family of operators on a finite-dimensional space that is continuous on every vector is
continuous for the operator norm. -/
theorem continuousOn_toContinuousLinearMap {D : ℝ → E →ₗ[𝕜] E} {α β : ℝ}
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) :
    ContinuousOn (fun t => LinearMap.toContinuousLinearMap (D t)) (Set.Icc α β) :=
  continuousOn_clm_apply.mpr hcont

/-- The eigenvalues of a continuous family of operators on a finite-dimensional inner product
space over a compact interval are bounded. -/
theorem exists_forall_eigenspace_eq_bot {D : ℝ → E →ₗ[𝕜] E} {α β : ℝ}
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc α β, ∀ μ : ℝ, C ≤ |μ| →
      eigenspace ((D t).toPMap ⊤) μ = ⊥ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_toContinuousLinearMap hcont)
  refine ⟨|K| + 1, by positivity, fun t ht μ hμ => ?_⟩
  rw [eigenspace_toPMap_top_coe, Submodule.eq_bot_iff]
  intro v hv
  rw [End.mem_eigenspace_iff] at hv
  have h1 : ‖D t v‖ ≤ K * ‖v‖ :=
    ((LinearMap.toContinuousLinearMap (D t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg v))
  rw [hv, norm_smul, RCLike.norm_ofReal] at h1
  have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v, le_abs_self K]
  exact norm_le_zero_iff.mp h2

/-- For a symmetric operator on a finite-dimensional inner product space over `𝕜`, the
eigenvalues in `s` and those outside `s`, counted with multiplicity over `𝕜`, make up the
dimension of the space over `𝕜`: the operator is diagonal with real eigenvalues. -/
theorem eigenCount_add_eigenCount_compl {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s + eigenCount (T.toPMap ⊤) sᶜ = finrank 𝕜 E := by
  have hd : ∀ i, T ((hT.eigenvectorBasis rfl).toBasis i) =
      ((hT.eigenvalues rfl i : ℝ) : 𝕜) • (hT.eigenvectorBasis rfl).toBasis i := by
    simp [hT.apply_eigenvectorBasis rfl]
  rw [eigenCount_diagonal_ofReal _ T _ hd, eigenCount_diagonal_ofReal _ T _ hd]
  have := Set.ncard_add_ncard_compl {i | hT.eigenvalues rfl i ∈ s}
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact this

/-- **Gap levels of a continuous family of symmetric operators** on a finite-dimensional inner
product space over `𝕜`: the positive numbers `a` such that neither `a` nor `-a` is an
eigenvalue of an operator of the family.  The eigenvalues in the window then move continuously:
for self-adjoint operators that depend continuously on the parameter, the condition on the
numbers of eigenvalues in the definition of a gap level holds by itself. -/
theorem isGapLevel_of_isSymmetric {D : ℝ → E →ₗ[𝕜] E} {α β a : ℝ} (ha : 0 < a)
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β))
    (h : ∀ t ∈ Set.Icc α β, eigenspace ((D t).toPMap ⊤) a = ⊥ ∧
      eigenspace ((D t).toPMap ⊤) (-a) = ⊥) :
    IsGapLevel (fun t => (D t).toPMap ⊤) α β a := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  refine isGapLevel_of_isSelfAdjoint (B := fun t => LinearMap.toContinuousLinearMap (D t)) ha
    (continuousOn_toContinuousLinearMap hcont)
    (fun t ht => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hsymm t ht))
    (fun t ht => notMem_spectrum_toContinuousLinearMap (D t) (h t ht).1)
    (fun t ht => notMem_spectrum_toContinuousLinearMap (D t) (h t ht).2)
    (fun t _ => ?_) (fun t _ μ _ => inferInstance)
  refine ((End.finite_hasEigenvalue (D t)).preimage
    (RCLike.ofReal_injective (K := 𝕜)).injOn).subset fun μ hμ => ?_
  by_contra hne
  refine notMem_spectrum_toContinuousLinearMap (D t) ?_ hμ.2
  rw [eigenspace_toPMap_top_coe]
  by_contra hbot
  exact hne (End.hasEigenvalue_iff.mpr hbot)

/-- A continuous family of symmetric operators on a finite-dimensional inner product space
over `𝕜` has locally constant eigenvalue counts. -/
theorem hasLocallyConstantEigenCount_of_isSymmetric {D : ℝ → E →ₗ[𝕜] E} {α β : ℝ}
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) :
    HasLocallyConstantEigenCount (fun t => (D t).toPMap ⊤) α β := by
  intro t₀ ht₀ x y hx hy _
  obtain ⟨C, hC0, hC⟩ := exists_forall_eigenspace_eq_bot hcont
  have hle : C ≤ abs (C + |x| + |y|) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [abs_nonneg x, abs_nonneg y]
  have hgap : IsGapLevel (fun t => (D t).toPMap ⊤) α β (C + |x| + |y|) :=
    isGapLevel_of_isSymmetric (by positivity) hsymm hcont fun t ht =>
      ⟨hC t ht _ hle, hC t ht _ (by rwa [abs_neg])⟩
  have hmem : ∀ z : ℝ, |z| ≤ |x| + |y| → z ∈ Set.Icc (-(C + |x| + |y|)) (C + |x| + |y|) :=
    fun z hz => ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
  exact ((hgap.2 t₀ ht₀).2.2.2 x (hmem x (by linarith [abs_nonneg y])) y
    (hmem y (by linarith [abs_nonneg x])) hx hy).mono fun t ht => ⟨inferInstance, ht⟩

/-- A continuous family of symmetric operators on a finite-dimensional inner product space
over `𝕜` has a spectral flow: the number of non-negative eigenvalues, counted with multiplicity
over `𝕜`, of the last operator minus that of the first. -/
theorem isSpectralFlow_of_isSymmetric {D : ℝ → E →ₗ[𝕜] E} {α β : ℝ} (hαβ : α ≤ β)
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β
      ((eigenCount ((D β).toPMap ⊤) (Set.Ici 0) : ℤ) -
        eigenCount ((D α).toPMap ⊤) (Set.Ici 0)) := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eigenspace_eq_bot hcont
  have hgap : IsGapLevel (fun t => (D t).toPMap ⊤) α β C :=
    isGapLevel_of_isSymmetric hC0 hsymm hcont fun t ht =>
      ⟨hC t ht C (le_abs_self C), hC t ht (-C) (by rw [abs_neg]; exact le_abs_self C)⟩
  have hIci : ∀ t ∈ Set.Icc α β, eigenCount ((D t).toPMap ⊤) (Set.Icc 0 C) =
      eigenCount ((D t).toPMap ⊤) (Set.Ici 0) := by
    intro t ht
    unfold eigenCount
    rw [spectralSubspace_eq_of_subset ((D t).toPMap ⊤) (s := Set.Icc 0 C) (s' := Set.Ici 0)
      (fun μ hμ => hμ.1) (fun μ hμ hμ' => hC t ht μ ?_)]
    have h0 : (0 : ℝ) ≤ μ := hμ
    rw [abs_of_nonneg h0]
    by_contra hlt
    exact hμ' ⟨h0, (not_le.mp hlt).le⟩
  have := isSpectralFlow_of_isGapLevel hαβ hgap
  rwa [hIci β ⟨hαβ, le_rfl⟩, hIci α ⟨le_rfl, hαβ⟩] at this

/-- **The spectral flow of a continuous family of symmetric operators** on a
finite-dimensional inner product space over `𝕜` exists and is the number of non-negative
eigenvalues of the last operator minus that of the first, counted with multiplicity over `𝕜`. -/
theorem isSpectralFlow_iff_of_isSymmetric {D : ℝ → E →ₗ[𝕜] E} {α β : ℝ} (hαβ : α ≤ β)
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = (eigenCount ((D β).toPMap ⊤) (Set.Ici 0) : ℤ) -
        eigenCount ((D α).toPMap ⊤) (Set.Ici 0) := by
  constructor
  · intro h
    exact h.eq (isSpectralFlow_of_isSymmetric hαβ hsymm hcont)
  · rintro rfl
    exact isSpectralFlow_of_isSymmetric hαβ hsymm hcont

/-- **Invariance under homotopy relative to the end points**, in finite dimension: two
continuous families of symmetric operators on a finite-dimensional inner product space with the
same first operator and the same last operator have the same spectral flow.  Any two such
families are homotopic relative to the end points, through the families
`(1 - s) • D t + s • D' t` of symmetric operators. -/
theorem IsSpectralFlow.eq_of_isSymmetric {D D' : ℝ → E →ₗ[𝕜] E} {α β : ℝ} {n m : ℤ}
    (hαβ : α ≤ β) (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β))
    (hsymm' : ∀ t ∈ Set.Icc α β, (D' t).IsSymmetric)
    (hcont' : ∀ v, ContinuousOn (fun t => D' t v) (Set.Icc α β))
    (hα : D α = D' α) (hβ : D β = D' β)
    (h : IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n)
    (h' : IsSpectralFlow (fun t => (D' t).toPMap ⊤) α β m) : n = m := by
  rw [isSpectralFlow_iff_of_isSymmetric hαβ hsymm hcont] at h
  rw [isSpectralFlow_iff_of_isSymmetric hαβ hsymm' hcont'] at h'
  rw [h, h', hα, hβ]

end Symmetric

section Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {α β : ℝ}

/-- The number of eigenvalues in `s` of a diagonal matrix with real entries, acting on
Euclidean space over `𝕜`, is the number of its diagonal entries in `s`. -/
theorem eigenCount_toEuclideanLin_diagonal_coe (d : ι → ℝ) (s : Set ℝ) :
    eigenCount ((Matrix.toEuclideanLin (Matrix.diagonal fun i => (d i : 𝕜))).toPMap ⊤) s =
      Set.ncard {i | d i ∈ s} :=
  eigenCount_diagonal_ofReal (EuclideanSpace.basisFun ι 𝕜).toBasis _ d (fun i => by
    ext j
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single, eq_comm, RCLike.real_smul_eq_coe_mul]) s

/-- **Spectral flow of a path of Hermitian matrices.**  For a continuous family `M t` of
Hermitian matrices over `𝕜`, acting on Euclidean space, the spectral flow over `[α, β]` exists,
is unique, and is the number of non-negative eigenvalues of `M β` minus the number of
non-negative eigenvalues of `M α`. -/
theorem isSpectralFlow_toEuclideanLin_iff_of_isHermitian {M : ℝ → Matrix ι ι 𝕜} (hαβ : α ≤ β)
    (hM : ContinuousOn M (Set.Icc α β)) (hherm : ∀ t ∈ Set.Icc α β, (M t).IsHermitian)
    (n : ℤ) :
    IsSpectralFlow (fun t => (Matrix.toEuclideanLin (M t)).toPMap ⊤) α β n ↔
      n = (eigenCount ((Matrix.toEuclideanLin (M β)).toPMap ⊤) (Set.Ici 0) : ℤ) -
        eigenCount ((Matrix.toEuclideanLin (M α)).toPMap ⊤) (Set.Ici 0) := by
  refine isSpectralFlow_iff_of_isSymmetric hαβ (fun t ht =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hherm t ht)) (fun v => ?_) n
  have h : (fun t => Matrix.toEuclideanLin (M t) v) =
      fun t => WithLp.toLp 2 ((M t).mulVec (WithLp.ofLp v)) := rfl
  rw [h, continuousOn_iff_continuous_domRestrict]
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuousOn_iff_continuous_domRestrict.mp hM).matrix_mulVec continuous_const)

/-- The number of eigenvalues in `s` of a real diagonal matrix, acting on Euclidean space, is
the number of its diagonal entries in `s`. -/
theorem eigenCount_toEuclideanLin_diagonal (d : ι → ℝ) (s : Set ℝ) :
    eigenCount ((Matrix.toEuclideanLin (Matrix.diagonal d)).toPMap ⊤) s =
      Set.ncard {i | d i ∈ s} :=
  eigenCount_toEuclideanLin_diagonal_coe (𝕜 := ℝ) d s

/-- **Spectral flow of a path of symmetric matrices.**  For a continuous family `M t` of real
symmetric matrices, acting on Euclidean space, the spectral flow over `[α, β]` exists, is
unique, and is the number of non-negative eigenvalues of `M β` minus the number of non-negative
eigenvalues of `M α`. -/
theorem isSpectralFlow_toEuclideanLin_iff {M : ℝ → Matrix ι ι ℝ} (hαβ : α ≤ β)
    (hM : ContinuousOn M (Set.Icc α β)) (hsymm : ∀ t ∈ Set.Icc α β, (M t).IsSymm) (n : ℤ) :
    IsSpectralFlow (fun t => (Matrix.toEuclideanLin (M t)).toPMap ⊤) α β n ↔
      n = (eigenCount ((Matrix.toEuclideanLin (M β)).toPMap ⊤) (Set.Ici 0) : ℤ) -
        eigenCount ((Matrix.toEuclideanLin (M α)).toPMap ⊤) (Set.Ici 0) :=
  isSpectralFlow_toEuclideanLin_iff_of_isHermitian hαβ hM (fun t ht =>
    (Matrix.conjTranspose_eq_transpose_of_trivial (M t)).trans (hsymm t ht)) n

/-- The family of symmetric matrices `!![t, 1 - t²; 1 - t², -2]` is not diagonal in any fixed
basis: its members at `t = 0` and `t = 1` do not commute, so the eigenvectors turn with `t`. -/
theorem not_commute_turning :
    ¬ Commute (!![(0 : ℝ), 1 - 0 ^ 2; 1 - 0 ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ)
      !![1, 1 - 1 ^ 2; 1 - 1 ^ 2, -2] := by
  intro h
  have := congr_fun (congr_fun h.eq 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- The spectral flow over `[-1, 1]` of the turning family `!![t, 1 - t²; 1 - t², -2]`, which is
diagonal with entries `-1, -2` at the start and `1, -2` at the end, is one, and no other integer
is a spectral flow of it: one eigenvalue becomes non-negative.  The eigenvalues of the matrices
in between are not computed. -/
theorem isSpectralFlow_turning_iff (n : ℤ) :
    IsSpectralFlow (fun t : ℝ =>
      (Matrix.toEuclideanLin (!![t, 1 - t ^ 2; 1 - t ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ)).toPMap ⊤)
      (-1) 1 n ↔ n = 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ => (!![t, 1 - t ^ 2; 1 - t ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ))
      (Set.Icc (-1) 1) := by
    apply Continuous.continuousOn
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hsymm : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (!![t, 1 - t ^ 2; 1 - t ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    intro t _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e1 : (!![(1 : ℝ), 1 - 1 ^ 2; 1 - 1 ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e2 : (!![(-1 : ℝ), 1 - (-1) ^ 2; 1 - (-1) ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![-1, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have c1 : Set.ncard {i : Fin 2 | (![1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = 1 := by
    have : {i : Fin 2 | (![1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = {0} := by
      ext i
      fin_cases i <;> simp
    rw [this, Set.ncard_singleton]
  have c2 : Set.ncard {i : Fin 2 | (![-1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = 0 := by
    have : {i : Fin 2 | (![-1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = ∅ := by
      ext i
      fin_cases i <;> simp
    rw [this, Set.ncard_empty]
  rw [isSpectralFlow_toEuclideanLin_iff (by norm_num) hcont hsymm]
  beta_reduce
  rw [e1, e2, eigenCount_toEuclideanLin_diagonal, eigenCount_toEuclideanLin_diagonal, c1, c2]
  norm_num

/-- The family of Hermitian matrices `!![t, i (1 - t²); -i (1 - t²), -2]` over the complex
numbers, diagonal with entries `-1, -2` at the start and `1, -2` at the end, has spectral flow
one over `[-1, 1]` and no other: one eigenvalue becomes non-negative, and its eigenspace, a
complex line, counts once. -/
theorem isSpectralFlow_complex_turning_iff (n : ℤ) :
    IsSpectralFlow (fun t : ℝ => (Matrix.toEuclideanLin
      (!![(t : ℂ), Complex.I * (1 - t ^ 2); -Complex.I * (1 - t ^ 2), -2] :
        Matrix (Fin 2) (Fin 2) ℂ)).toPMap ⊤) (-1) 1 n ↔ n = 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ => (!![(t : ℂ), Complex.I * (1 - t ^ 2); -Complex.I * (1 - t ^ 2), -2] :
        Matrix (Fin 2) (Fin 2) ℂ)) (Set.Icc (-1) 1) := by
    apply Continuous.continuousOn
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hherm : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (!![(t : ℂ), Complex.I * (1 - t ^ 2); -Complex.I * (1 - t ^ 2), -2] :
        Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    intro t _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have e1 : (!![((1 : ℝ) : ℂ), Complex.I * (1 - ((1 : ℝ) : ℂ) ^ 2);
      -Complex.I * (1 - ((1 : ℝ) : ℂ) ^ 2), -2] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun i => (((![1, -2] : Fin 2 → ℝ) i : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e2 : (!![((-1 : ℝ) : ℂ), Complex.I * (1 - ((-1 : ℝ) : ℂ) ^ 2);
      -Complex.I * (1 - ((-1 : ℝ) : ℂ) ^ 2), -2] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun i => (((![-1, -2] : Fin 2 → ℝ) i : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have c1 : Set.ncard {i : Fin 2 | (![1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = 1 := by
    have : {i : Fin 2 | (![1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = {0} := by
      ext i
      fin_cases i <;> simp
    rw [this, Set.ncard_singleton]
  have c2 : Set.ncard {i : Fin 2 | (![-1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = 0 := by
    have : {i : Fin 2 | (![-1, -2] : Fin 2 → ℝ) i ∈ Set.Ici 0} = ∅ := by
      ext i
      fin_cases i <;> simp
    rw [this, Set.ncard_empty]
  have k1 : eigenCount ((Matrix.toEuclideanLin (Matrix.diagonal fun i =>
      (((![1, -2] : Fin 2 → ℝ) i : ℝ) : ℂ))).toPMap ⊤) (Set.Ici 0) = 1 :=
    (eigenCount_toEuclideanLin_diagonal_coe (𝕜 := ℂ) ![1, -2] (Set.Ici 0)).trans c1
  have k2 : eigenCount ((Matrix.toEuclideanLin (Matrix.diagonal fun i =>
      (((![-1, -2] : Fin 2 → ℝ) i : ℝ) : ℂ))).toPMap ⊤) (Set.Ici 0) = 0 :=
    (eigenCount_toEuclideanLin_diagonal_coe (𝕜 := ℂ) ![-1, -2] (Set.Ici 0)).trans c2
  rw [isSpectralFlow_toEuclideanLin_iff_of_isHermitian (by norm_num) hcont hherm]
  beta_reduce
  rw [e1, e2, k1, k2]
  norm_num

end Matrix

section Hilbert

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- A bounded operator on a real Hilbert space that multiplies the vectors of a Hilbert basis by
real numbers is self-adjoint. -/
theorem isSelfAdjoint_of_hilbertBasis [CompleteSpace H] {T : H →L[ℝ] H} (b : HilbertBasis ι ℝ H)
    (lam : ι → ℝ) (hb : ∀ i, T (b i) = lam i • b i) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h1 := b.hasSum_inner_mul_inner (T x) y
  have h2 := b.hasSum_inner_mul_inner x (T y)
  have e : (fun i => ⟪T x, b i⟫_ℝ * ⟪b i, y⟫_ℝ) = fun i => ⟪x, b i⟫_ℝ * ⟪b i, T y⟫_ℝ := by
    funext i
    rw [real_inner_comm (b i) (T x), inner_hilbertBasis_apply hb i x,
      inner_hilbertBasis_apply hb i y, real_inner_comm (b i) x]
    ring
  rw [e] at h1
  exact h1.unique h2

/-- **Paths of self-adjoint operators on a Hilbert space have the spectral flow of Phillips.**
Let `B t` be bounded operators on a real Hilbert space, continuous in `t` for the operator norm
over `[α, β]`, each diagonal in a Hilbert basis with real eigenvalues `lam t i`, of which
finitely many lie in the window `[-a, a]`, and let neither `a` nor `-a` lie in the spectrum of
any `B t`.  Then every `B t` is self-adjoint, the family has a spectral flow over `[α, β]`, and
it is the number of eigenvalues of `B β` in `[0, a]` minus that of `B α`.  The condition on the
numbers of eigenvalues in the definition of a gap level follows here from the continuity for
the operator norm. -/
theorem isSpectralFlow_iff_of_hilbertBasis [CompleteSpace H] {B : ℝ → H →L[ℝ] H} {α β a : ℝ}
    (hαβ : α ≤ β) (ha : 0 < a) (hB : ContinuousOn B (Set.Icc α β)) (b : ℝ → HilbertBasis ι ℝ H)
    (lam : ℝ → ι → ℝ) (hb : ∀ t ∈ Set.Icc α β, ∀ i, B t (b t i) = lam t i • b t i)
    (hfin : ∀ t ∈ Set.Icc α β, {i | lam t i ∈ Set.Icc (-a) a}.Finite)
    (hpos : ∀ t ∈ Set.Icc α β, a ∉ spectrum ℝ (B t))
    (hneg : ∀ t ∈ Set.Icc α β, -a ∉ spectrum ℝ (B t)) (n : ℤ) :
    (∀ t ∈ Set.Icc α β, IsSelfAdjoint (B t)) ∧
      (IsSpectralFlow (fun t => (B t : H →ₗ[ℝ] H).toPMap ⊤) α β n ↔
        n = (eigenCount ((B β : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc 0 a) : ℤ) -
          (eigenCount ((B α : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc 0 a) : ℤ)) :=
  ⟨fun t ht => isSelfAdjoint_of_hilbertBasis (b t) (lam t) (hb t ht),
    isSpectralFlow_iff_of_isGapLevel hαβ
      (isGapLevel_of_hilbertBasis ha hB b lam hb hfin hpos hneg)⟩

end Hilbert

section SelfAdjoint

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Self-adjointness and continuity give the gap levels.**  Let `B t` be bounded self-adjoint
operators on a Hilbert space over `𝕜 = ℝ` or `ℂ`, continuous in `t` for the operator norm over
`[α, β]`, and let `a > 0` be such that all along `[α, β]` neither `a` nor `-a` is in the
spectrum of `B t` and the spectrum of `B t` meets `[-a, a]` in finitely many eigenvalues of
finite multiplicity.  Then the family has a spectral flow over `[α, β]`, and it is the number
of eigenvalues of `B β` in `[0, a]` minus that of `B α`.  No eigenbasis is given, and the
condition on the numbers of eigenvalues in the definition of a gap level is not assumed: it
follows from the self-adjointness and the continuity for the operator norm. -/
theorem isSpectralFlow_iff_of_isSelfAdjoint {B : ℝ → H →L[𝕜] H} {α β a : ℝ} (hαβ : α ≤ β)
    (ha : 0 < a) (hB : ContinuousOn B (Set.Icc α β))
    (hsa : ∀ t ∈ Set.Icc α β, IsSelfAdjoint (B t))
    (hpos : ∀ t ∈ Set.Icc α β, (a : 𝕜) ∉ spectrum 𝕜 (B t))
    (hneg : ∀ t ∈ Set.Icc α β, ((-a : ℝ) : 𝕜) ∉ spectrum 𝕜 (B t))
    (hfin : ∀ t ∈ Set.Icc α β,
      {μ : ℝ | μ ∈ Set.Icc (-a) a ∧ (μ : 𝕜) ∈ spectrum 𝕜 (B t)}.Finite)
    (hdim : ∀ t ∈ Set.Icc α β, ∀ μ ∈ Set.Icc (-a) a,
      FiniteDimensional 𝕜 (End.eigenspace (B t : End 𝕜 H) ((μ : ℝ) : 𝕜))) (n : ℤ) :
    IsSpectralFlow (fun t => (B t : H →ₗ[𝕜] H).toPMap ⊤) α β n ↔
      n = (eigenCount ((B β : H →ₗ[𝕜] H).toPMap ⊤) (Set.Icc 0 a) : ℤ) -
        (eigenCount ((B α : H →ₗ[𝕜] H).toPMap ⊤) (Set.Icc 0 a) : ℤ) :=
  isSpectralFlow_iff_of_isGapLevel hαβ (isGapLevel_of_isSelfAdjoint ha hB hsa hpos hneg hfin hdim)

/-- **Agreement with Phillips' spectral flow of bounded self-adjoint operators.**  If a
norm-continuous path `B` of bounded self-adjoint operators on a Hilbert space over `𝕜` has the
spectral flow `m` in the sense of `ContinuousLinearMap.IsSpectralFlow`, counted on a
subdivision with windows, then the family of its operators has the spectral flow `m` over
`[0, 1]`, and no other. -/
theorem isSpectralFlow_iff_of_phillips {B : unitInterval → H →L[𝕜] H} {m : ℤ}
    (h : ContinuousLinearMap.IsSpectralFlow B m) (n : ℤ) :
    IsSpectralFlow (fun s : ℝ =>
      (B (Set.projIcc 0 1 zero_le_one s) : H →ₗ[𝕜] H).toPMap ⊤) 0 1 n ↔ n = m :=
  ⟨fun hn => hn.eq h.isSpectralFlow_projIcc, fun hn => hn ▸ h.isSpectralFlow_projIcc⟩

end SelfAdjoint

section CrossingOperators

open Checks.CrossingSum MeasureTheory

variable {𝕜 W H : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {j : W →L[𝕜] H}

/-- An operator in `H` whose domain is the space `W`, included by `j`, is determined by its values
on `W`. -/
theorem eq_ofDomain (hj : Function.Injective j) {S : H →ₗ.[𝕜] H} {R : W →L[𝕜] H}
    (hdom : S.domain = LinearMap.range (j : W →ₗ[𝕜] H))
    (hS : ∀ w (hw : j w ∈ S.domain), S ⟨j w, hw⟩ = R w) : S = ofDomain j R := by
  refine LinearPMap.ext (SetLike.ext fun x => ?_) fun x hx hx' => ?_
  · rw [hdom]
    exact (mem_domain_ofPair (f := (j : W →ₗ[𝕜] H)) hj _).symm
  · obtain ⟨w, rfl⟩ := hdom ▸ hx
    exact (hS w hx).trans (ofPair_apply (f := (j : W →ₗ[𝕜] H)) hj _ w hx').symm

variable [CompleteSpace W] [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  {A : ℝ → H →ₗ.[𝕜] H} {T : ℝ → W →L[𝕜] H} {a b : ℝ}
  (hj : Function.Injective j) (hc : IsCompactOperator j) (hab : a < b)
  (hsa : ∀ t ∈ Set.Icc a b, IsSelfAdjoint (A t))
  (hdom : ∀ t ∈ Set.Icc a b, (A t).domain = LinearMap.range (j : W →ₗ[𝕜] H))
  (hA : ∀ t ∈ Set.Icc a b, ∀ w (hw : j w ∈ (A t).domain), A t ⟨j w, hw⟩ = T t w)
  (hT : ContDiffOn ℝ 1 T (Set.Icc a b))

include hj hc hab hsa hdom hA hT

/-- **The spectral flow by crossing operators.**  Let `A t`, for `a ≤ t ≤ b`, be unbounded
self-adjoint operators in a Hilbert space `H` over `𝕜 = ℝ` or `ℂ` with one domain, a Hilbert space
`W` which `j` includes compactly, and let the path be continuously differentiable for the norm of
operators from `W` to `H`.  If the operators at the two ends are invertible after the addition of
any `δ` with `0 < δ ≤ ε`, and the crossing operators of the path `A + ε` are invertible, then the
spectral flow of `A` is the sum of the signatures of these crossing operators, the compressions of
the derivative to the kernels. -/
theorem isSpectralFlow_iff_finsum_signature {ε : ℝ} (hε : 0 < ε)
    (hinv : ∀ δ ∈ Set.Ioc 0 ε,
      Function.Bijective (T a + δ • j) ∧ Function.Bijective (T b + δ • j))
    (htr : IsTransversal j (fun t => T t + ε • j) (derivWithin T (Set.Icc a b)) a b) (n : ℤ) :
    IsSpectralFlow A a b n ↔ n = ∑ᶠ t ∈ Set.Ioo a b,
      signature (crossingOperator j (T t + ε • j) (derivWithin T (Set.Icc a b) t)) := by
  have he : ∀ t ∈ Set.Icc a b, A t = ofDomain j (T t) := fun t ht =>
    eq_ofDomain hj (hdom t ht) (hA t ht)
  exact Iff.trans ⟨fun h => h.congr he, fun h => h.congr fun t ht => (he t ht).symm⟩
    ((isSpectralFlow_iff_eq_finsum_signature hc hj hab
      (fun t ht => ((hT.differentiableOn one_ne_zero) t ht).hasDerivWithinAt)
      (fun t ht => he t ht ▸ hsa t ht) hε (fun δ hδ => (hinv δ hδ).1.1)
      (fun δ hδ => (hinv δ hδ).2.1) htr).2 n)

/-- Every such path has an `ε` of this kind. -/
theorem exists_pos_isTransversal : ∃ ε > (0 : ℝ),
    (∀ δ ∈ Set.Ioc 0 ε, Function.Bijective (T a + δ • j) ∧ Function.Bijective (T b + δ • j)) ∧
      IsTransversal j (fun t => T t + ε • j) (derivWithin T (Set.Icc a b)) a b := by
  have hsa' : ∀ t ∈ Set.Icc a b, IsSelfAdjoint (ofDomain j (T t)) := fun t ht =>
    eq_ofDomain hj (hdom t ht) (hA t ht) ▸ hsa t ht
  obtain ⟨δ₁, h₁, ha⟩ := exists_forall_bijective hc hj (hsa' a (Set.left_mem_Icc.2 hab.le))
  obtain ⟨δ₂, h₂, hb⟩ := exists_forall_bijective hc hj (hsa' b (Set.right_mem_Icc.2 hab.le))
  have hne : (ae (volume.restrict (Set.Ioc 0 (min δ₁ δ₂)))).NeBot := by
    rw [ae_restrict_neBot]
    simp [h₁, h₂]
  obtain ⟨ε, htr, hε⟩ := ((ae_restrict_of_ae (s := Set.Ioc 0 (min δ₁ δ₂)) (ae_isTransversal hc hj
    (fun t ht => ((hT.differentiableOn one_ne_zero) t ht).hasDerivWithinAt) hsa')).and
    (ae_restrict_mem measurableSet_Ioc)).exists
  exact ⟨ε, hε.1, fun δ hδ => ⟨ha δ ⟨hδ.1, hδ.2.trans (hε.2.trans (min_le_left _ _))⟩,
    hb δ ⟨hδ.1, hδ.2.trans (hε.2.trans (min_le_right _ _))⟩⟩, htr⟩

/-- So a continuously differentiable path of self-adjoint operators with one compactly included
domain has exactly one spectral flow. -/
theorem existsUnique_isSpectralFlow_of_contDiffOn : ∃! n, IsSpectralFlow A a b n := by
  obtain ⟨ε, hε, hinv, htr⟩ := exists_pos_isTransversal hj hc hab hsa hdom hA hT
  have h := isSpectralFlow_iff_finsum_signature hj hc hab hsa hdom hA hT hε hinv htr
  exact ⟨_, (h _).2 rfl, fun m hm => (h m).1 hm⟩

end CrossingOperators

section Circle

open scoped InnerProductSpace

/-- The square-summable real sequences indexed by the integers. -/
abbrev SeqL2 : Type :=
  lp (fun _ : ℤ => ℝ) 2

/-- The common domain of the operators `circleOperator t`: the sequences `x` for which the
sequence `n x n` is square-summable too. -/
noncomputable def circleDomain : Submodule ℝ SeqL2 where
  carrier := {x | Memℓp (fun n : ℤ => (n : ℝ) * x n) 2}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, mul_add] at *
    exact hx.add hy
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at *
    simpa [mul_left_comm] using hx.const_mul c

/-- The operator `x ↦ (n x n) + t x` on `ℓ²(ℤ)` with domain `circleDomain`: in Fourier
coefficients the operator `-√-1 d/dθ + t` on the circle, in its maximal domain. -/
noncomputable def circleOperator (t : ℝ) : SeqL2 →ₗ.[ℝ] SeqL2 where
  domain := circleDomain
  toFun :=
    { toFun := fun x => ⟨fun n : ℤ => (n : ℝ) * (x : SeqL2) n, x.2⟩ + t • (x : SeqL2)
      map_add' := fun x y => by
        ext n
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_add]
        ring
      map_smul' := fun c x => by
        ext n
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Submodule.coe_smul, RingHom.id_apply]
        ring }

/-- The operator multiplies the `n`-th entry by `n + t`. -/
theorem circleOperator_apply (t : ℝ) (x : (circleOperator t).domain) (n : ℤ) :
    (circleOperator t x : SeqL2) n = ((n : ℝ) + t) * (x : SeqL2) n := by
  change (n : ℝ) * (x : SeqL2) n + t * (x : SeqL2) n = _
  ring

/-- The sequences with one non-zero entry lie in the domain. -/
theorem single_mem_circleDomain (n : ℤ) (a : ℝ) :
    (lp.single 2 n a : SeqL2) ∈ circleDomain := by
  have h : (fun m : ℤ => (m : ℝ) * (lp.single 2 n a : SeqL2) m) =
      ((lp.single 2 n ((n : ℝ) * a) : SeqL2) : ℤ → ℝ) := by
    funext m
    rcases eq_or_ne m n with rfl | h
    · simp
    · simp [h]
  show Memℓp _ 2
  rw [h]
  exact lp.memℓp _

/-- **An example of the source's kind.**  The operators `circleOperator t` are densely defined
self-adjoint operators on the Hilbert space `ℓ²(ℤ)`, all with the domain `circleDomain`. -/
theorem isSelfAdjoint_circleOperator (t : ℝ) :
    Dense ((circleOperator t).domain : Set SeqL2) ∧ IsSelfAdjoint (circleOperator t) := by
  have hd : Dense ((circleOperator t).domain : Set SeqL2) := by
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
      (Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem _ fun n _ => single_mem_circleDomain n (x n)
  refine ⟨hd, LinearPMap.isSelfAdjoint_def.mpr (le_antisymm ?_ ?_)⟩
  · have key : ∀ (y : ((circleOperator t).adjoint).domain) (n : ℤ),
        ((circleOperator t).adjoint y : SeqL2) n = ((n : ℝ) + t) * (y : SeqL2) n := by
      intro y n
      have h := LinearPMap.adjoint_isFormalAdjoint hd y
        ⟨lp.single 2 n 1, single_mem_circleDomain n 1⟩
      have e : (circleOperator t) ⟨lp.single 2 n 1, single_mem_circleDomain n 1⟩ =
          ((n : ℝ) + t) • lp.single 2 n 1 := by
        ext m
        rw [circleOperator_apply]
        rcases eq_or_ne m n with rfl | hm
        · simp
        · simp [hm]
      rw [e, inner_smul_right, lp.inner_single_right, lp.inner_single_right] at h
      simpa [mul_comm] using h
    refine ⟨fun y hy => ?_, fun y x hyx => ?_⟩
    · show Memℓp _ 2
      have h2 := (lp.memℓp ((circleOperator t).adjoint ⟨y, hy⟩)).sub ((lp.memℓp y).const_mul t)
      convert h2 using 1
      funext n
      rw [Pi.sub_apply, key]
      ring
    · ext n
      rw [key, circleOperator_apply, hyx]
  · refine LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y => ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun n => by
      simp only [circleOperator_apply, RCLike.inner_apply, conj_trivial]
      ring

/-- The eigenspace for `μ` is spanned by the unit sequences at the `n` with `n + t = μ`. -/
theorem eigenspace_circleOperator (t μ : ℝ) :
    eigenspace (circleOperator t) μ =
      Submodule.span ℝ
        ((fun n : ℤ => (lp.single 2 n (1 : ℝ) : SeqL2)) '' {n | (n : ℝ) + t = μ}) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_eigenspace_iff_coe] at hx
    obtain ⟨hx, h⟩ := hx
    have hz : ∀ n : ℤ, (n : ℝ) + t ≠ μ → x n = 0 := by
      intro n hn
      have h' := congrArg (fun z : SeqL2 => z n) h
      simp only [circleOperator_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        RCLike.ofReal_real_eq_id, id] at h'
      exact (mul_eq_mul_right_iff.mp h').resolve_left hn
    by_cases hex : ∃ n : ℤ, (n : ℝ) + t = μ
    · obtain ⟨n, hn⟩ := hex
      have hxn : x = x n • lp.single 2 n (1 : ℝ) := by
        ext m
        rcases eq_or_ne m n with rfl | hm
        · simp
        · have : (m : ℝ) + t ≠ μ :=
            fun h => hm (by exact_mod_cast add_right_cancel (h.trans hn.symm))
          simp [hm, hz m this]
      rw [hxn]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    · push Not at hex
      have : x = 0 := by ext n; simpa using hz n (hex n)
      rw [this]
      exact zero_mem _
  · rintro _ ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_iff_coe]
    refine ⟨single_mem_circleDomain n 1, ?_⟩
    ext m
    rw [circleOperator_apply]
    rcases eq_or_ne m n with rfl | hm
    · simp only [Set.mem_ofPred_eq] at hn
      simp [hn]
    · simp [hm]

/-- The finitely supported sequences embed in `ℓ²(ℤ)` so that the eigenspaces of `shiftFamily t`
go onto those of `circleOperator t`. -/
theorem exists_injective_map_eigenspace :
    ∃ j : (ℤ →₀ ℝ) →ₗ[ℝ] SeqL2, Function.Injective j ∧ ∀ t μ : ℝ,
      eigenspace (circleOperator t) μ = (eigenspace ((shiftFamily t).toPMap ⊤) μ).map j := by
  let j : (ℤ →₀ ℝ) →ₗ[ℝ] SeqL2 :=
    Finsupp.linearCombination ℝ fun n : ℤ => (lp.single 2 n (1 : ℝ) : SeqL2)
  refine ⟨j, ?_, fun t μ => ?_⟩
  · intro u v huv
    have hj : ∀ (w : ℤ →₀ ℝ) (m : ℤ), (j w : SeqL2) m = w m := by
      intro w m
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, lp.coeFn_add, Pi.add_apply, ha, hb, Finsupp.add_apply]
      | single n c =>
        rw [Finsupp.linearCombination_single, lp.coeFn_smul, Pi.smul_apply]
        rcases eq_or_ne m n with rfl | hm
        · simp
        · simp [hm]
    ext m
    rw [← hj u, ← hj v, huv]
  · rw [eigenspace_circleOperator, eigenspace_toPMap_top,
      eigenspace_eq_span_of_diag Finsupp.basisSingleOne (shiftFamily t) (fun n : ℤ => (n : ℝ) + t)
        (shiftFamily_apply_single t), Submodule.map_span, Set.image_image]
    simp [j]

/-- **The source's setting.**  The path `circleOperator t`, `0 ≤ t ≤ 1`, of unbounded self-adjoint
operators with the eigenvalues `n + t`, `n ∈ ℤ`, has spectral flow one, and no other: the
eigenvalue `-1 + t` arrives at zero from below. -/
theorem isSpectralFlow_circleOperator_iff (n : ℤ) :
    IsSpectralFlow circleOperator 0 1 n ↔ n = 1 := by
  obtain ⟨j, hj, hE⟩ := exists_injective_map_eigenspace
  have hsub : ∀ t s, spectralSubspace (circleOperator t) s =
      (spectralSubspace ((shiftFamily t).toPMap ⊤) s).map j := by
    intro t s
    simp only [spectralSubspace, Submodule.map_iSup, hE]
  have hcount : ∀ t s, eigenCount (circleOperator t) s =
      eigenCount ((shiftFamily t).toPMap ⊤) s := by
    intro t s
    rw [eigenCount, hsub]
    exact (Submodule.equivMapOfInjective j hj _).finrank_eq.symm
  have hbot : ∀ t μ, eigenspace (circleOperator t) μ = ⊥ ↔
      eigenspace ((shiftFamily t).toPMap ⊤) μ = ⊥ := fun t μ => by
    rw [hE]
    exact ⟨fun h => Submodule.map_injective_of_injective hj (h.trans (Submodule.map_bot j).symm),
      fun h => by rw [h, Submodule.map_bot]⟩
  have hfin : ∀ t s, FiniteDimensional ℝ (spectralSubspace (circleOperator t) s) ↔
      FiniteDimensional ℝ (spectralSubspace ((shiftFamily t).toPMap ⊤) s) := fun t s => by
    rw [hsub]
    exact Module.Finite.equiv_iff (Submodule.equivMapOfInjective j hj _).symm
  rw [← isSpectralFlow_shiftFamily_iff n]
  simp only [IsSpectralFlow, IsPartitionCount, IsGapLevel, hbot, hfin, hcount]

end Circle

end SpectralFlow
