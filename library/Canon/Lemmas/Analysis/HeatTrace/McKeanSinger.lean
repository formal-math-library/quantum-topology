/-
The cancellation of McKean and Singer for a pair of adjoint operators with eigenbases.
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The cancellation of McKean and Singer

Let `D : V → W` and `D' : W → V` be adjoint, with orthonormal systems of eigenvectors of `D' D`
and of `D D'` which satisfy Parseval's identity, and whose heat sums converge.  Then every
eigenspace has the dimension given by its multiplicity, the nonzero spectra agree, and the
difference of the two heat sums is `dim ker D - dim ker D'` at every time.
-/

open Filter Finset
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {ι κ V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- An orthonormal system of eigenvectors which satisfies Parseval's identity and whose heat
sums converge. -/
structure IsEigenbasis (H : V →ₗ[ℂ] V) (φ : ι → V) (eig : ι → ℝ) : Prop where
  /-- The system is orthonormal. -/
  orthonormal : Orthonormal ℂ φ
  /-- Its members are eigenvectors. -/
  apply_eq : ∀ i, H (φ i) = (eig i : ℂ) • φ i
  /-- The operator is symmetric. -/
  symm : ∀ v w, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ
  /-- Parseval's identity. -/
  parseval : ∀ v, HasSum (fun i => ‖⟪φ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2)
  /-- The heat sum converges at positive times. -/
  summable : ∀ t : ℝ, 0 < t → Summable fun i => Real.exp (-(t * eig i))

namespace IsEigenbasis

variable {H : V →ₗ[ℂ] V} {φ : ι → V} {eig : ι → ℝ} (h : IsEigenbasis H φ eig)
include h

/-- Each eigenvalue has finite multiplicity. -/
theorem finite_fibre (a : ℝ) : {i | eig i = a}.Finite := by
  have hlim := (h.summable 1 one_pos).tendsto_cofinite_zero
  have hev : ∀ᶠ i in cofinite, Real.exp (-(1 * eig i)) < Real.exp (-(1 * a)) :=
    hlim.eventually_lt_const (Real.exp_pos _)
  exact (eventually_cofinite.1 hev).subset fun i (hi : eig i = a) => by simp [hi]

/-- A vector orthogonal to the whole system is zero. -/
theorem eq_zero_of_inner_eq_zero {v : V} (hv : ∀ i, ⟪φ i, v⟫_ℂ = 0) : v = 0 := by
  have := h.parseval v
  simp only [hv, norm_zero, zero_pow two_ne_zero] at this
  simpa using (this.unique hasSum_zero)

/-- An eigenspace is the span of the members of the system with that eigenvalue. -/
theorem eigenspace_eq_span (a : ℝ) :
    LinearMap.ker (H - (a : ℂ) • LinearMap.id) =
      Submodule.span ℂ (Set.range fun i : {i // eig i = a} => φ i) := by
  classical
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · have hv' : H v = (a : ℂ) • v := by simpa [sub_eq_zero] using hv
    have h0 : ∀ i, eig i ≠ a → ⟪φ i, v⟫_ℂ = 0 := by
      intro i hi
      have h1 := h.symm (φ i) v
      rw [h.apply_eq, hv', inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      have h2 : ((eig i : ℂ) - a) * ⟪φ i, v⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by simpa using hi))
    have e : v = ∑ i ∈ (h.finite_fibre a).toFinset, ⟪φ i, v⟫_ℂ • φ i := by
      refine sub_eq_zero.1 (h.eq_zero_of_inner_eq_zero fun j => ?_)
      rw [inner_sub_right, inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.1 h.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [h0 j hj, sub_zero]
    rw [e]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i, by simpa using hi⟩, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    simp [h.apply_eq, i.2]

/-- An eigenspace has finite dimension. -/
theorem finite_eigenspace (a : ℝ) :
    Module.Finite ℂ (LinearMap.ker (H - (a : ℂ) • LinearMap.id)) := by
  have : Finite {i // eig i = a} := (h.finite_fibre a).to_subtype
  rw [h.eigenspace_eq_span]
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

/-- The dimension of an eigenspace is the multiplicity of the eigenvalue. -/
theorem finrank_eigenspace (a : ℝ) :
    Module.finrank ℂ (LinearMap.ker (H - (a : ℂ) • LinearMap.id)) = Nat.card {i // eig i = a} := by
  have : Fintype {i // eig i = a} := (h.finite_fibre a).fintype
  have hind : LinearIndependent ℂ fun i : {i // eig i = a} => φ i :=
    (h.orthonormal.linearIndependent).comp _ Subtype.val_injective
  rw [h.eigenspace_eq_span, finrank_span_eq_card hind, Nat.card_eq_fintype_card]

end IsEigenbasis

variable {D : V →ₗ[ℂ] W} {D' : W →ₗ[ℂ] V} {φ : ι → V} {eig : ι → ℝ} {ψ : κ → W} {eig' : κ → ℝ}

/-- The kernel of `D` is that of `D' D`. -/
theorem ker_comp_eq_ker (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ) :
    LinearMap.ker (D' ∘ₗ D) = LinearMap.ker D := by
  refine le_antisymm (fun v hv => ?_) (LinearMap.ker_le_ker_comp _ _)
  have h0 : ⟪D v, D v⟫_ℂ = 0 := by
    rw [hadj, show D' (D v) = 0 from hv, inner_zero_right]
  exact inner_self_eq_zero.1 h0

/-- A nonzero eigenspace of `D' D` has the dimension of that of `D D'`. -/
theorem finrank_eigenspace_comp_comm {a : ℂ} (ha : a ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (D' ∘ₗ D - a • LinearMap.id)) =
      Module.finrank ℂ (LinearMap.ker (D ∘ₗ D' - a • LinearMap.id)) := by
  have h1 : ∀ v ∈ LinearMap.ker (D' ∘ₗ D - a • LinearMap.id),
      D v ∈ LinearMap.ker (D ∘ₗ D' - a • LinearMap.id) := by
    intro v hv
    have hv' : D' (D v) = a • v := by simpa [sub_eq_zero] using hv
    simp [hv']
  have h2 : ∀ w ∈ LinearMap.ker (D ∘ₗ D' - a • LinearMap.id),
      a⁻¹ • D' w ∈ LinearMap.ker (D' ∘ₗ D - a • LinearMap.id) := by
    intro w hw
    have hw' : D (D' w) = a • w := by simpa [sub_eq_zero] using hw
    simp [hw']
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    (LinearMap.restrict D h1) (LinearMap.restrict (a⁻¹ • D') h2) ?_ ?_)
  · refine LinearMap.ext fun w => Subtype.ext ?_
    have hw' : D (D' w.1) = a • w.1 := sub_eq_zero.1 (LinearMap.mem_ker.1 w.2)
    change D ((a⁻¹ • D') w.1) = w.1
    rw [LinearMap.smul_apply, map_smul, hw', inv_smul_smul₀ ha]
  · refine LinearMap.ext fun v => Subtype.ext ?_
    have hv' : D' (D v.1) = a • v.1 := sub_eq_zero.1 (LinearMap.mem_ker.1 v.2)
    change (a⁻¹ • D') (D v.1) = v.1
    rw [LinearMap.smul_apply, hv', inv_smul_smul₀ ha]

/-- A heat sum is the multiplicity of zero plus the sum over the nonzero eigenvalues. -/
theorem tsum_exp_eq_card_add_tsum {γ : Type*} (e₀ : γ → ℝ) (hf : Finite {i // e₀ i = 0}) {t : ℝ}
    (hs : Summable fun i => Real.exp (-(t * e₀ i))) :
    ∑' i, Real.exp (-(t * e₀ i)) = (Nat.card {i // e₀ i = 0} : ℝ)
      + ∑' i : {i // e₀ i ≠ 0}, Real.exp (-(t * e₀ i)) := by
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {i | e₀ i = 0}]
  congr 1
  have := Fintype.ofFinite {i // e₀ i = 0}
  calc ∑' i : {i // e₀ i = 0}, Real.exp (-(t * e₀ i))
      = ∑' _ : {i // e₀ i = 0}, (1 : ℝ) := tsum_congr fun i => by
        rw [i.2, mul_zero, neg_zero, Real.exp_zero]
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card]

/-- **The cancellation of McKean and Singer.**  The difference of the heat sums of `D' D` and of
`D D'` is the dimension of the kernel of `D` less that of `D'`, and both are finite. -/
theorem IsEigenbasis.mckean_singer (h : IsEigenbasis (D' ∘ₗ D) φ eig)
    (h' : IsEigenbasis (D ∘ₗ D') ψ eig') (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ)
    {t : ℝ} (ht : 0 < t) :
    Module.Finite ℂ (LinearMap.ker D) ∧ Module.Finite ℂ (LinearMap.ker D') ∧
      (∑' i, Real.exp (-(t * eig i))) - ∑' j, Real.exp (-(t * eig' j)) =
        (Module.finrank ℂ (LinearMap.ker D) : ℝ) - Module.finrank ℂ (LinearMap.ker D') := by
  have hadj' : ∀ w v, ⟪D' w, v⟫_ℂ = ⟪w, D v⟫_ℂ := fun w v => by
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  have e0 : LinearMap.ker (D' ∘ₗ D - ((0 : ℝ) : ℂ) • LinearMap.id) = LinearMap.ker D := by
    simp [ker_comp_eq_ker hadj]
  have e0' : LinearMap.ker (D ∘ₗ D' - ((0 : ℝ) : ℂ) • LinearMap.id) = LinearMap.ker D' := by
    simp [ker_comp_eq_ker hadj']
  have := (h.finite_fibre 0).to_subtype
  have := (h'.finite_fibre 0).to_subtype
  refine ⟨e0 ▸ h.finite_eigenspace 0, e0' ▸ h'.finite_eigenspace 0, ?_⟩
  rw [← e0, h.finrank_eigenspace, ← e0', h'.finrank_eigenspace]
  -- pair the nonzero eigenvalues
  have hc : ∀ a : {a : ℝ // a ≠ 0},
      Nonempty ({i // eig i = a.1} ≃ {j // eig' j = a.1}) := by
    intro a
    have : Fintype {i // eig i = a.1} := (h.finite_fibre a).fintype
    have : Fintype {j // eig' j = a.1} := (h'.finite_fibre a).fintype
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← h.finrank_eigenspace,
      ← h'.finrank_eigenspace]
    exact finrank_eigenspace_comp_comm (by exact_mod_cast a.2)
  set e : {i // eig i ≠ 0} ≃ {j // eig' j ≠ 0} :=
    ((Equiv.sigmaSubtypeFiberEquivSubtype eig (p := fun i => eig i ≠ 0) (q := fun a => a ≠ 0)
        fun _ => Iff.rfl).symm.trans
      ((Equiv.sigmaCongrRight fun a => (hc a).some).trans
        (Equiv.sigmaSubtypeFiberEquivSubtype eig' (p := fun j => eig' j ≠ 0)
          (q := fun a => a ≠ 0) fun _ => Iff.rfl)))
  have he : ∀ i, eig' (e i) = eig i := fun i =>
    ((hc ⟨eig i, i.2⟩).some ⟨i, rfl⟩).2
  rw [tsum_exp_eq_card_add_tsum eig (h.finite_fibre 0).to_subtype (h.summable t ht),
    tsum_exp_eq_card_add_tsum eig' (h'.finite_fibre 0).to_subtype (h'.summable t ht),
    ← e.tsum_eq fun j => Real.exp (-(t * eig' j))]
  simp only [he]
  ring

end HeatTrace
