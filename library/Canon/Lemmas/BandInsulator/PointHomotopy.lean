/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.BandInsulator.PhaseLevels
import Canon.Lemmas.Supplements.BandInsulator.PointSpace
import Canon.Lemmas.Walker.Frames.Lagrangian

/-!
# Gapped Hamiltonians over one momentum without symmetry

Over one momentum and without symmetry the admissible Hamiltonians of a system are the invertible
Hermitian operators on its space, which has finite dimension.  Two of them are joined by a path of
such operators exactly if they have equally many negative eigenvalues.

## Main results

* `AltlandZirnbauer.LatticeSystem.exists_hamiltonian_op_eq`: every invertible Hermitian operator is
  a Hamiltonian.
* `AltlandZirnbauer.GappedSystem.homotopic_iff_joinedIn`: homotopies are paths of such operators.
* `AltlandZirnbauer.GappedSystem.homotopic_iff_finrank_eq`: Hamiltonians are homotopic exactly if
  they have equally many negative eigenvalues.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer FurtherTheory.BandInsulator
open scoped InnerProductSpace

section Flat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The eigenspaces of the negative eigenvalues of an invertible Hermitian operator `H` make up the
eigenspace for `-1` of an involution `F` which commutes with `H` and is joined to `H` by a segment
of invertible operators. -/
theorem AltlandZirnbauer.iSup_eigenspace_eq {H F : V →L[ℂ] V}
    (hH : (H : V →ₗ[ℂ] V).IsSymmetric) (hF : ∀ v, F (F v) = v) (hc : ∀ v, F (H v) = H (F v))
    (hu : ∀ t : unitInterval, IsUnit ((1 - (t : ℝ) : ℂ) • H + ((t : ℝ) : ℂ) • F)) :
    (⨆ μ : Set.Iio (0 : ℝ), Module.End.eigenspace (H : V →ₗ[ℂ] V) ((μ : ℝ) : ℂ)) =
      Module.End.eigenspace (F : V →ₗ[ℂ] V) (-1) := by
  have hinj : ∀ (t : unitInterval) (v : V),
      (1 - (t : ℝ) : ℂ) • H v + ((t : ℝ) : ℂ) • F v = 0 → v = 0 := fun t v hv =>
    (ContinuousLinearMap.isUnit_iff_bijective.1 (hu t)).1 (hv.trans (map_zero _).symm)
  -- the sign of an eigenvalue is the eigenvalue of the involution
  have key : ∀ (μ : ℝ) (s : ℝ), s = 1 ∨ s = -1 → s * μ < 0 → ∀ v, H v = (μ : ℂ) • v →
      F v = ((-s : ℝ) : ℂ) • v := by
    intro μ s hs hμ v hv
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : 0 < 1 - s * μ := by linarith
    have hw : v + (s : ℂ) • F v = 0 := by
      refine hinj ⟨-(s * μ) / (1 - s * μ), div_nonneg (by linarith) h1.le,
        (div_le_one h1).2 (by linarith)⟩ _ ?_
      have hHw : H (v + (s : ℂ) • F v) = (μ : ℂ) • (v + (s : ℂ) • F v) := by
        rw [map_add, map_smul, ← hc, hv, map_smul, smul_add, smul_comm]
      have hFw : F (v + (s : ℂ) • F v) = (s : ℂ) • (v + (s : ℂ) • F v) := by
        rw [map_add, map_smul, hF, smul_add, smul_smul, ← Complex.ofReal_mul, hs2,
          Complex.ofReal_one, one_smul, add_comm]
      rw [hHw, hFw, smul_smul, smul_smul, ← add_smul]
      refine smul_eq_zero_of_left ?_ _
      have h2 : (1 - -(s * μ) / (1 - s * μ)) * μ + -(s * μ) / (1 - s * μ) * s = 0 := by
        field_simp
        linear_combination -μ * hs2
      exact_mod_cast h2
    have h3 : (s : ℂ) • (v + (s : ℂ) • F v) = 0 := by rw [hw, smul_zero]
    rw [smul_add, smul_smul, ← Complex.ofReal_mul, hs2, Complex.ofReal_one, one_smul] at h3
    rw [eq_neg_of_add_eq_zero_right h3, Complex.ofReal_neg, neg_smul]
  have hle : (⨆ μ : Set.Iio (0 : ℝ), Module.End.eigenspace (H : V →ₗ[ℂ] V) ((μ : ℝ) : ℂ)) ≤
      Module.End.eigenspace (F : V →ₗ[ℂ] V) (-1) := iSup_le fun μ v hv => by
    refine Module.End.mem_eigenspace_iff.2 ?_
    simpa using key μ 1 (Or.inl rfl) (by rw [one_mul]; exact μ.2) v
      (Module.End.mem_eigenspace_iff.1 hv)
  refine le_antisymm hle fun v hv => ?_
  -- every vector is the sum of a part below and a part above zero
  have htop : (⨆ μ : Set.Iio (0 : ℝ), Module.End.eigenspace (H : V →ₗ[ℂ] V) ((μ : ℝ) : ℂ)) ⊔
      Module.End.eigenspace (F : V →ₗ[ℂ] V) 1 = ⊤ := by
    rw [eq_top_iff, ← Submodule.orthogonal_eq_bot_iff.1
      hH.orthogonalComplement_iSup_eigenspaces_eq_bot]
    refine iSup_le fun μ w hw => ?_
    by_cases hw0 : w = 0
    · rw [hw0]
      exact zero_mem _
    have hre : ((μ.re : ℝ) : ℂ) = μ := Complex.conj_eq_iff_re.1
      (hH.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector ⟨hw, hw0⟩))
    have hw' : H w = ((μ.re : ℝ) : ℂ) • w := hre.symm ▸ Module.End.mem_eigenspace_iff.1 hw
    rcases lt_trichotomy μ.re 0 with h | h | h
    · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨μ.re, h⟩
        (Module.End.mem_eigenspace_iff.2 hw'))
    · refine absurd (hinj 0 w ?_) hw0
      rw [hw', h]
      simp
    · refine Submodule.mem_sup_right (Module.End.mem_eigenspace_iff.2 ?_)
      simpa using key μ.re (-1) (Or.inr rfl) (by linarith) w hw'
  obtain ⟨n, hn, p, hp, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := v))
  have hn' : F n = (-1 : ℂ) • n := Module.End.mem_eigenspace_iff.1 (hle hn)
  have hp' : F p = (1 : ℂ) • p := Module.End.mem_eigenspace_iff.1 hp
  have hv' : F (n + p) = (-1 : ℂ) • (n + p) := Module.End.mem_eigenspace_iff.1 hv
  rw [map_add, hn', hp', smul_add, add_right_inj, ← sub_eq_zero, ← sub_smul] at hv'
  rw [(smul_eq_zero.1 hv').resolve_left (by norm_num), add_zero]
  exact hn

/-- Two invertible Hermitian operators that a unitary operator carries to each other are joined by
a path of invertible Hermitian operators. -/
theorem AltlandZirnbauer.joinedIn_of_isometry {F G : V →L[ℂ] V}
    (hF : (F : V →ₗ[ℂ] V).IsSymmetric) (hFu : IsUnit F) (u : V ≃ₗᵢ[ℂ] V)
    (h : ∀ v, u (F v) = G (u v)) :
    JoinedIn {A : V →L[ℂ] V | (A : V →ₗ[ℂ] V).IsSymmetric ∧ IsUnit A} F G := by
  let φ := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ V)
  let w : V →ₗ[ℂ] V := u.toLinearEquiv
  have hw : star w * w = 1 := by
    refine LinearMap.ext fun v => ext_inner_right ℂ fun z => ?_
    rw [LinearMap.star_eq_adjoint, Module.End.mul_apply, LinearMap.adjoint_inner_left]
    exact u.inner_map_map v z
  have hU : star (φ w) * φ w = 1 := by rw [← map_star, ← map_mul, hw, map_one]
  obtain ⟨γ⟩ := ComparisonTheorems.Walker.joined_one_unitary
    (⟨φ w, Matrix.mem_unitaryGroup_iff'.2 hU⟩ : Matrix.unitaryGroup _ ℂ)
  let e : (V →ₗ[ℂ] V) ≃ₐ[ℂ] (V →L[ℂ] V) := Module.End.toContinuousLinearMap V
  let f : V →ₗ[ℂ] V := F
  have hf : IsSelfAdjoint (φ f) := ((LinearMap.isSymmetric_iff_isSelfAdjoint f).1 hF).map φ
  have hfu : IsUnit (φ f) := (hFu.map e.symm).map φ
  let X : unitInterval → Matrix _ _ ℂ := fun t => (γ t).1 * φ f * star (γ t).1
  have hX : Continuous X := by
    have h1 : Continuous fun t => (γ t).1 := continuous_subtype_val.comp γ.continuous
    exact (h1.matrix_mul continuous_const).matrix_mul h1.matrix_conjTranspose
  have hXs : ∀ t, IsSelfAdjoint (X t) := fun t => hf.conjugate _
  have hXu : ∀ t, IsUnit (X t) := fun t =>
    ((Unitary.toUnits (γ t)).isUnit.mul hfu).mul (Unitary.toUnits (star (γ t))).isUnit
  let L : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₗ[ℂ] V →L[ℂ] V :=
    e.toLinearMap ∘ₗ φ.symm.toAlgEquiv.toLinearMap
  have hL : ∀ t, L (X t) = e (φ.symm (X t)) := fun t => rfl
  refine ⟨⟨⟨fun t => L (X t), (LinearMap.continuous_of_finiteDimensional L).comp hX⟩, ?_, ?_⟩,
    fun t => ⟨?_, ?_⟩⟩
  · have h0 : X 0 = φ f := by simp [X]
    show L (X 0) = F
    rw [hL, h0, StarAlgEquiv.symm_apply_apply]
    rfl
  · have hw' : w * star w = 1 := mul_eq_one_comm.1 hw
    have hg : w * f * star w = (G : V →ₗ[ℂ] V) := by
      rw [show w * f = (G : V →ₗ[ℂ] V) * w from LinearMap.ext h, mul_assoc, hw', mul_one]
    have h1 : X 1 = φ (G : V →ₗ[ℂ] V) := by
      rw [← hg, map_mul, map_mul, map_star]
      simp [X]
    show L (X 1) = G
    rw [hL, h1, StarAlgEquiv.symm_apply_apply]
    rfl
  · exact (LinearMap.isSymmetric_iff_isSelfAdjoint _).2 ((hXs t).map φ.symm)
  · exact ((hXu t).map φ.symm).map e

end Flat

variable {σ : LatticeSymmetry 0}

namespace AltlandZirnbauer.LatticeSystem

/-- Over one momentum a system has finite dimension. -/
theorem finiteDimensional_space (S : LatticeSystem σ) : FiniteDimensional ℂ S.space :=
  Module.Finite.of_injective
    ((Supplements.latticeEquiv σ S.rank).toLinearEquiv.toLinearMap ∘ₗ S.frame.toLinearMap)
    ((Supplements.latticeEquiv σ S.rank).injective.comp S.frame.injective)

/-- Over one momentum every operator on a system has a Bloch symbol, its matrix. -/
theorem exists_symbol_of_point (S : LatticeSystem σ) (A : S.space →L[ℂ] S.space) :
    ∃ K : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ),
      ∀ f, S.frame (A (S.toSpace f)) = σ.mulOp K f := by
  let B : EuclideanSpace ℂ (Fin S.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank) :=
    { toFun := fun v => Supplements.latticeEquiv σ S.rank
        (S.frame (A (S.toSpace ((Supplements.latticeEquiv σ S.rank).symm v))))
      map_add' := fun v w => by simp [S.toSpace_add]
      map_smul' := fun c v => by simp [S.toSpace_smul] }
  refine ⟨ContinuousMap.const _ (toEuclideanLin.symm B), fun f => ?_⟩
  refine (Supplements.latticeEquiv σ S.rank).injective ?_
  rw [Supplements.latticeEquiv_mulOp (A := toEuclideanLin.symm B) fun _ => rfl]
  have h := congrArg (fun L => L (Supplements.latticeEquiv σ S.rank f))
    (toEuclideanLin.apply_symm_apply B)
  refine Eq.trans ?_ h.symm
  show _ = Supplements.latticeEquiv σ S.rank (S.frame (A (S.toSpace _)))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- **Over one momentum and without symmetry every invertible Hermitian operator on a system is an
admissible Hamiltonian.** -/
theorem exists_hamiltonian_op_eq [Subsingleton σ.sym] (S : LatticeSystem σ)
    {A : S.space →L[ℂ] S.space} (hA : (A : S.space →ₗ[ℂ] S.space).IsSymmetric) (hu : IsUnit A) :
    ∃ H : S.Hamiltonian, H.op = A := by
  obtain ⟨K, hK⟩ := S.exists_symbol_of_point A
  refine ⟨⟨A, hA, hu, fun e v => ?_, ?_⟩, rfl⟩
  · obtain ⟨z, rfl⟩ : e ∈ σ.extension.ext.inl.range := by
      rw [σ.extension.ext.range_inl_eq_ker_rightHom]
      exact Subsingleton.elim (α := σ.sym) _ _
    rw [S.rep_inl, S.rep_inl, Subsingleton.elim (σ.extension.ext.rightHom _) (1 : σ.sym), map_one,
      map_smul]
    simp
  · refine ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (K χ)),
      (LinearMap.continuous_of_finiteDimensional
        ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin S.rank)).trans
          LinearMap.toContinuousLinearMap).toLinearMap).comp K.continuous⟩, ?_⟩
    have h := σ.hasBlochSymbol_symbolOp 1 K
    simp only [LatticeSymmetry.anti, map_one,
      show decide ((1 : ℤˣ) = -1) = false from rfl] at h
    refine (?_ : S.inFrame A = σ.symbolOp 1 K) ▸ h
    funext f
    rw [inFrame_apply, hK, σ.symbolOp_one]

end AltlandZirnbauer.LatticeSystem

namespace AltlandZirnbauer.LatticeSystem

/-- Over one momentum the trace of an operator on a system is the trace of its matrix. -/
theorem trace_eq_of_frame (S : LatticeSystem σ) (A : S.space →L[ℂ] S.space)
    (K : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ))
    (hK : ∀ f, S.frame (A (S.toSpace f)) = σ.mulOp K f) (χ : σ.Torus) :
    LinearMap.trace ℂ S.space (A : S.space →ₗ[ℂ] S.space) = (K χ).trace := by
  have := S.finiteDimensional_space
  have hχ : ∀ ξ : σ.Torus, K ξ = K χ := fun ξ => by
    have := Supplements.subsingleton_translations σ
    refine congrArg K (DFunLike.ext (F := σ.Torus) ξ χ fun n => ?_)
    rw [Subsingleton.elim n 1]
    exact (MonoidHom.map_one (ξ : _ →* Circle)).trans (MonoidHom.map_one (χ : _ →* Circle)).symm
  let j : S.space →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank) :=
    (Supplements.latticeEquiv σ S.rank).toLinearEquiv.toLinearMap ∘ₗ S.frame.toLinearMap
  let r : EuclideanSpace ℂ (Fin S.rank) →ₗ[ℂ] S.space :=
    { toFun := fun v => A (S.toSpace ((Supplements.latticeEquiv σ S.rank).symm v))
      map_add' := fun v w => by simp [S.toSpace_add]
      map_smul' := fun c v => by simp [S.toSpace_smul] }
  have h1 : r ∘ₗ j = (A : S.space →ₗ[ℂ] S.space) := LinearMap.ext fun v => by
    show A (S.toSpace ((Supplements.latticeEquiv σ S.rank).symm
      (Supplements.latticeEquiv σ S.rank (S.frame v)))) = A v
    rw [LinearIsometryEquiv.symm_apply_apply, S.toSpace_frame]
  have h2 : j ∘ₗ r = toEuclideanLin (K χ) := LinearMap.ext fun v => by
    show Supplements.latticeEquiv σ S.rank (S.frame (A (S.toSpace _))) = _
    rw [hK, Supplements.latticeEquiv_mulOp hχ, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← h1, LinearMap.trace_comp_comm', h2]
  exact (congrArg (LinearMap.trace ℂ _) (DFunLike.congr_fun (toLpLin_eq_toLin 2 2) (K χ))).trans
    (trace_toLin_eq _ _)

end AltlandZirnbauer.LatticeSystem

namespace AltlandZirnbauer.GappedSystem

variable {S : LatticeSystem σ}

/-- The dimension of an eigenspace of a flat Hamiltonian is the number of levels of its sign. -/
theorem finrank_eigenspace_flat {F : S.Hamiltonian} (hF : ∀ v, F.op (F.op v) = v) (s : ℤˣ)
    (χ : σ.twist.space) :
    Module.finrank ℂ (Module.End.eigenspace (F.op : S.space →ₗ[ℂ] S.space) ((s : ℤ) : ℂ)) =
      levelCount (GappedSystem.mk S F).bandGraded χ s := by
  have := S.finiteDimensional_space
  have h1 : (Module.finrank ℂ S.space : ℂ) = (S.projMatrix χ).trace :=
    (LinearMap.trace_id ℂ S.space).symm.trans (S.trace_eq_of_frame (.id ℂ S.space) S.projMatrix
      (fun f => (S.frame_toSpace f).trans (by rw [S.projOp_eq])) χ)
  refine Nat.cast_injective (R := ℂ) ?_
  rw [finrank_eigenspace_involution (η := (F.op : S.space →ₗ[ℂ] S.space)) hF s,
    ← trace_levelProj, levelProj, trace_smul, trace_add, trace_smul, sign_eq_field hF, h1,
    S.trace_eq_of_frame F.op F.field F.inFrame_op χ]
  rfl

/-- **Over one momentum and without symmetry homotopies are paths of invertible Hermitian
operators.** -/
theorem homotopic_iff_joinedIn [Subsingleton σ.sym] {H K : S.Hamiltonian} :
    (GappedSystem.mk S H).Homotopic ⟨S, K⟩ ↔ JoinedIn {A : S.space →L[ℂ] S.space |
      (A : S.space →ₗ[ℂ] S.space).IsSymmetric ∧ IsUnit A} H.op K.op := by
  constructor
  · rintro ⟨S', a, ha, h0, h1⟩
    obtain ⟨rfl, h0⟩ := GappedSystem.mk.inj h0
    obtain ⟨-, h1⟩ := GappedSystem.mk.inj h1
    obtain rfl := eq_of_heq h0
    obtain rfl := eq_of_heq h1
    exact ⟨⟨⟨fun t => (a t).op, ha⟩, rfl, rfl⟩, fun t => ⟨(a t).isSymmetric, (a t).isUnit⟩⟩
  · rintro ⟨γ, hγ⟩
    have hinj : ∀ {A B : S.Hamiltonian}, A.op = B.op → A = B := by
      rintro ⟨⟩ ⟨⟩ rfl
      rfl
    choose a ha using fun t => S.exists_hamiltonian_op_eq (hγ t).1 (hγ t).2
    refine ⟨S, a, ?_, ?_, ?_⟩
    · simp only [ha]
      exact γ.continuous
    · rw [hinj ((ha 0).trans γ.source)]
    · rw [hinj ((ha 1).trans γ.target)]

/-- **Over one momentum and without symmetry two Hamiltonians on one system are homotopic exactly
if they have equally many negative eigenvalues.**  The negative eigenvalues are counted with their
multiplicities, as the dimension of the sum of their eigenspaces. -/
theorem homotopic_iff_finrank_eq [Subsingleton σ.sym] {H K : S.Hamiltonian} :
    (GappedSystem.mk S H).Homotopic ⟨S, K⟩ ↔
      Module.finrank ℂ ↥(⨆ μ : Set.Iio (0 : ℝ),
          Module.End.eigenspace (H.op : S.space →ₗ[ℂ] S.space) ((μ : ℝ) : ℂ)) =
        Module.finrank ℂ ↥(⨆ μ : Set.Iio (0 : ℝ),
          Module.End.eigenspace (K.op : S.space →ₗ[ℂ] S.space) ((μ : ℝ) : ℂ)) := by
  have := S.finiteDimensional_space
  obtain ⟨F, hF, hFc, hFu, hHF⟩ := exists_flattening ⟨S, H⟩
  obtain ⟨G, hG, hGc, hGu, hKG⟩ := exists_flattening ⟨S, K⟩
  rw [iSup_eigenspace_eq H.isSymmetric hF hFc hFu, iSup_eigenspace_eq K.isSymmetric hG hGc hGu]
  let χ : σ.twist.space := (1 : σ.translations →* Circle)
  have e : (((-1 : ℤˣ) : ℤ) : ℂ) = -1 := by simp
  have hcF := finrank_eigenspace_flat hF (-1) χ
  have hcG := finrank_eigenspace_flat hG (-1) χ
  rw [e] at hcF hcG
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hcF, hcG, ← levelCount_iso (bandGraded_iso_of_homotopic hHF),
      ← levelCount_iso (bandGraded_iso_of_homotopic hKG)]
    exact levelCount_iso (bandGraded_iso_of_homotopic h) _ _
  -- the flattened Hamiltonians have the same levels
  have hlev : ∀ s, levelCount (GappedSystem.mk S F).bandGraded χ s =
      levelCount (GappedSystem.mk S G).bandGraded χ s := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hF1 := finrank_eigenspace_involution (η := (F.op : S.space →ₗ[ℂ] S.space)) hF 1
      have hF2 := finrank_eigenspace_involution (η := (F.op : S.space →ₗ[ℂ] S.space)) hF (-1)
      have hG1 := finrank_eigenspace_involution (η := (G.op : S.space →ₗ[ℂ] S.space)) hG 1
      have hG2 := finrank_eigenspace_involution (η := (G.op : S.space →ₗ[ℂ] S.space)) hG (-1)
      rw [e, h] at hF2
      rw [e, hF2] at hG2
      rw [← finrank_eigenspace_flat hF, ← finrank_eigenspace_flat hG]
      refine Nat.cast_injective (R := ℂ) ?_
      rw [hF1, hG1]
      simp only [Units.val_one, Int.cast_one] at hG2 ⊢
      linear_combination -hG2
    · rw [← hcF, ← hcG, h]
  -- so a unitary operator carries them to each other
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  obtain ⟨E, -, hE⟩ := isDirectSum_of_levels (P := ⟨S, F⟩) (Q := ⟨S, G⟩) hZ hF hG χ hlev
  let u : S.space →ₗᵢ[ℂ] S.space :=
    { toFun := fun v => (E v).fst
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      norm_map' := fun v => by
        have h1 := WithLp.prod_norm_sq_eq_of_L2 (E v)
        rw [Subsingleton.elim (E v).snd 0, norm_zero, E.norm_map] at h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h1.symm) }
  refine homotopic_iff_joinedIn.2 ((homotopic_iff_joinedIn.1 hHF).trans ((joinedIn_of_isometry
    F.isSymmetric F.isUnit (u.toLinearIsometryEquiv rfl) fun v => ?_).trans
      (homotopic_iff_joinedIn.1 hKG).symm))
  exact congrArg WithLp.fst (hE v)

end AltlandZirnbauer.GappedSystem

end
