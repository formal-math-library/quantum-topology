import Canon.Lemmas.BandInsulator.SymbolUnique
import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian

/-!
# Hamiltonians in momentum space

A Hamiltonian of a lattice system is the same as a continuous family of Hermitian operators on the
Brillouin torus, invertible on the Bloch bundle and compatible with the symmetries.

## Main results

* `AltlandZirnbauer.LatticeSystem.existsUnique_hamiltonian_iff`
-/

noncomputable section

open KTheory Matrix FurtherTheory.BandInsulator
open scoped InnerProductSpace

namespace AltlandZirnbauer.LatticeSystem

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d} {S : LatticeSystem σ}

/-- The symbol of a Hamiltonian is given by the matrices of its field. -/
lemma Hamiltonian.hasBlochSymbol_iff (H : S.Hamiltonian)
    {U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank))} :
    σ.HasBlochSymbol 1 (S.inFrame H.op) (fun χ => U χ) ↔ ∀ χ, σ.matrixOf U χ = H.field χ := by
  have h : σ.HasBlochSymbol 1 (S.inFrame H.op)
      fun χ => LatticeSymmetry.symbolMap (H.field χ) false := by
    have h := σ.hasBlochSymbol_symbolOp 1 H.field
    rwa [show σ.symbolOp 1 H.field = S.inFrame H.op from H.exists_field.choose_spec.symm,
      show σ.anti 1 = false by simp [LatticeSymmetry.anti]] at h
  refine ⟨fun hU χ => Matrix.ext_of_mulVec_single fun i => ?_, fun e => ?_⟩
  · have e := congrFun (congrFun (hU.unique h) χ) (EuclideanSpace.single i 1)
    rw [← σ.symbolMap_matrixOf] at e
    exact congrArg WithLp.ofLp e
  · convert h using 3 with χ
    rw [← e]
    exact funext fun v => (σ.symbolMap_matrixOf U χ v).symm

/-- The matrices of a family of operators are gapped on the Bloch bundle exactly if the operators
are Hermitian, have the kernels of the projection and commute with the symmetries up to the sign. -/
lemma isGapped_matrixOf_iff
    {U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank))} :
    S.bandFrame.IsGapped (σ.matrixOf U) ↔
      (∀ χ, (U χ : EuclideanSpace ℂ (Fin S.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)).IsSymmetric ∧
        ∀ v, U χ v = 0 ↔ S.proj χ v = 0) ∧
      ∀ (e : σ.extension.carrier) V,
        σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (S.rep e)) V → ∀ χ v,
          V χ (U χ v) = ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) •
            U (σ.momentumAct (σ.extension.ext.rightHom e) χ) (V χ v) := by
  have hU : ∀ χ v, U χ v = WithLp.toLp 2 (σ.matrixOf U χ *ᵥ v.ofLp) := fun χ v =>
    (σ.symbolMap_matrixOf U χ v).symm
  have hP : ∀ χ v, S.proj χ v = WithLp.toLp 2 (S.projMatrix χ *ᵥ v.ofLp) := fun χ v =>
    (σ.symbolMap_matrixOf S.proj χ v).symm
  have hV : ∀ e : σ.extension.carrier, σ.HasBlochSymbol (σ.extension.ext.rightHom e)
      (S.inFrame (S.rep e)) fun χ => LatticeSymmetry.symbolMap (S.repMatrix e χ)
        (σ.anti (σ.extension.ext.rightHom e)) := fun e => by
    have h := σ.hasBlochSymbol_symbolOp (σ.extension.ext.rightHom e) (S.repMatrix e)
    rwa [show σ.symbolOp (σ.extension.ext.rightHom e) (S.repMatrix e) = S.inFrame (S.rep e) from
      (S.exists_repSymbol e).choose_spec.symm] at h
  have hs : ∀ χ, (U χ : EuclideanSpace ℂ (Fin S.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)) =
      toEuclideanLin (σ.matrixOf U χ) := fun χ => LinearMap.ext (hU χ)
  have hmul : ∀ (e : σ.extension.carrier) χ v,
      LatticeSymmetry.symbolMap (S.repMatrix e χ) (σ.anti (σ.extension.ext.rightHom e)) (U χ v) =
        WithLp.toLp 2 ((S.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e))
          (σ.matrixOf U χ)) *ᵥ cjVec (σ.anti (σ.extension.ext.rightHom e)) v.ofLp) :=
    fun e χ v => by
      rw [hU, LatticeSymmetry.symbolMap, ← FreeFermion.cj_mulVec, mulVec_mulVec]
  have hmul' : ∀ (e : σ.extension.carrier) χ v,
      U (σ.momentumAct (σ.extension.ext.rightHom e) χ)
          (LatticeSymmetry.symbolMap (S.repMatrix e χ) (σ.anti (σ.extension.ext.rightHom e)) v) =
        WithLp.toLp 2 ((σ.matrixOf U (σ.momentumAct (σ.extension.ext.rightHom e) χ) *
          S.repMatrix e χ) *ᵥ cjVec (σ.anti (σ.extension.ext.rightHom e)) v.ofLp) :=
    fun e χ v => by
      rw [hU, LatticeSymmetry.symbolMap, mulVec_mulVec]
  constructor
  · intro hg
    have hk : ∀ χ, σ.matrixOf U χ * S.projMatrix χ = σ.matrixOf U χ := hg.odd.mul_proj
    refine ⟨fun χ => ⟨?_, fun v => ?_⟩, fun e V he χ v => ?_⟩
    · rw [hs, isSymmetric_toEuclideanLin_iff]
      exact hg.herm χ
    · rw [hU, hP, WithLp.toLp_eq_zero, WithLp.toLp_eq_zero]
      refine ⟨fun h => mulVec_injective_iff_isUnit.2 (hg.unit χ) ?_, fun h => ?_⟩
      · show (σ.matrixOf U χ + (1 - S.projMatrix χ)) *ᵥ (S.projMatrix χ *ᵥ v.ofLp) =
          (σ.matrixOf U χ + (1 - S.projMatrix χ)) *ᵥ 0
        rw [mulVec_zero, mulVec_mulVec, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hk,
          S.projMatrix_idem, sub_self, add_zero, h]
      · rw [← hk, ← mulVec_mulVec, h, mulVec_zero]
    · obtain rfl := he.unique (hV e)
      show LatticeSymmetry.symbolMap _ _ _ = _ • U _ (LatticeSymmetry.symbolMap _ _ _)
      rw [hmul, hmul', show S.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e))
        (σ.matrixOf U χ) = _ from hg.odd.equiv e χ, smul_mulVec, WithLp.toLp_smul]
      rfl
  · rintro ⟨h₁, h₂⟩
    have hk : ∀ χ, σ.matrixOf U χ * S.projMatrix χ = σ.matrixOf U χ := fun χ => by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have h : U χ (EuclideanSpace.single i 1 - S.proj χ (EuclideanSpace.single i 1)) = 0 := by
        rw [(h₁ χ).2, map_sub, sub_eq_zero]
        exact (DFunLike.congr_fun (S.proj_isProjection χ).1 (EuclideanSpace.single i 1)).symm
      rw [map_sub, sub_eq_zero, hP, hU, hU] at h
      rw [← mulVec_mulVec]
      exact (congrArg WithLp.ofLp h).symm
    have hh : ∀ χ, (σ.matrixOf U χ).IsHermitian := fun χ =>
      isSymmetric_toEuclideanLin_iff.1 (hs χ ▸ (h₁ χ).1)
    have hk' : ∀ χ, S.projMatrix χ * σ.matrixOf U χ = σ.matrixOf U χ := fun χ => by
      have h := congrArg conjTranspose (hk χ)
      rwa [conjTranspose_mul, (hh χ).eq, (S.projMatrix_herm χ).eq] at h
    refine ⟨⟨(σ.matrixOf U).continuous, hk', hk,
      fun (e : σ.extension.carrier) (χ : σ.Torus) => Matrix.ext_of_mulVec_single fun i => ?_⟩, hh,
      fun (χ : σ.Torus) => mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero
        (mulVecLin (σ.matrixOf U χ + (1 - S.projMatrix χ)))).2 fun v h => ?_)⟩
    · have h := h₂ e _ (hV e) χ (WithLp.toLp 2 (cjVec (σ.anti (σ.extension.ext.rightHom e))
        (Pi.single i 1)))
      rw [hmul, hmul', FreeFermion.cjVec_cjVec, ← WithLp.toLp_smul, ← smul_mulVec] at h
      exact congrArg WithLp.ofLp h
    · have h' : σ.matrixOf U χ *ᵥ v + (v - S.projMatrix χ *ᵥ v) = 0 := by
        simpa [add_mulVec, sub_mulVec] using h
      have h0 : σ.matrixOf U χ *ᵥ v = 0 := by
        have := congrArg (S.projMatrix χ *ᵥ ·) h'
        simpa [mulVec_add, mulVec_sub, hk', S.projMatrix_idem] using this
      have h1 := (h₁ χ).2 (WithLp.toLp 2 v)
      rw [hU, hP, WithLp.toLp_eq_zero, WithLp.toLp_eq_zero] at h1
      simpa [h0, h1.1 h0] using h'

/-- **A Hamiltonian is a continuous family of Hermitian operators on the Brillouin torus.**  A
continuous family `U` of operators on the fibres is the Bloch symbol of a Hamiltonian if and only if
each `U χ` is Hermitian, zero outside the fibre of the Bloch bundle and invertible on it, and the
symbols `V` of the symmetries commute with `U` up to the sign `c`; the Hamiltonian is unique. -/
theorem existsUnique_hamiltonian_iff
    (U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank))) :
    (∃! H : S.Hamiltonian, σ.HasBlochSymbol 1 (S.inFrame H.op) fun χ => U χ) ↔
      (∀ χ, (U χ : EuclideanSpace ℂ (Fin S.rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)).IsSymmetric ∧
        ∀ v, U χ v = 0 ↔ S.proj χ v = 0) ∧
      ∀ (e : σ.extension.carrier) V,
        σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (S.rep e)) V → ∀ χ v,
          V χ (U χ v) = ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) •
            U (σ.momentumAct (σ.extension.ext.rightHom e) χ) (V χ v) := by
  rw [← isGapped_matrixOf_iff]
  refine ⟨fun ⟨H, hH, _⟩ => ?_, fun h => ⟨ofField S h, ?_, fun K hK => ?_⟩⟩
  · rw [show (σ.matrixOf U : σ.Torus → _) = H.field from funext (H.hasBlochSymbol_iff.1 hH)]
    exact H.isGapped_field
  · exact (ofField S h).hasBlochSymbol_iff.2 fun χ => (field_ofField h χ).symm
  · exact hamiltonian_ext_field fun χ =>
      (K.hasBlochSymbol_iff.1 hK χ).symm.trans (field_ofField h χ).symm

end AltlandZirnbauer.LatticeSystem

end
