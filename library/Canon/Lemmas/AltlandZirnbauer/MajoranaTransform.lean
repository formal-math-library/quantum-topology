/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AltlandZirnbauer.MajoranaLattice
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.BandInsulator.TransformClass

/-!
# The Bloch transform of Majorana modes

Two translation-invariant gapped Hamiltonians of `N` Majorana modes at each site, with Kitaev's
matrices `A(p)` and `A'(p)`, are an insulator pair. Its Bloch transform is the product bundle with
fibre `ℂ^N` over the momentum torus, graded by the signs of `i A(p)` and `i A'(p)`.

## Main results

* `AltlandZirnbauer.InsulatorPair.exists_majorana_isBlochTransform`
-/

noncomputable section

open Matrix KTheory Bundle
open FreeFermion (cjVec)
open scoped ComplexConjugate ComplexOrder

namespace AltlandZirnbauer

variable {L : CartanLabel} {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}

open LatticeSymmetry CartanLabel in
/-- **The Bloch transform of Kitaev's matrices.**

Let `A 0` and `A 1` be two translation-invariant gapped Hamiltonians of `N` Majorana modes at each
site of a lattice, in momentum space, and let time reversal, if there is one, act by the matrix `M`.
On `ℓ²(Π) ⊗ ℂ^N` the operators `i A 0` and `i A 1` are an insulator pair. Its Bloch transform is the
product of the momentum torus and `ℂ^N`: particle-hole conjugation is complex conjugation, time
reversal is `M` after it, and the gradations are the signs of `i A 0` and `i A 1`. -/
theorem InsulatorPair.exists_majorana_isBlochTransform {d : ℕ} {σ : LatticeSymmetry d}
    (h : σ.IsProductWithClass L) (hC : L.particleHoleSquare = some 1)
    (hM : ∀ ε ∈ L.timeReversalSquare, Mᵀ * M = 1 ∧ M * M = ((ε : ℤ) : ℝ) • 1)
    {A : Fin 2 → C(σ.Torus, Matrix (Fin N) (Fin N) ℂ)}
    (hA : ∀ i p, (A i p)ᴴ = -A i p ∧ IsUnit (A i p) ∧
      (A i p).map conj = A i (σ.realTorus.conj p) ∧ ∀ ε ∈ L.timeReversalSquare,
        M.map Complex.ofReal * A i p = -(A i p * M.map Complex.ofReal)) :
    ∃ (P : InsulatorPair σ) (u : P.system.space ≃ₗᵢ[ℂ] σ.LatticeSpace N)
      (T : GradationTriple σ.twist) (φ : ∀ p, T.toTwistedBundle.bundle.E p ≃ₗ[ℂ] (Fin N → ℂ))
      (s : Fin 2 → σ.Torus → Matrix (Fin N) (Fin N) ℂ),
      (∀ n v l, (u (P.system.rep (σ.splitting n) v) : σ.translations → EuclideanSpace ℂ (Fin N)) l =
        (u v : σ.translations → EuclideanSpace ℂ (Fin N)) (n⁻¹ * l)) ∧
      (∀ i, σ.HasBlochSymbol 1 (fun f => u ((![P.first, P.second] i).op (u.symm f)))
        fun p v => WithLp.toLp 2 ((Complex.I • A i p) *ᵥ v.ofLp)) ∧
      P.IsBlochTransform T ∧
      IsHomeomorph (fun v : TotalSpace ℂ T.toTwistedBundle.bundle.E =>
        ((v.proj, φ v.proj v.snd) : σ.Torus × (Fin N → ℂ))) ∧
      (∃ C, σ.antiunitary (σ.extension.ext.rightHom C) = -1 ∧
        σ.hamiltonian (σ.extension.ext.rightHom C) = -1 ∧
        ∀ p v, φ _ (T.toTwistedBundle.op C rfl v) = fun i => conj (φ p v i)) ∧
      (∀ ε ∈ L.timeReversalSquare, ∃ Θ, σ.antiunitary (σ.extension.ext.rightHom Θ) = -1 ∧
        σ.hamiltonian (σ.extension.ext.rightHom Θ) = 1 ∧ ∀ p v,
          φ _ (T.toTwistedBundle.op Θ rfl v) = M.map Complex.ofReal *ᵥ fun i => conj (φ p v i)) ∧
      (∀ i p, (s i p).IsHermitian ∧ s i p * s i p = 1 ∧ (Complex.I • A i p * s i p).PosDef) ∧
      ∀ i p v, φ p ((![T.first, T.second] i).toFun p v) = s i p *ᵥ φ p v := by
  obtain ⟨S⟩ := nonempty_classSplit h
  let R := majoranaRep hC hM
  let B : BandFrame σ.twist (Fin N) := (S.frameOf (ClassOps.ofRep R)).fullBand
  have hP (p) : B.P p = 1 := rfl
  have hg (i) : B.IsGapped fun p => Complex.I • A i p := (isGapped_majorana_iff S hC hM _).2 (hA i)
  let P : InsulatorPair σ := BandFrame.insulatorPair hP (hg 0) (hg 1)
  let T : GradationTriple σ.twist := B.triple (hg 0).isSign_flatField.odd (hg 0).isSign_flatField.sq
    (hg 1).isSign_flatField.odd (hg 1).isSign_flatField.sq
  have htop (p) : LinearMap.range (B.P p).mulVecLin = ⊤ := by simp [hP]
  let u : P.system.space ≃ₗᵢ[ℂ] σ.LatticeSpace N := fullSpace hP
  refine ⟨P, u, T, fun p => .ofTop _ (htop p),
    fun i => B.flatField fun p => Complex.I • A i p,
    fun n v l => P.system.frame_translation n l v, fun i => ?_, ?_, ?_,
    ⟨S.classLift (L.genSymmetry (.inr (.inl ⟨1, hC⟩))), antiunitary_classLift S rfl,
      S.parity_genSymmetry _, fun p v => ?_⟩,
    fun ε hε => ⟨S.classLift (L.genSymmetry (.inl ⟨ε, hε⟩)), antiunitary_classLift S rfl,
      S.parity_genSymmetry _, fun p v => ?_⟩, fun i p => ⟨?_, ?_, ?_⟩, fun i p v => ?_⟩
  · have key (H : P.system.Hamiltonian) (hH : ∀ p, H.field p = Complex.I • A i p) :
        σ.HasBlochSymbol 1 (fun f => u (H.op (u.symm f)))
          fun p v => WithLp.toLp 2 ((Complex.I • A i p) *ᵥ v.ofLp) := by
      refine (hasBlochSymbol_one_iff (T := (u : _ →L[ℂ] _).comp (H.op.comp (u.symm : _ →L[ℂ] _)))
        (K := Complex.I • A i)).2 (ContinuousLinearMap.ext fun f => ?_)
      exact (fullSpace_op hP H _ (ContinuousMap.ext fun p => (hH p).symm) _).trans
        (congrArg (σ.mulOp _) (u.apply_symm_apply f))
    fin_cases i
    · exact key P.first (BandFrame.field_hamiltonianOf _ (hg 0))
    · exact key P.second (BandFrame.field_hamiltonianOf _ (hg 1))
  · obtain ⟨f, hf, h₀, h₁⟩ := BandFrame.triple_iso_of_eq B.bandFrame_latticeSystem.symm
      (BandFrame.sign_hamiltonianOf (hg 0)).symm (BandFrame.sign_hamiltonianOf (hg 1)).symm
      (hA := (hg 0).isSign_flatField.odd) (hs := (hg 0).isSign_flatField.sq)
      (hD := (hg 1).isSign_flatField.odd) (kD := (hg 1).isSign_flatField.sq)
      (hA' := P.first.isSign_sign.odd) (hs' := P.first.isSign_sign.sq)
      (hD' := P.second.isSign_sign.odd) (kD' := P.second.isSign_sign.sq)
    obtain ⟨ψ, hψ, hs, hs'⟩ := P.isBlochTransform_bandTriple
    exact ⟨_, hψ.comp hf, hs.comp h₀, hs'.comp h₁⟩
  · have hd := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
    refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨hd, ?_⟩, fun v =>
      ⟨⟨v.1, ⟨v.2, (htop v.1).ge trivial⟩⟩, rfl⟩⟩
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk x) (Subtype.ext (congrArg Prod.snd h))
  · refine (congrArg (· *ᵥ cjVec (σ.twist.antiFlag _) v.1) (fullBand_classLift S R _ p)).trans ?_
    rw [S.antiFlag_genSymmetry]
    exact Matrix.one_mulVec _
  · refine (congrArg (· *ᵥ cjVec (σ.twist.antiFlag _) v.1) (fullBand_classLift S R _ p)).trans ?_
    rw [S.antiFlag_genSymmetry]
    rfl
  · exact (hg i).isHermitian_flatField p
  · exact (hg i).flatField_sq p
  · have hh : (Complex.I • A i p * B.flatField (fun p => Complex.I • A i p) p).IsHermitian :=
      (((hg i).herm p).commute_iff ((hg i).isHermitian_flatField p)).1
        ((hg i).flatField_comm p).symm
    exact posDef_iff_dotProduct_mulVec.2 ⟨hh, fun v hv => Complex.pos_iff.2
      ⟨(hg i).pos_flatField p (Matrix.one_mulVec v) hv,
        (hh.im_star_dotProduct_mulVec_self v).symm⟩⟩
  · fin_cases i <;> rfl

end AltlandZirnbauer

end
