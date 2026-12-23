import Canon.Lemmas.BandInsulator.FreedMooreIso
import Canon.Lemmas.BandInsulator.TransformClass
import Canon.Lemmas.FurtherTheory.BandInsulator.OddSystems

/-!
# Systems on a lattice are twisted bundles on the Brillouin torus

Every twisted bundle of finite rank on the torus is the Bloch bundle of a system, which it
determines up to isomorphism, and every graded one is the Bloch transform of a gapped system, which
it determines up to isomorphism and homotopy.

## Main results

* `AltlandZirnbauer.LatticeSystem.exists_isBlochFrame`,
  `AltlandZirnbauer.LatticeSystem.exists_isBlochFrame_iff`: systems and twisted bundles.
* `AltlandZirnbauer.GappedSystem.exists_isBlochTransform`,
  `AltlandZirnbauer.GappedSystem.exists_isBlochTransform_iff`: gapped systems and graded bundles.
-/

noncomputable section

open Matrix Bundle KTheory FurtherTheory.BandInsulator

/-- Every twisted bundle over a compact Hausdorff base is the bundle of a band. -/
theorem KTheory.TwistedBundle.exists_band {τ : EquivariantTwist} [CompactSpace τ.space]
    [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] (E : TwistedBundle τ) :
    ∃ (N : ℕ) (B : BandFrame τ (Fin N)) (f : _), E.IsIsoMap B.twisted f := by
  classical
  obtain ⟨k, ⟨j⟩⟩ := FreeFermion.exists_embedding E.bundle
  let e := inducedEmbedding E j
  have he := inducedEmbedding_equivariant E j
  have hP : (inducedFrame τ (Fin k)).IsEven e.proj := ⟨e.continuous_proj, fun g x =>
    projTo_intertwine ((inducedFrame τ _).unitary g x) _ _ _ (E.op g rfl) (op_bijective E g rfl).2
      (he g rfl)⟩
  obtain ⟨f, hf, -⟩ := ((inducedFrame τ (Fin k)).band hP (fun x => (e.isProjTo_proj x).herm)
    fun x => (e.isProjTo_proj x).idem).exists_reindex_iso (Fintype.equivFin _)
  exact ⟨_, _, _, TwistedBundle.IsIsoMap.trans (f := fun x => e.rangeEquiv x)
    ⟨e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2, band_op_rangeEquiv _ e hP he⟩ hf⟩

namespace AltlandZirnbauer

variable {d : ℕ} {σ : LatticeSymmetry d}

namespace LatticeSystem

/-- Every twisted bundle on the torus is the Bloch bundle of a system. -/
theorem exists_isBlochFrame (E : TwistedBundle σ.twist) :
    ∃ (S : LatticeSystem σ) (ψ : _), S.IsBlochFrame E ψ := by
  obtain ⟨N, B, f, hf⟩ := E.exists_band
  obtain ⟨g, hg⟩ : ∃ g, E.IsIsoMap B.latticeSystem.bandFrame.twisted g := by
    rw [B.bandFrame_latticeSystem]
    exact ⟨f, hf⟩
  exact ⟨_, _, B.latticeSystem.isBlochFrame_bandCoe.comp hg⟩

/-- Two systems have a common Bloch bundle exactly if they are isomorphic: an isometry commutes with
the representations and has a continuous Bloch symbol. -/
theorem exists_isBlochFrame_iff (S S' : LatticeSystem σ) :
    (∃ (E : TwistedBundle σ.twist) (ψ ψ' : _), S.IsBlochFrame E ψ ∧ S'.IsBlochFrame E ψ') ↔
      ∃ u : S.space ≃ₗᵢ[ℂ] S'.space, (∀ g v, u (S.rep g v) = S'.rep g (u v)) ∧
        ∃ U, σ.HasBlochSymbol 1
          (fun f => S'.frame (u (Function.invFun S.frame (S.projOp f)))) U := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  constructor
  · rintro ⟨E, ψ, ψ', hψ, hψ'⟩
    obtain ⟨f, hf, -⟩ := hψ.exists_isoMap
    obtain ⟨f', hf', -⟩ := hψ'.exists_isoMap
    obtain ⟨W, W', hW, -, hi, -⟩ := BandFrame.exists_of_isIsoMap (hf.symm.trans hf')
    obtain ⟨s, -, -⟩ := exists_isoSplitting (R := Z.system) (projMatrix_eq_zero hZ) (hW.polar hi)
      (fun χ => (hi χ).conjTranspose_mul_polar) fun χ => (hi χ).polar_mul_conjTranspose
    obtain ⟨he, hU, -⟩ := s.isSumMap
    exact ⟨s.equiv.trans (fstIsometry _ _), fun g v => congrArg (fun w => w.fst) (he g v), hU⟩
  · rintro ⟨u, hu, hU⟩
    obtain ⟨s, -⟩ := exists_splitting (isSumMap_of_isometry hZ hu hU)
    have hl : ∀ χ, (s.left χ)ᴴ * s.left χ = S.projMatrix χ := fun χ => by
      rw [← s.isometry, ← s.proj_mul_right, projMatrix_eq_zero hZ, Matrix.zero_mul,
        Matrix.mul_zero, add_zero]
    have hW : S.bandFrame.Intertwines S'.bandFrame s.left :=
      ⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩
    have hi := BandFrame.isIsoMap_isoMap hW hW.adjoint hl s.left_coisometry
    exact ⟨_, _, _, S.isBlochFrame_bandCoe, S'.isBlochFrame_bandCoe.comp hi⟩

end LatticeSystem

namespace GappedSystem

/-- Every graded twisted bundle on the torus is the Bloch transform of a gapped system. -/
theorem exists_isBlochTransform (T : GradedTwistedBundle σ.twist (.trivial _)) :
    ∃ P : GappedSystem σ, P.IsBlochTransform T := by
  obtain ⟨P, hP⟩ := exists_bandGraded_iso T
  obtain ⟨_, h⟩ := P.exists_forall_isBlochTransform_iff
  exact ⟨P, (h T).2 (hP.symm.trans ((h _).1 P.isBlochTransform_bandGraded))⟩

/-- Isomorphic systems have isomorphic graded bands. -/
lemma bandGraded_iso_of_isometry {P Q : GappedSystem σ}
    {W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}
    (hW : IsIntertwiner P Q W) (hl : ∀ χ, (W χ)ᴴ * W χ = P.system.bandFrame.P χ)
    (hr : ∀ χ, W χ * (W χ)ᴴ = Q.system.bandFrame.P χ) : P.bandGraded.Iso Q.bandGraded := by
  refine ⟨_, BandFrame.isIsoMap_isoMap hW.band hW.band.adjoint hl hr, fun χ v => Subtype.ext ?_⟩
  show W χ *ᵥ (P.hamiltonian.sign χ *ᵥ v.1) = Q.hamiltonian.sign χ *ᵥ (W χ *ᵥ v.1)
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ v.1) (BandFrame.flatField_intertwine P.hamiltonian.isGapped_field
    Q.hamiltonian.isGapped_field χ (hW.band.proj_mul χ) (hW.band.mul_proj χ) (hW.field χ))

/-- Two gapped systems have a common Bloch transform exactly if an isomorphism takes the first to a
system that is homotopic to the second: an isometry that commutes with the representations and the
Hamiltonians and has a continuous Bloch symbol. -/
theorem exists_isBlochTransform_iff (P Q : GappedSystem σ) :
    (∃ T, P.IsBlochTransform T ∧ Q.IsBlochTransform T) ↔
      ∃ R : GappedSystem σ, R.Homotopic Q ∧ ∃ u : P.system.space ≃ₗᵢ[ℂ] R.system.space,
        (∀ g v, u (P.system.rep g v) = R.system.rep g (u v)) ∧
        (∀ v, u (P.hamiltonian.op v) = R.hamiltonian.op (u v)) ∧
        ∃ U, σ.HasBlochSymbol 1 (fun f =>
          R.system.frame (u (Function.invFun P.system.frame (P.system.projOp f)))) U := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  constructor
  · rintro ⟨T, hP, hQ⟩
    obtain ⟨W, W', hW, hi, hc⟩ := BandFrame.exists_of_graded_iso
      ((iso_of_isBlochTransform hQ).symm.trans (iso_of_isBlochTransform hP))
    have key : (⟨Q.system, flatten Q.hamiltonian⟩ : GappedSystem σ).IsDirectSum
        ⟨P.system, flatten P.hamiltonian⟩ Z := by
      refine isDirectSum_of_isometry hZ
        (W := fun χ => FreeFermion.polar (Q.system.bandFrame.P χ) (P.system.bandFrame.P χ) (W χ))
        ⟨hW.polar hi, fun χ => ?_⟩ (fun χ => (hi χ).conjTranspose_mul_polar)
        fun χ => (hi χ).polar_mul_conjTranspose
      exact (congrArg (_ * ·) (field_ofField _ χ)).trans ((BandFrame.polar_comm
        Q.hamiltonian.isSign_sign.odd P.hamiltonian.isSign_sign.odd Q.hamiltonian.isSign_sign.herm
        P.hamiltonian.isSign_sign.herm hc χ).symm.trans
          (congrArg (· * _) (field_ofField _ χ).symm))
    obtain ⟨R, hR, hRP⟩ := exists_homotopic_sum key (homotopic_symm (homotopic_flatten _))
    exact ⟨R, homotopic_symm (homotopic_trans (homotopic_flatten _) hR),
      (isDirectSum_iff_isometry hZ).1 (isDirectSum_symm hZ hRP)⟩
  · rintro ⟨R, hR, hu⟩
    obtain ⟨W, hW, hl, hr⟩ := exists_isometry hZ ((isDirectSum_iff_isometry hZ).2 hu)
    obtain ⟨_, h⟩ := Q.exists_forall_isBlochTransform_iff
    have e := (bandGraded_iso_of_isometry hW hl hr).trans (bandGraded_iso_of_homotopic hR)
    exact ⟨P.bandGraded, P.isBlochTransform_bandGraded,
      (h _).2 (e.trans ((h _).1 Q.isBlochTransform_bandGraded))⟩

end GappedSystem

end AltlandZirnbauer

end
