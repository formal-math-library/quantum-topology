/-
Rokhlin invariants of spin structures in the two parts of the library.
-/
import Canon.Bridge.Proofs.Spin.Filling

/-!
# Rokhlin invariants of spin structures in the two parts of the library

A Rokhlin invariant `Manifold3.IsRokhlinInvariant` of a spin structure is one of the spin
structure of the other part of the library that corresponds to it, and a connected spin filling there gives
one here.  The base frame of the spin structure is arbitrary.

## Main results

* `Manifold3.IsRokhlinInvariant.isRokhlinSpinInvariant`: an invariant here is one there.
* `Manifold3.isRokhlinInvariant_of_isSpinExtension`: the signature of a connected spin filling of
  the other part of the library is an invariant here.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation)}

/-- A Rokhlin invariant of a spin structure is a Rokhlin invariant of the corresponding spin
structure of the other part of the library. -/
theorem IsRokhlinInvariant.isRokhlinSpinInvariant
    {σ : Manifold.SpinStructureB (Manifold.Orientation.ofOther M.orientation) p₀} {m : ZMod 16}
    (h : IsRokhlinInvariant σ m) :
    Canon.IsRokhlinSpinInvariant
      (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ) m := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, k, _, _, hj, ⟨-, hje, hjr, ⟨hdim, hF, -⟩, hpull⟩, hsig,
    rfl⟩ := h
  have e0 : Fin.cast hdim 0 = Canon.Bordism.index4 0 := Fin.ext rfl
  have hbase : ∀ p, (F p).1.1 = j p.1.1 := fun p => (hF p).1
  have hout : ∀ p, Manifold.IsOutwardPointing (𝓡∂ 4) (F p).1.1
      (Manifold.OrientedFrameBundle.vec (F p) (Canon.Bordism.index4 0)) := fun p => by
    rw [← e0]
    exact (hF p).2.1
  have hsucc : ∀ p (i : Fin 3), (F p).1.2 (Canon.Bordism.index4 i.succ) =
      ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (Manifold.OrientedFrameBundle.vec p
        (Fin.cast Canon.Bordism.finrank_three.symm i))⟩ := fun p i => by
    rw [← (hF p).2.2]
    exact congrArg _ (Fin.ext rfl)
  obtain ⟨B, D, hD, rfl⟩ :=
    Canon.Bordism.exists_of_embedding hj hje hjr F hbase hout hsucc
  have := Manifold.SpinStructureB.pathConnectedSpace_frames p₀
  have := Manifold.SpinStructureB.pathConnectedSpace_frames (F p₀)
  refine ⟨B, ((Manifold.SpinStructureB.otherEquiv (F p₀) Canon.Bordism.finrank_four (by norm_num))
      τ).pullback (by simp) hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp)), k, ?_,
    (Canon.Bordism.isSignature_copy_iff hD _).1 hsig, rfl⟩
  have hσ : σ.1 = τ.1.comp (FundamentalGroup.map F p₀) := MonoidHom.ext hpull
  have key := Canon.parityHom_comp_of_homotopic (B.homotopic_frameMap hD F hbase hsucc) p₀
    (B.frameMap_comp_symm hD).symm τ.1
  rw [← hσ] at key
  refine Eq.trans ?_ key
  refine AddMonoidHom.ext fun a => ?_
  simp only [Canon.ManifoldSpinStructure.pullback, AddMonoidHom.comp_apply,
    Canon.singularHomologyMap_comp]
  rfl

/-- The signature of a connected spin filling of the other part of the library is a Rokhlin invariant of the
corresponding spin structure, at every base frame. -/
theorem isRokhlinInvariant_of_isSpinExtension
    (p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation))
    {B : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3)} [ConnectedSpace B.carrier]
    {σ : Canon.ManifoldSpinStructure M.orientation 3}
    {τ : Canon.ManifoldSpinStructure B.orientation 4} (hext : B.IsSpinExtension τ σ) {k : ℤ}
    (hk : Canon.HasSignature B.orientation k) :
    IsRokhlinInvariant
      ((Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl).symm σ)
      (k : ZMod 16) := by
  obtain ⟨W, _, _, _, oW, D, hD⟩ := B.exists_copy
  have : T2Space W := D.toHomeomorph.symm.t2Space
  have : CompactSpace W := D.toHomeomorph.symm.compactSpace
  have : ConnectedSpace W := connectedSpace_iff_univ.2 (by
    simpa [D.symm.toHomeomorph.surjective.range_eq] using
      isConnected_range D.symm.toHomeomorph.continuous)
  let τ' := τ.pullback Canon.Bordism.finrank_four hD (D.contMDiff.of_le (by simp))
  let τW := (Manifold.SpinStructureB.otherEquiv (B.outwardFrame hD p₀) Canon.Bordism.finrank_four
    (by norm_num)).symm τ'
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, B.boundaryMap D,
    B.outwardFrame hD, τW, k, inferInstance, inferInstance, B.contMDiff_boundaryMap D,
    B.isBoundaryOf_outwardFrame hD _ τW fun g => ?_,
    (Canon.Bordism.isSignature_copy_iff hD _).2 hk, rfl⟩
  have key := Canon.signHom_comp_of_homotopic (B.outwardFrame_homotopic hD) p₀
    (Canon.Bordism.push_comp_frameMap hD).symm τ.monodromy
  rw [hext] at key
  refine Eq.trans ?_ (DFunLike.congr_fun key g |>.trans ?_)
  · rfl
  · show _ = Canon.signHom (B.outwardFrame hD p₀) _ _
    refine congrArg (fun φ => Canon.signHom (B.outwardFrame hD p₀) φ
      (FundamentalGroup.map (B.outwardFrame hD) p₀ g)) (AddMonoidHom.ext fun a => ?_)
    exact congrArg τ.monodromy (Canon.singularHomologyMap_comp _ _ a)

end Manifold3

end
