/-
Irreducibility of the zero surgery on a knotted knot.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Manifold3.FlatSphere
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Surgery.ZeroSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Other.Proofs.Manifold.PropertyR.Proofs

/-!
# Zero surgery on a knot: irreducibility, carried over

The image of a knot with a tube is tame, a zero surgery measured in a zero-framed tube is zero
surgery in the other part of the library, and it is irreducible when the knot is not the unknot. In an
irreducible closed 3-manifold every locally flat sphere separates.

## Main results

* `Manifold3.IsDehnSurgery.isIrreducible_other`
* `Manifold3.IsIrreducible.not_isConnected_compl_sphere`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold

namespace Manifold3

/-- The zero surgery on a knot that is not isotopic to the unknot is irreducible in the other
part of the library. -/
theorem IsDehnSurgery.isIrreducible_other
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W)
    (hT : T.IsZeroFramed) (hK : ¬ K.IsotopicB Knot.unknot.toSphere) : Canon.IsIrreducible W := by
  obtain ⟨N, _, ⟨e⟩, -, hN⟩ := hW.exists_homeomorph_isZeroSurgery hT
  exact (Canon.isIrreducible_zeroSurgery_proved K.carrier
    ⟨_, T.isTube_solidTorus, T.tubeCore_solidTorus⟩
    (fun h => hK (Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2 h)) N hN).of_homeomorph
      e.symm

/-- In an irreducible closed 3-manifold every locally flat sphere separates. -/
theorem IsIrreducible.not_isConnected_compl_sphere {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    (hM : Canon.manifoldInterior 3 M = univ) (hirr : IsIrreducible M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (hg : Surface.IsOfType S 0 0 0) :
    ¬ IsConnected Sᶜ := by
  intro hc
  have h2 := (TopManifold.isTwoSided_of_isProperSubmanifold_sphere hM hS hg).toManifold3
  obtain ⟨φ⟩ := hg.nonempty_homeomorph_sphere
  obtain ⟨b, hb, hb0⟩ := h2.exists_isOpenEmbedding_real hS.2.1.isCompact
  obtain ⟨f, hf, hfo, hfS⟩ := hirr.boundsBall_of_isTwoSided h2 φ
  let c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => b (φ.symm p.1, p.2)
  have hr : (range fun s => c (s, 0)) = S := by
    ext x
    refine ⟨?_, fun hx => ⟨φ ⟨x, hx⟩, by simp [c, hb0]⟩⟩
    rintro ⟨s, rfl⟩
    show b (φ.symm s, 0) ∈ S
    rw [hb0]
    exact (φ.symm s).2
  refine Schoenflies.not_isPreconnected_compl_of_ball ?_ c
    (hb.comp (φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) f hf hfo (hfS.trans hr.symm) ?_
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  · rw [hr]
    exact hc.isPreconnected

end Manifold3
