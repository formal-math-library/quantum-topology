import Canon.Lemmas.FurtherTheorems.NormalTangles.OrthonormalFrames
import Canon.Lemmas.TopManifold.DetectingCocycle

/-!
# Cocycles on the frames that are not constant

The frames of `k` vectors in a space of dimension `k + n` retract onto the orthonormal frames, a
closed manifold of positive dimension. So they have mod 2 cocycles that are not constant.

## Main results

* `FurtherTheorems.NormalTangles.exists_map_frames_cocycleSpace`
-/

open CategoryTheory Simplicial InnerProductSpace HigherCat Module

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ}

/-- The frames have a mod 2 cocycle of positive degree that is not constant, if their number is
positive and less than the dimension of the space. -/
theorem exists_map_frames_cocycleSpace (hc : 0 < c) (hE : c < finrank ℝ E) :
    ∃ (m : ℕ) (f : TopCat.toSSet.obj (TopCat.of (StiefelManifold.opens E c)) ⟶
      SSet.cocycleSpace (ZMod 2) (m + 1)),
      ∀ y, HomotopyClass.mk f ≠ HomotopyClass.mk (SSet.const y) := by
  obtain ⟨m, h⟩ := exists_forall_chart_orthonormal hc hE
  have : Nonempty {v : Fin c → E // Orthonormal ℝ v} :=
    ⟨_, (stdOrthonormalBasis ℝ E).orthonormal.comp _ (Fin.castLE_injective hE.le)⟩
  have : CompactSpace {v : Fin c → E // Orthonormal ℝ v} :=
    isCompact_iff_compactSpace.1 (Grassmannian.isCompact_setOf_orthonormal c)
  obtain ⟨f, hf⟩ := TopManifold.exists_map_cocycleSpace h
  obtain ⟨i, r, hr⟩ := exists_retraction_orthonormal E c
  refine ⟨m, _, TopManifold.mk_retraction_comp_ne (i := TopCat.toSSet.map (TopCat.ofHom i))
    (r := TopCat.toSSet.map (TopCat.ofHom r)) ?_ hf⟩
  rw [← Functor.map_comp, ← TopCat.ofHom_comp, hr]
  exact TopCat.toSSet.map_id _

end FurtherTheorems.NormalTangles
