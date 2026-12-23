/-
The model of a marked surface of any universe as a marked surface of the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.MarkedInclusion.Diffeomorph
import Canon.Lemmas.Skein.MullerTransport.SmallCopy
import Canon.Lemmas.Skein.MullerTransport.Triangulation
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The model of a marked surface

A compact oriented surface in any universe, with finitely many marked points, has a copy which is
a marked surface of the other part of the library, with an orientation-preserving diffeomorphism that is an
isomorphism of marked surfaces and keeps the clockwise order of germs.  An ideal triangulation of
the complement of the marked points has a copy with the same sides.

## Main results

* `Canon.MarkedSurface.exists_model`: the copy of the surface;
* `Canon.MarkedSurface.exists_model_triangulation`: with a copy of a triangulation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

open _root_.Skein in
/-- The marked surface of the other part of the library diffeomorphic to a given one. -/
theorem exists_model (o : _root_.Manifold.Orientation (𝓡∂ 2) S) (U : TopologicalSpace.Opens S)
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) :
    ∃ (M : MarkedSurface) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S),
      (_root_.Manifold.Orientation.ofOther M.orientation).Preserves o Φ ∧
      Φ '' (M.punctured : Set M.carrier) = U ∧ M.BoundaryMarked ∧
      IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation) o
        (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ ∧
      IsMarkedInclusion o (_root_.Manifold.Orientation.ofOther M.orientation) (U : Set S)ᶜ
        (M.punctured : Set M.carrier)ᶜ Φ.symm ∧
      ∀ (p : M.carrier) (c c' : ℝ → M.carrier),
        MullerSkein.IsQuantumBracelet.IsClockwiseAt o (Φ p) (Φ ∘ c) (Φ ∘ c') ↔
          MullerSkein.IsQuantumBracelet.IsClockwiseAt
            (_root_.Manifold.Orientation.ofOther M.orientation) p c c' := by
  obtain ⟨S₀, _, _, _, _, _, _, o₀, Φ, ho, hclock⟩ := exists_smallCopy o
  let M : MarkedSurface :=
    { carrier := S₀
      orientation := o₀.toOther
      marked := (hfin.preimage Φ.injective.injOn).toFinset }
  have hmark : (M.punctured : Set M.carrier) = Φ ⁻¹' U := by
    show ((hfin.preimage Φ.injective.injOn).toFinset : Set S₀)ᶜ = _
    rw [Finite.coe_toFinset, preimage_compl, compl_compl]
    rfl
  have himg : Φ '' (M.punctured : Set M.carrier) = U := by
    rw [hmark]
    exact image_preimage_eq _ Φ.surjective
  have hor : _root_.Manifold.Orientation.ofOther M.orientation = o₀ :=
    _root_.Manifold.Orientation.ofOther_toOther o₀
  have hcompl : Φ '' (M.punctured : Set M.carrier)ᶜ = (U : Set S)ᶜ := by
    rw [hmark, ← preimage_compl]
    exact image_preimage_eq _ Φ.surjective
  have hj : IsMarkedInclusion o₀ o (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ :=
    hcompl ▸ IsMarkedInclusion.of_diffeomorph Φ ho _
  have hinv : IsMarkedInclusion o o₀ (U : Set S)ᶜ (M.punctured : Set M.carrier)ᶜ Φ.symm := by
    have h := IsMarkedInclusion.of_diffeomorph Φ.symm ho.diffeomorph_symm (U : Set S)ᶜ
    rwa [← hcompl, Φ.symm_image_image, hcompl] at h
  refine ⟨M, Φ, ?_, himg, fun p hp => ?_, ?_, ?_, ?_⟩
  · rw [hor]; exact ho
  · have hp' : (p : S₀) ∈ (M.punctured : Set M.carrier)ᶜ := not_not_intro hp
    have h := hinv.boundary _ (hj.mapsTo p hp') (hb (hj.mapsTo p hp'))
    rw [Φ.symm_apply_apply] at h
    exact h
  · rw [hor]; exact hj
  · rw [hor]; exact hinv
  · rw [hor]; exact hclock

/-- The model together with a copy of an ideal triangulation. -/
theorem exists_model_triangulation (o : _root_.Manifold.Orientation (𝓡∂ 2) S)
    {U : TopologicalSpace.Opens S} (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) {F E : Type*}
    (Δ : _root_.Surface.IdealTriangulation U F E) :
    ∃ (M : MarkedSurface) (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
      (Δ₀ : _root_.Surface.IdealTriangulation M.punctured F E),
      (_root_.Manifold.Orientation.ofOther M.orientation).Preserves o Φ ∧
      Φ '' (M.punctured : Set M.carrier) = U ∧ M.BoundaryMarked ∧
      _root_.Skein.IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation) o
        (M.punctured : Set M.carrier)ᶜ (U : Set S)ᶜ Φ ∧
      _root_.Skein.IsMarkedInclusion o (_root_.Manifold.Orientation.ofOther M.orientation)
        (U : Set S)ᶜ (M.punctured : Set M.carrier)ᶜ Φ.symm ∧
      (∀ (p : M.carrier) (c c' : ℝ → M.carrier),
        _root_.Skein.MullerSkein.IsQuantumBracelet.IsClockwiseAt o (Φ p) (Φ ∘ c) (Φ ∘ c') ↔
          _root_.Skein.MullerSkein.IsQuantumBracelet.IsClockwiseAt
            (_root_.Manifold.Orientation.ofOther M.orientation) p c c') ∧
      Δ₀.side = Δ.side ∧ ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x := by
  obtain ⟨M, Φ, ho, himg, hM, hj, hinv, hclock⟩ := exists_model o U hfin hb
  obtain ⟨Δ₀, hside, hface⟩ :=
    _root_.Skein.MullerSkein.exists_idealTriangulation_preimage Φ ho himg Δ
  exact ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, hclock, hside, hface⟩

end Canon.MarkedSurface
