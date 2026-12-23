import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Export.Skein.OrientationExtension
import Canon.Lemmas.Skein.MullerTransport.SmallCopy
import Canon.Lemmas.Skein.MullerTransport.Triangulation

/-!
# The small model of a triangulated punctured surface

A triangulated compact surface less finitely many points, inside or on the boundary, oriented
away from them, is the complement of the marked points of a marked surface on a type of the
lowest universe, which carries the triangulation with the same labels of the sides.

## Main results

* `Export.exists_smallTriangulation`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The model of a triangulated punctured surface with its triangulation. -/
theorem exists_smallTriangulation {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S) (hU : (U : Set S)ᶜ.Finite)
    (o : Manifold.Orientation (𝓡∂ 2) U) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E) (hΔ : Δ.IsSmooth (𝓡∂ 2) o) :
    ∃ (M : Canon.MarkedSurface) (ψ : M.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U)
      (Δ₀ : Surface.IdealTriangulation M.punctured F E) (T : Canon.IdealTriangulation M)
      (eE : Fin T.numEdges ≃ E) (eF : Fin T.numFaces ≃ F),
      ((Manifold.Orientation.ofOther M.orientation).restrictOpens M.punctured).Preserves o ψ ∧
      (∀ f x, ψ (Δ₀.faceMap f x) = Δ.faceMap f x) ∧
      (∀ e, Δ₀.edgeSet e = ψ ⁻¹' Δ.edgeSet e) ∧
      (∀ f k, eE (T.side f k) = Δ.side (eF f) k) ∧ (∀ f, T.face f = Δ₀.markedFace (eF f)) ∧
      ∀ i, (T.edge i).inner = Subtype.val '' Δ₀.edgeSet (eE i) := by
  obtain ⟨o', rfl⟩ := exists_restrictOpens_eq_of_finite_compl U hU o
  obtain ⟨S₀, _, _, _, _, _, _, o₀, Φ, ho, -⟩ := Skein.exists_smallCopy o'
  let M : Canon.MarkedSurface :=
    { carrier := S₀
      orientation := o₀.toOther
      marked := (hU.preimage Φ.injective.injOn).toFinset }
  have hmark : (M.punctured : Set M.carrier) = Φ ⁻¹' U := by
    show ((hU.preimage Φ.injective.injOn).toFinset : Set S₀)ᶜ = _
    rw [Finite.coe_toFinset, preimage_compl, compl_compl]
    rfl
  have himg : Φ '' (M.punctured : Set M.carrier) = U := by
    rw [hmark]
    exact image_preimage_eq _ Φ.surjective
  have hor : Manifold.Orientation.ofOther M.orientation = o₀ :=
    Manifold.Orientation.ofOther_toOther o₀
  obtain ⟨Δ₀, hside, hface⟩ :=
    Skein.MullerSkein.exists_idealTriangulation_preimage (V := M.punctured) Φ ho himg Δ
  obtain ⟨o'', ho'', hs⟩ := (Skein.MullerSkein.exists_isSmooth_iff Φ ho himg hface).2
    ⟨_, o'.restrictOpens_preserves U, hΔ⟩
  obtain ⟨ψ, hψ, hp, -⟩ :=
    Skein.MullerSkein.exists_diffeomorph_restrict (V := M.punctured) Φ ho himg
  obtain ⟨T, eE, eF, hT, hTf, hTe⟩ :=
    Surface.IdealTriangulation.exists_other (M := M) Δ₀ (o' := o'') (by rw [hor]; exact ho'') hs
  have hfm : ∀ f x, ψ (Δ₀.faceMap f x) = Δ.faceMap f x := fun f x =>
    Subtype.ext ((hψ _).trans (hface f x))
  refine ⟨M, ψ, Δ₀, T, eE, eF, hor.symm ▸ hp, hfm, fun e => ?_, fun f k => ?_, hTf, hTe⟩
  · ext z
    constructor
    · rintro ⟨f, k, x, hk, hx, rfl⟩
      exact ⟨f, k, x, hside ▸ hk, hx, (hfm f x).symm⟩
    · rintro ⟨f, k, x, hk, hx, hz⟩
      exact ⟨f, k, x, hside.symm ▸ hk, hx, ψ.injective ((hfm f x).trans hz)⟩
  · rw [hT, hside]

end Export

end
