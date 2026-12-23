/-
An all-plus diagram of Müller's basis is not zero in the reduced stated skein algebra.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Diagram
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Independence
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Member
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.MullerDiagram
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.Transfer
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# All-plus diagrams of Müller's basis are not zero

On a smoothly triangulated surface a diagram of Müller's basis with all states `+` has the class
of a plus normal tangle, whose class in the reduced stated skein algebra is not zero.  So the
basis theorem is not needed to see that such a diagram is not zero.

## Main results

* `Skein.StatedTangle.IsMullerDiagram.ofStatedSkein_mk_ne_zero_ofSide`: on a glued space.
* `Skein.StatedTangle.IsMullerDiagram.ofStatedSkein_mk_ne_zero`: on a triangulated surface.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

/-- **An all-plus diagram of Müller's basis of a glued space of ideal triangles is not zero** in
the reduced stated skein algebra. -/
theorem StatedTangle.IsMullerDiagram.ofStatedSkein_mk_ne_zero_ofSide {F : Type u} [Finite F]
    {E : Type t} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e, ∃ f k, side f k = e) {R : Type*} [CommRing R] [Nontrivial R] (r : Rˣ)
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (hT : T.IsMullerDiagram (IdealRealization.orientation (side := side)))
    (hneg : T.1.2 (-1) = ∅) :
    ReducedStatedSkein.ofStatedSkein (IdealRealization.orientation (side := side)) R r
      (StatedSkein.mk IdealRealization.orientation R r T) ≠ 0 := by
  obtain ⟨n, m, c, γ₀, γ, ζ, η, ρ, σ, num, hev, e, h⟩ :=
    MullerSmoothing.exists_isStraightDiagram hsurj T hT.1 hT.2.1 hT.2.2.1
  -- the states are `+`
  have hσ : σ = fun _ _ => (1 : ℤˣ) := h.state_eq_one hneg
  subst hσ
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out
  have := ((ClosurePattern.ofNum num hev).triangulation hsurj).t2Space
  obtain ⟨Φ, hΦ⟩ :=
    (ClosurePattern.ofNum num hev).exists_linearMap_forall_exists_isPlusNormal hsurj hχ R r
  obtain ⟨X, C, k, -, -, hX, -, hTX, -⟩ := hΦ h.isFanInput (h.not_homotopic_sideSet hT.1)
    (h.not_loopHomotopic_const hT.1) h.pos h.contDiff h.periodic h.contDiffOn h.isTangleParam
    h.lt_of_num_lt
  have hmk : StatedSkein.mk (IdealRealization.orientation (side := side)) R r T =
      StatedSkein.mk IdealRealization.orientation R r X := by
    rw [← hTX]
    unfold StatedSkein.mk
    rw [h.mk_eq]
  rw [hmk]
  exact (linearIndependent_ofStatedSkein_mk_of_isPlusNormal hsurj r hχ (fun _ : Unit => X)
    (fun _ l => (k (ClosurePattern.Label.old l), 0)) (fun _ _ _ => rfl) (fun _ => hX)
    fun _ _ => rfl).ne_zero ()

/-- **An all-plus diagram of Müller's basis of a smoothly triangulated surface is not zero** in
the reduced stated skein algebra. -/
theorem StatedTangle.IsMullerDiagram.ofStatedSkein_mk_ne_zero {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type u} {E : Type t}
    {lam : IdealTriangulation S F E} (hlam : lam.IsSmooth (𝓡∂ 2) o) {R : Type*} [CommRing R]
    [Nontrivial R] (r : Rˣ) {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsMullerDiagram o)
    (hneg : T.1.2 (-1) = ∅) :
    ReducedStatedSkein.ofStatedSkein o R r (StatedSkein.mk o R r T) ≠ 0 := by
  have : Finite F := lam.finite_faces
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  obtain ⟨Θ, hΘo, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
  have h1 : ∀ z, Θ (Θ.symm z) = z := Θ.apply_symm_apply
  have h2 : ∀ z, Θ.symm (Θ z) = z := Θ.symm_apply_apply
  have hj := IsMarkedEmbedding.of_inverse (j := Θ.symm) (k := Θ) h1 h2 Θ.symm.contMDiff
    Θ.contMDiff hΘo.diffeomorph_symm hΘo
  have hk := IsMarkedEmbedding.of_inverse (j := Θ) (k := Θ.symm) h2 h1 Θ.contMDiff
    Θ.symm.contMDiff hΘo hΘo.diffeomorph_symm
  obtain ⟨e, he⟩ := ReducedStatedSkein.exists_algEquiv_mapEmbedding hj hk h1 h2 R r
  intro h0
  have hT' : (T.mapEmbedding hj).IsMullerDiagram IdealRealization.orientation :=
    hT.mapEmbedding hj Θ.symm.toHomeomorph.isEmbedding
      ((range_eq_univ.2 fun z => ⟨Θ z, h2 z⟩) ▸ isClopen_univ)
      fun ψ hψ _ => ⟨Θ ∘ ψ, hψ.mapEmbedding hk, funext fun x => (h2 (ψ x)).symm⟩
  refine hT'.ofStatedSkein_mk_ne_zero_ofSide lam.side_surjective r
    (by rw [StatedTangle.mapEmbedding_snd, hneg, image_empty]) ?_
  rw [← he, h0, map_zero]

end Skein
