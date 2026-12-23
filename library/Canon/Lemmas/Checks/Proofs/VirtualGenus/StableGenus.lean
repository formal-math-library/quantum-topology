/-
The supporting genus is the least genus of a thickened surface up to stable equivalence.
-/
import Canon.Bridge.Proofs.Checks.VirtualGenus.Representation
import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Virtual.Proofs.VirtualLinks

/-!
# Virtual link diagrams and links in thickened surfaces

Virtual link diagrams represent the same virtual link exactly when the links in thickened surfaces
with their Gauss diagrams are stably equivalent.  So the supporting genus of a virtual link is the
least genus of a surface among the links in thickened surfaces that are stably equivalent to one of
them.

## Main results

* `Virtual.SurfaceLink.orientedStablyEquivalent_iff_equivalent`.
* `Checks.isLeast_genus_orientedStablyEquivalent`.
-/

open Virtual
open Published3 (gaussDiagramOf)
open Published3.Links.GaussDiagrams

/-- Links in thickened surfaces are stably equivalent exactly when the virtual link diagrams with
their Gauss diagrams represent the same virtual link. -/
theorem Virtual.SurfaceLink.orientedStablyEquivalent_iff_equivalent {P Q : SurfaceLink}
    {G : GaussDiagramB P.n} {H : GaussDiagramB Q.n} (hG : P.HasGaussDiagram G)
    (hH : Q.HasGaussDiagram H) {X Y : OrientedDiagram}
    (hX : (gaussDiagramOf X.code X.orientation).IsDeletion
      ({c | X.isVirtual c = true} : Finset X.code.Crossing) G.toLinkGauss)
    (hY : (gaussDiagramOf Y.code Y.orientation).IsDeletion
      ({c | Y.isVirtual c = true} : Finset Y.code.Crossing) H.toLinkGauss) :
    P.OrientedStablyEquivalent Q ↔ X.Equivalent Y := by
  rw [equivalent_iff_isVirtuallyEquivalent (isDeletion_iff_iso.1 hX) (isDeletion_iff_iso.1 hY)]
  refine ⟨fun h => h.toSuccessor_equiv hG hH, fun h => ?_⟩
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  obtain ⟨M, hM⟩ := Q.exists_isModelledBy
  exact (orientedStablyEquivalent_iff_isStablyEquivalent hL hM).2
    (Canon.LinkInThickenedSurface.isStablyEquivalent_of_isVirtuallyEquivalent h
      (hL.isGaussDiagramOf hG) (hM.isGaussDiagramOf hH))

/-- **The supporting genus is the least genus up to stable equivalence.**  Let `P` be a link in a
thickened surface whose Gauss diagram is that of the virtual link diagram `X`, which is not empty.
The supporting genus of `X` is the least genus of a connected surface among the links in thickened
surfaces that are stably equivalent to `P`. -/
theorem Checks.isLeast_genus_orientedStablyEquivalent {X : OrientedDiagram}
    (hX : 0 < X.code.numComponentsB) {P : SurfaceLink} {G : GaussDiagramB P.n}
    (hG : P.HasGaussDiagram G) (hXG : (gaussDiagramOf X.code X.orientation).IsDeletion
      ({c | X.isVirtual c = true} : Finset X.code.Crossing) G.toLinkGauss) :
    IsLeast {g : ℕ | ∃ Q, P.OrientedStablyEquivalent Q ∧ Surface.IsOfType Q.S g 0 0}
      X.supportingGenus := by
  convert isLeast_genus_representation hX using 1
  refine Set.ext fun g => ⟨fun ⟨Q, hQ, hg⟩ => ?_, fun ⟨Q, H, Y, hg, hH, hXY, hY⟩ =>
    ⟨Q, (SurfaceLink.orientedStablyEquivalent_iff_equivalent hG hH hXG hY).2 hXY, hg⟩⟩
  obtain ⟨Q', H, hiso, hH⟩ := Q.exists_isIsotopic_hasGaussDiagram
  obtain ⟨Y, hY⟩ := SharedLemmas.CodeRealisation.exists_diagramCode_eq_map
    (linkGaussEquiv H.toLinkGauss).signedCode
  have hY' := isDeletion_iff_iso.2 hY
  refine ⟨Q', H, Y, ?_, hH, (SurfaceLink.orientedStablyEquivalent_iff_equivalent hG hH hXG hY').1
    (.trans _ _ _ hQ (.rel _ _ (.inl hiso))), hY'⟩
  obtain ⟨L, h₁, h₂, -, rfl⟩ := hiso
  exact hg
