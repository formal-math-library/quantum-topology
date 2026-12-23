/-
The genus of the sheet of a surface exterior.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet
import Canon.Bridge.Proofs.Knot.PeriodOne
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.TubePush

/-!
# The genus of the sheet of a surface exterior

The sheet of the exterior of a Seifert surface is the surface less a collar, so it is homeomorphic
to the surface: it has the same genus and one boundary circle.
-/

open scoped Manifold

namespace Canon.Sutured

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The sheet has the genus of the surface and one boundary circle. -/
theorem isOfType_sheet (hX : IsSurfaceExterior F τ E φ) {g : ℕ} (hg : F.HasGenus g) :
    _root_.Surface.IsOfType (E.sheet φ) g 1 0 := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
  refine (?_ : _root_.Surface.IsOfType F.carrier g 1 0).of_homeomorph e.symm
  have key : ∀ (L : Link), L.IsKnot → ∀ S : SeifertSurface L, S.HasGenus g →
      _root_.Surface.IsOfType S.carrier g 1 0 := fun L hL => by
    obtain ⟨k, rfl⟩ : ∃ k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        k.toPeriodOne = L := by
      obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := L
      obtain rfl : m = 1 := hL
      exact ⟨_root_.Knot.Link.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl (Fin 1)),
        _root_.Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩⟩
    exact fun S => _root_.Knot.isOfType_of_hasGenus S
  exact key K.1 K.2 F hg

end IsSurfaceExterior

end Canon.Sutured
