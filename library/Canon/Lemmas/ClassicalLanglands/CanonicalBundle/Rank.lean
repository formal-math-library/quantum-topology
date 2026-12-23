import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.FrameRank

/-!
# The canonical bundle as a line bundle

The canonical bundle of a smooth curve has frames with one element, so it is a line bundle.

## Main results

* `ClassicalLanglands.isLocallyFreeOfRank_one_canonicalBundle`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme (canonicalBundle)

namespace ClassicalLanglands

/-- The canonical bundle of a smooth curve over a field is a line bundle. -/
theorem isLocallyFreeOfRank_one_canonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] :
    IsLocallyFreeOfRank 1 (canonicalBundle f) :=
  isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hx, hU, ⟨b⟩⟩ := CurveBridge.exists_omegaChart f x
    exact ⟨U, _, hx, CurveBridge.isFrame_toOmega f hU (b.reindex (Equiv.ofUnique Unit (Fin 1)))⟩

end ClassicalLanglands
