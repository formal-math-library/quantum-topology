/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.HQFT.StateSum.Filling

/-!
# The ends of a filling

A map of vertices that keeps the order and the simplices carries the edges of an end injectively
to edges of the filling, and a filling is a triangulated cobordism between the triangulations
of its marks.

## Main definitions

* `HQFT.StateSum.endEdge`, `HQFT.StateSum.Filling.toCobordismTriangulation`
-/

open PreAbstractSimplicialComplex DefectTQFT
open scoped Manifold

universe u v'

noncomputable section

namespace HQFT.StateSum

/-- The edges of an end inside the filling. -/
def endEdge {U N : ℕ} {L : PreAbstractSimplicialComplex (Fin U)}
    {K : PreAbstractSimplicialComplex (Fin N)} {ι : Fin U → Fin N} (hι : Function.Injective ι)
    (hlt : ∀ a b, a < b → ({a, b} : Finset (Fin U)) ∈ L.faces → ι a < ι b)
    (hmem : ∀ s ∈ L.faces, s.image ι ∈ K.faces) : L.OrdEdge ↪ K.OrdEdge where
  toFun e := ⟨(ι e.1.1, ι e.1.2), hlt _ _ e.2.1 e.2.2,
    by simpa [Finset.image_insert, Finset.image_singleton] using hmem _ e.2.2⟩
  inj' e e' h := Subtype.ext (Prod.ext (hι (congrArg (fun d => d.1.1) h))
    (hι (congrArg (fun d => d.1.2) h)))

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- The triangulated cobordism of a filling. -/
def Filling.toCobordismTriangulation (F : Filling W m₀ m₁) :
    CobordismTriangulation W m₀.T m₁.T where
  T := F.T
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  ι₀ := F.ι₀
  ι₁ := F.ι₁
  isSubtriangulation₀ := ⟨F.injective₀, F.lt₀, F.mem₀, F.apply₀⟩
  isSubtriangulation₁ := ⟨F.injective₁, F.lt₁, F.mem₁, F.apply₁⟩

end HQFT.StateSum

end
