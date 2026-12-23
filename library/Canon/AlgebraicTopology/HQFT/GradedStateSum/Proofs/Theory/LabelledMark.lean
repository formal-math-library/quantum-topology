/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Union
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Filling
import Canon.Lemmas.HQFT.StateSum.MarkIso

/-!
# Marks and fillings of labelled triangulations

The labels of a triangulation with paths at the vertices are the inverses of its degrees, so a
labelled triangulated X-surface is a mark and a labelled triangulated X-cobordism that extends
those of its bases is a filling.

## Main definitions

* `HQFT.StateSum.Filling.ofCobordismTriangulation`, `HQFT.StateSum.Mark.isoOfIsSubtriangulation`

## Main statements

* `HQFT.StateSum.edgeDegree_eq_inv_edgeLabel`
-/

open DefectTQFT
open scoped Manifold

universe u w' v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The degrees are the inverses of the labels. -/
theorem edgeDegree_eq_inv_edgeLabel {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (g : C(M, X)) (δ : ∀ v, Path (g (T.vertex v)) x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeDegree φ T g δ e.1.1 e.1.2 = (edgeLabel (φ : _ →* G) T g δ e)⁻¹ :=
  edgeDegree_of_mem φ T g δ e.2.2

/-- A triangulated cobordism with paths at the vertices that extend those of its bases is a
filling. -/
def Filling.ofCobordismTriangulation {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} {h₀ : T₀.IsOfClass (𝓡 2) 1} {h₁ : T₁.IsOfClass (𝓡 2) 1}
    {δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x}
    {δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x} (F : CobordismTriangulation W T₀ T₁)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (he₀ : PathsExtend F.ι₀ δ₀ ε) (he₁ : PathsExtend F.ι₁ δ₁ ε) :
    Filling W ⟨T₀, h₀, δ₀⟩ ⟨T₁, h₁, δ₁⟩ where
  T := F.T
  isOfClass := hF
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  ι₀ := F.ι₀
  ι₁ := F.ι₁
  injective₀ := F.isSubtriangulation₀.injective
  injective₁ := F.isSubtriangulation₁.injective
  lt₀ := F.isSubtriangulation₀.lt
  lt₁ := F.isSubtriangulation₁.lt
  mem₀ := F.isSubtriangulation₀.mem
  mem₁ := F.isSubtriangulation₁.mem
  apply₀ := F.isSubtriangulation₀.apply
  apply₁ := F.isSubtriangulation₁.apply
  path := ε
  path₀ := he₀
  path₁ := he₁

/-- An X-homeomorphism is an isomorphism between marks if it carries one triangulation to the
other, up to a renumbering that keeps the order on edges, with paths that agree up to homotopy. -/
def Mark.isoOfIsSubtriangulation {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} (m : Mark x M)
    (m' : Mark x N) {i : Fin m.T.numVertices → Fin m'.T.numVertices}
    (hi : IsSubtriangulation f.toDiffeomorph m.T m'.T i) (hδ : PathsExtend i m.path m'.path) :
    Mark.Iso f m m' :=
  have h : IsSubtriangulation id (m.T.mapHomeomorph f.toDiffeomorph.toHomeomorph) m'.T i := hi
  { e := Equiv.ofBijective i ⟨hi.injective, h.surjective⟩
    lt := hi.lt
    mem_iff := h.mem_iff
    apply := hi.apply
    path := hδ }

end HQFT.StateSum

end
