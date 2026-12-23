/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.AttachCylinder

/-!
# Composites of decorated bordisms are unions

The composite of two decorated bordisms has a cylinder glued between them.  When the two complexes
themselves can be glued simplicially along the common end, their union is the composite, up to an
isomorphism relative to the ends.

## Main results

* `DefectTQFT.DefectBordism.isoRelEnds_comp_of_union`: the union is the composite.
-/

open Finset

universe u

namespace DefectTQFT.DefectBordism

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D}

/-- **The composite of decorated bordisms is the union along the common end**: if `U` consists of
copies of `W` and `V` that meet exactly in the common end, with the outer ends of `W` and of `V`,
then `U` is isomorphic to the composite of `W` and `V` relative to its ends. -/
theorem isoRelEnds_comp_of_union (W : DefectBordism M N) (V : DefectBordism N P)
    {U : Prebordism M P} {r r' : ℕ → ℕ} (hr : Set.InjOn r W.complex.vertices)
    (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    (hc : U.complex = (W.complex.map r).union (V.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v))
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v)) :
    U.IsoRelEnds (W.toPrebordism.comp V.toPrebordism) :=
  have hW : W.toPrebordism.HasEnds :=
    ⟨W.injOn_in, W.injOn_out, W.label_in, W.label_out, W.disjoint_ends⟩
  have hV : V.toPrebordism.HasEnds :=
    ⟨V.injOn_in, V.injOn_out, V.label_in, V.label_out, V.disjoint_ends⟩
  Prebordism.isoRelEnds_union hW hV (Prebordism.isoRelEnds_comp_cylinder hW W.cone_out) hr hr' hmid
    hcap hc hi ho

end DefectTQFT.DefectBordism
