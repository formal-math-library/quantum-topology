/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.InducedMap
import Canon.Lemmas.Bordism.MappingCylinderIsotopy

/-!
# The maps induced by diffeomorphisms under a field theory

A topological quantum field theory turns closed manifolds and their oriented diffeomorphisms into
vector spaces and linear maps; isotopic diffeomorphisms induce the same map.

## Main results

* `BordismB.TQFT.inducedMap_orientedDiffeo_trans`: the map of a composite.
* `BordismB.TQFT.inducedMap_eq_of_isotopic`: isotopic diffeomorphisms.
-/

open CategoryTheory BordismB.ClosedOrientedManifold

universe u

namespace BordismB.TQFT

variable {n : ℕ} {k : Type u} [Field k] (F : TQFT n (ModuleCat.{u} k))
  {L M N : ClosedOrientedManifold n}

/-- **The map of a composite** of oriented diffeomorphisms is the composite of their maps. -/
theorem inducedMap_orientedDiffeo_trans (f : OrientedDiffeo L M) (g : OrientedDiffeo M N) :
    F.inducedMap (f.trans g).1 (f.trans g).2 = F.inducedMap g.1 g.2 ∘ₗ F.inducedMap f.1 f.2 := by
  have h : (Hom.ofDiffeo (f.trans g).1 (f.trans g).2 : L ⟶ N) =
      ((Hom.ofDiffeo f.1 f.2 : L ⟶ M) ≫ (Hom.ofDiffeo g.1 g.2 : M ⟶ N) : L ⟶ N) :=
    (Hom.ofDiffeo_comp_ofDiffeo f.1 f.2 g.1 g.2).symm
  exact congrArg ModuleCat.Hom.hom ((congrArg F.map h).trans (F.map_comp _ _))

/-- **Isotopic diffeomorphisms induce the same map.** -/
theorem inducedMap_eq_of_isotopic {f g : OrientedDiffeo M N} (h : f.Isotopic g) :
    F.inducedMap f.1 f.2 = F.inducedMap g.1 g.2 :=
  congrArg (fun c : M ⟶ N => (F.map c).hom) h.ofDiffeo_eq

end BordismB.TQFT
