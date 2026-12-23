import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom
import Mathlib.Topology.Homotopy.Equiv

/-!
# Rectilinear against framed embeddings of cubes

The deformation of the morphisms between families of unions of cubes makes the inclusion of the
rectilinear morphisms a homotopy equivalence, so a weak equivalence of singular complexes.

## Main results

* `FactorizationHomology.RectFam.exists_homotopyEquiv_homMap`: the homotopy equivalence.
-/

universe w

open CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.RectFam

variable {n : ℕ}

/-- **Rectilinear morphisms are all morphisms up to homotopy.**  The inclusion of the space of
rectilinear morphisms between two families of unions of cubes is a homotopy equivalence. -/
theorem exists_homotopyEquiv_homMap (a b : RectFam.{w} n) :
    ∃ e : ContinuousMap.HomotopyEquiv (a ⟶ b) (a.1 ⟶ b.1), ∀ f, e.toFun f = f.1 := by
  obtain ⟨g, H, hg, hH⟩ := exists_deformation a b
  let i : C(a ⟶ b, a.1 ⟶ b.1) := ⟨fun f => f.1, continuous_subtype_val⟩
  let r : C(a.1 ⟶ b.1, a ⟶ b) := ⟨fun f => ⟨g f, hg f⟩, g.continuous.subtype_mk _⟩
  let L : ContinuousMap.Homotopy (ContinuousMap.id (a ⟶ b)) (r.comp i) :=
    { toFun := fun q => ⟨H (q.1, q.2.1), hH q.1 q.2.1 q.2.2⟩
      continuous_toFun := Continuous.subtype_mk (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun f => Subtype.ext (H.apply_zero f.1)
      map_one_left := fun f => Subtype.ext (H.apply_one f.1) }
  exact ⟨⟨i, r, ⟨L.symm⟩, ⟨H.symm⟩⟩, fun _ => rfl⟩

end FactorizationHomology.RectFam

end
