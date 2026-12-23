import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueMaps
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueObjects
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Segal

/-!
# The strings of a local condition

The strings of 1-morphisms with a local condition form a simplicial category of strings: they are
glued from a front part and the last edge.

## Main results

* `FurtherProofs.CatC.Condition.IsLocal.isStringColumn`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
open Canon.SimplicialSpace (frontIncl backIncl)

namespace FurtherProofs.CatC

namespace Displayed

variable {m : SegalGamma}

theorem vertex_eq_id (i : Fin 1) : vertex (m := m) i = 𝟭 _ :=
  (congrArg (restrictFunctor (𝟙 m)) (show OrderHom.const (Fin 1) i = OrderHom.id from
    OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _))).trans restrictFunctor_id

/-- Over a single vertex a displayed functor that is the identity on the vertices is one. -/
theorem IsVertical.exists_eqToHom {W W' : Displayed m (Fin 1)} {F : W ⟶ W'} (hF : IsVertical F) :
    ∃ e : W = W', F = eqToHom e := by
  obtain ⟨e, he⟩ := hF 0
  have key : ∀ {G : Displayed m (Fin 1) ⥤ Displayed m (Fin 1)}, G = 𝟭 _ →
      ∀ e : G.obj W = G.obj W', G.map F = eqToHom e → ∃ e : W = W', F = eqToHom e := by
    rintro _ rfl e he
    exact ⟨e, he⟩
  exact key (vertex_eq_id 0) e he

theorem IsVertical.inv {P : Type} [Preorder P] {W W' : Displayed m P} {e : W ≅ W'}
    (h : IsVertical e.hom) : IsVertical e.inv := fun i => by
  obtain ⟨p, hp⟩ := h i
  refine ⟨p.symm, ?_⟩
  rw [← cancel_epi ((vertex i).map e.hom), ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, hp, eqToHom_trans, eqToHom_refl]

end Displayed

open Displayed

variable {C : Condition} {m : SegalGamma}

namespace Condition

theorem Cell.ext_val {P : Type} [Preorder P] {W W' : C.Cell m P} (h : W.val = W'.val) :
    W = W' := by
  cases W
  cases h
  rfl

/-- Isomorphisms of displayed categories that are the identity on the vertices give isomorphisms of
strings. -/
def cellIso {P : Type} [Preorder P] {W W' : C.Cell m P} (e : W.val ≅ W'.val)
    (h : IsVertical e.hom) : W ≅ W' where
  hom := ⟨e.inv, h.inv⟩
  inv := ⟨e.hom, h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

end Condition

/-- Strings without edges are isomorphic only if they are equal. -/
theorem Condition.eq_of_hom {x y : (column C.cellDiagram m).obj (op ⦋0⦌)} (f : x ⟶ y) : x = y := by
  obtain ⟨e, -⟩ := f.2.exists_eqToHom
  exact Cell.ext_val e.symm

theorem Condition.IsLocal.isStringColumn (hC : C.IsLocal) :
    IsStringColumn (column C.cellDiagram m) where
  isThin W W' := ⟨fun F G => by
    obtain ⟨e, he⟩ := F.2.exists_eqToHom
    obtain ⟨e', he'⟩ := G.2.exists_eqToHom
    exact Subtype.ext (he.trans he'.symm)⟩
  isGroupoid := ⟨fun {W W'} F => by
    obtain ⟨e, he⟩ := F.2.exists_eqToHom
    obtain rfl : W = W' := Cell.ext_val e.symm
    obtain rfl : F = 𝟙 W := Subtype.ext he
    infer_instance⟩
  exists_lift i x y e := by
    obtain ⟨p, -⟩ := e.hom.2.exists_eqToHom
    exact ⟨x, ⟨Iso.refl x⟩, Cell.ext_val p.symm⟩
  hom_ext {n W W'} F G hf hb := Subtype.ext (hom_ext_of_restrict (hC.hasPushes W'.property)
    (congrArg Subtype.val hf) (congrArg Subtype.val hb))
  exists_hom {n W W'} u v := by
    obtain ⟨F, hF, hu, hv⟩ := exists_hom_of_restrict (hC.hasPushes W'.property) u.2 v.2
    exact ⟨⟨F, hF⟩, Subtype.ext hu, Subtype.ext hv⟩
  exists_obj {n} x y e := by
    obtain ⟨z, hz, ⟨a, ha⟩, b, hb⟩ := exists_obj_of_restrict (hC.hasPushes x.property)
      (hC.hasPushes y.property) (congrArg Cell.val e)
    let z' : C.Cell m (Fin (n + 1 + 1)) := ⟨z, hC.glue hz (hC.of_iso a.symm ha.inv x.property)
      (hC.of_iso b.symm hb.inv y.property)⟩
    exact ⟨z', ⟨cellIso (W := (C.restrictCell (𝟙 m) (frontIncl n 1).toOrderHom).obj z') a ha⟩,
      ⟨cellIso (W := (C.restrictCell (𝟙 m) (backIncl n 1).toOrderHom).obj z') b hb⟩⟩

end FurtherProofs.CatC
