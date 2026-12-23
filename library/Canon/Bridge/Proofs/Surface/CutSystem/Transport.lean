/-
The complex of cut systems of a topological surface through a smooth model.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso
import Canon.Lemmas.Surface.Intersection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Surface.CutSystem.MoveGraph

/-!
# Transport of the complex of cut systems

A homeomorphism carries the complex of cut systems of one space onto that of the other, and a
closed orientable surface of genus `g` is homeomorphic to a smooth oriented surface with a maximal
system of `g` curves.  So the theorem of Hatcher and Thurston need only be proved for the latter.

## Main results

* `Surface.CutSystem.isSimplyConnectedWith_cells_of_homeomorph`
* `Surface.IsOfType.nonempty_homeomorph_standardCollar`
* `Canon.StandardSurface.nonempty_cutVertex`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}

/-- A homeomorphism preserves intersection numbers of classes. -/
theorem CurveClass.intersection_map (h : X ≃ₜ Y) (a b : CurveClass X) :
    (CurveClass.map h a).intersection (CurveClass.map h b) = a.intersection b := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨D, hD, rfl⟩ := b.exists_mk
  simp [geometricIntersection_image]

namespace CutSystem

/-- A homeomorphism carries simple moves to simple moves. -/
theorem IsSimpleMove.map (h : X ≃ₜ Y) {s t : CutSystem X g} (hst : s.IsSimpleMove t) :
    (s.map h).IsSimpleMove (t.map h) := by
  obtain ⟨A, a, b, ha, hb, hab, hs, ht, h1⟩ := hst
  exact ⟨CurveClass.map h '' A, CurveClass.map h a, CurveClass.map h b,
    (CurveClass.map_injective h).mem_set_image.not.2 ha,
    (CurveClass.map_injective h).mem_set_image.not.2 hb, (CurveClass.map_injective h).ne hab,
    by simp [CutSystem.map, hs, image_insert_eq], by simp [CutSystem.map, ht, image_insert_eq],
    by rw [CurveClass.intersection_map, h1]⟩

/-- The graph of cut systems of a homeomorphic space is isomorphic. -/
def mapIso (h : X ≃ₜ Y) (g : ℕ) : moveGraph X g ≃g moveGraph Y g where
  toFun s := s.map h
  invFun s := s.map h.symm
  left_inv s := by simp only [← map_trans, h.self_trans_symm, map_refl]
  right_inv s := by simp only [← map_trans, h.symm_trans_self, map_refl]
  map_rel_iff' {s t} := by
    refine ⟨fun hst => ?_, fun hst => hst.map h⟩
    have := IsSimpleMove.map h.symm hst
    simp only [Equiv.coe_fn_mk, ← map_trans, h.self_trans_symm, map_refl] at this
    exact this

/-- The graph isomorphism is the image of cut systems. -/
theorem mapIso_apply (h : X ≃ₜ Y) (s : CutSystem X g) : mapIso h g s = s.map h := rfl

/-- The image of a common part has as many classes. -/
private theorem ncard_map (h : X ≃ₜ Y) (A : Set (CurveClass X)) :
    (CurveClass.map h '' A).ncard = A.ncard :=
  ncard_image_of_injective _ (CurveClass.map_injective h)

/-- A homeomorphism carries cells to cells. -/
theorem map_mem_cells (h : X ≃ₜ Y) {s : CutSystem X g} {p : (moveGraph X g).Walk s s}
    (hp : p ∈ cells X g s) : p.map (mapIso h g).toHom ∈ cells Y g (s.map h) := by
  rcases hp with ⟨t, u, ⟨A, x, y, z, hA, hs, ht, hu, h1, h2, h3⟩, hsup⟩ |
    ⟨t, u, v, ⟨A, x, x', y, y', hA, hs, ht, hu, hv, h1, h2, h3, h4, h5, h6⟩, hsup⟩ |
    ⟨w, ⟨A, x, hA, h0, h1, h2, h3, h4, hnext, hopp⟩, hw, hsup⟩
  · refine .inl ⟨t.map h, u.map h, ⟨CurveClass.map h '' A, CurveClass.map h x,
      CurveClass.map h y, CurveClass.map h z, ?_⟩, ?_⟩
    · simp [CutSystem.map, ncard_map, hA, hs, ht, hu, image_insert_eq,
        CurveClass.intersection_map, h1, h2, h3]
    · exact (SimpleGraph.Walk.support_map _ _).trans (congrArg (List.map _) hsup)
  · refine .inr <| .inl ⟨t.map h, u.map h, v.map h, ⟨CurveClass.map h '' A, CurveClass.map h x,
      CurveClass.map h x', CurveClass.map h y, CurveClass.map h y', ?_⟩, ?_⟩
    · simp [CutSystem.map, ncard_map, hA, hs, ht, hu, hv, image_insert_eq,
        CurveClass.intersection_map, h1, h2, h3, h4, h5, h6]
    · exact (SimpleGraph.Walk.support_map _ _).trans (congrArg (List.map _) hsup)
  · refine .inr <| .inr ⟨fun i => (w i).map h, ⟨CurveClass.map h '' A,
      fun i => CurveClass.map h (x i), ?_⟩, by simp [hw], ?_⟩
    · simp [CutSystem.map, ncard_map, hA, h0, h1, h2, h3, h4, image_insert_eq,
        CurveClass.intersection_map, hnext, hopp]
    · refine (SimpleGraph.Walk.support_map _ _).trans ((congrArg (List.map _) hsup).trans ?_)
      rw [List.map_append, List.map_ofFn]
      rfl

/-- Simple connectivity of the complex of cut systems does not change along homeomorphisms. -/
theorem isSimplyConnectedWith_cells_of_homeomorph (h : X ≃ₜ Y)
    (hX : (moveGraph X g).IsSimplyConnectedWith (cells X g)) :
    (moveGraph Y g).IsSimplyConnectedWith (cells Y g) :=
  hX.of_iso (mapIso h g) fun _ _ hc => map_mem_cells h hc

end CutSystem

end Surface

namespace Canon.StandardSurface

/-- The standard surface of genus `g` has a maximal system of `g` curves. -/
theorem nonempty_cutVertex (g : ℕ) :
    Nonempty (CutVertex g (StandardCollar.surface g).carrier) := by
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (HandlebodyProfile.Surface g))
  obtain ⟨x, hx⟩ := exists_isCutSystem (g := g)
  exact ⟨{ curve := x
           isCutSystem := hx
           maximal := IsCutSystem.not_isPreconnected_compl_sdiff (S := StandardCollar.surface g)
             (x := x) hx (hasEulerChar_surface g) }⟩

end Canon.StandardSurface
