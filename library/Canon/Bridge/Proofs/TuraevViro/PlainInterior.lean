/-
The truncated space without the truncation triangles as the plain space off the marked vertices.
-/
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation

/-!
# The truncated space without the truncation triangles

Without its truncation triangles the truncated space of a gluing is the space of the gluing
without marks minus its marked vertices.  The vertices left there are the unmarked vertices.

## Main results

* `Canon.TetrahedralGluing.nonempty_homeomorph_compl_truncationTriangles`
* `Canon.TetrahedralGluing.ncard_unmarked_plainVertices`
-/

noncomputable section

open Set

namespace Canon.TetrahedralGluing

variable (G : TetrahedralGluing)

/-- **Off the truncation triangles.**  The truncated space without the truncation triangles is the
plain space below height one. -/
theorem nonempty_homeomorph_compl_truncationTriangles :
    Nonempty (↥(G.truncationTriangles)ᶜ ≃ₜ
      {z : G.plain.space // G.plain.rootHeight G.plainRoots z < 1}) := by
  classical
  obtain ⟨e, he⟩ := G.exists_plainCutHomeomorph
  obtain ⟨f, -⟩ := G.plain.exists_homeomorph_offRoots G.plainRoots
  have hval : ∀ p : G.TruncatedPieces,
      G.plain.rootHeight G.plainRoots (e.symm (Quot.mk _ p)).1 =
        G.plain.pieceHeight G.plainRoots p.1 := fun p => by rw [he]; rfl
  have hatRoot : ∀ t v, G.plain.AtRoot G.plainRoots t v ↔ G.IsIdealCorner t v := fun t v =>
    G.cornerClass_mem_plainRoots_iff (t, v)
  have key : ∀ x, G.plain.rootHeight G.plainRoots (e.symm x).1 < 2 / 3 ↔
      x ∉ G.truncationTriangles := fun x => by
    constructor
    · rintro h ⟨p, rfl, v, hv, hpv⟩
      rw [hval, G.plain.pieceHeight_eq G.plainRoots p.1 ((hatRoot _ v).2 hv)
        (by rw [hpv]; norm_num), hpv] at h
      exact lt_irrefl _ h
    · intro h
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      refine lt_of_le_of_ne (e.symm (Quot.mk _ p)).2 fun heq => h ⟨p, rfl, ?_⟩
      rw [hval] at heq
      obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun a => if G.plain.AtRoot G.plainRoots p.1.1 a then p.1.2 a else 0
      rw [_root_.TetrahedralGluing.pieceHeight, hv] at heq
      by_cases hr : G.plain.AtRoot G.plainRoots p.1.1 v
      · rw [if_pos hr] at heq
        exact ⟨v, (hatRoot _ v).1 hr, heq⟩
      · rw [if_neg hr] at heq
        norm_num at heq
  refine ⟨Homeomorph.trans ?_ f⟩
  exact
    { toFun := fun x => ⟨(e.symm x.1).1, (key x.1).2 x.2⟩
      invFun := fun z => ⟨e ⟨z.1, z.2.le⟩, by
        have h := (key (e ⟨z.1, z.2.le⟩)).1
        rw [e.symm_apply_apply] at h
        exact h z.2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun z => Subtype.ext (show (e.symm (e ⟨z.1, z.2.le⟩)).1 = z.1 by
        rw [e.symm_apply_apply])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The vertices of the plain gluing below height one are as many as the unmarked vertices. -/
theorem ncard_unmarked_plainVertices :
    {z : G.plain.space | G.plain.rootHeight G.plainRoots z < 1 ∧
      z ∈ range fun x : G.Tetrahedron × Fin 4 => G.plain.vertex x.1 x.2}.ncard =
      Nat.card G.InteriorVertex := by
  classical
  have hlt : ∀ x : G.Tetrahedron × Fin 4,
      G.plain.rootHeight G.plainRoots (G.plain.vertex x.1 x.2) < 1 ↔
        ¬G.IsIdealCorner x.1 x.2 := fun x => by
    rw [G.plain.rootHeight_vertex]
    by_cases h : G.IsIdealCorner x.1 x.2
    · rw [if_pos ((G.cornerClass_mem_plainRoots_iff x).2 h)]
      simp [h]
    · rw [if_neg fun h' => h ((G.cornerClass_mem_plainRoots_iff x).1 h')]
      simp [h]
  have heq : ∀ x y : G.Tetrahedron × Fin 4, G.plain.vertex x.1 x.2 = G.plain.vertex y.1 y.2 ↔
      G.vertex x.1 x.2 = G.vertex y.1 y.2 := fun x y =>
    (G.plain.vertex_eq_vertex_iff x y).trans (G.cornerClass_eq_iff x y)
  rw [← Nat.card_coe_set_eq]
  symm
  have hrep : ∀ v : G.InteriorVertex, ∃ x : G.Tetrahedron × Fin 4,
      G.vertex x.1 x.2 = v.1 ∧ ¬G.IsIdealCorner x.1 x.2 := fun ⟨v, hv⟩ => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep v
    exact ⟨x, rfl, fun h => hv ((G.isIdeal_vertex_iff x.1 x.2).2 h)⟩
  choose rep hrep hrep' using hrep
  refine Nat.card_eq_of_bijective
    (fun v => ⟨G.plain.vertex (rep v).1 (rep v).2, (hlt _).2 (hrep' v), ⟨rep v, rfl⟩⟩)
    ⟨fun v w h => ?_, ?_⟩
  · refine Subtype.ext ?_
    rw [← hrep v, ← hrep w]
    exact (heq _ _).1 (congrArg Subtype.val h)
  · rintro ⟨_, hz, x, rfl⟩
    let v : G.InteriorVertex :=
      ⟨G.vertex x.1 x.2, fun h => (hlt x).1 hz ((G.isIdeal_vertex_iff x.1 x.2).1 h)⟩
    exact ⟨v, Subtype.ext ((heq _ _).2 (hrep v))⟩

end Canon.TetrahedralGluing

end
