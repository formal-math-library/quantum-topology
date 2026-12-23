/-
Wall vertices of decorated complexes and of collared bordisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# Wall vertices of decorated complexes and of collared bordisms

In a complex without strata below the walls every vertex of a simplex of a wall is a vertex of
the wall, so a wall vertex as soon as the complex is modelled there.  In a bordism with a cylinder
at each end a simplex whose vertices all lie in the ends lies in an end.

## Main results

* `FieldTheoryResults.RTDefect.isWallVertex_of_isModelledAt`.
* `FieldTheoryResults.RTDefect.exists_isWallVertex_surface`: every point of a wall of a decorated surface
  has a wall vertex.
* `FieldTheoryResults.RTDefect.mem_ends_collaredBordism`: the simplices in the ends of a collared bordism.
* `FieldTheoryResults.RTDefect.exists_isWallVertex_collaredBordism`: points of walls off the ends have one.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {L : Fin 4 → Type u} {c : ℕ} {P : StratifiedComplex L c}

/-- A modelled vertex of a simplex of a wall is a wall vertex. -/
theorem isWallVertex_of_isModelledAt (hc : c ≤ 2) (hF : P.Frontier)
    (hlow : ∀ s x, P.label s = some x → (2 : Fin 4) ≤ x.1)
    {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)}
    (hadj : ∀ y, ∃ la lb, adj 2 y 1 = Class.mk (twoPointSphere la lb)) {s : Finset ℕ} {y : L 2}
    (hy : P.label s = some ⟨2, y⟩) {v : ℕ} (hv : v ∈ s) (h : IsModelledAt adj P v) :
    IsWallVertex P v := by
  obtain ⟨x, hx⟩ : ∃ x, P.label {v} = some x :=
    Option.isSome_iff_exists.1 (mem_vertices_of_mem (mem_faces.2 (by rw [hy]; rfl)) hv)
  rcases hF hy (singleton_subset_iff.2 hv) hx with rfl | hlt
  · obtain ⟨la, lb, hl⟩ := hadj y
    exact ⟨y, la, lb, exists_wallModel h hx hl hc⟩
  · exact absurd hlt (not_lt.2 (hlow _ _ hx))

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- Every point of a wall of a decorated surface without strata below the walls has a wall
vertex. -/
theorem exists_isWallVertex_surface
    (hlow : ∀ s x, M.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hadj : ∀ y, ∃ la lb, D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb))
    {z : M.complex.Space} {y : D.Label 2} (hz : M.complex.labelAt z = some ⟨2, y⟩) :
    ∃ v, 0 < z.1 v ∧ IsWallVertex M.complex v := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces z.2.2.2.1
  exact ⟨v, (z.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support z v).2 hv),
    isWallVertex_of_isModelledAt (by norm_num) M.frontier hlow hadj hz hv
      (M.isModelled v (mem_vertices_of_mem z.2.2.2.1 hv))⟩

/-- A simplex of a cylinder glued before a prebordism with all vertices in the incoming end is a
simplex of that end. -/
theorem mem_in_cylinder_comp {W : Prebordism M N} (hW : W.HasEnds) {s : Finset ℕ}
    (hs : s ∈ ((Prebordism.cylinder M).comp W).complex.faces) (h : ∀ p ∈ s, ∃ v, p = 9 * v) :
    ∃ t ∈ M.complex.faces, t.image (fun v => 9 * v) = s := by
  classical
  obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_faces hs
  rw [Prebordism.comp_complex, faces_union, faces_union] at hs
  rcases hs with (hs | hs) | hs
  · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hr)
    have hlev : ∀ q ∈ r, q = 3 * (q / 3) := fun q hq => by
      obtain ⟨v, hv⟩ := h _ (mem_image_of_mem _ hq)
      omega
    refine ⟨r.image (· / 3), ?_, ?_⟩
    · change Prebordism.prismLabel M.complex r = some x at hx
      rw [Prebordism.prismLabel] at hx
      split_ifs at hx
      exact mem_faces.2 (by rw [hx]; rfl)
    · rw [image_image]
      refine image_congr fun q hq => ?_
      have := hlev q hq
      simp only [Function.comp_apply]
      omega
  · obtain ⟨v, -, hv⟩ := Prebordism.mem_vertices_collar (Prebordism.hasEnds_cylinder M) hW
      (mem_vertices_of_mem hs hp₀)
    obtain ⟨w, hw⟩ := h p₀ hp₀
    simp only [Prebordism.cylinder, Prebordism.outMap_mk] at hv
    omega
  · have := Prebordism.mod_of_mem_map_three_add_two (mem_vertices_of_mem hs hp₀)
    obtain ⟨w, hw⟩ := h p₀ hp₀
    omega

/-- A simplex of a cylinder glued after a prebordism with all vertices in the outgoing end is a
simplex of that end. -/
theorem mem_out_comp_cylinder {W : Prebordism M N} (hW : W.HasEnds) {s : Finset ℕ}
    (hs : s ∈ (W.comp (Prebordism.cylinder N)).complex.faces) (h : ∀ p ∈ s, ∃ v, p = 9 * v + 8) :
    ∃ t ∈ N.complex.faces, t.image (fun v => 9 * v + 8) = s := by
  classical
  obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_faces hs
  rw [Prebordism.comp_complex, faces_union, faces_union] at hs
  rcases hs with (hs | hs) | hs
  · have := Prebordism.mod_of_mem_map_three (mem_vertices_of_mem hs hp₀)
    obtain ⟨w, hw⟩ := h p₀ hp₀
    omega
  · obtain ⟨v, -, hv⟩ := Prebordism.mem_vertices_collar hW (Prebordism.hasEnds_cylinder N)
      (mem_vertices_of_mem hs hp₀)
    obtain ⟨w, hw⟩ := h p₀ hp₀
    simp only [Prebordism.cylinder, Prebordism.inMap_mk] at hv
    omega
  · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hr)
    have hlev : ∀ q ∈ r, q = 3 * (q / 3) + 2 := fun q hq => by
      obtain ⟨v, hv⟩ := h _ (mem_image_of_mem _ hq)
      omega
    refine ⟨r.image (· / 3), ?_, ?_⟩
    · change Prebordism.prismLabel N.complex r = some x at hx
      rw [Prebordism.prismLabel] at hx
      split_ifs at hx
      exact mem_faces.2 (by rw [hx]; rfl)
    · rw [image_image]
      refine image_congr fun q hq => ?_
      have := hlev q hq
      simp only [Function.comp_apply]
      omega

/-- The incoming end of a collared bordism. -/
theorem inMap_collaredBordism {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    (W : DefectBordism M N) :
    W.collaredBordism.inMap = fun v => 27 * v :=
  funext fun v => by
    show 3 * (3 * (3 * v)) = 27 * v
    omega

/-- The outgoing end of a collared bordism. -/
theorem outMap_collaredBordism {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    (W : DefectBordism M N) :
    W.collaredBordism.outMap = fun v => 9 * v + 8 :=
  funext fun v => by
    show 3 * (3 * v + 2) + 2 = 9 * v + 8
    omega

/-- **A simplex of a collared bordism with all vertices in the ends lies in one of them.** -/
theorem mem_ends_collaredBordism (W : DefectBordism M N) {s : Finset ℕ}
    (hs : s ∈ W.collaredBordism.complex.faces)
    (h : ∀ p ∈ s, p ∈ W.collaredBordism.inMap '' M.complex.vertices ∪
      W.collaredBordism.outMap '' N.complex.vertices) :
    (∃ t ∈ M.complex.faces, t.image W.collaredBordism.inMap = s) ∨
      ∃ t ∈ N.complex.faces, t.image W.collaredBordism.outMap = s := by
  classical
  rw [inMap_collaredBordism, outMap_collaredBordism] at h ⊢
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  have hW := W.hasEnds
  set Q := (Prebordism.cylinder M).comp W.toPrebordism
  have hs' : s ∈ (Q.comp (Prebordism.cylinder N)).complex.faces := hs
  by_cases hout : ∃ v, 9 * v + 8 ∈ s
  · obtain ⟨v, hv⟩ := hout
    refine Or.inr (mem_out_comp_cylinder (hM.comp hW) hs' fun p hp => ?_)
    rcases h p hp with ⟨a, -, ha⟩ | ⟨a, -, ha⟩ <;> simp only at ha
    swap
    · exact ⟨a, ha.symm⟩
    exfalso
    rw [Prebordism.comp_complex, faces_union, faces_union] at hs'
    rcases hs' with (hs' | hs') | hs'
    · have := Prebordism.mod_of_mem_map_three (mem_vertices_of_mem hs' hv)
      omega
    · obtain ⟨b, -, hb⟩ := Prebordism.mem_vertices_collar (hM.comp hW) hN
        (mem_vertices_of_mem hs' hv)
      simp only [Prebordism.cylinder, Prebordism.inMap_mk] at hb
      omega
    · have := Prebordism.mod_of_mem_map_three_add_two (mem_vertices_of_mem hs' hp)
      omega
  · have hin : ∀ p ∈ s, ∃ a, p = 27 * a := fun p hp => by
      rcases h p hp with ⟨a, -, ha⟩ | ⟨a, -, ha⟩ <;> simp only at ha
      · exact ⟨a, ha.symm⟩
      · exact absurd ⟨a, ha ▸ hp⟩ hout
    obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_faces hs
    obtain ⟨a₀, ha₀⟩ := hin p₀ hp₀
    rw [Prebordism.comp_complex, faces_union, faces_union] at hs'
    rcases hs' with (hs' | hs') | hs'
    · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs'
      obtain ⟨t, ht, rfl⟩ := mem_in_cylinder_comp hW hr fun q hq => by
        obtain ⟨a, ha⟩ := hin _ (mem_image_of_mem _ hq)
        exact ⟨a, by omega⟩
      refine Or.inl ⟨t, ht, ?_⟩
      rw [image_image]
      exact image_congr fun v _ => by simp only [Function.comp_apply]; omega
    · obtain ⟨b, -, hb⟩ := Prebordism.mem_vertices_collar (hM.comp hW) hN
        (mem_vertices_of_mem hs' hp₀)
      simp only [Prebordism.comp, Prebordism.cylinder, Prebordism.inMap_mk,
        Prebordism.outMap_mk] at hb
      omega
    · have := Prebordism.mod_of_mem_map_three_add_two (mem_vertices_of_mem hs' hp₀)
      omega

/-- A point of a wall of a collared bordism that lies in no end has a wall vertex. -/
theorem exists_isWallVertex_collaredBordism (W : DefectBordism M N)
    (hlow : ∀ s x, W.collaredBordism.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hadj : ∀ y, ∃ la lb, D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb))
    {z : W.collaredBordism.complex.Space} {y : D.Label 2}
    (hz : W.collaredBordism.complex.labelAt z = some ⟨2, y⟩)
    (hin : ∀ t ∈ M.complex.faces,
      t.image W.collaredBordism.inMap ≠ W.collaredBordism.complex.support z.1)
    (hout : ∀ t ∈ N.complex.faces,
      t.image W.collaredBordism.outMap ≠ W.collaredBordism.complex.support z.1) :
    ∃ v, 0 < z.1 v ∧ IsWallVertex W.collaredBordism.complex v := by
  by_contra hno
  refine (mem_ends_collaredBordism W z.2.2.2.1 fun p hp => ?_).elim
    (fun ⟨t, ht, e⟩ => hin t ht e) fun ⟨t, ht, e⟩ => hout t ht e
  by_contra hp'
  refine hno ⟨p, (z.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support z p).2 hp),
    isWallVertex_of_isModelledAt (by norm_num) W.collaredBordism.frontier hlow hadj hz hp
      (W.collaredBordism.isModelled p (mem_vertices_of_mem z.2.2.2.1 hp)
        (fun h => hp' (Or.inl h)) fun h => hp' (Or.inr h))⟩

end FieldTheoryResults.RTDefect
