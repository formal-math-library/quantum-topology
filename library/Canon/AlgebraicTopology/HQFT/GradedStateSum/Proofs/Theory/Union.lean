/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Triangulations of a disjoint union

A subcomplex that triangulates the whole space is the whole triangulation, so a mark of a
disjoint union in which the marks of both pieces are subcomplexes, with the same paths, is
isomorphic to their union.

## Main statements

* `DefectTQFT.IsSubtriangulation.surjective`, `DefectTQFT.IsSubtriangulation.mem_iff`
* `HQFT.StateSum.Mark.exists_unionIso_of_path`
-/

open PreAbstractSimplicialComplex
open scoped Manifold

universe u v'

noncomputable section

namespace DefectTQFT

variable {Y : Type u} [TopologicalSpace Y] {T₀ T : TriangulationB Y}
  {ι : Fin T₀.numVertices → Fin T.numVertices}

/-- Every simplex is in the image of a subcomplex that triangulates the whole space. -/
theorem IsSubtriangulation.exists_image_eq (h : IsSubtriangulation id T₀ T ι)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) : ∃ t ∈ T₀.faces, t.image ι = s := by
  classical
  let y := T₀.toHomeomorph.symm (T.toHomeomorph (T.barycentreCoord s hs))
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := T) h.injective h.mem y
  have hb : y' = T.barycentreCoord s hs := T.toHomeomorph.injective
    ((h.apply y y' fun a => (congrFun hy' _).trans (h.injective.extend_apply _ _ a)).trans
      (T₀.toHomeomorph.apply_symm_apply _))
  obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 y.2
  have hsub : ∀ u ∈ s, ∃ a ∈ t, ι a = u := fun u hu => by
    have hne : (y' : Fin T.numVertices → ℝ) u ≠ 0 := by
      rw [hb]
      change (if u ∈ s then ((s.card : ℝ))⁻¹ else 0) ≠ 0
      rw [if_pos hu]
      exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨u, hu⟩).ne')
    rw [hy'] at hne
    by_cases hex : ∃ a, ι a = u
    · obtain ⟨a, rfl⟩ := hex
      rw [h.injective.extend_apply] at hne
      exact ⟨a, by_contra fun hat => hne (hyt.2 a hat), rfl⟩
    · exact absurd (Function.extend_apply' _ _ _ hex) hne
  refine ⟨t.filter (ι · ∈ s), T₀.down_closed t ht _ (Finset.filter_subset _ _) ?_, ?_⟩
  · obtain ⟨u, hu⟩ := T.nonempty_of_mem s hs
    obtain ⟨a, ha, hau⟩ := hsub u hu
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hau.symm ▸ hu⟩⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨a, ⟨_, ha⟩, hau⟩ => hau ▸ ha, fun hu =>
      let ⟨a, ha, hau⟩ := hsub u hu; ⟨a, ⟨ha, hau.symm ▸ hu⟩, hau⟩⟩

/-- A subcomplex that triangulates the whole space has all vertices. -/
theorem IsSubtriangulation.surjective (h : IsSubtriangulation id T₀ T ι) :
    Function.Surjective ι := fun u => by
  obtain ⟨t, -, ht⟩ := h.exists_image_eq (T.singleton_mem u)
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1
    (show u ∈ t.image ι from ht.symm ▸ Finset.mem_singleton_self u)
  exact ⟨a, ha⟩

/-- A subcomplex that triangulates the whole space has all simplices. -/
theorem IsSubtriangulation.mem_iff (h : IsSubtriangulation id T₀ T ι)
    (s : Finset (Fin T₀.numVertices)) : s.image ι ∈ T.faces ↔ s ∈ T₀.faces := by
  refine ⟨fun hs => ?_, h.mem s⟩
  obtain ⟨t, ht, hts⟩ := h.exists_image_eq hs
  exact Finset.image_injective h.injective hts ▸ ht

end DefectTQFT

namespace HQFT.StateSum

open DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Paths homotopic to one after renaming their starts are homotopic. -/
theorem homotopic_cast_of_cast {a b c : X} {p : Path a x} {q : Path b x} {r : Path c x}
    (hb : c = b) (ha : c = a) (hp : (p.cast ha rfl).Homotopic r)
    (hq : (q.cast hb rfl).Homotopic r) : (p.cast (hb.symm.trans ha) rfl).Homotopic q := by
  subst hb
  subst ha
  exact hp.trans hq.symm

/-- A mark of a disjoint union in whose triangulation those of two marks of the pieces are
subcomplexes, with the same paths, is isomorphic to their union, by the two maps of vertices. -/
theorem Mark.exists_unionIso_of_path {M N L : XManifold.{u} X x 2}
    (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N) (m : Mark x L)
    {i : Fin a.T.numVertices → Fin m.T.numVertices}
    {j : Fin b.T.numVertices → Fin m.T.numVertices} (hi : IsSubtriangulation D.i a.T m.T i)
    (hj : IsSubtriangulation D.j b.T m.T j)
    (hpi : ∀ v, ∃ h : M.charMap (a.T.vertex v) = L.charMap (m.T.vertex (i v)),
      ((m.path (i v)).cast h rfl).Homotopic (a.path v))
    (hpj : ∀ v, ∃ h : N.charMap (b.T.vertex v) = L.charMap (m.T.vertex (j v)),
      ((m.path (j v)).cast h rfl).Homotopic (b.path v)) :
    ∃ iso : Mark.Iso (XManifold.XHomeomorph.refl L) (a.union D b) m,
      (∀ v, iso.e (a.unionInl D b v) = i v) ∧ ∀ v, iso.e (a.unionInr D b v) = j v := by
  classical
  let e : Fin (a.union D b).T.numVertices → Fin m.T.numVertices := Fin.addCases i j
  have hel : ∀ v, e (a.unionInl D b v) = i v := fun v => Fin.addCases_left v
  have her : ∀ v, e (a.unionInr D b v) = j v := fun v => Fin.addCases_right v
  have hne : ∀ u v, i u ≠ j v := fun u v huv => by
    have h₀ := vertex_eq_apply (f := ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩)
      hi.apply hi.injective u
    have h₁ := vertex_eq_apply (f := ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩)
      hj.apply hj.injective v
    rw [huv] at h₀
    exact Set.disjoint_left.1 D.isCompl_range.disjoint ⟨_, rfl⟩ ⟨_, (h₀.symm.trans h₁).symm⟩
  have hinj : Function.Injective e := fun u v huv => by
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := a.union_vertex_cases D b u <;>
      obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := a.union_vertex_cases D b v <;> simp only [hel, her] at huv
    · rw [hi.injective huv]
    · exact absurd huv (hne p q)
    · exact absurd huv.symm (hne q p)
    · rw [hj.injective huv]
  have hsub : IsSubtriangulation id (a.union D b).T m.T e := by
    refine ⟨hinj, fun u v huv hf => ?_, fun s hs => ?_, fun y y' h => ?_⟩
    · rcases (a.mem_union_faces D b).1 hf with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1
          (show u ∈ t.image (a.unionInl D b) by rw [hts]; simp)
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1
          (show v ∈ t.image (a.unionInl D b) by rw [hts]; simp)
        rw [hel, hel]
        exact hi.lt p q ((a.strictMono_unionInl D b).lt_iff_lt.1 huv) (a.T.down_closed t ht _
          (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)) (Finset.insert_nonempty _ _))
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1
          (show u ∈ t.image (a.unionInr D b) by rw [hts]; simp)
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1
          (show v ∈ t.image (a.unionInr D b) by rw [hts]; simp)
        rw [her, her]
        exact hj.lt p q ((a.strictMono_unionInr D b).lt_iff_lt.1 huv) (b.T.down_closed t ht _
          (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)) (Finset.insert_nonempty _ _))
    · rcases (a.mem_union_faces D b).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [Finset.image_image, show e ∘ a.unionInl D b = i from funext hel]
        exact hi.mem t ht
      · rw [Finset.image_image, show e ∘ a.unionInr D b = j from funext her]
        exact hj.mem t ht
    · obtain ⟨p, hp⟩ | ⟨p, hp⟩ : (a.union D b).T.toHomeomorph y ∈ Set.range D.i ∨
          (a.union D b).T.toHomeomorph y ∈ Set.range D.j :=
        (Set.eq_univ_iff_forall.1 (D.isCompl_range.sup_eq_top) _)
      · obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (T' := (a.union D b).T)
          (a.strictMono_unionInl D b).injective (fun s hs => a.image_unionInl_mem D b hs)
          (a.T.toHomeomorph.symm p)
        have hzy : z = y := (a.union D b).T.toHomeomorph.injective
          ((unionTriangulation_apply_inl D a b _ z fun v => (congrFun hz _).trans
            ((a.strictMono_unionInl D b).injective.extend_apply _ _ v)).trans
              ((congrArg D.i (a.T.toHomeomorph.apply_symm_apply p)).trans hp))
        refine (hi.apply (a.T.toHomeomorph.symm p) y' fun v => ?_).trans
          ((congrArg D.i (a.T.toHomeomorph.apply_symm_apply p)).trans hp)
        rw [← hel, h, ← hzy, hz]
        exact (a.strictMono_unionInl D b).injective.extend_apply _ _ v
      · obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (T' := (a.union D b).T)
          (a.strictMono_unionInr D b).injective (fun s hs => a.image_unionInr_mem D b hs)
          (b.T.toHomeomorph.symm p)
        have hzy : z = y := (a.union D b).T.toHomeomorph.injective
          ((unionTriangulation_apply_inr D a b _ z fun v => (congrFun hz _).trans
            ((a.strictMono_unionInr D b).injective.extend_apply _ _ v)).trans
              ((congrArg D.j (b.T.toHomeomorph.apply_symm_apply p)).trans hp))
        refine (hj.apply (b.T.toHomeomorph.symm p) y' fun v => ?_).trans
          ((congrArg D.j (b.T.toHomeomorph.apply_symm_apply p)).trans hp)
        rw [← her, h, ← hzy, hz]
        exact (a.strictMono_unionInr D b).injective.extend_apply _ _ v
  refine ⟨⟨Equiv.ofBijective e ⟨hinj, hsub.surjective⟩, hsub.lt, hsub.mem_iff, hsub.apply,
    fun v => ?_⟩, hel, her⟩
  obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := a.union_vertex_cases D b v
  · obtain ⟨h, hh⟩ := hpi p
    obtain ⟨h', hh'⟩ := a.union_path_inl D b p
    rw [show (Equiv.ofBijective e ⟨hinj, hsub.surjective⟩) (a.unionInl D b p) = i p from hel p]
    exact ⟨h'.symm.trans h, homotopic_cast_of_cast h' h hh hh'⟩
  · obtain ⟨h, hh⟩ := hpj p
    obtain ⟨h', hh'⟩ := a.union_path_inr D b p
    rw [show (Equiv.ofBijective e ⟨hinj, hsub.surjective⟩) (a.unionInr D b p) = j p from her p]
    exact ⟨h'.symm.trans h, homotopic_cast_of_cast h' h hh hh'⟩

end HQFT.StateSum

end
