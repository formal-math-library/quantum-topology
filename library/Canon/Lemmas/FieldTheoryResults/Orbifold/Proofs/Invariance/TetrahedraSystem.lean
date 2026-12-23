/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.SignedChain
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Filling
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# The system of tetrahedra of a triangulated bordism

The tetrahedra of a triangulated bordism, with the order of the vertices reversed, form an
oriented system whose free faces are the triangles of the two ends.

## Main definitions

* `FieldTheoryResults.Orbifold.orbifoldSystem t`, `FieldTheoryResults.Orbifold.orbifoldTet t`: the system.

## Main results

* `FieldTheoryResults.Orbifold.isOriented_orbifoldSystem`: it is oriented.
* `FieldTheoryResults.Orbifold.mate_orbifoldSystem_eq_none_iff`: its free faces are those of the ends.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff
open DefectTQFT

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- The system of tetrahedra of a triangulated bordism, in the reversed order of the vertices. -/
def orbifoldSystem : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier) :=
  TetraSystem.ofTriangulation (reversed t.toTriangulation) (reversedSign t.sign)
    (isFundamentalCycle_reversedSign t.isOfClass t.isFundamentalCycle).2.1

/-- The tetrahedra of the system. -/
def orbifoldTet : Fin (orbifoldSystem t).card ≃ t.toTriangulation.Simplex 3 :=
  (Fintype.equivFin _).symm.trans reversedSimplex.symm

/-- The sign of a tetrahedron of the system. -/
theorem orbifoldSystem_positive (a : Fin (orbifoldSystem t).card) :
    (orbifoldSystem t).positive a = (t.sign (orbifoldTet t a) == -1) :=
  rfl

/-- A tetrahedron of the system is that of the triangulation, read backwards. -/
theorem orbifoldSystem_cell (a : Fin (orbifoldSystem t).card) (y : stdSimplex ℝ (Fin 4)) :
    (orbifoldSystem t).cell a y = (orbifoldTet t a).toSingular (stdSimplex.map Fin.rev y) := by
  show ((Fintype.equivFin _).symm a).toSingular y = _
  refine Eq.trans ?_ (reversedSimplex_toSingular (orbifoldTet t a) y)
  exact congrArg (fun s : (reversed t.toTriangulation).Simplex 3 => s.toSingular y)
    ((reversedSimplex (T := t.toTriangulation)).apply_symm_apply _).symm

/-- **The system is oriented.** -/
theorem isOriented_orbifoldSystem : (orbifoldSystem t).IsOriented W.orientation :=
  SurgeryHQFT.isOriented_ofTriangulation
    (isFundamentalCycle_reversedSign t.isOfClass t.isFundamentalCycle)

/-- The faces of a tetrahedron in the reversed order. -/
theorem face_reversedSimplex {d : ℕ} (s : t.toTriangulation.Simplex (d + 1)) (j : Fin (d + 2)) :
    (reversedSimplex s).face j = reversedSimplex (s.face j.rev) := by
  refine Subtype.ext ?_
  show (s.1.map Fin.revPerm.toEmbedding).erase ((reversedSimplex s).vertex j) =
    (s.1.erase (s.vertex j.rev)).map Fin.revPerm.toEmbedding
  rw [Finset.map_erase, reversedSimplex_vertex]
  rfl

/-- Faces are glued when they are one triangle of two tetrahedra. -/
theorem mate_orbifoldSystem (a b : Fin (orbifoldSystem t).card × Fin 4) :
    (orbifoldSystem t).mate a = some b ↔ orbifoldTet t b.1 ≠ orbifoldTet t a.1 ∧
      (orbifoldTet t b.1).face b.2.rev = (orbifoldTet t a.1).face a.2.rev := by
  have key : ∀ (p p' : (reversed t.toTriangulation).Simplex 3) (i j : Fin 4),
      p.face i = p'.face j ↔
        (reversedSimplex.symm p).face i.rev = (reversedSimplex.symm p').face j.rev :=
      fun p p' i j => by
    obtain ⟨p, rfl⟩ := reversedSimplex.surjective p
    obtain ⟨p', rfl⟩ := reversedSimplex.surjective p'
    rw [face_reversedSimplex, face_reversedSimplex, EmbeddingLike.apply_eq_iff_eq,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine Option.map_eq_some_iff.trans ?_
  constructor
  · rintro ⟨⟨p, i⟩, hc, rfl⟩
    obtain ⟨hne, hf⟩ := (TetraSystem.partner_eq_some_iff _ _ _).1 hc
    have he := (Fintype.equivFin ((reversed t.toTriangulation).Simplex 3)).symm_apply_apply p
    exact ⟨fun h => hne (he.symm.trans
        ((reversedSimplex (T := t.toTriangulation)).symm.injective h)),
      (key _ _ _ _).1 ((congrArg (fun q => TriangulationB.Simplex.face q i) he).trans hf)⟩
  · rintro ⟨hne, hf⟩
    refine ⟨((Fintype.equivFin _).symm b.1, b.2), (TetraSystem.partner_eq_some_iff _ _ _).2 ?_,
      Prod.ext (Equiv.apply_symm_apply _ _) rfl⟩
    exact ⟨fun e => hne (congrArg reversedSimplex.symm e), (key _ _ _ _).2 hf⟩

/-- **The free faces are the triangles of the two ends.** -/
theorem mate_orbifoldSystem_eq_none_iff (a : Fin (orbifoldSystem t).card × Fin 4) :
    (orbifoldSystem t).mate a = none ↔ ((orbifoldTet t a.1).face a.2.rev).1 ∈ t.endFaces := by
  classical
  set s := orbifoldTet t a.1
  set k := a.2.rev
  have hs : insert (s.vertex k) (s.face k).1 = s.1 :=
    Finset.insert_erase (Finset.orderEmbOfFin_mem s.1 s.2.2 k)
  have hk : s.vertex k ∉ (s.face k).1 := fun h => (Finset.mem_erase.1 h).1 rfl
  constructor
  · intro hn
    by_contra hend
    obtain ⟨v, v', hvv, hv, hv', -⟩ := t.exists_inner_sides (s.face k) hend
    obtain ⟨x, hx, hxne⟩ : ∃ x, (x ∉ (s.face k).1 ∧
        insert x (s.face k).1 ∈ t.toTriangulation.faces) ∧ x ≠ s.vertex k := by
      by_cases h : v = s.vertex k
      · exact ⟨v', hv', fun e => hvv (h.trans e.symm)⟩
      · exact ⟨v, hv, h⟩
    let σ : t.toTriangulation.Simplex 3 :=
      ⟨_, hx.2, by rw [Finset.card_insert_of_notMem hx.1, (s.face k).2.2]⟩
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq
      (s := σ) (t := s.face k) (Finset.subset_insert _ _)
    have hne : σ ≠ s := fun e => hxne (by_contra fun h => by
      have hmem : x ∈ insert (s.vertex k) (s.face k).1 := by
        rw [hs, ← e]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.1 hmem).elim h hx.1)
    have hm := (mate_orbifoldSystem t a ((orbifoldTet t).symm σ, i.rev)).2
      ⟨by rw [Equiv.apply_symm_apply]; exact hne,
        by rw [Equiv.apply_symm_apply, Fin.rev_rev]; exact hi⟩
    rw [hn] at hm
    exact Option.some_ne_none _ hm.symm
  · intro hend
    by_contra hn
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨hne, hf⟩ := (mate_orbifoldSystem t a b).1 hb
    obtain ⟨v, -, hall⟩ := t.exists_end_side (s.face k) hend
    obtain ⟨x, hx, hxb, hxf⟩ := t.exists_eq_insert (T := s.face k) (σ := orbifoldTet t b.1)
      (hf ▸ Finset.erase_subset _ _)
    refine hne (Subtype.ext ?_)
    rw [hxb, ← hs, hall x hx hxf, hall _ hk (hs.symm ▸ s.2.1)]

/-- A face that is the image of a triangle of an end has its vertices in their order. -/
theorem vertex_of_face_eq {Z : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation Z}
    {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hι : StrictMono ι) {r : σ.toTriangulation.Simplex 2} {s : t.toTriangulation.Simplex 3}
    {k : Fin 4} (h : (s.face k).1 = r.1.image ι) (i : Fin 3) :
    s.vertex (k.succAbove i) = ι (r.vertex i) := by
  rw [← s.vertex_face k i]
  exact (congrFun (Finset.orderEmbOfFin_unique (s.face k).2.2
    (f := ι ∘ r.vertex) (fun i => h ▸ Finset.mem_image_of_mem ι
      (Finset.orderEmbOfFin_mem _ _ i)) (hι.comp r.vertex.strictMono)) i).symm

/-- A free face is the image of a triangle of one of the ends. -/
theorem exists_end_triangle {a : Fin (orbifoldSystem t).card × Fin 4}
    (ha : (orbifoldSystem t).mate a = none) :
    (∃ r : τ.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex) ∨
    ∃ r : τ'.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex := by
  classical
  have h3 := ((orbifoldTet t a.1).face a.2.rev).2.2
  rcases (mate_orbifoldSystem_eq_none_iff t a).1 ha with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · exact Or.inl ⟨⟨q, hq, (Finset.card_image_of_injective q
      t.strictMono_inVertex.injective).symm.trans ((congrArg Finset.card e).trans h3)⟩, e.symm⟩
  · exact Or.inr ⟨⟨q, hq, (Finset.card_image_of_injective q
      t.strictMono_outVertex.injective).symm.trans ((congrArg Finset.card e).trans h3)⟩, e.symm⟩

/-- The dual strand enters the bordism by a triangle of the incoming end exactly when that is
negative. -/
theorem outgoing_inVertex {a : Fin (orbifoldSystem t).card × Fin 4}
    {r : τ.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.inVertex) :
    decide (τ.sign r = -1) = !(orbifoldSystem t).outgoing a := by
  obtain ⟨σ, hσ, hsgn⟩ := t.existsUnique_of_inVertex r
  obtain rfl : orbifoldTet t a.1 = σ := (hσ _).1 (h ▸ Finset.erase_subset _ _)
  have e := hsgn a.2.rev h
  rw [TetraSystem.outgoing, orbifoldSystem_positive]
  revert e
  generalize τ.sign r = x
  generalize t.sign (orbifoldTet t a.1) = y
  generalize a.2 = j
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    fin_cases j <;> decide

/-- The dual strand leaves the bordism by a triangle of the outgoing end exactly when that is
negative. -/
theorem outgoing_outVertex {a : Fin (orbifoldSystem t).card × Fin 4}
    {r : τ'.toTriangulation.Simplex 2}
    (h : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image t.outVertex) :
    decide (τ'.sign r = -1) = (orbifoldSystem t).outgoing a := by
  obtain ⟨σ, hσ, hsgn⟩ := t.existsUnique_of_outVertex r
  obtain rfl : orbifoldTet t a.1 = σ := (hσ _).1 (h ▸ Finset.erase_subset _ _)
  have e := hsgn a.2.rev h
  rw [TetraSystem.outgoing, orbifoldSystem_positive]
  revert e
  generalize τ'.sign r = x
  generalize t.sign (orbifoldTet t a.1) = y
  generalize a.2 = j
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    fin_cases j <;> decide

/-- A triangle of an end of the bordism is a free face. -/
theorem exists_free_face {q : Finset (Fin t.toTriangulation.numVertices)}
    (hq : q ∈ t.endFaces) (h3 : q.card = 3) :
    ∃ a, (orbifoldSystem t).mate a = none ∧ ((orbifoldTet t a.1).face a.2.rev).1 = q := by
  obtain ⟨σ, hσ⟩ := t.exists_tetrahedron (t.mem_faces_of_mem_endFaces hq)
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := σ)
    (t := (⟨q, t.mem_faces_of_mem_endFaces hq, h3⟩ : t.toTriangulation.Simplex 2)) hσ
  have e : ((orbifoldTet t ((orbifoldTet t).symm σ)).face i.rev.rev).1 = q := by
    rw [Equiv.apply_symm_apply, Fin.rev_rev, hi]
  exact ⟨((orbifoldTet t).symm σ, i.rev),
    (mate_orbifoldSystem_eq_none_iff t ((orbifoldTet t).symm σ, i.rev)).2 (e.symm ▸ hq), e⟩

end FieldTheoryResults.Orbifold

end
