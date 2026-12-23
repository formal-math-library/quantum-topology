import Canon.CraneYetter.Colouring
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFourManifold
import Canon.SimplicialComplex.OrdFourSimplex
import Canon.Triangulation.Simplex

/-!
# Triangulations as ordered oriented combinatorial 4-manifolds

A triangulation whose vertex links are combinatorial 3-spheres, with a coherent choice of signs
on its 4-simplices, is an ordered oriented combinatorial 4-manifold for the numbering of its
vertices. Its simplices are the increasing tuples of vertices that span a face.

## Main definitions

* `CraneYetter.Bridge.combinatorialFourManifold`: the manifold of such a triangulation.
* `CraneYetter.Bridge.edgeEquiv`, `CraneYetter.Bridge.triangleEquiv`,
  `CraneYetter.Bridge.tetrahedronEquiv`, `CraneYetter.Bridge.fourSimplexEquiv`: its simplices as
  ordered simplices of the complex.

## Main results

* `CraneYetter.Bridge.sign_eq_neg_of_erase_eq`: adjacent 4-simplices induce opposite signs.
-/

universe w'

namespace CraneYetter.Bridge

open PreAbstractSimplicialComplex

variable {X : Type w'} [TopologicalSpace X]

section Signs

variable {T : TriangulationB X} (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
  (o : T.Orientation 4)

include hT in
/-- Two 4-simplices of an oriented triangulated combinatorial 4-manifold that meet in a
tetrahedron induce opposite signs on it. -/
theorem sign_eq_neg_of_erase_eq {t t' : T.Simplex 4} (i j : Fin 5) (hne : t ≠ t')
    (h : t.1.erase (t.vertex i) = t'.1.erase (t'.vertex j)) :
    o.sign t' * (-1) ^ (j : ℕ) = -(o.sign t * (-1) ^ (i : ℕ)) := by
  classical
  set τ := t.1.erase (t.vertex i) with hτ
  have hi : t.vertex i ∈ t.1 := Finset.orderEmbOfFin_mem _ _ _
  have hj : t'.vertex j ∈ t'.1 := Finset.orderEmbOfFin_mem _ _ _
  have hcard : τ.card = 4 := by rw [hτ, Finset.card_erase_of_mem hi, t.2.2]
  have hne' : τ.Nonempty := Finset.card_pos.1 (by omega)
  have hτK : τ ∈ T.complex.faces :=
    (T.complex.isRelLowerSet_faces t.2.1).2 (Finset.erase_subset _ _) hne'
  obtain ⟨v, hv⟩ := hne'
  obtain ⟨a, b, -, -, -, -, -, hab⟩ :=
    Canon.SimplicialComplex.exists_pair_cofaces_of_vertexLink (by norm_num) (hT v) hτK hv hcard
  have coface : ∀ (s : T.Simplex 4) (l : Fin 5), s.1.erase (s.vertex l) = τ →
      s.1 = insert (s.vertex l) τ ∧ (s.vertex l = a ∨ s.vertex l = b) := by
    intro s l hl
    have hs : s.1 = insert (s.vertex l) τ := by
      rw [← hl]
      exact (Finset.insert_erase (Finset.orderEmbOfFin_mem s.1 s.2.2 l)).symm
    refine ⟨hs, hab _ ?_ (hs ▸ s.2.1)⟩
    rw [← hl]
    exact Finset.notMem_erase _ _
  have hvne : t.vertex i ≠ t'.vertex j := fun e => hne <| Subtype.ext <| by
    rw [(coface t i rfl).1, (coface t' j h.symm).1, e]
  have only : ∀ s : T.Simplex 4, ∀ l : Fin 5, s.1.erase (s.vertex l) = τ → s = t ∨ s = t' := by
    intro s l hl
    obtain ⟨hs, hsv⟩ := coface s l hl
    have key : s.vertex l = t.vertex i ∨ s.vertex l = t'.vertex j := by
      rcases (coface t i rfl).2 with h₁ | h₁ <;> rcases (coface t' j h.symm).2 with h₂ | h₂ <;>
        rcases hsv with h₃ | h₃ <;>
        first
          | exact Or.inl (h₃.trans h₁.symm)
          | exact Or.inr (h₃.trans h₂.symm)
          | exact absurd (h₁.trans h₂.symm) hvne
    exact key.imp (fun e => Subtype.ext (by rw [hs, e, (coface t i rfl).1]))
      fun e => Subtype.ext (by rw [hs, e, (coface t' j h.symm).1])
  have inner : ∀ (s : T.Simplex 4) (l : Fin 5), s.1.erase (s.vertex l) = τ →
      (∑ m : Fin 5, if s.1.erase (s.vertex m) = τ then (-1) ^ (m : ℕ) * (o.sign s : ℤ) else 0) =
        (-1) ^ (l : ℕ) * (o.sign s : ℤ) := by
    intro s l hl
    rw [Finset.sum_eq_single l ?_ (fun h => absurd (Finset.mem_univ l) h), if_pos hl]
    intro m _ hm
    rw [if_neg]
    intro hm'
    exact hm ((Finset.orderEmbOfFin _ s.2.2).injective
      ((Finset.erase_inj _ (Finset.orderEmbOfFin_mem _ _ m)).1 (hm'.trans hl.symm)))
  have hb := o.boundary_eq_zero τ hτK
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_add t t' hne ?_
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    inner t i rfl, inner t' j h.symm] at hb
  · refine Units.ext ?_
    push_cast
    linear_combination hb
  · intro s _ hs
    refine Finset.sum_eq_zero fun l _ => if_neg fun hl => ?_
    exact (only s l hl).elim hs.1 hs.2

end Signs

variable (T : TriangulationB X)

/-- The complex of a triangulation with its simplices ordered by the numbers of their vertices. -/
def orderedComplex : Canon.OrderedSimplicialComplex (Fin T.numVertices) where
  toAbstractSimplicialComplex := T.complex
  rel v w := v < w ∧ {v, w} ∈ T.complex.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw huv hvw := ⟨huv.1.trans hvw.1,
    (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩)
    fun h => ⟨h, (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)⟩

variable {T} {n : ℕ}

/-- An increasing tuple of vertices spanning a face is a simplex of the ordered complex. -/
def orderedSimplex (f : Fin (n + 1) → Fin T.numVertices) (hf : StrictMono f)
    (hF : Finset.univ.image f ∈ T.complex.faces) : (orderedComplex T).Simplex n :=
  ⟨f, fun i j h => ⟨hf h, (T.complex.isRelLowerSet_faces hF).2
    (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    (Finset.insert_nonempty _ _)⟩, hF⟩

variable (T) in
/-- The increasing tuples spanning faces are the simplices of the triangulation. -/
def simplexEquiv (n : ℕ) : (orderedComplex T).Simplex n ≃ T.Simplex n where
  toFun s := ⟨s.vertices, s.2.2, s.card_vertices⟩
  invFun t := orderedSimplex t.vertex t.vertex.strictMono (by
    rw [TriangulationB.Simplex.vertex, Finset.image_orderEmbOfFin_univ]
    exact t.2.1)
  left_inv s := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    (Finset.image_orderEmbOfFin_univ _ _)
  right_inv t := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)

/-- The vertices of a simplex keep their values under `simplexEquiv`. -/
theorem vertex_simplexEquiv (s : (orderedComplex T).Simplex n) (i : Fin (n + 1)) :
    (simplexEquiv T n s).vertex i = s.1 i :=
  (congrFun (Finset.orderEmbOfFin_unique _
    (fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)) fun _ _ h => (s.2.1 _ _ h).1) i).symm

variable (T) in
/-- The ordered oriented combinatorial 4-manifold of an oriented triangulation. -/
def combinatorialFourManifold (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (o : T.Orientation 4) : Canon.OrientedCombinatorialFourManifold (Fin T.numVertices) where
  toOrderedSimplicialComplex := orderedComplex T
  order := inferInstance
  rel_iff _ _ := Iff.rfl
  isCombinatorialFourManifold := hT
  sign ξ := o.sign (simplexEquiv T 4 ξ)
  sign_coherent t t' i j hne h := by
    refine sign_eq_neg_of_erase_eq hT o i j ((simplexEquiv T 4).injective.ne hne) ?_
    rw [vertex_simplexEquiv, vertex_simplexEquiv]
    exact (t.vertices_face i).symm.trans ((congrArg (·.vertices) h).trans (t'.vertices_face j))

section Equivs

/-- The edges of the ordered complex are the increasing pairs of vertices that span a face. -/
def edgeEquiv :
    (orderedComplex T).Simplex 1 ≃ T.complex.toPreAbstractSimplicialComplex.OrdEdge where
  toFun s := ⟨(s.1 0, s.1 1), (s.2.1 0 1 (by decide)).1, (s.2.1 0 1 (by decide)).2⟩
  invFun p := orderedSimplex ![p.1.1, p.1.2] (by simpa [Fin.strictMono_iff_lt_succ] using p.2.1)
    ((show ({p.1.1, p.1.2} : Finset _) = Finset.univ.image ![p.1.1, p.1.2] by
      ext; simp [Fin.exists_fin_succ, eq_comm]) ▸ p.2.2)
  left_inv s := Subtype.ext (by funext i; fin_cases i <;> rfl)
  right_inv _ := rfl

/-- The triangles of the ordered complex are the increasing triples of vertices that span a
face. -/
def triangleEquiv :
    (orderedComplex T).Simplex 2 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTriangle where
  toFun s := ⟨(s.1 0, s.1 1, s.1 2), (s.2.1 0 1 (by decide)).1, (s.2.1 1 2 (by decide)).1,
    (show ({s.1 0, s.1 1, s.1 2} : Finset _) = s.vertices by
      ext; simp [Canon.OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_succ, eq_comm])
        ▸ s.2.2⟩
  invFun p := orderedSimplex ![p.1.1, p.1.2.1, p.1.2.2]
    (by simpa [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ] using And.intro p.2.1 p.2.2.1)
    ((show ({p.1.1, p.1.2.1, p.1.2.2} : Finset _) = Finset.univ.image ![p.1.1, p.1.2.1, p.1.2.2] by
      ext; simp [Fin.exists_fin_succ, eq_comm]) ▸ p.2.2.2)
  left_inv s := Subtype.ext (by funext i; fin_cases i <;> rfl)
  right_inv _ := rfl

/-- The tetrahedra of the ordered complex are the increasing quadruples of vertices that span a
face. -/
def tetrahedronEquiv :
    (orderedComplex T).Simplex 3 ≃ T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron where
  toFun s := ⟨(s.1 0, s.1 1, s.1 2, s.1 3), (s.2.1 0 1 (by decide)).1, (s.2.1 1 2 (by decide)).1,
    (s.2.1 2 3 (by decide)).1,
    (show ({s.1 0, s.1 1, s.1 2, s.1 3} : Finset _) = s.vertices by
      ext; simp [Canon.OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_succ, eq_comm])
        ▸ s.2.2⟩
  invFun p := orderedSimplex ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2]
    (by simpa [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ] using
      And.intro p.2.1 (And.intro p.2.2.1 p.2.2.2.1))
    ((show ({p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2} : Finset _) =
        Finset.univ.image ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2] by
      ext; simp [Fin.exists_fin_succ, eq_comm]) ▸ p.2.2.2.2)
  left_inv s := Subtype.ext (by funext i; fin_cases i <;> rfl)
  right_inv _ := rfl

/-- The 4-simplices of the ordered complex are the increasing quintuples of vertices that span a
face. -/
def fourSimplexEquiv :
    (orderedComplex T).Simplex 4 ≃ T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex where
  toFun s := ⟨(s.1 0, s.1 1, s.1 2, s.1 3, s.1 4), (s.2.1 0 1 (by decide)).1,
    (s.2.1 1 2 (by decide)).1, (s.2.1 2 3 (by decide)).1, (s.2.1 3 4 (by decide)).1,
    (show ({s.1 0, s.1 1, s.1 2, s.1 3, s.1 4} : Finset _) = s.vertices by
      ext; simp [Canon.OrderedSimplicialComplex.Simplex.vertices, Fin.exists_fin_succ, eq_comm])
        ▸ s.2.2⟩
  invFun p := orderedSimplex ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2]
    (by simpa [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ] using
      And.intro p.2.1 (And.intro p.2.2.1 (And.intro p.2.2.2.1 p.2.2.2.2.1)))
    ((show ({p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2} : Finset _) =
        Finset.univ.image ![p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2] by
      ext; simp [Fin.exists_fin_succ, eq_comm]) ▸ p.2.2.2.2.2)
  left_inv s := Subtype.ext (by funext i; fin_cases i <;> rfl)
  right_inv _ := rfl

end Equivs

end CraneYetter.Bridge
