/-
The matrices of a labelled family of triangles and of triangle gluing data.
-/
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# Gluing data of triangles and labellings of their sides

Triangle gluing data records the edge on each side of each face; so does the labelling of the sides
of an ideal triangulation. For two such labellings that agree up to renaming faces and edges we
compare the boundary edges, the orientation matrices and the skew-adjacency matrices. The corner
`(f, n)` of gluing data, between the sides `n + 1` and `n`, is the corner `(f, n + 1)` of a
labelling.

## Main results

* `Canon.TriangleGluing.isBoundaryEdge_iff_existsUnique`
* `Canon.TriangleGluing.orientationMatrix_eq_of_labelling`
* `Canon.TriangleGluing.skewAdjacency_eq_neg_of_labelling`
-/

namespace Canon.TriangleGluing

variable {E F E' F' : Type*} (G : TriangleGluing E F) {side : F' → Fin 3 → E'}
  (eE : E ≃ E') (eF : F ≃ F')

/-- A boundary edge is the label of exactly one side. -/
theorem isBoundaryEdge_iff_existsUnique (h : ∀ f k, eE (G.side f k) = side (eF f) k) (i : E) :
    G.IsBoundaryEdge i ↔ ∃! p : F' × Fin 3, side p.1 p.2 = eE i := by
  rw [IsBoundaryEdge, incidences, Set.ncard_eq_one]
  have key : ∀ p : F × Fin 3, side (eF p.1) p.2 = eE i ↔ G.side p.1 p.2 = i := fun p => by
    rw [← h, eE.apply_eq_iff_eq]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(eF p.1, p.2), (key p).2 ((Set.ext_iff.1 hp p).2 rfl), ?_⟩
    rintro ⟨f, k⟩ hq
    have := (Set.ext_iff.1 hp (eF.symm f, k)).1 ((key _).1 (by simpa using hq))
    rw [← (Set.mem_singleton_iff.1 this)]
    simp
  · rintro ⟨⟨f, k⟩, hp, huniq⟩
    refine ⟨(eF.symm f, k), Set.ext fun q => ⟨fun hq => ?_, ?_⟩⟩
    · have := huniq (eF q.1, q.2) ((key q).2 hq)
      simp only [Prod.mk.injEq] at this
      rw [Set.mem_singleton_iff, ← this.2, ← this.1, eF.symm_apply_apply]
    · rintro rfl
      exact (key _).1 (by simpa using hp)

/-- The mutable indices are the edges that are not boundary edges. -/
theorem mem_interiorEdges_iff [Fintype E] (h : ∀ f k, eE (G.side f k) = side (eF f) k) (i : E) :
    i ∈ G.interiorEdges ↔ ¬∃! p : F' × Fin 3, side p.1 p.2 = eE i := by
  rw [← G.isBoundaryEdge_iff_existsUnique eE eF h, interiorEdges, Set.Finite.mem_toFinset]
  refine ⟨fun h2 h1 => ?_, fun h1 => (G.ncard_incidences i).resolve_left h1⟩
  rw [Set.mem_ofPred_eq, IsInteriorEdge] at h2
  rw [IsBoundaryEdge, h2] at h1
  exact absurd h1 (by norm_num)

/-- Turning anticlockwise is stepping to the glued corner. -/
theorem nextCorner_iff_cornerGlued (h : ∀ f k, eE (G.side f k) = side (eF f) k)
    (c c' : F × Fin 3) :
    G.NextCorner c c' ↔
      Surface.CornerGlued side (eF c'.1, c'.2 + 1) (eF c.1, c.2 + 1) := by
  have h3 : c.2 + 1 + 2 = c.2 := by
    rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
  simp only [NextCorner, Surface.CornerGlued, ← h, h3, eE.apply_eq_iff_eq]
  rw [and_comm]
  refine and_congr_left' (not_congr ?_)
  simp [Prod.ext_iff]

/-- The turning relation between corners. -/
theorem reflTransGen_nextCorner_iff (h : ∀ f k, eE (G.side f k) = side (eF f) k)
    (c c' : F × Fin 3) :
    Relation.ReflTransGen G.NextCorner c c' ↔
      Relation.ReflTransGen (fun p q => Surface.CornerGlued side q p)
        (eF c.1, c.2 + 1) (eF c'.1, c'.2 + 1) := by
  let e : F × Fin 3 ≃ F' × Fin 3 := eF.prodCongr (Equiv.addRight 1)
  refine ⟨fun hr => hr.lift e fun a b hab => (G.nextCorner_iff_cornerGlued eE eF h a b).1 hab,
    fun hr => ?_⟩
  have := hr.lift (p := G.NextCorner) e.symm fun a b hab => by
    refine (G.nextCorner_iff_cornerGlued eE eF h _ _).2 ?_
    simpa [e] using hab
  simpa [e, Function.onFun, Prod.map, add_assoc] using this

/-- The orientation matrix of gluing data is that of the labelling. -/
theorem orientationMatrix_eq_of_labelling [Fintype F] [Fintype F']
    (h : ∀ f k, eE (G.side f k) = side (eF f) k) (i j : E) :
    G.orientationMatrix i j = Surface.orientationMatrix side (eE i) (eE j) := by
  classical
  have key : ∀ a b : E, (G.fanCount a b : ℤ) = ∑ c : F' × Fin 3, ∑ c' : F' × Fin 3,
      if Relation.ReflTransGen (fun p q => Surface.CornerGlued side q p) c c' then
        (if side c.1 c.2 = eE a ∧ side c'.1 (c'.2 + 2) = eE b then 1 else 0) else 0 := fun a b => by
    let e : F × Fin 3 ≃ F' × Fin 3 := eF.prodCongr (Equiv.addRight 1)
    simp_rw [← e.sum_comp]
    rw [← Fintype.sum_prod_type']
    simp_rw [← ite_and]
    rw [Finset.sum_boole, fanCount, Set.ncard_eq_toFinset_card']
    congr 2
    ext ⟨c, c'⟩
    have h3 : c'.2 + 1 + 2 = c'.2 := by
      rw [add_assoc, show (1 : Fin 3) + 2 = 0 from rfl, add_zero]
    simp [e, G.reflTransGen_nextCorner_iff eE eF h, ← h, h3, Prod.map]
  rw [orientationMatrix, Surface.orientationMatrix, Matrix.of_apply, Matrix.of_apply, key, key,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  split_ifs <;> simp

/-- The skew-adjacency matrix of gluing data, which counts `-1` at an end immediately clockwise,
is the negative of that of the labelling. -/
theorem skewAdjacency_eq_neg_of_labelling [Fintype F] [Fintype F'] [DecidableEq E']
    (h : ∀ f k, eE (G.side f k) = side (eF f) k) (i j : E) :
    G.skewAdjacency i j = -Surface.skewAdjacency side (eE i) (eE j) := by
  classical
  have key : ∀ a b : E, (G.cornerCount a b : ℤ) = ∑ f : F', ∑ k : Fin 3,
      if side f k = eE b ∧ side f (k + 1) = eE a then 1 else 0 := fun a b => by
    rw [← eF.sum_comp, ← Fintype.sum_prod_type', Finset.sum_boole, cornerCount,
      Set.ncard_eq_toFinset_card']
    congr 2
    ext ⟨f, k⟩
    simp [← h, and_comm]
  rw [skewAdjacency, Surface.skewAdjacency, Matrix.of_apply, Matrix.of_apply, key, key]
  simp_rw [Finset.sum_sub_distrib, neg_sub]

end Canon.TriangleGluing
