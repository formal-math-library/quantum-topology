/-
The boundaries of the lifted cells and of the simplices of the triangulated three-torus.
-/
import Canon.Lemmas.EulerStructure.TorusKuhnFamily
import Canon.Lemmas.Manifold.TorusThirdLattice
import Canon.Lemmas.Triangulation.TorusKuhnCellFaces
import Canon.Lemmas.Triangulation.TorusKuhnExpansion

/-!
# The boundaries of the lifted cells

The faces of the simplex of a lifted cell are the simplices of the cells in its boundary, and the
position of the omitted vertex in the order of the torus gives the sign.  A lifted cell, with its
points in this order, is an affine simplex with vertices in a third of the lattice.

## Main results

* `TorusKuhn.LiftedCell.d_cellVector_of_face`: the differential of a cell from those of the
  simplices.
* `TorusKuhn.LiftedCell.liftMap_stdFace`: a face of a lifted cell is a translate of a lifted cell.
* `TorusKuhn.LiftedCell.toSingular_eq_thirdSimplex`: the simplices as affine simplices.
-/

open AbstractSimplicialComplex AlgebraicTopology Manifold.FlatTorus

namespace TorusKuhn.LiftedCell

/-- The period of the face of a lifted cell opposite to a vertex. -/
def facePeriod (c : List ℕ) (k : Fin (3 ^ 3)) : ℕ := shift (c.erase (pointOver c k))

/-- The lifted cell on the face of a lifted cell opposite to a vertex. -/
def faceCell (c : List ℕ) (k : Fin (3 ^ 3)) : List ℕ :=
  (c.erase (pointOver c k)).map (· + 3 * facePeriod c k)

set_option maxRecDepth 100000 in
/-- The faces of a lifted cell are those opposite to its vertices. -/
theorem boundaryTerms_eq_map : ∀ n < 3, ∀ c ∈ cells (n + 1),
    boundaryTerms c = (c.map fun v => Fin.ofNat (3 ^ 3) (vertexCode v)).map fun k =>
      ((faceCell c k, facePeriod c k), (-1) ^ ((vertices c).filter (· < k)).card) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The points of a lifted cell lie over different vertices, and the face opposite to a vertex
over the other vertices. -/
theorem vertices_faceCell : ∀ n < 3, ∀ c ∈ cells (n + 1),
    (c.map fun v => Fin.ofNat (3 ^ 3) (vertexCode v)).Nodup ∧
      ∀ k ∈ vertices c, vertices (faceCell c k) = (vertices c).erase k := by
  decide +kernel

/-- The lifted cell of the simplex of a lifted cell. -/
theorem cellOf_cellSimplex {n : ℕ} (i : Fin (cells n).length) :
    cellOf (cellSimplex n i) = (cells n)[i] := by
  simp only [cellOf, Equiv.symm_apply_apply]

/-- A lifted cell over the vertices of a simplex is the lifted cell of the simplex. -/
theorem cellOf_eq {n : ℕ} {q : (triangulation 3).Simplex n} {c : List ℕ} (hc : c ∈ cells n)
    (h : q.1 = vertices c) : cellOf q = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [← show cellSimplex n ⟨i, hi⟩ = q from Subtype.ext ((cellSimplex_val n _).trans h.symm),
    cellOf_cellSimplex]
  rfl

/-- Every lifted cell is that of a simplex. -/
theorem exists_cellOf_eq {n : ℕ} {c : List ℕ} (hc : c ∈ cells n) :
    ∃ q : (triangulation 3).Simplex n, cellOf q = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨cellSimplex n ⟨i, hi⟩, cellOf_cellSimplex _⟩

/-- The number of vertices of a simplex below one of them. -/
theorem card_filter_lt_torusVertex {n : ℕ} (q : (triangulation 3).Simplex n) (i : Fin (n + 1)) :
    ((vertices (cellOf q)).filter (· < torusVertex q i)).card = i := by
  rw [vertices_cellOf, Finset.filter_map, Finset.card_map]
  exact (congrArg Finset.card (Finset.ext fun j => by simp)).trans (Fin.card_Iio i)

/-- The face opposite to a vertex of the simplex of a lifted cell is a term of its boundary. -/
theorem mem_boundaryTerms_face {n : ℕ} (q : (triangulation 3).Simplex (n + 1)) (i : Fin (n + 2)) :
    ((faceCell (cellOf q) (torusVertex q i), facePeriod (cellOf q) (torusVertex q i)),
      (-1 : ℤ) ^ (i : ℕ)) ∈ boundaryTerms (cellOf q) := by
  have hi : torusVertex q i ∈ vertices (cellOf q) := by simp [vertices_cellOf]
  rw [boundaryTerms_eq_map n (by have := lt_four_of_simplex q; omega) _ (cellOf_spec q).1]
  exact List.mem_map.2 ⟨_, List.mem_toFinset.1 hi, by rw [card_filter_lt_torusVertex]⟩

/-- The lifted cell of a face. -/
theorem cellOf_face {n : ℕ} (q : (triangulation 3).Simplex (n + 1)) (i : Fin (n + 2)) :
    cellOf (q.face i) = faceCell (cellOf q) (torusVertex q i) := by
  obtain ⟨hc, hq⟩ := cellOf_spec q
  have hn : n < 3 := by
    have := lt_four_of_simplex q
    omega
  refine cellOf_eq (boundaryTerms_mem_cells n hn _ hc _ (mem_boundaryTerms_face q i)) ?_
  refine (?_ : (q.face i).1 = (vertices (cellOf q)).erase (torusVertex q i)).trans
    ((vertices_faceCell n hn _ hc).2 _ (by simp [vertices_cellOf])).symm
  exact congrArg (fun s : Finset (Fin (3 ^ 3)) => s.erase (torusVertex q i)) hq

/-- **The boundary of a lifted cell is the sum over the faces of its simplex.** -/
theorem sum_boundaryTerms {n : ℕ} (q : (triangulation 3).Simplex (n + 1)) {M : Type*}
    [AddCommGroup M] (f : List ℕ × ℕ → M) :
    ((boundaryTerms (cellOf q)).map fun t => t.2 • f t.1).sum = ∑ i : Fin (n + 2),
      (-1 : ℤ) ^ (i : ℕ) • f (cellOf (q.face i), facePeriod (cellOf q) (torusVertex q i)) := by
  have hn : n < 3 := by
    have := lt_four_of_simplex q
    omega
  rw [boundaryTerms_eq_map n hn _ (cellOf_spec q).1, List.map_map,
    ← List.sum_toFinset _ (vertices_faceCell n hn _ (cellOf_spec q).1).1]
  show ∑ k ∈ vertices (cellOf q), _ = _
  rw [vertices_cellOf, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (-1 : ℤ) ^ ((Finset.univ.map (torusVertex q).toEmbedding).filter
    (· < torusVertex q i)).card •
      f (faceCell (cellOf q) (torusVertex q i), facePeriod (cellOf q) (torusVertex q i)) = _
  rw [← vertices_cellOf, card_filter_lt_torusVertex, cellOf_face]

section Differential

open CategoryTheory

universe u

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{u} F) ℕ}
  (b : ∀ n, Module.Basis (Fin (cells n).length) F (C.X n))

/-- The basis vector of the cell of a simplex. -/
theorem cellVector_cellOf {n : ℕ} (q : (triangulation 3).Simplex n) :
    cellVector b n (cellOf q) = b n ((cellSimplex n).symm q) :=
  cellVector_getElem b n (nodup_cells n (lt_four_of_simplex q)) _

/-- **The differential of a lifted cell** is its boundary if that of a simplex is the alternating
sum of its faces, weighted by the periods. -/
theorem d_cellVector_of_face (u : ℕ → F)
    (hd : ∀ n (q : (triangulation 3).Simplex (n + 1)),
      (C.d (n + 1) n).hom (b (n + 1) ((cellSimplex (n + 1)).symm q)) = ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) •
          (u (facePeriod (cellOf q) (torusVertex q i)) • b n ((cellSimplex n).symm (q.face i)))) :
    ∀ n < 3, ∀ c ∈ cells (n + 1), (C.d (n + 1) n).hom (cellVector b (n + 1) c) =
      termsVector b u n (boundaryTerms c) := by
  intro n _ c hc
  obtain ⟨q, rfl⟩ := exists_cellOf_eq hc
  rw [cellVector_cellOf, hd]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_boundaryTerms q fun k => u k.2 • cellVector b n k.1).symm
  simp only [cellVector_cellOf]

end Differential

/-- **A face of a lifted cell** is the translate of the lifted cell of the face. -/
theorem liftMap_stdFace {n : ℕ} (q : (triangulation 3).Simplex (n + 1)) (i : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    liftMap (cellOf q) q (stdFace i x) = liftMap (cellOf (q.face i)) (q.face i) x -
      period (facePeriod (cellOf q) (torusVertex q i)) := by
  have hn : n < 3 := by
    have := lt_four_of_simplex q
    omega
  have hy : torusCoord q (stdFace i x) = torusCoord (q.face i) x := by
    show (stdSimplex.map (torusVertex q) (stdSimplex.map i.succAbove x) : Fin (3 ^ 3) → ℝ) = _
    rw [stdSimplex.map_comp_apply]
    exact congrArg (fun f => (stdSimplex.map f x : Fin (3 ^ 3) → ℝ))
      (funext fun j => (q.face_vertex i j).symm)
  show liftPoint (cellOf q) (torusCoord q (stdFace i x)) = _
  rw [hy, eq_sub_iff_add_eq, cellOf_face]
  exact (liftPoint_face hn (cellOf_spec q).1 (mem_boundaryTerms_face q i)
    (fun k hk => torusCoord_eq_zero _ x (cellOf_face q i ▸ hk))
    (stdSimplex.map (torusVertex (q.face i)) x).2.2).symm

/-- Three times the coordinates of the points of a lifted cell, in the order of the torus. -/
def corners (c : List ℕ) {n : ℕ} (i : Fin (n + 1)) (j : Fin 3) : ℤ :=
  coord (pointOver c (((List.finRange (3 ^ 3)).filter (· ∈ vertices c)).getD i 0))
    (4 ^ (j : ℕ))

/-- **The simplices as affine simplices** with vertices in a third of the lattice. -/
theorem toSingular_eq_thirdSimplex {n : ℕ} (q : (triangulation 3).Simplex n) :
    q.toSingular = thirdSimplex (corners (cellOf q)) := by
  set L := (List.finRange (3 ^ 3)).filter (· ∈ vertices (cellOf q)) with hL
  have hLs : L.toFinset = vertices (cellOf q) := by
    ext k
    simp [hL]
  have hord : ∀ i : Fin (n + 1), L.getD i 0 = torusVertex q i := by
    have hlt : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    have hcard : (vertices (cellOf q)).card = n + 1 := by simp [vertices_cellOf]
    have hlen : L.length = n + 1 := by
      rw [← List.toFinset_card_of_nodup hlt.nodup, hLs, hcard]
    have h1 : (fun i : Fin (n + 1) => L.getD i 0) = (vertices (cellOf q)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun i => by
        rw [← hLs, List.mem_toFinset, List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _) fun i j hij => by
        show L.getD i 0 < L.getD j 0
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact List.pairwise_iff_getElem.1 hlt _ _ _ _ hij
    have h2 : ⇑(torusVertex q) = (vertices (cellOf q)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun i => by simp [vertices_cellOf])
        (torusVertex q).strictMono
    exact fun i => (congrFun h1 i).trans (congrFun h2 i).symm
  ext x
  rw [← proj_liftMap q x]
  show proj (liftPoint (cellOf q) (torusCoord q x)) =
    proj (SingularSimplex.affine (fun i => thirdPoint (corners (cellOf q) i)) x)
  congr 1
  ext j
  rw [liftPoint_apply, affine_apply_coord, Finset.sum_div, vertices_cellOf, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  show torusCoord q x (torusVertex q i) *
    (coord (pointOver (cellOf q) (torusVertex q i)) (4 ^ (j : ℕ)) : ℝ) / 3 = _
  rw [torusCoord_apply, mul_div_assoc, show thirdPoint (corners (cellOf q) i) j =
    ((corners (cellOf q) i j : ℤ) : ℝ) / 3 from rfl]
  simp only [corners, ← hL, hord i, Int.cast_natCast]

end TorusKuhn.LiftedCell
