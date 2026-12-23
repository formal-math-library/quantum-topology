import Canon.Jacobi.Connected

/-!
# Insertion of an element of the space of diagrams with three legs at a trivalent vertex

The insertion of a diagram with three legs at a vertex of a fixed diagram respects renaming, AS
and IHX in the inserted diagram, and so extends to a linear map on the space of diagrams with
three legs.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable (R : Type*) [CommRing R] {V W W' L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V]

open Classical in
/-- The class of the diagram obtained by inserting `E` at the vertex `v` of `D`, or zero when an
edge of `E` joins two of its legs. -/
def insertCls (D : Diagram V L) (v : V) [Fintype W] (E : Diagram W (Fin 3)) : Space R L :=
  if hE : E.LegsOnVertices then (D.replaceVertex v E hE).cls R else 0

variable {R}

theorem insertCls_of_legsOnVertices (D : Diagram V L) (v : V) [Fintype W]
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices) :
    insertCls R D v E = (D.replaceVertex v E hE).cls R := by
  rw [insertCls, dif_pos hE]

theorem insertCls_of_not_legsOnVertices (D : Diagram V L) (v : V) [Fintype W]
    {E : Diagram W (Fin 3)} (hE : ¬ E.LegsOnVertices) : insertCls R D v E = 0 := by
  rw [insertCls, dif_neg hE]

theorem insertCls_map (D : Diagram V L) (v : V) [Fintype W] [Fintype W']
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices) (g : W × Fin 3 ≃ W' × Fin 3) :
    insertCls R D v (E.map (Equiv.sumCongr g (Equiv.refl (Fin 3)))) =
      ((D.replaceVertex v E hE).map (partEquiv _ L g)).cls R := by
  rw [insertCls_of_legsOnVertices D v (hE.map g), replaceVertex_map]

theorem insertCls_relabel (D : Diagram V L) (v : V) [Fintype W] [Fintype W']
    (E : Diagram W (Fin 3)) (f : W ≃ W') : insertCls R D v (E.relabel f) = insertCls R D v E := by
  have hrel : E.relabel f =
      E.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) (Equiv.refl (Fin 3))) := rfl
  by_cases hE : E.LegsOnVertices
  · rw [hrel, insertCls_map D v hE, partEquiv_prodCongr, insertCls_of_legsOnVertices D v hE]
    exact cls_relabel _ _
  · rw [insertCls_of_not_legsOnVertices D v hE, insertCls_of_not_legsOnVertices]
    rw [hrel, legsOnVertices_map_iff]
    exact hE

open Classical in
theorem insertCls_conj_swap (D : Diagram V L) (v : V) [Fintype W] [DecidableEq W]
    (E : Diagram W (Fin 3)) (a b : W × Fin 3) :
    insertCls R D v (E.conj (Equiv.swap (Sum.inl a) (Sum.inl b))) =
      if hE : E.LegsOnVertices then
        ((D.replaceVertex v E hE).conj
          (Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2)))).cls R
      else 0 := by
  have hswap : Equiv.swap (Sum.inl a : HalfEdge W (Fin 3)) (Sum.inl b) =
      Equiv.sumCongr (Equiv.swap a b) (Equiv.refl (Fin 3)) :=
    (Equiv.Perm.sumCongr_swap_refl a b).symm
  by_cases hE : E.LegsOnVertices
  · rw [dif_pos hE, conj, hswap, insertCls_map D v hE, partEquiv_swap]
  · rw [dif_neg hE, insertCls_of_not_legsOnVertices]
    rw [conj, hswap, legsOnVertices_map_iff]
    exact hE

theorem insertCls_swap_slots (D : Diagram V L) (v : V) [Fintype W] [DecidableEq W]
    (E : Diagram W (Fin 3)) (w : W) {i j : Fin 3} (hij : i ≠ j) :
    insertCls R D v (E.conj (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)))) =
      - insertCls R D v E := by
  rw [insertCls_conj_swap]
  by_cases hE : E.LegsOnVertices
  · rw [dif_pos hE, insertCls_of_legsOnVertices D v hE]
    exact cls_swap_slots _ _ hij
  · rw [dif_neg hE, insertCls_of_not_legsOnVertices D v hE, neg_zero]

theorem insertCls_ihx (D : Diagram V L) (v : V) [Fintype W] [DecidableEq W]
    (E : Diagram W (Fin 3)) {w w' : W} (hww : w ≠ w')
    (h : E.pair (Sum.inl (w, 0)) = Sum.inl (w', 0)) :
    insertCls R D v E =
      insertCls R D v (E.conj (Equiv.swap (Sum.inl (w, 2)) (Sum.inl (w', 1)))) +
        insertCls R D v (E.conj (Equiv.swap (Sum.inl (w, 2)) (Sum.inl (w', 2)))) := by
  rw [insertCls_conj_swap, insertCls_conj_swap]
  by_cases hE : E.LegsOnVertices
  · rw [dif_pos hE, dif_pos hE, insertCls_of_legsOnVertices D v hE]
    refine cls_ihx _ (fun h' => hww (Sum.inl_injective h')) ?_
    rw [replaceVertex_pair]
    exact replaceVertexFun_of_vertex D v E h
  · rw [dif_neg hE, dif_neg hE, insertCls_of_not_legsOnVertices D v hE, add_zero]

variable (R)

/-- Insertion at the trivalent vertex `v` of the diagram `D`, as a linear map on the space of
diagrams with three legs: the class of a diagram `E` goes to the class of `D` with `v` replaced
by `E`, the leg `l` of `E` taking the place of the half-edge `(v, l)`.

See more: ohtsuki-problems-invariants p.148 ; cdm-vassiliev-book p.223
Convention: the leg `l` of the inserted diagram takes the place of the half-edge `(v,l)`, for every class with three legs; for the antisymmetric classes of the sources only the cyclic order at `v` matters. A class with an edge joining two of the three legs goes to zero; no connected diagram has such an edge. -/
def insertAt (D : Diagram V L) (v : V) : Space R (Fin 3) →ₗ[R] Space R L :=
  Space.lift (fun _ E => insertCls R D v E)
    (fun _ E f => insertCls_relabel D v E f)
    (fun _ E w _ _ hij => insertCls_swap_slots D v E w hij)
    (fun _ E _ _ hww h => insertCls_ihx D v E hww h)

variable {R}

@[simp]
theorem insertAt_of (D : Diagram V L) (v : V) (n : ℕ) (E : Diagram (Fin n) (Fin 3)) :
    insertAt R D v (Space.of R n E) = insertCls R D v E :=
  Space.lift_of _ _ _ _ n E

theorem insertAt_cls (D : Diagram V L) (v : V) [Fintype W] (E : Diagram W (Fin 3)) :
    insertAt R D v (E.cls R) = insertCls R D v E := by
  rw [cls, insertAt_of, insertCls_relabel]

end Diagram

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L]

open Classical in
/-- The element obtained from a diagram `D` on a standard vertex set by inserting `u` at one of
its trivalent vertices, the first one, when `D` is connected; zero when `D` is not connected or
has no trivalent vertex. -/
def vertexInsert (u : Space R (Fin 3)) : ∀ n : ℕ, Diagram (Fin n) L → Space R L
  | 0, _ => 0
  | _ + 1, D => if D.Connected then D.insertAt R 0 u else 0

variable {R}

theorem vertexInsert_add (u u' : Space R (Fin 3)) (n : ℕ) (D : Diagram (Fin n) L) :
    vertexInsert R (u + u') n D = vertexInsert R u n D + vertexInsert R u' n D := by
  cases n with
  | zero => exact (add_zero _).symm
  | succ m =>
    rw [vertexInsert, vertexInsert, vertexInsert]
    split_ifs
    · exact map_add _ _ _
    · exact (add_zero _).symm

theorem vertexInsert_smul (c : R) (u : Space R (Fin 3)) (n : ℕ) (D : Diagram (Fin n) L) :
    vertexInsert R (c • u) n D = c • vertexInsert R u n D := by
  cases n with
  | zero => exact (smul_zero _).symm
  | succ m =>
    rw [vertexInsert, vertexInsert]
    split_ifs
    · exact map_smul _ _ _
    · exact (smul_zero _).symm

end Jacobi
