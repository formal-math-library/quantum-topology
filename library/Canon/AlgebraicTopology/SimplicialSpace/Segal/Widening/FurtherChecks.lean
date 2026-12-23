import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

universe u

namespace SegalFurtherChecks

open CategoryTheory Limits Simplicial SSet Opposite

/-- The vertex set of a cell of the spine: `{i}` for the vertex `i`, `{i, i + 1}` for the edge
`i`; the cells are the left objects of `spineShape n`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
def spineCell (n : ℕ) : Fin (n + 1) ⊕ Fin n → Finset (Fin (n + 1)) :=
  Sum.elim (fun i => {i}) (fun i => {i.castSucc, i.succ})

/-- The face of `Δ[n]` spanned by a cell of the spine.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def spinePiece (n : ℕ) (a : Fin (n + 1) ⊕ Fin n) :
    (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face (spineCell n a)

/-- The spine `S_n ⊆ Δ[n]`, the union of its vertices and edges; its inclusion into `Δ[n]` is
`(spine n).ι`. At `n = 0` it is the face `{0}`, all of `Δ[0]`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def spine (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex :=
  ⨆ a, spinePiece n a

/-- The spine is the multicoequalizer of its cells along their pairwise intersections.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem spine_diagram (n : ℕ) : Subcomplex.MulticoequalizerDiagram (spine.{u} n)
    (spinePiece n) (fun a b => stdSimplex.face (spineCell n a ⊓ spineCell n b)) where
  iSup_eq := rfl
  eq_inf _ _ := (stdSimplex.face_inter_face _ _).symm

/-- Each cell lies in the spine.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem spinePiece_le (n : ℕ) (a : Fin (n + 1) ⊕ Fin n) : spinePiece.{u} n a ≤ spine n :=
  le_iSup (spinePiece n) a

/-- The vertex `i` of the spine.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def vertexIncl (n : ℕ) (i : Fin (n + 1)) : Δ[0] ⟶ (spine.{u} n : SSet.{u}) :=
  (stdSimplex.faceSingletonIso i).hom ≫ Subcomplex.homOfLE (spinePiece_le n (Sum.inl i))

/-- The edge `i` of the spine, from the vertex `i` to the vertex `i + 1`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def edgeIncl (n : ℕ) (i : Fin n) : Δ[1] ⟶ (spine.{u} n : SSet.{u}) :=
  (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).hom ≫
    Subcomplex.homOfLE (spinePiece_le n (Sum.inr i))

/-- The source of the edge `i` is the vertex `i`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem δ_one_edgeIncl (n : ℕ) (i : Fin n) :
    stdSimplex.δ 1 ≫ edgeIncl.{u} n i = vertexIncl n i.castSucc := by
  rw [← cancel_mono (spine n).ι]
  apply yonedaEquiv.injective
  ext j
  fin_cases j
  rfl

/-- The target of the edge `i` is the vertex `i + 1`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem δ_zero_edgeIncl (n : ℕ) (i : Fin n) :
    stdSimplex.δ 0 ≫ edgeIncl.{u} n i = vertexIncl n i.succ := by
  rw [← cancel_mono (spine n).ι]
  apply yonedaEquiv.injective
  ext j
  fin_cases j
  rfl

/-- In `Δ[n]` the vertex `i` of the spine is the vertex `i`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem vertexIncl_ι (n : ℕ) (i : Fin (n + 1)) :
    yonedaEquiv (vertexIncl.{u} n i ≫ (spine n).ι) =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  ext j
  fin_cases j
  rfl

/-- In `Δ[n]` the edge `i` of the spine is the edge `mkOfSucc i`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem edgeIncl_ι (n : ℕ) (i : Fin n) :
    yonedaEquiv (edgeIncl.{u} n i ≫ (spine n).ι) =
      stdSimplex.objEquiv.symm (SimplexCategory.mkOfSucc i) := by
  ext j
  fin_cases j <;> rfl

/-- Two distinct cells of the spine share at most one vertex.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem cell_inter_subsingleton (n : ℕ) (a b : Fin (n + 1) ⊕ Fin n) (h : a ≠ b)
    (p q : Fin (n + 1)) (hp : p ∈ spineCell n a ⊓ spineCell n b)
    (hq : q ∈ spineCell n a ⊓ spineCell n b) : p = q := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [spineCell, Sum.elim_inl, Sum.elim_inr, Finset.inf_eq_inter, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at h hp hq ⊢ <;>
    omega

section Corep

variable (Z : SSet.{u}) (n : ℕ)

/-- The restriction of a map out of the spine to its vertices and edges, a point of the
Segal target.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def restrict (φ : (spine.{u} n : SSet.{u}) ⟶ Z) :
    SimplicialObject.segalTarget Z n :=
  (Concrete.multiequalizerEquiv (SimplicialObject.spineIndex Z n)).symm
    ⟨fun a => match a with
      | Sum.inl i => yonedaEquiv (vertexIncl n i ≫ φ)
      | Sum.inr i => yonedaEquiv (edgeIncl n i ≫ φ), by
      rintro (i | i)
      · change Z.δ 1 (yonedaEquiv (edgeIncl n i ≫ φ)) =
          yonedaEquiv (vertexIncl n i.castSucc ≫ φ)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_edgeIncl]
      · change Z.δ 0 (yonedaEquiv (edgeIncl n i ≫ φ)) =
          yonedaEquiv (vertexIncl n i.succ ≫ φ)
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_edgeIncl]⟩

/-- The map on each cell of the spine given by a family of vertices and edges of `Z`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def cellHom (x : ∀ a, (SimplicialObject.spineIndex Z n).left a) :
    ∀ a, (spinePiece.{u} n a : SSet.{u}) ⟶ Z := fun a => match a with
  | Sum.inl i => (stdSimplex.faceSingletonIso i).inv ≫ yonedaEquiv.symm (x (Sum.inl i))
  | Sum.inr i => (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv ≫
      yonedaEquiv.symm (x (Sum.inr i))

/-- On a simplex of a cell that is constant at the vertex `v`, the cell's map takes the
degenerate value of the vertex `v`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem cellHom_const (x : ∀ a, (SimplicialObject.spineIndex Z n).left a)
    (hx : ∀ r, (SimplicialObject.spineIndex Z n).fst r (x _) =
      (SimplicialObject.spineIndex Z n).snd r (x _))
    (a : Fin (n + 1) ⊕ Fin n) (k : ℕ) (y : (spinePiece.{u} n a : SSet.{u}) _⦋k⦌)
    (v : Fin (n + 1)) (hy : ∀ j, y.1 j = v) :
    (cellHom Z n x a).app _ y = Z.map (default : ⦋k⦌ ⟶ ⦋0⦌).op (x (Sum.inl v)) := by
  have hv := (stdSimplex.mem_face_iff _ y.1).1 y.2 0
  rw [hy] at hv
  rcases a with i | i
  · simp only [spineCell, Sum.elim_inl, Finset.mem_singleton] at hv
    subst hv
    have e : (stdSimplex.faceSingletonIso v).inv.app _ y = stdSimplex.objEquiv.symm default :=
      stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    change (yonedaEquiv.symm (x (Sum.inl v))).app _
      ((stdSimplex.faceSingletonIso v).inv.app _ y) = _
    rw [e]
    rfl
  · simp only [spineCell, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton] at hv
    change (yonedaEquiv.symm (x (Sum.inr i))).app _
      ((stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv.app _ y) = _
    rcases hv with rfl | rfl
    · have e : (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv.app _ y =
          stdSimplex.objEquiv.symm (default ≫ SimplexCategory.δ 1) := by
        ext j : 1
        change (Fin.orderIsoPair i.castSucc i.succ i.castSucc_lt_succ).symm ⟨y.1 j, _⟩ =
          (0 : Fin 2)
        rw [OrderIso.symm_apply_eq]
        exact Subtype.ext (hy j)
      have h1 := hx (Sum.inl i)
      change Z.δ 1 (x (Sum.inr i)) = x (Sum.inl i.castSucc) at h1
      rw [e]
      change Z.map (default ≫ SimplexCategory.δ 1).op (x (Sum.inr i)) = _
      rw [op_comp, Z.map_comp]
      change Z.map (default : ⦋k⦌ ⟶ ⦋0⦌).op (Z.δ 1 (x (Sum.inr i))) = _
      rw [h1]
    · have e : (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv.app _ y =
          stdSimplex.objEquiv.symm (default ≫ SimplexCategory.δ 0) := by
        ext j : 1
        change (Fin.orderIsoPair i.castSucc i.succ i.castSucc_lt_succ).symm ⟨y.1 j, _⟩ =
          (1 : Fin 2)
        rw [OrderIso.symm_apply_eq]
        exact Subtype.ext (hy j)
      have h1 := hx (Sum.inr i)
      change Z.δ 0 (x (Sum.inr i)) = x (Sum.inl i.succ) at h1
      rw [e]
      change Z.map (default ≫ SimplexCategory.δ 0).op (x (Sum.inr i)) = _
      rw [op_comp, Z.map_comp]
      change Z.map (default : ⦋k⦌ ⟶ ⦋0⦌).op (Z.δ 0 (x (Sum.inr i))) = _
      rw [h1]

/-- The vertices and edges of a point of the Segal target.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def pts (s : SimplicialObject.segalTarget Z n) :
    ∀ a, (SimplicialObject.spineIndex Z n).left a :=
  fun a => (Concrete.multiequalizerEquiv (SimplicialObject.spineIndex Z n) s).1 a

/-- The vertices and edges of a point of the Segal target match up.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem pts_cond (s : SimplicialObject.segalTarget Z n) :
    ∀ r, (SimplicialObject.spineIndex Z n).fst r (pts Z n s _) =
      (SimplicialObject.spineIndex Z n).snd r (pts Z n s _) :=
  (Concrete.multiequalizerEquiv (SimplicialObject.spineIndex Z n) s).2

/-- The map out of the spine glued from a point of the Segal target.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def extend (s : SimplicialObject.segalTarget Z n) :
    (spine.{u} n : SSet.{u}) ⟶ Z :=
  Multicofork.IsColimit.desc (spine_diagram.{u} n).isColimit
    (cellHom Z n (pts Z n s)) (by
      rintro ⟨a, b⟩
      by_cases hab : a = b
      · subst hab
        rfl
      · ext ⟨k⟩ y
        induction k using SimplexCategory.rec with | _ k
        have hy : ∀ j, y.1 j = y.1 0 := fun j =>
          cell_inter_subsingleton n a b hab _ _
            ((stdSimplex.mem_face_iff _ y.1).1 y.2 j) ((stdSimplex.mem_face_iff _ y.1).1 y.2 0)
        exact (cellHom_const Z n _ (pts_cond Z n s) a k
            ⟨y.1, ((stdSimplex.face_le_face_iff _ _).2 inf_le_left) _ y.2⟩ _ hy).trans
          (cellHom_const Z n _ (pts_cond Z n s) b k
            ⟨y.1, ((stdSimplex.face_le_face_iff _ _).2 inf_le_right) _ y.2⟩ _ hy).symm)

/-- On each cell, the glued map is the cell's map.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem homOfLE_extend (s : SimplicialObject.segalTarget Z n) (a : Fin (n + 1) ⊕ Fin n) :
    Subcomplex.homOfLE (spinePiece_le n a) ≫ extend Z n s = cellHom Z n (pts Z n s) a :=
  Multicofork.IsColimit.fac (spine_diagram.{u} n).isColimit _ _ a

/-- The vertex `i` of the restriction of `φ` is `φ` at the vertex `i`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem pts_restrict_inl (φ : (spine.{u} n : SSet.{u}) ⟶ Z) (i : Fin (n + 1)) :
    pts Z n (restrict Z n φ) (Sum.inl i) = yonedaEquiv (vertexIncl n i ≫ φ) := by
  simp only [pts, restrict, Equiv.apply_symm_apply]
  rfl

/-- The edge `i` of the restriction of `φ` is `φ` on the edge `i`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem pts_restrict_inr (φ : (spine.{u} n : SSet.{u}) ⟶ Z) (i : Fin n) :
    pts Z n (restrict Z n φ) (Sum.inr i) = yonedaEquiv (edgeIncl n i ≫ φ) := by
  simp only [pts, restrict, Equiv.apply_symm_apply]
  rfl

/-- A point of the Segal target is determined by its vertices and edges.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem restrict_ext (s t : SimplicialObject.segalTarget Z n)
    (h : ∀ a, pts Z n s a = pts Z n t a) : s = t :=
  (Concrete.multiequalizerEquiv (SimplicialObject.spineIndex Z n)).injective
    (Subtype.ext (funext h))

/-- The corepresentation of the Segal target: for a simplicial set `Z`, maps `S_n ⟶ Z` out of
the spine `S_n ⊆ Δ[n]` are the points of `segalTarget Z n`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
noncomputable def spineHomEquiv :
    ((spine.{u} n : SSet.{u}) ⟶ Z) ≃ SimplicialObject.segalTarget Z n where
  toFun := restrict Z n
  invFun := extend Z n
  left_inv φ := by
    apply Multicofork.IsColimit.hom_ext (spine_diagram.{u} n).isColimit
    intro a
    refine (homOfLE_extend Z n (restrict Z n φ) a).trans ?_
    rcases a with i | i
    · change (stdSimplex.faceSingletonIso i).inv ≫
        yonedaEquiv.symm (pts Z n (restrict Z n φ) (Sum.inl i)) =
          Subcomplex.homOfLE (spinePiece_le n (Sum.inl i)) ≫ φ
      rw [pts_restrict_inl, Equiv.symm_apply_apply, vertexIncl, Category.assoc,
        Iso.inv_hom_id_assoc]
      rfl
    · change (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv ≫
        yonedaEquiv.symm (pts Z n (restrict Z n φ) (Sum.inr i)) =
          Subcomplex.homOfLE (spinePiece_le n (Sum.inr i)) ≫ φ
      rw [pts_restrict_inr, Equiv.symm_apply_apply, edgeIncl, Category.assoc,
        Iso.inv_hom_id_assoc]
      rfl
  right_inv s := by
    refine restrict_ext Z n _ _ (fun a => ?_)
    rcases a with i | i
    · rw [pts_restrict_inl, vertexIncl, Category.assoc]
      refine (congrArg (fun f => yonedaEquiv ((stdSimplex.faceSingletonIso i).hom ≫ f))
        (homOfLE_extend Z n s (Sum.inl i))).trans ?_
      change yonedaEquiv ((stdSimplex.faceSingletonIso i).hom ≫
        (stdSimplex.faceSingletonIso i).inv ≫ yonedaEquiv.symm (pts Z n s (Sum.inl i))) = _
      rw [Iso.hom_inv_id_assoc]
      exact yonedaEquiv.apply_symm_apply _
    · rw [pts_restrict_inr, edgeIncl, Category.assoc]
      refine (congrArg (fun f => yonedaEquiv
        ((stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).hom ≫ f))
        (homOfLE_extend Z n s (Sum.inr i))).trans ?_
      change yonedaEquiv ((stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).hom ≫
        (stdSimplex.facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv ≫
          yonedaEquiv.symm (pts Z n s (Sum.inr i))) = _
      rw [Iso.hom_inv_id_assoc]
      exact yonedaEquiv.apply_symm_apply _

/-- The vertex components of the Segal map.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem segalMap_ι_inl (i : Fin (n + 1)) :
    SimplicialObject.segalMap Z n ≫
        Multiequalizer.ι (SimplicialObject.spineIndex Z n) (Sum.inl i) =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- The edge components of the Segal map.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem segalMap_ι_inr (i : Fin n) :
    SimplicialObject.segalMap Z n ≫
        Multiequalizer.ι (SimplicialObject.spineIndex Z n) (Sum.inr i) =
      Z.map (SimplexCategory.mkOfSucc i).op := by
  unfold SimplicialObject.segalMap
  exact Multiequalizer.lift_ι _ _ _ _ _

/-- The corepresentation is compatible with the Segal map: restricting the `n`-simplex `z`,
seen as a map `Δ[n] ⟶ Z`, along `S_n ⊆ Δ[n]` gives `segalMap Z n z`.
See more: Schommer-Pries, Invertible topological field theories, §5.1.1, unnumbered.
Catalogue: qt-con-segal-map. -/
theorem spineHomEquiv_ι_comp (z : Z _⦋n⦌) :
    spineHomEquiv Z n ((spine n).ι ≫ yonedaEquiv.symm z) = SimplicialObject.segalMap Z n z := by
  refine restrict_ext Z n _ _ (fun a => ?_)
  rcases a with i | i
  · change pts Z n (restrict Z n _) (Sum.inl i) =
      Multiequalizer.ι (SimplicialObject.spineIndex Z n) (Sum.inl i)
        (SimplicialObject.segalMap Z n z)
    rw [pts_restrict_inl, ← Category.assoc, SSet.yonedaEquiv_comp, vertexIncl_ι]
    exact (ConcreteCategory.congr_hom (segalMap_ι_inl Z n i) z).symm
  · change pts Z n (restrict Z n _) (Sum.inr i) =
      Multiequalizer.ι (SimplicialObject.spineIndex Z n) (Sum.inr i)
        (SimplicialObject.segalMap Z n z)
    rw [pts_restrict_inr, ← Category.assoc, SSet.yonedaEquiv_comp, edgeIncl_ι]
    exact (ConcreteCategory.congr_hom (segalMap_ι_inr Z n i) z).symm

end Corep

end SegalFurtherChecks
