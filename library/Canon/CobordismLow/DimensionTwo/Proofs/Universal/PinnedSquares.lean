import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty

/-!
# The cells of pinned squares

A square of a marked space is a cell between its rows.  Squares in one component give cells which
differ by invertible cells at the two ends, and a square of triangles shows the long cell as the
horizontal composite of the short ones.  In the pinned space a simplex of squares is a simplex of
squares with simplices of pins of its columns, so paths of squares and of columns lift together.

## Main results

* `HigherCat.HoPoint.exists_iso_comp_edgeHom`: points in one component give conjugate morphisms.
* `CobordismLow.DimensionTwo.DualPart.exists_bracket_horCell_of_triangles`
* `CobordismLow.DimensionTwo.DualPart.exists_pinned_columns`, `pinned_columns_ext`
* `CobordismLow.DimensionTwo.DualPart.nonempty_iso_id_of_π₀_mk_eq_σ`,
  `exists_inverse_of_π₀_mk_eq_σ`: edges over degenerate ones.
* `CobordismLow.DimensionTwo.DualPart.isIso_edgeHom_of_π₀_mk_eq_σ`: squares over idle ones.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge SSet.modelCategoryQuillen

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- Points of the space of arrows in one component give morphisms conjugate by isomorphisms. -/
theorem exists_iso_comp_edgeHom {k k' : (Z _⦋1⦌) _⦋0⦌} (h : SSet.π₀.mk k = SSet.π₀.mk k')
    {p q p' q' : HoPoint hZ} (hp : edgeSource Z k = p.point) (hq : edgeTarget Z k = q.point)
    (hp' : edgeSource Z k' = p'.point) (hq' : edgeTarget Z k' = q'.point) :
    ∃ (a : p ≅ p') (b : q ≅ q'), edgeHom k hp hq ≫ b.hom = a.hom ≫ edgeHom k' hp' hq' := by
  have := hZ.1 1
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋1⦌)) := isSegalSpace_const _
  obtain ⟨t⟩ := nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨k⟩) (q := ⟨k'⟩) h
  let f := Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let g := Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let F := map (hZ := hK) (hZ' := hZ) (constSpaceMap f ≫ constMap Z)
  let G := map (hZ := hK) (hZ' := hZ) (constSpaceMap g ≫ constMap Z)
  have hF : ∀ z : (Z _⦋1⦌) _⦋0⦌, edgeSource Z z = (F.obj ⟨z⟩).point := fun z ↦
    (constMap_app_zero_apply Z _).symm
  have hG : ∀ z : (Z _⦋1⦌) _⦋0⦌, edgeTarget Z z = (G.obj ⟨z⟩).point := fun z ↦
    (constMap_app_zero_apply Z _).symm
  have hmain := comp_map_comm_of_edgeMap (𝟙 _) f g (Category.id_comp _) (Category.id_comp _) t.hom
    (edgeHom k (hF k) (hG k)) (arrow_edgeHom _ _ _)
    (edgeHom k' (hF k') (hG k')) (arrow_edgeHom _ _ _)
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨p'⟩ := p'
  obtain ⟨q'⟩ := q'
  obtain rfl : p = (F.obj ⟨k⟩).point := hp.symm.trans (hF k)
  obtain rfl : q = (G.obj ⟨k⟩).point := hq.symm.trans (hG k)
  obtain rfl : p' = (F.obj ⟨k'⟩).point := hp'.symm.trans (hF k')
  obtain rfl : q' = (G.obj ⟨k'⟩).point := hq'.symm.trans (hG k')
  exact ⟨F.mapIso t, G.mapIso t, hmain⟩

end HigherCat.HoPoint

namespace CobordismLow.DimensionTwo.DualPart

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- The image of a square under an operator of the first direction. -/
abbrev squareImage {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (K : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) :
    ((W _⦋c⦌) _⦋1⦌) _⦋0⦌ :=
  ((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) K

/-- The rows of the image of a square are the images of its rows. -/
theorem edgeSource_squareImage {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (K : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) :
    edgeSource (W _⦋c⦌) (squareImage θ K) = levelMap θ (edgeSource (W _⦋a⦌) K) ∧
      edgeTarget (W _⦋c⦌) (squareImage θ K) = levelMap θ (edgeTarget (W _⦋a⦌) K) :=
  ⟨edgeSource_map (W.map θ.op) K, edgeTarget_map (W.map θ.op) K⟩

/-- A face of the cell of a square is the cell of the image. -/
theorem face_edgeHom {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (K : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌)
    {x y : levelPoint W a} {x' y' : levelPoint W c} (hx : edgeSource (W _⦋a⦌) K = x)
    (hy : edgeTarget (W _⦋a⦌) K = y) (h₁ : levelMap θ x = x') (h₂ : levelMap θ y = y') :
    h.isPinned.face θ h₁ h₂ (HoPoint.edgeHom (p := ⟨x⟩) (q := ⟨y⟩) K hx hy) =
      HoPoint.edgeHom (squareImage θ K) ((edgeSource_squareImage θ K).1.trans (hx ▸ h₁))
        ((edgeSource_squareImage θ K).2.trans (hy ▸ h₂)) := by
  refine HoPoint.arrow_injective ?_
  rw [IsPinned.arrow_face, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom, HoArrow.map_ofEdge]

variable {a b c : MarkedBicat h}

/-- **A square of triangles.** Its long cell is the horizontal composite of its short cells, read
between the composites of their rows. -/
theorem exists_bracket_horCell_of_triangles (K : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌) {f f' : MarkedArr h a b}
    {g g' : MarkedArr h b c} {l l' : MarkedArr h a c}
    (hf : edgeSource (W _⦋1⦌) (squareImage (SimplexCategory.δ (2 : Fin 3)) K) = f.edge)
    (hf' : edgeTarget (W _⦋1⦌) (squareImage (SimplexCategory.δ (2 : Fin 3)) K) = f'.edge)
    (hg : edgeSource (W _⦋1⦌) (squareImage (SimplexCategory.δ (0 : Fin 3)) K) = g.edge)
    (hg' : edgeTarget (W _⦋1⦌) (squareImage (SimplexCategory.δ (0 : Fin 3)) K) = g'.edge)
    (hl : edgeSource (W _⦋1⦌) (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l.edge)
    (hl' : edgeTarget (W _⦋1⦌) (squareImage (SimplexCategory.δ (1 : Fin 3)) K) = l'.edge) :
    ∃ (i : l.point ≅ (compArr f g).point) (j : l'.point ≅ (compArr f' g').point),
      HoPoint.edgeHom (p := l.point) (q := l'.point) _ hl hl' ≫ j.hom = i.hom ≫
        horCell (HoPoint.edgeHom (p := f.point) (q := f'.point) _ hf hf')
          (HoPoint.edgeHom (p := g.point) (q := g'.point) _ hg hg') := by
  let P := edgeSource (W _⦋2⦌) K
  let Q := edgeTarget (W _⦋2⦌) K
  let w : h.isPinned.Cell (triangleOf W P 0 1 2) (triangleOf W Q 0 1 2) :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K (triangleOf_self P).symm (triangleOf_self Q).symm
  have side : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {x : levelPoint W 1} {i j : Fin 3},
      (∀ ω : levelPoint W 2, levelMap θ (triangleOf W ω 0 1 2) = edgeOf W ω i j) →
      (edgeSource (W _⦋1⦌) (squareImage θ K) = x → edgeOf W P i j = x) ∧
        (edgeTarget (W _⦋1⦌) (squareImage θ K) = x → edgeOf W Q i j = x) := fun θ {x i j} hθ ↦
    ⟨fun e ↦ ((hθ P).symm.trans (congrArg (levelMap θ) (triangleOf_self P))).trans
        ((edgeSource_squareImage θ K).1.symm.trans e),
      fun e ↦ ((hθ Q).symm.trans (congrArg (levelMap θ) (triangleOf_self Q))).trans
        ((edgeSource_squareImage θ K).2.symm.trans e)⟩
  have s₂ := side (SimplexCategory.δ (2 : Fin 3)) (x := f.edge) fun ω ↦
    IsPinned.levelMap_δ_two ω 0 1 2
  have s₂' := side (SimplexCategory.δ (2 : Fin 3)) (x := f'.edge) fun ω ↦
    IsPinned.levelMap_δ_two ω 0 1 2
  have s₀ := side (SimplexCategory.δ (0 : Fin 3)) (x := g.edge) fun ω ↦
    IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 3) ≤ 1) (by decide)
  have s₀' := side (SimplexCategory.δ (0 : Fin 3)) (x := g'.edge) fun ω ↦
    IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 3) ≤ 1) (by decide)
  have s₁ := side (SimplexCategory.δ (1 : Fin 3)) (x := l.edge) fun ω ↦
    IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide)
  have s₁' := side (SimplexCategory.δ (1 : Fin 3)) (x := l'.edge) fun ω ↦
    IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide)
  let cf : h.isPinned.Cell (edgeOf W P 0 1) f.edge := eqToHom (congrArg HoPoint.mk (s₂.1 hf))
  let cg : h.isPinned.Cell (edgeOf W P 1 2) g.edge := eqToHom (congrArg HoPoint.mk (s₀.1 hg))
  let cf' : h.isPinned.Cell (edgeOf W Q 0 1) f'.edge := eqToHom (congrArg HoPoint.mk (s₂'.2 hf'))
  let cg' : h.isPinned.Cell (edgeOf W Q 1 2) g'.edge := eqToHom (congrArg HoPoint.mk (s₀'.2 hg'))
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf cg
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf' cg'
  let β := bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) cf cg
  let β' := bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) cf' cg'
  refine ⟨eqToIso (congrArg HoPoint.mk (s₁.1 hl)).symm ≪≫ asIso β,
    eqToIso (congrArg HoPoint.mk (s₁'.2 hl')).symm ≪≫ asIso β', ?_⟩
  have hc : ∀ {p q p' q' : HoPoint (h.isPinned.segal 1)} (e : p = p') (e' : q = q')
      (k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌) (hp hq hp' hq'),
      HoPoint.edgeHom (p := p) (q := q) k hp hq ≫ eqToHom e' =
        eqToHom e ≫ HoPoint.edgeHom (p := p') (q := q') k hp' hq' := by
    intro p q p' q' e e' k hp hq hp' hq'
    subst e e'
    simp
  simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, β, β']
  rw [bracket_horCell, ← Category.assoc,
    hc (congrArg HoPoint.mk (s₁.1 hl)).symm (congrArg HoPoint.mk (s₁'.2 hl')).symm _ _ _
      ((edgeSource_squareImage _ K).1.trans ((congrArg (levelMap _) (triangleOf_self P).symm).trans
        (IsPinned.levelMap_δ_one P (by decide) (by decide))))
      ((edgeSource_squareImage _ K).2.trans ((congrArg (levelMap _) (triangleOf_self Q).symm).trans
        (IsPinned.levelMap_δ_one Q (by decide) (by decide)))),
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← face_edgeHom (h := h) _ K (triangleOf_self P).symm (triangleOf_self Q).symm
      (IsPinned.levelMap_δ_one P (by decide) (by decide))
      (IsPinned.levelMap_δ_one Q (by decide) (by decide))]
  show h.isPinned.face _ _ _ w ≫ _ = _
  rw [← paste_eq_face h.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) w rfl rfl, paste_bracket]
  refine congrArg₂ (bracket _ _) ?_ ?_
  · rw [face_edgeHom (h := h)]
    exact hc _ _ _ _ _ _ _
  · rw [face_edgeHom (h := h)]
    exact hc _ _ _ _ _ _ _

/-- An edge in the component of a degenerate one is an identity. -/
theorem nonempty_iso_id_of_π₀_mk_eq_σ (f : MarkedArr h a a) (x : levelPoint W 0)
    (e : SSet.π₀.mk f.edge = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    Nonempty (f.point ≅ (idArr a).point) := by
  have hσ : levelMap (SimplexCategory.σ (0 : Fin 1)) x = edgeOf W x 0 0 :=
    (congrArg (levelMap _) (levelMap_const_self x).symm).trans (levelMap_σ_vertex x 0)
  have hm : markAt σ x 0 = a.mark := by
    refine (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex x le_rfl).1).symm.trans ?_
    rw [← hσ]
    exact ((IsMarked.mark_eq_of_π₀_eq σ (IsMarked.π₀_levelMap_eq _ e)).symm).trans f.start_eq
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1) (p := f.point)
    (q := ⟨edgeOf W x 0 0⟩) (e.trans (congrArg SSet.π₀.mk hσ))
  exact ⟨i ≪≫ asIso (unitCell x 0 hm)⟩

/-- A triangle of edges with degenerate long side gives a one-sided inverse. -/
theorem nonempty_iso_id_of_triangle {f : MarkedArr h a b} {g : MarkedArr h b a}
    (T : levelPoint W 2) (x : levelPoint W 0) (hx : markOf σ x = a.mark)
    (hf : SSet.π₀.mk (edgeOf W T 0 1) = SSet.π₀.mk f.edge)
    (hg : SSet.π₀.mk (edgeOf W T 1 2) = SSet.π₀.mk g.edge)
    (hT : edgeOf W T 0 2 = levelMap (SimplexCategory.σ (0 : Fin 1)) x) :
    Nonempty ((compArr f g).point ≅ (idArr a).point) := by
  have hσ : levelMap (SimplexCategory.σ (0 : Fin 1)) x = edgeOf W x 0 0 :=
    (congrArg (levelMap _) (levelMap_const_self x).symm).trans (levelMap_σ_vertex x 0)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := ⟨edgeOf W T 0 1⟩) (q := f.point) hf
  obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := ⟨edgeOf W T 1 2⟩) (q := g.point) hg
  let cf : h.isPinned.Cell (edgeOf W T 0 1) f.edge := i.hom
  let cg : h.isPinned.Cell (edgeOf W T 1 2) g.edge := j.hom
  have : IsIso cf := (inferInstance : IsIso i.hom)
  have : IsIso cg := (inferInstance : IsIso j.hom)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf cg
  exact ⟨(asIso (bracket (i := 0) (j := 1) (k := 2) _ _ cf cg)).symm ≪≫
    eqToIso (congrArg HoPoint.mk (hT.trans hσ)) ≪≫
    asIso (unitCell x 0 ((congrArg (markOf σ) (levelMap_const_self x)).trans hx))⟩

end Marked

section Pinned

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A simplex of a level with simplices of pins of its columns is covered by one of the pinned
space. -/
theorem exists_pinned_columns {a b : SimplexCategoryᵒᵖ} {n : ℕ}
    (z : ((Y.obj a).obj b) _⦋n⦌)
    (x : Fin (a.unop.len + 1) → (((pinned Y) _⦋0⦌).obj b) _⦋n⦌)
    (hx : ∀ v, (((pinnedι Y).app (op ⦋0⦌)).app b).app (op ⦋n⦌) (x v) =
      (vertexApp Y a b v).app (op ⦋n⦌) z) :
    ∃ s : (((pinned Y).obj a).obj b) _⦋n⦌, (((pinnedι Y).app a).app b).app (op ⦋n⦌) s = z ∧
      ∀ v, (vertexApp (pinned Y) a b v).app (op ⦋n⦌) s = x v := by
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (SSet.yonedaEquiv.symm z)
    (fun v => SSet.yonedaEquiv.symm (x v)) fun v => SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hx v)
  refine ⟨SSet.yonedaEquiv φ, ?_, fun v => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hφ, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hv, Equiv.apply_symm_apply]

/-- A simplex of the pinned space is determined by its image and the pins of its columns. -/
theorem pinned_columns_ext {a b : SimplexCategoryᵒᵖ} {n : ℕ}
    {s t : (((pinned Y).obj a).obj b) _⦋n⦌}
    (h : (((pinnedι Y).app a).app b).app (op ⦋n⦌) s = (((pinnedι Y).app a).app b).app (op ⦋n⦌) t)
    (hv : ∀ v, (vertexApp (pinned Y) a b v).app (op ⦋n⦌) s =
      (vertexApp (pinned Y) a b v).app (op ⦋n⦌) t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (pinned_hom_ext ?_ fun v => ?_) <;>
    refine SSet.yonedaEquiv.injective ?_ <;>
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exacts [h, hv v]

/-- The edges of a triangle over a doubly degenerate one lie over the degenerate edge. -/
theorem mapPoint_edgeOf_of_degenerate {y : levelPoint Y 0} {T : levelPoint (pinned Y) 2}
    (hT : mapPoint (pinnedι Y) T = levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y) (i j : Fin 3) :
    mapPoint (pinnedι Y) (edgeOf (pinned Y) T i j) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) y :=
  (IsPinned.mapPoint_edgeOf (pinnedι Y) T i j).trans
    ((congrArg (fun w => edgeOf Y w i j) hT).trans
      (IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _) y))

/-- An edge of such a triangle is the edge over the degenerate one between its vertices. -/
theorem edgeOf_eq_of_degenerate {y : levelPoint Y 0} {T : levelPoint (pinned Y) 2}
    (hT : mapPoint (pinnedι Y) T = levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y) {i j : Fin 3}
    (hij : i ≤ j) {r : levelPoint (pinned Y) 1}
    (hr : mapPoint (pinnedι Y) r = levelMap (SimplexCategory.σ (0 : Fin 1)) y)
    (h : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) T =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) r) :
    edgeOf (pinned Y) T i j = r := by
  refine pinned_point_ext ((mapPoint_edgeOf_of_degenerate hT i j).trans hr.symm) fun v => ?_
  refine
    (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) ?_ T).trans (h v)
  ext q
  fin_cases q
  fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right hij]

/-- Both vertices of a degenerate edge are the point. -/
theorem levelMap_const_levelMap_σ {W : SimplicialObject (SimplicialObject SSet.{u})}
    (x : levelPoint W 0) (v : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x :=
  (IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) x).trans
    (levelMap_const_self x)

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- A square over one in the component of an idle one is an invertible cell. -/
theorem isIso_edgeHom_of_π₀_mk_eq_σ (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    {p q : HoPoint ((isPinned_pinned hrows hcols).segal 1)}
    (hp : edgeSource (pinned Y _⦋1⦌) k = p.point) (hq : edgeTarget (pinned Y _⦋1⦌) k = q.point)
    {x : levelPoint Y 1}
    (h : SSet.π₀.mk ((((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) =
      SSet.π₀.mk (((Y _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) x)) :
    IsIso (HoPoint.edgeHom k hp hq) := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  refine isIso_of_isIso_image hrows hcols (e := p) (e' := q) _ ?_
  rw [pinnedImage, HoPoint.arrow_edgeHom, HoArrow.map_ofEdge]
  have := fun m : ℕ => (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋m⦌)
  exact (HoArrow.isIso_ofEdge_iff _).2
    ((isInvertible_congr_of_π₀_mk_eq this h).2 (isInvertible_σ_zero _ x))

include hrows hcols in
/-- An edge over one in the component of a degenerate one has an inverse. -/
theorem exists_inverse_of_π₀_mk_eq_σ {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (f : MarkedArr (isMarked_pinned hrows hcols) a b) (y : levelPoint Y 0)
    (e : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) y)) :
    ∃ g : MarkedArr (isMarked_pinned hrows hcols) b a,
      Nonempty ((compArr f g).point ≅ (idArr a).point) ∧
        Nonempty ((compArr g f).point ≅ (idArr b).point) := by
  have := (hrows (op ⦋1⦌)).1 0
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ e
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌))
    f.edge 1 γ.edge γ.src_eq
  let t : levelPoint (pinned Y) 1 := ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 γ'
  have htf : SSet.π₀.mk t = SSet.π₀.mk f.edge :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have ht : mapPoint (pinnedι Y) t = levelMap (SimplexCategory.σ (0 : Fin 1)) y :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  let x : Fin 2 → levelPoint (pinned Y) 0 := fun v =>
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t
  have hxy : ∀ v, mapPoint (pinnedι Y) (x v) = y := fun v =>
    (levelMap_mapPoint (pinnedι Y) _ t).symm.trans ((congrArg (levelMap _) ht).trans
      ((IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) y).trans
        (levelMap_const_self y)))
  have hmark : ∀ v, markOf (pinnedMark Y) (x v) = (![a.mark, b.mark] : Fin 2 → _) v := fun v => by
    refine (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ htf)).trans ?_
    fin_cases v
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans
          f.start_eq
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans
          f.end_eq
  -- triangles over the doubly degenerate one
  let z₂ : levelPoint Y 2 := levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y
  have key : ∀ u : Fin 3 → Fin 2, ∃ T : levelPoint (pinned Y) 2,
      mapPoint (pinnedι Y) T = z₂ ∧
        ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) T = x (u i) := fun u =>
    exists_pinned_point z₂ (fun i => x (u i)) fun i => (hxy (u i)).trans
      ((IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) y).trans
        (levelMap_const_self y)).symm
  obtain ⟨T, hT, hTv⟩ := key ![0, 1, 0]
  obtain ⟨T', hT', hTv'⟩ := key ![1, 0, 1]
  have hσ : ∀ v, mapPoint (pinnedι Y) (levelMap (SimplexCategory.σ (0 : Fin 1)) (x v)) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) y := fun v =>
    (levelMap_mapPoint (pinnedι Y) _ (x v)).symm.trans (congrArg (levelMap _) (hxy v))
  obtain ⟨hs, he⟩ := IsPinned.levelMap_edge_vertex T (by decide : (1 : Fin 3) ≤ 2)
  let g := edgeOf (pinned Y) T 1 2
  have hg : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g = x ((![1, 0] : Fin 2 → _) v) :=
    fun v => by
    fin_cases v
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ g) (by decide :
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans (hs.trans (hTv 1))
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ g) (by decide :
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans (he.trans (hTv 2))
  refine ⟨⟨g, (congrArg (markOf _) (hs.trans (hTv 1))).trans (hmark 1),
    (congrArg (markOf _) (he.trans (hTv 2))).trans (hmark 0)⟩, ?_, ?_⟩
  · refine nonempty_iso_id_of_triangle T (x 0) (hmark 0) ((congrArg SSet.π₀.mk
      (edgeOf_eq_of_degenerate hT (i := 0) (j := 1) (by decide) ht fun v => ?_)).trans htf) rfl
      (edgeOf_eq_of_degenerate hT (i := 0) (j := 2) (by decide) (hσ 0) fun v => ?_)
    · fin_cases v
      exacts [hTv 0, hTv 1]
    · refine Eq.trans ?_ (levelMap_const_levelMap_σ (x 0) v).symm
      fin_cases v
      exacts [hTv 0, hTv 2]
  · refine nonempty_iso_id_of_triangle T' (x 1) (hmark 1) (congrArg SSet.π₀.mk
      (edgeOf_eq_of_degenerate hT' (i := 0) (j := 1) (by decide) (r := g)
        (mapPoint_edgeOf_of_degenerate hT 1 2) fun v => ?_))
      ((congrArg SSet.π₀.mk (edgeOf_eq_of_degenerate hT' (i := 1) (j := 2) (by decide) ht
        fun v => ?_)).trans htf)
      (edgeOf_eq_of_degenerate hT' (i := 0) (j := 2) (by decide) (hσ 1) fun v => ?_)
    · refine Eq.trans ?_ (hg v).symm
      fin_cases v
      exacts [hTv' 0, hTv' 1]
    · fin_cases v
      exacts [hTv' 1, hTv' 2]
    · refine Eq.trans ?_ (levelMap_const_levelMap_σ (x 1) v).symm
      fin_cases v
      exacts [hTv' 0, hTv' 2]

end Pinned

end CobordismLow.DimensionTwo.DualPart
