/-
The values on rows at two pins of the head.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.CosliceCategory

/-!
# Change of the pins of a row

The pinned edge over the degenerate head from one pin of the head to another compares the two
boundaries at each cut by a pinned triangle, and these comparisons carry the values on rows read
from one pin of the head to those read from the other. At a fixed pin of the head two rows over one
curve are joined at both cuts by the pinned rows between their pins, and the square of lax
triangles so formed commutes.

## Main results

* `FusionFieldTheory.Extension.triangleValue_headChange`: a tetrahedron with a slab on one face.
* `FusionFieldTheory.Extension.exists_headChange`: **change of the pin of the head.**
* `FusionFieldTheory.Extension.exists_pinChangeRow`, `IsRowValue.pinChange`: **change of the pins
  of the cuts.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinMap inRight lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

attribute [local instance] IsPinned.isIso_face

section Marked

variable {X : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : X _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b d e : MarkedBicat h}

/-- The value of a triangle whose long side stands still is the inverse of the comparison. -/
theorem triangleValue_eq_rowComp_inv {N : ℕ} {ω : levelPoint X N} {i j k : Fin (N + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) {P : levelPoint X 2} (hP : triangleOf X ω i j k = P) {f : a ⟶ b}
    {g : b ⟶ d} {l : a ⟶ d} (hf : edgeOf X P 0 1 = f.edge) (hg : edgeOf X P 1 2 = g.edge)
    (hl : edgeOf X P 0 2 = l.edge) (e₀ : edgeOf X ω i j = f.edge) (e₁ : edgeOf X ω j k = g.edge)
    (e₂ : edgeOf X ω i k = l.edge) :
    triangleValue hij hjk (eqToHom (congrArg HoPoint.mk e₀) : h.isPinned.Cell _ _)
        (eqToHom (congrArg HoPoint.mk e₁) : h.isPinned.Cell _ _)
        (eqToHom (congrArg HoPoint.mk e₂) : h.isPinned.Cell _ _) =
      (isoOfCell (rowComp hf hg hl)).inv := by
  have := isIso_bracket (hij := hij) (hjk := hjk) (f := f) (g := g)
    (eqToHom (congrArg HoPoint.mk e₀) : h.isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁) : h.isPinned.Cell _ _)
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (bracket hij hjk (f := f) (g := g)
    (eqToHom (congrArg HoPoint.mk e₀) : h.isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁) : h.isPinned.Cell _ _))).1 ?_
  refine (bracket_comp_triangleValue hij hjk _ _ _).trans ?_
  refine (Iso.eq_comp_inv (rowComp hf hg hl)).2 ?_
  have H := face_comp_rowComp (h := h) hf hg hl hij hjk
    (eqToHom (congrArg HoPoint.mk (hP.trans (triangleOf_self P).symm)))
  simp only [face_eqToHom h.isPinned _ (hP.trans (triangleOf_self P).symm), eqToHom_trans] at H
  exact H

/-- The comparison followed by the value is the cell out of the long side. -/
theorem rowComp_comp_triangleValue {P : levelPoint X 2} {f : a ⟶ b} {g : b ⟶ d} {l G : a ⟶ d}
    (hf : edgeOf X P 0 1 = f.edge) (hg : edgeOf X P 1 2 = g.edge) (hl : edgeOf X P 0 2 = l.edge)
    (v : h.isPinned.Cell (edgeOf X P 0 2) G.edge) :
    CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) (rowComp hf hg hl).hom
        (triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)) v) =
      eqToHom (congrArg HoPoint.mk hl.symm) ≫ v := by
  refine ((congrArg (· ≫ _) (Iso.trans_hom _ _)).trans (Category.assoc _ _ _)).trans ?_
  exact congrArg (_ ≫ ·) (bracket_comp_triangleValue _ _ _ _ _)

/-- **Change of the first vertex.** In a tetrahedron with a slab on its face on the vertices
`0, 1, 3` which stands still on the first edge, the comparisons of the triangles on `0, 1, 2` and
at the end of the slab carry the value on the last face to that on the face on `0, 2, 3`. -/
theorem triangleValue_headChange {H : d ⟶ e} {Fa : e ⟶ a} {Fa' : d ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
    {Fb' : d ⟶ b} {D : levelPoint X 3} {ω ω' Da Db : levelPoint X 2}
    (hω : triangleOf X D 1 2 3 = ω) (hω' : triangleOf X D 0 2 3 = ω')
    (hDa : triangleOf X D 0 1 2 = Da) (K : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (hK₀ : edgeSource (X _⦋2⦌) K = triangleOf X D 0 1 3) (hK₁ : edgeTarget (X _⦋2⦌) K = Db)
    {k k' : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌} (hk : squareImage (SimplexCategory.δ (0 : Fin 3)) K = k)
    (hk' : squareImage (SimplexCategory.δ (1 : Fin 3)) K = k')
    (hidle : squareImage (SimplexCategory.δ (2 : Fin 3)) K =
      ((X _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) H.edge)
    (a₀ : edgeOf X Da 0 1 = H.edge) (a₁ : edgeOf X Da 1 2 = Fa.edge)
    (a₂ : edgeOf X Da 0 2 = Fa'.edge) (b₀ : edgeOf X Db 0 1 = H.edge)
    (b₁ : edgeOf X Db 1 2 = Fb.edge) (b₂ : edgeOf X Db 0 2 = Fb'.edge)
    (e₀ : edgeOf X ω 0 1 = Fa.edge) (e₁ : edgeOf X ω 1 2 = R.edge)
    (es : edgeSource (X _⦋1⦌) k = edgeOf X ω 0 2) (et : edgeTarget (X _⦋1⦌) k = Fb.edge)
    (e₀' : edgeOf X ω' 0 1 = Fa'.edge) (e₁' : edgeOf X ω' 1 2 = R.edge)
    (es' : edgeSource (X _⦋1⦌) k' = edgeOf X ω' 0 2) (et' : edgeTarget (X _⦋1⦌) k' = Fb'.edge) :
    H ◁ triangleValue (h := h) (ω := ω) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀)) (eqToHom (congrArg HoPoint.mk e₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k es et) ≫
        (isoOfCell (rowComp b₀ b₁ b₂)).inv =
      (α_ H Fa R).inv ≫ (isoOfCell (rowComp a₀ a₁ a₂)).inv ▷ R ≫
        triangleValue (h := h) (ω := ω') (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk e₀')) (eqToHom (congrArg HoPoint.mk e₁'))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k' es' et') := by
  subst hk hk'
  -- the long side of the last face, as a 1-morphism
  obtain ⟨v₀, v₁⟩ := IsPinned.levelMap_edge_vertex ω (by decide : (0 : Fin 3) ≤ 2)
  obtain ⟨u₀, -⟩ := IsPinned.levelMap_edge_vertex ω (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨-, u₁⟩ := IsPinned.levelMap_edge_vertex ω (by decide : (1 : Fin 3) ≤ 2)
  let L : e ⟶ b := ⟨edgeOf X ω 0 2,
    (congrArg (markOf σ) (v₀.trans (u₀.symm.trans (congrArg (levelMap _) e₀)))).trans Fa.start_eq,
    (congrArg (markOf σ) (v₁.trans (u₁.symm.trans (congrArg (levelMap _) e₁)))).trans R.end_eq⟩
  -- the sides of the faces
  obtain ⟨w₁₂, w₂₃, w₁₃⟩ := edgeOf_triangleOf_sides D (by decide : (1 : Fin 4) ≤ 2)
    (by decide : (2 : Fin 4) ≤ 3)
  obtain ⟨w₀₂, -, w₀₃⟩ := edgeOf_triangleOf_sides D (by decide : (0 : Fin 4) ≤ 2)
    (by decide : (2 : Fin 4) ≤ 3)
  obtain ⟨w₀₁, -, -⟩ := edgeOf_triangleOf_sides D (by decide : (0 : Fin 4) ≤ 1)
    (by decide : (1 : Fin 4) ≤ 2)
  rw [hω] at w₁₂ w₂₃ w₁₃
  rw [hω'] at w₀₂ w₀₃
  rw [hDa] at w₀₁
  have d₀₁ : edgeOf X D 0 1 = H.edge := w₀₁.symm.trans a₀
  have d₁₃ : edgeOf X D 1 3 = L.edge := w₁₃.symm
  have hs : edgeSource (X _⦋1⦌) (squareImage (SimplexCategory.δ (1 : Fin 3)) K) =
      edgeOf X D 0 3 := es'.trans w₀₃
  set T : H ≫ L ⟶ Fb' := triangleValue (h := h) (ω := D) (i := 0) (j := 1) (k := 3) (by decide)
    (by decide) (eqToHom (congrArg HoPoint.mk d₀₁)) (eqToHom (congrArg HoPoint.mk d₁₃))
    (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (squareImage (SimplexCategory.δ (1 : Fin 3)) K) hs et')
    with hT
  let kc : L ⟶ Fb := HoPoint.edgeHom (p := L.point) (q := Fb.point)
    (squareImage (SimplexCategory.δ (0 : Fin 3)) K) es et
  -- the slab
  have hslab : T = H ◁ kc ≫ (isoOfCell (rowComp b₀ b₁ b₂)).inv := by
    rw [hT, ← triangleValue_eq_rowComp_inv (h := h) (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide)
      (by decide) (triangleOf_self Db) b₀ b₁ b₂ b₀ b₁ b₂]
    let w : h.isPinned.Cell (triangleOf X D 0 1 3) (triangleOf X Db 0 1 2) :=
      HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K hK₀ (hK₁.trans (triangleOf_self Db).symm)
    refine triangleValue_eq_whiskerLeft _ _ _ _ _ _ _ _ _ _
      (h.isPinned.face _ (IsPinned.levelMap_δ_two D 0 1 3) (IsPinned.levelMap_δ_two Db 0 1 2) w)
      (h.isPinned.face _
        (IsPinned.levelMap_δ_zero D (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3))
        (IsPinned.levelMap_δ_zero Db (by decide : (0 : Fin 3) ≤ 1) (by decide)) w) kc ?_ ?_ ?_
    · rw [face_edgeHom (h := h)]
      obtain ⟨hpq, he⟩ := edgeHom_idle hidle _ _
      rw [he]
      exact eqToHom_trans _ _
    · rw [face_edgeHom (h := h)]
      exact (edgeHom_comp_eqToHom _ _ _ _ _).trans (eqToHom_comp_edgeHom _ _ _ _ _).symm
    · rw [paste_eq_face h.isPinned w rfl rfl, face_edgeHom (h := h)]
      exact edgeHom_comp_eqToHom _ _ _ _ _
  -- the tetrahedron
  have hE : triangleOf X D 1 2 3 = triangleOf X ω 0 1 2 := hω.trans (triangleOf_self ω).symm
  have hE' : triangleOf X D 0 2 3 = triangleOf X ω' 0 1 2 := hω'.trans (triangleOf_self ω').symm
  let w' : h.isPinned.Cell (triangleOf X D 0 2 3) (triangleOf X ω' 0 1 2) :=
    eqToHom (congrArg HoPoint.mk hE')
  let w : h.isPinned.Cell (triangleOf X D 1 2 3) (triangleOf X ω 0 1 2) :=
    eqToHom (congrArg HoPoint.mk hE)
  have htet : T = H ◁ (isoOfCell (rowComp (l := L) e₀ e₁ rfl)).hom ≫ (α_ H Fa R).inv ≫
      (isoOfCell (rowComp a₀ a₁ a₂)).inv ▷ R ≫
        triangleValue (h := h) (ω := ω') (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk e₀')) (eqToHom (congrArg HoPoint.mk e₁'))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (squareImage (SimplexCategory.δ (1 : Fin 3)) K)
            es' et') := by
    rw [hT, ← triangleValue_eq_rowComp_inv (h := h) (i := (0 : Fin 4)) (j := 1) (k := 2) (by decide)
      (by decide) hDa a₀ a₁ a₂ d₀₁ (w₁₂.symm.trans e₀) (w₀₂.symm.trans e₀')]
    have key := triangleValue_eq_rowComp (l := L) e₀ e₁ rfl w
      (eqToHom (congrArg HoPoint.mk d₀₁)) (eqToHom (congrArg HoPoint.mk e₀'))
      (eqToHom (congrArg HoPoint.mk e₁'))
      (h.isPinned.face _ (IsPinned.levelMap_δ_two D 0 2 3) (IsPinned.levelMap_δ_two ω' 0 1 2) w')
      (h.isPinned.face _
        (IsPinned.levelMap_δ_zero D (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
        (IsPinned.levelMap_δ_zero ω' (by decide : (0 : Fin 3) ≤ 1) (by decide)) w') ?_
      (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (squareImage (SimplexCategory.δ (1 : Fin 3)) K)
        es' et')
    · refine ((triangleValue_congr _ _ rfl ?_ ?_).trans key).trans ?_
      · rw [face_eqToHom h.isPinned _ hE, eqToHom_trans]
      · rw [paste_eq_face h.isPinned w' rfl rfl, face_eqToHom h.isPinned _ hE']
        exact (eqToHom_comp_edgeHom _ _ _ _ _).symm
      refine congrArg (fun t ↦ H ◁ _ ≫ (α_ H Fa R).inv ≫ t ▷ R ≫ _)
          (triangleValue_congr _ _ rfl ?_ ?_)
      · rw [face_eqToHom h.isPinned _ hE, eqToHom_trans]
      · rw [face_eqToHom h.isPinned _ hE', eqToHom_trans]
    · rw [face_eqToHom h.isPinned _ hE, face_eqToHom h.isPinned _ hE', eqToHom_trans, eqToHom_trans]
  have hV : (isoOfCell (rowComp (l := L) e₀ e₁ rfl)).hom ≫ triangleValue (h := h) (ω := ω) (i := 0)
      (j := 1) (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀))
      (eqToHom (congrArg HoPoint.mk e₁))
      (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (squareImage (SimplexCategory.δ (0 : Fin 3)) K)
        es et) = kc :=
    (rowComp_comp_triangleValue e₀ e₁ rfl _).trans (eqToHom_comp_edgeHom _ _ _ _ _)
  rw [← cancel_epi (H ◁ (isoOfCell (rowComp (l := L) e₀ e₁ rfl)).hom), ← htet, hslab, ← hV,
    Bicategory.whiskerLeft_comp, Category.assoc]

end Marked

section Doubles

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a a' b b' : ℕ}

/-- Faces of faces are faces. -/
theorem faceAt_faceAt {a'' n : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋a''⦌ ⟶ ⦋a'⦌)
    (z : ((Y _⦋a⦌) _⦋b⦌) _⦋n⦌) : faceAt β (faceAt α z) = faceAt (β ≫ α) z :=
  (congrArg (fun t => (t.app (op ⦋b⦌)).app (op ⦋n⦌) z) (Y.map_comp α.op β.op)).symm

/-- The rows of a face are the faces of the rows. -/
theorem rowAt_faceAt {n : ℕ} (α : ⦋a'⦌ ⟶ ⦋a⦌) (β : ⦋b'⦌ ⟶ ⦋b⦌) (z : ((Y _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    rowAt β (faceAt α z) = faceAt α (rowAt β z) :=
  (congrArg (fun t => t.app (op ⦋n⦌) z) ((Y.map α.op).naturality β.op)).symm

/-- A pinned simplex over the degeneracy of the image of `K` at its first vertex, with the pin `u'`
before the pins of `K`. -/
structure IsDoubled (u' : levelPoint (pinned Y) 0) (K : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌)
    (D : ((pinned Y _⦋a + 1⦌) _⦋b⦌) _⦋0⦌) : Prop where
  image : imageAt (pinnedι Y) D =
    faceAt (SimplexCategory.σ (0 : Fin (a + 1))) (imageAt (pinnedι Y) K)
  head : columnAt 0 D = degenerateColumn b u'
  tail : ∀ i, columnAt (Fin.succ i) D = columnAt i K

variable {u u' : levelPoint (pinned Y) 0} {K : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌}
  {D D' : ((pinned Y _⦋a + 1⦌) _⦋b⦌) _⦋0⦌}

/-- Doubles are unique. -/
theorem IsDoubled.unique (h : IsDoubled u' K D) (h' : IsDoubled u' K D') : D = D' :=
  pinned_gridFamily_ext (h.image.trans h'.image.symm) fun i ↦
    Fin.cases (h.head.trans h'.head.symm) (fun i ↦ (h.tail i).trans (h'.tail i).symm) i

/-- A pin over the image of the first pin gives a double. -/
theorem exists_isDoubled (hu : imageAt (pinnedι Y) u' = imageAt (pinnedι Y) u)
    (hK : columnAt 0 K = degenerateColumn b u) : ∃ D, IsDoubled u' K D := by
  obtain ⟨D, hD, hDv⟩ := exists_pinned_gridFamily
    (faceAt (SimplexCategory.σ (0 : Fin (a + 1))) (imageAt (pinnedι Y) K))
    (Fin.cons (degenerateColumn b u') fun i ↦ columnAt i K) fun i ↦ by
      rw [columnAt_faceAt, columnAt_imageAt]
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, show (SimplexCategory.σ (0 : Fin (a + 1))).toOrderHom 0 = 0 from
          rfl, hK, degenerateColumn, ← rowAt_imageAt,
          ← rowAt_imageAt, hu]
      | succ i =>
        rw [Fin.cons_succ, show (SimplexCategory.σ (0 : Fin (a + 1))).toOrderHom i.succ = i from
          Fin.predAbove_zero_succ]
  exact ⟨D, hD, (hDv 0).trans rfl, fun i ↦ (hDv i.succ).trans (Fin.cons_succ _ _ i)⟩

/-- The face of a double without the new vertex is the simplex. -/
theorem IsDoubled.faceAt_zero (h : IsDoubled u' K D) :
    faceAt (SimplexCategory.δ (0 : Fin (a + 2))) D = K := by
  refine pinned_gridFamily_ext ((faceAt_imageAt _ _ D).symm.trans ?_) fun i ↦ ?_
  · rw [h.image, faceAt_faceAt, ← Fin.castSucc_zero, SimplexCategory.δ_comp_σ_self, faceAt_id]
  · rw [columnAt_faceAt]
    exact (congrArg (columnAt · D) (Fin.succAbove_zero_apply i)).trans (h.tail i)

/-- The face of a double without the old first vertex is the simplex with the new pin. -/
theorem IsDoubled.faceAt_one (h : IsDoubled u' K D) {K' : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌}
    (hK : imageAt (pinnedι Y) K' = imageAt (pinnedι Y) K)
    (h₀ : columnAt 0 K' = degenerateColumn b u')
    (h₁ : ∀ i : Fin (a + 1), i ≠ 0 → columnAt i K' = columnAt i K) :
    faceAt (SimplexCategory.δ (1 : Fin (a + 2))) D = K' := by
  refine pinned_gridFamily_ext ((faceAt_imageAt _ _ D).symm.trans ?_) fun i ↦ ?_
  · rw [h.image, faceAt_faceAt, ← Fin.succ_zero_eq_one, SimplexCategory.δ_comp_σ_succ, faceAt_id,
      hK]
  · rw [columnAt_faceAt]
    rcases eq_or_ne i 0 with rfl | hi
    · exact (congrArg (columnAt · D) (Fin.one_succAbove_zero)).trans (h.head.trans h₀.symm)
    · refine (congrArg (columnAt · D) ?_).trans ((h.tail i).trans (h₁ i hi).symm)
      exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2
        (Fin.val_ne_of_ne hi)))

/-- The rows of a double are doubles of the rows. -/
theorem IsDoubled.row (h : IsDoubled u' K D) (β : ⦋b'⦌ ⟶ ⦋b⦌) :
    IsDoubled u' (rowAt β K) (rowAt β D) where
  image := by
    refine (rowAt_imageAt _ _ D).symm.trans ((congrArg (rowAt β) h.image).trans ?_)
    rw [← rowAt_imageAt, rowAt_faceAt]
  head := (columnAt_rowAt β 0 D).trans ((congrArg (rowAt β) h.head).trans
    (rowAt_degenerateColumn β u'))
  tail i := (columnAt_rowAt β i.succ D).trans ((congrArg (rowAt β) (h.tail i)).trans
    (columnAt_rowAt β i K).symm)

/-- A face of a double which keeps both first vertices is the double of a face. -/
theorem IsDoubled.face (h : IsDoubled u' K D) (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋a' + 1⦌ ⟶ ⦋a + 1⦌)
    (hθ : θ' ≫ SimplexCategory.σ (0 : Fin (a + 1)) = SimplexCategory.σ (0 : Fin (a' + 1)) ≫ θ)
    (h₀ : θ'.toOrderHom 0 = 0) (h₁ : ∀ i, θ'.toOrderHom (Fin.succ i) = (θ.toOrderHom i).succ) :
    IsDoubled u' (faceAt θ K) (faceAt θ' D) where
  image := by
    rw [← faceAt_imageAt, h.image, faceAt_faceAt, hθ, ← faceAt_faceAt, faceAt_imageAt]
  head := by rw [columnAt_faceAt, h₀, h.head]
  tail i := by rw [columnAt_faceAt, h₁, h.tail, columnAt_faceAt]

/-- The pinned edge of two pins is the double of the second. -/
theorem isDoubled_of_isPinPath {T : levelPoint (pinned Y) 1} (hT : IsPinPath u' u T) :
    IsDoubled u' u T ∧ imageAt (pinnedι Y) u' = imageAt (pinnedι Y) u := by
  obtain ⟨hi, h₁, h₀⟩ := hT
  have hu : mapPoint (pinnedι Y) u' = mapPoint (pinnedι Y) u := by
    refine Eq.trans ?_ (congrArg (mapPoint _) h₀)
    rw [← levelMap_mapPoint, hi]
    exact ((IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) _).trans (levelMap_const_self _)).symm
  refine ⟨⟨hi.trans (congrArg (levelMap _) hu), ?_, fun i ↦ ?_⟩, hu⟩
  · exact ((congrArg (levelMap · T) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
      SimplexCategory.δ (1 : Fin 2))).trans h₁).trans (degenerateColumn_zero u').symm
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ((congrArg (levelMap · T) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
      SimplexCategory.δ (0 : Fin 2))).trans h₀).trans (columnAt_self 0 u).symm

/-- The first edge of a double is the edge of the two pins. -/
theorem IsDoubled.first {K : ((pinned Y _⦋1⦌) _⦋b⦌) _⦋0⦌} {D : ((pinned Y _⦋2⦌) _⦋b⦌) _⦋0⦌}
    (h : IsDoubled u' K D) (hK : columnAt 0 K = degenerateColumn b u)
    {T : levelPoint (pinned Y) 1} (hT : IsDoubled u' u T) :
    faceAt (SimplexCategory.δ (2 : Fin 3)) D = rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) T := by
  refine IsDoubled.unique ?_ (hT.row _)
  have h' := h.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.δ (2 : Fin 3)) (by decide)
    (by decide) (by decide)
  rwa [show faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) K = degenerateColumn b u from hK] at h'

/-- The sides of the double of an edge out of the old pin. -/
theorem IsDoubled.edges {E E' T : levelPoint (pinned Y) 1} {Δ : levelPoint (pinned Y) 2}
    (h : IsDoubled u' E Δ) (hT : IsDoubled u' u T)
    (hE : imageAt (pinnedι Y) E' = imageAt (pinnedι Y) E)
    (h₀ : columnAt 0 E = degenerateColumn 0 u) (h₀' : columnAt 0 E' = degenerateColumn 0 u')
    (h₁ : columnAt 1 E' = columnAt 1 E) :
    edgeOf (pinned Y) Δ 0 1 = T ∧ edgeOf (pinned Y) Δ 1 2 = E ∧
      edgeOf (pinned Y) Δ 0 2 = E' := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((congrArg (faceAt · Δ) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1)
      le_sup_left = SimplexCategory.δ (2 : Fin 3))).trans (h.first h₀ hT)).trans ?_
    exact (congrArg (rowAt · T) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _))).trans (rowAt_id T)
  · exact (congrArg (faceAt · Δ) (by decide : SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2)
      le_sup_left = SimplexCategory.δ (0 : Fin 3))).trans h.faceAt_zero
  · refine (congrArg (faceAt · Δ) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2)
      le_sup_left = SimplexCategory.δ (1 : Fin 3))).trans
        (h.faceAt_one hE h₀' fun i hi ↦ ?_)
    fin_cases i
    exacts [absurd rfl hi, h₁]

/-- A pinned edge is determined by its image and its two ends. -/
theorem pinned_edge_ext {r r' : levelPoint (pinned Y) 1}
    (h : mapPoint (pinnedι Y) r = mapPoint (pinnedι Y) r') (h₀ : startOf r = startOf r')
    (h₁ : endOf r = endOf r') : r = r' := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  refine pinned_point_ext h fun v ↦ ?_
  fin_cases v
  · exact (congrArg (levelMap · r) e₀).trans (h₀.trans (congrArg (levelMap · r') e₀).symm)
  · exact (congrArg (levelMap · r) e₁).trans (h₁.trans (congrArg (levelMap · r') e₁).symm)

/-- Composable pinned edges over the short sides of a triangle are sides of one pinned triangle. -/
theorem exists_pinned_triangle (z : levelPoint Y 2) {r₀ r₁ : levelPoint (pinned Y) 1}
    (h₀ : mapPoint (pinnedι Y) r₀ = edgeOf Y z 0 1) (h₁ : mapPoint (pinnedι Y) r₁ = edgeOf Y z 1 2)
    (h : endOf r₀ = startOf r₁) :
    ∃ P, mapPoint (pinnedι Y) P = z ∧ edgeOf (pinned Y) P 0 1 = r₀ ∧
      edgeOf (pinned Y) P 1 2 = r₁ ∧ startOf (edgeOf (pinned Y) P 0 2) = startOf r₀ ∧
      endOf (edgeOf (pinned Y) P 0 2) = endOf r₁ := by
  obtain ⟨a₀, a₁⟩ := IsPinned.levelMap_edge_vertex z (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨-, b₁⟩ := IsPinned.levelMap_edge_vertex z (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨P, hP, hv⟩ := exists_pinned_point z ![startOf r₀, startOf r₁, endOf r₁] fun v ↦ by
    fin_cases v
    · exact (levelMap_mapPoint _ _ r₀).symm.trans ((congrArg (levelMap _) h₀).trans a₀)
    · refine (congrArg (mapPoint _) h.symm).trans ?_
      exact (levelMap_mapPoint _ _ r₀).symm.trans ((congrArg (levelMap _) h₀).trans a₁)
    · exact (levelMap_mapPoint _ _ r₁).symm.trans ((congrArg (levelMap _) h₁).trans b₁)
  refine ⟨P, hP, pinned_edge_ext ?_ ?_ ?_, pinned_edge_ext ?_ ?_ ?_,
    (IsPinned.levelMap_edge_vertex P (by decide : (0 : Fin 3) ≤ 2)).1.trans (hv 0),
    (IsPinned.levelMap_edge_vertex P (by decide : (0 : Fin 3) ≤ 2)).2.trans (hv 2)⟩
  · exact (IsPinned.mapPoint_edgeOf _ P 0 1).trans (hP.symm ▸ h₀.symm)
  · exact (IsPinned.levelMap_edge_vertex P (by decide : (0 : Fin 3) ≤ 1)).1.trans (hv 0)
  · exact (IsPinned.levelMap_edge_vertex P (by decide : (0 : Fin 3) ≤ 1)).2.trans
      ((hv 1).trans h.symm)
  · exact (IsPinned.mapPoint_edgeOf _ P 1 2).trans (hP.symm ▸ h₁.symm)
  · exact (IsPinned.levelMap_edge_vertex P (by decide : (1 : Fin 3) ≤ 2)).1.trans (hv 1)
  · exact (IsPinned.levelMap_edge_vertex P (by decide : (1 : Fin 3) ≤ 2)).2.trans (hv 2)

/-- The sides of a degenerate triangle. -/
theorem edgeOf_degenerate_triangle (r : levelPoint Y 1) :
    edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) r) 0 1 =
        levelMap (SimplexCategory.σ (0 : Fin 1)) (startOf r) ∧
      edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) r) 1 2 = r ∧
      edgeOf Y (levelMap (SimplexCategory.σ (0 : Fin 2)) r) 0 2 = r ∧
      edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) r) 0 1 = r ∧
      edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) r) 1 2 =
        levelMap (SimplexCategory.σ (0 : Fin 1)) (endOf r) ∧
      edgeOf Y (levelMap (SimplexCategory.σ (1 : Fin 2)) r) 0 2 = r :=
  ⟨(IsPinned.levelMap_levelMap (by decide) r).trans (IsPinned.levelMap_levelMap rfl r).symm,
    (IsPinned.levelMap_levelMap (by decide) r).trans (DimensionTwo.DualPart.edgeOf_self r),
    (IsPinned.levelMap_levelMap (by decide) r).trans (DimensionTwo.DualPart.edgeOf_self r),
    (IsPinned.levelMap_levelMap (by decide) r).trans (DimensionTwo.DualPart.edgeOf_self r),
    (IsPinned.levelMap_levelMap (by decide) r).trans (IsPinned.levelMap_levelMap rfl r).symm,
    (IsPinned.levelMap_levelMap (by decide) r).trans (DimensionTwo.DualPart.edgeOf_self r)⟩

end Doubles

section Rows

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {m : ℕ} {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e e' : LabelBicat hM m}
  {u u' : levelPoint (pinned (labelCells M m)) 0}

/-- Boundaries at two pins of the head are two sides of one pinned triangle. -/
theorem exists_headTriangle {H : e' ⟶ e} (hH : IsPinPath u' u H.edge) {a : LabelBicat hM m}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {x : levelPoint (pinned (labelCells M m)) 0} {Fa : e ⟶ a}
    {Fa' : e' ⟶ a} (hFa : IsBoundary W u κ x Fa.edge) (hFa' : IsBoundary W u' κ x Fa'.edge) :
    ∃ Δ, IsDoubled u' Fa.edge Δ ∧ edgeOf _ Δ 0 1 = H.edge ∧ edgeOf _ Δ 1 2 = Fa.edge ∧
      edgeOf _ Δ 0 2 = Fa'.edge := by
  obtain ⟨hT, hu⟩ := isDoubled_of_isPinPath hH
  obtain ⟨Δ, hΔ⟩ := exists_isDoubled hu (hFa.column 0)
  exact ⟨Δ, hΔ, hΔ.edges hT (hFa'.image.trans hFa.image.symm) (hFa.column 0) (hFa'.column 0)
    ((hFa'.column 1).trans (hFa.column 1).symm)⟩

/-- **Change of the pin of the head.** The pinned edge `H` between two pins of the head followed by
a boundary from one is the boundary from the other, up to one cell for each cut and pin, and these
cells carry the values from one pin to those from the other. -/
theorem exists_headChange {H : e' ⟶ e} (hH : IsPinPath u' u H.edge) :
    ∃ s : ∀ {a : LabelBicat hM m} {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
        {x : levelPoint (pinned (labelCells M m)) 0} {Fa : e ⟶ a} {Fa' : e' ⟶ a},
        IsBoundary W u κ x Fa.edge → IsBoundary W u' κ x Fa'.edge → (H ≫ Fa ≅ Fa'),
      ∀ {a b : LabelBicat hM m} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {R : a ⟶ b} {Fa : e ⟶ a}
        {Fb : e ⟶ b} {Fa' : e' ⟶ a} {Fb' : e' ⟶ b} {V : Fa ≫ R ⟶ Fb} {V' : Fa' ≫ R ⟶ Fb'}
        (hV : IsRowValue W u κ V) (hV' : IsRowValue W u' κ V'),
        H ◁ V ≫ (s hV.isBoundary.2 hV'.isBoundary.2).hom =
          (α_ H Fa R).inv ≫ (s hV.isBoundary.1 hV'.isBoundary.1).hom ▷ R ≫ V' := by
  obtain ⟨hT, hu⟩ := isDoubled_of_isPinPath hH
  refine ⟨fun {a κ x Fa Fa'} hFa hFa' ↦
    (isoOfCell (rowComp (h := isMarked_label hM m) (exists_headTriangle hH hFa hFa').choose_spec.2.1
      (exists_headTriangle hH hFa hFa').choose_spec.2.2.1
      (exists_headTriangle hH hFa hFa').choose_spec.2.2.2)).symm, ?_⟩
  intro a b κ R Fa Fb Fa' Fb' V V' hV hV'
  have hV₁ := hV.isBoundary.1
  have hV₂ := hV.isBoundary.2
  have hV'₁ := hV'.isBoundary.1
  have hV'₂ := hV'.isBoundary.2
  have hDa := (exists_headTriangle hH hV₁ hV'₁).choose_spec.1
  have hDb := (exists_headTriangle hH hV₂ hV'₂).choose_spec.1
  obtain ⟨ω, k, e₀, e₁, es, et, hb, rfl⟩ := hV
  obtain ⟨ω', k', e₀', e₁', es', et', hb', rfl⟩ := hV'
  obtain ⟨D, hD⟩ := exists_isDoubled hu (hb.triangle.column 0)
  obtain ⟨K, hK⟩ := exists_isDoubled hu (hb.square.column 0)
  obtain ⟨-, a₀, a₁, a₂⟩ :=
    (exists_headTriangle hH hV₁ hV'₁).choose_spec
  obtain ⟨-, b₀, b₁, b₂⟩ :=
    (exists_headTriangle hH hV₂ hV'₂).choose_spec
  refine triangleValue_headChange (h := isMarked_label hM m) (D := D) ?_ ?_ ?_ K ?_ ?_ ?_ ?_ ?_
    a₀ a₁ a₂ b₀ b₁ b₂ e₀ e₁ es et e₀' e₁' es' et'
  · exact (congrArg (faceAt · D) (by decide : SimplexCategory.mkOfLeComp (n := 3) 1 (1 ⊔ 2)
      (1 ⊔ 2 ⊔ 3) le_sup_left le_sup_left = SimplexCategory.δ (0 : Fin 4))).trans hD.faceAt_zero
  · refine (congrArg (faceAt · D) (by decide : SimplexCategory.mkOfLeComp (n := 3) 0 (0 ⊔ 2)
      (0 ⊔ 2 ⊔ 3) le_sup_left le_sup_left = SimplexCategory.δ (1 : Fin 4))).trans
        (hD.faceAt_one (hb'.triangle.image.trans hb.triangle.image.symm) (hb'.triangle.column 0)
          fun i hi ↦ (hb'.triangle.column i).trans (Eq.trans ?_ (hb.triangle.column i).symm))
    fin_cases i
    exacts [absurd rfl hi, rfl, rfl]
  · refine IsDoubled.unique ?_ hDa
    have h' := hD.face (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (3 : Fin 4)) (by decide)
      (by decide) (by decide)
    rw [show faceAt (SimplexCategory.δ (2 : Fin 3)) ω = Fa.edge from (congrArg (faceAt · ω)
      (by decide : SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left)).trans e₀] at h'
    exact (congrArg (IsDoubled u' Fa.edge) (congrArg (faceAt · D) (by decide :
      SimplexCategory.mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
        SimplexCategory.δ (3 : Fin 4)))).mpr h'
  · refine IsDoubled.unique (hK.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ?_
    have h' := hD.face (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (2 : Fin 4)) (by decide)
      (by decide) (by decide)
    rw [show faceAt (SimplexCategory.δ (1 : Fin 3)) ω =
      edgeSource (pinned (labelCells M m) _⦋1⦌) k from ((congrArg (faceAt · ω) (by decide :
        SimplexCategory.δ (1 : Fin 3) =
          SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left))).trans es.symm] at h'
    exact (congrArg (IsDoubled u' _) (congrArg (faceAt · D) (by decide :
      SimplexCategory.mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 3) le_sup_left le_sup_left =
        SimplexCategory.δ (2 : Fin 4)))).mpr h'
  · refine IsDoubled.unique (hK.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ?_
    exact (congrArg (IsDoubled u' · _) et.symm).mp hDb
  · exact hK.faceAt_zero
  · refine hK.faceAt_one (hb'.square.image.trans hb.square.image.symm) (hb'.square.column 0)
      fun i hi ↦ (hb'.square.column i).trans (Eq.trans ?_ (hb.square.column i).symm)
    fin_cases i
    exacts [absurd rfl hi, rfl]
  · refine (hK.first (hb.square.column 0) hT).trans ?_
    exact congrArg (rowAt · H.edge) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

/-- A row over a degenerate curve has an invertible value. -/
theorem IsRowValue.isIso_of_idle {a b : LabelBicat hM m} {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    {Fa : e ⟶ a} {Fb : e ⟶ b} {R : a ⟶ b} {V : Fa ≫ R ⟶ Fb}
    (hV : IsRowValue W u (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) V) : IsIso V := by
  obtain ⟨ω, k, e₀, e₁, es, et, hb, rfl⟩ := hV
  have hFb : IsBoundary W u κ (endOf R.edge) Fb.edge := by
    have h' := hb.target
    rw [cutsAt_cutsAt, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), cutsAt_id, et] at h'
    exact h'
  have hk : k = rowAt (SimplexCategory.σ (0 : Fin 1)) Fb.edge := by
    refine IsPinnedBox.unique hb.square ?_
    have h' := hFb.row (SimplexCategory.σ (0 : Fin 1))
      (α' := SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) (by decide)
      (x' := ![u, endOf R.edge]) (fun i ↦ rfl)
    rw [← cutsAt_cutsAt] at h'
    exact h'
  have hB := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2))
    (eqToHom (congrArg HoPoint.mk e₀) : (isMarked_label hM m).isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁) : (isMarked_label hM m).isPinned.Cell _ _)
  obtain ⟨hpq, he⟩ := edgeHom_idle (hZ := (isMarked_label hM m).isPinned.segal 1)
    (p := ⟨edgeOf _ ω 0 2⟩) (q := Fb.point) hk es et
  rw [he]
  unfold triangleValue
  exact (isoOfCell ((asIso (C := HoPoint ((isMarked_label hM m).isPinned.segal 1))
    (bracket (i := 0) (j := 1) (k := 2) (f := Fa) (g := R) _ _
      (eqToHom (congrArg HoPoint.mk e₀)) (eqToHom (congrArg HoPoint.mk e₁)))).symm ≪≫
    eqToIso hpq)).isIso_hom

variable {φ : forgetLast ⋙ F ⟶ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}

/-- Two pins over one cut are joined by a pinned row with an invertible value. -/
theorem exists_pinChangeRow (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    {x x' : levelPoint (pinned (labelCells M m)) 0} {a a' : LabelBicat hM m}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) κ)
    (hx' : imageAt (pinnedι _) x' = (curveCells φ m 0 0).app (op ⦋0⦌) κ)
    (ha : markOf (pinnedMark _) x = a.mark) (ha' : markOf (pinnedMark _) x' = a'.mark)
    {Fa : e ⟶ a} {Fa' : e ⟶ a'} (hFa : IsBoundary W u κ x Fa.edge)
    (hFa' : IsBoundary W u κ x' Fa'.edge) :
    ∃ (P : a' ⟶ a) (V : Fa' ≫ P ⟶ Fa), IsPinPath x' x P.edge ∧ IsInvertible P ∧
      IsRowValue W u (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) V ∧ IsIso V := by
  obtain ⟨P, P', i, j, hP, -⟩ :=
    exists_equivalence_of_pins (hrows := isSegalSpace_cells_row hM m)
      (hcols := isSegalSpace_cells_column hM m) (y := x') (y' := x) (hx'.trans hx.symm) ha' ha
  have hc : ∀ v : Fin 2, cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) = κ := fun v ↦ (cutsAt_cutsAt _ _ κ).trans
    ((congrArg (cutsAt · κ) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ))
  have hR : mapPoint (pinnedι _) P.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) :=
    hP.1.trans ((congrArg (levelMap _) hx').trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (SimplexCategory.σ 0) (𝟙 ⦋0⦌))))
  obtain ⟨V, hV⟩ := exists_isRowValue (Fa := Fa') (R := P) (Fb := Fa) hW hu hR
    (by rw [hc, show startOf P.edge = x' from hP.2.1]; exact hFa')
    (by rw [hc, show endOf P.edge = x from hP.2.2]; exact hFa)
  exact ⟨P, V, hP, ⟨P', i, j⟩, hV, hV.isIso_of_idle⟩

/-- **Change of the pins of the cuts.** For two rows over one curve the square with the rows
between the pins at the two cuts commutes as lax triangles under the head. -/
theorem IsRowValue.pinChange (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    {a a' b b' : LabelBicat hM m} {R : a ⟶ b} {R' : a' ⟶ b'} {Pa : a' ⟶ a} {Pb : b' ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    (hR' : mapPoint (pinnedι _) R'.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    (hPa : IsPinPath (startOf R'.edge) (startOf R.edge) Pa.edge)
    (hPb : IsPinPath (endOf R'.edge) (endOf R.edge) Pb.edge) {Fa : e ⟶ a} {Fa' : e ⟶ a'}
    {Fb : e ⟶ b} {Fb' : e ⟶ b'} {V : Fa ≫ R ⟶ Fb} {V' : Fa' ≫ R' ⟶ Fb'}
    {Va : Fa' ≫ Pa ⟶ Fa} {Vb : Fb' ≫ Pb ⟶ Fb} (hV : IsRowValue W u κ V)
    (hV' : IsRowValue W u κ V')
    (hVa : IsRowValue W u
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) Va)
    (hVb : IsRowValue W u
      (cutsAt (SimplexCategory.σ (0 : Fin 1)) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ)) Vb) :
    BicatCoslice.homMk (X := (⟨a', Fa'⟩ : BicatCoslice e)) (Y := ⟨b', Fb'⟩) R' V' ≫
        BicatCoslice.homMk (X := (⟨b', Fb'⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) Pb Vb =
      BicatCoslice.homMk (X := (⟨a', Fa'⟩ : BicatCoslice e)) (Y := ⟨a, Fa⟩) Pa Va ≫
        BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V := by
  have hmap : ∀ i : Fin 2, levelMap (W := labelCells M m) (SimplexCategory.σ i)
      ((curveCells φ m 1 0).app (op ⦋0⦌) κ) =
      (curveCells φ m 2 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ i) κ) := fun i ↦
    congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (SimplexCategory.σ i) (𝟙 ⦋0⦌))
  obtain ⟨d₀₁, d₁₂, d₀₂, -⟩ := edgeOf_degenerate_triangle (mapPoint (pinnedι _) R.edge)
  obtain ⟨-, -, -, c₀₁, c₁₂, c₀₂⟩ := edgeOf_degenerate_triangle (mapPoint (pinnedι _) R'.edge)
  have hRR : mapPoint (pinnedι _) R'.edge = mapPoint (pinnedι _) R.edge := hR'.trans hR.symm
  -- the triangles on the pins
  obtain ⟨P₁, hP₁, f₁, g₁, s₁, t₁⟩ := exists_pinned_triangle
    (levelMap (SimplexCategory.σ (0 : Fin 2)) (mapPoint (pinnedι _) R.edge)) (r₀ := Pa.edge)
    (r₁ := R.edge)
    (hPa.1.trans ((congrArg (levelMap _) ((levelMap_mapPoint _ _ _).symm.trans
      (congrArg (levelMap _) hRR))).trans d₀₁.symm))
    d₁₂.symm hPa.2.2
  obtain ⟨P₂, hP₂, f₂, g₂, s₂, t₂⟩ := exists_pinned_triangle
    (levelMap (SimplexCategory.σ (1 : Fin 2)) (mapPoint (pinnedι _) R'.edge)) (r₀ := R'.edge)
    (r₁ := Pb.edge) c₀₁.symm
    (hPb.1.trans ((congrArg (levelMap _) (levelMap_mapPoint _ _ _).symm).trans c₁₂.symm))
    hPb.2.1.symm
  -- the long row
  let l : a' ⟶ b := ⟨edgeOf _ P₁ 0 2,
    (congrArg (markOf _) (s₁.trans hPa.2.1)).trans R'.start_eq,
    (congrArg (markOf _) t₁).trans R.end_eq⟩
  have hl : mapPoint (pinnedι _) l.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ :=
    (IsPinned.mapPoint_edgeOf _ P₁ 0 2).trans ((congrArg (edgeOf _ · 0 2) hP₁).trans
      (d₀₂.trans hR))
  have hl₂ : edgeOf _ P₂ 0 2 = l.edge :=
    pinned_edge_ext (((IsPinned.mapPoint_edgeOf _ P₂ 0 2).trans ((congrArg (edgeOf _ · 0 2)
      hP₂).trans (c₀₂.trans hR'))).trans hl.symm) (s₂.trans (s₁.trans hPa.2.1).symm)
      ((t₂.trans hPb.2.2).trans t₁.symm)
  obtain ⟨Vl, hVl⟩ := exists_isRowValue (Fa := Fa') (R := l) (Fb := Fb) hW hu hl
    ((s₁.trans hPa.2.1).symm ▸ hV'.isBoundary.1) (t₁.symm ▸ hV.isBoundary.2)
  have cut : ∀ {p : SimplexCategory} {α : p ⟶ ⦋2⦌} {i : Fin 2} {β : p ⟶ ⦋1⦌},
      α ≫ SimplexCategory.σ i = β → cutsAt α (cutsAt (SimplexCategory.σ i) κ) = cutsAt β κ :=
    fun h ↦ (cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) h)
  have h₁ := IsRowValue.comp hW hu (hP₁.trans ((congrArg (levelMap _) hR).trans (hmap 0))) f₁ g₁
    (l := l) rfl (F₁ := Fa) (Vf := Va) (Vg := V) (Vl := Vl)
    (by rw [cutsAt_cutsAt] at hVa
        rw [cut (β := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)]
        exact hVa)
    (by rw [cut (β := 𝟙 _) (by decide), cutsAt_id]; exact hV)
    (by rw [cut (β := 𝟙 _) (by decide), cutsAt_id]; exact hVl)
  have h₂ := IsRowValue.comp hW hu (hP₂.trans ((congrArg (levelMap _) hR').trans (hmap 1))) f₂ g₂
    (l := l) hl₂ (F₁ := Fb') (Vf := V') (Vg := Vb) (Vl := Vl)
    (by rw [cut (β := 𝟙 _) (by decide), cutsAt_id]; exact hV')
    (by rw [cutsAt_cutsAt] at hVb
        rw [cut (β := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (by decide)]
        exact hVb)
    (by rw [cut (β := 𝟙 _) (by decide), cutsAt_id]; exact hVl)
  rw [BicatCoslice.homMk_comp, BicatCoslice.homMk_comp]
  exact (BicatCoslice.homMk_eq _ h₂.symm).symm.trans (BicatCoslice.homMk_eq _ h₁.symm)

end Rows

end FusionFieldTheory.Extension
