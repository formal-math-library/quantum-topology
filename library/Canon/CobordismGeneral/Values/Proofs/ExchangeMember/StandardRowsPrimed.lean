import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Splits
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.StandardPoints
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts

/-!
# The member of the exchange at minus one, split at a triple

The parts of the member at the parameter `-1` are the values of three rows with the second handle,
of a split of its handle and of the row after it at all four vertices of the first direction, and
of a split of the row before it at the second cut.  The only inputs are the components of the
marks of the two ends.

## Main definitions

* `CobordismGeneral.Exchange.primedRows`, `primedAfter`, `primedBefore`: the values.

## Main results

* `CobordismGeneral.Exchange.π₀_mk_primedBefore_fst`: the row before the handle.
* `CobordismGeneral.Exchange.π₀_mk_primedRows_fst`: the factor beside the handle.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open CobordismLow CobordismGeneral.Generation CobordismGeneral.Sites
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (lastThree)

noncomputable section

namespace CobordismGeneral.Exchange

variable {j c : ℕ} {hc : c ≤ j + 1} {B₀ : FramingSpace (c + 2) (j + 3)}
  (hB : ∀ i l, B₀.1 i ⬝ᵥ B₀.1 l = if i = l then 1 else 0) {Z : Local.Diagram (j + 3)}
  (yv : (criticalSub (n := j + 2) (CriticalData.IsInFiltration (c + 2))).toDiagram ⟶ Z)
  (hW : IsTripleSegal (diagramTriple (lastThree j ⋙ Z)))
  {o : Bool → Objects (diagramTriple (lastThree j ⋙ Z))}
  (ho : ∀ s, (exchangeObjects hc B₀).object yv s = o s)

variable (hc B₀) in
/-- The sheet of the member at `-1`. -/
abbrev primedSheet : Sheet (exchangeObjects hc B₀) PUnit.{1} 3 3 1 :=
  memberSheet hc B₀ (-1) abs_neg_one_le

include hB

/-- The second handle. -/
theorem isPiece_primedHandle :
    (primedSheet hc B₀).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2) (𝟙 ⦋1⦌) :=
  (isPiece_member_middle_right hB abs_neg_one_le).1

/-- The column of the handle in three parts. -/
theorem isPiece_primedColumn (v : Fin 2) :
    (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌)
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 2] v)) (𝟙 ⦋1⦌) :=
  isPiece_member_column hB (Or.inr rfl) (by fin_cases v <;> simp)

/-- The row of the handle in three parts. -/
theorem isPiece_primedIdle :
    (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  (isPiece_member_middle_right hB abs_neg_one_le).2

/-- The row before the handle cut at the second cut. -/
theorem isPiece_primedBefore :
    (primedSheet hc B₀).IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 0 1) (𝟙 ⦋1⦌) :=
  isPiece_member_before_right hB abs_neg_one_le

/-- The rows of the member over the two ends. -/
theorem isPiece_primedWhole :
    (primedSheet hc B₀).IsPiece (between (m := 3) 0 3) (𝟙 ⦋3⦌) (𝟙 ⦋1⦌) :=
  isPiece_member_whole hB (Or.inr rfl)

/-- The row after the handle in three parts. -/
theorem isPiece_primedAfter :
    (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌) :=
  isPiece_member_after hB (Or.inr rfl)

include ho

omit hB in
/-- The objects at the vertices of the three. -/
theorem object_triple (i : Fin 4) :
    (exchangeObjects hc B₀).object yv (exchangeAbove (i : ℕ)) =
      ![o true, o false, o true, o false] i := by
  rw [ho]
  fin_cases i <;> rfl

omit hB in
/-- The objects at the vertices of the second handle. -/
theorem object_primedHandle (i : Fin 3) :
    (exchangeObjects hc B₀).object yv
      (exchangeAbove ((SimplexCategory.δ (2 : Fin 4)).toOrderHom i : ℕ)) =
        ![o true, o false, o false] i := by
  rw [ho]
  fin_cases i <;> rfl

omit hB in
/-- The objects at the vertices of the cut row before the handle. -/
theorem object_primedBefore (i : Fin 3) :
    (exchangeObjects hc B₀).object yv
      (exchangeAbove ((SimplexCategory.δ (1 : Fin 4)).toOrderHom i : ℕ)) =
        ![o true, o true, o false] i := by
  rw [ho]
  fin_cases i <;> rfl

omit hB in
/-- The objects at the ends. -/
theorem object_ends (i : Fin 2) :
    (exchangeObjects hc B₀).object yv
      (exchangeAbove ((between (m := 3) 0 3).toOrderHom i : ℕ)) = ![o true, o false] i := by
  rw [ho]
  fin_cases i <;> rfl

omit hB ho in
/-- A part of the member whose last strips are all one is idle in the last direction. -/
theorem π₀_mk_eq_rowAt_of_const {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {v : Fin 2}
    (h : (primedSheet hc B₀).IsPiece f g (𝟙 ⦋1⦌))
    (hv : (primedSheet hc B₀).IsPiece f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))
    {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, (exchangeObjects hc B₀).object yv (exchangeAbove (f.toOrderHom i : ℕ)) = mk i)
    (heq : ∀ h' : (primedSheet hc B₀).IsPiece f g
        (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v),
      SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) =
        SSet.π₀.mk (Sheet.point yv h' PUnit.unit hmk)) :
    SSet.π₀.mk (Sheet.point yv h PUnit.unit hmk) = SSet.π₀.mk
      (rowAt (SimplexCategory.σ (0 : Fin 1)) (Sheet.point yv hv PUnit.unit hmk)) := by
  have h' : (primedSheet hc B₀).IsPiece f g
      (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v) := by
    simpa only [Category.id_comp] using hv.comp (𝟙 _) (𝟙 _) (SimplexCategory.σ (0 : Fin 1))
  exact (heq h').trans (congrArg SSet.π₀.mk (Sheet.rowAt_point yv hv PUnit.unit hmk _ h').symm)

/-- The outer rows of the member are idle in the last direction. -/
theorem π₀_mk_primedWhole_face (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    ∃ u : levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
        (edgeShape (o true) (o false))) 1,
      SSet.π₀.mk (faceAt (between i.castSucc i.succ (Fin.castSucc_le_succ i))
        (Sheet.point yv (isPiece_primedWhole hB) PUnit.unit (object_ends yv ho))) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  have hr : (primedSheet hc B₀).IsPiece (between (m := 3) 0 3)
      (between i.castSucc i.succ (Fin.castSucc_le_succ i)) (𝟙 ⦋1⦌) := by
    simpa only [Category.id_comp, Category.comp_id] using (isPiece_primedWhole hB).comp (𝟙 _)
      (between i.castSucc i.succ (Fin.castSucc_le_succ i)) (𝟙 _)
  have hr₀ : (primedSheet hc B₀).IsPiece (between (m := 3) 0 3)
      (between i.castSucc i.succ (Fin.castSucc_le_succ i))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    simpa only [Category.id_comp, Category.comp_id] using
      hr.comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  refine ⟨Sheet.point yv hr₀ PUnit.unit (object_ends yv ho), ?_⟩
  refine (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv (isPiece_primedWhole hB) PUnit.unit
    (object_ends yv ho) _ (g := 𝟙 _) (by rwa [Category.comp_id])).trans
      (Sheet.point_congr yv _ PUnit.unit _ hr rfl (Category.comp_id _) rfl
        (object_ends yv ho)))).trans ?_
  refine π₀_mk_eq_rowAt_of_const yv hr hr₀ (object_ends yv ho) fun h' ↦
    π₀_mk_point_slide_full yv hB (Or.inr rfl) hr h' (fun v hv ↦ ?_) (Or.inl rfl) (Or.inr ?_)
      (object_ends yv ho)
  · exact absurd hv ((show ∀ u : Fin 2, ¬((between (m := 3) 0 3).toOrderHom u = 1 ∨
      (between (m := 3) 0 3).toOrderHom u = 2) by decide) v)
  · rcases hi with rfl | rfl
    exacts [Or.inr (Or.inl ⟨by decide, by decide⟩), Or.inl ⟨by decide, by decide⟩]

section Rows

variable {a : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  {b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o false) (o false))}
  {d : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW (o true) (o false) (o false)) a b d)

/-- **The three rows of the member at `-1`.** -/
def primedRows : RawRows w where
  member := Sheet.point yv (isPiece_primedWhole hB) PUnit.unit (object_ends yv ho)
  handle := Sheet.point yv (isPiece_primedHandle hB) PUnit.unit (object_primedHandle yv ho)
  middle := by
    have h : (primedSheet hc B₀).IsPiece (between (m := 3) 0 3) (between (m := 3) 1 2) (𝟙 ⦋1⦌) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedWhole hB).comp (𝟙 _) (between (m := 3) 1 2) (𝟙 _)
    have e : ChainShape.Hom.index (pairShape hW (o true) (o false) (o false)).compMap ≫
        SimplexCategory.δ (2 : Fin 4) = between (m := 3) 0 3 := by
      ext i; fin_cases i <;> rfl
    refine ((Sheet.faceAt_point yv (isPiece_primedWhole hB) PUnit.unit
      (object_ends yv ho) _ (g := 𝟙 _) (by rwa [Category.comp_id])).trans
        (Sheet.point_congr yv _ PUnit.unit _ h rfl (Category.comp_id _) rfl
          (object_ends yv ho))).trans ?_
    refine ((Sheet.imageAt_point yv (isPiece_primedHandle hB) PUnit.unit _
      (pairShape hW (o true) (o false) (o false)).compMap (e ▸ h)
        (e ▸ object_ends yv ho)).trans
      (Sheet.point_congr yv _ PUnit.unit _ h e rfl rfl (object_ends yv ho))).symm
  regular i hi := π₀_mk_primedWhole_face hB yv ho i (by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi)

/-- **The factor beside the second handle** is idle in the last direction. -/
theorem π₀_mk_primedRows_fst :
    ∃ o' : levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
        (edgeShape (o true) (o false))) 1,
      SSet.π₀.mk (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
        (pairShape hW (o true) (o false) (o false)).fstMap) (primedRows hB yv hW ho w).handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o') := by
  have e : ChainShape.Hom.index (pairShape hW (o true) (o false) (o false)).fstMap ≫
      SimplexCategory.δ (2 : Fin 4) = between (m := 3) 0 1 := by
    ext i; fin_cases i <;> rfl
  have h : (primedSheet hc B₀).IsPiece (between (m := 3) 0 1) (between (m := 3) 1 2) (𝟙 ⦋1⦌) := by
    have e' : between (m := 2) 0 1 ≫ SimplexCategory.δ (2 : Fin 4) = between (m := 3) 0 1 := by
      decide
    simpa only [e', Category.id_comp] using
      (isPiece_primedHandle hB).comp (between (m := 2) 0 1) (𝟙 _) (𝟙 _)
  have h₀ : (primedSheet hc B₀).IsPiece (between (m := 3) 0 1) (between (m := 3) 1 2)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    simpa only [Category.id_comp, Category.comp_id] using
      h.comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have hmk : ∀ i : Fin 2, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((between (m := 3) 0 1).toOrderHom i : ℕ)) = ![o true, o false] i := fun i ↦ by
    rw [ho]
    fin_cases i <;> rfl
  refine ⟨Sheet.point yv h₀ PUnit.unit hmk, ?_⟩
  refine (congrArg SSet.π₀.mk ((Sheet.imageAt_point yv (isPiece_primedHandle hB) PUnit.unit _
    (pairShape hW (o true) (o false) (o false)).fstMap (e ▸ h) (e ▸ hmk)).trans
      (Sheet.point_congr yv _ PUnit.unit _ h e rfl rfl hmk))).trans ?_
  refine π₀_mk_eq_rowAt_of_const yv h h₀ hmk fun h' ↦
    π₀_mk_point_slide_full yv hB (Or.inr rfl) h h' (fun v hv ↦ ?_) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))) hmk
  fin_cases v
  · exact absurd hv (by decide)
  · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide, by decide⟩

/-- The row after the handle in three parts is idle in the middle direction. -/
theorem π₀_mk_primedAfter :
    ∃ u, SSet.π₀.mk
        (Sheet.point yv (isPiece_primedAfter hB) PUnit.unit (object_triple yv ho)) =
      SSet.π₀.mk (faceAt (SimplexCategory.σ (0 : Fin 1)) u) := by
  have hv : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (𝟙 ⦋1⦌) :=
    isPiece_primedColumn hB 1
  refine ⟨Sheet.point yv hv PUnit.unit (object_triple yv ho), ?_⟩
  refine π₀_mk_eq_faceAt_of_const yv hv fun h' ↦
    π₀_mk_point_slide_full yv hB (Or.inr rfl) _ h' (fun v hv' ↦ ?_)
      (Or.inr (Or.inl ⟨by decide, by decide⟩)) (Or.inl rfl) _
  fin_cases v <;> simp at hv'
  exacts [Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide, by decide⟩,
    Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨by decide, by decide⟩⟩]

variable (x₃ : ShapeBicat (isSegalFamily_chainFibre hW)
  (tripleShape hW (o true) (o false) (o true) (o false)).shape)

/-- **The handle of the member at `-1` and the row after it split at all four vertices.** -/
def primedAfter
    (hx₃ : ∀ h : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌),
      SSet.π₀.mk (Sheet.point yv h PUnit.unit (object_triple yv ho)) =
        SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) x₃.mark)) :
    SplitAfter (primedRows hB yv hW ho w)
      (tripleShape hW (o true) (o false) (o true) (o false)).outerRight 0 x₃ where
  column v := Sheet.point yv (isPiece_primedColumn hB v) PUnit.unit (object_triple yv ho)
  image_column v := by
    have h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (2 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 2] v)) (𝟙 ⦋1⦌) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedColumn hB v).comp (SimplexCategory.δ (2 : Fin 4)) (𝟙 _) (𝟙 _)
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ between (m := 3) 1 2 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 2] v) := by fin_cases v <;> decide
    refine ((Sheet.imageAt_point yv (isPiece_primedColumn hB v) PUnit.unit _
      (tripleShape hW (o true) (o false) (o true) (o false)).outerRight (f := 𝟙 _)
      (by rwa [Category.comp_id]) (object_primedHandle yv ho)).trans
        (Sheet.point_congr yv _ PUnit.unit _ h (Category.comp_id _) rfl rfl
          (object_primedHandle yv ho))).trans ?_
    exact ((Sheet.faceAt_point yv (isPiece_primedHandle hB) PUnit.unit
      (object_primedHandle yv ho) _ (e ▸ h)).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl e rfl
        (object_primedHandle yv ho))).symm
  idle := Sheet.point yv (isPiece_primedIdle hB) PUnit.unit (object_triple yv ho)
  columnAt_idle v := by
    have h : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 2] v)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedColumn hB v).comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ between (m := 3) 1 2 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 2] v) := by fin_cases v <;> decide
    refine ((Sheet.faceAt_point yv (isPiece_primedIdle hB) PUnit.unit (object_triple yv ho) _
      (e ▸ h)).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl e rfl
        (object_triple yv ho))).trans ?_
    exact ((Sheet.rowAt_point yv (isPiece_primedColumn hB v) PUnit.unit (object_triple yv ho) _
      (k := 𝟙 _) (by rwa [Category.comp_id])).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl rfl
        (Category.comp_id _) (object_triple yv ho))).symm
  image_idle := by
    have h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedIdle hB).comp (SimplexCategory.δ (2 : Fin 4)) (𝟙 _) (𝟙 _)
    refine ((Sheet.imageAt_point yv (isPiece_primedIdle hB) PUnit.unit _
      (tripleShape hW (o true) (o false) (o true) (o false)).outerRight (f := 𝟙 _)
      (by rwa [Category.comp_id]) (object_primedHandle yv ho)).trans
        (Sheet.point_congr yv _ PUnit.unit _ h (Category.comp_id _) rfl rfl
          (object_primedHandle yv ho))).trans ?_
    exact ((Sheet.rowAt_point yv (isPiece_primedHandle hB) PUnit.unit (object_primedHandle yv ho)
      _ (k := 𝟙 _) (by rwa [Category.comp_id])).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl rfl
        (Category.comp_id _) (object_primedHandle yv ho))).symm
  π₀_idle := by
    have hc₂ : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (𝟙 ⦋1⦌) :=
      isPiece_primedColumn hB 1
    have hv : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      simpa only [Category.id_comp, Category.comp_id] using
        hc₂.comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    exact ⟨Sheet.point yv hv PUnit.unit (object_triple yv ho),
      π₀_mk_idle_right yv hB abs_neg_one_le _ (isPiece_primedIdle hB) hv⟩
  after := Sheet.point yv (isPiece_primedAfter hB) PUnit.unit (object_triple yv ho)
  columnAt_after := by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ between (m := 3) 2 3 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ 2 := by decide
    exact (Sheet.faceAt_point yv (isPiece_primedAfter hB) PUnit.unit (object_triple yv ho) _
      (e ▸ isPiece_primedColumn hB 1)).trans (Sheet.point_congr yv _ PUnit.unit _
        (isPiece_primedColumn hB 1) rfl e rfl (object_triple yv ho))
  image_after := by
    have h : (primedSheet hc B₀).IsPiece (between (m := 3) 0 3) (between (m := 3) 2 3)
        (𝟙 ⦋1⦌) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedWhole hB).comp (𝟙 _) (between (m := 3) 2 3) (𝟙 _)
    have e : ChainShape.Hom.index
          ((tripleShape hW (o true) (o false) (o true) (o false)).outerRight ≫
        (pairShape hW (o true) (o false) (o false)).compMap) ≫ 𝟙 _ = between (m := 3) 0 3 := by
      ext i; fin_cases i <;> rfl
    refine ((Sheet.imageAt_point yv (isPiece_primedAfter hB) PUnit.unit _
      ((tripleShape hW (o true) (o false) (o true) (o false)).outerRight ≫
        (pairShape hW (o true) (o false) (o false)).compMap) (f := 𝟙 _) (e ▸ h)
      (e ▸ object_ends yv ho)).trans
        (Sheet.point_congr yv _ PUnit.unit _ h e rfl rfl (object_ends yv ho))).trans ?_
    exact ((Sheet.faceAt_point yv (isPiece_primedWhole hB) PUnit.unit
      (object_ends yv ho) _ (g := 𝟙 _) (by rwa [Category.comp_id])).trans
        (Sheet.point_congr yv _ PUnit.unit _ h rfl (Category.comp_id _) rfl
          (object_ends yv ho))).symm
  π₀_after := π₀_mk_primedAfter hB yv ho
  π₀_end := by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ between (m := 3) 2 3 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 := by decide
    have h : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌) := by
      simpa only [e, Category.id_comp, Category.comp_id] using
        (isPiece_primedAfter hB).comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _)
    exact (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv (isPiece_primedAfter hB) PUnit.unit
      (object_triple yv ho) _ (e ▸ h)).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl e rfl
        (object_triple yv ho)))).trans (hx₃ h)

variable {a₀ : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o true))}
  {b₀ : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  {d₀ : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape (o true) (o false))}
  (w₀ : CompObj (isSegalFamily_chainFibre hW) (pairShape hW (o true) (o true) (o false)) a₀ b₀ d₀)
  {x₃}
  (hx₃ : ∀ h : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (𝟙 ⦋1⦌),
    SSet.π₀.mk (Sheet.point yv h PUnit.unit (object_triple yv ho)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) x₃.mark))
  (hw₀ : ∀ h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (1 : Fin 4))
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋1⦌),
    SSet.π₀.mk (Sheet.point yv h PUnit.unit (object_primedBefore yv ho)) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) w₀.pair.mark))

/-- **The row before the handle of the member at `-1` split at the second cut.** -/
def primedBefore : SplitBefore (primedAfter hB yv hW ho w x₃ hx₃)
    (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft w₀ where
  square := Sheet.point yv (isPiece_primedBefore hB) PUnit.unit (object_primedBefore yv ho)
  columnAt_square := by
    have hc₁ : (primedSheet hc B₀).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (𝟙 ⦋1⦌) :=
      isPiece_primedColumn hB 0
    have h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (1 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (𝟙 ⦋1⦌) := by
      simpa only [Category.id_comp, Category.comp_id] using
        hc₁.comp (SimplexCategory.δ (1 : Fin 4)) (𝟙 _) (𝟙 _)
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ between (m := 3) 0 1 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 := by decide
    refine ((Sheet.faceAt_point yv (isPiece_primedBefore hB) PUnit.unit
      (object_primedBefore yv ho) _ (e ▸ h)).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl e rfl
        (object_primedBefore yv ho))).trans ?_
    exact ((Sheet.imageAt_point yv (isPiece_primedColumn hB 0) PUnit.unit _
      (tripleShape hW (o true) (o false) (o true) (o false)).outerLeft (f := 𝟙 _)
      (by rwa [Category.comp_id]) (object_primedBefore yv ho)).trans
        (Sheet.point_congr yv _ PUnit.unit _ h (Category.comp_id _) rfl rfl
          (object_primedBefore yv ho))).symm
  image_square := by
    have h : (primedSheet hc B₀).IsPiece (between (m := 3) 0 3) (between (m := 3) 0 1)
        (𝟙 ⦋1⦌) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (isPiece_primedWhole hB).comp (𝟙 _) (between (m := 3) 0 1) (𝟙 _)
    have e : ChainShape.Hom.index (pairShape hW (o true) (o true) (o false)).compMap ≫
        SimplexCategory.δ (1 : Fin 4) = between (m := 3) 0 3 := by
      ext i; fin_cases i <;> rfl
    refine ((Sheet.imageAt_point yv (isPiece_primedBefore hB) PUnit.unit _
      (pairShape hW (o true) (o true) (o false)).compMap (e ▸ h) (e ▸ object_ends yv ho)).trans
        (Sheet.point_congr yv _ PUnit.unit _ h e rfl rfl (object_ends yv ho))).trans ?_
    exact ((Sheet.faceAt_point yv (isPiece_primedWhole hB) PUnit.unit
      (object_ends yv ho) _ (g := 𝟙 _) (by rwa [Category.comp_id])).trans
        (Sheet.point_congr yv _ PUnit.unit _ h rfl (Category.comp_id _) rfl
          (object_ends yv ho))).symm
  π₀_start := by
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ between (m := 3) 0 1 =
        SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 := by decide
    have h : (primedSheet hc B₀).IsPiece (SimplexCategory.δ (1 : Fin 4))
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (𝟙 ⦋1⦌) := by
      simpa only [e, Category.id_comp, Category.comp_id] using
        (isPiece_primedBefore hB).comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
    exact (congrArg SSet.π₀.mk ((Sheet.faceAt_point yv (isPiece_primedBefore hB) PUnit.unit
      (object_primedBefore yv ho) _ (e ▸ h)).trans (Sheet.point_congr yv _ PUnit.unit _ h rfl e rfl
        (object_primedBefore yv ho)))).trans (hw₀ h)

/-- **The source of the row before the handle beside the cut** is idle in the middle direction. -/
theorem π₀_mk_primedBefore_fst :
    ∃ a₁ : levelPoint ((chainFibre (diagramTriple (lastThree j ⋙ Z))).obj
        (edgeShape (o true) (o false))) 0,
      SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
          (pairShape hW (o true) (o true) (o false)).sndMap)
          (primedBefore hB yv hW ho w w₀ hx₃ hw₀).square)) =
        SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₁) := by
  have e' : between (m := 2) 1 2 ≫ SimplexCategory.δ (1 : Fin 4) = between (m := 3) 2 3 := by
    decide
  have h : (primedSheet hc B₀).IsPiece (between (m := 3) 2 3) (between (m := 3) 0 1) (𝟙 ⦋1⦌) := by
    simpa only [e', Category.id_comp] using
      (isPiece_primedBefore hB).comp (between (m := 2) 1 2) (𝟙 _) (𝟙 _)
  have h₀ : (primedSheet hc B₀).IsPiece (between (m := 3) 2 3) (between (m := 3) 0 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    simpa only [Category.id_comp, Category.comp_id] using
      h.comp (𝟙 _) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have ev : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ between (m := 3) 0 1 =
      SimplexCategory.const ⦋0⦌ ⦋3⦌ 0 := by decide
  have hv : (primedSheet hc B₀).IsPiece (between (m := 3) 2 3) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    simpa only [ev, Category.id_comp] using
      h₀.comp (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _)
  have hmk : ∀ i : Fin 2, (exchangeObjects hc B₀).object yv
      (exchangeAbove ((between (m := 3) 2 3).toOrderHom i : ℕ)) = ![o true, o false] i := fun i ↦ by
    rw [ho]
    fin_cases i <;> rfl
  have e : ChainShape.Hom.index (pairShape hW (o true) (o true) (o false)).sndMap ≫
      SimplexCategory.δ (1 : Fin 4) = between (m := 3) 2 3 := by
    ext i; fin_cases i <;> rfl
  refine ⟨Sheet.point yv hv PUnit.unit hmk, ?_⟩
  have eq₁ : edgeSource _ (imageAt ((chainFibre (diagramTriple (lastThree j ⋙ Z))).map
      (pairShape hW (o true) (o true) (o false)).sndMap)
      (primedBefore hB yv hW ho w w₀ hx₃ hw₀).square) = Sheet.point yv h₀ PUnit.unit hmk :=
    (congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      ((Sheet.imageAt_point yv (isPiece_primedBefore hB) PUnit.unit _
        (pairShape hW (o true) (o true) (o false)).sndMap (e ▸ h) (e ▸ hmk)).trans
          (Sheet.point_congr yv _ PUnit.unit _ h e rfl rfl hmk))).trans
      ((Sheet.rowAt_point yv h PUnit.unit hmk _ (k := 𝟙 _) (by rwa [Category.comp_id])).trans
        (Sheet.point_congr yv _ PUnit.unit _ h₀ rfl rfl (Category.comp_id _) hmk))
  refine (congrArg SSet.π₀.mk eq₁).trans (π₀_mk_eq_faceAt_of_const yv hv fun h' ↦
    π₀_mk_point_slide_full yv hB (Or.inr rfl) h₀ h' (fun v hv' ↦ ?_) ?_ (Or.inl rfl) hmk)
  · fin_cases v
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨by decide, by decide⟩⟩
    · exact absurd hv' (by decide)
  · exact Or.inr (Or.inr ⟨⟨by decide, by decide⟩, Or.inr ⟨rfl, by decide⟩⟩)

end Rows

end CobordismGeneral.Exchange
