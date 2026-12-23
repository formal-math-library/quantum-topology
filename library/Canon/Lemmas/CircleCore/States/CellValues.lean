/-
The values of single bordisms under a field theory.
-/
import Canon.Lemmas.CircleCore.Insertion.States
import Canon.Lemmas.CircleCore.Insertion.Sheets
import Canon.Lemmas.CircleCore.States.ColouredLines

/-!
# The values of single bordisms

A field theory sends tuples of framed bordisms to cells. Here are the faces of these cells, and the
values of empty tuples, of plain sheets and of bordisms between lines.

## Main definitions

* `AdditionalLemmas.CircleCore.cellValue`: the value of a tuple of bordisms.

## Main results

* `AdditionalLemmas.CircleCore.face_cellValue`: its faces.
* `AdditionalLemmas.CircleCore.cellValue_eq_unitObj`, `AdditionalLemmas.CircleCore.IsPlain.cellValue_eq`:
  empty tuples and plain sheets.
* `AdditionalLemmas.CircleCore.LiesBetween.cellValue_eq`: bordisms between lines.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {m m' a a' b b' : ℕ}

variable (f) in
/-- The value of a tuple of bordisms. -/
def cellValue (T : BordFamily m a b 0) : Cell R m a b :=
  objMap ((gridsHom f).app (gridObj m a b)) T

theorem face_cellValue (T : BordFamily m a b 0) (t : gridObj m a b ⟶ gridObj m' a' b') :
    (cellValue f T).face t = cellValue f (objMap ((grids (PBordFrGamma 3 3)).map t) T) :=
  (congrArg (fun g => objMap g T) ((gridsHom f).naturality t)).symm

theorem face_cellValue_column (T : BordFamily m a b 0) (α : ⦋a'⦌ ⟶ ⦋a⦌)
    {s : gridObj m a b ⟶ gridObj m a' b} (hs : s = 𝟙 _ ×ₘ α.op ×ₘ 𝟙 _ := by exact gridObj_hom_ext) :
    (cellValue f T).face s = cellValue f (StableStrTuple.reindex (columnMap α b) T) := by
  subst hs
  exact (face_cellValue T _).trans
    (congrArg (fun g => cellValue f (objMap g T)) (grids_map_first m α.op (op ⦋b⦌)))

theorem face_cellValue_level (T : BordFamily m a b 0) (β : ⦋b'⦌ ⟶ ⦋b⦌)
    {s : gridObj m a b ⟶ gridObj m a b'} (hs : s = 𝟙 _ ×ₘ 𝟙 _ ×ₘ β.op := by exact gridObj_hom_ext) :
    (cellValue f T).face s = cellValue f (StableStrTuple.reindex (levelMap a β) T) := by
  subst hs
  exact (face_cellValue T _).trans
    (congrArg (fun g => cellValue f (objMap g T)) (grids_map_second m (op ⦋a⦌) β.op))

theorem face_cellValue_label (T : BordFamily m a b 0) (γ : @Quiver.Hom SegalGamma _ m m')
    {s : gridObj m a b ⟶ gridObj m' a b} (hs : s = γ ×ₘ 𝟙 _ ×ₘ 𝟙 _ := by exact gridObj_hom_ext) :
    (cellValue f T).face s = cellValue f (StableStrTuple.gamma γ.hom.toFun T) := by
  subst hs
  exact (face_cellValue T _).trans
    (congrArg (fun g => cellValue f (objMap g T)) (grids_map_label γ (op ⦋a⦌) (op ⦋b⦌)))

/-- Cells with a common face have common faces of faces. -/
theorem Cell.face_face_congr {m₁ a₁ b₁ m₂ a₂ b₂ m₃ a₃ b₃ m₄ a₄ b₄ : ℕ} {p : Cell R m a b}
    {q : Cell R m' a' b'} {u : gridObj m a b ⟶ gridObj m₁ a₁ b₁}
    {u' : gridObj m' a' b' ⟶ gridObj m₁ a₁ b₁} (h : p.face u = q.face u')
    (v : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂) {s : gridObj m a b ⟶ gridObj m₃ a₃ b₃}
    {t : gridObj m₃ a₃ b₃ ⟶ gridObj m₂ a₂ b₂} {s' : gridObj m' a' b' ⟶ gridObj m₄ a₄ b₄}
    {t' : gridObj m₄ a₄ b₄ ⟶ gridObj m₂ a₂ b₂} (e : s ≫ t = u ≫ v := by exact gridObj_hom_ext)
    (e' : s' ≫ t' = u' ≫ v := by exact gridObj_hom_ext) :
    (p.face s).face t = (q.face s').face t' := by
  rw [Cell.face_face, Cell.face_face, e, e', ← Cell.face_face, h, Cell.face_face]

/-- The value of an empty tuple. -/
theorem cellValue_eq_unitObj (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    {T : BordFamily m a b 0} (h : ∀ i, T.1.2 i = ∅) : cellValue f T = unitObj h₀ _ := by
  obtain ⟨e, rfl⟩ := mem_unitCells_of_forall_eq_empty T h
  exact (face_cellValue (m := 0) e _).symm.trans
    (congrArg (objMap ((grids R).map _)) (grids_zero_ext h₀ _ _))

/-- Selected lines. -/
theorem LiesBetween.reindex {m a a' b l : ℕ} {T : BordFamily m a b l} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    (h : LiesBetween T s) (α : ⦋a'⦌ ⟶ ⦋a⦌) :
    LiesBetween (StableStrTuple.reindex (columnMap α b) T) fun β => α ≫ s β where
  avoids β :=
    ((h.avoids β).reindex α.toOrderHom).mono fun z hz => ((h.mem_reindex_iff α β z).1 hz).1
  avoids_outer β :=
    ((h.avoids_outer β).reindex α.toOrderHom).mono fun z hz => ((h.mem_reindex_iff α β z).1 hz).1

/-- **The value of bordisms between lines** only depends on the sides on which the lines lie. -/
theorem LiesBetween.cellValue_eq {M : ℕ} (hf : IsConstantOnClusters f M) (hm : m ≤ M)
    {T : BordFamily m a b 0} {s : ⦋a⦌ ⟶ ⦋1⦌} (h : LiesBetween T fun _ => s) {α α' : ⦋a'⦌ ⟶ ⦋a⦌}
    (hα : α ≫ s = α' ≫ s) : cellValue f (StableStrTuple.reindex (columnMap α b) T) =
      cellValue f (StableStrTuple.reindex (columnMap α' b) T) := by
  have h₁ : LiesBetween _ fun _ => α ≫ s := h.reindex α
  have h₂ : LiesBetween _ fun _ => α' ≫ s := h.reindex α'
  rw [← hα] at h₂
  refine hf hm (K := op ((consFunctor 2).obj (⦋a'⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1))))
    (L := op ⦋0⦌) ⟨_, (α ≫ s).toOrderHom, h₁.avoids, h₁.avoids_outer⟩
    ⟨_, (α ≫ s).toOrderHom, h₂.avoids, h₂.avoids_outer⟩ rfl
    (fun i => by fin_cases i <;> rfl) (funext fun β => Set.ext fun z => ?_)
  exact (h.mem_reindex_iff α β z).trans (Iff.trans (by rw [hα]) (h.mem_reindex_iff α' β z).symm)

/-! ### Plain sheets -/

variable {x : (R.obj (1 : ℕ)).Obj}

theorem objMap_cellMap (T : BordFamily m a b 0) :
    objMap (cellMap f T) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = cellValue f T := by
  have h : (toZero (zeroIndex 1)).op = 𝟙 _ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have h' : ((grids R).obj (m, op ⦋a⦌, op ⦋b⦌)).map (toZero (zeroIndex 1)).op = 𝟙 _ :=
    (congrArg _ h).trans (CategoryTheory.Functor.map_id _ _)
  exact (congrArg (fun g => SSet.yonedaEquiv (SSet.yonedaEquiv.symm (cellValue f T) ≫ g)) h').trans
    ((congrArg SSet.yonedaEquiv (Category.comp_id _)).trans (SSet.yonedaEquiv.apply_symm_apply _))

/-- The value of a plain sheet. -/
theorem IsPlain.cellValue_eq (hf : IsConstantOnSheets f x) {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    {T : BordFamily m a b 0} (hT : IsPlain r T) : cellValue f T = lineObj x r _ _ :=
  (objMap_cellMap T).symm.trans
    ((congrArg (objMap · _) (hT.cellMap_eq hf)).trans (objMap_constAt x r _ _ _))

end AdditionalLemmas.CircleCore

end
