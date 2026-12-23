import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Pins
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Transport
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Equation
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# Members split at triples

Let the columns of the handle of a member, one row of the handle and the row after it all be cut
in three, compatibly with the cut of the handle in two.  Then pins of the last column in three
parts are carried back to the handle, so that the row after it and that row of the handle are
identities, and the pins of the handle are images of pins in three parts.  The row before the
handle, cut in two at another place, is then the composite of its factors after an invertible
1-morphism.

## Main definitions and results

* `CobordismGeneral.Exchange.SplitAfter`, `SplitBefore`: the values of a member split so.
* `CobordismGeneral.Exchange.SplitAfter.exists_pins`: the pins.
* `CobordismGeneral.Exchange.SplitBefore.exists_before_iso`: the row before the handle.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{0})}
  {hY : IsSegalFamily Y} {A B A' B' D k : K}
  {s : ShapePair Y A B D} {a : ShapeBicat hY A} {b : ShapeBicat hY B} {d : ShapeBicat hY D}
  {w : CompObj hY s a b d}

/-- The handle of a member cut in three along its columns and one of its rows, and the row after
it cut in three. -/
structure SplitAfter (R : RawRows w) (g : k ⟶ s.shape) (i : Fin 2) (x : ShapeBicat hY k) where
  /-- The columns of the handle in three parts. -/
  column : Fin 2 → (((Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌
  image_column : ∀ v, imageAt (Y.map g) (column v) = columnAt v R.handle
  /-- The row of the handle in three parts. -/
  idle : levelPoint (Y.obj k) 1
  columnAt_idle : ∀ v, columnAt v idle = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (column v)
  image_idle : imageAt (Y.map g) idle = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) R.handle
  π₀_idle : ∃ u, SSet.π₀.mk idle =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) u)
  /-- The row after the handle in three parts. -/
  after : (((Y.obj k) _⦋1⦌) _⦋1⦌) _⦋0⦌
  columnAt_after : columnAt 0 after = column 1
  image_after : imageAt (Y.map (g ≫ s.compMap)) after = faceAt (between (m := 3) 2 3) R.member
  π₀_after : ∃ u, SSet.π₀.mk after = SSet.π₀.mk (faceAt (SimplexCategory.σ (0 : Fin 1)) u)
  π₀_end : SSet.π₀.mk (columnAt 1 after) =
    SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) x.mark)

/-- The row before the handle cut in two at a place which cuts the first column of the handle in
three. -/
structure SplitBefore {R : RawRows w} {g : k ⟶ s.shape} {i : Fin 2} {x : ShapeBicat hY k}
    (S : SplitAfter R g i x) {s' : ShapePair Y A' B' D} (g' : k ⟶ s'.shape)
    {a₀ : ShapeBicat hY A'} {b₀ : ShapeBicat hY B'} {d₀ : ShapeBicat hY D}
    (w₀ : CompObj hY s' a₀ b₀ d₀) where
  /-- The row. -/
  square : (((Y.obj s'.shape) _⦋1⦌) _⦋1⦌) _⦋0⦌
  columnAt_square : columnAt 1 square = imageAt (Y.map g') (S.column 0)
  image_square : imageAt (Y.map s'.compMap) square = faceAt (between (m := 3) 0 1) R.member
  π₀_start : SSet.π₀.mk (columnAt 0 square) =
    SSet.π₀.mk (rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) w₀.pair.mark)

/-- Forgetting pins commutes with maps of shapes. -/
theorem imageAt_pinnedι_map {k k' : K} (g : k ⟶ k') {a b : ℕ}
    (c : ((pinned (Y.obj k) _⦋a⦌) _⦋b⦌) _⦋0⦌) :
    imageAt (pinnedι _) (imageAt (pinnedMap (Y.map g)) c) =
      imageAt (Y.map g) (imageAt (pinnedι _) c) :=
  congrArg (fun φ => imageAt φ c) (pinnedMap_comp_pinnedι (Y.map g))

/-- The rows of a degenerate row of columns are degenerate rows. -/
theorem rowAt_faceAt {W : SimplicialObject (SimplicialObject SSet.{0})} {a a' b b' n : ℕ}
    {β : ⦋b'⦌ ⟶ ⦋b⦌} {α : ⦋a'⦌ ⟶ ⦋a⦌} (z : ((W _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    rowAt β (faceAt α z) = faceAt α (rowAt β z) :=
  (congrArg (fun t => t.app (op ⦋n⦌) z) ((W.map α.op).naturality β.op)).symm

namespace SplitAfter

variable {R : RawRows w} {g : k ⟶ s.shape} {i : Fin 2} {x : ShapeBicat hY k}
  (S : SplitAfter R g i x) {d₀ : ShapeBicat hY D}

/-- The end of the member is the image of the end of the row after the handle. -/
theorem image_end : imageAt (Y.map (g ≫ s.compMap)) (columnAt 1 S.after) =
    columnAt 3 R.member := by
  rw [← columnAt_imageAt, S.image_after, columnAt_faceAt]
  rfl

/-- **Pins of a member split at triples.** Any pins of its first column and of its last one in
three parts have pins of the member with the row after the handle and the given row of the handle
identities, the pins of the handle being images of pins in three parts. -/
theorem exists_pins
    (hcol : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (((Y.obj k) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (hg : (shapeMap hY g).obj x = w.pair) (c₀ : ((pinned (Y.obj D) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : imageAt (pinnedι _) c₀ = columnAt 0 R.member) (hm₀ : columnMark c₀ = d₀.mark)
    (c₃ : ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h₃ : imageAt (pinnedι _) c₃ = columnAt 1 S.after) (hm₃ : columnMark c₃ = x.mark) :
    ∃ (M : PinnedRows w d₀ d) (c : Fin 2 → ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌),
      imageAt (pinnedι _) M.member = R.member ∧ imageAt (pinnedι _) M.handle = R.handle ∧
      columnAt 0 M.member = c₀ ∧
      columnAt 3 M.member = imageAt (pinnedMap (Y.map (g ≫ s.compMap))) c₃ ∧
      (∀ v, imageAt (pinnedι _) (c v) = S.column v ∧ columnMark (c v) = x.mark ∧
        columnAt v M.handle = imageAt (pinnedMap (Y.map g)) (c v)) ∧
      Nonempty (M.after ≅ 𝟙 d) ∧ Nonempty (M.handleRow i ≅ 𝟙 w.pair) := by
  -- the pins carried back along the row after the handle and the row of the handle
  obtain ⟨u, hu⟩ := S.π₀_after
  obtain ⟨T, ct, hT, hT₁, hTm, hTπ⟩ :=
    exists_pinned_idle (hY.row k) S.after hu 1 c₃ h₃
  have hc₂ : imageAt (pinnedι _) (columnAt 0 T) = S.column 1 := by
    rw [← columnAt_imageAt, hT, S.columnAt_after]
  obtain ⟨u', hu'⟩ := S.π₀_idle
  let x₂ := rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (columnAt 0 T)
  obtain ⟨E, ce, hE, hE₂, hEm, hEπ⟩ := exists_pinned_idle (hY.row k) S.idle hu' 1 x₂
    ((rowAt_imageAt _ _ _).symm.trans ((congrArg (rowAt _) hc₂).trans (S.columnAt_idle 1).symm))
  obtain ⟨c₁, hc₁, hc₁x⟩ := exists_pinned_column _ hcol (S.column 0) (columnAt 0 E)
    ((columnAt_imageAt _ _ _).symm.trans ((congrArg (columnAt 0) hE).trans (S.columnAt_idle 0)))
  let c : Fin 2 → ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌ := ![c₁, columnAt 0 T]
  have hc : ∀ v, imageAt (pinnedι _) (c v) = S.column v := fun v => by
    fin_cases v
    exacts [hc₁, hc₂]
  have hcm : ∀ v, columnMark (c v) = x.mark := fun v => by
    fin_cases v
    · refine (columnMark_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) c₁).symm.trans ?_
      refine (congrArg columnMark hc₁x).trans ((hEm 0).trans ?_)
      exact (columnMark_rowAt _ _).trans ((hTm 0).trans hm₃)
    · exact (hTm 0).trans hm₃
  have hrow : ∀ v, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (c v) = columnAt v E := fun v => by
    fin_cases v
    exacts [hc₁x, hE₂.symm]
  have hend : columnMark (imageAt (pinnedMap (Y.map (g ≫ s.compMap))) c₃) = d.mark := by
    refine (columnMark_imageAt _ _).trans ((congrArg _ hm₃).trans ?_)
    exact congrArg MarkedBicat.mark ((shapeMap_obj_comp hY rfl x).trans
      ((congrArg _ hg).trans w.comp_eq))
  obtain ⟨M, hM, hH, hM₀, hM₃, hMc⟩ := R.exists_pinnedRows_of_columns
    (fun v => imageAt (pinnedMap (Y.map g)) (c v))
    (fun v => (imageAt_pinnedι_map g _).trans ((congrArg _ (hc v)).trans (S.image_column v)))
    (fun v => (columnMark_imageAt _ _).trans ((congrArg _ (hcm v)).trans
      (congrArg MarkedBicat.mark hg)))
    c₀ (imageAt (pinnedMap (Y.map (g ≫ s.compMap))) c₃) h₀ hm₀
    ((imageAt_pinnedι_map _ _).trans ((congrArg _ h₃).trans S.image_end)) hend
  refine ⟨M, c, hM, hH, hM₀, hM₃, fun v => ⟨hc v, hcm v, hMc v⟩, ?_, ?_⟩
  · -- the row after the handle
    have hlast : M.last = imageAt (pinnedMap (Y.map (g ≫ s.compMap))) T := by
      refine pinned_columns_ext ?_ fun v => ?_
      · refine (faceAt_imageAt _ _ _).symm.trans ((congrArg (faceAt _) hM).trans ?_)
        exact ((imageAt_pinnedι_map _ _).trans ((congrArg _ hT).trans S.image_after)).symm
      · refine (columnAt_faceAt _ v M.member).trans (Eq.trans ?_ (columnAt_imageAt _ v T).symm)
        fin_cases v
        · have hmid := congrArg (columnAt (1 : Fin 2)) M.middle
          rw [columnAt_imageAt, hMc] at hmid
          refine ((columnAt_faceAt _ (1 : Fin 2) M.member).symm.trans hmid).trans ?_
          rw [← imageAt_comp, Bridge.pinnedMap_comp, ← Y.map_comp]
          rfl
        · exact hM₃.trans (congrArg _ hT₁).symm
    refine nonempty_iso_id
      (z := imageAt (pinnedMap (Y.map (g ≫ s.compMap)))
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ct)) ?_
    refine (congrArg SSet.π₀.mk (congrArg (rowAt _) hlast)).trans
      ((π₀_mk_app_eq ((pinned (Y.obj D) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (π₀_mk_app_eq (((pinnedMap (Y.map (g ≫ s.compMap))).app (op ⦋1⦌)).app (op ⦋1⦌)) hTπ)).trans
        (congrArg SSet.π₀.mk ?_))
    exact (rowAt_imageAt _ _ _).trans ((congrArg _ (rowAt_faceAt ct)).trans
      (faceAt_imageAt _ _ _).symm)
  · -- the row of the handle
    have hrowE : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) M.handle =
        imageAt (pinnedMap (Y.map g)) E := by
      refine pinned_columns_ext ?_ fun v => ?_
      · refine (rowAt_imageAt _ _ _).symm.trans ((congrArg (rowAt _) hH).trans ?_)
        exact ((imageAt_pinnedι_map _ _).trans ((congrArg _ hE).trans S.image_idle)).symm
      · refine (columnAt_rowAt _ v _).trans ((congrArg (rowAt _) (hMc v)).trans ?_)
        exact (rowAt_imageAt _ _ _).trans ((congrArg _ (hrow v)).trans
          (columnAt_imageAt _ v E).symm)
    refine nonempty_iso_id (z := imageAt (pinnedMap (Y.map g)) ce) ?_
    exact (congrArg SSet.π₀.mk hrowE).trans
      ((π₀_mk_app_eq (((pinnedMap (Y.map g)).app (op ⦋1⦌)).app (op ⦋0⦌)) hEπ).trans
        (congrArg SSet.π₀.mk (faceAt_imageAt _ _ ce).symm))

end SplitAfter

namespace SplitBefore

variable {R : RawRows w} {g : k ⟶ s.shape} {i : Fin 2} {x : ShapeBicat hY k}
  {S : SplitAfter R g i x} {s' : ShapePair Y A' B' D} {g' : k ⟶ s'.shape}
  {a₀ a' : ShapeBicat hY A'} {b₀ b' : ShapeBicat hY B'} {d₀ : ShapeBicat hY D}
  {w₀ : CompObj hY s' a₀ b₀ d₀} (T : SplitBefore S g' w₀) {w' : CompObj hY s' a' b' d}

/-- **The row before the handle.** It is a row in two parts, composed, after an invertible
1-morphism. -/
theorem exists_before_iso (he : g ≫ s.compMap = g' ≫ s'.compMap)
    (hg' : (shapeMap hY g').obj x = w'.pair) (M : PinnedRows w d₀ d)
    (hM : imageAt (pinnedι _) M.member = R.member)
    (c : ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌) (hc : imageAt (pinnedι _) c = S.column 0)
    (hm : columnMark c = x.mark)
    (hH : columnAt 0 M.handle = imageAt (pinnedMap (Y.map g)) c) :
    ∃ (Q : ShapeSquare Y 1 s'.shape) (q : w₀.pair ⟶ w'.pair) (ε ε' : d₀ ⟶ d₀)
      (_ : ε ≫ ε' ≅ 𝟙 d₀) (_ : ε' ≫ ε ≅ 𝟙 d₀),
      imageAt (pinnedι _) Q = T.square ∧ columnAt 1 Q = imageAt (pinnedMap (Y.map g')) c ∧
        edgeSource _ Q = q.edge ∧
        Nonempty (M.before ≅ ε ≫ (imageHom hY s'.compMap w₀.comp_eq w'.comp_eq).obj q) := by
  obtain ⟨c₀, hc₀, hc₀m⟩ :=
    exists_pinned_column_of_π₀ (hY.row _) (columnAt 0 T.square) w₀.pair.mark T.π₀_start
  let c₁ := imageAt (pinnedMap (Y.map g')) c
  have hc₁ : imageAt (pinnedι _) c₁ = columnAt 1 T.square :=
    (imageAt_pinnedι_map g' c).trans ((congrArg _ hc).trans T.columnAt_square.symm)
  have hc₁m : columnMark c₁ = w'.pair.mark :=
    (columnMark_imageAt _ _).trans ((congrArg _ hm).trans (congrArg MarkedBicat.mark hg'))
  obtain ⟨Q, hQ, hQc⟩ := exists_pinned_columns (a := op ⦋1⦌) (b := op ⦋1⦌) T.square ![c₀, c₁]
    fun v => by
      fin_cases v
      exacts [hc₀, hc₁]
  let q : w₀.pair ⟶ w'.pair := rowHom Q 0 ((congrArg columnMark (hQc 0)).trans hc₀m)
    ((congrArg columnMark (hQc 1)).trans hc₁m)
  let l := (imageHom hY s'.compMap w₀.comp_eq w'.comp_eq).obj q
  have hl : l.edge =
      imageAt (pinnedMap (Y.map s'.compMap)) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Q) :=
    edge_imageHom hY _ _ _ q
  have h₁ : mapPoint (pinnedι (Y.obj D)) l.edge = mapPoint (pinnedι (Y.obj D)) M.before.edge := by
    refine (congrArg (mapPoint (pinnedι (Y.obj D))) hl).trans ?_
    refine (imageAt_pinnedι_map _ _).trans ((congrArg (imageAt _)
      ((rowAt_imageAt _ _ Q).symm.trans (congrArg (rowAt _) hQ))).trans ?_)
    refine ((rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _) T.image_square)).trans ?_
    exact ((congrArg (fun t => rowAt _ (faceAt _ t)) hM).symm.trans
      (congrArg (rowAt _) (faceAt_imageAt _ _ _))).trans (rowAt_imageAt _ _ M.first)
  have h₂ : columnAt 1 l.edge = columnAt 1 M.before.edge := by
    refine (congrArg (columnAt 1) hl).trans ((columnAt_imageAt _ _ _).trans ?_)
    refine (congrArg (imageAt _) ((columnAt_rowAt _ _ Q).trans (congrArg (rowAt _)
      (hQc 1)))).trans ?_
    refine Eq.trans ?_ (columnAt_rowAt _ _ M.first).symm
    refine (rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _) ?_)
    have hmid := congrArg (columnAt (0 : Fin 2)) M.middle
    rw [columnAt_imageAt, hH] at hmid
    have e₀ : columnAt (0 : Fin 2) (squareImage (between (m := 3) 1 2) M.member) =
        columnAt 1 M.member :=
      columnAt_faceAt _ _ _
    have e₁ : columnAt 1 M.first = columnAt 1 M.member := columnAt_faceAt _ _ _
    refine Eq.trans ?_ ((e₁.trans e₀.symm).trans hmid).symm
    change imageAt (pinnedMap (Y.map s'.compMap)) c₁ = _
    rw [← imageAt_comp, ← imageAt_comp, Bridge.pinnedMap_comp, Bridge.pinnedMap_comp, ← Y.map_comp,
      ← Y.map_comp, he]
  obtain ⟨ε, ε', h, h', hf⟩ := exists_iso_twist h₁ h₂
  exact ⟨Q, q, ε, ε', h, h', hQ, hQc 1, rfl, hf⟩

end SplitBefore

end CobordismGeneral.Exchange
