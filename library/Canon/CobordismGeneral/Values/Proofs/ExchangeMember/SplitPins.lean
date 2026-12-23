import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Splits
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSlabs

/-!
# Two members split at triples, pinned together

Two members split at triples, with the same ends, are joined by a path of their wholes, whose last
column is cut in three all along.  Then both have pins with wholes in one component, rows after the
handles and one row of each handle identities, and rows before the handles composites of two
parts after invertible 1-morphisms.

## Main definitions and results

* `CobordismGeneral.Exchange.SplitPins`: the pins of one member split at triples.
* `CobordismGeneral.Exchange.exists_splitPins_pair`: pins of two members joined by a path.
* `CobordismGeneral.Exchange.vertex_imageHom_row_pins`: the end of the image of a row of pins.
* `CobordismGeneral.Exchange.SplitPins.exists_before_whiskLeft`, `exists_before_whiskRight`: a row
  before the handle with one part idle is the other part whiskered, up to a twist at the start.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{0})}
  {hY : IsSegalFamily Y} {A B A' B' A₁ B₁ A₂ B₂ D k : K}
  {s : ShapePair Y A B D} {a : ShapeBicat hY A} {b : ShapeBicat hY B} {d : ShapeBicat hY D}
  {w : CompObj hY s a b d} {R : RawRows w} {g : k ⟶ s.shape} {i : Fin 2}
  {x : ShapeBicat hY k} {S : SplitAfter R g i x}
  {s' : ShapePair Y A' B' D} {g' : k ⟶ s'.shape}
  {a₀ a' : ShapeBicat hY A'} {b₀ b' : ShapeBicat hY B'} {d₀ : ShapeBicat hY D}
  {w₀ : CompObj hY s' a₀ b₀ d₀}

/-- The pins of a member split at triples: those of the handle are images of pins in three parts,
the row after it and one row of it are identities and the row before it is, after an invertible
1-morphism, the composite of a pinned row in two parts. -/
structure SplitPins (T : SplitBefore S g' w₀) (w' : CompObj hY s' a' b' d) where
  /-- The pinned rows. -/
  rows : PinnedRows w d₀ d
  image_member : imageAt (pinnedι _) rows.member = R.member
  image_handle : imageAt (pinnedι _) rows.handle = R.handle
  /-- The pins of the columns of the handle in three parts. -/
  pins : Fin 2 → ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌
  image_pins : ∀ v, imageAt (pinnedι _) (pins v) = S.column v
  mark_pins : ∀ v, columnMark (pins v) = x.mark
  columnAt_handle : ∀ v, columnAt v rows.handle = imageAt (pinnedMap (Y.map g)) (pins v)
  after_iso : Nonempty (rows.after ≅ 𝟙 d)
  idle_iso : Nonempty (rows.handleRow i ≅ 𝟙 w.pair)
  /-- The pinned row before the handle in two parts. -/
  square : ShapeSquare Y 1 s'.shape
  image_square : imageAt (pinnedι _) square = T.square
  columnAt_square : columnAt 1 square = imageAt (pinnedMap (Y.map g')) (pins 0)
  /-- The 1-morphism of that row. -/
  row : w₀.pair ⟶ w'.pair
  edge_row : edgeSource _ square = row.edge
  /-- The twist at the start. -/
  twist : d₀ ⟶ d₀
  isInvertible_twist : IsInvertible twist
  before_iso : Nonempty
    (rows.before ≅ twist ≫ (imageHom hY s'.compMap w₀.comp_eq w'.comp_eq).obj row)

variable {T : SplitBefore S g' w₀} {w' : CompObj hY s' a' b' d}

include T in
/-- Given pins of the two outer columns a member split at triples has such pins. -/
theorem exists_splitPins
    (hcol : (MorphismProperty.monomorphisms SSet.{0}).rlp
      (((Y.obj k) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (he : g ≫ s.compMap = g' ≫ s'.compMap)
    (hg : (shapeMap hY g).obj x = w.pair) (hg' : (shapeMap hY g').obj x = w'.pair)
    (c₀ : ((pinned (Y.obj D) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : imageAt (pinnedι _) c₀ = columnAt 0 R.member) (hm₀ : columnMark c₀ = d₀.mark)
    (c₃ : ((pinned (Y.obj k) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (h₃ : imageAt (pinnedι _) c₃ = columnAt 1 S.after) (hm₃ : columnMark c₃ = x.mark) :
    ∃ P : SplitPins T w', columnAt 0 P.rows.member = c₀ ∧
      columnAt 3 P.rows.member = imageAt (pinnedMap (Y.map (g ≫ s.compMap))) c₃ := by
  obtain ⟨M, c, hM, hH, hM₀, hM₃, hc, ha, hi⟩ := S.exists_pins hcol hg c₀ h₀ hm₀ c₃ h₃ hm₃
  obtain ⟨Q, q, ε, ε', r, r', hQ, hQc, hq, hb⟩ :=
    T.exists_before_iso he hg' M hM (c 0) (hc 0).1 (hc 0).2.1 (hc 0).2.2
  exact ⟨⟨M, hM, hH, c, fun v => (hc v).1, fun v => (hc v).2.1, fun v => (hc v).2.2, ha, hi, Q, hQ,
    hQc, q, hq, ε, ⟨ε', ⟨r.symm⟩, ⟨r'⟩⟩, hb⟩, hM₀, hM₃⟩

section Pair

variable {t : ShapePair Y A₁ B₁ D} {a₁ : ShapeBicat hY A₁} {b₁ : ShapeBicat hY B₁}
  {v : CompObj hY t a₁ b₁ d} {R' : RawRows v} {f : k ⟶ t.shape} {j : Fin 2}
  {S' : SplitAfter R' f j x} {t' : ShapePair Y A₂ B₂ D} {f' : k ⟶ t'.shape}
  {a₂ a₂' : ShapeBicat hY A₂} {b₂ b₂' : ShapeBicat hY B₂} {v₀ : CompObj hY t' a₂ b₂ d₀}
  {T' : SplitBefore S' f' v₀} {v' : CompObj hY t' a₂' b₂' d}

include T T' in
/-- **Pins of two members split at triples.** A path of the wholes, with its last column cut in
three, gives pins of both with wholes in one component. -/
theorem exists_splitPins_pair
    (hcol : ∀ i : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (((Y.obj k) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (he : g ≫ s.compMap = g' ≫ s'.compMap) (he' : f ≫ t.compMap = f' ≫ t'.compMap)
    (hee' : g ≫ s.compMap = f ≫ t.compMap)
    (hg : (shapeMap hY g).obj x = w.pair) (hg' : (shapeMap hY g').obj x = w'.pair)
    (hf : (shapeMap hY f).obj x = v.pair) (hf' : (shapeMap hY f').obj x = v'.pair)
    (Γ : SSet.Edge R.whole R'.whole)
    (Γ₃ : SSet.Edge (columnAt 1 S.after) (columnAt 1 S'.after))
    (hΓ : imageAt (Y.map (g ≫ s.compMap)) Γ₃.edge = columnAt 1 Γ.edge) :
    ∃ (P : SplitPins T w') (P' : SplitPins T' v'),
      SSet.π₀.mk P.rows.whole = SSet.π₀.mk P'.rows.whole := by
  obtain ⟨q₀, hq₀, hq₀m⟩ :=
    exists_pinned_column_of_π₀ (hY.row _) (columnAt 0 T.square) w₀.pair.mark T.π₀_start
  let c₀ := imageAt (pinnedMap (Y.map s'.compMap)) q₀
  have h₀ : imageAt (pinnedι _) c₀ = columnAt 0 R.member :=
    (imageAt_pinnedι_map _ _).trans ((congrArg _ hq₀).trans ((columnAt_imageAt _ _ _).symm.trans
      ((congrArg (columnAt 0) T.image_square).trans (columnAt_faceAt _ _ _))))
  have hm₀ : columnMark c₀ = d₀.mark :=
    (columnMark_imageAt _ _).trans ((congrArg _ hq₀m).trans (congrArg MarkedBicat.mark w₀.comp_eq))
  obtain ⟨c₃, h₃, hm₃⟩ :=
    exists_pinned_column_of_π₀ (hY.row _) (columnAt 1 S.after) x.mark S.π₀_end
  obtain ⟨P, hP₀, hP₃⟩ :=
    exists_splitPins (T := T) (w' := w') (hcol i) he hg hg' c₀ h₀ hm₀ c₃ h₃ hm₃
  -- the pins of the two outer columns carried along the path
  obtain ⟨γ₀, hγ₀, hγ₀₁, -, hγ₀m⟩ := exists_path_lift (hY.row D) 1 (columnAt 0 Γ.edge) c₀
    ((SSet.δ_naturality_apply _ 1 Γ.edge).symm.trans ((congrArg (columnAt 0) Γ.src_eq).trans
      ((R.columnAt_whole 0).trans h₀.symm)))
  obtain ⟨γ₃, hγ₃, hγ₃₁, -, hγ₃m⟩ :=
    exists_path_lift (hY.row k) 1 Γ₃.edge c₃ (Γ₃.src_eq.trans h₃.symm)
  obtain ⟨P', hP'₀, hP'₃⟩ := exists_splitPins (T := T') (w' := v') (hcol j) he' hf hf'
    (((pinned (Y.obj D) _⦋0⦌) _⦋1⦌).δ 0 γ₀)
    ((SSet.δ_naturality_apply _ 0 γ₀).trans ((congrArg _ hγ₀).trans
      ((SSet.δ_naturality_apply _ 0 Γ.edge).symm.trans ((congrArg (columnAt 0) Γ.tgt_eq).trans
        (R'.columnAt_whole 0)))))
    ((hγ₀m 0).trans hm₀) (((pinned (Y.obj k) _⦋0⦌) _⦋1⦌).δ 0 γ₃)
    ((SSet.δ_naturality_apply _ 0 γ₃).trans ((congrArg _ hγ₃).trans Γ₃.tgt_eq))
    ((hγ₃m 0).trans hm₃)
  obtain ⟨Δ', hΔ, hΔc⟩ := exists_pinned_columns (a := op ⦋1⦌) (b := op ⦋1⦌) Γ.edge
    ![γ₀, imageAt (pinnedMap (Y.map (g ≫ s.compMap))) γ₃] fun u => by
      fin_cases u
      exacts [hγ₀, (congrArg (fun φ => imageAt φ γ₃) (pinnedMap_comp_pinnedι _)).trans
        ((congrArg _ hγ₃).trans hΓ)]
  refine ⟨P, P', SSet.π₀.sound (SSet.Edge.mk Δ' ?_ ?_)⟩
  · refine pinned_columns_ext ?_ fun u => ?_
    · exact (SSet.δ_naturality_apply _ 1 Δ').trans ((congrArg _ hΔ).trans (Γ.src_eq.trans
        ((congrArg (faceAt _) P.image_member).symm.trans (faceAt_imageAt _ _ P.rows.member))))
    · refine (SSet.δ_naturality_apply _ 1 Δ').trans ((congrArg _ (hΔc u)).trans ?_)
      refine Eq.trans ?_ (columnAt_faceAt _ u P.rows.member).symm
      fin_cases u
      · exact hγ₀₁.trans hP₀.symm
      · exact (SSet.δ_naturality_apply _ 1 γ₃).symm.trans ((congrArg _ hγ₃₁).trans hP₃.symm)
  · refine pinned_columns_ext ?_ fun u => ?_
    · exact (SSet.δ_naturality_apply _ 0 Δ').trans ((congrArg _ hΔ).trans (Γ.tgt_eq.trans
        ((congrArg (faceAt _) P'.image_member).symm.trans (faceAt_imageAt _ _ P'.rows.member))))
    · refine (SSet.δ_naturality_apply _ 0 Δ').trans ((congrArg _ (hΔc u)).trans ?_)
      refine Eq.trans ?_ (columnAt_faceAt _ u P'.rows.member).symm
      fin_cases u
      · exact hP'₀.symm
      · exact (SSet.δ_naturality_apply _ 0 γ₃).symm.trans
          ((congrArg (fun e => imageAt (pinnedMap (Y.map e)) _) hee').trans hP'₃.symm)

end Pair

namespace SplitPins

/-- A part of the row of a square over one in the component of a degenerate edge is invertible. -/
theorem isInvertible_imageHom {k' k'' : K} {x y : ShapeBicat hY k'} (p : k' ⟶ k'')
    {e e' : ShapeBicat hY k''} (hx : (shapeMap hY p).obj x = e) (hy : (shapeMap hY p).obj y = e')
    (Q : ShapeSquare Y 1 k') {q : x ⟶ y} (hq : edgeSource _ Q = q.edge)
    {σq : (((Y.obj k') _⦋1⦌) _⦋1⦌) _⦋0⦌} (hQ : imageAt (pinnedι _) Q = σq)
    {z : levelPoint (Y.obj k'') 0}
    (hz : SSet.π₀.mk (edgeSource _ (imageAt (Y.map p) σq)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    IsInvertible ((imageHom hY p hx hy).obj q) := by
  refine isInvertible_of_π₀_eq_degenerate (hY.row k'') (hY.column k'') _ z (Eq.trans ?_ hz)
  refine congrArg SSet.π₀.mk
    ((congrArg (mapPoint (pinnedι _)) (edge_imageHom hY p hx hy q)).trans ?_)
  subst hQ
  rw [← hq]
  exact (imageAt_pinnedι_map p _).trans ((congrArg _ (edgeSource_map _ Q).symm).trans
    (edgeSource_map _ (imageAt (pinnedι _) Q)).symm)

/-- **The second part alone.** When the first part of the row before the handle is idle, that row
is the second part whiskered, after a twist at the start. -/
theorem exists_before_whiskLeft {T : SplitBefore S g' w₀} {w' : CompObj hY s' a₀ b' d}
    (P : SplitPins T w') {z : levelPoint (Y.obj A') 0}
    (hz : SSet.π₀.mk (edgeSource _ (imageAt (Y.map s'.fstMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    ∃ ε : d₀ ⟶ d₀, IsInvertible ε ∧ Nonempty (P.rows.before ≅ ε ≫
      (CompObj.whiskLeft w₀ w').obj
        ((imageHom hY s'.sndMap w₀.snd_eq w'.snd_eq).obj P.row)) := by
  obtain ⟨r⟩ := P.before_iso
  let p := (imageHom hY s'.fstMap w₀.fst_eq w'.fst_eq).obj P.row
  let q := (imageHom hY s'.sndMap w₀.snd_eq w'.snd_eq).obj P.row
  have hp : IsInvertible p :=
    isInvertible_imageHom _ _ _ P.square P.edge_row P.image_square hz
  refine ⟨P.twist ≫ (CompObj.whiskRight w₀ w₀).obj p,
    P.isInvertible_twist.comp (CompObj.isInvertible_whiskRight w₀ w₀ hp),
    ⟨r ≪≫ Bicategory.whiskerLeftIso P.twist (((CompObj.pairIso w₀ w').app P.row).symm ≪≫
      (CompObj.comp w₀ w').mapIso (Iso.prod (ρ_ p).symm (λ_ q).symm) ≪≫
      (CompObj.interchangeApp w₀ w₀ w' p (𝟙 b₀) (𝟙 a₀) q).symm) ≪≫ (α_ _ _ _).symm⟩⟩

/-- **The first part alone.** When the second part of the row before the handle is idle, that row
is the first part whiskered, after a twist at the start. -/
theorem exists_before_whiskRight {T : SplitBefore S g' w₀} {w' : CompObj hY s' a' b₀ d}
    (P : SplitPins T w') {z : levelPoint (Y.obj B') 0}
    (hz : SSet.π₀.mk (edgeSource _ (imageAt (Y.map s'.sndMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    ∃ ε : d₀ ⟶ d₀, IsInvertible ε ∧ Nonempty (P.rows.before ≅ ε ≫
      (CompObj.whiskRight w₀ w').obj
        ((imageHom hY s'.fstMap w₀.fst_eq w'.fst_eq).obj P.row)) := by
  obtain ⟨r⟩ := P.before_iso
  let p := (imageHom hY s'.fstMap w₀.fst_eq w'.fst_eq).obj P.row
  let q := (imageHom hY s'.sndMap w₀.snd_eq w'.snd_eq).obj P.row
  have hq : IsInvertible q :=
    isInvertible_imageHom _ _ _ P.square P.edge_row P.image_square hz
  refine ⟨P.twist ≫ (CompObj.whiskLeft w₀ w₀).obj q,
    P.isInvertible_twist.comp (CompObj.isInvertible_whiskLeft w₀ w₀ hq),
    ⟨r ≪≫ Bicategory.whiskerLeftIso P.twist (((CompObj.pairIso w₀ w').app P.row).symm ≪≫
      (CompObj.comp w₀ w').mapIso (Iso.prod (λ_ p).symm (ρ_ q).symm) ≪≫
      (CompObj.interchangeApp w₀ w₀ w' (𝟙 a₀) q p (𝟙 b₀)).symm) ≪≫ (α_ _ _ _).symm⟩⟩

end SplitPins

section Values

variable {k k' : K} {x y : ShapeBicat hY k} {a b : ShapeBicat hY k'}

/-- The value of the image of a row of a pinned square is the row of the image of its value. -/
theorem mapPoint_imageHom_row (g : k ⟶ k') (hx : (shapeMap hY g).obj x = a)
    (hy : (shapeMap hY g).obj y = b) (Q : ShapeSquare Y 1 k) {q : x ⟶ y}
    (hq : edgeSource _ Q = q.edge) :
    mapPoint (pinnedι (Y.obj k')) ((imageHom hY g hx hy).obj q).edge =
      edgeSource _ (imageAt (Y.map g) (imageAt (pinnedι _) Q)) := by
  refine (congrArg (mapPoint (pinnedι _)) (edge_imageHom hY g hx hy q)).trans ?_
  rw [← hq]
  exact (imageAt_pinnedι_map g _).trans ((congrArg _ (edgeSource_map _ Q).symm).trans
    (edgeSource_map _ (imageAt (pinnedι _) Q)).symm)

/-- The end of the image of a row of a pinned square is the image of that of its last column. -/
theorem vertex_imageHom_row (g : k ⟶ k') (hx : (shapeMap hY g).obj x = a)
    (hy : (shapeMap hY g).obj y = b) (Q : ShapeSquare Y 1 k) {q : x ⟶ y}
    (hq : edgeSource _ Q = q.edge) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) ((imageHom hY g hx hy).obj q).edge =
      mapPoint (pinnedMap (Y.map g))
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (columnAt 1 Q)) := by
  rw [edge_imageHom, levelMap_mapPoint, ← hq]
  exact congrArg (mapPoint _) (levelMap_vertex_row Q 1 0)

/-- Images of pins of a vertex compose. -/
theorem mapPoint_pinnedMap_comp {k₁ k₂ k₃ : K} (f : k₁ ⟶ k₂) (g : k₂ ⟶ k₃)
    (c : levelPoint (pinned (Y.obj k₁)) 0) :
    mapPoint (pinnedMap (Y.map (f ≫ g))) c =
      mapPoint (pinnedMap (Y.map g)) (mapPoint (pinnedMap (Y.map f)) c) := by
  rw [Y.map_comp, ← Bridge.pinnedMap_comp]
  rfl

/-- Along a second factorisation of the chain, that end is the image of pins in two parts. -/
theorem vertex_imageHom_row_pins {k₀ k₁ : K} {g : k ⟶ k'} {hx : (shapeMap hY g).obj x = a}
    {hy : (shapeMap hY g).obj y = b} {Q : ShapeSquare Y 1 k} {q : x ⟶ y}
    (hq : edgeSource _ Q = q.edge) {p : k₀ ⟶ k} {c : ((pinned (Y.obj k₀) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hQ : columnAt 1 Q = imageAt (pinnedMap (Y.map p)) c) {r : k₀ ⟶ k₁} {m : k₁ ⟶ k'}
    (hr : p ≫ g = r ≫ m) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) ((imageHom hY g hx hy).obj q).edge =
      mapPoint (pinnedMap (Y.map m)) (mapPoint (pinnedMap (Y.map r))
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) c)) :=
  (vertex_imageHom_row g hx hy Q hq).trans (by
    rw [hQ, rowAt_imageAt]
    exact (mapPoint_pinnedMap_comp _ _ _).symm.trans ((congrArg (fun g => mapPoint
      (pinnedMap (Y.map g)) _) hr).trans (mapPoint_pinnedMap_comp _ _ _)))

/-- The row before the handle of pins of a member is the image of its pins. -/
theorem faceAt_eq_first {A B E : K} {s : ShapePair Y A B E} {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {d d₀ : ShapeBicat hY E} {w : CompObj hY s a b d} {R : RawRows w}
    (M : PinnedRows w d₀ d) (h : imageAt (pinnedι _) M.member = R.member) :
    faceAt (between (m := 3) 0 1) R.member = imageAt (pinnedι _) M.first :=
  (congrArg (faceAt _) h.symm).trans (faceAt_imageAt _ _ _)

end Values

end CobordismGeneral.Exchange
