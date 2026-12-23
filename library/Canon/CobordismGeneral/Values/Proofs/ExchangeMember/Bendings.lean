import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Sides

/-!
# A member gives two bendings

Three consecutive rows of one member, the outer two regular and the middle one a handle beside a
regular factor in the third direction, show the whole as the handle bent by the outer rows.  Two
such members in one component, the handle first in one and second in the other, show that the
bendings of the two handles are conjugate: this is the form in which the geometry of the exchange
enters its algebra.

## Main results

* `CobordismGeneral.Exchange.nonempty_arrowIso_bend_fst`, `nonempty_arrowIso_bend_snd`: one side.
* `CobordismGeneral.Exchange.nonempty_arrowIso_bendings`: the two sides together.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y}

/-- The pins of three consecutive rows: a member whose middle row is a composite, with the marks
of its columns, between regular rows. -/
structure PinnedRows {A B D : K} {s : ShapePair Y A B D} {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {d : ShapeBicat hY D} (w : CompObj hY s a b d)
    (d₀ d₃ : ShapeBicat hY D) where
  /-- The three rows. -/
  member : ShapeSquare Y 3 D
  /-- The middle row as a pair. -/
  handle : ShapeSquare Y 1 s.shape
  middle : squareImage (between (m := 3) 1 2) member =
    imageAt (pinnedMap (Y.map s.compMap)) handle
  mark : ∀ i, columnMark (columnAt i handle) = w.pair.mark
  mark_first : columnMark (columnAt 0 member) = d₀.mark
  mark_last : columnMark (columnAt 3 member) = d₃.mark
  regular : ∀ i ∈ ({0, 2} : Finset (Fin 3)), ∃ u : levelPoint (Y.obj D) 1,
    SSet.π₀.mk (imageAt (pinnedι _) (squareImage (between i.castSucc i.succ
        (Fin.castSucc_le_succ i))
      member)) = SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u)

namespace PinnedRows

variable {A B D : K} {s : ShapePair Y A B D} {a : ShapeBicat hY A} {b : ShapeBicat hY B}
  {d : ShapeBicat hY D} {w : CompObj hY s a b d} {d₀ d₃ : ShapeBicat hY D}
  (M : PinnedRows w d₀ d₃)

/-- The middle columns have the mark of the composite. -/
theorem mark_middle (v : Fin 2) : columnMark
    (columnAt v.succ.castSucc M.member) = d.mark := by
  have h : columnAt v (squareImage (between (m := 3) 1 2) M.member) =
      columnAt v.succ.castSucc M.member :=
    (columnAt_faceAt _ v M.member).trans
      (congrArg (fun t => columnAt t M.member) (by fin_cases v <;> rfl))
  rw [← h, M.middle, columnAt_imageAt, columnMark_imageAt, M.mark]
  exact congrArg MarkedBicat.mark w.comp_eq

/-- The first row. -/
abbrev first : ShapeSquare Y 1 D := squareImage (between (m := 3) 0 1) M.member

/-- The last row. -/
abbrev last : ShapeSquare Y 1 D := squareImage (between (m := 3) 2 3) M.member

/-- The three rows as one. -/
abbrev whole : ShapeSquare Y 1 D := squareImage (between (m := 3) 0 3) M.member

/-- The 1-morphism before the handle. -/
def before : d₀ ⟶ d :=
  rowHom M.first 0 ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)
    ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans (M.mark_middle 0))

/-- The 1-morphism after the handle. -/
def after : d ⟶ d₃ :=
  rowHom M.last 0 ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans (M.mark_middle 1))
    ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans M.mark_last)

/-- The rows of the whole. -/
def wholeRow (i : Fin 2) : d₀ ⟶ d₃ :=
  rowHom M.whole i ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)
    ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans M.mark_last)

/-- The rows of the handle. -/
def handleRow (i : Fin 2) : w.pair ⟶ w.pair :=
  rowHom M.handle i (M.mark 0) (M.mark 1)

/-- The cell of the whole. -/
abbrev cell : M.wholeRow 0 ⟶ M.wholeRow 1 :=
  squareCell M.whole rfl rfl

/-- The cell of the handle. -/
abbrev handleCell : M.handleRow 0 ⟶ M.handleRow 1 :=
  squareCell M.handle rfl rfl

/-- The whole is the composite of the handle's factors, bent. -/
theorem nonempty_arrowIso_middle : Nonempty (Arrow.mk M.cell ≅ Arrow.mk (M.before ◁
    ((CompObj.comp w w).map ((CompObj.pairFun w w).map M.handleCell) ▷ M.after))) := by
  have hfirst : ∀ i, columnMark (columnAt i M.first) = ![d₀.mark, d.mark] i := fun i =>
    (congrArg columnMark (columnAt_faceAt _ i M.member)).trans <| by
      fin_cases i
      exacts [M.mark_first, M.mark_middle 0]
  have hlast : ∀ i, columnMark (columnAt i M.last) = ![d.mark, d₃.mark] i := fun i =>
    (congrArg columnMark (columnAt_faceAt _ i M.member)).trans <| by
      fin_cases i
      exacts [M.mark_middle 1, M.mark_last]
  have hmid : ∀ i, columnMark (columnAt i (squareImage (between (m := 3) 1 2) M.member)) =
      d.mark := fun i => (congrArg columnMark (columnAt_faceAt _ i M.member)).trans <| by
    fin_cases i
    exacts [M.mark_middle 0, M.mark_middle 1]
  obtain ⟨u, hu⟩ := M.regular 0 (by decide)
  obtain ⟨u', hu'⟩ := M.regular 2 (by decide)
  let f' : d₀ ⟶ d := rowHom M.first 1 (hfirst 0) (hfirst 1)
  let k' : d ⟶ d₃ := rowHom M.last 1 (hlast 0) (hlast 1)
  let g : d ⟶ d := rowHom _ 0 (hmid 0) (hmid 1)
  let g' : d ⟶ d := rowHom _ 1 (hmid 0) (hmid 1)
  have : IsIso (squareCell M.first (l := M.before) (l' := f') rfl rfl) :=
    isIso_squareCell _ _ _ hu
  have : IsIso (squareCell M.last (l := M.after) (l' := k') rfl rfl) :=
    isIso_squareCell _ _ _ hu'
  obtain ⟨e⟩ := Exchange.nonempty_arrowIso_middle M.member (f := M.before) (f' := f') (g := g)
    (g' := g') (k := M.after) (k' := k') (l := M.wholeRow 0) (l' := M.wholeRow 1)
    rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨c⟩ := nonempty_arrowIso_compMap w w M.handle (f := M.handleRow 0) (f' := M.handleRow 1)
    rfl rfl M.middle (l := g) (l' := g') rfl rfl
  exact ⟨e ≪≫ ((Bicategory.postcomposing d d d₃).obj M.after ⋙
    (Bicategory.precomposing d₀ d d₃).obj M.before).mapArrow.mapIso c⟩

end PinnedRows

variable {A B D : K} {s : ShapePair Y A B D} {a : ShapeBicat hY A} {b : ShapeBicat hY B}
  {d : ShapeBicat hY D} {w : CompObj hY s a b d} {d₀ d₃ : ShapeBicat hY D}

/-- **A handle beside a regular second factor.** The whole is the first factor bent. -/
theorem nonempty_arrowIso_bend_fst (M : PinnedRows w d₀ d₃) {g g' : a ⟶ a}
    (hg : edgeSource _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g.edge)
    (hg' : edgeTarget _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g'.edge)
    {u : levelPoint (Y.obj B) 1}
    (hu : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (Y.map s.sndMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u))
    {j : Fin 2}
    (hz : Nonempty ((imageHom hY s.sndMap w.snd_eq w.snd_eq).obj (M.handleRow j) ≅ 𝟙 b)) :
    Nonempty (Arrow.mk M.cell ≅ Arrow.mk (M.before ◁ ((CompObj.comp w w).map
      ((squareCell _ hg hg', 𝟙 (𝟙 b)) : (g, 𝟙 b) ⟶ (g', 𝟙 b)) ▷ M.after))) := by
  obtain ⟨e⟩ := M.nonempty_arrowIso_middle
  obtain rfl : g = (imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow 0) :=
    MarkedArr.ext' (hg.symm.trans (edgeSource_imageAt M.handle rfl _ _ _))
  obtain rfl : g' = (imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow 1) :=
    MarkedArr.ext' (hg'.symm.trans (edgeTarget_imageAt M.handle rfl _ _ _))
  have h₁ := imageHom_map_squareCell M.handle (f := M.handleRow 0) (f' := M.handleRow 1) rfl rfl
    s.fstMap w.fst_eq w.fst_eq
  have h₂ := imageHom_map_squareCell M.handle (f := M.handleRow 0) (f' := M.handleRow 1) rfl rfl
    s.sndMap w.snd_eq w.snd_eq
  have : IsIso ((imageHom hY s.sndMap w.snd_eq w.snd_eq).map M.handleCell) :=
    h₂ ▸ isIso_squareCell _ _ _ hu
  obtain ⟨r⟩ : Nonempty ((imageHom hY s.sndMap w.snd_eq w.snd_eq).obj (M.handleRow 0) ≅ 𝟙 b) := by
    fin_cases j
    exacts [hz, hz.map fun r =>
      asIso ((imageHom hY s.sndMap w.snd_eq w.snd_eq).map M.handleCell) ≪≫ r]
  obtain ⟨c⟩ := CompObj.nonempty_arrowIso_fst w w
    ((imageHom hY s.fstMap w.fst_eq w.fst_eq).map M.handleCell)
    ((imageHom hY s.sndMap w.snd_eq w.snd_eq).map M.handleCell) r
  rw [← h₁]
  exact ⟨e ≪≫ ((Bicategory.postcomposing d d d₃).obj M.after ⋙
    (Bicategory.precomposing d₀ d d₃).obj M.before).mapArrow.mapIso c⟩

/-- **A handle beside a regular first factor.** The whole is the second factor bent. -/
theorem nonempty_arrowIso_bend_snd (M : PinnedRows w d₀ d₃) {g g' : b ⟶ b}
    (hg : edgeSource _ (imageAt (pinnedMap (Y.map s.sndMap)) M.handle) = g.edge)
    (hg' : edgeTarget _ (imageAt (pinnedMap (Y.map s.sndMap)) M.handle) = g'.edge)
    {u : levelPoint (Y.obj A) 1}
    (hu : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (Y.map s.fstMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u))
    {j : Fin 2}
    (hz : Nonempty ((imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow j) ≅ 𝟙 a)) :
    Nonempty (Arrow.mk M.cell ≅ Arrow.mk (M.before ◁ ((CompObj.comp w w).map
      ((𝟙 (𝟙 a), squareCell _ hg hg') : (𝟙 a, g) ⟶ (𝟙 a, g')) ▷ M.after))) := by
  obtain ⟨e⟩ := M.nonempty_arrowIso_middle
  obtain rfl : g = (imageHom hY s.sndMap w.snd_eq w.snd_eq).obj (M.handleRow 0) :=
    MarkedArr.ext' (hg.symm.trans (edgeSource_imageAt M.handle rfl _ _ _))
  obtain rfl : g' = (imageHom hY s.sndMap w.snd_eq w.snd_eq).obj (M.handleRow 1) :=
    MarkedArr.ext' (hg'.symm.trans (edgeTarget_imageAt M.handle rfl _ _ _))
  have h₁ := imageHom_map_squareCell M.handle (f := M.handleRow 0) (f' := M.handleRow 1) rfl rfl
    s.fstMap w.fst_eq w.fst_eq
  have h₂ := imageHom_map_squareCell M.handle (f := M.handleRow 0) (f' := M.handleRow 1) rfl rfl
    s.sndMap w.snd_eq w.snd_eq
  have : IsIso ((imageHom hY s.fstMap w.fst_eq w.fst_eq).map M.handleCell) :=
    h₁ ▸ isIso_squareCell _ _ _ hu
  obtain ⟨r⟩ : Nonempty ((imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow 0) ≅ 𝟙 a) := by
    fin_cases j
    exacts [hz, hz.map fun r =>
      asIso ((imageHom hY s.fstMap w.fst_eq w.fst_eq).map M.handleCell) ≪≫ r]
  obtain ⟨c⟩ := CompObj.nonempty_arrowIso_snd w w
    ((imageHom hY s.fstMap w.fst_eq w.fst_eq).map M.handleCell)
    ((imageHom hY s.sndMap w.snd_eq w.snd_eq).map M.handleCell) r
  rw [← h₂]
  exact ⟨e ≪≫ ((Bicategory.postcomposing d d d₃).obj M.after ⋙
    (Bicategory.precomposing d₀ d d₃).obj M.before).mapArrow.mapIso c⟩

/-- **The member of an exchange.** Two members with the same outer columns and wholes in one
component, the handle first in one and second in the other, give conjugate bendings. -/
theorem nonempty_arrowIso_bendings {A' B' : K} {s' : ShapePair Y A' B' D} {a' : ShapeBicat hY A'}
    {b' : ShapeBicat hY B'} {d' : ShapeBicat hY D} {w' : CompObj hY s' a' b' d'}
    (M : PinnedRows w d₀ d₃) (M' : PinnedRows w' d₀ d₃)
    (h : SSet.π₀.mk M.whole = SSet.π₀.mk M'.whole) {φ φ' : Arrow (d₀ ⟶ d₃)}
    (e : Arrow.mk M.cell ≅ φ) (e' : Arrow.mk M'.cell ≅ φ') : Nonempty (φ ≅ φ') := by
  obtain ⟨c⟩ := nonempty_arrowIso_of_π₀_mk_eq M.whole (f := M.wholeRow 0) (f' := M.wholeRow 1)
    rfl rfl (g := M'.wholeRow 0) (g' := M'.wholeRow 1) rfl rfl h
  exact ⟨e.symm ≪≫ c ≪≫ e'⟩

end CobordismGeneral.Exchange
