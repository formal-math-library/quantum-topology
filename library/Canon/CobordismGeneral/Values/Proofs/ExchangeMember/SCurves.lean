import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SplitPins

/-!
# The S-curves of a member

Let a row of the handle of a member be refined by a triangle whose middle vertex lies over another
pair, and let the row before the handle followed by the composite of the first short edge have its
long edge in the component of a degenerate edge.  Then the row before the handle followed by that
composite is invertible.  So when one factor of the short edge is idle, the unit before the handle
followed by the whiskered counit is invertible: the S-curve of the member.

## Main definitions

* `CobordismGeneral.Exchange.HandleTriangle`: a triangle on a row of a handle with its curve.

## Main results

* `CobordismGeneral.Exchange.PinnedRows.exists_refinement`: pins of the triangle.
* `CobordismGeneral.Exchange.PinnedRows.exists_sCurve_fst`, `exists_sCurve_snd`: the S-curves.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Bicat

variable {X : Type*} [Bicategory X] {a b c : X} {f : a ⟶ b} {g : b ⟶ c}

/-- A 1-morphism which becomes invertible after an invertible one is invertible. -/
theorem isInvertible_of_comp_left (hf : IsInvertible f) (h : IsInvertible (f ≫ g)) :
    IsInvertible g := by
  obtain ⟨f', ⟨k⟩, ⟨l⟩⟩ := hf
  exact (IsInvertible.comp ⟨f, ⟨l.symm⟩, ⟨k.symm⟩⟩ h).of_iso
    ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso l g ≪≫ λ_ g)

/-- A 1-morphism which becomes invertible before an invertible one is invertible. -/
theorem isInvertible_of_comp_right (hg : IsInvertible g) (h : IsInvertible (f ≫ g)) :
    IsInvertible f := by
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := hg
  exact (h.comp ⟨g, ⟨l.symm⟩, ⟨k.symm⟩⟩).of_iso
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso f k.symm ≪≫ ρ_ f)

end Bicat

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{0})}
  {hY : IsSegalFamily Y} {A B D : K} {s : ShapePair Y A B D}
  {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B} {d d₀ d₃ d' : ShapeBicat hY D}
  {w : CompObj hY s a b d}

/-- The columns of an edge of a triangle. -/
theorem columnAt_edgeOf {W : SimplicialObject (SimplicialObject SSet.{0})} (T : levelPoint W 2)
    {i j : Fin 3} (hij : i ≤ j) (v : Fin 2) :
    columnAt v (edgeOf W T i j) = columnAt (![i, j] v) T :=
  (columnAt_faceAt _ v T).trans (congrArg (fun t => columnAt t T)
    (by fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right hij]))

/-- An edge of a pinned triangle as a 1-morphism between the marks of its columns. -/
def triangleHom {k : K} {x y : ShapeBicat hY k} (T : levelPoint (pinned (Y.obj k)) 2) {i j : Fin 3}
    (hij : i ≤ j) (hx : columnMark (columnAt i T) = x.mark)
    (hy : columnMark (columnAt j T) = y.mark) : x ⟶ y where
  edge := edgeOf _ T i j
  start_eq := (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ =>
      markOf (pinnedMark (Y.obj k)) (levelMap φ (edgeOf _ T i j)))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
    ((congrArg columnMark (columnAt_edgeOf T hij 0)).trans hx)
  end_eq := (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ =>
      markOf (pinnedMark (Y.obj k)) (levelMap φ (edgeOf _ T i j)))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
    ((congrArg columnMark (columnAt_edgeOf T hij 1)).trans hy)

/-- A triangle on the row `j` of a handle `H`, with middle vertex over the pair `x`, whose first
short edge is idle along `f` and, after the row `j` of the square `F` before the handle, bounds a
curve with long edge in the component of a degenerate edge. -/
structure HandleTriangle (s : ShapePair Y A B D) {I : K} (f : s.shape ⟶ I)
    (x : ShapeBicat hY s.shape) (j : Fin 2) (H : (((Y.obj s.shape) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (F : (((Y.obj D) _⦋1⦌) _⦋1⦌) _⦋0⦌) where
  /-- The triangle. -/
  triangle : levelPoint (Y.obj s.shape) 2
  long_eq : edgeOf _ triangle 0 2 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) H
  middle : SSet.π₀.mk (columnAt 1 triangle) =
    SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) x.mark)
  idle : ∃ o : levelPoint (Y.obj I) 0, SSet.π₀.mk (imageAt (Y.map f) (edgeOf _ triangle 0 1)) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) o)
  /-- The curve. -/
  curve : levelPoint (Y.obj D) 2
  curve_first : edgeOf _ curve 0 1 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) F
  curve_last : edgeOf _ curve 1 2 = imageAt (Y.map s.compMap) (edgeOf _ triangle 0 1)
  curve_idle : ∃ z : levelPoint (Y.obj D) 0, SSet.π₀.mk (edgeOf _ curve 0 2) =
    SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)

/-- A triangle on a row of a handle, read on an equal handle and an equal square before it. -/
@[simps]
def HandleTriangle.copy {I : K} {f : s.shape ⟶ I} {x : ShapeBicat hY s.shape} {j : Fin 2}
    {H H' : (((Y.obj s.shape) _⦋1⦌) _⦋1⦌) _⦋0⦌} {F F' : (((Y.obj D) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (T : HandleTriangle s f x j H F) (hH : H = H') (hF : F = F') :
    HandleTriangle s f x j H' F' where
  triangle := T.triangle
  long_eq := hH ▸ T.long_eq
  middle := T.middle
  idle := T.idle
  curve := T.curve
  curve_first := hF ▸ T.curve_first
  curve_last := T.curve_last
  curve_idle := T.curve_idle

namespace PinnedRows

variable (M : PinnedRows w d₀ d₃) (j : Fin 2) {w' : CompObj hY s a' b' d'}

/-- Pins of a triangle on a row of the handle, with its middle vertex over another pair. -/
theorem exists_handle_triangle (τ : levelPoint (Y.obj s.shape) 2)
    (hτ : edgeOf _ τ 0 2 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (imageAt (pinnedι _) M.handle))
    (hm : SSet.π₀.mk (columnAt 1 τ) =
      SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) w'.pair.mark)) :
    ∃ (cm : levelPoint (pinned (Y.obj s.shape)) 0) (L : levelPoint (pinned (Y.obj s.shape)) 2),
      imageAt (pinnedι _) cm = columnAt 1 τ ∧ columnMark cm = w'.pair.mark ∧
      mapPoint (pinnedι _) L = τ ∧
      (∀ v : Fin 3, columnAt v L = ![rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (columnAt 0 M.handle),
        cm, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (columnAt 1 M.handle)] v) ∧
      edgeOf _ L 0 2 = (M.handleRow j).edge ∧
      ∀ v : Fin 2, columnMark (columnAt (![0, 2] v) L) = w.pair.mark := by
  let r := SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  obtain ⟨cm, hcm, hcmm⟩ :=
    exists_pinned_column_of_π₀ (hY.row _) (columnAt 1 τ) w'.pair.mark hm
  -- the triangle on the row of the handle
  let c : Fin 3 → levelPoint (pinned (Y.obj s.shape)) 0 :=
    ![rowAt r (columnAt 0 M.handle), cm, rowAt r (columnAt 1 M.handle)]
  have hcol : ∀ v : Fin 2, imageAt (pinnedι _) (rowAt r (columnAt v M.handle)) =
      columnAt (![0, 2] v) τ := fun v => by
    rw [← columnAt_edgeOf τ (by decide) v, hτ, columnAt_rowAt, columnAt_imageAt, rowAt_imageAt]
  obtain ⟨L, hL, hLc⟩ := exists_pinned_columns (a := op ⦋2⦌) (b := op ⦋0⦌) τ c fun v => by
    fin_cases v
    exacts [hcol 0, hcm, hcol 1]
  have hLcol : ∀ v : Fin 3, columnAt v L = c v := hLc
  have hLmark : ∀ v : Fin 2, columnMark (columnAt (![0, 2] v) L) = w.pair.mark := fun v => by
    refine (congrArg columnMark (hLcol _)).trans (Eq.trans ?_ (M.mark v))
    fin_cases v <;> exact columnMark_rowAt _ _
  have hlong : edgeOf _ L 0 2 = (M.handleRow j).edge := by
    refine pinned_columns_ext ?_ fun v => ?_
    · exact (IsPinned.mapPoint_edgeOf (pinnedι _) L 0 2).trans
        ((congrArg (fun x => edgeOf _ x 0 2) hL).trans (hτ.trans (rowAt_imageAt _ _ _)))
    · refine (columnAt_edgeOf L (by decide) v).trans ((hLcol _).trans ?_)
      refine Eq.trans ?_ (columnAt_rowAt r v M.handle).symm
      fin_cases v <;> rfl
  exact ⟨cm, L, hcm, hcmm, hL, hLcol, hlong, hLmark⟩

/-- Both rows before the handle are the unit before it up to isomorphism. -/
theorem nonempty_rowHom_iso_before :
    Nonempty (rowHom M.first j (x := d₀) (y := d)
      ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)
      ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans (M.mark_middle 0)) ≅
        M.before) := by
  obtain ⟨u, hu⟩ := M.regular 0 (by decide)
  let e' : d₀ ⟶ d :=
    rowHom M.first 1 ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)
      ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans (M.mark_middle 0))
  let χ : M.before ⟶ e' := squareCell M.first rfl rfl
  have : IsIso χ := isIso_squareCell M.first (f := M.before) (f' := e') rfl rfl (u := u) hu
  fin_cases j
  exacts [⟨Iso.refl _⟩, ⟨(asIso χ).symm⟩]

/-- **A row of the handle refined.** Pins of a triangle on it whose middle vertex has another pair
as mark; the row before the handle followed by the composite of the first short edge is invertible
when its value is in the component of a degenerate edge. -/
theorem exists_refinement (w' : CompObj hY s a' b' d') {I : K} {f : s.shape ⟶ I}
    (T : HandleTriangle s f w'.pair j (imageAt (pinnedι _) M.handle)
      (imageAt (pinnedι _) M.first)) :
    ∃ (L : levelPoint (pinned (Y.obj s.shape)) 2) (t : w.pair ⟶ w'.pair) (t' : w'.pair ⟶ w.pair),
      mapPoint (pinnedι _) L = T.triangle ∧ edgeOf _ L 0 1 = t.edge ∧ edgeOf _ L 1 2 = t'.edge ∧
        edgeOf _ L 0 2 = (M.handleRow j).edge ∧
        IsInvertible (M.before ≫ (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj t) := by
  obtain ⟨z, h₀₂⟩ := T.curve_idle
  let τ := T.triangle
  let ρ := T.curve
  have hτ := T.long_eq
  have hm := T.middle
  have h₀₁ := T.curve_first
  have h₁₂ := T.curve_last
  let r := SimplexCategory.const ⦋0⦌ ⦋1⦌ j
  obtain ⟨cm, L, hcm, hcmm, hL, hLcol, hlong, hLmark⟩ := M.exists_handle_triangle j τ hτ hm
  let c : Fin 3 → levelPoint (pinned (Y.obj s.shape)) 0 :=
    ![rowAt r (columnAt 0 M.handle), cm, rowAt r (columnAt 1 M.handle)]
  have hL₁ : columnMark (columnAt 1 L) = w'.pair.mark := (congrArg columnMark (hLcol 1)).trans hcmm
  let t : w.pair ⟶ w'.pair := triangleHom L (i := 0) (j := 1) (by decide) (hLmark 0) hL₁
  let t' : w'.pair ⟶ w.pair := triangleHom L (i := 1) (j := 2) (by decide) hL₁ (hLmark 1)
  -- the triangle on the row before the handle
  let e : d₀ ⟶ d :=
    rowHom M.first j ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)
      ((congrArg columnMark (columnAt_faceAt _ 1 M.member)).trans (M.mark_middle 0))
  let q := (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj t
  let c' : Fin 3 → levelPoint (pinned (Y.obj D)) 0 :=
    ![columnAt 0 e.edge, columnAt 1 e.edge, imageAt (pinnedMap (Y.map s.compMap)) cm]
  have hevalue : mapPoint (pinnedι _) e.edge = edgeOf _ ρ 0 1 :=
    (rowAt_imageAt _ _ M.first).symm.trans h₀₁.symm
  have htvalue : mapPoint (pinnedι _) q.edge = edgeOf _ ρ 1 2 := by
    refine (congrArg (mapPoint (pinnedι _)) (edge_imageHom hY _ _ _ t)).trans ?_
    refine (imageAt_pinnedι_map s.compMap _).trans (Eq.trans ?_ h₁₂.symm)
    exact congrArg (imageAt _) ((IsPinned.mapPoint_edgeOf (pinnedι _) L 0 1).trans
      (congrArg (fun x => edgeOf _ x 0 1) hL))
  have hc' : ∀ v : Fin 3, imageAt (pinnedι _) (c' v) = columnAt v ρ := fun v => by
    fin_cases v
    · exact (columnAt_imageAt _ _ e.edge).symm.trans ((congrArg (columnAt 0) hevalue).trans
        (columnAt_edgeOf ρ (by decide) 0))
    · exact (columnAt_imageAt _ _ e.edge).symm.trans ((congrArg (columnAt 1) hevalue).trans
        (columnAt_edgeOf ρ (by decide) 1))
    · refine (imageAt_pinnedι_map s.compMap cm).trans ?_
      rw [hcm]
      exact ((congrArg (imageAt _) (columnAt_edgeOf τ (by decide : (0 : Fin 3) ≤ 1) 1)).symm.trans
        (columnAt_imageAt _ _ _).symm).trans ((congrArg (columnAt 1) h₁₂.symm).trans
          (columnAt_edgeOf ρ (by decide) 1))
  obtain ⟨R, hR, hRc⟩ := exists_pinned_columns (a := op ⦋2⦌) (b := op ⦋0⦌) ρ c' hc'
  have hRcol : ∀ v : Fin 3, columnAt v R = c' v := hRc
  have hRvalue : ∀ i k : Fin 3, mapPoint (pinnedι _) (edgeOf _ R i k) = edgeOf _ ρ i k :=
    fun i k => (IsPinned.mapPoint_edgeOf (pinnedι _) R i k).trans
      (congrArg (fun x => edgeOf _ x i k) hR)
  have h01 : edgeOf _ R 0 1 = e.edge := by
    refine pinned_columns_ext ((hRvalue 0 1).trans hevalue.symm) fun v => ?_
    refine (columnAt_edgeOf R (by decide) v).trans ((hRcol _).trans ?_)
    fin_cases v <;> rfl
  have hmiddle : columnAt 1 M.first =
      imageAt (pinnedMap (Y.map s.compMap)) (columnAt 0 M.handle) := by
    have e₀ : columnAt (0 : Fin 2) (squareImage (between (m := 3) 1 2) M.member) =
        columnAt 1 M.member :=
      columnAt_faceAt _ _ _
    have e₁ : columnAt 1 M.first = columnAt 1 M.member := columnAt_faceAt _ _ _
    rw [e₁, ← e₀, M.middle, columnAt_imageAt]
  have hqcol : ∀ v : Fin 2, columnAt v q.edge =
      imageAt (pinnedMap (Y.map s.compMap)) (c (![0, 1] v)) := fun v =>
    (congrArg (columnAt v) (edge_imageHom hY _ _ _ t)).trans ((columnAt_imageAt _ _ _).trans
      (congrArg (imageAt _) ((columnAt_edgeOf L (by decide) v).trans (hLcol _))))
  have h₁ : columnAt 1 e.edge = columnAt 0 q.edge := by
    rw [hqcol 0]
    exact (columnAt_rowAt r 1 M.first).trans
      ((congrArg (rowAt r) hmiddle).trans (rowAt_imageAt _ _ _))
  have h12 : edgeOf _ R 1 2 = q.edge := by
    refine pinned_columns_ext ((hRvalue 1 2).trans htvalue.symm) fun v => ?_
    refine (columnAt_edgeOf R (by decide) v).trans ((hRcol _).trans ?_)
    fin_cases v
    · exact h₁
    · exact (hqcol 1).symm
  let l : d₀ ⟶ d' := triangleHom R (i := 0) (j := 2) (by decide)
    ((congrArg columnMark (hRcol 0)).trans
      (((congrArg columnMark (columnAt_rowAt r 0 M.first)).trans (columnMark_rowAt _ _)).trans
        ((congrArg columnMark (columnAt_faceAt _ 0 M.member)).trans M.mark_first)))
    (((congrArg columnMark (hRcol 2)).trans (columnMark_imageAt _ _)).trans
      ((congrArg _ hcmm).trans (congrArg MarkedBicat.mark w'.comp_eq)))
  obtain ⟨i⟩ := nonempty_iso_comp_of_triangle R (l := l) h01 h12 rfl
  have hl : IsInvertible l :=
    isInvertible_of_π₀_eq_degenerate (hY.row D) (hY.column D) l z
      ((congrArg SSet.π₀.mk (hRvalue 0 2)).trans h₀₂)
  obtain ⟨φ⟩ := M.nonempty_rowHom_iso_before j
  exact ⟨L, t, t', hL, rfl, rfl, hlong,
    hl.of_iso (i ≪≫ Bicategory.whiskerRightIso φ q)⟩

/-- A factor of an edge of a triangle over one in the component of a degenerate edge is
invertible. -/
theorem isInvertible_image_of_π₀ {k' k : K} {x y : ShapeBicat hY k'} (p : k' ⟶ k)
    {e e' : ShapeBicat hY k} (hx : (shapeMap hY p).obj x = e) (hy : (shapeMap hY p).obj y = e')
    {t : x ⟶ y} {σt : levelPoint (Y.obj k') 1} (ht : mapPoint (pinnedι _) t.edge = σt)
    {z : levelPoint (Y.obj k) 0}
    (hz : SSet.π₀.mk (imageAt (Y.map p) σt) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    IsInvertible ((imageHom hY p hx hy).obj t) := by
  refine isInvertible_of_π₀_eq_degenerate (hY.row k) (hY.column k) _ z (Eq.trans ?_ hz)
  subst ht
  exact congrArg SSet.π₀.mk ((congrArg (mapPoint (pinnedι _)) (edge_imageHom hY p hx hy t)).trans
    (imageAt_pinnedι_map p _))

/-- **The S-curve with the handle first.** -/
theorem exists_sCurve_fst {η : d₀ ⟶ d} {ε : d₀ ⟶ d₀} (hε : IsInvertible ε)
    (i : M.before ≅ ε ≫ η) (w' : CompObj hY s a' b d')
    (T : HandleTriangle s s.sndMap w'.pair j (imageAt (pinnedι _) M.handle)
      (imageAt (pinnedι _) M.first)) :
    ∃ (L : levelPoint (pinned (Y.obj s.shape)) 2) (t : w.pair ⟶ w'.pair) (t' : w'.pair ⟶ w.pair),
      mapPoint (pinnedι _) L = T.triangle ∧ edgeOf _ L 0 1 = t.edge ∧ edgeOf _ L 1 2 = t'.edge ∧
        edgeOf _ L 0 2 = (M.handleRow j).edge ∧
        IsInvertible (η ≫ (CompObj.whiskRight w w').obj
          ((imageHom hY s.fstMap w.fst_eq w'.fst_eq).obj t)) := by
  obtain ⟨L, t, t', hL, ht, ht', hlong, h⟩ := M.exists_refinement j w' T
  obtain ⟨o, hidle⟩ := T.idle
  refine ⟨L, t, t', hL, ht, ht', hlong, ?_⟩
  let p := (imageHom hY s.fstMap w.fst_eq w'.fst_eq).obj t
  let q := (imageHom hY s.sndMap w.snd_eq w'.snd_eq).obj t
  have hq : IsInvertible q := isInvertible_image_of_π₀ _ _ _
    ((congrArg (mapPoint (pinnedι _)) ht.symm).trans
      ((IsPinned.mapPoint_edgeOf (pinnedι _) L 0 1).trans
        (congrArg (fun x => edgeOf _ x 0 1) hL))) hidle
  let e : (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj t ≅
      (CompObj.whiskRight w w').obj p ≫ (CompObj.whiskLeft w' w').obj q :=
    ((CompObj.pairIso w w').app t).symm ≪≫
      (CompObj.comp w w').mapIso (Iso.prod (ρ_ p).symm (λ_ q).symm) ≪≫
      (CompObj.interchangeApp w w' w' p (𝟙 b) (𝟙 a') q).symm
  exact isInvertible_of_comp_right (CompObj.isInvertible_whiskLeft w' w' hq)
    ((isInvertible_of_comp_left hε (h.of_iso (Bicategory.whiskerRightIso i _ ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso ε (Bicategory.whiskerLeftIso η e)))).of_iso
      (α_ _ _ _).symm)

/-- **The S-curve with the handle second.** -/
theorem exists_sCurve_snd {η : d₀ ⟶ d} {ε : d₀ ⟶ d₀} (hε : IsInvertible ε)
    (i : M.before ≅ ε ≫ η) (w' : CompObj hY s a b' d')
    (T : HandleTriangle s s.fstMap w'.pair j (imageAt (pinnedι _) M.handle)
      (imageAt (pinnedι _) M.first)) :
    ∃ (L : levelPoint (pinned (Y.obj s.shape)) 2) (t : w.pair ⟶ w'.pair) (t' : w'.pair ⟶ w.pair),
      mapPoint (pinnedι _) L = T.triangle ∧ edgeOf _ L 0 1 = t.edge ∧ edgeOf _ L 1 2 = t'.edge ∧
        edgeOf _ L 0 2 = (M.handleRow j).edge ∧
        IsInvertible (η ≫ (CompObj.whiskLeft w w').obj
          ((imageHom hY s.sndMap w.snd_eq w'.snd_eq).obj t)) := by
  obtain ⟨L, t, t', hL, ht, ht', hlong, h⟩ := M.exists_refinement j w' T
  obtain ⟨o, hidle⟩ := T.idle
  refine ⟨L, t, t', hL, ht, ht', hlong, ?_⟩
  let p := (imageHom hY s.fstMap w.fst_eq w'.fst_eq).obj t
  let q := (imageHom hY s.sndMap w.snd_eq w'.snd_eq).obj t
  have hp : IsInvertible p := isInvertible_image_of_π₀ _ _ _
    ((congrArg (mapPoint (pinnedι _)) ht.symm).trans
      ((IsPinned.mapPoint_edgeOf (pinnedι _) L 0 1).trans
        (congrArg (fun x => edgeOf _ x 0 1) hL))) hidle
  let e : (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj t ≅
      (CompObj.whiskLeft w w').obj q ≫ (CompObj.whiskRight w' w').obj p :=
    ((CompObj.pairIso w w').app t).symm ≪≫
      (CompObj.comp w w').mapIso (Iso.prod (λ_ p).symm (ρ_ q).symm) ≪≫
      (CompObj.interchangeApp w w' w' (𝟙 a) q p (𝟙 b')).symm
  exact isInvertible_of_comp_right (CompObj.isInvertible_whiskRight w' w' hp)
    ((isInvertible_of_comp_left hε (h.of_iso (Bicategory.whiskerRightIso i _ ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso ε (Bicategory.whiskerLeftIso η e)))).of_iso
      (α_ _ _ _).symm)

end PinnedRows

end CobordismGeneral.Exchange
