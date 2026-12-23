/-
The values on a sign cut at its middle, from the members alone.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PairValues
import Canon.FusionFieldTheory.Proofs.Extension.RowArrow
import Canon.FusionFieldTheory.Proofs.Extension.SignValues

/-!
# Readings of the squares of a sign

A pinned square of pairs, idle on one side and in its second component, has values on its rows
with transports along its columns, and a cell of the boundaries along which the idle row has as
value the right unitor. When its fold is the first part of a pinned square cut in two, whose
second part is degenerate, this gives the values of one sign: the folded values of the pair, the
values beside the strand, which agree along it, and the pastings on the whole rows.

## Main definitions

* `FusionFieldTheory.Extension.RowMembers.PairReading`: a pinned square of pairs read at one
  boundary; `PairReading.elbow`: values beside it.

## Main results

* `FusionFieldTheory.Extension.RowMembers.nonempty_pairReading_upper`,
  `nonempty_pairReading_lower`: **readings of squares idle on one side**.
* `FusionFieldTheory.Extension.RowMembers.PairReading.exists_signValues`: **the values of a
  sign**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open SimplexCategory (δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe w v t

/-- A value at moved boundaries, along a cell. -/
theorem conj_square {B : Type t} [Bicategory.{w, v} B] {e T o : B} {P Q F : e ⟶ T}
    {g g' : T ⟶ o} {G G' : e ⟶ o} {η : P ≅ Q} (ν : Q ≅ F) {V : P ≫ g ⟶ G} {τ : G ⟶ G'}
    {ψ : g ⟶ g'} {V' : Q ≫ g' ⟶ G'} (h : V ≫ τ = η.hom ▷ g ≫ Q ◁ ψ ≫ V') :
    (η ≪≫ ν).inv ▷ g ≫ V ≫ τ = F ◁ ψ ≫ ν.inv ▷ g' ≫ V' := by
  simp [h, Bicategory.whisker_exchange_assoc]

/-- An idle value moved along a cell of its boundary is idle. -/
theorem inv_whiskerRight_idle {B : Type t} [Bicategory.{w, v} B] {e T : B} {P P' : e ⟶ T}
    (ω : P ≅ P') {θ : T ⟶ T} (q : θ ⟶ 𝟙 T) :
    ω.inv ▷ θ ≫ P ◁ q ≫ (ρ_ P).hom ≫ ω.hom = P' ◁ q ≫ (ρ_ P').hom := by
  rw [← Bicategory.rightUnitor_naturality, Bicategory.whisker_exchange_assoc,
    ← Bicategory.comp_whiskerRight_assoc]
  simp

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z}

namespace RowMembers

/-- A pinned square of pairs read at its first upper boundary: values on its rows, transports
along its columns, and a cell from the last upper boundary along which the second component of
the lower value is idle. -/
structure PairReading (D₂ : RowMembers φ 2) {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
    {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
    {u : levelPoint (pinned (labelCells Z 2)) 0} (hW : IsStrictBoundary φ W 2 h₂)
    (hu : imageAt (pinnedι _) u = headValue h₂ 0) (hF : Canon.IsInjectivelyFibrant Z)
    {e p q T : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e) (wP : TensorObj hZ p q T)
    (z : (D₂.Pins 1 1) _⦋0⦌) (θ θ' : wP.pair ⟶ wP.pair) where
  /-- The first lower boundary. -/
  P : ue.pair ⟶ wP.pair
  /-- The first upper boundary. -/
  P' : ue.pair ⟶ wP.pair
  /-- The last lower boundary. -/
  Q : ue.pair ⟶ wP.pair
  /-- The last upper boundary. -/
  Q' : ue.pair ⟶ wP.pair
  /-- The value on the lower row. -/
  lower : P ≫ θ ⟶ Q
  /-- The value on the upper row. -/
  upper : P' ≫ θ' ⟶ Q'
  /-- The transport along the first column. -/
  ω : P ≅ P'
  /-- The transport along the last column. -/
  η : Q ≅ Q'
  /-- The cell between the upper boundaries. -/
  ν : Q' ≅ P'
  isRowValue_lower : IsRowValue W u ((D₂.squareRow 0 ≫ D₂.curve 1).app (op ⦋0⦌) z) lower
  isRowValue_upper : IsRowValue W u ((D₂.squareRow 1 ≫ D₂.curve 1).app (op ⦋0⦌) z) upper
  isTransport_first : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 0).app (op ⦋0⦌) z) ω
  isTransport_last : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 1).app (op ⦋0⦌) z) η
  idle : ∃ r : (labelHom hZ sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 q,
    sndValue ue wP P' (ω.inv ▷ θ ≫ lower ≫ η.hom ≫ ν.hom) = _ ◁ r.hom ≫ (ρ_ _).hom

section Idle

variable {D₂ : RowMembers φ 2} {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells Z 2)) 0}
  (hW : IsStrictBoundary φ W 2 h₂) (hu : imageAt (pinnedι _) u = headValue h₂ 0)
  (hF : Canon.IsInjectivelyFibrant Z)
  {e p q T : LabelBicat hZ oneLabel} (ue : TensorObj hZ e e e) (wP : TensorObj hZ p q T)
  (hue : markOf (pinnedMark _) u = ue.pair.mark)
  {z : (D₂.Pins 1 1) _⦋0⦌} {θ θ' : wP.pair ⟶ wP.pair}
  (hθ : edgeSource (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = θ.edge)
  (hθ' : edgeTarget (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = θ'.edge)

include hue hθ hθ' in
/-- The values on the rows and the transports along the columns of a square of pairs. -/
theorem exists_pairValues : ∃ (P P' Q Q' : ue.pair ⟶ wP.pair) (V : P ≫ θ ⟶ Q)
    (V' : P' ≫ θ' ⟶ Q') (ω : P ≅ P') (η : Q ≅ Q'),
    IsRowValue W u ((D₂.squareRow 0 ≫ D₂.curve 1).app (op ⦋0⦌) z) V ∧
      IsRowValue W u ((D₂.squareRow 1 ≫ D₂.curve 1).app (op ⦋0⦌) z) V' ∧
      D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 0).app (op ⦋0⦌) z) ω ∧
      D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 1).app (op ⦋0⦌) z) η := by
  have hr : ∀ j : Fin 2, (pullback.fst _ _ : D₂.Pins 1 0 ⟶ _).app (op ⦋0⦌)
      ((D₂.squareRow j).app (op ⦋0⦌) z) = (![θ, θ'] j).edge := fun j ↦ by
    rw [D₂.fst_pinMap_app, faceAt_id]
    fin_cases j
    exacts [hθ, hθ']
  let pt := fun (j v : Fin 2) ↦ (D₂.pinMap (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).app (op ⦋0⦌)
    ((D₂.squareRow j).app (op ⦋0⦌) z)
  have hm : ∀ j v, columnMark ((pullback.fst _ _ : D₂.Pins 0 0 ⟶ _).app (op ⦋0⦌) (pt j v)) =
      wP.pair.mark := fun j v ↦ by
    refine (congrArg columnMark (D₂.fst_pinMap_app _ _ _)).trans ?_
    rw [hr, rowAt_id]
    fin_cases v
    · exact (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (![θ, θ'] j).start_eq
    · exact (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (![θ, θ'] j).end_eq
  choose B hB using fun j v ↦ D₂.exists_boundaryHom hW hu hue (pt j v) (hm j v)
  obtain ⟨V, hV⟩ := D₂.exists_rowValue_pins hW hu _ (hr 0).symm (hB 0 0) (hB 0 1)
  obtain ⟨V', hV'⟩ := D₂.exists_rowValue_pins hW hu _ (hr 1).symm (hB 1 0) (hB 1 1)
  have hc : ∀ j v, pt j v = (D₂.colEnd j).app (op ⦋0⦌) ((D₂.squareColumn v).app (op ⦋0⦌) z) :=
    fun j v ↦ congrArg (fun k : D₂.Pins 1 1 ⟶ D₂.Pins 0 0 ↦ k.app (op ⦋0⦌) z)
      (?_ : D₂.squareRow j ≫ D₂.pinMap (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌) =
        D₂.squareColumn v ≫ D₂.colEnd j)
  · obtain ⟨ω, hω⟩ := D₂.exists_transport_pins hW hu hF
      ((D₂.squareColumn 0).app (op ⦋0⦌) z) ((hB 0 0).trans (by rw [hc]))
      ((hB 1 0).trans (by rw [hc]))
    obtain ⟨η, hη⟩ := D₂.exists_transport_pins hW hu hF
      ((D₂.squareColumn 1).app (op ⦋0⦌) z) ((hB 0 1).trans (by rw [hc]))
      ((hB 1 1).trans (by rw [hc]))
    exact ⟨_, _, _, _, V, V', ω, η, hV, hV', hω, hη⟩
  · rw [pinMap_comp, pinMap_comp]
    simp only [Category.id_comp, Category.comp_id]

include hW hu hue in
/-- A value on a row over a curve joined to a still one is invertible. -/
theorem isIso_of_edge (j : Fin 2) {R : wP.pair ⟶ wP.pair}
    (hR : (pullback.fst _ _ : D₂.Pins 1 0 ⟶ _).app (op ⦋0⦌)
      ((D₂.squareRow j).app (op ⦋0⦌) z) = R.edge)
    {κ₀ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌}
    (γ : SSet.Edge ((D₂.squareRow j ≫ D₂.curve 1).app (op ⦋0⦌) z) (stillCut 1 κ₀))
    {P Q : ue.pair ⟶ wP.pair} {V : P ≫ R ⟶ Q}
    (hV : IsRowValue W u ((D₂.squareRow j ≫ D₂.curve 1).app (op ⦋0⦌) z) V) : IsIso V := by
  have := hV.isIso_homMk_of_path hW hu hue γ (hR ▸ D₂.imageAt_fst _)
  exact (BicatCoslice.isStrong_of_isIso
    (BicatCoslice.homMk (X := (⟨_, P⟩ : BicatCoslice ue.pair)) (Y := ⟨_, Q⟩) R V)).isTight.isIso

include hue hθ hθ' in
/-- **A square idle on its upper side** has a reading. -/
theorem nonempty_pairReading_upper (hW₁ : IsStrictBoundary φ W 1 h₁)
    {D₁ : RowMembers φ 1} (L : LabelMap sndLabel D₂ D₁)
    (hu₁ : imageAt (pinnedι _) (labelPin sndLabel u) = headValue h₁ 0)
    (d : (D₁.members.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hd : SSet.π₀.mk ((L.app 1 1).app (op ⦋0⦌)
        ((pullback.snd _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = SSet.π₀.mk
      ((D₁.members.map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d))
    [IsIso ((labelHom hZ sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ'))]
    {κ₀ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌}
    (γ : SSet.Edge ((D₂.squareRow 1 ≫ D₂.curve 1).app (op ⦋0⦌) z) (stillCut 1 κ₀))
    (r : θ' ≅ 𝟙 wP.pair) : Nonempty (D₂.PairReading hW hu hF ue wP z θ θ') := by
  obtain ⟨P, P', Q, Q', V, V', ω, η, hV, hV', hω, hη⟩ :=
    exists_pairValues hW hu hF ue wP hue hθ hθ'
  have := isIso_of_edge hW hu ue wP hue 1 ((D₂.fst_pinMap_app _ _ _).trans
    (by rw [faceAt_id]; exact hθ')) γ hV'
  let ν : Q' ≅ P' := (asIso V').symm ≪≫ Bicategory.whiskerLeftIso P' r ≪≫ ρ_ P'
  refine ⟨⟨P, P', Q, Q', V, V', ω, η, ν, hV, hV', hω, hη,
    asIso ((labelHom hZ sndLabel wP.snd_eq wP.snd_eq).map
      (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ')) ≪≫
      ((labelHom hZ sndLabel wP.snd_eq wP.snd_eq).mapIso r ≪≫
        labelHomId hZ sndLabel wP.snd_eq), ?_⟩⟩
  rw [LabelMap.sndValue_square hθ hθ' hW₁ hV hV' hω hη L hu₁ ν d hd,
    show V' ≫ ν.hom = P' ◁ r.hom ≫ (ρ_ P').hom by simp [ν],
    show sndValue ue wP P' (P' ◁ r.hom ≫ (ρ_ P').hom) = _ from
      labelTriangle_idle ue.snd_eq wP.snd_eq P' r]
  simp
  rfl

include hue hθ hθ' in
/-- **A square idle on its lower side** has a reading. -/
theorem nonempty_pairReading_lower {κ₀ : (F.obj (lineIndex 2 ⦋0⦌)) _⦋0⦌}
    (γ : SSet.Edge ((D₂.squareRow 0 ≫ D₂.curve 1).app (op ⦋0⦌) z) (stillCut 1 κ₀))
    (r : θ ≅ 𝟙 wP.pair) : Nonempty (D₂.PairReading hW hu hF ue wP z θ θ') := by
  obtain ⟨P, P', Q, Q', V, V', ω, η, hV, hV', hω, hη⟩ :=
    exists_pairValues hW hu hF ue wP hue hθ hθ'
  have := isIso_of_edge hW hu ue wP hue 0 ((D₂.fst_pinMap_app _ _ _).trans
    (by rw [faceAt_id]; exact hθ)) γ hV
  let ν : Q' ≅ P' :=
    η.symm ≪≫ (asIso V).symm ≪≫ Bicategory.whiskerLeftIso P r ≪≫ ρ_ P ≪≫ ω
  refine ⟨⟨P, P', Q, Q', V, V', ω, η, ν, hV, hV', hω, hη,
    (labelHom hZ sndLabel wP.snd_eq wP.snd_eq).mapIso r ≪≫ labelHomId hZ sndLabel wP.snd_eq, ?_⟩⟩
  rw [show ω.inv ▷ θ ≫ V ≫ η.hom ≫ ν.hom = P' ◁ r.hom ≫ (ρ_ P').hom by
    simp [ν, inv_whiskerRight_idle]]
  exact labelTriangle_idle ue.snd_eq wP.snd_eq P' r

end Idle

variable {D₂ : RowMembers φ 2} {D₁ : RowMembers φ 1}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells Z 2)) 0} {hW : IsStrictBoundary φ W 2 h₂}
  {hu : imageAt (pinnedι _) u = headValue h₂ 0} {hF : Canon.IsInjectivelyFibrant Z}
  {e p q T o x y a b : LabelBicat hZ oneLabel} {ue : TensorObj hZ e e e}
  {wP : TensorObj hZ p q T} {z : (D₂.Pins 1 1) _⦋0⦌} {θ θ' : wP.pair ⟶ wP.pair}

/-- A value beside the fold of the last lower boundary, read at the fold of the first upper one
through the cells of a reading. -/
abbrev PairReading.elbow (pr : D₂.PairReading hW hu hF ue wP z θ θ') {g : T ⟶ o} {G G' : e ⟶ o}
    (τ : G ≅ G') (Vg : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.Q ≫ g ⟶ G) :
    (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.P' ≫ g ⟶ G' :=
  ((labelHom hZ gammaFold ue.fold_eq wP.fold_eq).mapIso pr.η ≪≫
      (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).mapIso pr.ν).inv ▷ g ≫ Vg ≫ τ.hom

/-- Edges of the rows of a square of triangles at a vertex. -/
theorem levelMap_edgeOf {n : ℕ} (Q : levelPoint (pinned (labelCells Z 1)) n) {i j : Fin (n + 1)}
    (hij : i ≤ j) {a b : LabelBicat hZ oneLabel} {R : a ⟶ b} (h : edgeOf _ Q i j = R.edge) :
    startOf R.edge = levelMap (const ⦋0⦌ ⦋n⦌ i) Q ∧ endOf R.edge = levelMap (const ⦋0⦌ ⦋n⦌ j) Q :=
  h ▸ IsPinned.levelMap_edge_vertex Q hij

/-- Boundaries at two cuts of a row give the value on the row between them. -/
theorem exists_rowValue_of_cuts (hW₁ : IsStrictBoundary φ W 1 h₁)
    {u₁ : levelPoint (pinned (labelCells Z 1)) 0}
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) {n : ℕ}
    {K : levelPoint (pinned (labelCells Z 1)) n} {κ : (F.obj (lineIndex 1 ⦋n⦌)) _⦋0⦌}
    (hK : mapPoint (pinnedι _) K = (curveCells φ 1 n 0).app (op ⦋0⦌) κ) (α : ⦋1⦌ ⟶ ⦋n⦌)
    (r : Fin (n + 1)) (s : Fin (n + 1)) (hr : const ⦋0⦌ ⦋1⦌ 0 ≫ α = const ⦋0⦌ ⦋n⦌ r)
    (hs : const ⦋0⦌ ⦋1⦌ 1 ≫ α = const ⦋0⦌ ⦋n⦌ s) {e c d : LabelBicat hZ oneLabel} {R : c ⟶ d}
    (hR : levelMap α K = R.edge) {P : e ⟶ c} {P' : e ⟶ d}
    (hP : IsBoundary W u₁ (cutsAt (const ⦋0⦌ ⦋n⦌ r) κ) (levelMap (const ⦋0⦌ ⦋n⦌ r) K) P.edge)
    (hP' : IsBoundary W u₁ (cutsAt (const ⦋0⦌ ⦋n⦌ s) κ) (levelMap (const ⦋0⦌ ⦋n⦌ s) K) P'.edge) :
    ∃ V : P ≫ R ⟶ P', IsRowValue W u₁ (cutsAt α κ) V := by
  have h₀ : startOf R.edge = levelMap (const ⦋0⦌ ⦋n⦌ r) K :=
    (congrArg (levelMap _) hR.symm).trans
      (IsPinned.levelMap_levelMap ((congrArg (· ≫ α) (by decide)).trans hr) K)
  have h₁ : endOf R.edge = levelMap (const ⦋0⦌ ⦋n⦌ s) K :=
    (congrArg (levelMap _) hR.symm).trans
      (IsPinned.levelMap_levelMap ((congrArg (· ≫ α) (by decide)).trans hs) K)
  refine exists_isRowValue hW₁ hu₁ ?_ ?_ ?_
  · exact hR ▸ (levelMap_mapPoint (pinnedι _) _ K).symm.trans ((congrArg (levelMap _) hK).trans
      (congrArg (fun t : F.obj (lineIndex 1 ⦋n⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ)
        (curveCells_map φ α (𝟙 ⦋0⦌))))
  · rw [h₀, cutsAt_cutsAt, hr]
    exact hP
  · rw [h₁, cutsAt_cutsAt, hs]
    exact hP'

set_option maxHeartbeats 800000 in
/-- **The values of a sign.** The fold of a reading of a square of pairs is the first part of a
square cut in two whose second part is degenerate. The values on the rows of the second part and
of the whole, read at one boundary, satisfy the equations of the saddle relation. -/
theorem PairReading.exists_signValues (pr : D₂.PairReading hW hu hF ue wP z θ θ')
    (L : LabelMap gammaFold D₂ D₁) (hW₁ : IsStrictBoundary φ W 1 h₁)
    (hu₁ : imageAt (pinnedι _) (labelPin gammaFold u) = headValue h₁ 0)
    (hue₁ : markOf (pinnedMark _) (labelPin gammaFold u) = e.mark)
    (zT : (D₁.Pins 2 1) _⦋0⦌)
    (hz : (L.pins 1 1).app (op ⦋0⦌) z = (D₁.pinMap (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)
    {K : ((pinned (labelCells Z 1) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hK : (pullback.fst _ _ : D₁.Pins 2 1 ⟶ _).app (op ⦋0⦌) zT = K)
    {KR : ((pinned (labelCells Z 2) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hKR : squareImage (δ (0 : Fin 3)) K = labelPin gammaFold KR)
    (d : (D₁.members.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hd : SSet.π₀.mk ((pullback.snd _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D₁.pinMap (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) = SSet.π₀.mk
      ((D₁.members.map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d))
    {v : TensorObj hZ x y T} {w' : TensorObj hZ a b o} {k k' : v.pair ⟶ w'.pair} {l l' : T ⟶ o}
    (hk : edgeSource _ KR = k.edge) (hk' : edgeTarget _ KR = k'.edge)
    (hf₀ : edgeOf _ (edgeSource _ K) 0 1 =
      ((labelHom hZ gammaFold wP.fold_eq wP.fold_eq).obj θ).edge)
    (hg₀ : edgeOf _ (edgeSource _ K) 1 2 =
      ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k).edge)
    (hl₀ : edgeOf _ (edgeSource _ K) 0 2 = l.edge)
    (hf₁ : edgeOf _ (edgeTarget _ K) 0 1 =
      ((labelHom hZ gammaFold wP.fold_eq wP.fold_eq).obj θ').edge)
    (hg₁ : edgeOf _ (edgeTarget _ K) 1 2 =
      ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k').edge)
    (hl₁ : edgeOf _ (edgeTarget _ K) 0 2 = l'.edge) :
    ∃ (fo₀ fo : e ⟶ o) (U : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.P ≫ l ⟶ fo₀)
      (U' : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.P' ≫ l' ⟶ fo) (τ : fo₀ ≅ fo)
      (Vg : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.Q ≫
        (labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k ⟶ fo₀)
      (A' : (labelHom hZ gammaFold ue.fold_eq wP.fold_eq).obj pr.P' ≫
        (labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k' ⟶ fo),
      IsRowValue W (labelPin gammaFold u) ((D₁.squareRow 0 ≫ D₁.curve 1).app (op ⦋0⦌)
        ((D₁.pinMap (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) Vg ∧
      IsRowValue W (labelPin gammaFold u) ((D₁.squareRow 0 ≫ D₁.curve 1).app (op ⦋0⦌)
        ((D₁.pinMap (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) U ∧
      IsRowValue W (labelPin gammaFold u) ((D₁.squareRow 1 ≫ D₁.curve 1).app (op ⦋0⦌)
        ((D₁.pinMap (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) U' ∧
      D₁.IsTransport hW₁ hu₁ hZ hF ((D₁.squareColumn 0).app (op ⦋0⦌)
          ((D₁.pinMap (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT))
        ((labelHom hZ gammaFold ue.fold_eq wP.fold_eq).mapIso pr.ω) ∧
      D₁.IsTransport hW₁ hu₁ hZ hF ((D₁.squareColumn 1).app (op ⦋0⦌)
          ((D₁.pinMap (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT)) τ ∧
      pr.elbow τ Vg = _ ◁ (labelHom hZ gammaFold v.fold_eq w'.fold_eq).map
          (HoPoint.edgeHom (p := k.point) (q := k'.point) KR hk hk' : k ⟶ k') ≫ A' ∧
      ((labelHom hZ gammaFold ue.fold_eq wP.fold_eq).mapIso pr.ω).inv ▷ l ≫ U ≫ τ.hom =
        _ ◁ (isoOfCell (rowComp hf₀ hg₀ hl₀)).hom ≫ (α_ _ _ _).inv ≫
          foldValue ue wP pr.P' (Iso.refl _)
            (pr.ω.inv ▷ θ ≫ pr.lower ≫ pr.η.hom ≫ pr.ν.hom) ▷ _ ≫ pr.elbow τ Vg ∧
      U' = _ ◁ (isoOfCell (rowComp hf₁ hg₁ hl₁)).hom ≫ (α_ _ _ _).inv ≫
        foldValue ue wP pr.P' (Iso.refl _) (pr.upper ≫ pr.ν.hom) ▷ _ ≫ A' := by
  subst hK
  let Φ := labelHom hZ gammaFold ue.fold_eq wP.fold_eq
  let rT := fun j : Fin 2 ↦ (D₁.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j)).app (op ⦋0⦌) zT
  let κ := fun j : Fin 2 ↦ (D₁.curve 2).app (op ⦋0⦌) (rT j)
  let Q := fun j : Fin 2 ↦ (pullback.fst _ _ : D₁.Pins 2 0 ⟶ _).app (op ⦋0⦌) (rT j)
  have hQ : ∀ j, mapPoint (pinnedι _) (Q j) = (curveCells φ 1 2 0).app (op ⦋0⦌) (κ j) :=
    fun j ↦ D₁.imageAt_fst (rT j)
  have hκ : ∀ (j : Fin 2) (α : ⦋1⦌ ⟶ ⦋2⦌), cutsAt α (κ j) =
      (D₁.squareRow j ≫ D₁.curve 1).app (op ⦋0⦌)
        ((D₁.pinMap α (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT) := fun j α ↦ by
    refine (D₁.curve_pinMap α (rT j)).symm.trans (congrArg ((D₁.curve 1).app (op ⦋0⦌))
      (congrArg (fun t : D₁.Pins 2 1 ⟶ D₁.Pins 1 0 ↦ t.app (op ⦋0⦌) zT)
        (?_ : D₁.pinMap _ _ ≫ D₁.pinMap _ _ = D₁.pinMap _ _ ≫ D₁.pinMap _ _)))
    rw [pinMap_comp, pinMap_comp]
    simp only [Category.id_comp, Category.comp_id]
  have hQ₀ : Q 0 = edgeSource _ ((pullback.fst _ _ : D₁.Pins 2 1 ⟶ _).app (op ⦋0⦌) zT) :=
    (D₁.fst_pinMap_app _ _ _).trans (by rw [faceAt_id])
  have hQ₁ : Q 1 = edgeTarget _ ((pullback.fst _ _ : D₁.Pins 2 1 ⟶ _).app (op ⦋0⦌) zT) :=
    (D₁.fst_pinMap_app _ _ _).trans (by rw [faceAt_id])
  -- the first part
  have hlo := pr.isRowValue_lower.map_label gammaFold ue.fold_eq wP.fold_eq wP.fold_eq
  have hup := pr.isRowValue_upper.map_label gammaFold ue.fold_eq wP.fold_eq wP.fold_eq
  have hω := pr.isTransport_first.map_label L hW₁ hu₁ ue.fold_eq wP.fold_eq
  have hη := pr.isTransport_last.map_label L hW₁ hu₁ ue.fold_eq wP.fold_eq
  rw [L.squareRow_curve, hz, ← hκ] at hlo hup
  rw [L.squareColumn_pins, hz] at hω hη
  -- the cuts
  have hi : ∀ (j : Fin 2) (i : Fin 3), imageAt (pinnedι _) (levelMap (const ⦋0⦌ ⦋2⦌ i) (Q j)) =
      (curveCells φ 1 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ i) (κ j)) := fun j i ↦
    (levelMap_mapPoint (pinnedι _) _ (Q j)).symm.trans ((congrArg (levelMap _) (hQ j)).trans
      (congrArg (fun t : F.obj (lineIndex 1 ⦋2⦌) ⟶ _ ↦ t.app (op ⦋0⦌) (κ j))
        (curveCells_map φ (const ⦋0⦌ ⦋2⦌ i) (𝟙 ⦋0⦌))))
  have hδ : ∀ j : Fin 2, levelMap (δ (0 : Fin 3)) (Q j) = edgeOf _ (Q j) 1 2 ∧
      levelMap (δ (1 : Fin 3)) (Q j) = edgeOf _ (Q j) 0 2 := fun j ↦
    ⟨(congrArg (levelMap _) (triangleOf_self (Q j)).symm).trans
      (IsPinned.levelMap_δ_zero (Q j) (by decide : (0 : Fin 3) ≤ 1) (by decide)),
    (congrArg (levelMap _) (triangleOf_self (Q j)).symm).trans
      (IsPinned.levelMap_δ_one (Q j) (by decide : (0 : Fin 3) ≤ 1) (by decide))⟩
  have hcut : ∀ (j : Fin 2) (i : Fin 2) (α : ⦋1⦌ ⟶ ⦋2⦌) (r : Fin 3),
      const ⦋0⦌ ⦋1⦌ i ≫ α = const ⦋0⦌ ⦋2⦌ r →
        cutsAt (const ⦋0⦌ ⦋1⦌ i) (cutsAt α (κ j)) = cutsAt (const ⦋0⦌ ⦋2⦌ r) (κ j) :=
    fun j i α r hr ↦ (cutsAt_cutsAt _ _ _).trans (congrArg (cutsAt · _) hr)
  obtain ⟨a₀, a₁⟩ := hlo.isBoundary
  obtain ⟨b₀, b₁⟩ := hup.isBoundary
  obtain ⟨sf₀, tf₀⟩ := levelMap_edgeOf (Q 0) (i := 0) (j := 1) (by decide)
    (by rw [hQ₀]; exact hf₀)
  obtain ⟨sg₀, tg₀⟩ := levelMap_edgeOf (Q 0) (i := 1) (j := 2) (by decide)
    (by rw [hQ₀]; exact hg₀)
  obtain ⟨sl₀, tl₀⟩ := levelMap_edgeOf (Q 0) (i := 0) (j := 2) (by decide)
    (by rw [hQ₀]; exact hl₀)
  obtain ⟨sf₁, tf₁⟩ := levelMap_edgeOf (Q 1) (i := 0) (j := 1) (by decide)
    (by rw [hQ₁]; exact hf₁)
  obtain ⟨sg₁, tg₁⟩ := levelMap_edgeOf (Q 1) (i := 1) (j := 2) (by decide)
    (by rw [hQ₁]; exact hg₁)
  obtain ⟨sl₁, tl₁⟩ := levelMap_edgeOf (Q 1) (i := 0) (j := 2) (by decide)
    (by rw [hQ₁]; exact hl₁)
  have a₀' : IsBoundary W (labelPin gammaFold u) (cutsAt (const ⦋0⦌ ⦋2⦌ 0) (κ 0))
      (levelMap (const ⦋0⦌ ⦋2⦌ 0) (Q 0)) (Φ.obj pr.P).edge := by
    rw [← hcut 0 0 (δ (2 : Fin 3)) 0 (by decide), ← sf₀]
    exact a₀
  have a₁' : IsBoundary W (labelPin gammaFold u) (cutsAt (const ⦋0⦌ ⦋2⦌ 1) (κ 0))
      (levelMap (const ⦋0⦌ ⦋2⦌ 1) (Q 0)) (Φ.obj pr.Q).edge := by
    rw [← hcut 0 1 (δ (2 : Fin 3)) 1 (by decide), ← tf₀]
    exact a₁
  have b₀' : IsBoundary W (labelPin gammaFold u) (cutsAt (const ⦋0⦌ ⦋2⦌ 0) (κ 1))
      (levelMap (const ⦋0⦌ ⦋2⦌ 0) (Q 1)) (Φ.obj pr.P').edge := by
    rw [← hcut 1 0 (δ (2 : Fin 3)) 0 (by decide), ← sf₁]
    exact b₀
  have b₁' : IsBoundary W (labelPin gammaFold u) (cutsAt (const ⦋0⦌ ⦋2⦌ 1) (κ 1))
      (levelMap (const ⦋0⦌ ⦋2⦌ 1) (Q 1)) (Φ.obj pr.Q').edge := by
    rw [← hcut 1 1 (δ (2 : Fin 3)) 1 (by decide), ← tf₁]
    exact b₁
  obtain ⟨fo₀, hfo₀⟩ := exists_isBoundary (e := e) (a := o) hW₁ hu₁ hue₁ (hi 0 2)
    ((congrArg (markOf _) tl₀.symm).trans l.end_eq)
  obtain ⟨fo, hfo⟩ := exists_isBoundary (e := e) (a := o) hW₁ hu₁ hue₁ (hi 1 2)
    ((congrArg (markOf _) tl₁.symm).trans l'.end_eq)
  -- the rows
  obtain ⟨Vg, hVg⟩ := exists_rowValue_of_cuts hW₁ hu₁ (hQ 0) (δ (0 : Fin 3)) 1 2 (by decide)
    (by decide) (R := (labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k)
    ((hδ 0).1.trans (by rw [hQ₀]; exact hg₀)) a₁' hfo₀
  obtain ⟨Vg', hVg'⟩ := exists_rowValue_of_cuts hW₁ hu₁ (hQ 1) (δ (0 : Fin 3)) 1 2 (by decide)
    (by decide) (R := (labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k')
    ((hδ 1).1.trans (by rw [hQ₁]; exact hg₁)) b₁' hfo
  obtain ⟨U, hU⟩ := exists_rowValue_of_cuts hW₁ hu₁ (hQ 0) (δ (1 : Fin 3)) 0 2 (by decide)
    (by decide) (R := l) ((hδ 0).2.trans (by rw [hQ₀]; exact hl₀)) a₀' hfo₀
  obtain ⟨U', hU'⟩ := exists_rowValue_of_cuts hW₁ hu₁ (hQ 1) (δ (1 : Fin 3)) 0 2 (by decide)
    (by decide) (R := l') ((hδ 1).2.trans (by rw [hQ₁]; exact hl₁)) b₀' hfo
  -- the columns
  have hcol : ∀ (i : Fin 2) (α β : ⦋1⦌ ⟶ ⦋2⦌) (i' : Fin 2),
      const ⦋0⦌ ⦋1⦌ i ≫ α = const ⦋0⦌ ⦋1⦌ i' ≫ β →
      (D₁.squareColumn i).app (op ⦋0⦌) ((D₁.pinMap α (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT) =
        (D₁.squareColumn i').app (op ⦋0⦌) ((D₁.pinMap β (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT) :=
    fun i α β i' h ↦ congrArg (fun t : D₁.Pins 2 1 ⟶ D₁.Pins 0 1 ↦ t.app (op ⦋0⦌) zT)
      (by rw [pinMap_comp, pinMap_comp, h] :
        D₁.pinMap α (𝟙 ⦋1⦌) ≫ D₁.squareColumn i = D₁.pinMap β (𝟙 ⦋1⦌) ≫ D₁.squareColumn i')
  obtain ⟨-, c₀⟩ := hVg.isBoundary
  obtain ⟨-, c₁⟩ := hVg'.isBoundary
  let zR := (D₁.pinMap (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) zT
  have hR : (pullback.fst _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌) zR = labelPin gammaFold KR :=
    (D₁.fst_pinMap_app _ _ _).trans (by rw [rowAt_id]; exact hKR)
  have hs₀ : edgeSource (pinned (labelCells Z 1) _⦋1⦌)
      ((pullback.fst _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌) zR) =
        ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k).edge :=
    (congrArg (edgeSource _) hR).trans ((edgeSource_map _ KR).trans
      ((congrArg (labelPin gammaFold) hk).trans (edge_labelHom _ _ _ _ k).symm))
  have ht₀ : edgeTarget (pinned (labelCells Z 1) _⦋1⦌)
      ((pullback.fst _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌) zR) =
        ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k').edge :=
    (congrArg (edgeTarget _) hR).trans ((edgeTarget_map _ KR).trans
      ((congrArg (labelPin gammaFold) hk').trans (edge_labelHom _ _ _ _ k').symm))
  obtain ⟨τ, hτ⟩ := D₁.exists_isTransport hW₁ hu₁ hZ hF ((D₁.squareColumn 1).app (op ⦋0⦌) zR)
    (P := fo₀) (P' := fo) (by
      rw [squareColumn_curve, squareColumn_fst, ← hκ,
        show rowAt (const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) _ = _ from hs₀]
      exact (show columnAt (1 : Fin 2) _ = endOf _ from congrArg (levelMap · _) (by decide)) ▸ c₀)
    (by
      rw [squareColumn_curve, squareColumn_fst, ← hκ,
        show rowAt (const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) _ = _ from ht₀]
      exact (show columnAt (1 : Fin 2) _ = endOf _ from congrArg (levelMap · _) (by decide)) ▸ c₁)
  rw [hcol 1 (δ 2) (δ 0) 0 (by decide)] at hη
  have hv := D₁.value_square hW₁ hu₁ hZ hF zR d hd hs₀ ht₀ (hκ 0 _ ▸ hVg) (hκ 1 _ ▸ hVg') hη hτ
  have hedge : (labelHom hZ gammaFold v.fold_eq w'.fold_eq).map
      (HoPoint.edgeHom (p := k.point) (q := k'.point) KR hk hk' : k ⟶ k') =
        HoPoint.edgeHom (p := ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k).point)
          (q := ((labelHom hZ gammaFold v.fold_eq w'.fold_eq).obj k').point) _ hs₀ ht₀ := by
    obtain ⟨_, _, h⟩ := labelHom_map_edgeHom gammaFold v.fold_eq w'.fold_eq KR hk hk'
    refine h.trans (HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans ?_))
    exact (congrArg HoArrow.ofEdge hR.symm).trans (HoPoint.arrow_edgeHom _ _ _).symm
  rw [← hedge] at hv
  have hcut₂ : ∀ j : Fin 2, labelCut gammaFold ((D₂.squareRow j ≫ D₂.curve 1).app (op ⦋0⦌) z) =
      cutsAt (δ (2 : Fin 3)) (κ j) := fun j ↦ by rw [L.squareRow_curve, hz, hκ]
  refine ⟨fo₀, fo, U, U', τ, Vg, (Φ.mapIso pr.ν).inv ▷ _ ≫ Vg', hκ 0 _ ▸ hVg, hκ 0 _ ▸ hU,
    hκ 1 _ ▸ hU', ?_, ?_, conj_square _ hv, ?_, ?_⟩
  · rw [← hcol 0 (δ 2) (δ 1) 0 (by decide)]
    exact hω
  · rw [← hcol 1 (δ 0) (δ 1) 1 (by decide)]
    exact hτ
  · have h := conj_eq_pasting_foldValue ue wP hW₁ hu₁ (hQ₀ ▸ hQ 0) (hcut₂ 0) hf₀ hg₀ hl₀
      pr.isRowValue_lower hVg hU (Iso.refl _) pr.ω.inv (pr.η ≪≫ pr.ν) τ.hom
    simpa [Φ, PairReading.elbow] using h
  · have h := conj_eq_pasting_foldValue ue wP hW₁ hu₁ (hQ₁ ▸ hQ 1) (hcut₂ 1) hf₁ hg₁ hl₁
      pr.isRowValue_upper hVg' hU' (Iso.refl _) (𝟙 _) pr.ν (𝟙 fo)
    simpa [Φ] using h

end RowMembers

end FusionFieldTheory.Extension
