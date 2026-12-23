/-
Two different arrows across a pinned square of members depend on the member alone.
-/
import Canon.FusionFieldTheory.Proofs.Extension.EquivalenceArrows
import Canon.FusionFieldTheory.Proofs.Extension.PinnedPoints
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins
import Canon.FusionFieldTheory.Proofs.Extension.RowSquare
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting
import Canon.FusionFieldTheory.Proofs.Extension.SquareValues

/-!
# Changes of pins of squares of members

A square of members beside one which is constant along its rows gives a pinned square over the
same member with other pins. The rows of the constant one have invertible values which commute
with the transports of the boundaries along its two columns. So two different arrows across a
pinned square of members depend on the component of its member alone, whatever the pins.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_beside_left`, `hasTwoCells_beside_right`: pasting
  with an invertible square on either side.
* `FusionFieldTheory.Extension.RowMembers.hasSquareTwoCells_iff_of_member`: **the pins do not
  matter.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open SimplexCategory (δ σ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe u

section Beside

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {e a b c : LabelBicat hC oneLabel}
  {A A' : e ⟶ a} {B B' : e ⟶ b} {Co Co' : e ⟶ c} (ωA : A ≅ A') (ωB : B ≅ B') (ωC : Co ≅ Co')
  {l l' : a ⟶ c}

/-- **An invertible square on the left** keeps two different arrows between values. -/
theorem hasTwoCells_beside_left {S S' : a ⟶ b} {f f' : b ⟶ c} (k : l ≅ S ≫ f)
    (k' : l' ≅ S' ≫ f') {KS : S ⟶ S'} {Kf : f ⟶ f'} {Kl : l ⟶ l'}
    (hK : Kl ≫ k'.hom = k.hom ≫ KS ▷ f ≫ S' ◁ Kf) {VS : A ≫ S ⟶ B} [IsIso VS]
    {VS' : A' ≫ S' ⟶ B'} (hS : VS ≫ ωB.hom = ωA.hom ▷ S ≫ A' ◁ KS ≫ VS')
    {Vf : B ≫ f ⟶ Co} {Vf' : B' ≫ f' ⟶ Co'} {Vl : A ≫ l ⟶ Co} {Vl' : A' ≫ l' ⟶ Co'}
    (hl : Vl = A ◁ k.hom ≫ (α_ A S f).inv ≫ VS ▷ f ≫ Vf)
    (hl' : Vl' = A' ◁ k'.hom ≫ (α_ A' S' f').inv ≫ VS' ▷ f' ≫ Vf') :
    HasTwoCells hA hs ht (ωA.inv ▷ l ≫ Vl ≫ ωC.hom) (A' ◁ Kl ≫ Vl') ↔
      HasTwoCells hA hs ht (ωB.inv ▷ f ≫ Vf ≫ ωC.hom) (B' ◁ Kf ≫ Vf') := by
  let J : A' ≫ l ≅ B' ≫ f := Bicategory.whiskerLeftIso A' k ≪≫ (α_ A' S f).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso ωA.symm S ≪≫ asIso VS ≪≫ ωB) f
  have e₁ : ωA.inv ▷ l ≫ Vl ≫ ωC.hom = J.hom ≫ ωB.inv ▷ f ≫ Vf ≫ ωC.hom := by
    simp only [J, hl, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, asIso_hom, Bicategory.comp_whiskerRight, Category.assoc,
      Bicategory.hom_inv_whiskerRight_assoc]
    rw [← Bicategory.whisker_exchange_assoc, Bicategory.associator_inv_naturality_left_assoc]
  have hS' : ωA.inv ▷ S ≫ VS ≫ ωB.hom = A' ◁ KS ≫ VS' := by
    rw [hS, Bicategory.inv_hom_whiskerRight_assoc]
  have e₂ : A' ◁ Kl ≫ Vl' = J.hom ≫ B' ◁ Kf ≫ Vf' := by
    simp only [J, hl', Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, asIso_hom, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, hK, hS', Bicategory.whiskerLeft_comp_assoc,
      Bicategory.whiskerLeft_comp_assoc, Bicategory.comp_whiskerRight_assoc,
      Bicategory.associator_inv_naturality_right_assoc,
      Bicategory.associator_inv_naturality_middle_assoc, Bicategory.whisker_exchange_assoc]
  rw [e₁, e₂, hasTwoCells_comp_iff]

/-- **An invertible square on the right** keeps two different arrows between values. -/
theorem hasTwoCells_beside_right {f f' : a ⟶ b} {T T' : b ⟶ c} (k : l ≅ f ≫ T)
    (k' : l' ≅ f' ≫ T') (hT : IsInvertible T) {KT : T ⟶ T'} {Kf : f ⟶ f'} {Kl : l ⟶ l'}
    (hK : Kl ≫ k'.hom = k.hom ≫ Kf ▷ T ≫ f' ◁ KT) {VT : B ≫ T ⟶ Co} [IsIso VT]
    {VT' : B' ≫ T' ⟶ Co'} (hV : VT ≫ ωC.hom = ωB.hom ▷ T ≫ B' ◁ KT ≫ VT')
    {Vf : A ≫ f ⟶ B} {Vf' : A' ≫ f' ⟶ B'} {Vl : A ≫ l ⟶ Co} {Vl' : A' ≫ l' ⟶ Co'}
    (hl : Vl = A ◁ k.hom ≫ (α_ A f T).inv ≫ Vf ▷ T ≫ VT)
    (hl' : Vl' = A' ◁ k'.hom ≫ (α_ A' f' T').inv ≫ Vf' ▷ T' ≫ VT') :
    HasTwoCells hA hs ht (ωA.inv ▷ l ≫ Vl ≫ ωC.hom) (A' ◁ Kl ≫ Vl') ↔
      HasTwoCells hA hs ht (ωA.inv ▷ f ≫ Vf ≫ ωB.hom) (A' ◁ Kf ≫ Vf') := by
  let J : A' ≫ l ≅ (A' ≫ f) ≫ T := Bicategory.whiskerLeftIso A' k ≪≫ (α_ A' f T).symm
  let J' : B' ≫ T ≅ Co' := Bicategory.whiskerRightIso ωB.symm T ≪≫ asIso VT ≪≫ ωC
  have hV' : ωB.inv ▷ T ≫ VT ≫ ωC.hom = B' ◁ KT ≫ VT' := by
    rw [hV, Bicategory.inv_hom_whiskerRight_assoc]
  have e₁ : ωA.inv ▷ l ≫ Vl ≫ ωC.hom =
      J.symm.inv ≫ (ωA.inv ▷ f ≫ Vf ≫ ωB.hom) ▷ T ≫ J'.hom := by
    simp only [J, J', hl, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, asIso_hom,
      Bicategory.comp_whiskerRight, Category.assoc, Bicategory.hom_inv_whiskerRight_assoc]
    rw [← Bicategory.whisker_exchange_assoc, Bicategory.associator_inv_naturality_left_assoc]
  have e₂ : A' ◁ Kl ≫ Vl' = J.symm.inv ≫ (A' ◁ Kf ≫ Vf') ▷ T ≫ J'.hom := by
    simp only [J, J', hl', Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, asIso_hom,
      Bicategory.comp_whiskerRight, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, hK, hV', Bicategory.whiskerLeft_comp_assoc,
      Bicategory.whiskerLeft_comp_assoc, Bicategory.associator_inv_naturality_right_assoc,
      Bicategory.associator_inv_naturality_middle_assoc, Bicategory.whisker_exchange_assoc]
  rw [e₁, e₂]
  refine (hasTwoCells_conj_iff hs ht J.symm J' _ _).trans ?_
  exact hasTwoCells_whiskerRight_iff hs ht hT _ _

end Beside

namespace RowMembers

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}

/-- A face of a pinned square cut at three times. -/
abbrev sideSquare (k : Fin 3) : D.Pins 2 1 ⟶ D.Pins 1 1 := D.pinMap (δ k) (𝟙 ⦋1⦌)

/-- The pins of a face are those of the square. -/
theorem sideSquare_fst (k : Fin 3) (Θ : (D.Pins 2 1) _⦋0⦌) :
    (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ) =
      faceAt (δ k) ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ) :=
  congrArg (fun t ↦ t.app (op ⦋0⦌) Θ) ((D.pinMap_fst (δ k) (𝟙 ⦋1⦌)).trans (congrArg
    (pullback.fst _ _ ≫ ·) (by rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id])))

/-- The curve of a row of a face is the cut of the curve of the row. -/
theorem sideSquare_curve (k : Fin 3) (j : Fin 2) (Θ : (D.Pins 2 1) _⦋0⦌) :
    (D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ) =
      cutsAt (δ k) ((D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.curve 2).app (op ⦋0⦌) Θ) := by
  refine congrArg (fun t ↦ t.app (op ⦋0⦌) Θ) (?_ : D.sideSquare k ≫ D.squareRow j ≫ D.curve 1 =
    (D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.curve 2) ≫ _)
  have h : D.sideSquare k ≫ D.squareRow j =
      D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.pinMap (δ k) (𝟙 ⦋0⦌) := by
    rw [pinMap_comp, pinMap_comp]
    simp
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, pinMap_snd, Category.assoc, D.slice_map, Category.assoc]

/-- The triangles of rows lie over their curves. -/
theorem rowAt_fst_pinnedι (j : Fin 2) (Θ : (D.Pins 2 1) _⦋0⦌) :
    mapPoint (pinnedι _) (rowAt (const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ)) =
      (curveCells φ 1 2 0).app (op ⦋0⦌)
        ((D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.curve 2).app (op ⦋0⦌) Θ) := by
  refine congrArg (fun t ↦ t.app (op ⦋0⦌) Θ) (?_ : pullback.fst _ _ ≫
    (pinned (labelCells Z 1) _⦋2⦌).map (const ⦋0⦌ ⦋1⦌ j).op ≫
      ((pinnedι _).app (op ⦋2⦌)).app (op ⦋0⦌) =
    (D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.curve 2) ≫ curveCells φ 1 2 0)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (D.pinMap _ _ ≫ ·)
    (D.fst_pinnedι 2).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (D.pinMap_fst _ _)).trans ?_))))
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact Category.assoc _ _ _

/-- The columns of a face are columns of the square. -/
theorem squareColumn_sideSquare (k : Fin 3) (v : Fin 2) (Θ : (D.Pins 2 1) _⦋0⦌) :
    (D.squareColumn v).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ) =
      (D.pinMap ((const ⦋0⦌ ⦋1⦌ v ≫ δ k : ⦋0⦌ ⟶ ⦋2⦌)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) Θ :=
  congrArg (fun t ↦ t.app (op ⦋0⦌) Θ) (show D.sideSquare k ≫ D.squareColumn v =
    D.pinMap (const ⦋0⦌ ⦋1⦌ v ≫ δ k : ⦋0⦌ ⟶ ⦋2⦌) (𝟙 ⦋1⦌) by rw [pinMap_comp, Category.id_comp])

/-- A column constant along a direction is joined to a degenerate one. -/
theorem exists_π₀_eq_degenerate (d : (D.members.obj (Local.Index.mk 1 (cellIndex 0 1))) _⦋0⦌) :
    ∃ d₀, SSet.π₀.mk ((D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((D.members.map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
  have := D.kanComplex 0 0
  have := D.kanComplex 0 1
  obtain ⟨q, hq⟩ := (D.isWeakEquivalence_column 1).bijective_mapπ₀.2 (SSet.π₀.mk d)
  obtain ⟨d₀, rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  refine ⟨(D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).app (op ⦋0⦌) d₀, ?_⟩
  have h := congrArg (SSet.mapπ₀ (D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)))) hq
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine h.symm.trans (congrArg SSet.π₀.mk ?_)
  have e : D.members.map (cellMap 1 (𝟙 ⦋0⦌) (const ⦋1⦌ ⦋0⦌ 0)) ≫
      D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)) =
      D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)) ≫
        D.members.map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋1⦌ ⦋0⦌ 0)) := by
    rw [← D.members.map_comp, ← D.members.map_comp, cellMap_comp, cellMap_comp]
    simp only [Category.id_comp, Category.comp_id]
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) d₀) e

variable (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hF : Canon.IsInjectivelyFibrant Z)

/-- Across a square whose member is constant along its rows, the rows and their values are
invertible, and the values commute with the square and the transports along its columns. -/
theorem values_of_constant {z : (D.Pins 1 1) _⦋0⦌}
    {d : (D.members.obj (Local.Index.mk 1 (cellIndex 0 1))) _⦋0⦌}
    (hz : (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      (D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).app (op ⦋0⦌) d)
    {e : LabelBicat hZ oneLabel} (V : D.SquareValues hW hu hF hZ z e) :
    IsIso V.lower ∧ IsInvertible V.f ∧
      V.lower ≫ V.η.hom = V.ω.hom ▷ V.f ≫ V.P' ◁
        (HoPoint.edgeHom (p := V.f.point) (q := V.g.point)
          ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) V.hf V.hg : V.f ⟶ V.g) ≫
            V.upper := by
  obtain ⟨d₀, hd₀⟩ := D.exists_π₀_eq_degenerate d
  have hsq := D.value_square hW hu hZ hF z d₀ ((congrArg SSet.π₀.mk hz).trans hd₀) V.hf V.hg
    V.isRowValue_lower V.isRowValue_upper V.isTransport_first V.isTransport_last
  have hcut : (D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z = stillCut 1 ((D.slice 0).app (op ⦋0⦌)
      ((D.members.map (cellMap 1 (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) d)) := by
    have h₁ : (D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z = (D.slice 1).app (op ⦋0⦌)
        ((D.members.map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌)
          ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) :=
      congrArg (fun t ↦ t.app (op ⦋0⦌) z) (?_ : _ ≫ _ ≫ D.slice 1 =
        (pullback.snd _ _ ≫ D.members.map _) ≫ D.slice 1)
    · rw [h₁, hz]
      refine congrArg (fun t ↦ t.app (op ⦋0⦌) d) (?_ : D.members.map _ ≫ D.members.map _ ≫
        D.slice 1 = (D.members.map _ ≫ D.slice 0) ≫ _)
      rw [← Category.assoc, ← D.members.map_comp, cellMap_comp, Category.assoc, ← D.slice_map,
        ← Category.assoc, ← D.members.map_comp, cellMap_comp]
      simp only [Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, pinMap_snd]
  obtain ⟨x, y, f, g, hf, hg, P, Q, P', Q', lower, upper, hlo, hup, ω, η, hω, hη⟩ := V
  have hR : mapPoint (pinnedι _) f.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z) :=
    hf ▸ congrArg (fun t ↦ t.app (op ⦋0⦌) z) (D.fst_squareRow_curve 0)
  rw [hcut] at hR hlo
  have := hlo.isIso_homMk_idle hW hu hR
  obtain ⟨hi, g', ⟨η₁⟩, ⟨η₂⟩⟩ := BicatCoslice.exists_inverse_of_isIso_homMk
    (X := (⟨x, P⟩ : BicatCoslice e)) (Y := ⟨y, Q⟩) f lower
  exact ⟨hi, ⟨g', ⟨η₁.symm⟩, ⟨η₂⟩⟩, hsq⟩

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e : LabelBicat hZ oneLabel}

/-- **Beside a square constant in time**: across the long square of a pinned square cut at three
times two different arrows pass exactly when they pass across a short one, the other short one
being constant in time. -/
theorem hasSquareTwoCells_side_iff (hue : markOf (pinnedMark _) u = e.mark)
    (Θ : (D.Pins 2 1) _⦋0⦌) :
    ((∃ d, (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.sideSquare 2).app (op ⦋0⦌) Θ) =
          (D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).app (op ⦋0⦌) d) →
      (D.HasSquareTwoCells (hA := hA) hW hu hF hs ht ((D.sideSquare 1).app (op ⦋0⦌) Θ) e ↔
        D.HasSquareTwoCells (hA := hA) hW hu hF hs ht ((D.sideSquare 0).app (op ⦋0⦌) Θ) e)) ∧
    ((∃ d, (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.sideSquare 0).app (op ⦋0⦌) Θ) =
          (D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).app (op ⦋0⦌) d) →
      (D.HasSquareTwoCells (hA := hA) hW hu hF hs ht ((D.sideSquare 1).app (op ⦋0⦌) Θ) e ↔
        D.HasSquareTwoCells (hA := hA) hW hu hF hs ht ((D.sideSquare 2).app (op ⦋0⦌) Θ) e)) := by
  let K := (pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ
  let T := fun j : Fin 2 ↦ rowAt (const ⦋0⦌ ⦋1⦌ j) K
  obtain ⟨V₀⟩ := D.exists_squareValues hW hu hF ((D.sideSquare 0).app (op ⦋0⦌) Θ) hue
  obtain ⟨V₁⟩ := D.exists_squareValues hW hu hF ((D.sideSquare 1).app (op ⦋0⦌) Θ) hue
  obtain ⟨V₂⟩ := D.exists_squareValues hW hu hF ((D.sideSquare 2).app (op ⦋0⦌) Θ) hue
  rw [D.hasSquareTwoCells_iff hW hu hF hs ht V₀, D.hasSquareTwoCells_iff hW hu hF hs ht V₁,
    D.hasSquareTwoCells_iff hW hu hF hs ht V₂]
  have c₂ := fun h : ∃ d, _ = _ ↦ h.elim fun d hd ↦ D.values_of_constant hW hu hF (d := d) hd V₂
  have c₀ := fun h : ∃ d, _ = _ ↦ h.elim fun d hd ↦ D.values_of_constant hW hu hF (d := d) hd V₀
  obtain ⟨⟨ma⟩, ⟨mb⟩, f, f', hf, hf', A, B, A', B', Vf, Vf', hVf, hVf', ωA, ωB, hωA, hωB⟩ := V₂
  obtain ⟨⟨mb₀⟩, ⟨mc⟩, g, g', hg, hg', B₀, Co, B₀', Co', Vg, Vg', hVg, hVg', ωB₀, ωC, hωB₀,
    hωC⟩ := V₀
  obtain ⟨⟨ma₁⟩, ⟨mc₁⟩, l, l', hl, hl', A₁, Co₁, A₁', Co₁', Vl, Vl', hVl, hVl', ωA₁, ωC₁, hωA₁,
    hωC₁⟩ := V₁
  -- the rows are the sides of the triangles
  have side : ∀ (k : Fin 3) (j : Fin 2) {r : levelPoint (pinned (labelCells Z 1)) 1},
      rowAt (const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ)) = r →
      levelMap (δ k) (T j) = r := fun k j r hr ↦ by
    rw [← hr, sideSquare_fst]
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) K)
      (((pinned (labelCells Z 1)).map (δ k).op).naturality (const ⦋0⦌ ⦋1⦌ j).op)
  have ends : ∀ (j : Fin 2) {i i' : Fin 3} (hi : i ≤ i') {r : levelPoint _ 1},
      edgeOf _ (T j) i i' = r →
        startOf r = levelMap (const ⦋0⦌ ⦋2⦌ i) (T j) ∧
          endOf r = levelMap (const ⦋0⦌ ⦋2⦌ i') (T j) := fun j i i' hi r hr ↦
    ⟨(congrArg startOf hr).symm.trans (IsPinned.levelMap_edge_vertex (T j) hi).1,
      (congrArg endOf hr).symm.trans (IsPinned.levelMap_edge_vertex (T j) hi).2⟩
  have e01 : edgeOf _ (T 0) 0 1 = f.edge :=
    (congrArg (levelMap · (T 0)) (by decide)).trans (side 2 0 hf)
  have e01' : edgeOf _ (T 1) 0 1 = f'.edge :=
    (congrArg (levelMap · (T 1)) (by decide)).trans (side 2 1 hf')
  have e12 : edgeOf _ (T 0) 1 2 = g.edge :=
    (congrArg (levelMap · (T 0)) (by decide)).trans (side 0 0 hg)
  have e12' : edgeOf _ (T 1) 1 2 = g'.edge :=
    (congrArg (levelMap · (T 1)) (by decide)).trans (side 0 1 hg')
  have e02 : edgeOf _ (T 0) 0 2 = l.edge :=
    (congrArg (levelMap · (T 0)) (by decide)).trans (side 1 0 hl)
  have e02' : edgeOf _ (T 1) 0 2 = l'.edge :=
    (congrArg (levelMap · (T 1)) (by decide)).trans (side 1 1 hl')
  obtain ⟨sf, tf⟩ := ends 0 (by decide) e01
  obtain ⟨sf', tf'⟩ := ends 1 (by decide) e01'
  obtain ⟨sg, tg⟩ := ends 0 (by decide) e12
  obtain ⟨sg', tg'⟩ := ends 1 (by decide) e12'
  obtain ⟨sl, tl⟩ := ends 0 (by decide) e02
  obtain ⟨sl', tl'⟩ := ends 1 (by decide) e02'
  -- so they share their marks
  obtain rfl : mb₀ = mb :=
    g.start_eq.symm.trans ((congrArg (markOf _) (sg.trans tf.symm)).trans f.end_eq)
  obtain rfl : ma₁ = ma :=
    l.start_eq.symm.trans ((congrArg (markOf _) (sl.trans sf.symm)).trans f.start_eq)
  obtain rfl : mc₁ = mc :=
    l.end_eq.symm.trans ((congrArg (markOf _) (tl.trans tg.symm)).trans g.end_eq)
  -- their boundaries
  have cut : ∀ (k : Fin 3) (v : Fin 2) (i : Fin 3) (j : Fin 2),
      const ⦋0⦌ ⦋1⦌ v ≫ δ k = const ⦋0⦌ ⦋2⦌ i →
      cutsAt (const ⦋0⦌ ⦋1⦌ v)
          ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ)) =
        cutsAt (const ⦋0⦌ ⦋2⦌ i)
          ((D.pinMap (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋1⦌ j) ≫ D.curve 2).app (op ⦋0⦌) Θ) := fun k v i j h ↦ by
    rw [sideSquare_curve, cutsAt_cutsAt, h]
  obtain ⟨bA, bB⟩ := hVf.isBoundary
  obtain ⟨bA', bB'⟩ := hVf'.isBoundary
  obtain ⟨bB₀, bC⟩ := hVg.isBoundary
  obtain ⟨bB₀', bC'⟩ := hVg'.isBoundary
  obtain ⟨bA₁, bC₁⟩ := hVl.isBoundary
  obtain ⟨bA₁', bC₁'⟩ := hVl'.isBoundary
  rw [cut 2 0 0 0 (by decide), sf] at bA
  rw [cut 2 0 0 1 (by decide), sf'] at bA'
  rw [cut 2 1 1 0 (by decide), tf] at bB
  rw [cut 2 1 1 1 (by decide), tf'] at bB'
  rw [cut 0 0 1 0 (by decide), sg] at bB₀
  rw [cut 0 0 1 1 (by decide), sg'] at bB₀'
  rw [cut 0 1 2 0 (by decide), tg] at bC
  rw [cut 0 1 2 1 (by decide), tg'] at bC'
  rw [cut 1 0 0 0 (by decide), sl] at bA₁
  rw [cut 1 0 0 1 (by decide), sl'] at bA₁'
  rw [cut 1 1 2 0 (by decide), tl] at bC₁
  rw [cut 1 1 2 1 (by decide), tl'] at bC₁'
  obtain rfl : B = B₀ := bB.eq bB₀
  obtain rfl : B' = B₀' := bB'.eq bB₀'
  obtain rfl : A = A₁ := bA.eq bA₁
  obtain rfl : A' = A₁' := bA'.eq bA₁'
  obtain rfl : Co = Co₁ := bC.eq bC₁
  obtain rfl : Co' = Co₁' := bC'.eq bC₁'
  -- their transports
  have col : ∀ (k k' : Fin 3) (v v' : Fin 2),
      (const ⦋0⦌ ⦋1⦌ v ≫ δ k : ⦋0⦌ ⟶ ⦋2⦌) = const ⦋0⦌ ⦋1⦌ v' ≫ δ k' →
      (D.squareColumn v).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ) =
        (D.squareColumn v').app (op ⦋0⦌) ((D.sideSquare k').app (op ⦋0⦌) Θ) :=
    fun k k' v v' h ↦ by rw [squareColumn_sideSquare, squareColumn_sideSquare, h]
  rw [col 2 1 0 0 (by decide)] at hωA
  rw [col 2 0 1 0 (by decide)] at hωB
  rw [col 0 1 1 1 (by decide)] at hωC
  obtain rfl : ωA = ωA₁ := hωA.unique D hW hu hZ hωA₁
  obtain rfl : ωB = ωB₀ := hωB.unique D hW hu hZ hωB₀
  obtain rfl : ωC = ωC₁ := hωC.unique D hW hu hZ hωC₁
  -- the long values and the long square
  rw [sideSquare_curve] at hVf hVf' hVg hVg' hVl hVl'
  have pl := IsRowValue.comp hW hu (D.rowAt_fst_pinnedι 0 Θ) e01 e12 e02 hVf hVg hVl
  have pl' := IsRowValue.comp hW hu (D.rowAt_fst_pinnedι 1 Θ) e01' e12' e02' hVf' hVg' hVl'
  have hK := (edgeHom_comp_rowComp (h := isMarked_label hZ oneLabel) e01 e12 e02 K
    (Q := T 1) rfl rfl e01' e12' e02' (D.sideSquare_fst 1 Θ).symm (D.sideSquare_fst 2 Θ).symm
    (D.sideSquare_fst 0 Θ).symm hl hl' hf hf' hg hg').trans
      (congrArg ((rowComp e01 e12 e02).hom ≫ ·)
        (horCell_eq_comp (h := isMarked_label hZ oneLabel) _ _))
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨hi, -, hS⟩ := c₂ hd
    exact hasTwoCells_beside_left hs ht ωA ωB ωC (isoOfCell (rowComp e01 e12 e02))
      (isoOfCell (rowComp e01' e12' e02')) hK (VS := Vf) hS pl pl'
  · obtain ⟨hi, hT, hV⟩ := c₀ hd
    exact hasTwoCells_beside_right hs ht ωA ωB ωC (isoOfCell (rowComp e01 e12 e02))
      (isoOfCell (rowComp e01' e12' e02')) hT hK (VT := Vg) hV pl pl'

/-- Faces of faces of members. -/
theorem members_map_cellMap {a b a' b' a'' b'' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : ⦋a''⦌ ⟶ ⦋a'⦌) (ψ' : ⦋b''⦌ ⟶ ⦋b'⦌)
    (x : (D.members.obj (Local.Index.mk 1 (cellIndex a b))) _⦋0⦌) :
    (D.members.map (cellMap 1 ψ ψ')).app (op ⦋0⦌)
        ((D.members.map (cellMap 1 θ θ')).app (op ⦋0⦌) x) =
      (D.members.map (cellMap 1 (ψ ≫ θ) (ψ' ≫ θ'))).app (op ⦋0⦌) x :=
  congrArg (fun t ↦ t.app (op ⦋0⦌) x) (show D.members.map (cellMap 1 θ θ') ≫
    D.members.map (cellMap 1 ψ ψ') = D.members.map (cellMap 1 (ψ ≫ θ) (ψ' ≫ θ')) by
      rw [← D.members.map_comp, cellMap_comp])

/-- The value of a pinned member is that of its member. -/
theorem imageAt_fst_eq_value {a b : ℕ} (z : (D.Pins a b) _⦋0⦌) :
    imageAt (pinnedι _) ((pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z) =
      (D.value.app _).app (op ⦋0⦌) ((pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z) :=
  congrArg (fun t ↦ t.app (op ⦋0⦌) z)
    (pullback.condition : (pullback.fst _ _ : D.Pins a b ⟶ _) ≫ _ = _)

/-- The value of a column of a pinned square is that of the column of its member. -/
theorem imageAt_columnAt (z : (D.Pins 1 1) _⦋0⦌) (v : Fin 2) :
    imageAt (pinnedι _) (columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) =
      (D.value.app _).app (op ⦋0⦌)
        ((D.members.map (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
          ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) := by
  have h₁ := congrArg (fun t ↦ t.app (op ⦋0⦌) z) (D.pinMap_fst (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))
  have h₂ := congrArg (fun t ↦ t.app (op ⦋0⦌) z) (D.pinMap_snd (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))
  rw [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h₁
  exact (congrArg (imageAt _) h₁.symm).trans
    ((D.imageAt_fst_eq_value _).trans (congrArg ((D.value.app _).app (op ⦋0⦌)) h₂))

/-- **A pinned square with given columns**: a square of members read along cuts has pins with
given columns, each being that of a pinned square over it. -/
theorem exists_pins_of_columns (θ : ⦋2⦌ ⟶ ⦋1⦌)
    (g : (D.members.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌)
    (c : Fin 3 → (D.Pins 1 1) _⦋0⦌)
    (hc : ∀ v, (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) (c v) = g) :
    ∃ Θ : (D.Pins 2 1) _⦋0⦌, (∀ v, columnAt v ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app
        (op ⦋0⦌) Θ) = columnAt (θ.toOrderHom v)
          ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) (c v))) ∧
      ∀ k, (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
          ((D.sideSquare k).app (op ⦋0⦌) Θ) =
        (D.members.map (cellMap 1 (δ k ≫ θ) (𝟙 ⦋1⦌))).app (op ⦋0⦌) g := by
  let U := (D.value.app _).app (op ⦋0⦌) ((D.members.map (cellMap 1 θ (𝟙 ⦋1⦌))).app (op ⦋0⦌) g)
  obtain ⟨K, hK, hKc⟩ := exists_pinned_gridFamily (Y := labelCells Z 1) (a := 2) (b := 1) (n := 0) U
    (fun v ↦ columnAt (θ.toOrderHom v)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) (c v))) fun v ↦ by
        rw [imageAt_columnAt, hc]
        have e₁ := congrArg (fun t ↦ t.app (op ⦋0⦌)
            ((D.members.map (cellMap 1 θ (𝟙 ⦋1⦌))).app (op ⦋0⦌) g))
          (D.value.naturality (cellMap 1 (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋1⦌)))
        have e₂ : Z.map (cellMap 1 (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋1⦌)) =
            vertexApp (labelCells Z 1) (op ⦋2⦌) (op ⦋1⦌) v := by
          rw [← labelCells_map, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
        refine Eq.trans (congrArg ((D.value.app _).app (op ⦋0⦌))
          ((D.members_map_cellMap θ (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋1⦌) g).trans ?_).symm)
          (e₁.trans (congrArg (fun t ↦ t.app (op ⦋0⦌) U) e₂))
        rw [Category.id_comp, SimplexCategory.const_comp]
  obtain ⟨Θ, hΘ, hΘ'⟩ := D.exists_pins hK
  refine ⟨Θ, fun v ↦ (congrArg (columnAt v) hΘ).trans (hKc v), fun k ↦ ?_⟩
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) Θ) (D.pinMap_snd (δ k) (𝟙 ⦋1⦌))).trans ?_
  refine (congrArg ((D.members.map _).app (op ⦋0⦌)) hΘ').trans ?_
  rw [members_map_cellMap, Category.comp_id]

/-- The columns of a face are columns of the square. -/
theorem columnAt_sideSquare (k : Fin 3) (v : Fin 2) (Θ : (D.Pins 2 1) _⦋0⦌) :
    columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((D.sideSquare k).app (op ⦋0⦌) Θ)) =
      columnAt ((δ k).toOrderHom v) ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ) := by
  rw [sideSquare_fst]
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ))
    (show ((pinned (labelCells Z 1)).map (δ k).op).app (op ⦋1⦌) ≫
        ((pinned (labelCells Z 1)).map (const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋1⦌) =
      ((pinned (labelCells Z 1)).map (const ⦋0⦌ ⦋2⦌ ((δ k).toOrderHom v)).op).app (op ⦋1⦌) by
        rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp])

/-- A square of members with its pins is a face of a square with those columns. -/
theorem sideSquare_eq {k : Fin 3} {θ : ⦋2⦌ ⟶ ⦋1⦌} (hk : δ k ≫ θ = 𝟙 ⦋1⦌) {Θ : (D.Pins 2 1) _⦋0⦌}
    {z : (D.Pins 1 1) _⦋0⦌}
    (hv : ∀ v, columnAt ((δ k).toOrderHom v)
        ((pullback.fst _ _ : D.Pins 2 1 ⟶ _).app (op ⦋0⦌) Θ) =
      columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z))
    (hs : (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) ((D.sideSquare k).app (op ⦋0⦌) Θ) =
      (D.members.map (cellMap 1 (δ k ≫ θ) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) :
    (D.sideSquare k).app (op ⦋0⦌) Θ = z := by
  have hs' : (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌)
      ((D.sideSquare k).app (op ⦋0⦌) Θ) =
        (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z := by
    have e : cellMap 1 (δ k ≫ θ) (𝟙 ⦋1⦌) = 𝟙 _ := by
      rw [hk]
      refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i <;> rfl
    rw [hs, e, D.members.map_id]
    rfl
  refine D.pins_ext (pinned_gridFamily_ext ?_ fun v ↦ (D.columnAt_sideSquare k v Θ).trans (hv v))
    hs'
  rw [D.imageAt_fst_eq_value, D.imageAt_fst_eq_value, hs']

/-- **The pins do not matter**: two different arrows across a pinned square of members depend on
the component of its member alone. -/
theorem hasSquareTwoCells_iff_of_member (hue : markOf (pinnedMark _) u = e.mark)
    {z z' : (D.Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z')) :
    D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      D.HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e := by
  obtain ⟨w, hw, hzw⟩ := D.exists_pins_of_π₀_eq hZ z hz
  rw [D.hasSquareTwoCells_iff_of_π₀_eq hW hu hF hs ht hue hzw]
  let g := (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z'
  have const_member : ∀ (v : Fin 2) {r : ⦋1⦌ ⟶ ⦋1⦌},
      r = const ⦋1⦌ ⦋0⦌ 0 ≫ const ⦋0⦌ ⦋1⦌ v →
      ∃ d, (D.members.map (cellMap 1 r (𝟙 ⦋1⦌))).app (op ⦋0⦌) g =
        (D.members.map (cellMap 1 (const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌))).app (op ⦋0⦌) d := fun v r hr ↦ by
    refine ⟨(D.members.map (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌) g, ?_⟩
    rw [members_map_cellMap, Category.comp_id, hr]
  obtain ⟨Θ₀, hv₀, hs₀⟩ := D.exists_pins_of_columns (σ (0 : Fin 2)) g ![z', w, w] (by
    intro v; fin_cases v <;> first | rfl | exact hw)
  obtain ⟨Θ₁, hv₁, hs₁⟩ := D.exists_pins_of_columns (σ (1 : Fin 2)) g ![z', w, z'] (by
    intro v; fin_cases v <;> first | rfl | exact hw)
  obtain ⟨d₀, hd₀⟩ := const_member 0 (r := δ (2 : Fin 3) ≫ σ (0 : Fin 2)) (by decide)
  obtain ⟨d₁, hd₁⟩ := const_member 1 (r := δ (0 : Fin 3) ≫ σ (1 : Fin 2)) (by decide)
  have h₀ := (D.hasSquareTwoCells_side_iff (hA := hA) hW hu hF hs ht hue Θ₀).1
    ⟨d₀, (hs₀ 2).trans hd₀⟩
  have h₁ := (D.hasSquareTwoCells_side_iff (hA := hA) hW hu hF hs ht hue Θ₁).2
    ⟨d₁, (hs₁ 0).trans hd₁⟩
  have e₀ : (D.sideSquare 0).app (op ⦋0⦌) Θ₀ = w :=
    D.sideSquare_eq (k := 0) (θ := σ (0 : Fin 2)) (by decide)
      (fun v ↦ (hv₀ _).trans (by fin_cases v <;> rfl)) (hw.symm ▸ hs₀ 0)
  have e₁ : (D.sideSquare 1).app (op ⦋0⦌) Θ₁ = z' :=
    D.sideSquare_eq (k := 1) (θ := σ (1 : Fin 2)) (by decide)
      (fun v ↦ (hv₁ _).trans (by fin_cases v <;> rfl)) (hs₁ 1)
  have e₂ : (D.sideSquare 2).app (op ⦋0⦌) Θ₁ = (D.sideSquare 1).app (op ⦋0⦌) Θ₀ := by
    refine D.pins_ext (pinned_gridFamily_ext ?_ fun v ↦ ?_) ?_
    · rw [D.imageAt_fst_eq_value, D.imageAt_fst_eq_value, hs₁, hs₀]
      exact congrArg (fun t ↦ (D.value.app _).app (op ⦋0⦌)
        ((D.members.map (cellMap 1 t (𝟙 ⦋1⦌))).app (op ⦋0⦌) g)) (by decide)
    · rw [columnAt_sideSquare, columnAt_sideSquare, hv₁, hv₀]
      fin_cases v <;> rfl
    · rw [hs₁, hs₀]
      exact congrArg (fun t ↦ (D.members.map (cellMap 1 t (𝟙 ⦋1⦌))).app (op ⦋0⦌) g) (by decide)
  rw [e₀] at h₀
  rw [e₁, e₂] at h₁
  exact h₀.symm.trans h₁.symm

end RowMembers

end FusionFieldTheory.Extension
