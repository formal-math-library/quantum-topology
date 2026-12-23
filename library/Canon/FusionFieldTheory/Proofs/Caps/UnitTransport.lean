import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairingScalars

/-!
# Transport along paths read from no label

The edge of a pair of pins over one degenerate edge is unique.  So the 1-morphism of a path of
points read from another label is the image of the 1-morphism of that path there.  Read from no
label, parallel ones are isomorphic.

## Main results

* `CobordismLow.DimensionTwo.DualPart.eq_of_isPinPath`: uniqueness of pinned paths.
* `CobordismLow.DimensionTwo.DualPart.exists_pin_lift_labelMap`: paths read from another label.
* `CobordismLow.DimensionTwo.DualPart.nonempty_iso_labelMap_comp`,
  `injective_mapPoint_unitHom`: images from no label.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

section Pins

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a b : MarkedBicat (isMarked_pinned hrows hcols)} {y y' : levelPoint (pinned Y) 0}

/-- There is one 1-morphism over the degenerate edge between two pins. -/
theorem eq_of_isPinPath {p q : a ⟶ b} (hp : IsPinPath y y' p.edge) (hq : IsPinPath y y' q.edge) :
    p = q := by
  obtain ⟨e, _, _⟩ := p
  obtain ⟨e', _, _⟩ := q
  obtain rfl : e = e' := pinned_point_ext (hp.1.trans hq.1.symm) fun v => by
    have c₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
    have c₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
    fin_cases v
    · exact (congrArg (levelMap · e) c₀).trans ((hp.2.1.trans hq.2.1.symm).trans
        (congrArg (levelMap · e') c₀.symm))
    · exact (congrArg (levelMap · e) c₁).trans ((hp.2.2.trans hq.2.2.symm).trans
        (congrArg (levelMap · e') c₁.symm))
  rfl

/-- The 1-morphism over a degenerate edge is invertible. -/
theorem isInvertible_of_isPinPath {p : a ⟶ b} (hp : IsPinPath y y' p.edge) : IsInvertible p := by
  obtain ⟨h, h₁, h₀⟩ := hp
  have ha : markOf (pinnedMark Y) y = a.mark := h₁ ▸ p.start_eq
  have hb : markOf (pinnedMark Y) y' = b.mark := h₀ ▸ p.end_eq
  have hy : mapPoint (pinnedι Y) y = mapPoint (pinnedι Y) y' := by
    rw [← h₀, ← levelMap_mapPoint, h]
    exact ((IsPinned.levelMap_levelMap (show _ = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 by decide) _).trans
      (levelMap_const_self _)).symm
  obtain ⟨q, q', i, j, hq, -⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) hy ha hb
  rw [eq_of_isPinPath (hrows := hrows) (hcols := hcols) ⟨h, h₁, h₀⟩ hq]
  exact ⟨q', i, j⟩

end Pins

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {k k' : SegalGamma} (g : k ⟶ k')

/-- An edge of points read from another label lifts to pins with images as 1-morphisms. -/
theorem exists_pin_lift_labelMap (γ : ((((C.obj k).cells 1) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    {x x' : levelPoint ((C.obj k).cells 1) 0}
    (hx : ((((C.obj k).cells 1) _⦋0⦌) _⦋0⦌).δ 1 γ = x)
    (hx' : ((((C.obj k).cells 1) _⦋0⦌) _⦋0⦌).δ 0 γ = x') :
    ∃ (e : ((pinned ((C.obj k').cells 1) _⦋0⦌) _⦋0⦌) _⦋1⦌)
      (p : (⟨x⟩ : LabelBicat hC k) ⟶ ⟨x'⟩) (p' : (⟨x'⟩ : LabelBicat hC k) ⟶ ⟨x⟩),
      (((pinnedι ((C.obj k').cells 1)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) e =
          (((cellsMap 1 (C.map g)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) γ ∧
        ((pinned ((C.obj k').cells 1) _⦋0⦌) _⦋0⦌).δ 1 e =
          pinPoint (mapPoint (cellsMap 1 (C.map g)) x) ∧
        IsPinPath (((pinned ((C.obj k').cells 1) _⦋0⦌) _⦋0⦌).δ 0 e)
          (pinPoint (mapPoint (cellsMap 1 (C.map g)) x')) ((labelMap hC g).map p).edge ∧
        IsPinPath (pinPoint (mapPoint (cellsMap 1 (C.map g)) x'))
          (((pinned ((C.obj k').cells 1) _⦋0⦌) _⦋0⦌).δ 0 e) ((labelMap hC g).map p').edge := by
  obtain ⟨e, p, p', he, he₁, -, -, hp, hp'⟩ := exists_pin_lift
    (hrows := isSegalSpace_cells_row hC k) (hcols := isSegalSpace_cells_column hC k) γ hx hx'
  let φ := cellsMap 1 (C.map g)
  refine ⟨(((pinnedMap φ).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) e, p, p', ?_, ?_, ?_, ?_⟩
  · refine (congrArg (fun t => ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) e)
      (pinnedMap_comp_pinnedι φ)).trans ?_
    exact congrArg _ he
  · exact (SSet.δ_naturality_apply _ 1 e).symm.trans
      ((congrArg _ he₁).trans (mapPoint_pinnedMap_pinPoint φ x))
  · have h := hp.map φ
    rw [mapPoint_pinnedMap_pinPoint] at h
    exact (SSet.δ_naturality_apply (((pinnedMap φ).app (op ⦋0⦌)).app (op ⦋0⦌)) 0 e) ▸ h
  · have h := hp'.map φ
    rw [mapPoint_pinnedMap_pinPoint] at h
    exact (SSet.δ_naturality_apply (((pinnedMap φ).app (op ⦋0⦌)).app (op ⦋0⦌)) 0 e) ▸ h

/-- Points read from no label determine the points they are read from. -/
theorem injective_mapPoint_unitHom (n : ℕ) : Function.Injective
    (mapPoint (a := n) (cellsMap 1 (C.map (SegalGamma.unitHom oneLabel)))) := fun x y h => by
  let out : oneLabel ⟶ noLabel := SegalGamma.ofFun (m' := 0) ![0]
  have e : C.map (SegalGamma.unitHom oneLabel) ≫ C.map out = 𝟙 _ := by
    rw [← C.map_comp, show SegalGamma.unitHom oneLabel ≫ out = 𝟙 _ from
      SegalGamma.hom_ext (by decide), C.map_id]
  have e' : ∀ z, mapPoint (cellsMap 1 (C.map out))
      (mapPoint (a := n) (cellsMap 1 (C.map (SegalGamma.unitHom oneLabel))) z) = z := fun z =>
    show mapPoint (a := n) (cellsMap 1 (C.map (SegalGamma.unitHom oneLabel) ≫ C.map out)) z = z by
      rw [e]; rfl
  rw [← e' x, ← e' y, h]

/-- A composite of images from no label is every parallel image. -/
theorem nonempty_iso_labelMap_comp (g : noLabel ⟶ k') {a b c : LabelBicat hC noLabel}
    (f : a ⟶ b) (f' : b ⟶ c) (h : a ⟶ c) :
    Nonempty ((labelMap hC g).map f ≫ (labelMap hC g).map f' ≅ (labelMap hC g).map h) :=
  (unique_cell_gammaZero hC (f ≫ f') h).1.map fun i =>
    ((labelMap hC g).mapComp f f').symm ≪≫ (labelMap hC g).map₂Iso i

end CobordismLow.DimensionTwo.DualPart
