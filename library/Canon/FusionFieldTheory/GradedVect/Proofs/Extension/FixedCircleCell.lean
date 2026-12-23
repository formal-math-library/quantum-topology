/-
A cell of the short edges over the circle which a moved counit fixes.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx

/-!
# The fixed cell over the circle

Let the classes of the arrows out of the long edge at a point of the circle be made of one value
and, after the bracket of the short edges, be cells followed by invertible ones. A cell which
fixes every cell of which the value is made fixes one of these.

## Main results

* `FusionFieldTheory.Extension.exists_fixed_circleCell`: **the fixed cell over the circle.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines)
open FusionFieldTheory.RotationSphere (arrowsInto sourceIncl)
open FusionFieldTheory.TwoDim
open SimplexCategory (const σ)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {L : levelPoint (pinned (diagramCells Z)) 2} {a b : LabelBicat hZ oneLabel} {f₁ : a ⟶ b}
  {f₂ : b ⟶ a} (h₁ : f₁.edge = edgeOf (pinned (diagramCells Z)) L 0 1)
  (h₂ : f₂.edge = edgeOf (pinned (diagramCells Z)) L 1 2)
  {S : SSet.{0}} {d : levelPoint (pinned (diagramCells Z)) 1}
  {Φ : S ⟶ arrowsInto (pinned (diagramCells Z) _⦋1⦌) d} {t₀ : S _⦋0⦌}

/-- **The fixed cell over the circle.** Let the classes of the arrows out of the long edge at a
point be made of the value `V` and, after the bracket of the short edges, be cells with a property
`T` followed by invertible ones. A cell fixing all cells of which `V` is made fixes one with
`T`. -/
theorem exists_fixed_circleCell {g₀ Fa : a ⟶ a}
    (hg : edgeOf (pinned (diagramCells Z)) L 0 2 = g₀.edge) (hd : Fa.edge = d)
    (hb : (hoPullback.snd _ _).app (op ⦋0⦌) (Φ.app (op ⦋0⦌) t₀) =
      edgeOf (pinned (diagramCells Z)) L 0 2)
    {V : Fa ≫ g₀ ⟶ Fa}
    (hcls : ∀ r : (HigherCat.mapSpace (pinned (diagramCells Z) _⦋1⦌) g₀.edge d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells Z) _⦋1⦌) d g₀.edge).app (op ⦋0⦌) r =
          Φ.app (op ⦋0⦌) t₀ →
        ∀ v : g₀ ⟶ Fa, HoPoint.arrow v = ⟨g₀.edge, d, SSet.π₀.mk r⟩ →
          ∃ ι : 𝟙 a ≅ Fa, v = (λ_ g₀).inv ≫ ι.hom ▷ g₀ ≫ V)
    (T : ∀ x : a ⟶ a, (f₁ ≫ f₂ ⟶ x) → Prop)
    (hx : ∀ r : (HigherCat.mapSpace (pinned (diagramCells Z) _⦋1⦌)
        (edgeOf (pinned (diagramCells Z)) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells Z) _⦋1⦌) d _).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) t₀ →
      ∀ v : (⟨edgeOf (pinned (diagramCells Z)) L 0 2⟩ : HoPoint
          ((isMarked_label hZ oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩,
        HoPoint.arrow v = ⟨edgeOf (pinned (diagramCells Z)) L 0 2, d, SSet.π₀.mk r⟩ →
        ∃ (x : a ⟶ a) (χ : f₁ ≫ f₂ ⟶ x)
          (o : x.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1))),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
            (show (f₁ ≫ f₂).point ⟶ x.point from χ) ≫ o ∧ T x χ)
    {β : g₀ ⟶ f₁ ≫ f₂}
    (hβ : β = (eqToHom (congrArg HoPoint.mk hg.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) :))
    {θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂}
    (hfix : ∀ (ι : 𝟙 a ⟶ Fa) {x : a ⟶ a} (χ : f₁ ≫ f₂ ⟶ x) (o : x ⟶ Fa) [IsIso o],
      β ≫ χ ≫ o = (λ_ g₀).inv ≫ ι ▷ g₀ ≫ V → θ ≫ χ = χ) :
    ∃ (x : a ⟶ a) (χ : f₁ ≫ f₂ ⟶ x), θ ≫ χ = χ ∧ T x χ := by
  obtain ⟨e₀, _, _⟩ := g₀
  obtain ⟨e₁, hs₁, he₁⟩ := Fa
  dsimp only at hg hd
  subst hg hd
  obtain ⟨r, hr⟩ := exists_sourceIncl_eq (Φ.app (op ⦋0⦌) t₀) hb
  obtain ⟨v, hv⟩ := HoPoint.exists_arrow_eq (hZ := (isMarked_label hZ oneLabel).isPinned.segal 1)
    ⟨_, _, SSet.π₀.mk r⟩ (p := ⟨edgeOf (pinned (diagramCells Z)) L 0 2⟩) (q := ⟨e₁⟩) rfl rfl
  obtain ⟨x, χ, o, _, hvx, hT⟩ := hx r hr v hv
  obtain ⟨ι, hι⟩ := hcls r hr v hv
  refine ⟨x, χ, ?_, hT⟩
  let Fa : a ⟶ a := ⟨e₁, hs₁, he₁⟩
  let o' : x ⟶ Fa := o
  have ho : IsIso o' := (isoOfCell (f := x) (g := Fa) (asIso o)).isIso_hom
  refine @hfix ι.hom x χ o' ho ?_
  have h' : β ≫ χ ≫ o' = v := by
    refine Eq.trans ?_ hvx.symm
    rw [hβ]
    exact congrArg (fun t => t ≫ (show (f₁ ≫ f₂).point ⟶ x.point from χ) ≫ o)
      (Category.id_comp (obj := HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1)) _)
  exact h'.trans hι

end FusionFieldTheory.Extension
