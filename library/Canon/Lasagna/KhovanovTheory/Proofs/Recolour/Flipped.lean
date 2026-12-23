/-
Drawn links with components reversed and the homology of their diagrams.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lemmas.BarNatan.Flip.Frame
import Canon.Lemmas.BarNatan.Flip.Shift
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.SurfaceColour

/-!
# Cobordisms blind to reversed components

A drawn link with some components reversed is drawn by the flipped record, whose homology is that
of the record with the degrees moved by the change of the number of negative crossings.  A
cobordism is flip blind if every cobordism with the same points between links with reversed
components has, through these identifications, its map up to one sign.

## Main definitions

* `Lasagna.DrawnRecord.flipRecord`: the drawn link with components reversed.
* `Lasagna.DrawnRecord.IsFlipBlind`: the property of cobordisms.

## Main results

* `Lasagna.DrawnRecord.isFlipBlind_cylinder`, `Lasagna.DrawnRecord.IsFlipBlind.stack`,
  `Lasagna.DrawnRecord.IsFlipBlind.of_isotopicB`: products, stacks and isotopies keep it.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

variable (X : DrawnRecord) (a : Fin X.frame.n → Bool)

/-- The choice of components of the record given by one of components of the link. -/
def flipOf : X.diagram.Flip := (X.frame.exists_flip a).choose

/-- It reads the components at the darts. -/
theorem flipOf_point (d : X.diagram.toCode.1.Dart) :
    (X.flipOf a).point (Sum.inr ⟨d.1, d.2⟩) = a (X.frame.comp d) :=
  (X.frame.exists_flip a).choose_spec.1 d

/-- It reads the components at the closed curves. -/
theorem flipOf_loop (l : Fin X.diagram.arcs.loops) :
    (X.flipOf a).loop l = a (X.frame.loop l).1 :=
  (X.frame.exists_flip a).choose_spec.2 l

/-- The drawn link with the components marked by `a` reversed. -/
def flipRecord : DrawnRecord where
  diagram := X.diagram.flip (X.flipOf a)
  frame := X.frame.flipFrame (X.flipOf a) a (X.flipOf_point a)
  shows' := X.shows'.flip (X.flipOf_point a) (X.flipOf_loop a)

/-- The change of the number of negative crossings. -/
def flipShift : ℤ := ((X.flipRecord a).diagram.numNegative : ℤ) - X.diagram.numNegative

variable (so : StateOrders)

/-- The homology of the flipped record is that of the record, moved by the shift. -/
def flipIso (r r' : ℤ) (hr : X.flipShift a + r = r') :
    khTotal so (X.flipRecord a).diagram r ≅ khTotal so X.diagram r' :=
  OrientedTangleDiagram.flipHomologyIso (X.flipOf a) khFunctor
    (so (X.flipRecord a).diagram) (so X.diagram) (k := X.flipShift a)
    (add_sub_cancel _ _).symm r r' hr

variable {X} {Y Z : DrawnRecord}

/-- Every cobordism with the points of `S` between the links with components reversed has the map
of `S` up to one sign. -/
def IsFlipBlind (S : Knot.LinkCobordism X.link Y.link) : Prop :=
  ∀ (a : Fin X.frame.n → Bool) (b : Fin Y.frame.n → Bool)
    (S' : Knot.LinkCobordism (X.flipRecord a).link (Y.flipRecord b).link),
    S'.carrier = S.carrier → X.flipShift a = Y.flipShift b ∧ ∃ ε : ℤˣ,
      ∀ r r' (hX : X.flipShift a + r = r') (hY : Y.flipShift b + r = r'),
        khMap so (X.flipRecord a) (Y.flipRecord b) S' r ≫ (Y.flipIso b so r r' hY).hom =
          (ε : ℤ) • ((X.flipIso a so r r' hX).hom ≫ khMap so X Y S r')

variable {so}

/-- A product is flip blind. -/
theorem isFlipBlind_cylinder : IsFlipBlind so (Knot.LinkCobordism.cylinder X.link) := by
  intro a b S' hS'
  obtain rfl : a = b := Knot.LinkCobordism.eq_of_carrier_cylinder S' hS'
  obtain ⟨ε, hε⟩ := exists_sign_khMap_of_cylinder so (X := X) (.refl _)
  obtain ⟨δ, hδ⟩ := exists_sign_khMap_of_cylinder so (X := X.flipRecord a)
    (Knot.LinkCobordism.isotopicB_cylinder_of_carrier S' hS')
  refine ⟨rfl, δ * ε, fun r r' hX hY => ?_⟩
  rw [hδ, hε, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, Units.val_mul, mul_assoc,
    ← Units.val_mul ε, Int.units_mul_self, Units.val_one, mul_one]
  exact congrArg ((δ : ℤ) • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Stacks of flip blind cobordisms are flip blind. -/
theorem IsFlipBlind.stack {S : Knot.LinkCobordism X.link Y.link}
    {T : Knot.LinkCobordism Y.link Z.link} (hS : IsFlipBlind so S) (hT : IsFlipBlind so T) :
    IsFlipBlind so (S.stack T) := by
  intro a b U hU
  obtain ⟨c, S', T', hS', hT', hiso⟩ := Knot.LinkCobordism.exists_stack_of_carrier S T U hU
  obtain ⟨h₁, ε, hε⟩ := hS a c S' hS'
  obtain ⟨h₂, δ, hδ⟩ := hT c b T' hT'
  obtain ⟨η, hη⟩ := exists_sign_khMap_of_stack so (X := X) (Z := Z) (.refl (S.stack T))
  obtain ⟨θ, hθ⟩ := exists_sign_khMap_of_stack so (X := X.flipRecord a) (Y := Y.flipRecord c)
    (Z := Z.flipRecord b) hiso.symm
  refine ⟨h₁.trans h₂, θ * δ * ε * η, fun r r' hX hZ => ?_⟩
  have hY : Y.flipShift c + r = r' := h₁ ▸ hX
  rw [hη, hθ, Preadditive.zsmul_comp, Category.assoc, hδ r r' hY hZ, Preadditive.comp_zsmul,
    ← Category.assoc, hε r r' hX hY, Preadditive.zsmul_comp, Category.assoc, smul_smul, smul_smul,
    Preadditive.comp_zsmul, smul_smul]
  simp only [← Units.val_mul]
  rw [mul_assoc _ η η, Int.units_mul_self, mul_one]

/-- Flip blindness passes along isotopies. -/
theorem IsFlipBlind.of_isotopicB {S R : Knot.LinkCobordism X.link Y.link} (hS : IsFlipBlind so S)
    (h : S.IsotopicB R) : IsFlipBlind so R := by
  intro a b U hU
  obtain ⟨S', hS', hiso⟩ := Knot.LinkCobordism.exists_isotopicB_of_carrier h U hU
  obtain ⟨h₁, ε, hε⟩ := hS a b S' hS'
  obtain ⟨η, hη⟩ := exists_sign_khMap_of_isotopicB so (X := X) (Y := Y) h
  obtain ⟨θ, hθ⟩ := exists_sign_khMap_of_isotopicB so (X := X.flipRecord a) (Y := Y.flipRecord b)
    hiso.symm
  refine ⟨h₁, θ * ε * η, fun r r' hX hY => ?_⟩
  rw [hθ, Preadditive.zsmul_comp, hε r r' hX hY, hη, Preadditive.comp_zsmul, smul_smul, smul_smul,
    Units.val_mul, Units.val_mul]

end Lasagna.DrawnRecord

end
