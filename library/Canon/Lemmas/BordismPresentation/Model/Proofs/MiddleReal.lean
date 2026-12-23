/-
The isomorphisms behind the Frobeniusators keep the real points.
-/
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Equation
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfInter

/-!
# The isomorphisms behind the Frobeniusators keep the real points

An associator which keeps real points gives isomorphisms behind the two Frobeniusators which keep
them.  The associator of cells of the circle does.

## Main results

* `BordismPresentation.Rigidity.keeps_assoc_of_isCircleCells`: the associator of the circle.
* `exists_pants_keeps_assoc`: the same for the built data.
* `exists_leftAssoc_keeps`, `exists_rightAssoc_keeps`: mapping cylinders which keep real points.
-/

open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open scoped CategoryTheory.Prod
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

variable {n : ℕ} {A : CobBicat n} (RA : Set A.as.carrier)

/-- The inverse of the associativity diffeomorphism carries real points to real points. -/
theorem sumAssoc_symm_mem (x : (A.sum (A.sum A)).as.carrier) :
    (Tight.sumAssoc A A A).symm.1 x ∈ endSum (endSum RA RA) RA ↔
      x ∈ endSum RA (endSum RA RA) := by
  rcases x with x | x | x <;> rfl

/-- The cancellation of the associativity cylinders keeps the real points. -/
theorem keeps_assocCounitIso :
    Keeps (glueSet (companionSet (Tight.sumAssoc A A A).symm (endSum RA (endSum RA RA)))
        (companionSet (Tight.sumAssoc A A A) (endSum (endSum RA RA) RA)))
      (segmentSet (endSum RA (endSum RA RA)))
      ((BordismBicat n).monoidal.assocCounitIso A A A).hom := by
  have h := (monoidalCompanions n).assoc.inv_hom_app ((A, A), A)
  rw [assocCounitIso_eq, ← cancelIso_eq (φ := (Tight.sumAssoc A A A).symm)
    (ψ := Tight.sumAssoc A A A) h]
  exact keeps_comp (keeps_companionComp _ _ (sumAssoc_symm_mem RA) (sumAssoc_mem RA RA RA))
    (keeps_comp (keeps_eqToHom h _) (keeps_id _))

variable {D : ModularObjectData (BordismBicat n)} {RD : Set D.obj.as.carrier}
  {Rm : Set (BordismB.carrier D.mul)}

/-- With an associator which keeps the real points, the isomorphism behind the left Frobeniusator
is the mapping cylinder of one which keeps them. -/
theorem exists_leftAssoc_keeps (hm : IsRealSet (endSum RD RD) RD D.mul Rm)
    (hα : Keeps (glueSet (sumSet Rm (segmentSet RD)) Rm)
      (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj) (endSum (endSum RD RD) RD))
        (glueSet (sumSet (segmentSet RD) Rm) Rm)) D.assoc.hom) :
    ∃ k, leftAssocIso D = mapCyl k ∧
      ∀ x, k.toDiffeomorph x ∈ glueSet (sumSet (segmentSet RD) Rm) Rm ↔
      x ∈ glueSet (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj).symm
        (endSum RD (endSum RD RD))) (sumSet Rm (segmentSet RD))) Rm := by
  have hid : IsRealSet RD RD (cylinder D.obj.as) (segmentSet RD) := isRealSet_segmentSet RD
  have ha := isRealSet_companion (Tight.sumAssoc D.obj D.obj D.obj) (sumAssoc_mem RD RD RD)
  have ha' := isRealSet_companion (Tight.sumAssoc D.obj D.obj D.obj).symm (sumAssoc_symm_mem RD)
  have hS := (hid.sum hm).glue hm
  have h : Keeps (glueSet (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj).symm
        (endSum RD (endSum RD RD))) (sumSet Rm (segmentSet RD))) Rm)
      (glueSet (sumSet (segmentSet RD) Rm) Rm) (leftAssocIso D).hom :=
    keeps_comp (keeps_associator ha' (hm.sum hid) hm)
      (keeps_comp (keeps_whiskerLeft ha' ((hm.sum hid).glue hm) (ha.glue hS) hα)
        (keeps_comp (keeps_inv (α_ _ _ _) (keeps_associator ha' ha hS))
          (keeps_comp (keeps_whiskerRight (ha'.glue ha) (isRealSet_segmentSet _) hS
            (keeps_assocCounitIso RD)) (keeps_leftUnitor hS))))
  obtain ⟨k, hk, hmem⟩ := h
  exact ⟨k, Iso.ext hk, hmem⟩

/-- With an associator which keeps the real points, the isomorphism behind the right Frobeniusator
is the mapping cylinder of one which keeps them. -/
theorem exists_rightAssoc_keeps (hm : IsRealSet (endSum RD RD) RD D.mul Rm)
    (hα : Keeps (glueSet (sumSet Rm (segmentSet RD)) Rm)
      (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj) (endSum (endSum RD RD) RD))
        (glueSet (sumSet (segmentSet RD) Rm) Rm)) D.assoc.hom) :
    ∃ k, rightAssocIso D = mapCyl k ∧
      ∀ x, k.toDiffeomorph x ∈ glueSet (sumSet Rm (segmentSet RD)) Rm ↔
      x ∈ glueSet (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj)
        (endSum (endSum RD RD) RD)) (sumSet (segmentSet RD) Rm)) Rm := by
  have hid : IsRealSet RD RD (cylinder D.obj.as) (segmentSet RD) := isRealSet_segmentSet RD
  have ha := isRealSet_companion (Tight.sumAssoc D.obj D.obj D.obj) (sumAssoc_mem RD RD RD)
  have h : Keeps (glueSet (glueSet (companionSet (Tight.sumAssoc D.obj D.obj D.obj)
        (endSum (endSum RD RD) RD)) (sumSet (segmentSet RD) Rm)) Rm)
      (glueSet (sumSet Rm (segmentSet RD)) Rm) (rightAssocIso D).hom :=
    keeps_comp (keeps_associator ha (hid.sum hm) hm) (keeps_inv D.assoc hα)
  obtain ⟨k, hk, hmem⟩ := h
  exact ⟨k, Iso.ext hk, hmem⟩

/-- The associator of cells of the circle keeps the real points. -/
theorem keeps_assoc_of_isCircleCells
    {μ : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
    {ι : BordismB.carrier μ → ℂ} (hι : IsStandardPants μ ι)
    {u : emptyObj 1 ⟶ CobBicat.of circle} {κ : BordismB.carrier u → ℂ}
    {α : homSum μ (𝟙 (CobBicat.of circle)) ≫ μ ⟶ companion (Tight.sumAssoc (CobBicat.of circle)
      (CobBicat.of circle) (CobBicat.of circle)) ≫ homSum (𝟙 (CobBicat.of circle)) μ ≫ μ}
    {l : homSum u (𝟙 (CobBicat.of circle)) ≫ μ ⟶ companion (Tight.emptySum (CobBicat.of circle))}
    {r : homSum (𝟙 (CobBicat.of circle)) u ≫ μ ⟶ companion (Tight.sumEmpty (CobBicat.of circle))}
    {β : μ ⟶ (BordismBicat 1).symmetric.braiding.bApp (CobBicat.of circle) (CobBicat.of circle) ≫ μ}
    {θ : 𝟙 (CobBicat.of circle) ⟶ 𝟙 (CobBicat.of circle)}
    (h : (BordismBicat.monoidalCells 1).IsCircleCells μ ι κ α l r β θ) :
    Keeps (glueSet (sumSet {p | (ι p).im = 0} (segmentSet circleReal)) {p | (ι p).im = 0})
      (glueSet (companionSet (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
          (CobBicat.of circle)) (endSum (endSum circleReal circleReal) circleReal))
        (glueSet (sumSet (segmentSet circleReal) {p | (ι p).im = 0}) {p | (ι p).im = 0})) α := by
  obtain ⟨-, -, σ, δ, hσ, -, ⟨τ, τ', hτ, hX, hZ⟩, -⟩ := h
  have hμ := isRealSet_pants hι
  have hid : IsRealSet circleReal circleReal (BordismB.cylinder circle) (segmentSet circleReal) :=
    isRealSet_segmentSet circleReal
  have fσ := fixed_reflection hι.1.1 hσ
  exact keeps_of_isEquivariant hτ (fixed_sum_cylinder_glue hμ hμ fσ fσ hX)
    (fixed_companion_glue (sumAssoc_mem circleReal circleReal circleReal) ((hid.sum hμ).glue hμ)
      (fun f hf => fixed_cylinder_sum_glue hμ hμ fσ fσ hf) hZ)

/-- The built data have a standard model of the pants in which the associator keeps the real
points. -/
theorem exists_pants_keeps_assoc {I : BuildInput} (hI : I.IsCircleInput) :
    ∃ ι : BordismB.carrier I.mul → ℂ, IsStandardPants I.mul ι ∧
      Keeps (glueSet (sumSet {p | (ι p).im = 0} (segmentSet circleReal)) {p | (ι p).im = 0})
        (glueSet (companionSet (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
            (CobBicat.of circle)) (endSum (endSum circleReal circleReal) circleReal))
          (glueSet (sumSet (segmentSet circleReal) {p | (ι p).im = 0}) {p | (ι p).im = 0}))
        I.assoc.hom := by
  obtain ⟨ι, κ, h⟩ := hI.circleCells
  obtain ⟨⟨-, -, W, ι₀, hW, hWW, hιι⟩, -⟩ := id h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  exact ⟨ι, hW, keeps_assoc_of_isCircleCells hW h⟩

/-- The halves of the cylinder over the circle meet in its real points. -/
theorem segmentSet_halfCircle_inter :
    segmentSet (halfCircle true) ∩ segmentSet (halfCircle false) = segmentSet circleReal :=
  congrArg (fun R => {c : (cylinder circle).carrier | (cylinderDiffeomorph circle c).2 ∈ R})
    halfCircle_inter

end BordismPresentation.Rigidity
