/-
The two-term complexes of foams of the crossings of two uprights labelled 1.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Mathlib.Algebra.Homology.Double

/-!
# The complexes of crossings

Between two uprights labelled `1`, the identity web and the ladder with two rungs, drawn like the
letter `I` when the middle edge labelled `2` is counted, are joined by the zip and by the unzip
foam. These give the complexes of the two crossings.

* `FoamCat.Sl2.zipFoam`, `FoamCat.Sl2.unzipFoam`: the two foams.
* `FoamCat.Sl2.crossingComplex`: the two complexes.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The step that moves a unit to the right at the node of a step. -/
def Step.down (a : Step m) : Step m := (-1, a.2)

/-- The word of the `I`-shaped web at the node of a step: a unit is moved to the left and back. -/
def iWord (a : Step m) : List (Rung m) := [.single a.down, .single a.down.reverse]

/-- The `I`-shaped web joins two uprights labelled `1` to themselves. -/
theorem wordAct_iWord (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    wordAct Rung.act (iWord a) (some ℓ) = some ℓ := by
  have h1 : ℓ a.down.left = 1 := hl
  have h2 : ℓ a.down.right = 1 := hr
  simp [iWord, Rung.act, Rung.label, Rung.step, Step.source, Step.target, Step.down, Step.reverse,
    Step.left, Step.right] at h1 h2 ⊢
  simp [h1, h2, Function.update_apply, funext_iff]
  intro j
  split_ifs with hj hj'
  · rw [hj, h2]
  · rw [hj', h1]
  all_goals rfl

/-- The zip foam, the saddle from the identity web to the `I`-shaped web. -/
def zipFoam (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    (FoamZero.web [] 0 rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web (iWord a) (-1) (wordAct_iWord a hl hr) :=
  (Mat_.embedding _).map
    ⟨cell _ _ (foamCell (some ℓ) [] (.create a.down) [])
        (foamCell_mem_cells [] (.create a.down) []),
      mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h) _
        (mem_homogeneousPart_of_eq create_mem (by
        have h1 : ℓ a.down.left = 1 := hl
        have h2 : ℓ a.down.right = 1 := hr
        simp [Step.gapAt, Step.gap, h1, h2]))⟩

/-- The unzip foam, the saddle from the `I`-shaped web to the identity web. -/
def unzipFoam (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    (FoamZero.web (iWord a) 1 (wordAct_iWord a hl hr) :
        FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ FoamZero.web [] 0 rfl :=
  (Mat_.embedding _).map
    ⟨cell _ _ (foamCell (some ℓ) [] (.annihilate a.down) [])
        (foamCell_mem_cells [] (.annihilate a.down) []),
      mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h) _
        (mem_homogeneousPart_of_eq annihilate_mem (by
        have h1 : ℓ a.down.left = 1 := hl
        have h2 : ℓ a.down.right = 1 := hr
        simp [Step.gapAt, Step.gap, h1, h2]))⟩

/-- The complex of a crossing of two uprights labelled `1`. For `a = (1, i)`, the positive crossing
and the value of `T_i`, it is the zip foam from the identity web in degree `0` to the `I`-shaped
web, shifted by `-1`, in degree `1`. For `a = (-1, i)`, the negative crossing and the value of
`T_i⁻¹`, it is the unzip foam from the `I`-shaped web, shifted by `1`, in degree `-1` to the
identity web in degree `0`.

See more: lqr-khovanov-homology-skew p.143
Convention: `(1, i)` is the positive crossing, that of `T_i` (p.143), and `(-1, i)` the negative one, that of `T_i⁻¹` (p.144); the shift `q^t` of the source is `-t` here; of the two isotopic `I`-shaped webs the one with the rung of `F_i` on top is used; the parameter is set to `0` (p.160). -/
def crossingComplex (a : Step m) {ℓ : Labels m} (hl : ℓ a.left = 1) (hr : ℓ a.right = 1) :
    CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ :=
  haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :=
    hasZeroObject_of_hasFiniteBiproducts _
  if a.1 = 1 then HomologicalComplex.double (zipFoam a hl hr)
    (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  else HomologicalComplex.double (unzipFoam a hl hr)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

end FoamCat.Sl2

end
