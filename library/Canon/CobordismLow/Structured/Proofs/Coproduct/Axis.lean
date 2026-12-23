import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismLow.Structured.Proofs.Opens.Select

/-!
# Coloured bordisms are local over the bordisms of each colour

The bordisms with fields allowed for a colour are the coloured bordisms of that colour, so the
disjoint union over finitely many colours maps locally to all coloured bordisms.

## Main results

* `CobordismLow.Opens.isLocal_sigmaDesc_axis`: the locality of colouring by one colour.
-/

open CategoryTheory Simplicial Opposite Limits Canon Canon.Bordism HigherCat

namespace CobordismLow.Opens

open Local

variable {n c : ℕ} (D : FieldType n) (P : Fin c → D.Value → Prop)
  (hP : ∀ j L x, P j x → P j (D.map L x))

/-- The colour as a colouring of the coloured kind of field. -/
noncomputable def colouring : Coproduct.Colouring (colouredType D P hP) c where
  colour := colour D P hP
  continuous_colour := (colour D P hP).continuous

/-- The bordisms allowed for a colour, as the coloured bordisms of that colour. -/
noncomputable def toColourSub (j : Fin c) :
    fieldBord (restrictType D (P j) (hP j)) ⟶ ((colouring D P hP).colourSub j).toDiagram :=
  Sub.lift (axis D P hP j) ((colouring D P hP).colourSub j) fun _ _ ↦ rfl

/-- A bordism of one colour is its piece of that colour. -/
theorem ι_select_toColourSub (j : Fin c) :
    ((colouring D P hP).colourSub j).ι ≫ select D P hP j ≫ toColourSub D P hP j = 𝟙 _ := by
  refine NatTrans.ext (funext fun U ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext ?_)
  refine (keep_eq_axis_select D P hP j σ.1).symm.trans ?_
  exact relabel_self _ _ fun β p hp ↦ if_pos (σ.2 _)

/-- The bordisms allowed for a colour are isomorphic to the coloured bordisms of that colour. -/
theorem isIso_toColourSub (j : Fin c) : IsIso (toColourSub D P hP j) :=
  ⟨⟨((colouring D P hP).colourSub j).ι ≫ select D P hP j, axis_select_self D P hP j,
    (Category.assoc _ _ _).trans (ι_select_toColourSub D P hP j)⟩⟩

/-- **Finitely many colours.** Colouring by one colour, from the disjoint union of the bordisms
allowed for each colour to all coloured bordisms, is local. -/
theorem isLocal_sigmaDesc_axis : IsLocal (sigmaDesc (axis D P hP)) := by
  have := fun j ↦ isIso_toColourSub D P hP j
  have e : sigmaMap (toColourSub D P hP) ≫
      sigmaDesc (fun j ↦ ((colouring D P hP).colourSub j).ι) = sigmaDesc (axis D P hP) :=
    sigma_hom_ext fun _ ↦ rfl
  rw [← e]
  exact (isLocal_sigmaMap _ fun _ ↦ isLocal_of_isIso _).comp
    (colouring D P hP).isLocal_sigmaDesc_colourSub

end CobordismLow.Opens
