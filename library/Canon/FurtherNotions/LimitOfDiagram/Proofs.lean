import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.FinalVertex
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.Proofs.SliceComparison
import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.FurtherNotions.LimitOfDiagram.Statements

/-!
# Limits are the final objects of the slice over the diagram

The slice `A/F` over a diagram `F : I ⟶ A` in an ∞-category maps to the ∞-category of cones by which
the library defines limits.  The map is the identity on objects and has an inverse up to homotopies
over `A`, so it is an equivalence and final objects correspond.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  InfinityCat

namespace ComparisonTheorems.LimitOfDiagram

variable {I A : SSet.{u}} {F : I ⟶ A} (c : (sliceOverDiagram F) _⦋0⦌)

/-- The cone that an object of `A/F` is has the same natural transformation. -/
theorem coneCylinder_eq_homotopy : coneCylinder (toConeOver c) = homotopy c := by
  have e : lift (𝟙 I) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
      lift (snd (I ⊗ Δ[0]) Δ[1]) (fst (I ⊗ Δ[0]) Δ[1]) ≫ Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom =
        𝟙 _ := by
    ext n x <;> rfl
  have h : SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.fst _ _ =
      curry (fst I Δ[0] ≫ legs c) := by
    rw [toConeOver, Equiv.symm_apply_apply, pullback.lift_fst, SSet.const_diagramVertex]
  have h' : uncurry (uncurry (SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.fst _ _)) =
      Δ[1] ◁ fst I Δ[0] ≫ (β_ Δ[1] I).hom ≫ homotopy c :=
    (congrArg uncurry ((congrArg uncurry h).trans (uncurry_curry _))).trans
      ((uncurry_natural_left _ _).trans (congrArg (Δ[1] ◁ fst I Δ[0] ≫ ·) (uncurry_curry _)))
  exact (congrArg (fun t => _ ≫ _ ≫ t) h').trans (by rw [reassoc_of% e])

/-- The cone that an object of `A/F` is has the same apex. -/
theorem coneApex_eq_apex : SSet.coneApex (toConeOver c) = apex c := by
  have h : SSet.yonedaEquiv.symm (toConeOver c) ≫ pullback.snd _ _ = SSet.const (apex c) := by
    rw [toConeOver, Equiv.symm_apply_apply, pullback.lift_snd]
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'

/-- The cone that an object of `A/F` is is its image under the equivalence with the cones. -/
theorem toConeOver_eq : toConeOver c = (toConeSpace F).app _ c :=
  coneCylinder_injective ((coneCylinder_eq_homotopy c).trans (coneCylinder_toConeSpace c).symm)
    ((coneApex_eq_apex c).trans (congrArg (fun f => f.app _ c) (toConeSpace_snd F)).symm)

/-- For a diagram `F : I ⟶ A` in an ∞-category `A`, a cone over `F` is a final object of the slice
`A/F` exactly when it is a limit of `F` in the sense of `SSet.IsLimitOfDiagram`.

Route: the comparison of the slice of `Hom(I, A)` over `F` with the fat slice is an equivalence over
`Hom(I, A)` by `InfinityCat.altSliceOver.exists_inverse_ofSlim`.  The cones are the pullback of the
fat slice along the constant diagrams (`isPullback_toFatSlice`), so the pullback of the comparison
maps `A/F` to the cones (`toConeSpace`) and is an equivalence over `A`
(`exists_inverse_toConeSpace`, `isEquivalence_of_inverse_over`), the identity on cones
(`toConeOver_eq`).  Equivalences preserve and reflect final objects
(`isStronglyFinal_app_iff_of_isEquivalence`).  That final objects are those with fillers for all
boundaries that end in them, and those into which all mapping spaces are contractible, is
`rightAnodyne_const_iff_isStronglyFinal` and `InfinityCat.isStronglyFinal_iff_isHomTerminal`.
Departure: instead of a general theorem on pullbacks of equivalences of right fibrations, the
homotopies over `Hom(I, A)` are pulled back (`exists_inverse_of_isPullback`). -/
theorem isFinalObject_iff_isLimitOfDiagram_proved {I A : SSet.{u}} [SSet.Quasicategory A]
    (F : I ⟶ A) (c : (sliceOverDiagram F) _⦋0⦌) :
    IsFinalObject c ↔ SSet.IsLimitOfDiagram F (toConeOver c) := by
  have : SSet.Quasicategory (sliceOverDiagram F) := quasicategory_slice F
  rw [toConeOver_eq]
  exact (rightAnodyne_const_iff_isStronglyFinal c).trans
    (isStronglyFinal_iff_isLimitCone_toConeSpace c)

end ComparisonTheorems.LimitOfDiagram
