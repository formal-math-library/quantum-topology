import Canon.Bridge.Proofs.InfinityCat.Filtered.LexOfFiltered
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Mapping spaces are left exact in each variable

A functor to spaces whose elements have an initial vertex is left exact, so for a Yoneda embedding
`j` of `C` the functor `(c, d) ↦ (j d) c` preserves finite limits in each variable.  A left exact
map carries pullback squares to pullback squares and final objects to final objects.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.2.

## Main results

* `InfinityCat.isLeftExact_of_isStronglyInitial_elements`
* `InfinityFoundations.isLeftExact_adjointFunctor_left`, `..._right`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A functor to spaces whose elements have an initial vertex is left exact. -/
theorem isLeftExact_of_isStronglyInitial_elements {D : SSet.{w + 1}} [Quasicategory D]
    (G : D ⟶ kanComplexNerve.{w})
    {z : (baseChange.complex (altSlice.forget (SSet.const kanComplexNerve.point.{w} :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) G : SSet.{w + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) : SSet.IsLeftExact G := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  let π : altSlice (SSet.const kanComplexNerve.point.{w} :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) ⟶ kanComplexNerve.{w} := altSlice.forget _
  let E : SSet.{w + 1} := (baseChange.complex π G : SSet.{w + 1})
  let fd : E ⟶ D := (baseChange.complex π G).ι ≫ fst _ _
  let sd : E ⟶ altSlice (SSet.const kanComplexNerve.point.{w} :
      (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) := (baseChange.complex π G).ι ≫ snd _ _
  have hpb : IsPullback sd fd π G := baseChange.isPullback π G
  let ψ : E ⟶ underObjects G kanComplexNerve.point.{w} :=
    underObjects.mk fd (altSlice.family sd) (altSlice.ι₀_family sd)
      ((altSlice.ι₁_family sd).trans hpb.w)
  obtain ⟨H, hH₀, hH₁, -⟩ := IsStronglyInitial.exists_contraction (X := E) hz
  refine isLeftExact_of_finite_cones (fun N _ v => ?_) exists_isColimitCocone_const_point
  obtain ⟨a, ha⟩ := altSlice.exists_family_eq _ (underObjects.homotopy_ends v).1
  let x : N ⟶ E := hpb.lift a (v ≫ underObjects.base G _)
    ((altSlice.ι₁_family a).symm.trans (by rw [ha, (underObjects.homotopy_ends v).2]))
  have hxs : x ≫ sd = a := hpb.lift_fst _ _ _
  have hxf : x ≫ fd = v ≫ underObjects.base G _ := hpb.lift_snd _ _ _
  have hx : x ≫ ψ = v := underObjects.hom_ext
    (by rw [Category.assoc, underObjects.mk_base, hxf])
    (by rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← altSlice.family_comp, hxs, ha])
  exact ⟨ψ.app _ z, x ▷ Δ[1] ≫ H ≫ ψ,
    by rw [ι₀_comp_assoc, reassoc_of% hH₀, SSet.const_comp, SSet.comp_const],
    by rw [ι₁_comp_assoc, reassoc_of% hH₁, hx]⟩

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}

/-- A left exact map carries pullback squares to pullback squares. -/
theorem isPullbackSquare_comp_of_isLeftExact (hF : SSet.IsLeftExact F)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare, ← opSquare_comp, isPushoutSquare_iff_squareSpan]
  rw [isPullbackSquare_iff_opSquare, isPushoutSquare_iff_squareSpan] at hz
  have h := (isRightExact_iff_isColimitCocone _).1 hF _ _ _ hz
  simp only [Category.assoc] at h
  exact h

/-- A left exact map carries terminal objects to terminal objects. -/
theorem isHomTerminal_app_of_isLeftExact (hF : SSet.IsLeftExact F) {t : X _⦋0⦌}
    (ht : IsHomTerminal X t) : IsHomTerminal Y (F.app _ t) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  rw [isHomTerminal_iff_isHomInitial_op] at ht ⊢
  exact IsStronglyInitial.isHomInitial
    (isStronglyInitial_app_of_isRightExact hF (isStronglyInitial_of_isHomInitial ht))

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] {j : C ⟶ SSet.presheaves.{w} C}

/-- Mapping spaces out of a fixed object preserve finite limits. -/
theorem isLeftExact_adjointFunctor_right (hj : IsYonedaEmbedding j) (x : C.op _⦋0⦌) :
    SSet.IsLeftExact (lift (SSet.const x) (𝟙 C) ≫ adjointFunctor j) := by
  obtain ⟨v, ⟨hm, hi⟩, -⟩ := exists_stronglyInitial_classified j hj x
  rw [lift_const_adjointFunctor]
  exact isLeftExact_of_isStronglyInitial_elements _ hi

/-- Mapping spaces into a fixed object carry finite colimits to limits. -/
theorem isLeftExact_adjointFunctor_left (hj : IsYonedaEmbedding j) (d : C _⦋0⦌) :
    SSet.IsLeftExact (lift (𝟙 C.op) (SSet.const d) ≫ adjointFunctor j) := by
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.surjective d
  obtain ⟨v, -, hm, hi⟩ := exists_stronglyInitial_classified j hj x
  rw [lift_adjointFunctor_const]
  exact isLeftExact_of_isStronglyInitial_elements _ hi

end InfinityFoundations
