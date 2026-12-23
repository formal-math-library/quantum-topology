import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural

/-!
# The comparison of modules pulled back from the curve

For a map of bases the comparison map of a module that comes from the curve is the identification
of two inverse images in turn with the inverse image along the composite `X × S' → X`.

## Main results

* `AlgebraicGeometry.fromCurvePullback_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.NatTrans

/-- Components of heterogeneously equal natural transformations. -/
theorem heq_app {C D : Type*} [Category C] [Category D] {F F' G G' : C ⥤ D} (hF : F = F')
    (hG : G = G') {η : F ⟶ G} {η' : F' ⟶ G'} (h : HEq η η') (M : C) :
    HEq (η.app M) (η'.app M) := by
  subst hF hG
  cases h
  rfl

end CategoryTheory.NatTrans

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

/-- The map `X × S' → X × S` lies over `X`. -/
theorem totalMap_fst (φ : S' ⟶ S) :
    totalMap f φ ≫ pullback.fst f S.hom = pullback.fst f S'.hom :=
  pullback.lift_fst _ _ _

/-- The comparison map of a module from the curve is the identification along a composite. -/
theorem fromCurvePullback_eq (φ : S' ⟶ S) (M : X.Modules) :
    fromCurvePullback (f := f) φ M =
      (Scheme.Modules.pullbackCompCongrIso (totalMap_fst (f := f) φ) M).hom := by
  -- compare the two natural transformations before taking components: unfolding components
  -- makes the kernel compare the underlying maps of fibre products
  rewrite [fromCurvePullback, Scheme.Modules.pullbackCompCongrIso_hom]
  refine eq_of_heq (heq_comp ?_ ?_ ?_ ?_ ?hb)
  case hb => exact NatTrans.heq_app (by exact rfl) (by exact rfl) (by exact HEq.rfl) M
  all_goals first | exact HEq.rfl | exact rfl

end AlgebraicGeometry

end
