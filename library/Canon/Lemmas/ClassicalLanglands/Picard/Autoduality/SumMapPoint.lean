import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionPoint

/-!
# Rational points of a curve as points of its charts

A rational point of the curve lies in one of the two charts and is there evaluation of functions,
which determines it; a point given on a chart by a point of the overlap is that point of the curve.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCover.rationalPoint`.

## Main results

* `TwoChartCover.left_eq_of_rationalPoint_elim`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.CurveBridge

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k]

/-- A morphism from an affine scheme into an affine open is given by its map on functions. -/
theorem Spec_map_appLE_comp_fromSpec {X : Scheme.{u}} {A : CommRingCat.{u}} (y : Spec A ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (hy : ⊤ ≤ y ⁻¹ᵁ U) :
    Spec.map (y.appLE U ⊤ hy ≫ (Scheme.ΓSpecIso A).hom) ≫ hU.fromSpec = y := by
  rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec y (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.id_comp]

namespace TwoChartCover

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A rational point not on the second chart is on the first. -/
theorem le_preimage₀ (y : specOver k k ⟶ X) (h : ¬ ⊤ ≤ y.left ⁻¹ᵁ C.U₁) :
    ⊤ ≤ y.left ⁻¹ᵁ C.U₀ := fun p _ ↦ by
  have : Subsingleton (specOver k k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine ((C.sup_eq_top.ge (Opens.mem_top (y.left p))).resolve_right fun h₁ ↦ h fun q _ ↦ ?_)
  exact Subsingleton.elim p q ▸ h₁

open scoped Classical in
/-- A chart point of a rational point of the curve. -/
def rationalPoint (y : specOver k k ⟶ X) :
    (C.toTwoChartCurve.A₁ →ₐ[k] k) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] k) :=
  if h : ⊤ ≤ y.left ⁻¹ᵁ C.U₁ then .inl (pointHom (Over.w y) h)
  else .inr (pointHom (Over.w y) (C.le_preimage₀ y h))

omit [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] in
/-- The intersection of the charts is affine. -/
theorem isAffineOpen_inf : IsAffineOpen (C.U₀ ⊓ C.U₁) :=
  C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t

/-- A rational point is determined by a point of the overlap which gives its chart point. -/
theorem left_eq_of_rationalPoint_elim {y : specOver k k ⟶ X}
    {g : C.toTwoChartCurve.A →ₐ[k] k}
    (h : (C.rationalPoint y).elim (fun e ↦ g.comp C.toTwoChartCurve.i₁ = e)
      (fun e ↦ g.comp C.toTwoChartCurve.i₀ = e)) :
    y.left = Spec.map (show Γ(X.left, C.U₀ ⊓ C.U₁) ⟶ CommRingCat.of k from
      CommRingCat.ofHom g.toRingHom) ≫ C.isAffineOpen_inf.fromSpec := by
  have key : ∀ {U : X.left.Opens} (hU : IsAffineOpen U) (hle : C.U₀ ⊓ C.U₁ ≤ U)
      (hy : ⊤ ≤ y.left ⁻¹ᵁ U), y.left.appLE U ⊤ hy ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
        X.left.presheaf.map (homOfLE hle).op ≫ (show Γ(X.left, C.U₀ ⊓ C.U₁) ⟶ CommRingCat.of k from
          CommRingCat.ofHom g.toRingHom) →
      y.left = Spec.map (show Γ(X.left, C.U₀ ⊓ C.U₁) ⟶ CommRingCat.of k from
        CommRingCat.ofHom g.toRingHom) ≫ C.isAffineOpen_inf.fromSpec := fun hU hle hy he ↦ by
    rw [← hU.map_fromSpec C.isAffineOpen_inf (homOfLE hle).op, ← Category.assoc, ← Spec.map_comp,
      ← he, Spec_map_appLE_comp_fromSpec y.left hU hy]
  by_cases h₁ : ⊤ ≤ y.left ⁻¹ᵁ C.U₁
  · rw [rationalPoint, dif_pos h₁] at h
    exact key C.isAffineOpen₁ inf_le_right h₁
      (CommRingCat.hom_ext (congrArg (fun e ↦ e.toRingHom) h).symm)
  · rw [rationalPoint, dif_neg h₁] at h
    exact key C.isAffineOpen₀ inf_le_left (C.le_preimage₀ y h₁)
      (CommRingCat.hom_ext (congrArg (fun e ↦ e.toRingHom) h).symm)

end TwoChartCover

end ClassicalLanglands.Picard
