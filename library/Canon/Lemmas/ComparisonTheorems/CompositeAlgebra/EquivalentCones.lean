import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.AxisPushforward
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ConeFactorisation
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.TruthValues
import Canon.Lemmas.FurtherNotions.GluedExcision.EquivalentCocones

/-!
# Factorisations of equivalent cones

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration.  Two cones in `C` that are equivalent over the
base and factor through cones in the fibre over the corolla factor through equivalent ones.  If one
of these is a colimit, then so is the other, for shapes whose constant diagrams have constant
colimits.

## Main results

* `ComparisonTheorems.CompositeAlgebra.FactorsThrough.isColimitCocone_of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C K L : SSet.{u}} {p : C ⟶ NDelta.{u} n}

/-- A pushforward of a diagram is one of each diagram that is equivalent over the base. -/
theorem IsUnderlyingPushforward.of_areNaturallyEquivalentOver {F F' : L ⟶ C}
    {E : L ⟶ (deltaUnderlying n p : SSet.{u})} (h : IsUnderlyingPushforward p F' E)
    (e : AreNaturallyEquivalentOver p F F') : IsUnderlyingPushforward p F E := by
  have hp := e.1
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨H, rfl, H₁, Hp, hH⟩ := e.exists_invertibleTransformation
  obtain ⟨P, hP, P₀, P₁⟩ := h
  obtain ⟨c, hc, c₀, c₁⟩ := exists_comp_isActivePushforward (p := p) (a := H) (b := P)
    (fun k => ⟨isCoCartesianEdge_of_isInvertibleEdge hp _
      ((isInvertibleEdge_iff_edge _).1 (hH k)), by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Hp, lift_fst_assoc, SSet.const_comp,
        yonedaEquiv_const_one]
      exact isActiveEdge_σ _⟩) hP (H₁.trans P₀.symm)
  exact ⟨c, hc, c₀, c₁.trans P₁⟩

namespace FactorsThrough

/-- A factorisation of a cone is a pushforward, as diagrams on the cylinder. -/
theorem isUnderlyingPushforward_cylinder (hp : InnerFibration p) {g : K ⊗ Δ[1] ⟶ C}
    {h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})} (H : FactorsThrough p g h) :
    IsUnderlyingPushforward p g h := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨G, rfl, h₂, h₀⟩ := H
  obtain ⟨c, c₀, c₁, d₀, d₁⟩ := exists_collapse K
  refine ⟨c ≫ G, fun v => ?_, by rw [reassoc_of% c₀], by rw [reassoc_of% c₁, h₀]⟩
  obtain hv | hv := cylinder_vertex_cases v
  · rw [hv, ← SSet.const_comp, ← lift_whiskerRight_assoc, reassoc_of% d₀]
    exact h₂ v.1
  · rw [hv, ← SSet.const_comp, ← lift_whiskerRight_assoc, reassoc_of% d₁, lift_fst_assoc,
      SSet.const_comp, yonedaEquiv_const_one, σ_naturality_apply]
    exact ⟨isCoCartesianEdge_σ hp _, isActiveEdge_σ _⟩

/-- **Colimits and equivalent cones.**  A cone that is equivalent over the base to one that factors
through a colimit factors only through colimits. -/
theorem isColimitCocone_of_areNaturallyEquivalentOver (hp : IsCoCartesianFibration p)
    (hK : ∀ x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌,
      IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})) x)
    {g g' : K ⊗ Δ[1] ⟶ C} {h h' : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})}
    {x x' : (deltaUnderlying n p : SSet.{u}) _⦋0⦌} (H : FactorsThrough p g h)
    (H' : FactorsThrough p g' h') (e : AreNaturallyEquivalentOver p g g')
    (hx : ι₁ ≫ h = SSet.const x) (hh' : IsColimitCocone h' x') : IsColimitCocone h x := by
  have := hp.1
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  exact FurtherNotions.GluedExcision.isColimitCocone_of_areNaturallyEquivalent hK hx hh'
    ((H.isUnderlyingPushforward_cylinder hp.1).areNaturallyEquivalent hp
      ((H'.isUnderlyingPushforward_cylinder hp.1).of_areNaturallyEquivalentOver e))

end FactorsThrough

end ComparisonTheorems.CompositeAlgebra
