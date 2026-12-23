import Canon.Bridge.Proofs.InfinityCat.Filtered.SmallPointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseColimit
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# The points over the stages of a colimit of spaces

Let `h` be a colimit cocone with apex `a` in the spaces on a small simplicial set `K`, and let a
left fibration over `K` carry a family of points of the stages which on every fibre is a weak
equivalence onto the points of the stage.  Then any map from its total to the points of `a` which
a square over `h` joins to the family is a weak equivalence.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.

## Main results

* `InfinityCat.isWeakEquivalence_of_isColimitCocone_totals`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

/-- In the spaces, the points over the stages of a colimit cocone account up to weak equivalence
for those of the apex. -/
theorem isWeakEquivalence_of_isColimitCocone_totals {K E : SSet.{u + 1}}
    [∀ m, Small.{u} (E.obj m)] {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}} {a : kanComplexNerve.{u} _⦋0⦌}
    (hh : IsColimitCocone h a) {p : E ⟶ K} (hp : leftFibrations p)
    {τ : E ⊗ Δ[1] ⟶ kanComplexNerve.{u}} (hτ₀ : ι₀ ≫ τ = SSet.const kanComplexNerve.point)
    (hτ₁ : ι₁ ≫ τ = p ≫ ι₀ ≫ h)
    (hfib : ∀ (b : K _⦋0⦌) (ν : (fibre p b : SSet.{u + 1}) ⟶
        SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point ((ι₀ ≫ h).app _ b)),
      MapSpace.family ν = (fibre p b).ι ▷ Δ[1] ≫ τ → HigherCat.IsWeakEquivalence ν)
    (κ : E ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point a)
    {σ : (E ⊗ Δ[1]) ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    (hσ₀ : ι₀ ≫ σ = SSet.const kanComplexNerve.point) (hσ₁ : ι₁ ≫ σ = p ▷ Δ[1] ≫ h)
    (hστ : ι₀ ▷ Δ[1] ≫ σ = τ) (hσκ : ι₁ ▷ Δ[1] ≫ σ = MapSpace.family κ) :
    HigherCat.IsWeakEquivalence κ := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let pt := kanComplexNerve.point.{u}
  -- the points over the stages form a colimit cocone of the constant diagram at the point
  obtain ⟨ξ, hξa, hξc, hξ₁⟩ := mappingCylinder_o.exists_cocone_extension p τ hτ₁ hh.1
  have hb : ∀ b : K _⦋0⦌, SSet.IsColimitCylinder
      ((fibre p b).ι ▷ Δ[1] ≫ mappingCylinder_o.body p ≫ ι₀ ≫ ξ)
      ((mappingCylinder_o.top p ≫ ι₀ ≫ ξ).app _ b) := by
    intro b
    rw [hξa, ← SSet.ι₀_comp_assoc, hξc]
    obtain ⟨ν, hν⟩ := MapSpace.exists_family_eq (a := pt) (b := (ι₀ ≫ h).app _ b)
      ((fibre p b).ι ▷ Δ[1] ≫ τ)
      (by rw [SSet.ι₀_comp_assoc, hτ₀, comp_const])
      (by rw [SSet.ι₁_comp_assoc, hτ₁, reassoc_of% fibre_ι_comp p b, const_comp])
    exact isColimitCylinder_of_isWeakEquivalence_points _ _ ν hν (hfib b ν hν)
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq (a := pt) (b := a)
    (mappingCylinder_o.start p ▷ Δ[1] ≫ ξ)
    (by rw [SSet.ι₀_comp_assoc, mappingCylinder_o.start_eq, Category.assoc, hξa, hτ₀])
    (by rw [SSet.ι₁_comp_assoc, hξ₁, comp_const])
  have hθw : HigherCat.IsWeakEquivalence θ := by
    refine isWeakEquivalence_of_isColimitCocone_points ?_
    rw [hθ]
    refine isColimitCocone_iff_isColimitCylinder.2
      ((mappingCylinder_o.isColimitCylinder_start_iff_top hp hξ₁ hb).2 ?_)
    rw [hξc]
    exact isColimitCocone_iff_isColimitCylinder.1 hh
  refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq (f := θ) hθw
    (MapSpace.homotopyClass_mk_eq ?_)
  have hph₀ : ι₀ ≫ p ▷ Δ[1] ≫ h = p ≫ ι₀ ≫ h := SSet.ι₀_comp_assoc _ _
  have hph₁ : ι₁ ≫ p ▷ Δ[1] ≫ h = SSet.const a := by
    rw [SSet.ι₁_comp_assoc, hh.1, comp_const]
  have e₁ := MapEdge.cls_square σ (fst _ _ ≫ SSet.const pt) (MapSpace.family κ) τ
    (p ▷ Δ[1] ≫ h) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (MapSpace.ι₀_family _)
    (MapSpace.ι₁_family _) hτ₀ hτ₁ hph₀ hph₁ (by rw [hσ₀, comp_const]) hσκ hστ hσ₁
  have e₂ := MapEdge.cls_square (mappingCylinder_o.body p ▷ Δ[1] ≫ ξ) τ (p ▷ Δ[1] ≫ h)
    (MapSpace.family θ) (fst _ _ ≫ SSet.const a) hτ₀ hτ₁ hph₀ hph₁ (MapSpace.ι₀_family _)
    (MapSpace.ι₁_family _) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [SSet.ι₀_comp_assoc, hξa])
    (by rw [← comp_whiskerRight_assoc, mappingCylinder_o.ι₁_body, comp_whiskerRight_assoc, hξc])
    (by rw [← comp_whiskerRight_assoc, ← mappingCylinder_o.start_eq, hθ])
    (by rw [SSet.ι₁_comp_assoc, hξ₁, comp_const, comp_const])
  rw [MapEdge.cls_fst, Category.id_comp] at e₁
  rw [MapEdge.cls_fst, Category.comp_id] at e₂
  exact (e₁.trans e₂).symm

end InfinityCat
