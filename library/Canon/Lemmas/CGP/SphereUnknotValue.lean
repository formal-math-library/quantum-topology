/-
The round unknot of the 3-sphere over the half-space with its compatible class, and its value of
the invariant `N`.
-/
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The value of `N` on the round unknot

At every level `r ≥ 2` not divisible by `4`, the round unknot of the 3-sphere coloured by a
typical module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, carries a class with the value `α + r - 1`, the degree
of the colour, on its meridians, and with this class `d(α)` is a value of `N`.

## Main results

* `CGP.exists_isSurgeryValue_halfSpace_unknot`
-/

open CategoryTheory MonoidalCategory Set QuantumGroup UnrolledSl2 AlgebraicTopology Metric
open scoped Manifold ContDiff

noncomputable section

namespace CGP

/-- The round unknot coloured `V_α` of the 3-sphere charted over the half-space has a class that
takes the value `α + r - 1` on its meridians, with which the triple is compatible and `d(α)` is a
value of `N`. -/
theorem exists_isSurgeryValue_halfSpace_unknot {r : ℕ} [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ w : singularCohomologyB ℤ
        ↥((halfSpaceSphereGraph (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true)).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ (e : Set _) μ,
        (halfSpaceSphereGraph (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true)).IsMeridian
          e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
      IsCompatible r
        (halfSpaceSphereGraph (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true)) w ∧
      IsSurgeryValue r
        (halfSpaceSphereGraph (RibbonGraphB.Diagram.roundAnnulus (typicalModule r α) true)) w
        (modifiedDim r α) := by
  set V := typicalModule r α with hV
  set Λ := RibbonGraphB.Diagram.roundAnnulus V true with hΛ
  set a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) with ha
  set w₀ := RibbonGraphB.sphereRoundClass V true (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) a with hw₀
  have hmer : ∀ (e : Set _) μ, (RibbonGraphB.sphereGraph Λ).IsMeridian e μ →
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w₀ = a := fun e μ hμ => by
    rw [hw₀, RibbonGraphB.evalLoop_sphereRoundClass_of_isMeridian _ true _ e μ hμ]
    simp [RibbonGraphB.roundSign]
  have hc : IsCompatible r (RibbonGraphB.sphereGraph Λ) w₀ := by
    intro e Y he μ hμ
    rw [hmer e μ hμ]
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon (P := RibbonGraphB.sphereDrawing Λ)
    exact (hasDegree_typicalModule_iff r α _).2 rfl
  have hv : IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) w₀ (modifiedDim r α) :=
    isSurgeryValue_sphereGraph_of_isCompatible h4 Λ hc (fun _ => a)
      (fun ρ b hb => (hasDegree_typicalModule_iff r α b).1 hb)
      ⟨(0 : Fin 1), WeightModuleB.projective_typicalModule hα⟩ (fun i : Fin 0 => i.elim0)
      (isRenormalizedValue_roundAnnulus_typical hr hα)
  -- transport to the half-space
  set f := Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  let T := RibbonGraphB.sphereGraph Λ
  let T' := T.mapDiffeomorph f preserves_diffeomorph_overHalfSpace_sphere
  have hsupp : T'.support = f '' T.support := T.mapDiffeomorph_support _ _
  have hm : MapsTo f (T.support)ᶜ (T'.support)ᶜ := fun x hx hx' => by
    rw [hsupp] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    exact hx (f.injective hxy ▸ hy)
  have hm' : MapsTo f.symm (T'.support)ᶜ (T.support)ᶜ := fun y hy hx =>
    hy (hsupp ▸ ⟨f.symm y, hx, f.apply_symm_apply y⟩)
  set K : C(↥(T'.support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨hm'.restrict f.symm _ _, (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set F : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hKF : K.comp F = ContinuousMap.id _ := by
    exact ContinuousMap.ext fun x => Subtype.ext (f.symm_apply_apply x)
  have hd : IsTripleDiffeomorphism f T w₀ T' (singularCohomologyB.map ℤ _ 1 K w₀) := by
    refine ⟨preserves_diffeomorph_overHalfSpace_sphere, T.carries_mapDiffeomorph _ _, hm, ?_⟩
    have h := congrArg (fun g => g w₀) (singularCohomologyB.map_comp ℤ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 K F)
    simp only [hKF, singularCohomologyB.map_id, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply] at h
    exact h.symm
  have key : ∀ U, U = T' → ∃ w : singularCohomologyB ℤ ↥(U.support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      (∀ (e : Set _) μ, U.IsMeridian e μ →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w = a) ∧
      IsCompatible r U w ∧ IsSurgeryValue r U w (modifiedDim r α) := by
    rintro U rfl
    refine ⟨_, fun e μ hμ => ?_, hd.isCompatible_iff.2 hc, (hd.isSurgeryValue_iff _).2 hv⟩
    obtain ⟨μ₀, hμ₀, hμ₀'⟩ := hd.exists_comp_eq μ
    rw [hd.evalLoop_eq μ₀ μ hμ₀']
    exact hmer _ μ₀ (hd.symm.isMeridian hμ μ₀ hμ₀)
  exact key _ (halfSpaceSphereGraph_eq Λ)

end CGP

end
