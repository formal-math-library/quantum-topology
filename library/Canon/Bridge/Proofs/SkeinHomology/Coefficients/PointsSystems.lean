/-
Every oriented surface has a system of points.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsFields
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsInclusion
import Canon.Bridge.Proofs.SkeinHomology.Points.Juxtaposition
import Canon.Bridge.Proofs.SkeinHomology.Points.Laws
import Canon.Bridge.Proofs.SkeinHomology.Points.OpsInclusion
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness

/-!
# Systems of points

For a linear ribbon category with the twist as balancing, the points and coupons at the families
of planes of the unions of smooth discs of an oriented surface form a system of points: they are
lawful, natural in inclusions, juxtaposed from those inside the standard plane and, as the colours
are the skein category of the plane, universal at all planes of a union.

## Main results

* `RibbonGraphB.nonempty_pointsSystem`: the system of points of a surface.
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

/-- **Every oriented surface has a system of points.** -/
theorem nonempty_pointsSystem (k : Type w) [CommRing k] {A : Type w} [SmallCategory A]
    [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)
    (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] :
    letI := HalfPlane.balancedOfTwist θ hθ.1
    Nonempty (PointsSystem k θ M) := by
  let : Canon.BalancedBraided A := HalfPlane.balancedOfTwist θ hθ.1
  exact ⟨{
    value := fun V => pointsValue k θ hθ (incl_mem_discOpens V)
    ops := fun V => pointsOps k θ hθ (incl_mem_discOpens V)
    laws := fun V => laws_pointsOps k θ hθ (incl_mem_discOpens V)
    linear := fun V r e => isSlotwiseLinear_pointsValue hθ (incl_mem_discOpens V) r e
    map := fun {V V'} f r => pointsValueInclusion k θ hθ (discOpens_mono (leOfHom f))
      (incl_mem_discOpens V) (incl_mem_discOpens V') (discArrow_incl f) r
    map_relabel := fun {V V'} f {r} τ e X => relabelAt_comp_pointsValueInclusion k θ hθ
      (discOpens_mono (leOfHom f)) (incl_mem_discOpens V) (incl_mem_discOpens V') (discArrow_incl f)
      _ _ (fun τ e X => arrow_mk_pointsOps_relabelAt_inPlanes k θ hθ (incl_mem_discOpens V) τ e X)
      (fun τ e X => arrow_mk_pointsOps_relabelAt_inPlanes k θ hθ (incl_mem_discOpens V') τ e X)
      τ e X
    map_fuse := fun {V V'} f {r} e X => fuseAt_comp_pointsValueInclusion k θ hθ
      (discOpens_mono (leOfHom f)) (incl_mem_discOpens V) (incl_mem_discOpens V') (discArrow_incl f)
      _ _ (fun e X => arrow_mk_pointsOps_fuseAt k θ hθ (incl_mem_discOpens V) e X)
      (fun e X => arrow_mk_pointsOps_fuseAt k θ hθ (incl_mem_discOpens V') e X) e X
    map_unit := fun {V V'} f {r} e X => unitAt_comp_pointsValueInclusion k θ hθ
      (discOpens_mono (leOfHom f)) (incl_mem_discOpens V) (incl_mem_discOpens V') (discArrow_incl f)
      _ _ (fun e X => arrow_mk_pointsOps_unitAt k θ hθ (incl_mem_discOpens V) e X)
      (fun e X => arrow_mk_pointsOps_unitAt k θ hθ (incl_mem_discOpens V') e X) e X
    map_comp := fun {V V' V''} f g r y X => pointsValueInclusion_comp k θ hθ
      (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g)) (discOpens_mono (leOfHom (f ≫ g)))
      (incl_mem_discOpens V) (incl_mem_discOpens V') (incl_mem_discOpens V'') (discArrow_incl f)
      (discArrow_incl g) (discArrow_incl (f ≫ g)) (discArrow_comp f g) r y X
    plane := SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)
    planeValue := standardPoints k θ hθ
    planeOps := standardOps k θ hθ
    planeLaws := Ops.Laws.pullback _
      (laws_pointsOps k θ hθ (U := (⊤ : Opens (ℝ × ℝ))) surfacePoint_id_mem_top.{w})
    planeLinear := isSlotwiseLinear_standardPoints k θ hθ
    juxtaposition := fun V _ y => ⟨planeJuxtaposition k θ (incl_mem_discOpens V) y,
      isSlotwiseLinear_planeJuxtaposition k θ _ y,
      nonempty_juxtaposition_pointsOps k θ hθ _ y⟩
    universal := fun V => exists_isUniversal_pointsValue hθ
      (SkeinCat.isEquivalence_pointCoupon_of_isRibbon k hθ) V }⟩

end RibbonGraphB

end
