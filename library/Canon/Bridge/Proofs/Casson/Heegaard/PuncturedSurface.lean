/-
The punctured surface of a disc chart.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Casson.Heegaard

/-!
# The punctured surface of a disc chart

The punctured surface of a disc chart has the fundamental group of the surface less the centre of
the disc, and the boundary loop becomes the circle of the plane of the chart after conjugation.

## Main definitions

* `Bridge.puncturedToCompl`: the punctured surface into the surface less the centre.

## Main results

* `Bridge.bijective_map_puncturedToCompl`, `Bridge.representsLoop_puncturedToCompl_iff`
* `Bridge.pathConnectedSpace_puncturedSurface`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff ComplexConjugate
open FundamentalGroup (RepresentsLoop)
open Casson.IsCassonOrientation (puncturedSurface boundaryLoop)

namespace Bridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

variable (h : Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ ψ)

/-- Outside the open disc of the plane is outside that of the chart. -/
theorem mem_image_ball_iff (x : ↥(H₁ ∩ H₂)) :
    x ∈ boundaryPlane h '' ball 0 1 ↔ (x : M) ∈ ψ '' {v | v 2 = 0 ∧ ‖v‖ < 1} := by
  have hn : ∀ a b : ℝ, ‖(!₂[a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖(⟨a, b⟩ : ℂ)‖ := fun a b => by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_three]
    simp
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨by simp, ?_⟩, (coe_boundaryPlane h z).symm⟩
    rw [hn, show (⟨z.re, -z.im⟩ : ℂ) = conj z from rfl, Complex.norm_conj]
    exact mem_ball_zero_iff.1 hz
  · rintro ⟨v, ⟨hv2, hv⟩, hvx⟩
    have hv' : v = !₂[v 0, v 1, 0] := by
      ext i; fin_cases i <;> simp [hv2]
    refine ⟨conj ⟨v 0, v 1⟩, mem_ball_zero_iff.2 ?_, Subtype.ext ?_⟩
    · rw [Complex.norm_conj, ← hn, ← hv']; exact hv
    · rw [coe_boundaryPlane, ← hvx]
      simp [← hv']

/-- The punctured surface into the surface less the centre of the disc. -/
def puncturedToCompl :
    C(↥(puncturedSurface H₁ H₂ ψ), ({boundaryPlane h 0}ᶜ : Set ↥(H₁ ∩ H₂))) :=
  ⟨fun x => ⟨⟨x, x.2.1⟩, fun e => x.2.2 ((mem_image_ball_iff h _).1
      ⟨0, mem_ball_self one_pos, (mem_singleton_iff.1 e).symm⟩)⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The point of the manifold is kept. -/
@[simp] theorem coe_puncturedToCompl (x : ↥(puncturedSurface H₁ H₂ ψ)) :
    ((puncturedToCompl h x : ↥(H₁ ∩ H₂)) : M) = x :=
  rfl

/-- The punctured surface as the complement of the open disc in the surface. -/
def puncturedHomeomorph :
    ↥(puncturedSurface H₁ H₂ ψ) ≃ₜ ((boundaryPlane h '' ball 0 1)ᶜ : Set ↥(H₁ ∩ H₂)) where
  toFun x := ⟨⟨x, x.2.1⟩, fun e => x.2.2 ((mem_image_ball_iff h _).1 e)⟩
  invFun x := ⟨(x : ↥(H₁ ∩ H₂)), x.1.2, fun e => x.2 ((mem_image_ball_iff h _).2 e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [T2Space M]

/-- The inclusion is bijective on fundamental groups. -/
theorem bijective_map_puncturedToCompl (x : ↥(puncturedSurface H₁ H₂ ψ)) :
    Bijective (FundamentalGroup.map (puncturedToCompl h) x) := by
  let e : C(_, _) := ⟨puncturedHomeomorph h, (puncturedHomeomorph h).continuous⟩
  have he : puncturedToCompl h = (Canon.complBallToPunctured (boundaryPlane h)).comp e := rfl
  have hb := (Canon.bijective_map_compl_image_ball (isOpenEmbedding_boundaryPlane h) (e x)).comp
    (Canon.fundamentalGroup_map_bijective_of_homeomorph (puncturedHomeomorph h) x)
  refine (congrArg Bijective ?_).mp hb
  exact funext fun z => (Canon.fundamentalGroup_map_comp _ e z).symm

variable {g : ℕ} (hs : Canon.IsHeegaardSplitting g H₁ H₂)
include hs

include h in
/-- The punctured surface is path connected. -/
theorem pathConnectedSpace_puncturedSurface [ConnectedSpace M] :
    PathConnectedSpace ↥(puncturedSurface H₁ H₂ ψ) := by
  have := (pathConnectedSpace_compl hs o (boundaryPlane h 0)).1
  obtain ⟨H, -, h1, hfix⟩ :=
    Canon.exists_puncturedDiscRetraction (isOpenEmbedding_boundaryPlane h)
  refine (Surjective.pathConnectedSpace
    (f := fun x => (puncturedHomeomorph h).symm ⟨(H (1, x) : ↥(H₁ ∩ H₂)), h1 x⟩) (fun z => ?_)
    (by fun_prop))
  exact ⟨puncturedToCompl h z,
    (puncturedHomeomorph h).symm_apply_eq.2 (Subtype.ext
      (show (H (1, puncturedToCompl h z) : ↥(H₁ ∩ H₂)) = puncturedToCompl h z from
        congrArg Subtype.val (hfix 1 (puncturedToCompl h z) (puncturedHomeomorph h z).2)))⟩

omit hs [T2Space M] in
/-- The boundary loop goes to the circle of the plane after conjugation. -/
theorem puncturedToCompl_comp_boundaryLoop (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
    (hℓ : ∀ z : Circle, (ℓ z : M) = boundaryLoop ψ z) :
    (puncturedToCompl h).comp ℓ = planeCircle (isOpenEmbedding_boundaryPlane h) rfl :=
  ContinuousMap.ext fun z => Subtype.ext (Subtype.ext ((hℓ z).trans
    (coe_boundaryPlane h z).symm))

omit hs [T2Space M] in
/-- The boundary circle of the disc is a loop in the punctured surface. -/
theorem exists_boundaryLoop (h : Canon.CassonHeegaard.IsSideChart o.toOther H₁ H₂ ψ) :
    ∃ ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)), ∀ z, (ℓ z : M) = boundaryLoop ψ z := by
  refine ⟨⟨fun z => ⟨boundaryPlane h z, (boundaryPlane h z).2, fun e => ?_⟩,
    (continuous_subtype_val.comp ((isOpenEmbedding_boundaryPlane h).continuous.comp
      continuous_subtype_val)).subtype_mk _⟩, fun z => coe_boundaryPlane h z⟩
  obtain ⟨w, hw, hwz⟩ := (mem_image_ball_iff h _).2 e
  rw [(isOpenEmbedding_boundaryPlane h).injective hwz, mem_ball_zero_iff, Circle.norm_coe] at hw
  exact lt_irrefl _ hw

/-- An element represents the boundary loop when its image represents the circle. -/
theorem representsLoop_puncturedToCompl_iff [ConnectedSpace M]
    (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
    (hℓ : ∀ z : Circle, (ℓ z : M) = boundaryLoop ψ z) {x : ↥(puncturedSurface H₁ H₂ ψ)}
    {u : FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) x} :
    RepresentsLoop (FundamentalGroup.map (puncturedToCompl h) x u)
        (planeCircle (isOpenEmbedding_boundaryPlane h) rfl) ↔ RepresentsLoop u ℓ := by
  have := pathConnectedSpace_puncturedSurface h hs
  rw [← puncturedToCompl_comp_boundaryLoop h ℓ hℓ]
  exact representsLoop_map_iff_of_bijective _ (bijective_map_puncturedToCompl h x)
    (PathConnectedSpace.joined _ _)

end Bridge
