import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.LocalDiffeo
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Collar
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Match
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Glue
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Bicollar
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Laws
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units


noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace BordismConstruction

variable (n : ℕ)

theorem exists_isGluing {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W₁ : Cobordism Y₀ Y₁)
    (W₂ : Cobordism Y₁ Y₂) : ∃ W : Cobordism Y₀ Y₂, W₁.IsGluing W₂ W :=
  glueEx (n := n) (collar1 (n := n) (localDiffeo n) (retract n)) _ _ _ W₁ W₂

variable {n}

theorem diffeomorphic_of_isGluing {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
    (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (V V' : Cobordism Y₀ Y₂) :
    W₁.IsGluing W₂ V → W₁.IsGluing W₂ V' → V.Diffeomorphic V' :=
  fun h h' => Associativity.unique (n := n) (localDiffeo n)
    (SeamCollar.bicollarNE (n := n) (localDiffeo n) (retract n)) (match_ (n := n) (localDiffeo n))
    h h'

attribute [local instance] cyl_fact

theorem cylinder_isUnit (Y : ClosedOrientedManifold.{u} n) [Nonempty Y] :
    (∀ Y' (W : Cobordism Y Y'),
      (cyl_cyl Y (cylOr_orient Y) (cylOr_hi Y) (cylOr_ho Y)).IsGluing W W) ∧
    ∀ Y' (W : Cobordism Y' Y),
      W.IsGluing (cyl_cyl Y (cylOr_orient Y) (cylOr_hi Y) (cylOr_ho Y)) W := by
  have hC := collar1 (n := n) (localDiffeo n) (retract n)
  have hor : ∀ Y₁ (W : Cobordism Y Y₁) c, IsCollar n W.inclIn c →
      (cylOr_orient Y).IsPreservedBy W.orientation (Cylinder.j₁ c) ∧
        (cylOr_orient Y).neg.IsPreservedBy W.orientation (cyl_jf c) := fun _ W c hc =>
    cylOr_pres_of_ends W c hc (cylEnd_pres_bot W c hc) (cylEnd_pres_top W c hc)
  refine ⟨fun Y' W => cyl_isGluing_in hC W _ (cylOr_hi Y) (cylOr_ho Y) fun c σ hc hσ =>
    ⟨(hor Y' W c hc).1, cyl_shiftOrient _ _ W c σ hc hσ⟩, fun Y' W => ?_⟩
  have := cyl_isGluing_in_dual hC W.dual _ (cylOr_hi Y) (cylOr_ho Y) fun c σ hc hσ =>
    ⟨(hor Y' W.dual c hc).2, cyl_shiftOrient _ _ W.dual c σ hc hσ⟩
  exact cyl_isGluing_dual_dual (cyl_isGluing_dual this)

end BordismConstruction
