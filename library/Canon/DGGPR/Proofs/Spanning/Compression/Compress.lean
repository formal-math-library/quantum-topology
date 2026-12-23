/-
The compression step for an extension of the renormalised invariant.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Bridge
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Complexity
import Canon.DGGPR.Proofs.Spanning.Compression.Step
import Canon.DGGPR.Proofs.Spanning.Setting

/-!
# The compression step

A surface with non-zero first Betti number is spanned by the middle surface of a band surgery
beside a projective point, which has lower complexity: this surgery is traded for a coupon in the
column over that point, and the surgered cylinder with the coupon factors through the middle.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.exists_compress`: the step from the law of a surgery trade
  beside a projective strand.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open DGGPR.Universal

noncomputable section

universe v

namespace DGGPR.Spanning

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The compression step.**  If beside every projective strand some coupon takes the place of
surgery on a strand of the colour `G` in closed connected cobordisms, then every surface with
non-zero first Betti number and projective points is spanned by one of lower complexity. -/
theorem IsInvariantExtension.exists_compress (hZ : IsInvariantExtension θ hF Λ t D dm Z) (G : C)
    (law : ∀ p : C × Bool, Projective p.1 →
      ∃ (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))) (c δ : k),
      ∀ (V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
        (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
        (ψ : V.toBordismB.carrier → W.toBordismB.carrier)
        (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier) (U : Set (ℝ × ℝ × ℝ))
        (graph rest : BordismFigure C V.toBordismB.carrier),
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
        graph rest →
      (∀ u ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, u) ∈ Canon.coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, u) ∉ Canon.coreCircle (τ 0)) →
      V.IsAdmissible → W.IsAdmissible →
      ConnectedSpace V.toBordismB.carrier → ConnectedSpace W.toBordismB.carrier →
      ∃ (Z₀ : Type) (_ : TopologicalSpace Z₀) (e : Z₀ → V.toBordismB.carrier)
        (θ₀ : Fin 1 → Circle × ℂ → Z₀) (hθ₀ : Canon.IsEmbeddedTubeFamily θ₀) (n : ℕ)
        (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ),
        Continuous e ∧ Injective e ∧ (∀ j q, e (θ₀ j q) = τ j q) ∧ A.IsSymm ∧
        (∀ u, hθ₀.values u ∈ Canon.linkingRelation A) ∧
        Z W = c * δ ^ (W.weight - V.weight -
          (Canon.IntegralForm.signature A - Canon.IntegralForm.signature A.toBlocks₁₁)) * Z V)
    (S : DecoratedSurface C) (hS : HasProjectivePoints S) (hb : betti S ≠ 0) :
    ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
      (g : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
      SpansBeside (value hZ.congr) g ∧ ∀ a, complexity (R a) < complexity S := by
  obtain ⟨B, γ, c, hc, hproj, ⟨K⟩, hcard, hrank, -⟩ := exists_compression hS hb
  obtain ⟨f, z, δ, hlaw⟩ := law (B.mark.colour, B.mark.positive) hproj
  obtain ⟨lower, upper, V, W, τ, σ, ψ, χ, U, graph, rest, hl, hu, hgl, hW, hcyl, htr, hleft⟩ :=
    K.exists_compressionTrade hc G f
  refine ⟨1, fun _ => K.middle hc G, fun _ => Cob.homMk (S := ⟨K.middle hc G⟩) (T := ⟨S⟩) upper hu,
    fun B' => ?_, fun _ => complexity_lt_of_surface_eq rfl hcard hrank⟩
  refine eq_top_iff.2 ((htr.spansBeside_upper hZ.mul hlaw hZ.congr hleft hW hcyl hl hu hgl
    B').ge.trans (iSup_le fun _ => ?_))
  exact le_iSup_of_le 0 le_rfl

end DGGPR.Spanning

end
