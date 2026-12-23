/-
The compression step from a surgery trade.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Trade
import Canon.DGGPR.Proofs.Spanning.Reduction

/-!
# The compression step

When the cylinder over a surface is the surgered side of a trade whose other side is glued from
two pieces through a middle surface, the second piece spans the surface beside every surface.

## Main results

* `DGGPR.Spanning.spansBeside_of_factor`: spanning from a factor for every filling.
* `DGGPR.Spanning.IsSurgeryTrade.spansBeside_upper`.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open DGGPR.Universal Canon.SpinTQFT

noncomputable section

universe w v u

namespace DGGPR.Spanning

section Factor

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k} {S R : 𝒞}

/-- If, after every filling, the values are multiples of those through a composite, the second
factor spans. -/
theorem spansBeside_of_factor (f : S ⟶ R) (g : R ⟶ S)
    (h : ∀ (B : 𝒞) (x : 𝟙_ 𝒞 ⟶ S ⊗ B), ∃ a : k, ∀ y : S ⊗ B ⟶ 𝟙_ 𝒞,
      τ (x ≫ y) = a * τ (x ≫ ((f ≫ g) ▷ B) ≫ y)) :
    SpansBeside τ fun _ : Unit => g := fun B => by
  refine eq_top_iff.2 (Canon.universalSpace.span_vector.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := h B x
  refine Submodule.mem_iSup_of_mem () ⟨a • Space.vector τ (x ≫ f ▷ B), ?_⟩
  rw [map_smul]
  change a • Space.map (g ▷ B) (Space.vector τ (x ≫ f ▷ B)) = Space.vector τ x
  refine Space.ext_evaluate fun y => ?_
  simp [ha y, comp_whiskerRight, Category.assoc]

end Factor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {R : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R}
  {G : C} {c δ : k}

namespace IsSurgeryTrade

variable
  (hmul : ∀ M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, M.IsAdmissible → N.IsAdmissible → M.IsGluing N X → Z X = Z M * Z N)
  (hconn : ∀ (V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
    (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
    (ψ : V.toBordismB.carrier → W.toBordismB.carrier) (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier)
    (U : Set (ℝ × ℝ × ℝ)) (graph rest : BordismFigure C V.toBordismB.carrier),
    IsSurgeryTrade R f G V W τ σ ψ χ U graph rest →
    (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0)) →
    V.IsAdmissible → W.IsAdmissible →
    ConnectedSpace V.toBordismB.carrier → ConnectedSpace W.toBordismB.carrier →
    ∃ (Z₀ : Type) (_ : TopologicalSpace Z₀) (e : Z₀ → V.toBordismB.carrier)
      (θ : Fin 1 → Circle × ℂ → Z₀) (hθ : Canon.IsEmbeddedTubeFamily θ) (n : ℕ)
      (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ),
      Continuous e ∧ Injective e ∧ (∀ i p, e (θ i p) = τ i p) ∧ A.IsSymm ∧
      (∀ u, hθ.values u ∈ Canon.linkingRelation A) ∧
      Z W = c * δ ^ (W.weight - V.weight -
        (Canon.IntegralForm.signature A - Canon.IntegralForm.signature A.toBlocks₁₁)) * Z V)
  (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')

include hmul hconn

/-- **The upper piece spans.**  If the mapping cylinder of the identity of a surface is the
surgered side of a trade and the other side is glued from two admissible pieces, the upper piece
spans the surface. -/
theorem spansBeside_upper {S S₁ : DecoratedSurface C} {V W : DecoratedCobordism S S}
    {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0))
    (hW : W.IsAdmissible) (hcyl : W.IsMappingCylinder (SurfaceIso.refl S).toDiffeomorph)
    {lower : DecoratedCobordism S S₁} {upper : DecoratedCobordism S₁ S}
    (hl : lower.IsAdmissible) (hu : upper.IsAdmissible) (hV : lower.IsGluing upper V) :
    SpansBeside (value (L := L) hcongr) fun _ : Unit =>
      Cob.homMk (S := ⟨S₁⟩) (T := ⟨S⟩) upper hu := by
  refine spansBeside_of_factor (Cob.homMk (S := ⟨S⟩) (T := ⟨S₁⟩) lower hl) _ fun B x => ?_
  obtain ⟨a, ha⟩ := h.exists_value_whiskerRight_eq hmul hconn hcongr hleft
    (hV.isAdmissible hl hu) hW B x
  refine ⟨a, fun y => ?_⟩
  rw [Cob.homMk_comp hl hu (hV.isAdmissible hl hu) hV, ← ha y,
    ← Cob.ofIso_eq_homMk (L := L) (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) hW hcyl]
  show _ = value hcongr (x ≫ (𝟙 (⟨S⟩ : Cob L) ▷ B) ≫ y)
  rw [id_whiskerRight, Category.id_comp]

end IsSurgeryTrade

end DGGPR.Spanning

end
