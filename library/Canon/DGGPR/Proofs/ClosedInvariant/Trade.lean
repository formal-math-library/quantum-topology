/-
Surgery on the core of a tube traded for a coupon, in the state spaces.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.DGGPR.Proofs.ClosedInvariant.TradeParts
import Canon.DGGPR.Proofs.ClosedInvariant.TradeWeight
import Canon.DGGPR.Proofs.Universal.Theory

/-!
# The surgery trade in the state spaces

For a closed invariant that is constant on diffeomorphism classes and multiplicative, a law for
trades between connected closed cobordisms gives the law for all: the factor of a trade between
fillings does not depend on what follows them, the shift of weights making it so.  Beside every
surface and after every filling the surgered cobordism is thus a multiple of the cobordism with
the coupon, with respect to the values.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.exists_value_eq`: closed cobordisms.
* `DGGPR.Spanning.IsSurgeryTrade.exists_factor_of_filling`: fillings.
* `DGGPR.Spanning.IsSurgeryTrade.exists_value_whiskerRight_eq`: in the category.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set Function

noncomputable section

universe w v u

namespace DGGPR.Spanning

open DGGPR.Universal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k]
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

/-- The two strands of the column keep their places by the core under an injective map. -/
private theorem hleft_comp {X Y : Type*} {e : X → Y} (he : Injective e) {τ : Circle × ℂ → X}
    {τ' : Circle × ℂ → Y} (hτ : ∀ p, e (τ p) = τ' p) {χ : ℝ × ℝ × ℝ → X} {χ' : ℝ × ℝ × ℝ → Y}
    (hχ : ∀ p ∈ column, e (χ p) = χ' p) :
    (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle τ ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle τ) ↔
    ∀ t ∈ Ioo (-1 : ℝ) 2, χ' (1 / 2, 1 / 4, t) ∈ Canon.coreCircle τ' ∧
      χ' (1 / 2, 3 / 4, t) ∉ Canon.coreCircle τ' := by
  refine forall₂_congr fun t ht => ?_
  have hcol : ∀ b ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), b, t) ∈ column := fun b hb => by
    simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hb.1, hb.2⟩, ht.1.le, ht.2.le⟩
  have hcore : Canon.coreCircle τ' = e '' Canon.coreCircle τ := by
    rw [Canon.coreCircle, Canon.coreCircle, ← range_comp]
    exact congrArg range (funext fun c => (hτ _).symm)
  rw [← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩), ← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩),
    hcore, he.mem_set_image, he.mem_set_image]

include hmul hconn

/-- **Closed cobordisms.**  The law of connected trades holds for every trade between closed
cobordisms with the core on the left strand of the column. -/
theorem exists_value_eq
    {V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0)) (hV : V.IsAdmissible) (hW : W.IsAdmissible) :
    ∃ (Z₀ : Type) (_ : TopologicalSpace Z₀) (e : Z₀ → V.toBordismB.carrier)
      (θ : Fin 1 → Circle × ℂ → Z₀) (hθ : Canon.IsEmbeddedTubeFamily θ) (n : ℕ)
      (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ),
      Continuous e ∧ Injective e ∧ (∀ i p, e (θ i p) = τ i p) ∧ A.IsSymm ∧
      (∀ u, hθ.values u ∈ Canon.linkingRelation A) ∧
      Z W = c * δ ^ (W.weight - V.weight -
        (Canon.IntegralForm.signature A - Canon.IntegralForm.signature A.toBlocks₁₁)) * Z V := by
  have hmeet : (χ '' column ∩ range (τ 0)).Nonempty := by
    obtain ⟨c, hc⟩ := (hleft 0 ⟨by norm_num, by norm_num⟩).1
    exact ⟨_, mem_image_of_mem χ (by
      simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
      norm_num), _, hc⟩
  obtain ⟨P, P', Q, j, jQ, j', τ₀, σ₀, ψ₀, χ₀, U₀, graph₀, rest₀, h₀, hjτ, hjχ, hc, hc', hP,
    hQ, hcompl, hP', hQ', hcompl', hwP, hwP', hwQ⟩ := h.exists_parts hmeet
  have hleft₀ := (hleft_comp hP.injective (hjτ 0) hjχ).2 hleft
  have hPa := hP.isAdmissible hV
  have hP'a := hP'.isAdmissible hW
  have hQa := hQ.isAdmissible hV
  obtain ⟨Z₀, iZ, e, θ, hθ, n, A, he, hei, heθ, hA, hval, hformula⟩ :=
    hconn P P' τ₀ σ₀ ψ₀ χ₀ U₀ graph₀ rest₀ h₀ hleft₀ hPa hP'a hc hc'
  refine ⟨Z₀, iZ, j ∘ e, θ, hθ, n, A, hP.isLocalDiffeomorph.contMDiff.continuous.comp he,
    hP.injective.comp hei, fun i p => (congrArg j (heθ i p)).trans (hjτ i p), hA, hval, ?_⟩
  rw [hmul P Q V hPa hQa (DecoratedCobordism.isGluing_of_isPart hP hQ hcompl (by omega)),
    hmul P' Q W hP'a hQa (DecoratedCobordism.isGluing_of_isPart hP' hQ' hcompl' (by omega)),
    hformula, hwP, hwP', mul_assoc]

variable {S T : DecoratedSurface C}

/-- **Fillings.**  The factor of a trade between fillings does not depend on what follows. -/
theorem exists_factor_of_filling {V W : DecoratedCobordism DecoratedSurface.empty S}
    {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0)) :
    ∃ a : k, ∀ (N : DecoratedCobordism S DecoratedSurface.empty)
      (V' W' : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty),
      V'.IsAdmissible → W'.IsAdmissible → V.IsGluing N V' → W.IsGluing N W' →
        Z W' = a * Z V' := by
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨s, hs⟩ := exists_weight_gluing_shift V W h.surgery
  refine ⟨c * δ ^ s, fun N V' W' hV' hW' hgV hgW => ?_⟩
  obtain ⟨j₁, j₂, σ', ψ', graph', rest', hg, h'⟩ := h.exists_glue_right hgV hgW
  obtain ⟨Z₀, iZ, e, θ, hθ, n, A, he, hei, heθ, hA, hval, hformula⟩ :=
    h'.exists_value_eq hmul hconn
      ((hleft_comp hg.injective_left (fun _ => rfl) fun _ _ => rfl).1 hleft) hV' hW'
  rw [hformula, hs hgV hgW hg e he hei θ hθ heθ A hA hval]
  ring_nf

/-- **The trade beside every surface.**  After every filling of `S ⊗ B` the surgered cobordism
has the values of a multiple of the cobordism with the coupon. -/
theorem exists_value_whiskerRight_eq {L : CobordismLaws C}
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
      Z X = Z X')
    {V W : DecoratedCobordism S T} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    (hleft : ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0)) (hV : V.IsAdmissible) (hW : W.IsAdmissible)
    (B : Cob L) (x : 𝟙_ (Cob L) ⟶ (⟨S⟩ : Cob L) ⊗ B) :
    ∃ a : k, ∀ y : (⟨T⟩ : Cob L) ⊗ B ⟶ 𝟙_ (Cob L),
      value hcongr (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) W hW ▷ B) ≫ y) =
        a * value hcongr (x ≫ (Cob.homMk (S := ⟨S⟩) (T := ⟨T⟩) V hV ▷ B) ≫ y) := by
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk x
  let I := Cob.cylinder L (SurfaceIso.refl B.surface)
  let V₁ := Cob.union L ⟨V, hV⟩ I
  let W₁ := Cob.union L ⟨W, hW⟩ I
  obtain ⟨j, σ₁, ψ₁, graph₁, rest₁, hj, h₁⟩ := h.exists_union
    (Cob.isDisjointUnion_union ⟨V, hV⟩ I) (Cob.isDisjointUnion_union ⟨W, hW⟩ I)
  let V₂ := Cob.glue ⟨M, hM⟩ V₁
  let W₂ := Cob.glue ⟨M, hM⟩ W₁
  obtain ⟨j₂, σ₂, ψ₂, graph₂, rest₂, hj₂, h₂⟩ := h₁.exists_glue_left
    (Cob.isGluing_glue ⟨M, hM⟩ V₁) (Cob.isGluing_glue ⟨M, hM⟩ W₁)
  obtain ⟨a, ha⟩ := h₂.exists_factor_of_filling hmul hconn
    ((hleft_comp (hj₂.comp hj) (fun _ => rfl) fun _ _ => rfl).1 hleft)
  refine ⟨a, fun y => ?_⟩
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk y
  rw [← Category.assoc, ← Category.assoc]
  exact ha N _ _ (Cob.glue V₂ ⟨N, hN⟩).2 (Cob.glue W₂ ⟨N, hN⟩).2 (Cob.isGluing_glue V₂ ⟨N, hN⟩)
    (Cob.isGluing_glue W₂ ⟨N, hN⟩)

end IsSurgeryTrade

end DGGPR.Spanning

end
