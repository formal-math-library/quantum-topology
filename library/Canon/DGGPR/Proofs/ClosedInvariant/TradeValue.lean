/-
The values of the two closed cobordisms of a surgery trade.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeClosed
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.LinkingRelation
import Canon.Other.Proofs.Manifold.IntegralForm

/-!
# The values of a surgery trade between closed cobordisms

Suppose that some presentation of the first manifold of a trade reads the traded graph off the
core so that with the core red it has the value of the first cobordism.  Then the value of the
second is `D⁻¹` times a power of `D / dm`, at the weights and the change of signature, times that
of the first.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.eq_mul_of_reading`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

universe v

namespace DGGPR.Spanning

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {R : FreeMonoidalCategory (C × Bool)} {f₀ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
  {V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
  {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {graph rest : BordismFigure C V.toBordismB.carrier}

/-- **The value of a trade from one reading.**  If some presentation of the first manifold reads
every drawing of the traded graph so that with the core red it has the value of `V`, then the
value of `W` is `D⁻¹ δ ^ (n_W - n_V - Δσ)` times that of `V`, for `δ = D / dm`. -/
theorem IsInvariantExtension.eq_mul_of_reading (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (h : IsSurgeryTrade R f₀ G V W τ σ ψ χ U graph rest) (hW : W.IsAdmissible)
    [ConnectedSpace V.toBordismB.carrier]
    (M : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV)
    (hread : letI := toOtherRibbonCategory θ hθ
      ∀ (P : InManifold.Drawing C M.orientation) (RP : P.diagram.Realisation),
      Disjoint (P.chart '' P.diagram.support) (⋃ j, coreCircle (fV ∘ τ j)) →
      RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ P.chart) P.diagram.figure = graph →
      ∀ S : Set C, S.Finite → ∃ ρ ∉ S, ∃ (L : SpatialFramedLink)
          (t' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (p : SphereThree → M.toOther.carrier)
          (s : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier)
          (G' : Canon.Skein.RibbonLevel.ClosedGraph C),
        Disjoint L.toFramedLink.image G'.1.image ∧
        L.toLink.HasTubeFramings t' L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.toOther.orientation t' p s ∧
        EmbeddedRibbonGraph.IsCarriedBy (p ∘ toSphereThree) G'.1
          (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
            P.diagram.not_isFree_empty).1 ∧
        IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G' ∧
        (∀ j (u : ℝ), ∃ x ∉ L.toLink.image,
          p (toSphereThree x) = fV (τ j (Link.tubeCover (u, 0)))) ∧
        ∀ (K : SpatialFramedLink) (eK : Fin 1 ≃ Fin K.numComponents)
          (hK : Disjoint K.toFramedLink.image G'.1.image)
          (hL : Disjoint L.toFramedLink.image (RibbonValue.redLoops ρ G' K hK).1.image),
          (∀ j u, tangentMap (𝓡 3) (𝓡 3) (p ∘ toSphereThree)
            ⟨K.curve (eK j) u, K.framing (eK j) u⟩ =
              tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ j) ∘ Link.tubeCover)
                ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
          Z V = (D / dm) ^ V.weight *
            ((D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
              graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
                (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ G' K hK) L hL))) :
    ∃ (hθ' : IsEmbeddedTubeFamily fun j => fV ∘ τ j) (l : ℕ)
      (A : Matrix (Fin l ⊕ Fin 1) (Fin l ⊕ Fin 1) ℤ), A.IsSymm ∧
      (∀ u, hθ'.values u ∈ linkingRelation A) ∧
      Z W = D⁻¹ * (D / dm) ^ (W.weight - V.weight -
        (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁)) * Z V := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨N, fW, hfW⟩ := exists_closedModel W.toBordismB
  have hgl := h.gluing_models M N fV hV fW hfW
  have : ConnectedSpace M.toOther.carrier := fV.surjective.connectedSpace fV.continuous
  have : ConnectedSpace N.toOther.carrier := hgl.connectedSpace
  have : ConnectedSpace W.toBordismB.carrier := fW.symm.surjective.connectedSpace fW.symm.continuous
  obtain ⟨T, hT, -, -⟩ := hZ.closed W hW inferInstance
  obtain ⟨P, hoff, hfig, hgraph⟩ := h.exists_drawing M N fV hV fW hfW hT
  obtain ⟨RP⟩ := P.diagram.exists_realisation
  obtain ⟨S, hS, hval⟩ := hZ.exists_eq_surgeryValue hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht
    hW M N fW hfW hT hgl P RP hoff hfig
  obtain ⟨ρ, hρ, L, t', p, s, G', hR, hτ, hg, hc, hA, hcore, hK'⟩ := hread P RP hoff hgraph S hS
  obtain ⟨T', e, K, eK, hK, hL, hblock, hvals, hband, hY⟩ :=
    hval ρ hρ L t' p s G' hR hτ hg hc hA hcore
  have hVval := hK' K eK hK hL hband
  refine ⟨hgl.link.isEmbeddedTubeFamily, _, T'.linkingMatrix.submatrix e e,
    T'.isSymm_linkingMatrix.submatrix e, hvals, ?_⟩
  have e₁ : IntegralForm.signature (T'.linkingMatrix.submatrix e e) =
      (T'.sigmaPos : ℤ) - T'.sigmaNeg := IntegralForm.signature_submatrix_equiv e _
  have e₂ : IntegralForm.signature (T'.linkingMatrix.submatrix e e).toBlocks₁₁ =
      (L.sigmaPos : ℤ) - L.sigmaNeg := by
    rw [show (T'.linkingMatrix.submatrix e e).toBlocks₁₁ = L.linkingMatrix from
      Matrix.ext hblock]
    rfl
  have hD0 : D ≠ 0 := fun h0 => hd (by rw [← hD, h0]; simp)
  have hδ : D / dm ≠ 0 := div_ne_zero hD0 fun h0 => hd (by rw [h0, mul_zero])
  rw [hY, hVval, e₁, e₂, pow_one,
    show ∀ a b c : ℤ, a - c = a - b - c + b from fun a b c => by ring, zpow_add₀ hδ]
  ring

end DGGPR.Spanning

end
