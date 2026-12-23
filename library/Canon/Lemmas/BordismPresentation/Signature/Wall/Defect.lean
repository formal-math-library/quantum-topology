/-
The defect of the signature along a piece gluing.
-/
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.BordismPresentation.Signature.Wall.Middle
import Canon.Lemmas.BordismPresentation.Signature.Wall.SeamCycle

/-!
# The signature defect of a piece gluing

Let bounding 4-manifolds `W` and `Y` be glued along a piece `F` of their boundaries to `Z`.  The
signature of `Z` is the sum of those of `W` and `Y` minus the Maslov index, for the cup product on
the oriented edge `∂F`, of the images in `H¹(∂F)` of the outside of the piece in the boundary of
`W`, of that in the boundary of `Y` and of the piece.

## Main results

* `BordismB.IsPieceGluing.sigPos_sub_sigNeg_exactClasses_eq`.
* `BordismB.IsPieceGluing.exists_signature_eq_sub_maslovIndexB`: the defect formula.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.IsPieceGluing

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}
  {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}

/-- **The classes exact on both thickened halves contribute minus the Maslov index** of the
images in the cohomology of the edge of the two outsides of the piece and of the piece. -/
theorem sigPos_sub_sigNeg_exactClasses_eq
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hedge' : MapsTo e' (J.boundary F) (closure (range e')ᶜ))
    [FiniteDimensional ℝ (singularCohomologyB ℝ ↥(J.boundary F) ℝ 1)]
    (η : C(↥(J.boundary F), Z.carrier))
    (hη₀ : ∀ y : ↥(J.boundary F), η y = j (W.collar (Manifold.halfLineMk 0, e y)))
    {z a b : singularChain Z.carrier (1 + 1 + (1 + 1))}
    {s c : singularChain Z.carrier (1 + 1 + (1 + 1) - 1)}
    (hz : singularChainBoundary Z.carrier (1 + 1 + (1 + 1)) z ∈
      singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier) (1 + 1 + (1 + 1) - 1))
    (hab : z = a + b) (ha : a ∈ singularChainsIn Z.carrier A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn Z.carrier B (1 + 1 + (1 + 1)))
    (hs : s ∈ singularChainsIn Z.carrier
      (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) (1 + 1 + (1 + 1) - 1))
    (hc : c ∈ singularChainsIn Z.carrier (A ∩ B) (1 + 1 + (1 + 1) - 1))
    (hsc : singularChainBoundary Z.carrier (1 + 1 + (1 + 1)) a = s + c)
    {σ : singularChain ↥(J.boundary F) (1 + 1)}
    (hσ0 : singularChainBoundary ↥(J.boundary F) (1 + 1) σ = 0)
    (hσ : ∀ Φ : singularCochain Z.carrier ℝ (1 + 1),
      IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ (1 + 1) Φ)
          (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) →
        Finsupp.linearCombination ℤ Φ
            (singularChainBoundary Z.carrier (1 + 1 + (1 + 1) - 1) c) =
          Finsupp.linearCombination ℤ Φ (singularChainPush (1 + 1) η σ)) :
    let LW := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge.restrict, he.1.continuous.restrict hedge⟩ :
        C(↥(J.boundary F), ↥(closure (range e)ᶜ))))
    let LY := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩ :
        C(↥(J.boundary F), ↥(closure (range e')ᶜ))))
    let LF := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      ((ContinuousMap.id F).restrict (J.boundary F)))
    (∀ L, L = LW ∨ L = LY ∨ L = LF → ∀ u ∈ L, ∀ v ∈ L, cupOn hσ0 u v = 0) ∧
      (sigPos ((cupForm hz).toQuadraticMap.restrict
          (exactClasses (((𝓡∂ 1).prod I).boundary Z.carrier) A 1 ⊓
            exactClasses (((𝓡∂ 1).prod I).boundary Z.carrier) B 1)) : ℤ) -
        sigNeg ((cupForm hz).toQuadraticMap.restrict
          (exactClasses (((𝓡∂ 1).prod I).boundary Z.carrier) A 1 ⊓
            exactClasses (((𝓡∂ 1).prod I).boundary Z.carrier) B 1)) =
      -(cupOn hσ0).maslovIndexB LW LY LF := by
  intro LW LY LF
  have : FiniteDimensional ℝ
      (relativeCohomology ℝ Z.carrier ℝ (((𝓡∂ 1).prod I).boundary Z.carrier) (1 + 1)) :=
    Z.finiteDimensional_relativeCohomology_boundary 1
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => (hj.2.2.1.1.ge (mem_univ y)).imp
    (fun hy => hA.subset hy) (fun hy => hB.subset hy)
  have hcA := hj.isCarriedBy_outside he hA hedge η hη₀
  have hcB := hj.symm.isCarriedBy_outside he' hB hedge' η
    fun y => (hη₀ y).trans (hj.apply_collar_zero_eq y)
  have hcF := hj.isCarriedBy_seam he hA hB η hη₀
  exact ⟨fun L hL => cupOn_eq_zero_of_mem_range hz hs hc hsc hab hb hcA hcB hcF hσ0 hσ hL,
    sigPos_sub_sigNeg_exactClasses_eq_neg_maslovIndexB hz hs hc hsc hA.isOpen hB.isOpen hAB hab
      ha hb hcA hcB hcF (fun d hd hd0 => hj.exists_cycle_edge he hA hB η hη₀ hd hd0) hσ0 hσ⟩

/-- **The signature defect of a piece gluing.**  The boundary of the piece, oriented as a part of
the boundary of the first half, carries a cycle `σ` for which the three images are isotropic for
the cup product and the signatures satisfy `σ(Z) = σ(W) + σ(Y) - μ`, with `μ` their Maslov
index. -/
theorem exists_signature_eq_sub_maslovIndexB [FiniteDimensional ℝ E'] [IsManifold J 1 F]
    (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 3)
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e) (he' : IsRetractiblePiece J I e')
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (hedge' : MapsTo e' (J.boundary F) (closure (range e')ᶜ))
    (oF : Manifold.Orientation J F)
    (hoF : ∀ y, J.IsInteriorPoint y → MDifferentiableAt J I e y ∧ oF.PreservesAt o e y)
    [FiniteDimensional ℝ (singularCohomologyB ℝ ↥(J.boundary F) ℝ 1)] :
    let LW := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge.restrict, he.1.continuous.restrict hedge⟩ :
        C(↥(J.boundary F), ↥(closure (range e)ᶜ))))
    let LY := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge'.restrict, he'.1.continuous.restrict hedge'⟩ :
        C(↥(J.boundary F), ↥(closure (range e')ᶜ))))
    let LF := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      ((ContinuousMap.id F).restrict (J.boundary F)))
    ∃ (zF : singularChain F (1 + 1 + 1)) (σ : singularChain ↥(J.boundary F) (1 + 1))
      (C : LinearMap.BilinForm ℝ (singularCohomologyB ℝ ↥(J.boundary F) ℝ 1)),
      Manifold.IsFundamentalCycle oF zF ∧
      singularChainPush (1 + 1) ((ContinuousMap.id F).restrict (J.boundary F)) σ =
        singularChainBoundary F (1 + 1 + 1) zF ∧
      (∀ φ ψ : singularCocyclesB ℝ ↥(J.boundary F) ℝ 1,
        C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) σ) ∧
      (∀ L, L = LW ∨ L = LY ∨ L = LF → ∀ u ∈ L, ∀ v ∈ L, C u v = 0) ∧
      ∀ {s t u : ℤ}, Manifold.IsSignature 1 W.orientation s →
        Manifold.IsSignature 1 Y.orientation t → Manifold.IsSignature 1 Z.orientation u →
          u = s + t - C.maslovIndexB LW LY LF := by
  intro LW LY LF
  obtain ⟨A, h, hA, hAsub⟩ := hj.exists_isThickening he'
  obtain ⟨B, h', hB, hBsub⟩ := hj.symm.exists_isThickening he
  obtain ⟨U, -, hU⟩ := hj.exists_isHalf hA hBsub
  obtain ⟨U', -, hU'⟩ := hj.symm.exists_isHalf hB hAsub
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => (hj.2.2.1.1.ge (mem_univ y)).imp
    (fun hy => hA.subset hy) (fun hy => hB.subset hy)
  have hz₀ := Z.exists_isFundamentalCycle
  rw [hE] at hz₀
  obtain ⟨z, a, b, hz, hab, ha, hb, hsig⟩ :=
    hU.exists_isSignature_add_exactClasses hU' hA.isOpen hB.isOpen hAB hz₀
  obtain ⟨s₀, hs₀, c, hc, hsc, -, hcT⟩ := exists_split_boundary hz.2.1 hab ha hb
  let θ : C(F, Z.carrier) :=
    ⟨fun y => j (W.collar (Manifold.halfLineMk 0, e y)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk he.1.continuous))⟩
  obtain ⟨zF, hzF, hval⟩ := hj.exists_isFundamentalCycle_seam (m := 1 + 1) hE hE' he oF hoF hA hB
    hBsub θ (fun _ => rfl) hz hab ha hb hs₀ hc hsc hcT
  let ι := (ContinuousMap.id F).restrict (J.boundary F)
  obtain ⟨σ, hσ⟩ := (hzF.2.1 : singularChainBoundary F (1 + 1 + 1) zF ∈
    singularChainsIn F (J.boundary F) (1 + 1))
  change singularChainPush (1 + 1) ι σ = _ at hσ
  have hσ0 : singularChainBoundary ↥(J.boundary F) (1 + 1) σ = 0 := by
    refine singularChainPush_injective _ (f := ι) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hσ, map_zero]
    exact singularChainBoundary_pred_singularChainBoundary (1 + 1 + 1) zF
  obtain ⟨hiso, hindex⟩ := hj.sigPos_sub_sigNeg_exactClasses_eq he he' hA hB hedge hedge'
    (θ.comp ι) (fun _ => rfl) hz.2.1 hab ha hb hs₀ hc hsc hσ0 fun Φ hΦ => by
      rw [singularChainPush_comp, hσ]
      exact hval Φ hΦ
  refine ⟨zF, σ, cupOn hσ0, hzF, hσ, cupOn_mk hσ0, hiso, fun hs ht hu => ?_⟩
  rw [Z.isSignature_unique hu (hsig hs ht), hindex]
  exact (sub_eq_add_neg _ _).symm

end BordismB.IsPieceGluing
