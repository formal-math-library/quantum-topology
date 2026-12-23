/-
The weighted signatures of the cover over one copy of a manifold with boundary.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.CassonGordon.Twisted.CollarPush
import Canon.Lemmas.CassonGordon.Twisted.CoverPiece
import Canon.Lemmas.CassonGordon.Twisted.CoverPullback
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.CassonGordon.Uniqueness.RelativeSignature
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.SignatureComponents

/-!
# The weighted signatures of the cover over one copy

In a closed oriented 4-manifold let a compact manifold `W` with boundary be embedded, openly on
its interior, keeping the orientation.  In a finite cover of the closed manifold which over `W`
is, up to a coboundary, the cover of a given cocycle, the two weights of a character measure on
the piece over the interior of `W` its signature and that of its twisted intersection matrix.

## Main results

* `Knot.CassonGordon.signatureOn_copy`.
-/

open scoped Manifold ContDiff unitInterval ComplexConjugate
open Set Function Topology QuadraticMap AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature (hermitianSignature)

variable {W N X Y : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {r : ℕ}

/-- **The weighted signatures over one copy.** -/
theorem signatureOn_copy {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    {G : Type} [AddCommGroup G] [Fintype G] [MulAction (Multiplicative G) Y]
    [ContinuousConstSMul (Multiplicative G) Y] {aX : singularCochain X G 1} {q : C(Y, X)}
    {b : Y → G} (hp : IsCocycleCover aX q b) (hc : IsCoveringMap q)
    (hqt : ∀ (g : Multiplicative G) (y : Y), q (g • y) = q y)
    (hbt : ∀ (g : Multiplicative G) (y : Y), b (g • y) = Multiplicative.toAdd g + b y)
    {kc : C(W, X)} (hk : IsEmbedding kc)
    (hopen : IsOpen (kc '' ((𝓡∂ 4).boundary W)ᶜ)) {a₁ : singularCochain W G 1} (κ : W → G)
    (ha : ∀ e, aX (singularSimplexMap 1 kc e) = a₁ e +
      (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0))))
    {OX : singularChain X 4 → X → Prop} (hOX : IsOrientation OX)
    (hloc : ∀ w ∉ (𝓡∂ 4).boundary W, OX (singularChainPush 4 kc z) (kc w))
    (χc : Multiplicative G →* Circle) {χ : AddChar G ℂ}
    (hχc : ∀ g, (χc g : ℂ) = χ (Multiplicative.toAdd g)) {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    (φ : Fin k → singularCochain W ℂ 2)
    (hφ : ∀ i, φ i ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2)
    (hspan : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2,
      ∃ c : Fin k → ℂ, ψ - ∑ i, c i • φ i ∈
        relativeTwistedCoboundaries (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 1)
    (hAφ : ∀ c : Fin k → ℂ, twistedCupValue (charMultiplier χ a₁) z (∑ i, c i • φ i)
      (∑ i, c i • φ i) = ∑ i, ∑ j, c i * A i j * conj (c j))
    {q₀ q₁ : MonoidAlgebra ℚ (Multiplicative G)} (he₀ : q₀.mapDomain (·⁻¹) = q₀)
    (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₀ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₀))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 0))
    (hq₁ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 1)) :
    let U := q ⁻¹' (kc '' ((𝓡∂ 4).boundary W)ᶜ)
    let B := Oriented.selfPairing (hOX.pullback hc.isLocalHomeomorph) (k := 2) rfl
    let ρ := cohomologyRep (Multiplicative G) Y 2
    (B.weighted ρ q₀).signatureOn (classesIn U 2) = B.signatureOn (classesIn U 2) - 2 * sW ∧
      (B.weighted ρ q₁).signatureOn (classesIn U 2) =
        B.signatureOn (classesIn U 2) - 4 * hermitianSignature A := by
  classical
  intro U B ρ
  set S := (𝓡∂ 4).boundary W with hSdef
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hS : IsClosed S := (𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero
  obtain ⟨D, hSD, H, -, hD, h0, h1, hfix, -, -⟩ := exists_boundary_deformation (m := 3) W
  -- the boundary and the copy
  have hb : Continuous fun x : Fin r × N => g x.1 x.2 :=
    (continuous_prod_of_discrete_left (f := fun q : Fin r × N => g q.1 q.2)).2 fun j =>
      (g j).continuous
  let eS : (Fin r × N) ≃ₜ S :=
    ((hb.isClosedEmbedding hginj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hgr)
  have hsnd : IsLocalHomeomorph (Prod.snd : Fin r × N → N) :=
    isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => by
      have hU : IsOpen (Prod.fst ⁻¹' {x.1} : Set (Fin r × N)) :=
        (isOpen_discrete _).preimage continuous_fst
      refine ⟨Prod.fst ⁻¹' {x.1}, hU.mem_nhds (by simp), .of_continuous_injective_isOpenMap
        (continuous_snd.comp continuous_subtype_val) (fun a b h => ?_)
        (isOpenMap_snd.restrict hU)⟩
      have h₁ : a.1.1 = x.1 := a.2
      have h₂ : b.1.1 = x.1 := b.2
      exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) h)
  have hN : IsLocalHomeomorph (Prod.snd ∘ eS.symm : S → N) :=
    hsnd.comp eS.symm.isLocalHomeomorph
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨nW, hfW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W
  obtain ⟨nS₀, hfS₀⟩ :=
    letI := hN.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) S
  obtain ⟨L, hfg, hL, hgen⟩ := exists_fg_relativeCycles (m := 1) hfW hfS₀
  have := finiteDimensional_relativeCohomology_real hfg hL hgen
  -- the form of the fundamental chain has the signature
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2)
    (X := W) (S := S) hz.2.1
  have hQs : (sigPos Q : ℤ) - sigNeg Q = sW := by
    obtain ⟨z₁, Q₁, hz₁, hQ₁, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hsW
    refine Oriented.sigPos_sub_sigNeg_eq_of_forall_orientation hOX hfW hfS₀ hS hD hSD H h0 h1
      (fun x hx => hfix 1 x hx) kc hk.injective hopen hz.2.1 hz₁.2.1 ?_ ?_ hQ hQ₁
    · rintro _ ⟨w, hw, rfl⟩
      exact hloc w hw
    · rintro _ ⟨w, hw, rfl⟩
      have hint : (𝓡∂ 4).IsInteriorPoint w :=
        (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
      have h := (Manifold.IsLocalCycleAt.homologousRel hz.1 hint (hz.2.2 w hint)
        (hz₁.2.2 w hint)).singularChainPush_compl (f := kc) hk.injective
      rw [image_singleton] at h
      exact hOX.of_homologousRel (hloc w hw) h
  -- the cover over the copy
  set E : Set Y := q ⁻¹' range kc
  have hE : IsClosed E := (isCompact_range kc.continuous).isClosed.preimage q.continuous
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE.isCompact
  let aE : MulAction (Multiplicative G) E :=
    { smul := fun γ e => ⟨γ • (e : Y), by
        show q (γ • (e : Y)) ∈ range kc
        rw [hqt]
        exact e.2⟩
      one_smul := fun e => Subtype.ext (one_smul _ (e : Y))
      mul_smul := fun γ δ e => Subtype.ext (mul_smul γ δ (e : Y)) }
  have : ContinuousConstSMul (Multiplicative G) E :=
    ⟨fun γ => ((continuous_const_smul γ).comp continuous_subtype_val).subtype_mk _⟩
  set p : C(E, W) := pullbackProj q hk
  have hcp : IsCoveringMap p := isCoveringMap_pullbackProj hc hk
  have hpt : ∀ (γ : Multiplicative G) (e : E), p (γ • e) = p e := fun γ e =>
    hk.injective
      (((apply_pullbackProj q hk _).trans (hqt γ e)).trans (apply_pullbackProj q hk e).symm)
  have hκ : ∀ e, a₁ e = aX (singularSimplexMap 1 kc e) +
      ((-κ) (toMap e (stdSimplex.vertex 1)) - (-κ) (toMap e (stdSimplex.vertex 0))) := fun e => by
    rw [ha, Pi.neg_apply, Pi.neg_apply]
    abel
  have hpE := (hp.comap hk).shift (a' := a₁) (-κ) hκ
  obtain ⟨nE, hfE⟩ :=
    letI := hcp.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanHalfSpace 4)
    exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) E
  have : CompactSpace ↥(p ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hS.preimage p.continuous).isCompact
  obtain ⟨nS, hfS⟩ :=
    letI := (hN.comp (hcp.restrictPreimage S).isLocalHomeomorph).pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) ↥(p ⁻¹' S)
  let j : C(E, Y) := subsetInclusion E
  have himg : j '' (p ⁻¹' S)ᶜ = U := by
    ext y
    refine ⟨?_, fun ⟨w, hw, hwy⟩ => ?_⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨p e, he, apply_pullbackProj q hk e⟩
    · refine ⟨⟨y, w, hwy⟩, fun h => hw ?_, rfl⟩
      have hpw : p ⟨y, w, hwy⟩ = w :=
        hk.injective ((apply_pullbackProj q hk _).trans hwy.symm)
      exact hpw ▸ h
  have hzO : ∀ x ∈ j '' (p ⁻¹' S)ᶜ,
      pullbackOrientation q OX (singularChainPush 4 j (hpE.liftChain 4 z)) x := by
    rw [himg]
    rintro x ⟨w, hw, hwx⟩
    have hfc : IsOrientedFundamentalChain OX {kc w} (singularChainPush 4 kc z) := by
      refine ⟨?_, fun y hy => (mem_singleton_iff.1 hy) ▸ hloc w hw⟩
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 3 kc
        (T := {kc w}ᶜ) (fun s hs h => hw (hk.injective h ▸ hs)) hz.2.1
    have h := (hp.isOrientedFundamentalChain_liftChain hc hOX hfc).2 x hwx.symm
    rw [hp.liftChain_comap hk, ← (hp.comap hk).liftChain_shift (-κ) hκ] at h
    exact h
  have hm := hpE.signatureOn_piece hcp hpt
    (fun γ e => by
      show b (γ • (e : Y)) + _ = _ + (b (e : Y) + _)
      rw [hbt, hpt, add_assoc])
    χc hχc hχ hS hD hSD H h0 h1 hfix hfE hfS hz.2.1 hQ hA φ hφ hspan hAφ
    (hOX.pullback hc.isLocalHomeomorph) j Subtype.val_injective (fun _ _ => rfl)
    (by rw [himg]; exact hopen.preimage q.continuous) hzO he₀ he₁ hq₀ hq₁
  rw [himg, hQs] at hm
  exact hm

end Knot.CassonGordon
