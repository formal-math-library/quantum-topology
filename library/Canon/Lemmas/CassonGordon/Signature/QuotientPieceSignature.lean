/-
The signature of a compact piece of the quotient of a free open piece of a closed 4-manifold.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.CassonGordon.Signature.ReflectionWeight
import Canon.Lemmas.CassonGordon.Twisted.CollarPush
import Canon.Lemmas.CassonGordon.Twisted.CoverPullback
import Canon.Lemmas.CassonGordon.Twisted.InvariantPart
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.SignatureComponents

/-!
# The signature of a piece of a free quotient

A finite abelian group acts on a closed oriented 4-manifold, freely on an open invariant piece
with quotient `B`, and a compact manifold `W` is embedded in `B`, openly on its interior, keeping
the orientation.  Twice the signature of `W` is the signature of the classes supported upstairs
over its interior minus that weighted by the reflection in the invariant classes.

## Main results

* `CassonGordon.exists_isSignature_of_quotientPiece`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology QuadraticMap AlgebraicTopology SingularSimplex Knot.CassonGordon

noncomputable section

namespace CassonGordon

variable {W N X Y B : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace B] [T2Space B]

/-- **The signature of a piece of a free quotient.** -/
theorem exists_isSignature_of_quotientPiece {G : Type} [AddCommGroup G] [Fintype G]
    [Fintype (⊤ : Subgroup (Multiplicative G))] [MulAction (Multiplicative G) X]
    [ContinuousConstSMul (Multiplicative G) X] [MulAction (Multiplicative G) Y]
    [ContinuousConstSMul (Multiplicative G) Y] {ι : C(Y, X)} (hι : IsOpenEmbedding ι)
    (hιeq : ∀ (g : Multiplicative G) (y : Y), ι (g • y) = g • ι y)
    {π : C(Y, B)} (hπ : IsQuotientCoveringMap π (Multiplicative G))
    {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    {OB : singularChain B 4 → B → Prop} (hOB : IsOrientation OB)
    (hor : MapsOrientation ι (pullbackOrientation π OB) O)
    {r : ℕ} {g : Fin r → C(N, W)} (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) {κ : C(W, B)} (hκ : IsEmbedding κ)
    (hopen : IsOpen (κ '' ((𝓡∂ 4).boundary W)ᶜ))
    (hloc : ∀ w ∉ (𝓡∂ 4).boundary W, OB (singularChainPush 4 κ z) (κ w)) :
    ∃ s : ℤ, Manifold.IsSignature 1 oW s ∧ 2 * s =
      (Oriented.selfPairing hO (k := 2) rfl).signatureOn
          (classesIn (ι '' (π ⁻¹' (κ '' ((𝓡∂ 4).boundary W)ᶜ))) 2) -
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep (Multiplicative G) X 2)
            (MonoidAlgebra.subgroupReflection (⊤ : Subgroup (Multiplicative G)))).signatureOn
          (classesIn (ι '' (π ⁻¹' (κ '' ((𝓡∂ 4).boundary W)ᶜ))) 2) := by
  classical
  set S := (𝓡∂ 4).boundary W
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hS : IsClosed S := (𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero
  obtain ⟨D, hSD, H, -, hD, h0, h1, hfix, -, -⟩ := exists_boundary_deformation (m := 3) W
  -- the boundary is made of copies
  have hb : Continuous fun x : Fin r × N => g x.1 x.2 :=
    (continuous_prod_of_discrete_left (f := fun q : Fin r × N => g q.1 q.2)).2 fun j =>
      (g j).continuous
  let eS : (Fin r × N) ≃ₜ S :=
    ((hb.isClosedEmbedding hginj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hgr)
  have hN : IsLocalHomeomorph (Prod.snd ∘ eS.symm : S → N) :=
    isLocalHomeomorph_snd_of_discreteTopology.comp eS.symm.isLocalHomeomorph
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  -- the cover over the piece
  have : LocallyCompactSpace Y := hι.locallyCompactSpace
  have hc := hπ.isCoveringMap
  obtain ⟨a₀, b₀, hab, hbeq⟩ := exists_isCocycleCover_quotient hπ
  let a : singularCochain B G 1 := fun e => (Additive.toMul (a₀ e)).toAdd
  let b : Y → G := fun y => (Additive.toMul (b₀ y)).toAdd
  have hp : IsCocycleCover a π b := hab
  set E : Set Y := π ⁻¹' range κ
  have : CompactSpace E := isCompact_iff_compactSpace.1
    (isCompact_preimage_quotient hπ (isCompact_range κ.continuous))
  have hπt : ∀ (γ : Multiplicative G) (y : Y), π (γ • y) = π y := fun γ y =>
    hπ.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩
  let aE : MulAction (Multiplicative G) E :=
    { smul := fun γ e => ⟨γ • (e : Y), by
        show π (γ • (e : Y)) ∈ range κ
        rw [hπt]
        exact e.2⟩
      one_smul := fun e => Subtype.ext (one_smul _ (e : Y))
      mul_smul := fun γ δ e => Subtype.ext (mul_smul γ δ (e : Y)) }
  have : ContinuousConstSMul (Multiplicative G) E :=
    ⟨fun γ => ((continuous_const_smul γ).comp continuous_subtype_val).subtype_mk _⟩
  set p : C(E, W) := pullbackProj π hκ
  have hcp : IsCoveringMap p := isCoveringMap_pullbackProj hc hκ
  have hpt : ∀ (γ : Multiplicative G) (e : E), p (γ • e) = p e := fun γ e => hκ.injective
    (((apply_pullbackProj π hκ _).trans (hπt γ e)).trans (apply_pullbackProj π hκ e).symm)
  have hpE := hp.comap hκ
  have hbt : ∀ (γ : Multiplicative G) (e : E),
      b ((γ • e : E) : Y) = Multiplicative.toAdd γ + b e := fun γ e => hbeq γ e
  -- homology of finite type upstairs
  obtain ⟨nE, hfE⟩ :=
    letI := hcp.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanHalfSpace 4)
    exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) E
  have : CompactSpace ↥(p ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hS.preimage p.continuous).isCompact
  obtain ⟨nS, hfS⟩ :=
    letI := (hN.comp (hcp.restrictPreimage S).isLocalHomeomorph).pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) ↥(p ⁻¹' S)
  obtain ⟨L, hfg, hL, hgen⟩ := exists_fg_relativeCycles (m := 1) hfE hfS
  have := finiteDimensional_relativeCohomology_real hfg hL hgen
  obtain ⟨nW, hfW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W
  obtain ⟨nS₀, hfS₀⟩ :=
    letI := hN.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) S
  obtain ⟨L₀, hfg₀, hL₀, hgen₀⟩ := exists_fg_relativeCycles (m := 1) hfW hfS₀
  have := finiteDimensional_relativeCohomology_real hfg₀ hL₀ hgen₀
  obtain ⟨K, hK0, hK1, hK1S⟩ := exists_lift_deformation hcp H h0 h1 hfix
  -- the embedding into the closed manifold
  let j : C(E, X) := ι.comp (subsetInclusion E)
  have hj : Injective j := hι.injective.comp Subtype.val_injective
  have hjeq : ∀ (γ : Multiplicative G) (e : E), j (γ • e) = γ • j e := fun γ e => hιeq γ e
  have himg : j '' (p ⁻¹' S)ᶜ = ι '' (π ⁻¹' (κ '' Sᶜ)) := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, ⟨p e, he, apply_pullbackProj π hκ e⟩, rfl⟩
    · rintro ⟨y, ⟨w, hw, hwy⟩, rfl⟩
      refine ⟨⟨y, w, hwy⟩, fun h => hw ?_, rfl⟩
      have hpw : p ⟨y, w, hwy⟩ = w :=
        hκ.injective ((apply_pullbackProj π hκ _).trans hwy.symm)
      exact hpw ▸ h
  set zE := hpE.liftChain 4 z
  have hzE : singularChainBoundary E 4 zE ∈ singularChainsIn E (p ⁻¹' S) 3 := by
    rw [hpE.singularChainBoundary_liftChain]
    exact hpE.liftChain_mem_singularChainsIn hz.2.1
  have hzO : ∀ x ∈ j '' (p ⁻¹' S)ᶜ, O (singularChainPush 4 j zE) x := by
    rw [himg]
    rintro _ ⟨y, ⟨w, hw, hwy⟩, rfl⟩
    have hfc : IsOrientedFundamentalChain OB {κ w} (singularChainPush 4 κ z) := by
      refine ⟨?_, fun v hv => (mem_singleton_iff.1 hv) ▸ hloc w hw⟩
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 3 κ
        (T := {κ w}ᶜ) (fun s hs h => hw (hκ.injective h ▸ hs)) hz.2.1
    have h := (hp.isOrientedFundamentalChain_liftChain hc hOB hfc).2 y hwy.symm
    rw [hp.liftChain_comap hκ] at h
    have h' := hor _ _ h
    rwa [← singularChainPush_comp] at h'
  -- the forms
  obtain ⟨QE, hQE⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2) hzE
  set P : LinearMap.BilinForm ℝ _ := QuadraticMap.associated (R := ℝ) QE
  have hP : LinearMap.BilinForm.IsSymm P :=
    ⟨fun x y => (QuadraticForm.associated_isSymm ℝ QE).eq x y⟩
  have hPv : ∀ φ : relativeCocycles ℝ E ℝ (p ⁻¹' S) 2,
      P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) zE := fun φ => by
    show QuadraticMap.associated (R := ℝ) QE _ _ = _
    rw [QuadraticMap.associated_eq_self_apply, hQE]
    rfl
  have hinv : ∀ γ : Multiplicative G, MapsTo (γ • ·) (p ⁻¹' S) (p ⁻¹' S) := fun γ e he => by
    show p (γ • e) ∈ S
    rwa [hpt]
  have hzinv : ∀ γ : Multiplicative G,
      singularChainPush 4 ((Homeomorph.smul γ : E ≃ₜ E) : C(E, E)) zE = zE := fun γ =>
    hpE.push_liftChain hpt hbt γ z
  have hopen' : IsOpen (j '' (p ⁻¹' S)ᶜ) := by
    rw [himg]
    exact hι.isOpenMap _ (hopen.preimage π.continuous)
  have hbridge := fun {q : MonoidAlgebra ℚ (Multiplicative G)} (hq : q.mapDomain (·⁻¹) = q) =>
    Oriented.signatureOn_weighted_classesIn_eq_relative (X := E) (m := 1) hO (by norm_num) rfl
      even_two hfg hL hgen (hS.preimage p.continuous) hinv (hD.preimage p.continuous)
      (preimage_mono hSD) K hK0 hK1 hK1S j hj hjeq hopen' hzE hzinv hzO hP hPv hq
  have e1 := hbridge (q := 1) (by simp [MonoidAlgebra.one_def])
  have e2 := hbridge (MonoidAlgebra.mapDomain_inv_subgroupReflection ⊤)
  rw [LinearMap.BilinForm.weighted_one, map_one, map_one, himg] at e1
  rw [LinearMap.BilinForm.signatureOn_compl₂_subgroupReflection 1 hP
    (apply_relativeRep hinv hzinv hP hPv), himg] at e2
  -- the form of the base
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2)
    (X := W) (S := S) hz.2.1
  set PW : LinearMap.BilinForm ℝ _ := QuadraticMap.associated (R := ℝ) Q
  have hz0 := hpE.signatureOn_invariantPart hpt hbt 1 hinv hPv (B := PW) fun φ => by
    show QuadraticMap.associated (R := ℝ) Q _ _ = _
    rw [QuadraticMap.associated_eq_self_apply, hQ]
    rfl
  have hPWsig : PW.signatureOn ⊤ = (sigPos Q : ℤ) - sigNeg Q := by
    have hcomp : PW.toQuadraticMap.restrict ⊤ =
        Q.comp (Submodule.topEquiv : _ ≃ₗ[ℝ] _).toLinearMap :=
      QuadraticMap.ext fun x => QuadraticMap.associated_eq_self_apply ℝ Q x.1
    have hs : Function.Surjective (Submodule.topEquiv :
        (⊤ : Submodule ℝ (relativeCohomology ℝ W ℝ S 2)) ≃ₗ[ℝ] _).toLinearMap :=
      Submodule.topEquiv.surjective
    rw [LinearMap.BilinForm.signatureOn,
      QuadraticForm.sigPos_eq_of_comp_eq (q₁ := PW.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x),
      QuadraticForm.sigNeg_eq_of_comp_eq (q₁ := PW.toQuadraticMap.restrict ⊤)
        (q₂ := Q) (p₁ := LinearMap.id) Function.surjective_id hs
        (QuadraticMap.ext fun x => DFunLike.congr_fun hcomp x)]
  refine ⟨_, Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, rfl⟩, ?_⟩
  rw [e1, e2, hz0, hPWsig]
  have hid : P.compl₂ (1 : Module.End ℝ _) = P := LinearMap.ext₂ fun _ _ => rfl
  rw [hid]
  ring

end CassonGordon

end
