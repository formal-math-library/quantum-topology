/-
The Kauffman bracket of space in the two parts of the library.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.FramingPushoff
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Other.Proofs.Lemmas.Knot.FramedSphereLink
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful

/-!
# The Kauffman bracket of space in the two parts of the library

A framed link of space given by curves with vector fields has, by a blackboard diagram, a bracket,
and the annuli that thicken it have a bracket by any code of their cores and their framing.  The
two brackets agree.  Hence the two skein modules of space are isomorphic by thickening.

## Main definitions and results

* `Skein.OtherBridge.bracket_eq_linkValue`: the two brackets agree.
* `Skein.OtherBridge.spaceEquivOther`: the isomorphism of the skein modules of space.
-/

open Set Function
open scoped Manifold ContDiff
open Diagram LinkPoly LinkPoly.KauffmanDescent Skein.KauffmanSphere

noncomputable section

namespace Diagram.PD

/-- The self writhe of a code is the sum over its components of their writhes. -/
theorem selfWrithe_eq_sum_linking (P : PD) (o : P.Orientation) [Fintype P.Component] :
    selfWrithe P = ∑ s, P.linking o s s := by
  classical
  simp only [linking, Finset.sum_filter]
  rw [Finset.sum_comm, selfWrithe_eq P o]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (P.overComponent c) (fun s _ hs => if_neg fun h => hs h.1.symm)
    (fun h => absurd (Finset.mem_univ _) h)]
  refine if_congr ?_ rfl rfl
  rw [overComponent, underComponent]
  cases P.oddOver c <;> simp [eq_comm]

end Diagram.PD

namespace Skein.OtherBridge

variable {R : Type*} [CommRing R]

/-- The germ of bands along a spatial framed link in the direction of its fields. -/
theorem isGermOf_toFramedLink (G : Canon.SpatialFramedLink) :
    IsGermOf G.toFramedLink (fun i p => G.curve i p.1 + p.2 • G.framing i p.1) := by
  let b : Fin G.numComponents → ℝ × ℝ → E3 := fun i p => G.curve i p.1 + p.2 • G.framing i p.1
  have hsm : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    ((G.smooth i).comp contDiff_fst).add
      (contDiff_snd.smul ((G.isFraming i).smooth.comp contDiff_fst))
  have hd : ∀ i (s : ℝ), HasFDerivAt (b i)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (G.curve i) s)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (G.framing i s)) (s, 0) := by
    intro i s
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => G.curve i p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (G.curve i) s)) (s, 0) := by
      refine (((G.smooth i).differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp
        ((s, 0) : ℝ × ℝ) hasFDerivAt_fst).congr_fderiv ?_
      ext <;> simp
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).smul
      (((G.isFraming i).smooth.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp
        ((s, 0) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ)))
    refine (h1.add h2).congr_fderiv ?_
    ext <;> simp
  have hcore : ∀ i (t : ℝ),
      tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
        G.toFramedLink.band i t := by
    intro i t
    refine (tangentMap_core_eq_iff b i t _).2 ⟨by simp [b]; rfl, ?_⟩
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (b i) (t, 0) ((0 : ℝ), (1 : ℝ)) = G.framing i t
    rw [mfderiv_eq_fderiv, (hd i t).fderiv]
    show (0 : ℝ) • deriv (G.curve i) t + (1 : ℝ) • G.framing i t = _
    simp
  refine ⟨⟨fun i => (hsm i).contMDiff, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_,
    fun i s => BoundarylessManifold.isInteriorPoint⟩, hcore⟩
  · simp only [G.periodic i s, (G.isFraming i).periodic s]
  · rw [mfderiv_eq_fderiv, (hd i s).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun (v : ℝ × ℝ) hv => ?_
    have hli := (LinearIndependent.pair_iff' (G.deriv_ne_zero i s)).2
      fun a h => (G.isFraming i).ne_smul_deriv s a h.symm
    have hv' : v.1 • deriv (G.curve i) s + v.2 • G.framing i s = 0 := hv
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hli v.1 v.2 hv'
    exact Prod.ext hx hy
  · obtain ⟨hij, k, hk⟩ := G.eq_imp i j s s' (by simpa using h)
    exact ⟨hij, k, hk⟩

/-- The class of a spatial framed link is that of the bands of any admissible width along it. -/
theorem linkClass_toFramedLink_eq_bandLink (G : Canon.SpatialFramedLink) {w : ℝ} (hw : 0 < w)
    (h : IsBandFamily 𝓘(ℝ, E3)
      ((Knot.FramedLink.ofPeriodOneFramed G (Equiv.refl _)).bandOfWidth w)) :
    linkClass G.toFramedLink = Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3)
      ((Knot.FramedLink.ofPeriodOneFramed G (Equiv.refl _)).bandLink w h) := by
  have hb := isGermOf_toFramedLink G
  have he : thinBand w (fun i p => G.curve i p.1 + p.2 • G.framing i p.1) =
      (Knot.FramedLink.ofPeriodOneFramed G (Equiv.refl _)).bandOfWidth w := by
    funext i p
    show _ = G.curve i ((2 * Real.pi)⁻¹ * (2 * Real.pi * p.1)) +
      (w * p.2) • G.framing i ((2 * Real.pi)⁻¹ * (2 * Real.pi * p.1))
    rw [inv_mul_cancel_left₀ (by positivity)]
    obtain ⟨s, t⟩ := p
    simp [thinBand_apply]
  rw [linkClass_eq_germClass hb]
  exact germClass_eq hb.1 hw (he ▸ h) _ (congrArg bandSet he.symm)

/-- **The two brackets agree.**  The bracket of the annuli that thicken a framed link of space is
the bracket of the link. -/
theorem bracket_eq_linkValue (A : Rˣ) {L : Canon.FramedLink (𝓡 3) E3}
    {K : FramedLink (𝓡 3) E3}
    (hK : linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) K) :
    K.bracket A = Canon.Skein.SpaceBracket.linkValue A L := by
  classical
  obtain ⟨D₀, M, hM, hMF⟩ := (Canon.Skein.WritheForm.toSpatial L).exists_representsFramed
  set L₀ := Knot.Link.ofPeriodOne M (Equiv.refl _)
  have hL₀ : L₀.toPeriodOne = M := Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne (L := L₀) (hL₀.symm ▸ hM.1)
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  have himm := hD.isGeneric_toPeriodOne.immersed
  have hGF : (L₀.toPeriodOne.blackboard himm).IsIsotopic (Canon.Skein.WritheForm.toSpatial L) := by
    have key : ∀ (M' : Canon.Link) (_ : M' = M) (h : ∀ i t, deriv (M'.shadow i) t ≠ 0),
        (M'.blackboard h).IsIsotopic (Canon.Skein.WritheForm.toSpatial L) := by
      rintro M' rfl h
      exact hMF
    exact key _ hL₀ himm
  set G := L₀.toPeriodOne.blackboard himm with hG
  have hrep : (P.toLinkDiagram o).RepresentsFramed (Canon.Skein.WritheForm.toSpatial L) :=
    ⟨L₀.toPeriodOne, hP.isProjectionOf_toLinkDiagram hD, hGF⟩
  rw [Canon.Skein.SpaceBracket.linkValue_of_representsFramed A
    (.of_linkDiagram hrep (Canon.UnorientedDiagram.isIso_refl _))]
  have hval : Canon.Skein.SpaceBracket.evalAt A (P.toLinkDiagram o).kauffmanBracket =
      bracketAt A P := by
    rw [PD.kauffmanBracket_toLinkDiagram, Canon.Skein.SpaceBracket.evalAt]
    exact eval₂_kauffmanBracket A P
  refine Eq.trans ?_ hval.symm
  set K₂ := Knot.FramedLink.ofPeriodOneFramed G (Equiv.refl _) with hK₂
  obtain ⟨ε₁, hε₁, hband⟩ := K₂.exists_pos_isBandFamily
  obtain ⟨ε₀, hε₀, hk⟩ := K₂.exists_forall_linkingIntegral_pushoff_eq_framingNumber
  have hw : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  have hfam := hband _ hw (min_le_left _ _)
  set K₃ := K₂.bandLink (min ε₁ ε₀) hfam with hK₃
  have hiso : FramedLink.IsotopicB K K₃ := by
    refine Quotient.exact (s := FramedLink.isotopySetoid (𝓡 3) E3) ?_
    rw [← hK, ← linkClass_toFramedLink_eq_bandLink G hw hfam]
    exact (linkClass_eq_of_isIsotopic
      (Canon.SpatialFramedLink.isIsotopic_toFramedLink_of_isIsotopicUnoriented
        hGF.isIsotopicUnoriented)).symm
  rw [hiso.bracket_eq A]
  have hcode : IsCode K₃ P := by
    refine ⟨_, _, hfam, o, rfl, ?_⟩
    have hcl : coreLink (K₂.bandOfWidth (min ε₁ ε₀)) hfam = L₀ := by
      refine Knot.Link.ext fun i t => ?_
      show K₂.bandOfWidth (min ε₁ ε₀) i (t / (2 * Real.pi), 0) = L₀ i t
      rw [Knot.FramedLink.bandOfWidth_zero_right, mul_div_cancel₀ _ (by positivity)]
      show L₀ i (2 * Real.pi * ((2 * Real.pi)⁻¹ * t)) = L₀ i t
      rw [mul_inv_cancel_left₀ (by positivity)]
    exact hcl ▸ hP.isDiagramOf hD
  have hnum : ∀ i, K₂.toPeriodOneFramed.framingNumber i = G.framingNumber i := by
    intro i
    have hc : K₂.toPeriodOneFramed.curve i = G.curve i := funext fun t => by
      show G.curve i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
    have hf : K₂.toPeriodOneFramed.framing i = G.framing i := funext fun t => by
      show G.framing i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
    have hp : ∀ ε, K₂.toPeriodOneFramed.pushOff i ε = G.pushOff i ε := fun ε => funext fun t =>
      show K₂.toPeriodOneFramed.curve i t + ε • K₂.toPeriodOneFramed.framing i t = _ by
        rw [hc, hf]; rfl
    simp only [Canon.SpatialFramedLink.framingNumber, hc, hp]
  have hfr : K₃.framing = selfWrithe P := by
    obtain ⟨comp, par, hm⟩ := hP
    obtain ⟨e, he⟩ := hm.exists_componentEquiv
    have : Fintype P.Component := Fintype.ofEquiv _ e.symm
    rw [P.selfWrithe_eq_sum_linking o,
      ← Finset.sum_congr rfl fun s _ => hm.framingNumber_blackboard hD e he himm s,
      Equiv.sum_comp e G.framingNumber]
    have h4 := K₂.framing_bandLink hfam hw hw le_rfl
    rw [Finset.sum_congr rfl fun i _ => (hk _ hw (min_le_right _ _) i).1, ← Finset.mul_sum,
      ← hK₃] at h4
    have h5 := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h4
    have h6 : (K₃.framing : ℝ) = ((∑ i, G.framingNumber i : ℤ) : ℝ) := by
      rw [h5]
      push_cast
      exact Finset.sum_congr rfl fun i _ => congrArg _ (hnum i)
    exact_mod_cast h6
  rw [FramedLink.bracket_eq_of_isCode A hcode, hfr, sub_self, zpow_zero, Units.val_one, one_mul]

/-- The skein modules of space in the two parts of the library are isomorphic. -/
def spaceEquivOther (A : Rˣ) :
    Canon.SkeinModule (Canon.standardOrientation 3) R A ≃ₗ[R]
      SkeinModule (Manifold.Orientation.euclidean 3) R A :=
  (LinearEquiv.ofBijective (Canon.Skein.SpaceBracket.spaceBracket A)
    ⟨(injective_iff_map_eq_zero _).2 fun _ =>
        Canon.Skein.SpaceBracket.eq_zero_of_spaceBracket_eq_zero,
      fun r => ⟨r • Canon.SkeinModule.mk (Canon.standardOrientation 3) R A
          (Canon.FramedLink.emptyLink (𝓡 3) E3), by
        rw [map_smul, Canon.Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one]⟩⟩).trans
    (SkeinModule.bracketEquiv A).symm

/-- The isomorphism carries a framed link to its thickening. -/
theorem spaceEquivOther_mk (A : Rˣ) {L : Canon.FramedLink (𝓡 3) E3} {K : FramedLink (𝓡 3) E3}
    (hK : linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) K) :
    spaceEquivOther A (Canon.SkeinModule.mk (Canon.standardOrientation 3) R A L) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K := by
  refine (SkeinModule.bracketEquiv A).injective ?_
  rw [spaceEquivOther, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    SkeinModule.bracketEquiv_mk, bracket_eq_linkValue A hK]
  exact Canon.Skein.SpaceBracket.spaceBracket_mk A L

end Skein.OtherBridge
