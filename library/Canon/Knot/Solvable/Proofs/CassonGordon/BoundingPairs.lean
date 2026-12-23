/-
The signature of a bounding pair of a character which vanishes on the kernel of the filling.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.CharacterOnPiece
import Canon.Lemmas.TopologicalTheories.CG.Assembly.SignatureOfFillings
import Canon.Lemmas.TopologicalTheories.CG.Assembly.SilentSide
import Canon.Lemmas.TopologicalTheories.CG.Assembly.TraceAnchor
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Proofs.CapSide
import Canon.Lemmas.TopologicalTheories.CG.PieceP.CompletionPiece
import Canon.Lemmas.TopologicalTheories.CG.PieceP.PieceBoundary

/-!
# Bounding pairs over a slice filling

Let a knot be slice in the sphere filled by a solution, let `P` be the trace on it and `S` its
sphere, and let a cover of the degree off `S` carry the branched cover of the filling.  A character
killing what dies there has in every bounding pair the ordinary signature at almost all roots of
unity.

## Main results

* `FarTopology.CG.exists_signature_eq_of_sliceFilling`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric CategoryTheory AlgebraicTopology Set TopManifold Topology SingularHomology
open TopManifold.IsRhoInvariant TopManifold.SolidTorusGluing
open SingularSimplex CassonGordon CyclicCovering
open Knot.IsZeroSurgeryOfLift (chainImage chainClass)
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

open Knot.CappedTube (Sphere₃)

variable {K : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube K} {Q : Type} [TopologicalSpace Q]
  [CompactSpace Q] [ConnectedSpace Q] {e : C(Sphere₃, Q)} {D : Set Q}

/-- **Bounding pairs over a slice filling.** -/
theorem exists_signature_eq_of_sliceFilling (hT : T.IsZeroFramed)
    (hoT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    {k : Fin 1 × Circle → Sphere₃} (hk : ∀ i t, k (i, Circle.exp t) = K i t)
    (hD : IsSliceDisc D (e '' range k)) (hQ1 : Subsingleton (integralH1 Q))
    {NJ WJ : Type} [TopologicalSpace NJ] [ConnectedSpace NJ] [CompactSpace NJ]
    [TopologicalSpace WJ] {iJ : C(NJ, WJ)}
    (hsol : IsSolution 3 iJ) (ι : C(WJ, Q))
    (hιo : IsOpenEmbedding fun x : ↥(boundary 4 WJ)ᶜ => ι x) (hdisj : Disjoint (range ι) D)
    (hQ2 : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)} (heP : IsEmbedding eP)
    (hePb : range eP = boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus))
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (hnew : ∀ q, eP (T.newTorus q) = inrMap _ _ (newTorusPoint q))
    (oP : Orientation 4 (Glued (e ∘ T.circleTubeMap) handleTorus))
    {U₀ : C(T.ZeroSurgerySpace, Circle)} (hU₀ : ∀ q, U₀ (T.newTorus q) = q.2)
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hphase : ∀ iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ), (∀ x, (iS x).1 = eP x) →
      ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
        aS (ofPath (γ.map iS.continuous)) = Knot.CassonGordon.phaseCochain U₀ (ofPath γ))
    (hmer : ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ aS (ofPath γ) = 1)
    {n : ℕ} [NeZero n] (hn : IsPrimePow n) (C : DegreeCover aS n) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃}
    (hc : Knot.IsSmoothCyclicBranchedCover n K o p) [Finite (integralH1 M)] {E₀ : Type}
    [TopologicalSpace E₀] {π₀ : E₀ → ↥Dᶜ} (Φ : C(M, Completion π₀))
    (Jv : C(Completion π₀, Completion C.proj)) (hΦp : ∀ x, Completion.proj (Φ x) = e (p x))
    (hJv : IsClosedEmbedding Jv)
    (hJvr : range Jv = Completion.proj ⁻¹' range (inlMap (e ∘ T.circleTubeMap) handleTorus))
    (hJvp : ∀ u, Completion.proj (Jv u) = inlMap _ _ (Completion.proj u))
    {m : ℕ} (hm : IsPrimePow m) {χ : integralH1 M →+ ZMod m}
    (hχΦ : ∀ x, integralH1.map Φ x = 0 → χ x = 0) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} {kk : ℕ} {A : Matrix (Fin kk) (Fin kk) ℂ[T;T⁻¹]}
    {sW : ℤ} (hpair : Knot.IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : Knot.IsTwistedIntersectionMatrix oW a z A) (hsW : Manifold.IsSignature 1 oW sW) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      Knot.CassonGordon.evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (Knot.CassonGordon.evalUnit (Circle.toUnits ζ))) = sW := by
  classical
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have hDK : IsSliceDisc D (e '' K.carrier) := range_eq_carrier_of_exp hk ▸ hD
  have := hQ.t2Space
  obtain ⟨hS, hflat, hSb⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  have hP₀ : IsTopologicalManifold 4 (Glued (e ∘ T.circleTubeMap) handleTorus) :=
    isTopologicalManifold_glued hQ (he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding)
      ((range_comp_subset_range _ _).trans heb.subset) isTopologicalManifold_handle
      isEmbedding_handleTorus range_handleTorus_subset
  have := hP₀.t2Space
  have : CompactSpace Handle := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PathConnectedSpace ↥Dᶜ := pathConnectedSpace_compl_disc hQ he heb hD
  have := pathConnectedSpace_compl_traceSphere (T := T) hQ he heb hDK
  obtain ⟨hPn, _, _, _, -, hSn, -, hSnflat, -⟩ :=
    C.completionPiece hP₀ hS traceSphere_nonempty (isPreconnected_traceSphere he heb hDK) hflat
      haS hmer
  obtain ⟨oPn⟩ := C.nonempty_orientation_completion hP₀ oP hS hflat hmer
  have := hPn.t2Space
  have hm0 : NeZero m := ⟨hm.pos.ne'⟩
  obtain ⟨-, -, _, _, -, N, _, _, _, oN, f, μ, d, g, zN, bW, hN, hdμ, hginj, hgr, -, hz,
    hzN, hbW, hzb, hres⟩ := id hpair
  obtain ⟨hNp, -⟩ := hN.exists_surjective_fundamentalGroup hc
  obtain ⟨hNt2, hNc⟩ : T2Space N ∧ CompactSpace N := by
    obtain ⟨-, ν, ψ, γ, -, hψ, -⟩ := id hN
    exact ⟨hψ.1, hψ.2.1⟩
  let iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun x => ⟨eP x, fun h => disjoint_left.1 hSb h (hePb.subset (mem_range_self x))⟩,
      eP.continuous.subtype_mk _⟩
  obtain ⟨iP, hiP, hibP, hSi, hhom, ι₁, ε, hε, hιP, hεd⟩ :=
    C.exists_pieceBoundary hQ he heb hD hk hT hoT heP hePb hext (iS₀ := iS) (fun _ => rfl) hU₀ haS
      (hphase iS fun _ => rfl) (C.isTotallyBranched hmer) hc hN hdμ
      ((Jv.comp Φ).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)))
      (fun x => (hJvp _).trans (congrArg _ (hΦp x)))
  obtain ⟨iSn, aSn, hiSn, haSn, haSnd, hdSn, hmerSn⟩ :=
    C.exists_signedDegree haS hmer hιP hε hεd
  obtain ⟨zP, bP, hzP, hbP, heP'⟩ := Rho.exists_boundingCycle hPn oPn hiP hibP hzN
  obtain ⟨B, _, ec, aA, hBpp, hstd, haA, hdA⟩ := exists_characterCocycle_completion hQ he heb hD hk
    C.isCoveringMap hPn Φ Jv hJv.isEmbedding hJvr hm χ hχΦ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M))
  obtain ⟨OP, hOP, hOPz⟩ := exists_isOrientation_compl hPn hzP (s := -1) (by simp)
    ((isCompact_range iP.continuous).isClosed.union hSn) (hibP.symm.subset.trans subset_union_left)
  obtain ⟨F, hF, hsilent⟩ := exists_isSilentPiece_trace hQ he heb hD hk hQ1 le_rfl hsol ι hιo hdisj
    hQ2 hext hnew hU₀ haS hphase C (C.isTotallyBranched hmer) hibP hε haSnd hBpp haA OP
  have : ConnectedSpace N := @PathConnectedSpace.connectedSpace _ _ hNp
  obtain ⟨CC, _, _, _, iC, zC, bC, aC, hCC, hiC, hibC, hzC, hbC, heC, haC, hdC, hNtor, E, _, _, pC,
    hE, bE, hbE, hbEt, OC, nC, φC, hOC, hOCz, hφC, hdet, hfg, hC₁, hC₂, dC, hdC', FC, cC, hFC,
    hcC⟩ := exists_capSide T hT hoT hn hc hN hdμ hzN
  have hanchor := exists_ne_zero_signature_eq_of_trace hQ he heb hD hk hQ1 (m := 3) (by norm_num)
    hsol ι hιo hdisj hQ2 hext hnew hU₀ haS hphase hmer
    C hiP hibP hzP hbP heP' hε hiSn haSn haSnd hmerSn hCC hiC hibC hzC hbC heC haC
    (fun x γ => (hdSn x γ).symm.trans (hdC x γ)) hE hbE hbEt hOC hOCz hφC hdet
    (fun h => hFC (by rw [h, Polynomial.eval_zero])) hdC' hcC hNtor
  exact exists_signature_eq_of_fillings hc hN hginj hgr hbW hzb hpair hres hA hsW hPn hiP hibP hzP
    hbP heP' hSn hSi hSnflat haA haSn hmerSn hstd
    (hdA f iP hhom) iSn hiSn hdSn (fun c w h => by simpa using (hOPz c w).1 h) hF hsilent
    hCC hiC hibC hzC hbC heC haC hdC hE hbE hbEt hOC hOCz hφC hdet hfg hC₁ hC₂ hanchor

end FarTopology.CG
