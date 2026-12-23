/-
The normalised trace of a banded link as a quotient of invariants of pairs.
-/
import Canon.Bridge.Proofs.Export.TQFT.PairFunctional
import Canon.Bridge.Proofs.WRT.LinkTracePresentation
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TubeBand

/-!
# The normalised trace as a quotient

The normalised trace `tr_p(K, c)` of marche-santharoubane-asymptotics is the quotient of the
invariant `Z_p(M, K, c)` of a closed oriented 3-manifold with a coloured banded link in it by
`Z_p(M, ∅)`.  `WRT.IsColouredLinkTrace` reads both on one surgery presentation.  At a complex root
of unity they are the values of the functional of the invariants of pairs `WRT.IsPairValue` on the
skein module of `M`, the colour `c` being the Chebyshev polynomial of index `c - 1`.

## Main results

* `Checks.SurgeryInvariant.isColouredLinkTrace_iff`
-/

open scoped Manifold ContDiff
open Metric Polynomial

noncomputable section

namespace Checks.SurgeryInvariant

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ} {K : Knot.Link (𝓡 3) M.carrier k}

/-- The cores of the bands of a tube, framed across the bands, are its cores with the radii. -/
theorem band_bandCoreLink (TK : Knot.Tube K) (j : Fin k) (t : ℝ) :
    (Canon.bandCoreLink (TK.isBandFamily Function.injective_id)).band j t =
      TK.radiusLink.band j t := by
  let ι : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (TK.periodOne j) (ι (t, 0)) :=
    (TK.isTubeSystem_periodOne.isLocalDiffeomorph j).contMDiff.mdifferentiable (by simp) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ι (t, 0) :=
    ι.contMDiff.mdifferentiable (n := ∞) (by simp) _
  show tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (TK.periodOne j ∘ ι) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (TK.periodOne j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩
  rw [tangentMap_comp_at _ h1 h2]
  refine congrArg _ ?_
  rw [tangentMap, ι.mfderiv_eq]
  rfl

variable [ConnectedSpace M.carrier]

/-- **The normalised trace** `tr_p(K, c) = Z_p(M, K, c) / Z_p(M, ∅)` of level `p = 2r`
(marche-santharoubane-asymptotics p. 2 and 5), at a complex root of unity `A` of order `2p`, of a
banded link with the colour `c` on every component.  Here `Φ` is the functional on the skein module
of `M` whose values on the framed links are the invariants of pairs, and the colour `c` threads the
Chebyshev polynomial of index `c - 1` along the link.  The trace exists when `Z_p(M, ∅)` is not
zero. -/
theorem isColouredLinkTrace_iff {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {Φ : Skein.SkeinModule M.orientation ℂ A →ₗ[ℂ] ℂ}
    (hΦ : ∀ (Λ : Skein.FramedLink (𝓡 3) M.carrier) (z : ℂ),
      WRT.IsPairValue (2 * r) A M.carrier M.orientation Λ z →
        z = Φ (Skein.SkeinModule.mk M.orientation ℂ A Λ)) (TK : Knot.Tube K) {c : ℕ} {t : ℂ} :
    WRT.IsColouredLinkTrace A r M.orientation TK (fun _ => c) t ↔
      Φ (Skein.SkeinModule.mk M.orientation ℂ A ∅) ≠ 0 ∧
        t * Φ (Skein.SkeinModule.mk M.orientation ℂ A ∅) =
          Φ (Skein.thread M.orientation A (Chebyshev.S ℂ ((c : ℤ) - 1))
            fun j q => TK j (2 * Real.pi * q.1, (q.2 : ℂ))) := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * (2 * r)) := by rwa [← mul_assoc]
  have hE := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  let e := Skein.OtherBridge.skeinModuleEquiv M.orientation hE ℂ A
  have hΦ' (L : Canon.FramedLink (𝓡 3) M.carrier) (v : ℂ)
      (hv : M.toOther.IsPairValue (2 * r) A L v) :
      v = (Φ ∘ₗ e.toLinearMap) (Canon.SkeinModule.mk M.toOther.orientation ℂ A L) := by
    obtain ⟨Λ, hΛ⟩ := Quotient.exists_rep (Skein.OtherBridge.linkClass L)
    have h := (WRT.isPairValue_ofOther_iff (M := M.toOther) (by omega) hA' hΛ.symm).2 hv
    exact (hΦ Λ v h).trans (congrArg Φ
      (Skein.OtherBridge.skeinModuleEquiv_mk M.orientation hE ℂ A L Λ hΛ.symm).symm)
  let θ (d : ℕ) : ℂ := Φ (Skein.thread M.orientation A (Chebyshev.S ℂ ((d : ℤ) - 1))
    fun j q => TK j (2 * Real.pi * q.1, (q.2 : ℂ)))
  have hθ (d : ℕ) : (Φ ∘ₗ e.toLinearMap) (Canon.SkeinModule.threadEach M.toOther.orientation A
      TK.radiusLink fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)) = θ d := by
    refine congrArg Φ (Eq.trans (congrArg e ?_)
      (Export.skeinModuleEquiv_threadEach M.orientation hE A (TK.isBandFamily Function.injective_id)
        fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)))
    exact Canon.SkeinModule.threadEach_of_band_eq
      (K := Canon.bandCoreLink (TK.isBandFamily Function.injective_id)) (K' := TK.radiusLink)
      (Equiv.refl (Fin k)) (fun _ => false) (fun j u => (band_bandCoreLink TK j u).symm)
      fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)
  have hθ1 : θ 1 = Φ (Skein.SkeinModule.mk M.orientation ℂ A ∅) := by
    refine congrArg Φ ?_
    rw [Nat.cast_one, sub_self, Chebyshev.S_zero]
    exact Skein.thread_one M.orientation A _
  have key {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
      {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
      {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin (n + k)}
      (h1 : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
      (h2 : WRT.IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) M.orientation g)
      (h3 : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
        g (T (Fin.natAdd n j) (s, w)) = TK j (s, w))
      (h4 : WRT.IsMatchedDiagram D oD L.toLink lab) :
      ∃ N : ℂ, N ≠ 0 ∧ ∀ d, θ d = N * WRT.traceBracket A r D oD lab L.framing fun _ => d := by
    obtain ⟨N, hN, h⟩ := WRT.exists_apply_threadEach_eq_traceBracket (M := M.toOther) hr h1 h2 h3 h4
      (RingHom.id ℂ) (Units.ext rfl) hA' (Φ ∘ₗ e.toLinearMap) hΦ'
    exact ⟨N, hN, fun d => (hθ d).symm.trans (h d)⟩
  rw [← hθ1]
  constructor
  · rintro ⟨-, -, n, L, T, g, D, oD, lab, h1, h2, h3, h4, hu, ht⟩
    obtain ⟨N, hN, h⟩ := key h1 h2 h3 h4
    refine ⟨by rw [h]; exact mul_ne_zero hN hu.ne_zero, ?_⟩
    show t * θ 1 = θ c
    rw [h, h, ← ht]
    ring
  · rintro ⟨h0, ht⟩
    obtain ⟨n, L, T, g, D, oD, lab, h1, h2, h3, h4⟩ :=
      WRT.exists_tracePresentation (X := M.toOther) TK
    obtain ⟨N, hN, h⟩ := key h1 h2 h3 h4
    refine ⟨hr, hA.isRoot_cyclotomic (by omega), n, L, T, g, D, oD, lab, h1, h2, h3, h4,
      isUnit_iff_ne_zero.2 fun hz => h0 (by rw [h, hz, mul_zero]), mul_left_cancel₀ hN ?_⟩
    have ht' : t * θ 1 = θ c := ht
    rw [h, h] at ht'
    rw [← ht']
    ring

end Checks.SurgeryInvariant
