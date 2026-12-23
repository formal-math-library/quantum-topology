/-
The normalised trace of a coloured banded link does not depend on the surgery presentation.
-/
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.Bridge.Proofs.WRT.TraceTransport

/-!
# The normalised trace is a function

`WRT.IsColouredLinkTrace` computes the normalised trace of a coloured banded link on one surgery
presentation.  The number is the same on all of them, whatever the colours of the components.

## Main results

* `Checks.CyclicExpansion.exists_apply_threadEach_eq_traceBracket`
* `Checks.CyclicExpansion.isColouredLinkTrace_unique`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Polynomial

namespace Checks.CyclicExpansion

open Canon Canon.Skein Canon.Skein.SpaceBracket Canon.TraceClosure

/-- A surgery presentation of a banded link computes the functional of the manifold on the link
threaded by the colours of its components: the bracket of the presentation, up to one factor other
than zero, which does not depend on the colours. -/
theorem exists_apply_threadEach_eq_traceBracket {F : Type*} [CommRing F]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {k n : ℕ}
    {K : Knot.Link (𝓡 3) M.carrier k} {TK : Knot.Tube K} {A : Fˣ} {r : ℕ} (hr : 2 ≤ r)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
    {T : Knot.Tube L.toLink} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin (n + k)}
    (hlink : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hsur : WRT.IsSurgeryAlong (T.sublink (Fin.castAddEmb k))
      (Manifold.Orientation.ofOther M.orientation) g)
    (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w))
    (hmatch : WRT.IsMatchedDiagram D oD L.toLink lab) (φ : F →+* ℂ)
    {a : ℂˣ} (hadef : a = Units.map (φ : F →* ℂ) A)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * r))) (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v,
      M.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    ∃ N : ℂ, N ≠ 0 ∧ ∀ c : Fin k → ℕ,
      Φ (SkeinModule.threadEach M.orientation a TK.radiusLink
        fun j : Fin k => Chebyshev.S ℂ ((c j : ℤ) - 1)) =
          N * φ (WRT.traceBracket A r D oD lab L.framing c) := by
  classical
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨hlab, Ks, P, comp, par, hiso, hproj, hmark, hcomp⟩ := hmatch
  have hp : 3 ≤ 2 * r := by omega
  obtain ⟨S, ψ, σ, hS, hglu, hband⟩ := hsur.exists_spaceGluing hcarry hiso
  -- the functional of the presentation in space
  set G : SpatialFramedLink := (S.sublink (Fin.castAddEmb k)).toSpatial with hGdef
  have ht : G.toLink.HasTubeFramings (S.sublink (Fin.castAddEmb k)).toPeriodOne G.framingNumber :=
    ((S.sublink (Fin.castAddEmb k)).hasTubeFramings_toPeriodOne_iff _).2 fun i =>
      ((S.sublink (Fin.castAddEmb k)).framingNumber_toSpatial i).symm
  obtain ⟨Φ', hΦ'⟩ := hglu.exists_presentationFunctional hp ha ht
  obtain rfl : Φ = Φ' := SkeinModule.hom_ext fun K => by
    obtain ⟨D₁, S₁, h₁⟩ := M.exists_isLinkPresentedBy K
    have hv : M.IsPairValue (2 * r) a K (D₁.pairValue (2 * r) a S₁) :=
      ⟨⟨hp, ha⟩, D₁, S₁, h₁, rfl⟩
    exact (hΦ K _ hv).symm.trans (hv.eq_apply hp ha ht hglu hΦ')
  -- the union of the radii of the two parts is the whole link with its radii
  let R : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    (S.sublink (Fin.natAddEmb n)).toSpatial.toFramedLink
  have hdisj : Disjoint R.image G.toFramedLink.image := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, u, hu⟩ := FramedLink.mem_image.1 hy
    obtain ⟨i, v, hv⟩ := FramedLink.mem_image.1 hy'
    have e : S (Fin.natAdd n j) (2 * Real.pi * u, 0) = S (Fin.castAdd k i) (2 * Real.pi * v, 0) :=
      (S.core _ _).trans (hu.trans ((S.core _ _).trans hv).symm)
    have := congrArg Fin.val (S.injective e).1
    have hi : (i : ℕ) < n := i.isLt
    change n + (j : ℕ) = (i : ℕ) at this
    omega
  refine ⟨LinkDiagram.so3Eta (2 * r) a ^ (1 + G.numComponents) *
    LinkDiagram.bhmvKappa (2 * r) a ^ (-(IntegralForm.signature G.linkingMatrix)),
    mul_ne_zero (pow_ne_zero _ (LinkDiagram.eta_ne_zero ha hp))
      (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp)), fun c => ?_⟩
  let q (j : Fin k) : ℂ[X] := Chebyshev.S ℂ ((c j : ℤ) - 1)
  refine (hΦ'.apply_threadEach_of_band_eq hglu R hdisj TK.radiusLink (Equiv.refl (Fin k))
    (fun j u => ?_) q).trans (congrArg (HMul.hMul _) ?_)
  · refine (hband j u).trans (congrArg _ ?_)
    exact congrFun ((S.sublink (Fin.natAddEmb n)).radiusBand_eq_toSpatial j) u
  rw [WRT.map_traceBracket, ← hadef]
  refine Eq.trans ?_ (WRT.traceBracket_eq_threadValue hproj hmark hlab hcomp
    (fun j => S.toSpatial.isFraming j) (f := L.framing)
    (fun i => (S.framingNumber_toSpatial i).trans ((hS i).trans (hlink i))) a hr c).symm
  refine Eq.trans ?_ (spaceBracket_threadEach _ _ _)
  refine congrArg (spaceBracket a) ?_
  have key := SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := a)
    (K := S.toSpatial.toFramedLink) (K' := R.union G.toFramedLink hdisj)
    (finAddFlip : Fin (n + k) ≃ Fin (k + n)) (fun _ => false) (fun c u => ?_)
    (fun i : Fin (n + k) => Fin.addCases (motive := fun _ => ℂ[X])
      (fun _ => levelKirbyColour a (2 * r)) q i)
  · refine Eq.trans (congrArg _ (funext fun x => ?_)) key
    have hP : ∀ x : Fin (k + n),
        Fin.append q (fun _ => levelKirbyColour a (2 * r)) x =
          Fin.addCases (motive := fun _ => ℂ[X]) (fun _ => levelKirbyColour a (2 * r)) q
            ((@finAddFlip n k).symm x) := fun x => by
      refine Fin.addCases (fun j => ?_) (fun i => ?_) x
      · rw [show (@finAddFlip n k).symm (Fin.castAdd n j) = Fin.natAdd n j from
          (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd j n).symm, Fin.addCases_right,
          Fin.append_left]
      · rw [show (@finAddFlip n k).symm (Fin.natAdd k i) = Fin.castAdd k i from
          (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i k).symm, Fin.addCases_left,
          Fin.append_right]
    exact hP x
  · show Fin.append R.band G.toFramedLink.band ((@finAddFlip n k) c) u = _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · exact (congrArg (fun x => Fin.append R.band G.toFramedLink.band x u)
        (finAddFlip_apply_castAdd i k)).trans (congrFun (Fin.append_right _ _ i) u)
    · exact (congrArg (fun x => Fin.append R.band G.toFramedLink.band x u)
        (finAddFlip_apply_natAdd j n)).trans (congrFun (Fin.append_left _ _ j) u)

/-- **The normalised trace is unique.**  A coloured banded link in an oriented 3-manifold has at
most one normalised trace at each root `A` in a subring `F` of the complex numbers. -/
theorem isColouredLinkTrace_unique {F : Type*} [CommRing F] {φ : F →+* ℂ} (hφ : Injective φ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {k : ℕ} {K : Knot.Link (𝓡 3) M k}
    {TK : Knot.Tube K} {A : Fˣ} {r : ℕ} {c : Fin k → ℕ} {t t' : F}
    (h : WRT.IsColouredLinkTrace A r o TK c t) (h' : WRT.IsColouredLinkTrace A r o TK c t') :
    t = t' := by
  obtain ⟨n, L, hL⟩ : ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n), Kirby.IsSurgery L M o := by
    obtain ⟨-, -, n, L, T, g, D, oD, lab, hfr, ⟨f, h1, h2, h3⟩, -⟩ := h
    exact ⟨n, ⟨L.toLink.sublink (Fin.castAddEmb k), fun i => L.framing (Fin.castAdd k i)⟩,
      inferInstance, T.sublink (Fin.castAddEmb k), fun i => hfr (Fin.castAdd k i), f, g, h1, h2, h3⟩
  have : CompactSpace M := hL.compactSpace
  have : ConnectedSpace M := hL.connectedSpace
  have : T2Space M := by
    obtain ⟨-, T, -, e, -⟩ := hL
    have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
    exact e.symm.t2Space
  obtain ⟨X, Ψ, hΨ⟩ := o.exists_closedOrientedManifold
  have : ConnectedSpace X.carrier := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  replace h := h.map Ψ hΨ
  replace h' := h'.map Ψ hΨ
  have hr : 2 ≤ r := h.1
  have ha : IsPrimitiveRoot ((Units.map (φ : F →* ℂ) A : ℂˣ) : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    have : NeZero ((4 * r : ℕ) : ℂ) := ⟨by exact_mod_cast (show 4 * r ≠ 0 by omega)⟩
    refine Polynomial.isRoot_cyclotomic_iff.1 ?_
    have := h.2.1.map (f := φ)
    rwa [Polynomial.map_cyclotomic] at this
  obtain ⟨Φ, hΦ, -⟩ := X.exists_pairFunctional (by omega) ha
  set TX := TK.map Ψ Ψ.contMDiff Ψ.injective
    fun x => (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let θ (d : Fin k → ℕ) : ℂ := Φ (SkeinModule.threadEach X.orientation (Units.map (φ : F →* ℂ) A)
    TX.radiusLink fun j : Fin k => Chebyshev.S ℂ ((d j : ℤ) - 1))
  have key {s : F} (hs : WRT.IsColouredLinkTrace A r (Manifold.Orientation.ofOther X.orientation)
      TX c s) : θ (fun _ => 1) ≠ 0 ∧ φ s * θ (fun _ => 1) = θ c := by
    obtain ⟨-, -, n, L, T, g, D, oD, lab, hlink, hsur, hcarry, hmatch, hu, hs⟩ := hs
    obtain ⟨N, hN, hval⟩ :=
      exists_apply_threadEach_eq_traceBracket hr hlink hsur hcarry hmatch φ rfl ha Φ hΦ
    have h1 : θ (fun _ => 1) = _ := hval fun _ => 1
    have h2 : θ c = _ := hval c
    refine ⟨h1 ▸ mul_ne_zero hN (hu.map φ).ne_zero, ?_⟩
    rw [h1, h2, ← hs, map_mul, mul_left_comm]
  exact hφ (mul_right_cancel₀ (key h).1 ((key h).2.trans (key h').2.symm))

end Checks.CyclicExpansion
