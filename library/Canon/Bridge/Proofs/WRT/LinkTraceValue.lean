/-
The normalised traces of banded links in the two parts of the library.
-/
import Canon.Bridge.Proofs.Surgery.AlongSpace
import Canon.Bridge.Proofs.WRT.TraceBracket
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.NormalisedTrace

/-!
# Values of the normalised trace as normalised traces of one presentation

Every value of the normalised trace `WRT.IsColouredLinkTrace` of a banded link, the colours being
equal, is at a complex root the normalised trace of any diagram that presents the banded link:
both are the ratio of the values of the functional of the manifold on the link threaded by the
colour and on the empty link.

## Main results

* `WRT.map_traceBracket`: the bracket of the trace commutes with ring maps.
* `WRT.exists_apply_threadEach_eq_traceBracket`: a presentation computes the functional.
* `WRT.IsColouredLinkTrace.isNormalisedTrace`: the comparison.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Polynomial

namespace WRT

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The twist factor commutes with ring maps. -/
theorem map_twistFactor (φ : R →+* R') (A : Rˣ) (i : ℕ) (d : ℤ) :
    φ ((twistFactor A i ^ d : Rˣ) : R) =
      ((twistFactor (Units.map (φ : R →* R') A) i ^ d : R'ˣ) : R') := by
  have h : Units.map (φ : R →* R') (twistFactor A i) =
      twistFactor (Units.map (φ : R →* R') A) i :=
    Units.ext (by simp [twistFactor])
  rw [← h, ← map_zpow]
  rfl

/-- The bracket of the trace commutes with ring maps. -/
theorem map_traceBracket (φ : R →+* R') (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    {n k : ℕ} (lab : D.Component → Fin (n + k)) (f : Fin (n + k) → ℤ) (c : Fin k → ℕ) :
    φ (traceBracket A r D o lab f c) =
      traceBracket (Units.map (φ : R →* R') A) r D o lab f c := by
  rw [traceBracket, LinkPoly.map_multiBracketAt, traceBracket]
  congr 1
  funext s
  generalize f (lab s) - D.linking o s s = d
  refine Fin.addCases (fun i => ?_) (fun j => ?_) (lab s)
  · simp only [Fin.addCases_left, twistedColor, Polynomial.map_sum, Polynomial.map_mul, map_C,
      Chebyshev.map_S, map_mul, map_twistFactor φ]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Chebyshev.map_S]
    simp [map_sub, map_neg]
  · simp only [Fin.addCases_right, bandColor, Polynomial.map_mul, map_C, Chebyshev.map_S,
      map_twistFactor φ]

end WRT

namespace Canon.ClosedOrientedManifold.IsLinkPresentedBy

open Canon.Skein TraceClosure

variable {M : ClosedOrientedManifold 3} {L : FramedLink (𝓡 3) M.carrier} {D : LinkDiagram}
  {S : Finset D.Component}

/-- The functional of a connected manifold takes on a presented link threaded by a Chebyshev
polynomial the bracket of the presentation, up to one factor other than zero. -/
theorem exists_apply_threadEach_eq [ConnectedSpace M.carrier] (hD : M.IsLinkPresentedBy L D S)
    {r : ℕ} {a : ℂˣ} (hr : 2 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)))
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    ∃ N : ℂ, N ≠ 0 ∧ ∀ j : ℕ,
      Φ (SkeinModule.threadEach M.orientation a L fun _ => Chebyshev.S ℂ (j : ℤ)) =
        N * bracketEval a (D.partialKirbyBracket S (2 * r / 2 - 1) fun _ => j) := by
  classical
  have hp : 3 ≤ 2 * r := by omega
  obtain ⟨F, hF, strand, e, hproj, he, τ, ψ, σ, ht, g, L', hiso, ι, hband⟩ := hD
  let C := S.map e.toEmbedding
  let B := F.blackboard hF.immersed
  let G : SpatialFramedLink := ⟨F.sublink C, fun i => B.framing (C.orderEmbOfFin rfl i),
    fun i => B.isFraming (C.orderEmbOfFin rfl i)⟩
  have hfr : G.framingNumber = fun i => B.framingNumber (C.orderEmbOfFin rfl i) := funext fun i =>
    SpatialFramedLink.framingNumber_eq_of_curve_eq (fun _ => rfl) fun _ => rfl
  have ht' : G.toLink.HasTubeFramings τ G.framingNumber := hfr ▸ ht
  let κ : Fin G.numComponents ≃ {x // x ∈ S} :=
    (C.orderIsoOfFin rfl).toEquiv.trans (e.subtypeEquiv fun x => by simp [C]).symm
  have hG : ∀ i, G.toFramedLink.band i = B.toFramedLink.band (e (κ i)) := fun i => by
    rw [show e (κ i) = C.orderEmbOfFin rfl i from e.apply_symm_apply _]
    rfl
  obtain ⟨Φ', hΦ'⟩ := g.exists_presentationFunctional hp ha ht'
  obtain rfl : Φ = Φ' := SkeinModule.hom_ext fun K => by
    obtain ⟨D₁, S₁, h₁⟩ := M.exists_isLinkPresentedBy K
    have hv : M.IsPairValue (2 * r) a K (D₁.pairValue (2 * r) a S₁) :=
      ⟨⟨hp, ha⟩, D₁, S₁, h₁, rfl⟩
    exact (hΦ K _ hv).symm.trans (hv.eq_apply hp ha ht' g hΦ')
  refine ⟨LinkDiagram.so3Eta (2 * r) a ^ (1 + S.card) *
    LinkDiagram.bhmvKappa (2 * r) a ^ (-(D.subSignature S)),
    mul_ne_zero (pow_ne_zero _ (LinkDiagram.eta_ne_zero ha hp))
      (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp)), fun j => ?_⟩
  rw [SkeinModule.threadEach_eq_of_isIsotopic hiso, Nat.mul_div_cancel_left r two_pos,
    hproj.bracketEval_partialKirbyBracket_eq hF e he S a r j]
  exact hΦ'.apply_threadEach_eq_threadValue g hF hproj e he κ hG ι hband _

end Canon.ClosedOrientedManifold.IsLinkPresentedBy

namespace WRT

open Canon Canon.Skein Canon.Skein.SpaceBracket Canon.TraceClosure

/-- A surgery presentation of a banded link computes the functional of the manifold on the link
threaded by a colour: the bracket of the presentation, up to one factor other than zero. -/
theorem exists_apply_threadEach_eq_traceBracket {F : Type*} [CommRing F]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {k n : ℕ}
    {K : Knot.Link (𝓡 3) M.carrier k} {TK : Knot.Tube K} {A : Fˣ} {r : ℕ} (hr : 2 ≤ r)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
    {T : Knot.Tube L.toLink} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
    {D : Diagram.PD} {oD : D.Orientation} {lab : D.Component → Fin (n + k)}
    (hlink : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hsur : IsSurgeryAlong (T.sublink (Fin.castAddEmb k))
      (Manifold.Orientation.ofOther M.orientation) g)
    (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w))
    (hmatch : IsMatchedDiagram D oD L.toLink lab) (φ : F →+* ℂ)
    {a : ℂˣ} (hadef : a = Units.map (φ : F →* ℂ) A)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * r))) (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v,
      M.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    ∃ N : ℂ, N ≠ 0 ∧ ∀ d : ℕ,
      Φ (SkeinModule.threadEach M.orientation a TK.radiusLink
        fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)) =
          N * φ (traceBracket A r D oD lab L.framing fun _ => d) := by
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
  set N : ℂ := LinkDiagram.so3Eta (2 * r) a ^ (1 + G.numComponents) *
    LinkDiagram.bhmvKappa (2 * r) a ^ (-(IntegralForm.signature G.linkingMatrix)) with hN
  have hN0 : N ≠ 0 := mul_ne_zero (pow_ne_zero _ (LinkDiagram.eta_ne_zero ha hp))
    (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  refine ⟨N, hN0, fun d => ?_⟩
  refine (hΦ'.apply_threadEach_of_band_eq hglu R hdisj TK.radiusLink (Equiv.refl (Fin k))
    (fun j u => ?_) fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)).trans (congrArg (N * ·) ?_)
  · refine (hband j u).trans (congrArg _ ?_)
    exact congrFun ((S.sublink (Fin.natAddEmb n)).radiusBand_eq_toSpatial j) u
  rw [map_traceBracket, ← hadef]
  refine Eq.trans ?_ (traceBracket_eq_threadValue hproj hmark hlab hcomp
    (fun j => S.toSpatial.isFraming j) (f := L.framing)
    (fun i => (S.framingNumber_toSpatial i).trans ((hS i).trans (hlink i))) a hr
    fun _ => d).symm
  refine Eq.trans ?_ (spaceBracket_threadEach _ _ _)
  refine congrArg (spaceBracket a) ?_
  have key := SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := a)
    (K := S.toSpatial.toFramedLink) (K' := R.union G.toFramedLink hdisj)
    (finAddFlip : Fin (n + k) ≃ Fin (k + n)) (fun _ => false) (fun c u => ?_)
    (fun i : Fin (n + k) => Fin.addCases (motive := fun _ => ℂ[X])
      (fun _ => levelKirbyColour a (2 * r)) (fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)) i)
  · refine Eq.trans (congrArg _ (funext fun c => ?_)) key
    have hP : ∀ c : Fin (k + n),
        Fin.append (fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)) (fun _ => levelKirbyColour a (2 * r))
            c =
          Fin.addCases (motive := fun _ => ℂ[X]) (fun _ => levelKirbyColour a (2 * r))
            (fun _ => Chebyshev.S ℂ ((d : ℤ) - 1)) ((@finAddFlip n k).symm c) := fun c => by
      refine Fin.addCases (fun j => ?_) (fun i => ?_) c
      · rw [show (@finAddFlip n k).symm (Fin.castAdd n j) = Fin.natAdd n j from
          (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd j n).symm, Fin.addCases_right,
          Fin.append_left]
      · rw [show (@finAddFlip n k).symm (Fin.natAdd k i) = Fin.castAdd k i from
          (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i k).symm, Fin.addCases_left,
          Fin.append_right]
    exact hP c
  · show Fin.append R.band G.toFramedLink.band ((@finAddFlip n k) c) u = _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) c
    · exact (congrArg (fun x => Fin.append R.band G.toFramedLink.band x u)
        (finAddFlip_apply_castAdd i k)).trans (congrFun (Fin.append_right _ _ i) u)
    · exact (congrArg (fun x => Fin.append R.band G.toFramedLink.band x u)
        (finAddFlip_apply_natAdd j n)).trans (congrFun (Fin.append_left _ _ j) u)

/-- At a complex root a value of the normalised trace times the value of the manifold is the value
of the banded link threaded by the colour. -/
theorem IsColouredLinkTrace.map_mul_apply_emptyLink {F : Type*} [CommRing F]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {k : ℕ}
    {K : Knot.Link (𝓡 3) M.carrier k} {TK : Knot.Tube K} {A : Fˣ} {r c : ℕ} {t : F}
    (h : IsColouredLinkTrace A r (Manifold.Orientation.ofOther M.orientation) TK (fun _ => c) t)
    (φ : F →+* ℂ) {a : ℂˣ} (hadef : a = Units.map (φ : F →* ℂ) A)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * r))) (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v,
      M.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk M.orientation ℂ a K)) :
    φ t * Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      Φ (SkeinModule.threadEach M.orientation a TK.radiusLink
        fun _ => Chebyshev.S ℂ ((c : ℤ) - 1)) := by
  obtain ⟨hr, -, n, L, T, g, D, oD, lab, hlink, hsur, hcarry, hmatch, -, heq⟩ := h
  obtain ⟨N, -, hval⟩ :=
    exists_apply_threadEach_eq_traceBracket hr hlink hsur hcarry hmatch φ hadef ha Φ hΦ
  have h0 : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      N * φ (traceBracket A r D oD lab L.framing fun _ => 1) := by
    rw [← hval 1, ← threadEach_one_eq_mk_emptyLink TK.radiusLink]
    simp
  rw [h0, hval c, ← heq, map_mul, mul_left_comm]

/-- A value of the normalised trace of a banded link with one colour `c ≥ 1` is, at a complex
root, the normalised trace of every diagram presenting the banded link. -/
theorem IsColouredLinkTrace.isNormalisedTrace {F : Type*} [CommRing F]
    {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {k : ℕ}
    {K : Knot.Link (𝓡 3) M.carrier k} {TK : Knot.Tube K} {A : Fˣ} {r c : ℕ} {t : F}
    (h : IsColouredLinkTrace A r (Manifold.Orientation.ofOther M.orientation) TK (fun _ => c) t)
    (hc : 1 ≤ c) {D₀ : LinkDiagram} {S₀ : Finset D₀.Component}
    (hD₀ : M.IsLinkPresentedBy TK.radiusLink D₀ S₀) (φ : F →+* ℂ) :
    D₀.IsNormalisedTrace S₀ c (2 * r) (Units.map (φ : F →* ℂ) A) (φ t) := by
  classical
  obtain ⟨hr, hroot, n, L, T, g, D, oD, lab, hlink, hsur, hcarry, hmatch, hunit, heq⟩ := h
  set a := Units.map (φ : F →* ℂ) A with hadef
  have ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    have : NeZero ((4 * r : ℕ) : ℂ) := ⟨by exact_mod_cast (show 4 * r ≠ 0 by omega)⟩
    refine Polynomial.isRoot_cyclotomic_iff.1 ?_
    have := hroot.map (f := φ)
    rwa [Polynomial.map_cyclotomic] at this
  have hp : 3 ≤ 2 * r := by omega
  obtain ⟨Φ, hΦ, -⟩ := M.exists_pairFunctional hp ha
  obtain ⟨N, hN0, hval⟩ :=
    exists_apply_threadEach_eq_traceBracket hr hlink hsur hcarry hmatch φ hadef ha Φ hΦ
  have h0 : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      N * φ (traceBracket A r D oD lab L.framing fun _ => 1) := by
    rw [← hval 1, ← threadEach_one_eq_mk_emptyLink TK.radiusLink]
    simp
  have hne : φ (traceBracket A r D oD lab L.framing fun _ => 1) ≠ 0 := (hunit.map φ).ne_zero
  -- the fixed presentation
  obtain ⟨N₀, hN₀, hval₀⟩ := hD₀.exists_apply_threadEach_eq hr ha Φ hΦ
  have hb0 : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      N₀ * bracketEval a (D₀.partialKirbyBracket S₀ (2 * r / 2 - 1) fun _ => 0) := by
    rw [← hval₀ 0, ← threadEach_one_eq_mk_emptyLink TK.radiusLink]
    simp
  have hne₀ : bracketEval a (D₀.partialKirbyBracket S₀ (2 * r / 2 - 1) fun _ => 0) ≠ 0 :=
    fun hz => mul_ne_zero hN0 hne (h0.symm.trans (hb0.trans (by rw [hz, mul_zero])))
  refine ⟨⟨hc, by omega, even_two_mul r, ha⟩, hne₀, ?_⟩
  have hc' := hval₀ (c - 1)
  rw [show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega, hval c, ← heq, map_mul,
    mul_left_comm, ← h0, hb0, mul_left_comm] at hc'
  rw [eq_div_iff hne₀]
  exact mul_left_cancel₀ hN₀ hc'

end WRT
