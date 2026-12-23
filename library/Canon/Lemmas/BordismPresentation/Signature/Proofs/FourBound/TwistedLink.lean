/-
Surgery gluings of a twisted link and tubes of the link with the circle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnitCircleStep

/-!
# Surgery on a link twisted along the unit circle

A link with the unit circle framed `±1` is, up to isotopy, given by tubes away from the circle
which a phased twist of the sphere carries to tubes of the twisted link.  So the trace of the
link with the circle is the trace of the circle with the handles of the twisted link on top.

## Main results

* `BordismPresentation.Signature.exists_twisted_tubes`: the tubes, the phase and a gluing of the
  twisted link.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.CircleSurgery Canon.SpatialFramedLink

noncomputable section

namespace BordismPresentation.Signature

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Off the wall the derivative of a full twist is bijective. -/
theorem bijective_fderiv_fullTwist (k : ℤ) {p : R3} (hp : p ∉ twistWall) :
    Bijective (fderiv ℝ (fullTwist k) p) :=
  ⟨fderiv_fullTwist_injective k hp, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (fullTwist k) p).toLinearMap) (fderiv_fullTwist_injective k hp)⟩

variable {A B : Canon.Link} {T : Fin A.numComponents → ℝ × ℂ → R3}

/-- Tubes off the wall of the twist are carried to tubes of the twisted curves. -/
theorem isOpenTubeFamily_fullTwist (hT : A.IsOpenTubeFamily T) (k : ℤ)
    {j : Fin B.numComponents → Fin A.numComponents} (hj : Injective j)
    (hw : ∀ i p, T (j i) p ∉ twistWall)
    (hB : ∀ i t, B.curve i t = fullTwist k (A.curve (j i) t)) :
    B.IsOpenTubeFamily fun i p => fullTwist k (T (j i) p) where
  smooth i := contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_fullTwist _ (hw i p)).comp p (hT.smooth _).contDiffAt
  periodic i t z := congrArg (fullTwist k) (hT.periodic (j i) t z)
  deriv_bijective i p := by
    rw [fderiv_fun_comp p ((contDiffAt_fullTwist _ (hw i p)).differentiableAt (by simp))
      ((hT.smooth _).differentiable (by simp) p)]
    exact (bijective_fderiv_fullTwist k (hw i p)).comp (hT.deriv_bijective _ p)
  eq_imp i i' p q h := by
    obtain ⟨hi, hr⟩ := hT.eq_imp _ _ p q (fullTwist_injective _ h)
    exact ⟨hj hi, hr⟩
  core i t := by rw [hT.core, hB]

/-- The velocity of a twisted tube across its core is the twisted velocity. -/
theorem tubeVector_fullTwist (hT : A.IsOpenTubeFamily T) (k : ℤ)
    {j : Fin B.numComponents → Fin A.numComponents} (hw : ∀ i p, T (j i) p ∉ twistWall)
    (i : Fin B.numComponents) (t : ℝ) :
    Canon.Link.tubeVector (L := B) (fun i p => fullTwist k (T (j i) p)) i t =
      fderiv ℝ (fullTwist k) (A.curve (j i) t) (Canon.Link.tubeVector T (j i) t) := by
  rw [Canon.Link.tubeVector, fderiv_fun_comp _
    ((contDiffAt_fullTwist _ (hw i _)).differentiableAt (by simp))
    ((hT.smooth _).differentiable (by simp) _), ← hT.core (j i) t]
  rfl

/-- The tube `T` with the discs of the components in `r` conjugated. -/
def flippedTubes (T : Fin A.numComponents → ℝ × ℂ → R3) (r : Fin A.numComponents → Bool)
    (i : Fin A.numComponents) (p : ℝ × ℂ) : R3 :=
  T i (p.1, if r i then starRingEnd ℂ p.2 else p.2)

/-- Conjugating discs keeps the framings. -/
theorem hasTubeFramings_flippedTubes {f : Fin A.numComponents → ℤ} (hT : A.HasTubeFramings T f)
    (r : Fin A.numComponents → Bool) : A.HasTubeFramings (flippedTubes T r) f :=
  ⟨hT.1.conjDiscs r, fun i => by
    simpa [flippedTubes] using hT.2 i⟩

/-- Some discs may be conjugated so that all tubes preserve orientation. -/
theorem exists_isFramedLinkTubes_flippedTubes (hT : A.IsOpenTubeFamily T) :
    ∃ r, IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (Link.IsOpenTubeFamily.sphereTube (flippedTubes T r)) := by
  classical
  let P : Fin A.numComponents → Prop := fun i => IsOrientedTube (ManifoldOrientation.sphere 3)
    (coreCircle (Link.IsOpenTubeFamily.sphereTube T i)) (Link.IsOpenTubeFamily.sphereTube T i)
  refine ⟨fun i => decide ¬P i, fun i => ?_, fun i j hij => disjoint_left.2 ?_, inferInstance⟩
  · by_cases hP : P i
    · rw [show Link.IsOpenTubeFamily.sphereTube (flippedTubes T fun i => decide ¬P i) i =
          Link.IsOpenTubeFamily.sphereTube T i from funext fun q => by
        simp [Link.IsOpenTubeFamily.sphereTube, Link.onSolidTorus, flippedTubes, hP]]
      exact hP
    · rw [show Link.IsOpenTubeFamily.sphereTube (flippedTubes T fun i => decide ¬P i) i =
          Link.IsOpenTubeFamily.sphereTube T i ∘ discConj from funext fun q => by
        simp [Link.IsOpenTubeFamily.sphereTube, Link.onSolidTorus, flippedTubes, hP]
        rfl]
      rw [show coreCircle (Link.IsOpenTubeFamily.sphereTube T i ∘ discConj) =
          coreCircle (Link.IsOpenTubeFamily.sphereTube T i) from congrArg range (funext fun z =>
        congrArg (Link.IsOpenTubeFamily.sphereTube T i) (Prod.ext rfl (map_zero Complex.conjCLE)))]
      exact (isOrientedTube_or_discConj (hT.isOpenEmbedding_sphereTube i)
        (hT.isLocalDiffeomorph_sphereTube i) rfl).resolve_left hP
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij ((hT.conjDiscs _).sphereTube_eq hq).1.symm

variable {F G : SpatialFramedLink}

/-- The tubes along framings may be squeezed into an open set about the cores and then twisted:
they are tubes with the framing numbers of the twisted link. -/
theorem exists_hasTubeFramings_fullTwist (k : ℤ)
    {j : Fin G.numComponents → Fin F.numComponents} (hj : Injective j) {O : Set R3}
    (hO : IsOpen O) (hOw : Disjoint O twistWall) (hmem : ∀ i t, F.curve (j i) t ∈ O)
    (hc : ∀ i t, G.curve i t = fullTwist k (F.curve (j i) t))
    (hf : ∀ i t, G.framing i t = fderiv ℝ (fullTwist k) (F.curve (j i) t) (F.framing (j i) t)) :
    ∃ T, F.toLink.HasTubeFramings T F.framingNumber ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (Link.IsOpenTubeFamily.sphereTube T) ∧
      (∀ i p, T (j i) p ∈ O) ∧
      G.toLink.HasTubeFramings (fun i p => fullTwist k (T (j i) p)) G.framingNumber := by
  classical
  obtain ⟨T₁, c, hc₀, hT₁, hvec⟩ := F.exists_hasTubeFramings_along
  choose d hd hthin using fun i => hT₁.1.exists_thin (j i) hO.isClosed_compl
    fun t => not_not_intro (hmem i t)
  let ρ : Fin F.numComponents → ℝ := Function.extend j d 1
  have hρ : ∀ l, 0 < ρ l := fun l => by
    by_cases hl : ∃ i, j i = l
    · obtain ⟨i, rfl⟩ := hl
      simpa [ρ, hj.extend_apply] using hd i
    · simp [ρ, Function.extend_apply' _ _ _ hl]
  set T := fun l (p : ℝ × ℂ) => T₁ l (p.1, squeeze (ρ l) p.2)
  have hT : F.toLink.HasTubeFramings T F.framingNumber := hT₁.shrink hρ
  have hin : ∀ i p, T (j i) p ∈ O := fun i p => not_not.1 (hthin i _ _
    (by simpa [ρ, hj.extend_apply] using norm_squeeze_lt (hd i) p.2))
  have hw : ∀ i p, T (j i) p ∉ twistWall := fun i p => disjoint_left.1 hOw (hin i p)
  obtain ⟨r, hr⟩ := exists_isFramedLinkTubes_flippedTubes hT.1
  have h₀ : G.toLink.HasTubeFramings (fun i p => fullTwist k (T (j i) p)) G.framingNumber := by
    refine Canon.Link.hasTubeFramings_of_hasPushOffLinking
      (isOpenTubeFamily_fullTwist hT.1 k hj hw hc) fun i => ?_
    rw [show Canon.Link.tubeVector (L := G.toLink) (fun i p => fullTwist k (T (j i) p)) i =
        fun t => (ρ (j i) * c) • G.framing i t from funext fun t => by
      rw [tubeVector_fullTwist hT.1 k hw, show Canon.Link.tubeVector T (j i) t = _ from
        hT₁.1.tubeVector_shrink hρ _ t, hvec, smul_smul, map_smul, hf]]
    exact (G.hasPushOffLinking_framingNumber i).smul_pos (mul_pos (hρ _) hc₀)
  exact ⟨_, hasTubeFramings_flippedTubes hT r, hr, fun i p => hin i _,
    hasTubeFramings_flippedTubes h₀ fun i => r (j i)⟩

variable {A B : SpatialFramedLink}

/-- Surgery on a unit circle framed `±1`: after an isotopy the other components have tubes off
the circle which a phased twist carries to the tubes of a gluing on the twisted link. -/
theorem exists_twisted_tubes (h : A.IsUnitCircleSurgery B) :
    ∃ (A₀ : SpatialFramedLink) (e : Option (Fin B.numComponents) ≃ Fin A₀.numComponents)
      (b : Bool) (α : ℂ → ℝ) (hα : ContDiff ℝ ∞ α) (δ : ℝ)
      (T : Fin A₀.numComponents → ℝ × ℂ → R3) (τ : Fin B.numComponents → ℝ × ℂ → R3),
      A.IsIsotopicUnoriented A₀ ∧ A₀.curve (e none) = HopfPair.horizontalCircle ∧
      A₀.framingNumber (e none) = twistFraming b ∧
      (∀ᶠ w in 𝓝 Complex.I, w / (‖w‖ : ℂ) * Complex.exp (α w * Complex.I) = 1) ∧ 0 < δ ∧
      A₀.toLink.HasTubeFramings T A₀.framingNumber ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (Link.IsOpenTubeFamily.sphereTube T) ∧
      (∀ k p, δ < ‖(toSphereThree (T (e (some k)) p)).wCoord‖) ∧
      (∀ k p, phasedTwist b hα (toSphereThree (T (e (some k)) p)) = toSphereThree (τ k p)) ∧
      B.toLink.HasTubeFramings τ B.framingNumber := by
  obtain ⟨e, ε, hε, hK, hn, hk⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, ε = twistFraming b :=
    hε.elim (fun h => ⟨true, by simp [h, twistFraming]⟩)
      fun h => ⟨false, by simp [h, twistFraming]⟩
  obtain ⟨r, g, hg, hother⟩ := exists_horizontal_reparam hK
  set A₀ := (A.reverseComponents r).reparameterised g (fun _ => 1) fun _ => one_pos
  let e₀ : Option (Fin B.numComponents) ≃ Fin A₀.numComponents := e
  have hvia := isIsotopicVia_reparameterised (A.reverseComponents r) g (fun _ => 1)
    fun _ => one_pos
  have hnum : A₀.framingNumber (e₀ none) = twistFraming b := by
    obtain ⟨φ, q, H, K⟩ := hvia
    exact (framingNumber_eq_of_isotopy _ φ q H K (e none)).trans
      ((A.framingNumber_reverseComponents r _).trans hn)
  have hsame : ∀ k t, A₀.curve (e₀ (some k)) t = A.curve (e (some k)) t ∧
      A₀.framing (e₀ (some k)) t = A.framing (e (some k)) t := fun k t => by
    obtain ⟨hr, hg'⟩ := hother _ (e.injective.ne (Option.some_ne_none k))
    constructor
    · show (if r (e (some k)) then A.curve (e (some k)) (-_) else A.curve (e (some k))
        ((g (e (some k))).toFun t)) = _
      simp [hr, hg', CircleReparam.id]
    · show (1 : ℝ) • (if r (e (some k)) then A.framing (e (some k)) (-_) else
        A.framing (e (some k)) ((g (e (some k))).toFun t)) = _
      simp [hr, hg', CircleReparam.id]
  let w : R3 → ℂ := fun p => (toSphereThree p).wCoord
  have hwc : Continuous w := SphereThree.continuous_wCoord.comp continuous_toSphereThree
  set S : Set ℂ := w '' ⋃ k, range (A.curve (e (some k)))
  have hS : IsCompact S := (isCompact_iUnion fun k => by
    rw [← (A.periodic _).image_Icc one_pos 0]
    exact isCompact_Icc.image (A.smooth _).continuous).image hwc
  have hmem : ∀ k t, w (A.curve (e (some k)) t) ∈ S := fun k t =>
    mem_image_of_mem _ (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hSW : Disjoint S wallTrace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hW
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    exact (hk k t).1 (wCoord_toSphereThree_mem_wallTrace_iff.1 hW)
  obtain ⟨α, hα, U, hN, hUo, hSU, hUW, -, hUeq⟩ :=
    exists_phasedTwist_eq_fullTwist b hS.isClosed hSW
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hS.isClosed.isOpen_compl.mem_nhds (x := (0 : ℂ)) fun h0 =>
      disjoint_left.1 hSW h0 ⟨by simp, by simp⟩)
  have hOw : Disjoint (w ⁻¹' (U ∩ {z | δ < ‖z‖})) twistWall := disjoint_left.2 fun p hp hW =>
    disjoint_left.1 hUW hp.1 (wCoord_toSphereThree_mem_wallTrace_iff.2 hW)
  obtain ⟨T, hT, hl, hin, hτ⟩ := exists_hasTubeFramings_fullTwist (F := A₀) (G := B)
    (-twistFraming b) (j := fun k => e₀ (some k)) (e₀.injective.comp (Option.some_injective _))
    ((hUo.inter (isOpen_lt continuous_const continuous_norm)).preimage hwc) hOw
    (fun k t => by
      rw [(hsame k t).1]
      exact ⟨hSU (hmem k t),
        not_le.1 fun hle => hball (mem_closedBall_zero_iff.2 hle) (hmem k t)⟩)
    (fun k t => by rw [(hsame k t).1]; exact (hk k t).2.1)
    fun k t => by rw [(hsame k t).1, (hsame k t).2]; exact (hk k t).2.2
  exact ⟨A₀, e₀, b, α, hα, δ, T, _, ⟨r, _, hvia⟩, funext hg, hnum, hN, hδ, hT, hl,
    fun k p => (hin k p).2, fun k p => hUeq _ (hin k p).1, hτ⟩

end BordismPresentation.Signature

end
