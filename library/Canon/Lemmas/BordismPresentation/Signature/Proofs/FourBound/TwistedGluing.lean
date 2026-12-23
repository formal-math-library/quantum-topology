/-
Surgery on a unit circle followed by surgery on the twisted link.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.TwistedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes

/-!
# A link with a framed unit circle is surgery in two stages

Surgery on the unit circle framed `±1` gives the three-sphere back by a phased twist; surgery on
the twisted link after it is surgery on the link with the circle.  The three gluings are those
whose traces R4 of the plan for the four-dimensional bordism classes compares.

## Main results

* `BordismPresentation.Signature.exists_twisted_gluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.CircleSurgery Canon.SpatialFramedLink
open Canon.Link (onSolidTorus onSolidTorus_tubeCover surjective_tubeCover tubeCover)
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The correction of the twist preserves orientation. -/
theorem isOrientationPreserving_phaseCorrection (b : Bool) {α : ℂ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hN : ∀ᶠ w in 𝓝 Complex.I, w / (‖w‖ : ℂ) * Complex.exp (α w * Complex.I) = 1) :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (phaseCorrection b hα) := fun q => by
  have hI : SphereThree.northPole.wCoord = Complex.I := by
    simp [SphereThree.northPole, SphereThree.wCoord, SphereThree.mk', Complex.ext_iff]
  have hw : SphereThree.northPole.wCoord ≠ 0 := hI ▸ Complex.I_ne_zero
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have : PreconnectedSpace SphereThree :=
    Subtype.preconnectedSpace (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hb : PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (phaseCorrection b hα) (SphereThree.ofCoordMap (twist b) SphereThree.northPole) :=
    PreservesOrientationAt.of_comp_right
      (preservesOrientationAt_twist b hw) (preservesOrientationAt_phasedTwist b hα hN hw)
      ((phaseCorrection b hα).mdifferentiable (by simp) _)
      ((isLocalDiffeomorphAt_twist b hw).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((phaseCorrection b hα).contMDiff y).of_le (by simp))
    (fun y _ => bijective_differential ((phaseCorrection b hα).isLocalDiffeomorph y) (by simp))
    (mem_univ _) hb (mem_univ q)

/-- The unit circle, the only component of the unlink of one component. -/
def circleIndex : Fin (Link.unlink 1).numComponents := ⟨0, Nat.zero_lt_one⟩

variable {A B : SpatialFramedLink}

/-- Surgery on a unit circle framed `±1` and the others, in two stages: after an isotopy, the
tubes of the other components are carried by the surgery of the circle, which gives the sphere
back, to tubes of the twisted link, and surgery on all is the composite. -/
theorem exists_twisted_gluing (h : A.IsUnitCircleSurgery B) :
    ∃ (A₀ : SpatialFramedLink) (b : Bool) (X : ClosedOrientedManifold 3)
      (e : Fin (Link.unlink 1).numComponents ⊕ Fin B.numComponents ≃ Fin A₀.numComponents)
      (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → R3)
      (σC : Fin (Link.unlink 1).numComponents → Circle × ℂ → SphereThree)
      (p : SphereThree → SphereThree) (T : Fin A₀.numComponents → ℝ × ℂ → R3)
      (τ : Fin B.numComponents → ℝ × ℂ → R3) (ψ : SphereThree → X.carrier)
      (σ : Fin B.numComponents → Circle × ℂ → X.carrier)
      (σA : Fin A₀.numComponents → Circle × ℂ → X.carrier),
      A.IsIsotopicUnoriented A₀ ∧
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
        (sphereTube C) σC p ∧
      B.toLink.HasTubeFramings τ B.framingNumber ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) X.orientation (sphereTube τ) σ ψ ∧
      A₀.toLink.HasTubeFramings T A₀.framingNumber ∧
      IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) X.orientation (sphereTube T) σA
        (ψ ∘ p) ∧
      (∀ i, sphereTube T (e (.inl i)) = sphereTube C i) ∧
      (∀ k, p ∘ sphereTube T (e (.inr k)) = sphereTube τ k) ∧
      (∀ i, σA (e (.inl i)) = ψ ∘ σC i) ∧ ∀ k, σA (e (.inr k)) = σ k := by
  classical
  obtain ⟨A₀, e, b, α, hα, δ, T₀, τ, hA, hnone, hnum, hN, hδ, hT₀, hl₀, hfar, hpt, hτ⟩ :=
    exists_twisted_tubes h
  -- the circle, with tubes near it
  have hQc : IsClosed {q : SphereThree | δ ≤ ‖q.wCoord‖} :=
    isClosed_le continuous_const SphereThree.continuous_wCoord.norm
  have hQd : Disjoint {q : SphereThree | δ ≤ ‖q.wCoord‖} (Link.unlink 1).sphereImage := by
    rw [sphereImage_unlink_one]
    exact disjoint_left.2 fun q (hq : δ ≤ _) (hq' : q.wCoord = 0) => by
      rw [hq', norm_zero] at hq
      linarith
  have hC₀ : (Link.unlink 1).HasTubeFramings (fun _ => circleTube (twistFraming b))
      fun _ => twistFraming b := ⟨isOpenTubeFamily_circleTube _, fun i => by
    obtain rfl : i = circleIndex := Subsingleton.elim (α := Fin 1) _ _
    simp only [circleIndex, curve_unlink_one]
    exact linkingNumber_circleTube (by cases b <;> simp [twistFraming])⟩
  obtain ⟨C, SC, hC, gC, hlC, hCQ⟩ := ((isSurgeryGluing_twist b).comp_diffeomorph
    (phaseCorrection b hα) (isOrientationPreserving_phaseCorrection b hα hN)
    ).exists_oriented_avoiding hC₀ hQc hQd
  have gCf := gC.isFramedSurgeryGluing hlC
  have hnear : ∀ i q, ‖(sphereTube C i q).wCoord‖ < δ := fun i q =>
    not_le.1 fun hq => disjoint_left.1 (hCQ i) (mem_range_self q) hq
  have hfar' : ∀ k q, δ < ‖(sphereTube T₀ (e (some k)) q).wCoord‖ := fun k q => by
    obtain ⟨x, rfl⟩ := surjective_tubeCover q
    rw [show sphereTube T₀ (e (some k)) (tubeCover x) = toSphereThree (T₀ (e (some k)) x) from
      congrArg toSphereThree (onSolidTorus_tubeCover (hT₀.1.periodic _) x)]
    exact hfar k x
  -- the tubes of all components
  let T : Fin A₀.numComponents → ℝ × ℂ → R3 := fun i =>
    (e.symm i).elim (C circleIndex) fun k => T₀ (e (some k))
  have hTn : T (e none) = C circleIndex := by simp [T]
  have hTk : ∀ k, T (e (some k)) = T₀ (e (some k)) := fun k => by simp [T]
  have hsn : sphereTube T (e none) = sphereTube C circleIndex := funext fun q => by
    simp only [sphereTube, comp_apply, hTn]
  have hsk : ∀ k, sphereTube T (e (some k)) = sphereTube T₀ (e (some k)) := fun k =>
    funext fun q => by simp only [sphereTube, comp_apply, hTk]
  have hdist : ∀ k p q, C circleIndex p ≠ T₀ (e (some k)) q := fun k p q hpq => by
    have h₁ := hnear circleIndex (tubeCover p)
    rw [show sphereTube C circleIndex (tubeCover p) = toSphereThree (C circleIndex p) from
      congrArg toSphereThree (onSolidTorus_tubeCover (hC.1.periodic _) p), hpq] at h₁
    exact (hfar k q).not_gt h₁
  have hO : A₀.toLink.IsOpenTubeFamily T :=
    { smooth := fun i => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        exacts [hTn ▸ hC.1.smooth _, hTk k ▸ hT₀.1.smooth _]
      periodic := fun i t z => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        exacts [hTn ▸ hC.1.periodic _ t z, hTk k ▸ hT₀.1.periodic _ t z]
      deriv_bijective := fun i p => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        exacts [hTn ▸ hC.1.deriv_bijective _ p, hTk k ▸ hT₀.1.deriv_bijective _ p]
      eq_imp := fun i j p q hpq => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i <;> obtain ⟨_ | l, rfl⟩ := e.surjective j <;>
          simp only [hTn, hTk] at hpq
        exacts [⟨rfl, (hC.1.eq_imp _ _ p q hpq).2⟩, (hdist l p q hpq).elim,
          (hdist k q p hpq.symm).elim, hT₀.1.eq_imp _ _ p q hpq]
      core := fun i t => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i
        · rw [hTn, hnone, hC.1.core, ← curve_unlink_one]
          rfl
        · rw [hTk, hT₀.1.core] }
  have hT : A₀.toLink.HasTubeFramings T A₀.framingNumber := ⟨hO, fun i => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    · simp only [hTn, hnone, hnum]
      have hc := hC.2 circleIndex
      simp only [circleIndex, curve_unlink_one] at hc ⊢
      exact hc
    · simp only [hTk]
      exact hT₀.2 _⟩
  -- the two stages and their composite
  let u : Fin (Link.unlink 1).numComponents ⊕ Fin B.numComponents ≃ Fin A₀.numComponents :=
    { toFun := Sum.elim (fun _ => e none) fun k => e (some k)
      invFun := fun i => (e.symm i).elim (.inl circleIndex) .inr
      left_inv := fun x => by
        rcases x with i | k
        · obtain rfl : i = circleIndex := Subsingleton.elim (α := Fin 1) _ _
          simp
        · simp
      right_inv := fun i => by
        obtain ⟨_ | k, rfl⟩ := e.surjective i <;> simp }
  have hux : ∀ x, sphereTube T (u x) =
      Sum.elim (sphereTube C) (fun k => sphereTube T₀ (e (some k))) x := by
    rintro (i | k)
    · obtain rfl : i = circleIndex := Subsingleton.elim (α := Fin 1) _ _
      exact hsn
    · exact hsk k
  have hlink : IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (Sum.elim (sphereTube C) fun k => sphereTube T₀ (e (some k))) := by
    refine ⟨?_, ?_, inferInstance⟩
    · rintro (i | k)
      exacts [hlC.tube i, hl₀.tube _]
    · rintro (i | k) (j | l) hne
      · exact hlC.disjoint fun h => hne (congrArg _ h)
      · exact disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => by
          simp only [Sum.elim_inl, Sum.elim_inr] at hp hq
          have h₁ := hnear i p
          rw [hp] at h₁
          have h₂ := hfar' l q
          rw [hq] at h₂
          linarith
      · exact disjoint_left.2 fun x ⟨q, hq⟩ ⟨p, hp⟩ => by
          simp only [Sum.elim_inl, Sum.elim_inr] at hp hq
          have h₁ := hnear j p
          rw [hp] at h₁
          have h₂ := hfar' k q
          rw [hq] at h₂
          linarith
      · exact hl₀.disjoint fun h => hne (congrArg _ (Option.some_injective _ (e.injective h)))
  have hcarry : ∀ k, phasedTwist b hα ∘ sphereTube T₀ (e (some k)) = sphereTube τ k := fun k =>
    funext fun q => by
      obtain ⟨x, rfl⟩ := surjective_tubeCover q
      simp only [sphereTube, comp_apply, onSolidTorus_tubeCover (hT₀.1.periodic _),
        onSolidTorus_tubeCover (hτ.1.periodic _)]
      exact hpt k x
  have hsub : ∀ k, range (sphereTube T₀ (e (some k))) ⊆ {q | q.wCoord ≠ 0} := by
    rintro k _ ⟨q, rfl⟩ (hq : _ = (0 : ℂ))
    have h₂ := hfar' k q
    rw [hq, norm_zero] at h₂
    linarith
  have hlτ : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ) := by
    refine ⟨fun k => ?_, fun k l hkl => ?_, inferInstance⟩
    · rw [← hcarry k]
      exact (hl₀.tube _).comp_of_subset (hsub k) (injOn_phasedTwist b hα)
        (fun _ hq => isLocalDiffeomorphAt_phasedTwist b hα hq)
        fun _ hq => preservesOrientationAt_phasedTwist b hα hN hq
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hkl (hτ.1.sphereTube_eq hq).1.symm
  obtain ⟨X, ψ, σ, gB⟩ := hτ.1.exists_isSurgeryGluing
  have gBf := gB.isFramedSurgeryGluing hlτ
  have h₂ : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) X.orientation
      (fun k => (phaseCorrection b hα ∘ SphereThree.ofCoordMap (twist b)) ∘
        sphereTube T₀ (e (some k))) (fun k => onSolidTorus (σ k)) ψ := by
    rw [show (fun k => (phaseCorrection b hα ∘ SphereThree.ofCoordMap (twist b)) ∘
      sphereTube T₀ (e (some k))) = sphereTube τ from funext hcarry]
    exact gBf
  have hall := (gCf.combine hlink h₂).reindex u.symm
  refine ⟨A₀, b, X, u, C, _, phasedTwist b hα, T, τ, ψ, fun k => onSolidTorus (σ k),
    fun i => Sum.elim (fun a => ψ ∘ onSolidTorus (SC a)) (fun k => onSolidTorus (σ k)) (u.symm i),
    hA, hC, gCf, hτ, gBf, hT, ?_,
    fun i => hux (.inl i), fun k => ?_, fun i => ?_, fun k => ?_⟩
  · rw [show sphereTube T = fun i => Sum.elim (sphereTube C)
      (fun k => sphereTube T₀ (e (some k))) (u.symm i) from funext fun i => by
        rw [← hux, u.apply_symm_apply]]
    exact hall
  · rw [hux]
    exact hcarry k
  · simp
  · simp

end BordismPresentation.Signature

end
