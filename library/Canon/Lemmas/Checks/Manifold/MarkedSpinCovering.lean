/-
Spin structures in rigid form are double coverings of the frame bundle with marked points.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherNotions.SpinReduction.Frames
import Canon.Manifold.RigidSpinStructure
import Canon.Manifold.SpinCovering
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Marked double coverings of the frame bundle

Let `π` be a double covering of the bundle of positive frames of an oriented manifold with one
point marked over every frame.  A path of frames has the sign `1` when its lift from a marked point
ends at a marked point and the sign `-1` otherwise.  When no rotation loop lifts to a closed curve,
these signs are a spin structure in rigid form (`Manifold.RigidSpinStructure`).  Every spin
structure in rigid form arises so, and two of them are related by
`Manifold.RigidSpinStructure.IsPullback` along the identity relative to a set `A` of frames exactly
when the double coverings are isomorphic by an isomorphism that carries the marked points over `A`
to the marked points.

## Main definition

* `Checks.MarkedSpinCovering.IsCoveringOf π s q`: the double covering `π` with the marked points
  `s` gives the signs `q`.

## Main results

* `Checks.MarkedSpinCovering.existsUnique_of_isDoubleCovering`
* `Checks.MarkedSpinCovering.exists_isCoveringOf`
* `Checks.MarkedSpinCovering.isPullback_id_iff`
-/

open Manifold Module Set Topology
open scoped Manifold

noncomputable section

namespace Checks.MarkedSpinCovering

section Signs

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {π : P → X}

/-- The signs act on a double covering, `-1` by exchanging the two points of each fibre. -/
@[reducible]
def signAction (h : IsDoubleCovering π) : MulAction ℤˣ P where
  smul u y := if u = 1 then y else h.sheetSwap y
  one_smul _ := if_pos rfl
  mul_smul u v y := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    show (if u * v = 1 then y else h.sheetSwap y) =
      if u = 1 then (if v = 1 then y else h.sheetSwap y)
        else h.sheetSwap (if v = 1 then y else h.sheetSwap y)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, one_mul, if_true, hne, if_false]
    rw [neg_mul_neg, one_mul, if_pos rfl]
    exact (h.otherPoint_otherPoint y).symm

/-- A double covering is the quotient by the action of the signs. -/
theorem isQuotientCoveringMap (h : IsDoubleCovering π) :
    letI := signAction h
    IsQuotientCoveringMap π ℤˣ := by
  let _ := signAction h
  have hone : ∀ y : P, (1 : ℤˣ) • y = y := one_smul _
  have hneg : ∀ y : P, (-1 : ℤˣ) • y = h.otherPoint y := fun y => if_neg (by decide)
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).2
    ⟨h.1, fun x => ?_, ⟨fun u => ?_⟩, ⟨?_⟩, ?_⟩
  · exact Set.nonempty_of_ncard_ne_zero (h.2 x ▸ two_ne_zero)
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact continuous_id.congr fun y => (hone y).symm
    · exact h.continuous_otherPoint.congr fun y => (hneg y).symm
  · intro u v y huv
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · rfl
    · exact absurd ((hone y).symm.trans (huv.trans (hneg y))).symm (h.otherPoint_ne y)
    · exact absurd ((hneg y).symm.trans (huv.trans (hone y))) (h.otherPoint_ne y)
    · rfl
  · intro y y'
    constructor
    · intro e
      by_cases hy : y = y'
      · exact ⟨1, (hone y').trans hy.symm⟩
      · refine ⟨-1, (hneg y').trans ?_⟩
        exact Set.eq_of_ne_of_ncard_preimage_eq_two h.2 (h.otherPoint_ne y') (h.apply_otherPoint y')
          hy e
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact congrArg π (hone y')
      · exact (congrArg π (hneg y')).trans (h.apply_otherPoint y')

/-- The sign of a path in a double covering with marked points is `1` exactly when its lift from a
marked point ends at a marked point. -/
theorem pathTransport_eq_one_iff (h : IsDoubleCovering π) {s : X → P} (hs : ∀ x, π (s x) = x)
    {x y : X} (γ : Path x y) {Γ : unitInterval → P} (hΓ : Continuous Γ) (hΓγ : ∀ t, π (Γ t) = γ t)
    (h0 : Γ 0 = s x) :
    letI := signAction h
    ((isQuotientCoveringMap h).pathTransport fun x => ⟨s x, hs x⟩).toFun γ = 1 ↔ Γ 1 = s y := by
  let _ := signAction h
  let S : ∀ x, π ⁻¹' {x} := fun x => ⟨s x, hs x⟩
  have h1 := (isQuotientCoveringMap h).pathTransport_smul S γ
  rw [h.1.monodromy_mk_eq_of_lift γ (S x) hΓ hΓγ h0] at h1
  constructor
  · intro h2
    rw [← h1, h2]
    exact one_smul _ _
  · intro h2
    refine (Int.units_eq_one_or _).resolve_right fun h3 => h.otherPoint_ne (s y) ?_
    rw [h3] at h1
    exact h1.trans h2

end Signs

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
  {π : P → OrientedFrameBundle o} {s : OrientedFrameBundle o → P}
  {π' : P' → OrientedFrameBundle o} {s' : OrientedFrameBundle o → P'} {q q' : RigidSpinStructure o}

/-- The double covering `π` of the frame bundle, with the point `s p` marked over every frame `p`,
**gives the signs** `q`: the lift of a path of frames which starts at a marked point ends at a
marked point exactly when the path has the sign `1`. -/
structure IsCoveringOf (π : P → OrientedFrameBundle o) (s : OrientedFrameBundle o → P)
    (q : RigidSpinStructure o) : Prop where
  /-- The map is a double covering. -/
  isDoubleCovering : IsDoubleCovering π
  /-- The marked point lies over its frame. -/
  apply_marked : ∀ p, π (s p) = p
  /-- The signs tell where the lifts of paths end. -/
  toFun_eq_one_iff : ∀ {p₁ p₂ : OrientedFrameBundle o} (γ : Path p₁ p₂) (Γ : C(unitInterval, P)),
    (∀ t, π (Γ t) = γ t) → Γ 0 = s p₁ → (q.toFun γ = 1 ↔ Γ 1 = s p₂)

/-- The signs are the transport of the covering as a quotient by the signs. -/
theorem IsCoveringOf.pathTransport_toFun (h : IsCoveringOf π s q) {p₁ p₂ : OrientedFrameBundle o}
    (γ : Path p₁ p₂) :
    letI := signAction h.1
    ((isQuotientCoveringMap h.1).pathTransport fun p => ⟨s p, h.2 p⟩).toFun γ = q.toFun γ := by
  let _ := signAction h.1
  have h0 : (γ : C(unitInterval, OrientedFrameBundle o)) 0 = π (s p₁) :=
    γ.source.trans (h.2 p₁).symm
  let Γ := h.1.1.liftPath γ (s p₁) h0
  have h1 := pathTransport_eq_one_iff h.1 h.2 γ Γ.continuous
    (fun t => congrFun (h.1.1.liftPath_lifts γ (s p₁) h0) t) (h.1.1.liftPath_zero γ (s p₁) h0)
  have h2 := h.toFun_eq_one_iff γ Γ
    (fun t => congrFun (h.1.1.liftPath_lifts γ (s p₁) h0) t) (h.1.1.liftPath_zero γ (s p₁) h0)
  have h3 := h1.trans h2.symm
  rcases Int.units_eq_one_or (q.toFun γ) with e | e
  · rw [e]
    exact h3.2 e
  · rw [e]
    refine (Int.units_eq_one_or _).resolve_left fun h4 => ?_
    have h5 := h3.1 h4
    rw [e] at h5
    exact absurd h5 (by decide)

/-- **A double covering of the frame bundle with marked points gives exactly one spin structure in
rigid form**, if no rotation loop lifts to a closed curve. -/
theorem existsUnique_of_isDoubleCovering (hπ : IsDoubleCovering π) (hs : ∀ p, π (s p) = p)
    (hrot : ∀ (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j) (ℓ : C(Circle, P)),
      ¬ ∀ z, π (ℓ z) = OrientedFrameBundle.rotationLoop p i j h z) :
    ∃! q : RigidSpinStructure o, IsCoveringOf π s q := by
  let _ := signAction hπ
  let τ := (isQuotientCoveringMap hπ).pathTransport fun p => ⟨s p, hs p⟩
  refine ⟨⟨τ.toFun, τ.map_homotopic, τ.map_trans, fun p i j h => ?_⟩,
    ⟨hπ, hs, fun γ Γ hΓ h0 => pathTransport_eq_one_iff hπ hs γ Γ.continuous hΓ h0⟩,
    fun q hq => ?_⟩
  · refine (Int.units_eq_one_or _).resolve_left fun h1 => ?_
    set ℓ := OrientedFrameBundle.rotationLoop p i j h
    have h0 : (FundamentalGroup.circleLoop ℓ : C(unitInterval, OrientedFrameBundle o)) 0 =
        π (s (ℓ 1)) := (FundamentalGroup.circleLoop ℓ).source.trans (hs _).symm
    have hlift := hπ.1.liftPath_lifts (FundamentalGroup.circleLoop ℓ) (s (ℓ 1)) h0
    let Γ : Path (s (ℓ 1)) (s (ℓ 1)) :=
      { toContinuousMap := hπ.1.liftPath (FundamentalGroup.circleLoop ℓ) (s (ℓ 1)) h0
        source' := hπ.1.liftPath_zero _ _ h0
        target' := (pathTransport_eq_one_iff hπ hs (FundamentalGroup.circleLoop ℓ)
          (hπ.1.liftPath (FundamentalGroup.circleLoop ℓ) (s (ℓ 1)) h0).continuous
          (fun t => congrFun hlift t) (hπ.1.liftPath_zero _ _ h0)).1 h1 }
    obtain ⟨m, hm⟩ := FundamentalGroup.exists_circleMap Γ
    refine hrot p i j h m fun z => ?_
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    rw [hm]
    exact congrFun hlift t
  · have e : @RigidSpinStructure.toFun _ _ _ _ _ _ _ _ _ _ _ q =
        @PathTransport.toFun _ _ _ _ τ := by
      funext p₁ p₂ γ
      exact (hq.pathTransport_toFun γ).symm
    cases q
    cases e
    rfl

/-- **Every spin structure in rigid form is given by a double covering with marked points**: the
covering whose points over a frame are the two signs, with the sign `1` marked. -/
theorem exists_isCoveringOf (q : RigidSpinStructure o) :
    ∃ (P : Type (max u v)) (_ : TopologicalSpace P) (π : P → OrientedFrameBundle o)
      (s : OrientedFrameBundle o → P), IsCoveringOf π s q := by
  let τ : PathTransport (OrientedFrameBundle o) ℤˣ := ⟨q.toFun, q.map_trans, q.map_homotopic⟩
  have hX := FurtherNotions.SpinReduction.semilocallySimplyConnected_orientedFrames o
  have := FurtherNotions.SpinReduction.locallyPathConnectedSpace_orientedFrames o
  have hcov := (PathTransport.Cover.isQuotientCoveringMap_base (τ := τ) hX).isCoveringMap
  refine ⟨τ.Cover, inferInstance, PathTransport.Cover.base, fun p => ⟨p, 1⟩, ⟨hcov, fun p => ?_⟩,
    fun _ => rfl, fun {p₁ p₂} γ Γ hΓ h0 => ?_⟩
  · refine Set.ncard_eq_two.2 ⟨⟨p, 1⟩, ⟨p, -1⟩, fun h => ?_, Set.ext fun y => ⟨fun h => ?_, ?_⟩⟩
    · exact absurd (show (1 : ℤˣ) = -1 from congrArg PathTransport.Cover.fiber h) (by decide)
    · rcases Int.units_eq_one_or y.fiber with h1 | h1
      · exact Or.inl (PathTransport.Cover.ext h h1)
      · exact Or.inr (PathTransport.Cover.ext h h1)
    · rintro (rfl | rfl) <;> rfl
  · have h1 := PathTransport.Cover.monodromy_mk (τ := τ) hX γ ⟨⟨p₁, 1⟩, rfl⟩
    rw [hcov.monodromy_mk_eq_of_lift γ _ Γ.continuous hΓ h0, one_mul] at h1
    rw [h1]
    exact ⟨fun h => congrArg (PathTransport.Cover.mk p₂) h,
      fun h => congrArg PathTransport.Cover.fiber h⟩

/-- **Pull-backs along the identity are isomorphisms of double coverings.**  Two spin structures in
rigid form are related by `Manifold.RigidSpinStructure.IsPullback` along the identity relative to
the frames in `A` exactly when their double coverings are isomorphic by an isomorphism that carries
the marked points over the frames in `A` to the marked points. -/
theorem isPullback_id_iff (h : IsCoveringOf π s q) (h' : IsCoveringOf π' s' q')
    (A : Set (OrientedFrameBundle o)) :
    q.IsPullback id q' A ↔
      ∃ e : P ≃ₜ P', (∀ y, π' (e y) = π y) ∧ ∀ p ∈ A, e (s p) = s' p := by
  let _ := signAction h.1
  let _ := signAction h'.1
  have hp := isQuotientCoveringMap h.1
  have hp' := isQuotientCoveringMap h'.1
  let S : ∀ p, π ⁻¹' {p} := fun p => ⟨s p, h.2 p⟩
  let S' : ∀ p, π' ⁻¹' {p} := fun p => ⟨s' p, h'.2 p⟩
  constructor
  · rintro ⟨k, hk, hq⟩
    have := FurtherNotions.SpinReduction.locallyPathConnectedSpace_orientedFrames o
    let T : ∀ p, π' ⁻¹' {p} := fun p => ⟨k p • s' p, (hp'.map_smul _).trans (h'.2 p)⟩
    have hT : ∀ p, hp'.fiberEquivGroup (S' p) (T p) = k p := fun p =>
      (hp'.fiberEquivGroup_eq_iff _ _ _).2 rfl
    obtain ⟨φ, h1, h2, -, h3⟩ := hp.exists_isHomeomorph_of_pathTransport_eq hp' S T
      fun p₁ p₂ γ => by
        obtain ⟨p₁', p₂', γ', hi, hv⟩ := hq p₁ p₂ γ
        have he : ∀ t, γ' t = γ t := fun t => Subtype.ext (Prod.ext (hi t).1 (funext fun i => by
          rw [(hi t).2 i, tangentMap_id]; rfl))
        obtain rfl : p₁' = p₁ := γ'.source.symm.trans ((he 0).trans γ.source)
        obtain rfl : p₂' = p₂ := γ'.target.symm.trans ((he 1).trans γ.target)
        rw [hp'.pathTransport_eq_gauge S' T, PathTransport.gauge_toFun, hT, hT, inv_inv,
          Int.units_inv_eq_self]
        exact (h.pathTransport_toFun γ).trans (hv.trans
          (by rw [Path.ext (funext he), h'.pathTransport_toFun γ]))
    refine ⟨h1.homeomorph, h2, fun p hpA => (h3 p).trans ?_⟩
    show k p • s' p = s' p
    rw [hk p hpA, one_smul]
  · rintro ⟨e, he, heA⟩
    have hG : ∀ (u : ℤˣ) (y : P), e (u • y) = u • e y := by
      intro u y
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [one_smul, one_smul]
      · exact Set.eq_of_ne_of_ncard_preimage_eq_two h'.1.2
          (fun h1 => h.1.otherPoint_ne y (e.injective h1))
          ((he _).trans ((h.1.apply_otherPoint y).trans (he y).symm))
          (h'.1.otherPoint_ne (e y)) (h'.1.apply_otherPoint (e y))
    let T : ∀ p, π' ⁻¹' {p} := fun p => ⟨e (s p), (he _).trans (h.2 p)⟩
    refine ⟨fun p => hp'.fiberEquivGroup (S' p) (T p), fun p hpA =>
      (hp'.fiberEquivGroup_eq_iff _ _ _).2 ((heA p hpA).trans (one_smul _ _).symm),
      fun p₁ p₂ γ => ⟨p₁, p₂, γ, fun t => ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩, ?_⟩⟩
    have h1 := congrArg (fun τ => τ.toFun γ)
      ((hp.pathTransport_comp_eq hp' e.continuous he hG S).symm.trans
        (hp'.pathTransport_eq_gauge S' T))
    simp only [PathTransport.gauge_toFun, Int.units_inv_eq_self] at h1
    exact (h.pathTransport_toFun γ).symm.trans (h1.trans (by rw [h'.pathTransport_toFun γ]))

end Checks.MarkedSpinCovering
