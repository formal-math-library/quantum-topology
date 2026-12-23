/-
Maps of the slab made of several maps of the directions, switched at given times.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ImageCobordism
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.ComplementCircleMap

/-!
# Switched maps of the slab

Two open sets of space times time are matched by maps inverse to each other that keep the time.
Two such matchings that agree on an open set are switched at a time: the first is taken below it
and the second above, the agreement covering the time of the switch.  A map of the directions
matches open sets of the slab, and a tower of such maps, switched one after the other, moves a
cobordism to the empty link to a cobordism.

## Main definitions

* `FarFloer.HaydenSundberg.IsMatchedMap`: the matching.
* `FarFloer.HaydenSundberg.switchMap`, `FarFloer.HaydenSundberg.switchDomain`: the switch.
* `FarFloer.HaydenSundberg.directionMap`, `FarFloer.HaydenSundberg.directionDomain`: a map of the
  directions on the slab.

## Main results

* `FarFloer.HaydenSundberg.IsMatchedMap.switch`;
* `FarFloer.HaydenSundberg.isMatchedMap_directionMap`;
* `FarFloer.HaydenSundberg.IsMatchedMap.exists_imageCobordism`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Maps inverse to each other between open sets of space times time that keep the time. -/
structure IsMatchedMap (U W : Set (E3 × ℝ)) (Φ Ψ : E3 × ℝ → E3 × ℝ) : Prop where
  isOpen : IsOpen U
  isOpen' : IsOpen W
  contDiffOn : ContDiffOn ℝ ∞ Φ U
  contDiffOn' : ContDiffOn ℝ ∞ Ψ W
  mapsTo : MapsTo Φ U W
  mapsTo' : MapsTo Ψ W U
  leftInvOn : LeftInvOn Ψ Φ U
  rightInvOn : LeftInvOn Φ Ψ W
  time : ∀ p ∈ U, (Φ p).2 = p.2

namespace IsMatchedMap

variable {U W U₁ W₁ A B : Set (E3 × ℝ)} {Φ Ψ Φ₁ Ψ₁ : E3 × ℝ → E3 × ℝ}

/-- The conditions are symmetric. -/
theorem symm (h : IsMatchedMap U W Φ Ψ) : IsMatchedMap W U Ψ Φ :=
  ⟨h.isOpen', h.isOpen, h.contDiffOn', h.contDiffOn, h.mapsTo', h.mapsTo, h.rightInvOn,
    h.leftInvOn, fun p hp => by rw [← h.time _ (h.mapsTo' hp), h.rightInvOn hp]⟩

/-- The identity matches an open set with itself. -/
theorem refl (hU : IsOpen U) : IsMatchedMap U U id id :=
  ⟨hU, hU, contDiffOn_id, contDiffOn_id, mapsTo_id U, mapsTo_id U, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

end IsMatchedMap

/-- The map `Φ` up to the time `τ` and the map `Φ₁` after it. -/
def switchMap (τ : ℝ) (Φ Φ₁ : E3 × ℝ → E3 × ℝ) (p : E3 × ℝ) : E3 × ℝ :=
  if τ < p.2 then Φ₁ p else Φ p

/-- The set `U` below the time `τ`, `U₁` above it, and the set `A` of agreement. -/
def switchDomain (τ : ℝ) (U U₁ A : Set (E3 × ℝ)) : Set (E3 × ℝ) :=
  (U ∩ {p | p.2 < τ}) ∪ (U ∩ U₁ ∩ A) ∪ (U₁ ∩ {p | τ < p.2})

namespace IsMatchedMap

variable {U W U₁ W₁ A B : Set (E3 × ℝ)} {Φ Ψ Φ₁ Ψ₁ : E3 × ℝ → E3 × ℝ}

/-- A switched map on the agreement. -/
theorem switchMap_of_mem (hA : EqOn Φ₁ Φ (U ∩ U₁ ∩ A)) (τ : ℝ) {p : E3 × ℝ}
    (hp : p ∈ U ∩ U₁ ∩ A) : switchMap τ Φ Φ₁ p = Φ p := by
  rw [switchMap]
  split_ifs
  exacts [hA hp, rfl]

/-- **Two matchings that agree on an open set are switched at a time.** -/
theorem switch (h : IsMatchedMap U W Φ Ψ) (h₁ : IsMatchedMap U₁ W₁ Φ₁ Ψ₁) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : ∀ p ∈ U ∩ U₁ ∩ A, Φ₁ p = Φ p ∧ Φ p ∈ B)
    (hBA : ∀ q ∈ W ∩ W₁ ∩ B, Ψ₁ q = Ψ q ∧ Ψ q ∈ A) (τ : ℝ) :
    IsMatchedMap (switchDomain τ U U₁ A) (switchDomain τ W W₁ B) (switchMap τ Φ Φ₁)
      (switchMap τ Ψ Ψ₁) := by
  -- one direction suffices
  suffices key : ∀ {U W U₁ W₁ A B : Set (E3 × ℝ)} {Φ Ψ Φ₁ Ψ₁ : E3 × ℝ → E3 × ℝ},
      IsMatchedMap U W Φ Ψ → IsMatchedMap U₁ W₁ Φ₁ Ψ₁ → IsOpen A →
      (∀ p ∈ U ∩ U₁ ∩ A, Φ₁ p = Φ p ∧ Φ p ∈ B) → (∀ q ∈ W ∩ W₁ ∩ B, Ψ₁ q = Ψ q ∧ Ψ q ∈ A) →
      IsOpen (switchDomain τ U U₁ A) ∧
      ContDiffOn ℝ ∞ (switchMap τ Φ Φ₁) (switchDomain τ U U₁ A) ∧
      ∀ p ∈ switchDomain τ U U₁ A, switchMap τ Φ Φ₁ p ∈ switchDomain τ W W₁ B ∧
        switchMap τ Ψ Ψ₁ (switchMap τ Φ Φ₁ p) = p ∧ (switchMap τ Φ Φ₁ p).2 = p.2 by
    obtain ⟨o, s, m⟩ := key h h₁ hA hAB hBA
    obtain ⟨o', s', m'⟩ := key h.symm h₁.symm hB hBA hAB
    exact ⟨o, o', s, s', fun p hp => (m p hp).1, fun p hp => (m' p hp).1, fun p hp => (m p hp).2.1,
      fun p hp => (m' p hp).2.1, fun p hp => (m p hp).2.2⟩
  intro U W U₁ W₁ A B Φ Ψ Φ₁ Ψ₁ h h₁ hA hAB hBA
  have hlt : IsOpen {p : E3 × ℝ | p.2 < τ} := isOpen_lt continuous_snd continuous_const
  have hgt : IsOpen {p : E3 × ℝ | τ < p.2} := isOpen_lt continuous_const continuous_snd
  have hAo : IsOpen (U ∩ U₁ ∩ A) := (h.isOpen.inter h₁.isOpen).inter hA
  refine ⟨((h.isOpen.inter hlt).union hAo).union (h₁.isOpen.inter hgt), fun p hp => ?_,
    fun p hp => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases hp with (⟨hp, hτ⟩ | hp) | ⟨hp, hτ⟩
    · refine (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [hlt.mem_nhds hτ] with z hz
      exact if_neg (not_lt.2 (le_of_lt hz))
    · refine (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp.1.1)).congr_of_eventuallyEq ?_
      filter_upwards [hAo.mem_nhds hp] with z hz
      exact switchMap_of_mem (fun x hx => (hAB x hx).1) τ hz
    · refine (h₁.contDiffOn.contDiffAt (h₁.isOpen.mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [hgt.mem_nhds hτ] with z hz
      exact if_pos hz
  · rcases hp with (⟨hp, hτ : p.2 < τ⟩ | hp) | ⟨hp, hτ : τ < p.2⟩
    · rw [switchMap, switchMap, if_neg (not_lt.2 hτ.le), h.time p hp, if_neg (not_lt.2 hτ.le)]
      exact ⟨Or.inl (Or.inl ⟨h.mapsTo hp, show (Φ p).2 < τ by rwa [h.time p hp]⟩),
        h.leftInvOn hp, rfl⟩
    · obtain ⟨e, hpB⟩ := hAB p hp
      have hW : Φ p ∈ W ∩ W₁ ∩ B := ⟨⟨h.mapsTo hp.1.1, e ▸ h₁.mapsTo hp.1.2⟩, hpB⟩
      rw [switchMap_of_mem (fun x hx => (hAB x hx).1) τ hp,
        switchMap_of_mem (fun x hx => (hBA x hx).1) τ hW]
      exact ⟨Or.inl (Or.inr hW), h.leftInvOn hp.1.1, h.time p hp.1.1⟩
    · rw [switchMap, switchMap, if_pos hτ, h₁.time p hp, if_pos hτ]
      exact ⟨Or.inr ⟨h₁.mapsTo hp, show τ < (Φ₁ p).2 by rwa [h₁.time p hp]⟩, h₁.leftInvOn hp, rfl⟩

variable {L : Link 𝓘(ℝ, E3) E3 1} {E : Link 𝓘(ℝ, E3) E3 0}

/-- **The image of a cobordism to the empty link under a matched map** that is the identity near
the bottom; a map of the ball that follows it carries the one surface to the other. -/
theorem exists_imageCobordism (h : IsMatchedMap U W Φ Ψ) (C : LinkCobordism L E)
    (hC : C.carrier ⊆ U) {τ : ℝ} (hτ : 0 < τ) (hbot : ∀ p ∈ U, p.2 < τ → Φ p = p) :
    ∃ C' : LinkCobordism L E, C'.carrier = Φ '' C.carrier ∧ C'.surface = Φ '' C.surface ∧
      ContinuousOn Φ C.surface ∧ ∀ F : E4 → E4,
        (∀ p ∈ C.surface, F (slabToBall p) = slabToBall (Φ p)) →
        C'.ballSurface = F '' C.ballSurface := by
  obtain ⟨ε, hε, ht⟩ := C.top'
  have htop : ∀ p ∈ C.carrier, p.2 ≤ 1 - ε := fun p hp => le_of_not_gt fun h => by
    obtain ⟨i, -⟩ := mem_iUnion.1 (((ht p.2 h).1 p.1).1 hp)
    exact i.elim0
  have hU : IsOpen (U ∩ {p : E3 × ℝ | p.2 < 1 - ε / 2}) :=
    h.isOpen.inter (isOpen_lt continuous_snd continuous_const)
  have hW : IsOpen (W ∩ {p : E3 × ℝ | p.2 < 1 - ε / 2}) :=
    h.isOpen'.inter (isOpen_lt continuous_snd continuous_const)
  have hsub : C.carrier ⊆ U ∩ {p | p.2 < 1 - ε / 2} := fun p hp =>
    ⟨hC hp, show p.2 < 1 - ε / 2 by linarith [htop p hp]⟩
  obtain ⟨C', hcar, hsurf, -⟩ := HaydenSundberg.exists_imageCobordism C hU hW hsub
    (h.contDiffOn.mono inter_subset_left) (h.contDiffOn'.mono inter_subset_left)
    (fun p hp => ⟨h.mapsTo hp.1, by simpa [h.time p hp.1] using hp.2⟩)
    (fun p hp => ⟨h.mapsTo' hp.1, by simpa [h.symm.time p hp.1] using hp.2⟩)
    (fun p hp => h.leftInvOn hp.1) (fun p hp => h.rightInvOn hp.1) (fun p hp => h.time p hp.1)
    (lt_min hτ (half_pos hε)) fun p hp hend => hbot p hp.1 <| by
      rcases hend with hp' | hp'
      · exact hp'.trans_le (min_le_left _ _)
      · have h1 : p.2 < 1 - ε / 2 := hp.2
        linarith [min_le_right τ (ε / 2)]
  exact ⟨C', hcar, hsurf, h.contDiffOn.continuousOn.mono (inter_subset_left.trans hC),
    fun F hF => ballSurface_eq_image hsurf hF⟩

end IsMatchedMap

/-- A map of the directions, read on the slab. -/
def directionMap (ψ : E4 → E4) (p : E3 × ℝ) : E3 × ℝ :=
  (stereoProj (ψ (stereoInv p.1 : E4)), p.2)

/-- The points of the slab with direction in `V` whose image misses the pole. -/
def directionDomain (V : Set E4) (ψ : E4 → E4) : Set (E3 × ℝ) :=
  {p | (stereoInv p.1 : E4) ∈ V ∧ ψ (stereoInv p.1 : E4) 3 ≠ 1}

/-- **A map of the unit directions matches open sets of the slab.** -/
theorem isMatchedMap_directionMap {V V' : Set E4} {ψ ψ' : E4 → E4} (hV : IsOpen V)
    (hV' : IsOpen V') (h : ∀ u, ‖u‖ = 1 → u ∈ V →
      ‖ψ u‖ = 1 ∧ ψ u ∈ V' ∧ ψ' (ψ u) = u ∧ ContDiffAt ℝ ∞ ψ u)
    (h' : ∀ u, ‖u‖ = 1 → u ∈ V' →
      ‖ψ' u‖ = 1 ∧ ψ' u ∈ V ∧ ψ (ψ' u) = u ∧ ContDiffAt ℝ ∞ ψ' u) :
    IsMatchedMap (directionDomain V ψ) (directionDomain V' ψ') (directionMap ψ)
      (directionMap ψ') := by
  suffices key : ∀ {V V' : Set E4} {ψ ψ' : E4 → E4}, IsOpen V →
      (∀ u, ‖u‖ = 1 → u ∈ V → ‖ψ u‖ = 1 ∧ ψ u ∈ V' ∧ ψ' (ψ u) = u ∧ ContDiffAt ℝ ∞ ψ u) →
      IsOpen (directionDomain V ψ) ∧ ContDiffOn ℝ ∞ (directionMap ψ) (directionDomain V ψ) ∧
      ∀ p ∈ directionDomain V ψ, directionMap ψ p ∈ directionDomain V' ψ' ∧
        directionMap ψ' (directionMap ψ p) = p by
    obtain ⟨o, s, m⟩ := key hV h
    obtain ⟨o', s', m'⟩ := key hV' h'
    exact ⟨o, o', s, s', fun p hp => (m p hp).1, fun p hp => (m' p hp).1, fun p hp => (m p hp).2,
      fun p hp => (m' p hp).2, fun _ _ => rfl⟩
  intro V V' ψ ψ' hV h
  have hu : ∀ p : E3 × ℝ, ‖(stereoInv p.1 : E4)‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 (stereoInv p.1).2
  have hi : ContDiff ℝ ∞ fun p : E3 × ℝ => (stereoInv p.1 : E4) :=
    contDiff_coe_stereoInv.comp contDiff_fst
  refine ⟨isOpen_iff_mem_nhds.2 fun p ⟨hp, hp3⟩ => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hc : ContinuousAt (fun q : E3 × ℝ => ψ (stereoInv q.1 : E4) 3) p :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 3).continuousAt.comp
        ((h _ (hu p) hp).2.2.2.continuousAt.comp (f := fun q : E3 × ℝ => (stereoInv q.1 : E4))
          hi.continuous.continuousAt)
    exact inter_mem ((hV.preimage hi.continuous).mem_nhds hp) (hc.eventually_ne hp3)
  · exact (((contDiffAt_stereoProj hp.2).comp p ((h _ (hu p) hp.1).2.2.2.comp p
      hi.contDiffAt)).prodMk contDiffAt_snd).contDiffWithinAt
  · obtain ⟨hn, hm, hi', -⟩ := h _ (hu p) hp.1
    have hs : (stereoInv (directionMap ψ p).1 : E4) = ψ (stereoInv p.1 : E4) :=
      stereoInv_stereoProj hn hp.2
    refine ⟨⟨hs ▸ hm, ?_⟩, ?_⟩
    · rw [hs, hi']
      exact stereoInv_apply_three_ne_one _
    · rw [directionMap, hs, hi', stereoProj_stereoInv]
      rfl

/-- On the rays the map of the slab is the map of the directions. -/
theorem slabToBall_directionMap {ψ : E4 → E4} {p : E3 × ℝ}
    (h3 : ψ (stereoInv p.1 : E4) 3 ≠ 1) (hn : ‖ψ (stereoInv p.1 : E4)‖ = 1) :
    slabToBall (directionMap ψ p) = (1 - p.2 / 2) • ψ (stereoInv p.1 : E4) := by
  rw [slabToBall, directionMap]
  simp only [stereoInv_stereoProj hn h3]

end FarFloer.HaydenSundberg

end
