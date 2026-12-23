/-
The bundles that straighten the placements of the sheet of the separated pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.BundleMove
import Canon.Lemmas.FloerApplications.HaydenSundberg.FingerProfiles
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairPlacement

/-!
# Straightening the placements of the pair

The two steps to the straight profiles, run smoothly, are bundles of the moving bore of each side.
The first begins at the placement, the second begins where the first ends and ends at the map of
the profiles.  So a link of the model region placed by a side is isotopic to its image under that
map, and the linking integrals of placed curves may be computed with it.

## Main definitions and results

* `FarFloer.HaydenSundberg.profilePlace`: the map of the profiles.
* `FarFloer.HaydenSundberg.isBundle_firstStep`, `FarFloer.HaydenSundberg.isBundle_secondStep`.
* `FarFloer.HaydenSundberg.exists_profileLink`,
  `FarFloer.HaydenSundberg.linkingIntegral_pairPlacement_eq`.
-/

open Set Knot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The profiles on the moving bore of the side `s` and the identity elsewhere. -/
def profilePlace (s : Fin 2) : E3 → E3 :=
  bundlePlace pairSheet (movingBore s) ⟨movingCentre s, 0⟩ (fun _ u => profilePath s u)
    (fun _ u => frameMap (profileScale u • profileFrame u)) 1

/-- The smooth parameter of a step. -/
theorem smoothTransition_mem (σ : ℝ) : Real.smoothTransition σ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩

/-- The first step. -/
theorem isBundle_firstStep (s : Fin 2) :
    IsBundle pairSheet (movingBore s) ⟨movingCentre s, 0⟩
      (fun σ u => pathStep s (Real.smoothTransition σ) u)
      (fun σ u => frameMap (firstFrame (Real.smoothTransition σ) u)) where
  contDiff_A := (contDiff_steps s).1.comp
    (f := fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2))
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  contDiff_M := (contDiff_steps s).2.1.comp
    (f := fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2))
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  injective σ u := (firstFrame_bijective (smoothTransition_mem σ) u).1
  still σ u h := by
    have hu : 1 ≤ u ^ 2 := by simpa [pairSheet] using h
    exact ⟨(steps_still _ hu).1, (steps_still (s := s) _ hu).2.1⟩
  inside σ u q _ hq := (firstStep_image (u := u) (smoothTransition_mem σ) hq).imp id
    fun h => ⟨h.1, fun j hj => h.2 j hj.symm⟩

/-- The second step. -/
theorem isBundle_secondStep (s : Fin 2) :
    IsBundle pairSheet (movingBore s) ⟨movingCentre s, 0⟩ (fun _ u => profilePath s u)
      (fun σ u => frameMap (secondFrame (Real.smoothTransition σ) u)) where
  contDiff_A := ContDiff.comp (g := profilePath s) contDiff_knotRun contDiff_snd
  contDiff_M := (contDiff_steps s).2.2.comp
    (f := fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2))
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  injective σ u := (secondFrame_bijective (smoothTransition_mem σ) u).1
  still σ u h := by
    have hu : 1 ≤ u ^ 2 := by simpa [pairSheet] using h
    exact ⟨by rw [← pathStep_one, (steps_still 1 hu).1],
      (steps_still (s := s) _ hu).2.2⟩
  inside σ u q _ hq := by
    have h := secondStep_image (u := u) (smoothTransition_mem σ) hq
    simp only [pathStep_one] at h
    exact h.imp id fun h => ⟨h.1, fun j hj => h.2 j hj.symm⟩

/-- **On the model region a placement is the first step at its start.** -/
theorem pairPlacement_eq_bundlePlace {s : Fin 2} {x : E3} (hx : x ∈ pairSheet.modelRegion) :
    pairPlacement s x = bundlePlace pairSheet (movingBore s) ⟨movingCentre s, 0⟩
      (fun σ u => pathStep s (Real.smoothTransition σ) u)
      (fun σ u => frameMap (firstFrame (Real.smoothTransition σ) u)) 0 x := by
  rcases hx with hx | hx
  · rw [pairPlacement_of_mem_outerSet hx,
      (isBundle_firstStep s).bundlePlace_eq_self pairSheet_isGood (Or.inl hx)]
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [pairPlacement_of_mem_boreSet hi]
  rcases eq_or_ne i (movingBore s) with rfl | hne
  · rw [bundlePlace_of_mem hi]
    have hc : boreCentre (movingBore s) = ⟨movingCentre s, 0⟩ := by fin_cases s <;> rfl
    simp only [BoreMoves.move, pairMoves, sheetMove, if_true, hc, bundleMove,
      Real.smoothTransition.zero, firstStep_zero]
    congr 1
    refine Prod.ext (by simp [fibreMove]) ?_
    have h := fibreMove_finger s ((sheetCoord pairSheet.X x).2 - ⟨movingCentre s, 0⟩)
      (sheetCoord pairSheet.X x).1
    rwa [add_sub_cancel] at h
  · rw [(isBundle_firstStep s).bundlePlace_eq_self pairSheet_isGood (Or.inr ⟨i, hne, hi⟩)]
    simp [BoreMoves.move, pairMoves, sheetMove, fibreMove, hne]

/-- The first step ends where the second begins. -/
theorem bundlePlace_firstStep_one (s : Fin 2) :
    bundlePlace pairSheet (movingBore s) ⟨movingCentre s, 0⟩
        (fun σ u => pathStep s (Real.smoothTransition σ) u)
        (fun σ u => frameMap (firstFrame (Real.smoothTransition σ) u)) 1 =
      bundlePlace pairSheet (movingBore s) ⟨movingCentre s, 0⟩ (fun _ u => profilePath s u)
        (fun σ u => frameMap (secondFrame (Real.smoothTransition σ) u)) 0 := by
  funext x
  simp [bundlePlace, bundleMove, pathStep_one, secondFrame_zero]

/-- The second step ends at the map of the profiles. -/
theorem bundlePlace_secondStep_one (s : Fin 2) :
    bundlePlace pairSheet (movingBore s) ⟨movingCentre s, 0⟩ (fun _ u => profilePath s u)
        (fun σ u => frameMap (secondFrame (Real.smoothTransition σ) u)) 1 = profilePlace s := by
  funext x
  simp [profilePlace, bundlePlace, bundleMove, secondFrame_one]

variable {n : ℕ}

/-- **A placed link is isotopic to its image under the map of the profiles.** -/
theorem exists_profileLink {s : Fin 2} (K : Link 𝓘(ℝ, E3) E3 n)
    (hK : ∀ i t, K i t ∈ pairSheet.modelRegion) {L : Link 𝓘(ℝ, E3) E3 n}
    (hL : ∀ i t, L i t = pairPlacement s (K i t)) :
    ∃ L' : Link 𝓘(ℝ, E3) E3 n, (∀ i t, L' i t = profilePlace s (K i t)) ∧ L.IsotopicB L' := by
  obtain ⟨L₁, h₁⟩ := (isBundle_firstStep s).exists_link pairSheet_isGood K hK
  obtain ⟨L', h'⟩ := (isBundle_secondStep s).exists_link pairSheet_isGood K hK
  refine ⟨L', fun i t => by rw [h', bundlePlace_secondStep_one], ?_⟩
  refine ((isBundle_firstStep s).isotopicB pairSheet_isGood K hK
    (fun i t => by rw [hL, pairPlacement_eq_bundlePlace (hK i t)]) h₁).trans
    ((isBundle_secondStep s).isotopicB pairSheet_isGood K hK
      (fun i t => by rw [h₁, bundlePlace_firstStep_one]) h')

/-- **The linking integral of two placed curves is that of their images under the map of the
profiles.** -/
theorem linkingIntegral_pairPlacement_eq {s : Fin 2} {α β : ℝ → E3} (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hrα : ∀ t, α t ∈ pairSheet.modelRegion)
    (hrβ : ∀ t, β t ∈ pairSheet.modelRegion) (hne : ∀ x y, α x ≠ β y) :
    linkingIntegral (fun t => pairPlacement s (α t)) (fun t => pairPlacement s (β t)) =
      linkingIntegral (fun t => profilePlace s (α t)) (fun t => profilePlace s (β t)) := by
  simp only [pairPlacement_eq_bundlePlace (hrα _), pairPlacement_eq_bundlePlace (hrβ _)]
  rw [(isBundle_firstStep s).linkingIntegral_eq pairSheet_isGood hα hβ hpα hpβ hrα hrβ hne,
    bundlePlace_firstStep_one,
    (isBundle_secondStep s).linkingIntegral_eq pairSheet_isGood hα hβ hpα hpβ hrα hrβ hne,
    bundlePlace_secondStep_one]

end FarFloer.HaydenSundberg

end
