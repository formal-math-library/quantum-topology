import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleTurns
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Reframing

/-!
# The parameters of reframings are affine in the maps

In a handle system the turns of the coframing of reference multiplied by a map into the circle are
those of the reference plus the winding numbers of the map along the loops and paths, so they are
affine in products and powers of maps.

## Main results

* `CobordismLow.HandleSystem.handleTurns_mul`, `CobordismLow.HandleSystem.legTurns_mul`
* `CobordismLow.HandleSystem.handleTurns_zpow`, `CobordismLow.HandleSystem.legTurns_zpow`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ} {C : EndCapping F ι}
  {Θ₀ : TangentBundle (𝓡 2) F → ℂ} {h h' : F → ℂ}

/-- A coframing times a map into the circle turns by the turns of the coframing and of the map. -/
theorem IsCircleMap.turning_mul (hh : IsCircleMap h) (hΘ : IsCoframing Θ₀)
    {σ : ℝ → TangentBundle (𝓡 2) F} (hσ : Continuous σ) (hσ0 : ∀ t, (σ t).2 ≠ 0) (a b : ℝ) :
    turning (fun w ↦ h w.proj * Θ₀ w) σ a b =
      winding (fun t ↦ h (σ t).proj) a b + turning Θ₀ σ a b :=
  winding_mul (γ := fun t ↦ h (σ t).proj) (δ := Θ₀ ∘ σ)
    (hh.contMDiff.continuous.comp ((FiberBundle.continuous_proj _ _).comp hσ))
    (fun _ ↦ hh.ne_zero _) (hΘ.continuous.comp hσ) fun t ↦ hΘ.ne_zero (hσ0 t)

/-- A map into the circle turns a whole number of times along a core. -/
theorem IsCircleMap.exists_winding_core (hh : IsCircleMap h) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) :
    ∃ k : ℤ, winding (fun t ↦ h (coreLoop e t).proj) 0 1 = k :=
  winding_eq_intCast
    (hh.contMDiff.continuous.comp ((FiberBundle.continuous_proj _ _).comp (continuous_coreLoop he)))
    (fun t ↦ hh.ne_zero _) (by rw [show coreLoop e 1 = coreLoop e 0 by
      simpa using coreLoop_add_one he 0])

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀)

/-- The turns of a product of two maps along a core. -/
private theorem round_turning_mul (hΘ : IsCoframing Θ₀) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hh : IsCircleMap h) (hh' : IsCircleMap h') :
    round (turning (fun w ↦ (h * h') w.proj * Θ₀ w) (coreLoop e) 0 1) =
      round (turning (fun w ↦ h w.proj * Θ₀ w) (coreLoop e) 0 1) +
        round (turning (fun w ↦ h' w.proj * Θ₀ w) (coreLoop e) 0 1) -
          round (turning Θ₀ (coreLoop e) 0 1) := by
  have hσ := continuous_coreLoop he
  have hσ0 := coreLoop_ne_zero he
  have hp := (FiberBundle.continuous_proj _ _).comp hσ
  obtain ⟨a, ha⟩ := hh.exists_winding_core he
  obtain ⟨b, hb⟩ := hh'.exists_winding_core he
  have hab : winding (fun t ↦ (h * h') (coreLoop e t).proj) 0 1 = ((a + b : ℤ) : ℝ) := by
    rw [Int.cast_add, ← ha, ← hb]
    exact winding_mul (hh.contMDiff.continuous.comp hp) (fun t ↦ hh.ne_zero _)
      (hh'.contMDiff.continuous.comp hp) fun t ↦ hh'.ne_zero _
  rw [(hh.mul hh').turning_mul hΘ hσ hσ0, hh.turning_mul hΘ hσ hσ0, hh'.turning_mul hΘ hσ hσ0,
    ha, hb, hab, round_intCast_add, round_intCast_add, round_intCast_add]
  ring

/-- The turns along the loops of the handles of a product of maps. -/
theorem handleTurns_mul (hΘ : IsCoframing Θ₀) (hh : IsCircleMap h) (hh' : IsCircleMap h')
    (i : Fin g) :
    H.handleTurns (fun w ↦ (h * h') w.proj * Θ₀ w) i =
      H.handleTurns (fun w ↦ h w.proj * Θ₀ w) i + H.handleTurns (fun w ↦ h' w.proj * Θ₀ w) i -
        H.handleTurns Θ₀ i :=
  Prod.ext (round_turning_mul hΘ (H.isAnnularBand_core i) hh hh')
    (round_turning_mul hΘ (H.isAnnularBand_dual i) hh hh')

/-- Along a path from an end to infinity a reframing turns relative to the reference by the winding
of its map on a long piece. -/
private theorem exists_relTurning (hΘ : IsCoframing Θ₀) (hh : IsCircleMap h) {l : ι}
    (hl : H.chart.endEquiv (.inr l) ≠ none) :
    ∃ k : ℤ, relTurning (fun w ↦ h w.proj * Θ₀ w) Θ₀ (H.arc l) = k ∧
      ∃ R, ∀ a b, a < -R → R < b → winding (fun t ↦ h (H.arc l t).proj) a b = k := by
  obtain ⟨K, hK, hone⟩ := hh.exists_isCompact
  have hev := (H.tendsto_arc l hl).eventually hK.compl_mem_cocompact
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨N₁, hN₁⟩, N₂, hN₂⟩ := hev
  set R := |N₁| + |N₂| + 1
  have hp : Continuous fun t ↦ h (H.arc l t).proj :=
    hh.contMDiff.continuous.comp ((FiberBundle.continuous_proj _ _).comp (H.continuous_arc l))
  have hp0 : ∀ t, h (H.arc l t).proj ≠ 0 := fun t ↦ hh.ne_zero _
  have hout : ∀ t, t ≤ -R ∨ R ≤ t → h (H.arc l t).proj = 1 := fun t ht ↦ hone _ (by
    rcases ht with ht | ht
    · exact hN₁ t (by linarith [neg_abs_le N₁, abs_nonneg N₂])
    · exact hN₂ t (by linarith [le_abs_self N₂, abs_nonneg N₁]))
  obtain ⟨k, hk⟩ := winding_eq_intCast (a := -R) (b := R) hp hp0
    (by rw [hout _ (.inl le_rfl), hout _ (.inr le_rfl)])
  have hflat : ∀ a b, (∀ t ∈ uIcc a b, h (H.arc l t).proj = 1) →
      winding (fun t ↦ h (H.arc l t).proj) a b = 0 := fun a b e ↦ by
    rw [winding_congr hp hp0 continuous_const (fun _ ↦ one_ne_zero) fun t ht ↦ e t ht,
      winding_const one_ne_zero]
  have key : ∀ a b, a < -R → R < b → winding (fun t ↦ h (H.arc l t).proj) a b = k := by
    intro a b ha hb
    rw [← winding_add (b := -R), ← winding_add (a := -R) (b := R) (c := b), hk,
      hflat a (-R) fun t ht ↦ hout t (.inl (by rw [uIcc_of_le ha.le] at ht; exact ht.2)),
      hflat R b fun t ht ↦ hout t (.inr (by rw [uIcc_of_le hb.le] at ht; exact ht.1))]
    ring
  refine ⟨k, relTurning_eq (R := R) fun a b ha hb ↦ ?_, R, key⟩
  rw [hh.turning_mul hΘ (H.continuous_arc l) (H.arc_ne_zero l), key a b ha hb]
  ring

/-- The turns along the paths of a product of maps. -/
theorem legTurns_mul (hΘ : IsCoframing Θ₀) (hh : IsCircleMap h) (hh' : IsCircleMap h') :
    H.legTurns (fun w ↦ (h * h') w.proj * Θ₀ w) =
      H.legTurns (fun w ↦ h w.proj * Θ₀ w) + H.legTurns (fun w ↦ h' w.proj * Θ₀ w) :=
  funext fun l ↦ by
  by_cases hl : H.chart.endEquiv (.inr l) = none
  · simp [legTurns, hl]
  obtain ⟨a, ha, R, hR⟩ := H.exists_relTurning hΘ hh hl
  obtain ⟨b, hb, R', hR'⟩ := H.exists_relTurning hΘ hh' hl
  obtain ⟨c, hc, R'', hR''⟩ := H.exists_relTurning hΘ (hh.mul hh') hl
  simp only [Pi.add_apply, legTurns, hl, if_false, ha, hb, hc, round_intCast]
  have hp := (FiberBundle.continuous_proj _ _).comp (H.continuous_arc l)
  set S := |R| + |R'| + |R''| + 1
  have h₁ : -S < -R ∧ -S < -R' ∧ -S < -R'' ∧ R < S ∧ R' < S ∧ R'' < S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self R, le_abs_self R', le_abs_self R'', abs_nonneg R, abs_nonneg R',
        abs_nonneg R'']
  have hsum : winding (fun t ↦ (h * h') (H.arc l t).proj) (-S) S =
      winding (fun t ↦ h (H.arc l t).proj) (-S) S + winding (fun t ↦ h' (H.arc l t).proj) (-S) S :=
    winding_mul (hh.contMDiff.continuous.comp hp) (fun t ↦ hh.ne_zero _)
      (hh'.contMDiff.continuous.comp hp) fun t ↦ hh'.ne_zero _
  rw [hR _ _ h₁.1 h₁.2.2.2.1, hR' _ _ h₁.2.1 h₁.2.2.2.2.1, hR'' _ _ h₁.2.2.1 h₁.2.2.2.2.2] at hsum
  exact_mod_cast hsum

/-- The turns along the paths vanish for the reference. -/
theorem legTurns_one (hΘ : IsCoframing Θ₀) :
    H.legTurns (fun w ↦ (1 : F → ℂ) w.proj * Θ₀ w) = 0 := by
  have e := H.legTurns_mul hΘ IsCircleMap.one IsCircleMap.one
  rw [one_mul] at e
  exact left_eq_add.1 e

/-- The turns along the paths of a power of a map. -/
theorem legTurns_zpow (hΘ : IsCoframing Θ₀) (hh : IsCircleMap h) (m : ℤ) :
    H.legTurns (fun w ↦ (h ^ m) w.proj * Θ₀ w) = m • H.legTurns (fun w ↦ h w.proj * Θ₀ w) := by
  have hadd : ∀ k : ℤ, H.legTurns (fun w ↦ (h ^ (k + 1)) w.proj * Θ₀ w) =
      H.legTurns (fun w ↦ (h ^ k) w.proj * Θ₀ w) + H.legTurns (fun w ↦ h w.proj * Θ₀ w) :=
    fun k ↦ by
      rw [← H.legTurns_mul hΘ (hh.zpow k) hh,
        show h ^ k * h = h ^ (k + 1) from funext fun p ↦ by simp [zpow_add_one₀ (hh.ne_zero p)]]
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, H.legTurns_one hΘ, zero_smul]
  | succ k ih => rw [hadd, ih, add_smul, one_smul]
  | pred k ih =>
    have e := hadd (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at e
    rw [sub_smul, one_smul, e, add_sub_cancel_right]

/-- The turns along the loops of the handles of a power of a map. -/
theorem handleTurns_zpow (hΘ : IsCoframing Θ₀) (hh : IsCircleMap h) (m : ℤ) (i : Fin g) :
    H.handleTurns (fun w ↦ (h ^ m) w.proj * Θ₀ w) i = H.handleTurns Θ₀ i +
      m • (H.handleTurns (fun w ↦ h w.proj * Θ₀ w) i - H.handleTurns Θ₀ i) := by
  have hadd : ∀ k : ℤ, H.handleTurns (fun w ↦ (h ^ (k + 1)) w.proj * Θ₀ w) i =
      H.handleTurns (fun w ↦ (h ^ k) w.proj * Θ₀ w) i +
        (H.handleTurns (fun w ↦ h w.proj * Θ₀ w) i - H.handleTurns Θ₀ i) := fun k ↦ by
    rw [← add_sub_assoc, ← H.handleTurns_mul hΘ (hh.zpow k) hh,
      show h ^ k * h = h ^ (k + 1) from funext fun p ↦ by simp [zpow_add_one₀ (hh.ne_zero p)]]
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero, zero_smul, add_zero,
      show (fun w : TangentBundle (𝓡 2) F ↦ (1 : F → ℂ) w.proj * Θ₀ w) = Θ₀ from
        funext fun w ↦ one_mul _]
  | succ k ih => rw [hadd, ih, add_smul, one_smul, add_assoc]
  | pred k ih =>
    have e := hadd (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at e
    rw [sub_smul, one_smul, ← add_sub_assoc, e, add_sub_cancel_right]

end HandleSystem

end CobordismLow
