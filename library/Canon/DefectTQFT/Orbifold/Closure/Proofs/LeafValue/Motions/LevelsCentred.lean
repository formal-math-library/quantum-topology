/-
The coupons of both layers on both sheets moved to the middle depth by one motion.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.LevelCentre
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayMotion

/-!
# All crossings moved to the middle depth

The motions that move the depths at the crossings of one layer on one sheet to the middle are done
one after the other.  Where all but one rest the result is that one.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_levelsCentred`: the motion.
-/

open Set Filter Function Topology RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The depths at all crossings moved to the middle**, `L c i` being the level of the layer `i`
on the sheet `c` and `s c` the scale of the time about it. -/
theorem eventually_exists_levelsCentred (g : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (L : Bool → Fin 2 → ℝ → ℝ) (s : Bool → ℝ),
      (∀ c i, ContDiff ℝ ∞ (L c i)) → (∀ c, s c ≠ 0) →
      (∀ c i u, ∀ v ∈ Icc (0 : ℝ) 1, L c i u + s c * (v - 1 / 2) ∈ Ioo 0 1) →
      ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Injective (M t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
          (fderiv ℝ (M t) y (0, 0, 1))) ∧
        (∀ t y, (M t y).2 = y.2 ∧ KeepsViewer (fderiv ℝ (M t) y)) ∧
        (∀ y : ℝ × ℝ × ℝ, (∀ (c : Bool) (x : RegionIndex g),
          2 * r < |y.2.1 - rayPlace (.inl x)| ∨
            2 * r < |(y.2.2 - L c (layerOf x) y.2.1) / s c|) → M 1 =ᶠ[𝓝 y] id) ∧
        ∀ (c : Bool) (x : RegionIndex g) (y : ℝ × ℝ × ℝ),
          |y.1 - (crossingCentre x).1| ≤ r → |y.2.1 - rayPlace (.inl x)| ≤ r →
          |(y.2.2 - L c (layerOf x) y.2.1) / s c| ≤ r →
          (∀ (c' : Bool) (x' : RegionIndex g), c' ≠ c ∨ layerOf x' ≠ layerOf x →
            2 * r < |y.2.1 - rayPlace (.inl x')| ∨
              2 * r < |(y.2.2 - L c' (layerOf x') y.2.1) / s c'|) →
          M 1 y = (1 / 2 + (y.1 - (crossingCentre x).1) +
            straightScale (g + 2) * (DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir.im / 20) /
              raySlope x * (y.2.1 - rayPlace (.inl x)), y.2) := by
  filter_upwards [eventually_exists_levelCentred g] with r hr L s hL hs hrange
  -- the motions of a list of zones, one after the other
  have key : ∀ l : List (Bool × Fin 2), l.Nodup →
      ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
        (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Injective (M t)) ∧
        (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
          (fderiv ℝ (M t) y (0, 0, 1))) ∧
        (∀ t y, (M t y).2 = y.2 ∧ KeepsViewer (fderiv ℝ (M t) y)) ∧
        (∀ y : ℝ × ℝ × ℝ, (∀ (c : Bool) (x : RegionIndex g), (c, layerOf x) ∈ l →
          2 * r < |y.2.1 - rayPlace (.inl x)| ∨
            2 * r < |(y.2.2 - L c (layerOf x) y.2.1) / s c|) → M 1 =ᶠ[𝓝 y] id) ∧
        ∀ (c : Bool) (x : RegionIndex g) (y : ℝ × ℝ × ℝ), (c, layerOf x) ∈ l →
          |y.1 - (crossingCentre x).1| ≤ r → |y.2.1 - rayPlace (.inl x)| ≤ r →
          |(y.2.2 - L c (layerOf x) y.2.1) / s c| ≤ r →
          (∀ (c' : Bool) (x' : RegionIndex g), c' ≠ c ∨ layerOf x' ≠ layerOf x →
            2 * r < |y.2.1 - rayPlace (.inl x')| ∨
              2 * r < |(y.2.2 - L c' (layerOf x') y.2.1) / s c'|) →
          M 1 y = (1 / 2 + (y.1 - (crossingCentre x).1) +
            straightScale (g + 2) * (DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir.im / 20) /
              raySlope x * (y.2.1 - rayPlace (.inl x)), y.2) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨fun _ y => y, ∅, contDiff_snd, isCompact_empty, empty_subset _, fun y => rfl,
        fun t y _ => rfl, fun t => injective_id, fun t y => ?_, fun t y => ⟨rfl, ?_⟩,
        fun y _ => Eventually.of_forall fun z => rfl,
        fun c x y h => absurd h List.not_mem_nil⟩
      · simp [det3]
      · rw [fderiv_fun_id]
        exact ⟨by simp, by simp, injective_id⟩
    | cons a l ih =>
      obtain ⟨c₀, i₀⟩ := a
      obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
      obtain ⟨M₁, K₁, s₁, hK₁, hc₁, z₁, o₁, j₁, d₁, k₁, e₁, f₁⟩ := ih hl'
      obtain ⟨M₂, K₂, s₂, hK₂, hc₂, z₂, o₂, j₂, d₂, k₂, e₂, f₂⟩ :=
        hr i₀ (L c₀ i₀) (s c₀) (hL c₀ i₀) (hs c₀) (hrange c₀ i₀)
      obtain ⟨M, K, sM, hK, hc, zM, oM, jM, dM, eM, dfM⟩ :=
        exists_motion_comp s₁ s₂ ⟨hK₁, hc₁⟩ ⟨hK₂, hc₂⟩ z₁ z₂ o₁ o₂ j₁ j₂ d₁ d₂
      have hd : ∀ {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
          ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) → ∀ t, Differentiable ℝ (H t) :=
        fun hH t => (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      refine ⟨M, K, sM, hK, hc, zM, oM, jM, dM, fun t y => ⟨?_, ?_⟩, fun y hy => ?_,
        fun c x y hm h₁ h₂ h₃ hother => ?_⟩
      · rw [eM, (k₂ t _).1, (k₁ t y).1]
      · rw [show M t = fun z => M₂ t (M₁ t z) from funext (eM t),
          show fderiv ℝ (fun z => M₂ t (M₁ t z)) y =
            (fderiv ℝ (M₂ t) (M₁ t y)).comp (fderiv ℝ (M₁ t) y) from
            fderiv_comp y (hd s₂ t _) (hd s₁ t y)]
        exact keepsViewer_comp (k₁ t y).2 (k₂ t _).2
      · have h₁ := e₁ y fun c x hm => hy c x (List.mem_cons_of_mem _ hm)
        have h₂ : M₂ 1 =ᶠ[𝓝 y] id := e₂ y fun x hx => hy c₀ x (by simp [hx]) |>.imp id
          (fun h => by rwa [hx] at h)
        filter_upwards [h₁, h₂] with z a b
        rw [eM, a]
        exact b
      · rcases List.mem_cons.1 hm with hm | hm
        · obtain ⟨rfl, hi⟩ := Prod.mk.injEq .. ▸ hm
          subst hi
          have hid : M₁ 1 y = y := (e₁ y fun c' x' hm' => hother c' x' (not_and_or.1 fun h => ha
            (by rwa [show (c', layerOf x') = (c, layerOf x) from Prod.ext h.1 h.2] at hm'))
            ).self_of_nhds
          rw [eM, hid]
          exact f₂ x rfl y h₁ h₂ h₃
        · rw [eM, f₁ c x y hm h₁ h₂ h₃ hother]
          refine (e₂ _ fun x' hx' => ?_).self_of_nhds
          refine (hother c₀ x' (not_and_or.1 fun h => ha ?_)).imp id fun h => by
            rwa [hx'] at h
          rw [h.1, ← hx', h.2]
          exact hm
  obtain ⟨M, K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    key [(false, 0), (false, 1), (true, 0), (true, 1)] (by decide)
  have hall : ∀ (c : Bool) (i : Fin 2),
      (c, i) ∈ [(false, (0 : Fin 2)), (false, 1), (true, 0), (true, 1)] := by decide
  exact ⟨M, K, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun y hy => h₉ y fun c x _ => hy c x,
    fun c x y => h₁₀ c x y (hall c _)⟩

end FurtherProofs.Orbifold

end
