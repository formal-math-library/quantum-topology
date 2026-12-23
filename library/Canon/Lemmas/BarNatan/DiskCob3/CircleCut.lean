/-
Cutting a surface along the cylinder over a circle.
-/
import Canon.Lemmas.BarNatan.Underlying.LevelCut

/-!
# Cutting along a circle

A subset of `ℂ × ℝ` that is radial near the unit circle is cut along the cylinder over this circle.
Its Euler characteristic is the sum of those of the parts outside and inside the circle, minus the
one of the part over the circle.

## Main result

* `BarNatan.DiskCob3.exists_isHomologyFinite_cut_circle`
-/

open Set AlgebraicTopology

noncomputable section

namespace BarNatan.DiskCob3

/-- The space, with the distance from the axis as a coordinate of its own.  Near the unit circle the
other coordinates are constant on the rays. -/
def rayCoords (p : ℂ × ℝ) : (ℂ × ℝ) × ℝ :=
  (((max ‖p.1‖ (1 / 2))⁻¹ • p.1, p.2), ‖p.1‖)

theorem continuous_rayCoords : Continuous rayCoords := by
  have h : ∀ p : ℂ × ℝ, max ‖p.1‖ (1 / 2) ≠ 0 := fun p => by positivity
  unfold rayCoords
  fun_prop (disch := exact h _)

theorem leftInverse_rayCoords : Function.LeftInverse
    (fun q : (ℂ × ℝ) × ℝ => (max q.2 (1 / 2) • q.1.1, q.1.2)) rayCoords := fun p => by
  have h : max ‖p.1‖ (1 / 2) ≠ 0 := by positivity
  exact Prod.ext (smul_inv_smul₀ h p.1) rfl

/-- The points near the unit circle in these coordinates. -/
theorem mem_image_rayCoords {X : Set (ℂ × ℝ)} {v : ℂ} {t r : ℝ} (hr : 1 / 2 < r) :
    ((v, t), r) ∈ rayCoords '' X ↔ ‖v‖ = 1 ∧ (r • v, t) ∈ X := by
  have hr0 : 0 < r := by linarith
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    have h2 : ‖p.1‖ = r := h2
    have h3 : (max ‖p.1‖ (1 / 2))⁻¹ • p.1 = v := h3
    rw [h2, max_eq_left hr.le] at h3
    refine ⟨by rw [← h3, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, h2,
      inv_mul_cancel₀ hr0.ne'], ?_⟩
    rwa [← h3, smul_inv_smul₀ hr0.ne', ← show p.2 = t from h4]
  · rintro ⟨hv, h⟩
    have hn : ‖r • v‖ = r := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr0.le]
    refine ⟨_, h, Prod.ext (Prod.ext ?_ rfl) hn⟩
    show (max ‖r • v‖ (1 / 2))⁻¹ • r • v = v
    rw [hn, max_eq_left hr.le, inv_smul_smul₀ hr0.ne']

/-- **Cutting along a circle.** -/
theorem exists_isHomologyFinite_cut_circle {X : Set (ℂ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ v : ℂ, ‖v‖ = 1 → ∀ r t : ℝ, |r - 1| < ε → ((r • v, t) ∈ X ↔ (v, t) ∈ X))
    (h₁ : ∃ N, IsHomologyFinite ↥(X ∩ {p | 1 ≤ ‖p.1‖}) N)
    (h₂ : ∃ N, IsHomologyFinite ↥(X ∩ {p | ‖p.1‖ ≤ 1}) N)
    (h₃ : ∃ N, IsHomologyFinite ↥(X ∩ {p | ‖p.1‖ = 1}) N) :
    (∃ N, IsHomologyFinite X N) ∧
      eulerCharacteristic X = eulerCharacteristic ↥(X ∩ {p | 1 ≤ ‖p.1‖}) +
        eulerCharacteristic ↥(X ∩ {p | ‖p.1‖ ≤ 1}) -
          eulerCharacteristic ↥(X ∩ {p | ‖p.1‖ = 1}) := by
  have hemb : Topology.IsEmbedding rayCoords :=
    leftInverse_rayCoords.isEmbedding (by fun_prop) continuous_rayCoords
  have e : ∀ J : Set ℝ, Nonempty (↥(X ∩ {p | ‖p.1‖ ∈ J}) ≃ₜ
      ↥(rayCoords '' X ∩ Prod.snd ⁻¹' J)) := fun J => by
    have : rayCoords '' X ∩ Prod.snd ⁻¹' J = rayCoords '' (X ∩ {p | ‖p.1‖ ∈ J}) :=
      (image_inter_preimage rayCoords X (Prod.snd ⁻¹' J)).symm
    rw [this]
    exact ⟨hemb.homeomorphImage _⟩
  obtain ⟨e₁⟩ := e (Ici 1)
  obtain ⟨e₂⟩ := e (Iic 1)
  obtain ⟨e₃⟩ := e {1}
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  have key := Underlying.exists_isHomologyFinite_cut (V := rayCoords '' X) (c := 1)
    (ε := min ε (1 / 2)) (fun ⟨v, t⟩ r hr => ?_) (by positivity) ⟨N₁, h₁.of_homeomorph e₁⟩
    ⟨N₂, h₂.of_homeomorph e₂⟩ ⟨N₃, h₃.of_homeomorph e₃⟩
  · have e₀ := hemb.homeomorphImage X
    rw [← eulerCharacteristic_eq_of_homeomorph e₀, ← eulerCharacteristic_eq_of_homeomorph e₁,
      ← eulerCharacteristic_eq_of_homeomorph e₂, ← eulerCharacteristic_eq_of_homeomorph e₃] at key
    exact ⟨key.1.imp fun N hN => hN.of_homeomorph e₀.symm, key.2⟩
  · rw [lt_min_iff, abs_lt, abs_lt] at hr
    rw [mem_image_rayCoords (by linarith), mem_image_rayCoords (by norm_num), one_smul]
    exact and_congr_right fun hv => h v hv r t (abs_lt.2 hr.1)

end BarNatan.DiskCob3

end
