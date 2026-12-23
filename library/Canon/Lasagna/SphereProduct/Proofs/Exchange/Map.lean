/-
The exchange of two parallels of one direction, as a diffeomorphism of the sphere.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Swap
import Canon.Lasagna.SphereProduct.Proofs.Exchange.LevelDiffeomorph
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CableMap
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer

/-!
# The exchange of two parallels

Let a cable have two parallels over one component, both of its direction.  A diffeomorphism of the
sphere, isotopic to the identity and supported in the solid torus of the component, exchanges them
and carries the cable to itself with its framing.

## Main definitions and results

* `Lasagna.exists_levelDiffeomorph_solidMove`: a family of motions of the solid torus as one
  diffeomorphism of `ℝ⁴`.
* `Lasagna.IsExchange T i ψ B g`: the diffeomorphism.
* `Lasagna.IsExchange.isMappedTo`: it carries the cable to itself.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {σ : CablePerm c} {R : ℝ} {F F' : ℝ → ℝ × ℂ → ℝ × ℂ}

/-- The two places of a pair of parallels of the direction of the component. -/
theorem Strand.point_of_two (h1 : c.1 i = 2) (h2 : c.2 i = 0) {a : Strand c} (ha : a.1 = i) :
    (a.point = 1 / 2 ∨ a.point = 2 / 3) ∧ a.direction = 1 := by
  obtain ⟨j, x | x⟩ := a
  · obtain rfl : j = i := ha
    refine ⟨?_, rfl⟩
    have hx : (x : ℕ) < 2 := h1 ▸ x.2
    show (copyRadius x : ℂ) = 1 / 2 ∨ (copyRadius x : ℂ) = 2 / 3
    obtain h | h : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
    · left
      rw [h, copyRadius]
      norm_num
    · right
      rw [h, copyRadius]
      norm_num
  · obtain rfl : j = i := ha
    exact (Fin.cast h2 x).elim0

/-- The exchange of the two parallels on their places. -/
theorem Strand.point_exchange (h1 : c.1 i = 2) (h2 : c.2 i = 0)
    (hσ : ∀ a : Strand c, a.1 = i → σ.onStrands a ≠ a) {a : Strand c} (ha : a.1 = i) :
    (σ.onStrands a).point = 7 / 6 - a.point := by
  have hne : (σ.onStrands a).point ≠ a.point := fun h =>
    hσ a ha (Strand.point_injective rfl h)
  rcases (point_of_two h1 h2 ha).1 with h | h <;>
    rcases (point_of_two h1 h2 (a := σ.onStrands a) ha).1 with h' | h' <;> rw [h, h'] at hne ⊢
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · exact absurd rfl hne

/-- **The diffeomorphism of four-space** that moves one solid torus of a tube, at each radius by a
stage of a family. -/
theorem exists_levelDiffeomorph_solidMove (T : Knot.Tube L) (i : Fin m)
    (hF : Knot.IsSolidFamily R F) (hF' : Knot.IsSolidFamily R F') (h : ∀ s x, F' s (F s x) = x)
    (h' : ∀ s x, F s (F' s x) = x) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ ρ ≤ ε, ∀ x, F ρ x = x) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ ∧
      (∀ x, ‖Φ x‖ = ‖x‖) ∧
      ∀ (p : S3) (ρ : ℝ), 0 < ρ → Φ (ρ • (p : E4)) = ρ • (T.solidMove i (F ρ) p : E4) := by
  obtain ⟨Ψ, hΨ, hΨ', hΨF⟩ := T.exists_solidFamily i hF hF' h h'
  obtain ⟨Φ, hΦ, hn, hl⟩ := exists_levelDiffeomorph hΨ hΨ' hε fun ρ hρ y =>
    (hΨF ρ y).trans (T.solidMove_of_forall_eq i hF (h0 ρ hρ) y)
  exact ⟨Φ, hΦ, hn, fun p ρ hρ => (hl p ρ hρ).trans (by rw [hΨF])⟩

variable {w : ℤ} {B : ℝ}

/-- **The exchange** of the two parallels, as a diffeomorphism of the sphere: it moves one solid
torus by the half turn of the discs after the half turns of the small discs. -/
def IsExchange (T : Knot.Tube L) (i : Fin m) (w : ℤ) (B : ℝ) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : Prop :=
  ∀ y, g y = T.solidMove i (fun x => Knot.slide (7 / 12) B (Knot.turning w) 1 (Knot.spins 1 x)) y

/-- The motions made of slides and half turns of the small discs, and their inverses. -/
theorem isSolidFamily_slide_spins {ℓ : ℝ → ℝ → ℂ} (hℓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ℓ p.1 p.2)
    (hper : ∀ s t, ℓ s (t + 2 * Real.pi) = ℓ s t + w * Real.pi * Complex.I) {M : ℝ}
    (hM : ∀ s t, (ℓ s t).re ≤ M) {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (B : ℝ) :
    ∃ R, Knot.IsSolidFamily R (fun s x => Knot.slide (7 / 12) B (ℓ s) (u s) (Knot.spins (v s) x)) ∧
      Knot.IsSolidFamily R
        fun s x => Knot.unspins (v s) (Knot.slide (7 / 12) B (ℓ s) (-u s) x) :=
  ⟨_, ((Knot.isSolidFamily_slide hℓ hper hM hu (7 / 12) B).mono (le_max_left _ 2)).comp
      ((Knot.isSolidFamily_spins hv).mono (le_max_right _ _)),
    ((Knot.isSolidFamily_unspins hv).mono (le_max_right _ _)).comp
      ((Knot.isSolidFamily_slide hℓ hper hM hu.neg (7 / 12) B).mono (le_max_left _ 2))⟩

/-- The motion that ends with the exchange. -/
theorem isSolidFamily_exchange (w : ℤ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (B : ℝ) :
    ∃ R, Knot.IsSolidFamily R
        (fun s x => Knot.slide (7 / 12) B (Knot.turning w) (u s) (Knot.spins (u s) x)) ∧
      Knot.IsSolidFamily R
        fun s x => Knot.unspins (u s) (Knot.slide (7 / 12) B (Knot.turning w) (-u s) x) :=
  isSolidFamily_slide_spins (ℓ := fun _ => Knot.turning w) (M := 0)
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    (fun _ => Knot.turning_add_two_pi w) (fun _ t => by simp [Knot.turning]) hu hu B

/-- **The exchange exists** and is isotopic to the identity. -/
theorem exists_isExchange (T : Knot.Tube L) (i : Fin m) (w : ℤ) (B : ℝ) :
    ∃ g, IsExchange T i w B g ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g := by
  obtain ⟨R, hF, hF'⟩ := isSolidFamily_exchange w contDiff_id B
  obtain ⟨Ψ, hΨ, -, hΨF⟩ := T.exists_solidFamily i hF hF'
    (fun s x => by rw [Knot.slide_neg_slide, Knot.unspins_spins])
    (fun s x => by rw [Knot.spins_unspins, Knot.slide_slide_neg])
  refine ⟨Ψ 1, fun y => hΨF 1 y, preserves_of_isotopicRefl
    (Manifold.IsSmoothlyIsotopicRefl.of_family hΨ (fun y => ?_) fun y => rfl)⟩
  exact (hΨF 0 y).trans (T.solidMove_of_forall_eq i hF (s := 0)
    (fun x => by rw [id, Knot.spins_zero, Knot.slide_zero]) y)

/-- The exchange on the solid torus. -/
theorem IsExchange.apply {T : Knot.Tube L} {g} (hg : IsExchange T i w B g) (x : ℝ × ℂ) :
    g (T i x) = T i (Knot.slide (7 / 12) B (Knot.turning w) 1 (Knot.spins 1 x)) := by
  obtain ⟨R, hF, -⟩ := isSolidFamily_exchange w contDiff_id B
  rw [hg]
  exact T.solidMove_apply i hF 1 x

/-- The exchange fixes the other solid tori. -/
theorem IsExchange.apply_of_ne {T : Knot.Tube L} {l : Fin m} {g} (hg : IsExchange T i w B g)
    (hl : l ≠ i) (x : ℝ × ℂ) : g (T l x) = T l x := by
  obtain ⟨R, hF, -⟩ := isSolidFamily_exchange w contDiff_id B
  rw [hg]
  exact T.solidMove_of_ne hF 1 hl x

/-- **The exchange carries the cable to itself.** -/
theorem IsExchange.isMappedTo (hw : Odd w) (hB : 1 / 36 ≤ B) {T : Knot.Tube L} {g}
    (hg : IsExchange T i w B g) (h1 : c.1 i = 2) (h2 : c.2 i = 0)
    (hσ : ∀ a : Strand c, a.1 = i → σ.onStrands a ≠ a)
    (hσ' : ∀ a : Strand c, a.1 ≠ i → σ.onStrands a = a) :
    (cable T c).IsMappedTo g (cable T c) := by
  refine isMappedTo_cable_of_shift (σ := σ) fun a t => ?_
  by_cases ha : a.1 = i
  · have hn : ∀ᶠ x : ℝ × ℂ in 𝓝 (t, a.point), Complex.normSq (x.2 - a.point) ≤ 1 / 300 := by
      have hc : Continuous fun x : ℝ × ℂ => Complex.normSq (x.2 - a.point) :=
        Complex.continuous_normSq.comp (continuous_snd.sub continuous_const)
      refine (hc.tendsto (t, a.point)).eventually_le_const ?_
      simp
    filter_upwards [hn] with x hx
    rw [Strand.point_exchange h1 h2 hσ ha, ha, hg.apply, show x = (x.1, x.2) from rfl,
      Knot.slide_spins_of_near hw hB (Strand.point_of_two h1 h2 ha).1 hx]
    exact T.periodic i _ _
  · refine Eventually.of_forall fun x => ?_
    rw [hg.apply_of_ne ha, hσ' a ha, sub_self, add_zero]

end Lasagna

end
