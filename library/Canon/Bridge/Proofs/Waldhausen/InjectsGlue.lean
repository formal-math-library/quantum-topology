/-
A zero set that injects in both halves injects in their union, and so does anything above it.
-/
import Canon.Bridge.Proofs.Waldhausen.InnermostFilling
import Canon.Bridge.Proofs.Waldhausen.Layer
import Canon.Bridge.Proofs.Waldhausen.LayerMoves
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs

/-!
# Gluing along an injective zero set

Let a regular zero set lie in the interior of a set and inject in both halves into which it cuts
the set.  A singular disc of the set with rim in one half can be collapsed near the zero set and
filled there, so that it lies in that half.

## Main results

* `WaldhausenSphere.injectsIn_neg_iff`
* `WaldhausenSphere.exists_disc_nonneg`, `WaldhausenSphere.exists_disc_nonpos`
* `WaldhausenSphere.injectsIn_of_halves`
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] {g : N → ℝ}

/-- A zero set injects in a set as a zero set of the opposite function does. -/
theorem injectsIn_neg_iff {A : Set N} : InjectsIn (fun x => -g x) A ↔ InjectsIn g A := by
  have key : ∀ {f f' : N → ℝ}, (∀ x, f x = 0 ↔ f' x = 0) → InjectsIn f A → InjectsIn f' A := by
    intro f f' hff h F γ hF hFA hγF
    let i : C({x // f x = 0}, {x // f' x = 0}) :=
      ⟨fun x => ⟨x.1, (hff _).1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let γ' : C(Circle, {x // f x = 0}) :=
      ⟨fun u => ⟨(γ u).1, (hff _).2 (γ u).2⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    exact (h F γ' hF hFA hγF).comp_right i
  exact ⟨key fun x => neg_eq_zero, key fun x => neg_eq_zero.symm⟩

/-- A zero set that injects in a set has its loops fillable there. -/
theorem InjectsIn.fillable {A : Set N} (h : InjectsIn g A) :
    Fillable A {x | g x = 0} {x | g x = 0} := fun F hF hFA hFS => by
  let γ : C(Circle, {x // g x = 0}) :=
    ⟨fun u => ⟨F u, hFS (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩,
      (hF.comp_continuous continuous_subtype_val fun u =>
        mem_closedBall_zero_iff.2 (Circle.norm_coe u).le).subtype_mk _⟩
  obtain ⟨G, hG, hGS, hGγ⟩ := (nullhomotopic_iff_exists_disc (Z := {x | g x = 0}) γ).1
    (h F γ hF hFA fun _ => rfl)
  exact ⟨G, hG, hGS, fun z hz => hGγ ⟨z, hz⟩⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡 3) ∞ N] {U : Set N}

/-- A singular disc of a set with rim where `0 ≤ g` gives one in that half with the same rim, when
the zero set of `g` injects in both halves. -/
theorem exists_disc_nonneg (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hint : ∀ x, g x = 0 → x ∈ interior U) (hneg : InjectsIn g (U ∩ {x | g x ≤ 0}))
    (hpos : InjectsIn g (U ∩ {x | 0 ≤ g x})) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFU : MapsTo F (closedBall 0 1) U) (hrim : MapsTo F (sphere 0 1) {x | 0 ≤ g x}) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) (U ∩ {x | 0 ≤ g x}) ∧ EqOn F' F (sphere 0 1) := by
  classical
  obtain ⟨m, hm, hout⟩ := isOpen_interior.isClosed_compl.isCompact.exists_forall_le'
    hg.continuous.abs.continuousOn (a := 0)
    fun x (hx : x ∉ interior U) => abs_pos.2 fun h0 => hx (hint x h0)
  obtain ⟨η, r, hη, hηm, hr, hr0, hrfix, hrη, hrpos, hrneg, hrsmall⟩ :=
    exists_collapse hg hreg (half_pos hm)
  -- the collapse of the lower half of the collar
  set r' : N → N := fun x => if g x ≤ 0 then r x else x
  have hr'c : Continuous r' := continuous_if_le hg.continuous continuous_const hr.continuousOn
    continuous_id.continuousOn fun x hx => hr0 x hx
  have hr'id : ∀ x, 0 ≤ g x → r' x = x := fun x hx => by
    by_cases h0 : g x ≤ 0
    · simp only [r', if_pos h0, hr0 x (le_antisymm h0 hx)]
    · simp only [r', if_neg h0]
  have hr'U : ∀ x ∈ U, r' x ∈ U := fun x hx => by
    rcases le_total 0 (g x) with h0 | h0
    · rwa [hr'id x h0]
    · simp only [r', if_pos h0]
      rcases le_total |g x| (2 * η) with h1 | h1
      · exact interior_subset
          (by_contra fun hn => (hout _ hn).not_gt ((hrsmall x h1).trans_lt (by linarith)))
      · rwa [hrfix x h1]
  have hzero : ∀ x, -η ≤ g x → g x ≤ 0 → g (r' x) = 0 := fun x h1 h2 => by
    simp only [r', if_pos h2]
    exact hrη x (abs_le.2 ⟨h1, by linarith⟩)
  obtain ⟨G, hG, hGA, hGg⟩ := exists_disc_of_fillable (A := U ∩ {x | 0 ≤ g x})
    (B := U ∩ {x | g x ≤ 0}) (S := {x | g x = 0}) (W := {x | g x = 0})
    (fun x hx => ⟨interior_subset (hint x hx), le_of_eq hx.symm⟩)
    (fun x hx => ⟨interior_subset (hint x hx), le_of_eq hx⟩) subset_rfl hpos.fillable hneg.fillable
    (g := r' ∘ F) (hr'c.comp_continuousOn hF) (f := fun z => g (F z) + η / 2)
    ((hg.continuous.comp_continuousOn hF).add continuousOn_const) (η := η / 4) (by positivity)
    (fun z hz => by
      have : 0 ≤ g (F z) := hrim hz
      linarith)
    (fun z hz hfz => ⟨hr'U _ (hFU hz), by
      rcases le_total 0 (g (F z)) with h0 | h0
      · show 0 ≤ g (r' (F z))
        rwa [hr'id _ h0]
      · exact (hzero _ (by linarith) h0).ge⟩)
    (fun z hz hfz => ⟨hr'U _ (hFU hz), by
      show g (r' (F z)) ≤ 0
      simp only [r', if_pos (show g (F z) ≤ 0 by linarith)]
      exact hrneg _ (by linarith)⟩)
    fun z _ hfz => by
      obtain ⟨h1, h2⟩ := abs_le.1 hfz
      exact hzero _ (by linarith) (by linarith)
  exact ⟨G, hG, hGA, fun z hz => (hGg hz).trans (hr'id _ (hrim hz))⟩

/-- A singular disc of a set with rim where `g ≤ 0` gives one in that half with the same rim, when
the zero set of `g` injects in both halves. -/
theorem exists_disc_nonpos (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hint : ∀ x, g x = 0 → x ∈ interior U) (hneg : InjectsIn g (U ∩ {x | g x ≤ 0}))
    (hpos : InjectsIn g (U ∩ {x | 0 ≤ g x})) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFU : MapsTo F (closedBall 0 1) U) (hrim : MapsTo F (sphere 0 1) {x | g x ≤ 0}) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) (U ∩ {x | g x ≤ 0}) ∧ EqOn F' F (sphere 0 1) := by
  have h := exists_disc_nonneg (g := fun x => -g x) hg.neg
    (fun x hx hd => hreg x (neg_eq_zero.1 hx)
      (neg_eq_zero.1 ((mfderiv_neg (f := g) (x := x)).symm.trans hd)))
    (fun x hx => hint x (neg_eq_zero.1 hx)) (U := U)
    (by simpa only [neg_nonpos, injectsIn_neg_iff] using hpos)
    (by simpa only [neg_nonneg, injectsIn_neg_iff] using hneg) hF hFU
    (fun z hz => show 0 ≤ -g (F z) from neg_nonneg.2 (hrim hz))
  simpa only [neg_nonneg] using h

/-- A zero set in the interior of a set that injects in both halves injects in the set. -/
theorem injectsIn_of_halves (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hint : ∀ x, g x = 0 → x ∈ interior U) (hneg : InjectsIn g (U ∩ {x | g x ≤ 0}))
    (hpos : InjectsIn g (U ∩ {x | 0 ≤ g x})) : InjectsIn g U := fun F γ hF hFU hγF => by
  obtain ⟨F', hF', hF'A, hF'F⟩ := exists_disc_nonneg hg hreg hint hneg hpos hF hFU
    fun z hz => by
      show 0 ≤ g (F z)
      rw [← hγF ⟨z, hz⟩]
      exact (γ ⟨z, hz⟩).2.ge
  exact hpos F' γ hF' hF'A fun u =>
    (hγF u).trans (hF'F (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).symm

end WaldhausenSphere
