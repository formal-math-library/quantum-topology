import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagCones
import Canon.Lemmas.Checks.Proofs.PointedMorita.HyperplaneBoxes

/-!
# Open boxes in Euclidean space with a flag

An open box that meets the subspace of `ℝⁿ` on which the first `k` coordinates vanish is a basic
neighbourhood, for the strata of the flag of such subspaces, of any of its points there.  Its link
is the unit sphere of `ℝᵏ`.

## Main results

* `Topology.isBasicNbhd_of_flagDepth`: basic neighbourhoods from coordinates.
* `Topology.isBasicNbhd_box_flag`
-/

universe u

open TopologicalSpace

noncomputable section

namespace Topology

/-- The number of leading coordinates that vanish depends only on which of the first `k` do. -/
theorem flagDepth_congr {k n n' : ℕ} {x : Fin n → ℝ} {x' : Fin n' → ℝ}
    (h : ∀ r ≤ k, (∀ d : Fin n, (d : ℕ) < r → x d = 0) ↔ ∀ d : Fin n', (d : ℕ) < r → x' d = 0) :
    flagDepth k x = flagDepth k x' := by
  refine (Nat.findGreatest_eq_iff.2 ⟨Nat.findGreatest_le k, fun h₀ => ?_, fun r h₁ h₂ => ?_⟩)
  · exact (h _ (Nat.findGreatest_le k)).2 (Nat.findGreatest_of_ne_zero rfl h₀)
  · exact fun h' => Nat.findGreatest_is_greatest h₁ h₂ ((h r h₂).1 h')

/-- An open subset of a filtered space is a basic neighbourhood of a point if it has coordinates in
which its strata are those of the flag of the subspaces on which the first `r` coordinates vanish,
`r ≤ k`, and the first `k` coordinates of the point vanish. -/
theorem isBasicNbhd_of_flagDepth {X : Type u} [TopologicalSpace X] {s : X → ℕ} {n k : ℕ}
    (hk : k ≤ n) {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    (hP : P (n - k) (FlagLink.{u} k) (linkStrata k)) {U : Opens X} (φ : U ≃ₜ (Fin n → ℝ))
    (hφ : ∀ y : U, s y = n - flagDepth k (φ y)) {x : X} (hx : x ∈ U)
    (h₀ : ∀ d : Fin n, (d : ℕ) < k → φ ⟨x, hx⟩ d = 0) : IsBasicNbhd P s U x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left] at hP
  obtain ⟨e, he₀, he⟩ := exists_homeomorph_cone_link.{u} k
  have hxk : s x = m := by
    have : flagDepth k (φ ⟨x, hx⟩) = k := Nat.findGreatest_eq h₀
    exact (hφ ⟨x, hx⟩).trans (by rw [this, Nat.add_sub_cancel_left])
  refine ⟨hx, FlagLink k, inferInstance, inferInstance, linkStrata k, ?_⟩
  rw [hxk]
  let χ := φ.trans (Homeomorph.subRight (φ ⟨x, hx⟩))
  let ψ := (χ.trans (Fin.appendHomeomorph k m).symm).trans ((Homeomorph.prodComm _ _).trans
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.prodCongr e))
  have hψ : χ ⟨x, hx⟩ = 0 := sub_self _
  refine ⟨ψ, hP, fun y => ?_, Prod.ext ?_ ?_⟩
  · refine (hφ y).trans (Eq.trans ?_ (he m fun i => χ y (Fin.castAdd m i)).symm)
    have h₁ : ∀ d : Fin k, χ y (Fin.castAdd m d) = φ y (Fin.castAdd m d) := fun d =>
      sub_eq_self.2 (h₀ _ d.isLt)
    exact congrArg₂ (· - ·) (Nat.add_comm k m) (flagDepth_congr fun r hr =>
      ⟨fun h d hd => (h₁ d).trans (h _ hd),
        fun h d hd => (h₁ ⟨d, hd.trans_le hr⟩).symm.trans (h _ hd)⟩)
  · change (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => χ ⟨x, hx⟩ (Fin.natAdd k i)) = 0
    rw [hψ]
    exact (EuclideanSpace.equiv (Fin m) ℝ).symm.map_zero
  · change e (fun i => χ ⟨x, hx⟩ (Fin.castAdd m i)) = _
    rw [hψ]
    exact he₀

/-- **A box that meets the subspace on which the first `k` coordinates vanish** is a basic
neighbourhood of any of its points there. -/
theorem isBasicNbhd_box_flag {n k : ℕ} (hk : k ≤ n) {lo hi : Fin n → ℝ}
    {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    (hP : P (n - k) (FlagLink.{u} k) (linkStrata k)) {U : Opens (ULift.{u} (Fin n → ℝ))}
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) {x : ULift.{u} (Fin n → ℝ)}
    (hx : x ∈ U) (h₀ : ∀ d : Fin n, (d : ℕ) < k → x.down d = 0) :
    IsBasicNbhd P (flagStrata n k) U x := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_box hU hx
  refine isBasicNbhd_of_flagDepth hk hP φ (fun y => ?_) hx fun d _ => (hφ _ d).2 rfl
  refine congrArg (n - ·) (flagDepth_congr fun r hr => forall₂_congr fun d hd => ?_)
  rw [hφ, h₀ d (hd.trans_le hr)]

end Topology
