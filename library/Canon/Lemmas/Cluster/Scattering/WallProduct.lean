import Canon.Cluster.Scattering.BrokenLine
import Canon.Lemmas.Cluster.Scattering.WallAutomorphism

/-!
# The product of the wall functions through a point

To each order finitely many walls of a diagram are non-trivial, so the product of their
functions through a point is a series. It gives the bending coefficients of broken lines and the
series crossed at each time of a crossing list.

## Main definitions

* `Cluster.ScatteringDiagram.wallProductAt`.

## Main statements

* `Cluster.ScatteringDiagram.coeff_wallProductAt_eq`: the product stabilises in each degree.
* `Cluster.ScatteringDiagram.bendCoeff_eq_wallProductAt`.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

namespace ScatteringDiagram

/-- The walls through a point that are non-trivial to the order `N`. -/
noncomputable def wallsAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (y : ι → ℝ) : Finset (Wall B k) :=
  open Classical in (𝔇.finite_nontrivialAt N).toFinset.filter fun W => y ∈ W.support

/-- The product of the functions of the walls through a point that are non-trivial to the order
`N`. -/
noncomputable def wallProductAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (y : ι → ℝ) :
    PowerSeries k :=
  ∏ W ∈ 𝔇.wallsAt N y, W.series

/-- Membership in the walls through a point. -/
theorem mem_wallsAt {𝔇 : ScatteringDiagram B k} {N : ℕ} {y : ι → ℝ} {W : Wall B k} :
    W ∈ 𝔇.wallsAt N y ↔ W ∈ 𝔇.walls ∧ y ∈ W.support ∧ W.NontrivialAt N := by
  simp [wallsAt, and_comm, and_assoc]

/-- The product of wall functions has constant term one. -/
theorem constantCoeff_wallProductAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (y : ι → ℝ) :
    PowerSeries.constantCoeff (𝔇.wallProductAt N y) = 1 := by
  rw [wallProductAt, map_prod]
  exact Finset.prod_eq_one fun W _ => W.series_constantCoeff

/-- A coefficient of the product does not depend on the order, once it is large enough for the
common normal of the walls at the point. -/
theorem coeff_wallProductAt_eq (𝔇 : ScatteringDiagram B k) {n : ex →₀ ℕ} {y : ι → ℝ}
    (hy : ∀ W ∈ 𝔇.walls, y ∈ W.support → W.normal = n) {N N' j : ℕ} (hj : j * n.degree ≤ N)
    (hN : N ≤ N') :
    PowerSeries.coeff j (𝔇.wallProductAt N y) = PowerSeries.coeff j (𝔇.wallProductAt N' y) := by
  classical
  have hsub : 𝔇.wallsAt N y ⊆ 𝔇.wallsAt N' y := fun W hW => by
    obtain ⟨h1, h2, i, hi, hiN, hc⟩ := mem_wallsAt.1 hW
    exact mem_wallsAt.2 ⟨h1, h2, i, hi, hiN.trans hN, hc⟩
  set P := ∏ W ∈ 𝔇.wallsAt N' y \ 𝔇.wallsAt N y, W.series
  have hP : PowerSeries.X ^ (j + 1) ∣ P - 1 := by
    refine Finset.prod_induction _ (fun g => PowerSeries.X ^ (j + 1) ∣ g - 1)
      (fun a b ha hb => X_pow_dvd_mul_sub_one ha hb) (by simp) fun W hW => ?_
    rw [Finset.mem_sdiff, mem_wallsAt, mem_wallsAt] at hW
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := hW
    refine PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_
    rw [map_sub, PowerSeries.coeff_one]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [W.series_constantCoeff]
    · rw [if_neg hi0, sub_zero]
      by_contra hne
      refine h3 ⟨h1, h2, i, Nat.pos_of_ne_zero hi0, ?_, hne⟩
      rw [hy W h1 h2]
      exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hi)).trans hj
  have hprod : 𝔇.wallProductAt N' y = P * 𝔇.wallProductAt N y := by
    rw [wallProductAt, wallProductAt, Finset.prod_sdiff hsub]
  have h := PowerSeries.X_pow_dvd_iff.1 (Dvd.dvd.mul_right hP (𝔇.wallProductAt N y)) j
    (Nat.lt_succ_self j)
  rw [sub_one_mul, ← hprod, map_sub, sub_eq_zero] at h
  exact h.symm

/-- The bending coefficient is read off the product of the wall functions. -/
theorem bendCoeff_eq_wallProductAt [DecidableEq ι] (𝔇 : ScatteringDiagram B k) (q : kˣ)
    (x : ι → ℝ) (n : ex →₀ ℕ) (m : ι → ℤ) (j : ℕ) :
    𝔇.bendCoeff q x n m j = ((q ^ ((j : ℤ) * wallHeight n m) : kˣ) : k) *
      PowerSeries.coeff j
        (wallFactor q (𝔇.wallProductAt (j * n.degree) x) (wallHeight n m)) := by
  classical
  rw [bendCoeff]
  congr 2
  rw [finprod_cond_eq_prod_of_cond_iff
    (t := 𝔇.wallsAt (j * n.degree) x) _ fun {W} _ => mem_wallsAt.symm, wallProductAt]
  simp only [wallFactor, map_prod]
  exact Finset.prod_comm

/-- The series crossed by a path at one time of a crossing list is the product at that point. -/
theorem IsCrossingList.prod_filter_eq {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ} {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    [DecidablePred fun x : ℝ × Wall B k => x.1 = t] :
    ((l.filter fun x => x.1 = t).map fun x => x.2.series).prod = 𝔇.wallProductAt N (γ t) := by
  classical
  set l' := (l.filter fun x => x.1 = t).map Prod.snd with hl'
  have hnd : l'.Nodup := (hl.1.filter _).map_on fun x hx y hy h => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) h
  have hset : l'.toFinset = 𝔇.wallsAt N (γ t) := by
    ext W
    simp only [hl', List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      mem_wallsAt]
    constructor
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      obtain ⟨-, -, h1, h2, h3⟩ := (hl.2.2 x).1 hx
      exact ⟨h1, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(t, W), ⟨(hl.2.2 (t, W)).2 ⟨ht0, ht1, h1, h3, h2⟩, rfl⟩, rfl⟩
  rw [wallProductAt, ← hset, List.prod_toFinset _ hnd, hl', List.map_map]
  rfl

end ScatteringDiagram

end Cluster
