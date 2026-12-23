/-
The index of holomorphic discs with whole copies of the surface.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Level
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The index of discs with copies of the surface

A holomorphic disc contributes its Maslov index to the index of a curve over the strip, and each
copy of the surface contributes two. A curve that is not constant has index at least one.

## Main results

* `FloerAnalysis.eq_zero_of_forall_eq`: constant discs do not contain the basepoint.
* `FloerAnalysis.IsLevel.one_le_index`: the index of a level.
-/

open Complex HeegaardFloer Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {z : S} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {y x : SymmetricProductSpace S g}
  {l k : ℕ}

omit [Nonempty S] in
/-- **Constant discs** do not contain the basepoint. -/
theorem eq_zero_of_forall_eq (hu : IsWhitneyDisk (torus fun j => range (a j))
      (torus fun j => range (b j)) y x u) (h0 : ∀ w, u w = x) (hza : ∀ j, z ∉ range (a j))
    (hzb : ∀ j, z ∉ range (b j)) {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk
      (fun j => range (a j)) (fun j => range (b j)) z (Quot.mk _ ⟨u, hu⟩) n) : n = 0 := by
  have hu' (w : ℂ) : diskExtension u w = x := by
    rw [diskExtension]
    split_ifs
    exacts [h0 _, h0 _]
  refine DiagramClasses.hasClassMultiplicity_unique hza hzb hn ⟨u, hu, rfl, ∅, fun _ => 0,
    fun w _ => ⟨?_, fun h => absurd h (by simp)⟩, fun w h => absurd h (by simp), rfl⟩
  rintro ⟨p, hp, j, rfl⟩
  obtain ⟨t, ht, h4⟩ := h0 ⟨1, by simp⟩ ▸ hu.2.2.1 ⟨1, by simp⟩ (by simp) (by simp)
  obtain ⟨i, hi⟩ := mem_points_mk.1 (h4.trans ((hu' w).symm.trans hp.symm) ▸
    mem_points_mk.2 ⟨j, rfl⟩ : p j ∈ points (SymmetricProductSpace.mk t))
  exact (hza i (hi ▸ ht i)).elim

/-- **The index of a level** that is not constant: it is at least one, and if it is one, there are
no copies of the surface. -/
theorem IsLevel.one_le_index (h : IsLevel z a b N u y x l k) (hza : ∀ j, z ∉ range (a j))
    (hzb : ∀ j, z ∉ range (b j))
    (hN : l = k → ∃ ζ ∈ verticalStrip 0 1, ∃ p ≠ z, p ∉ points x ∧ N ζ p ≠ 0) {μ : ℤ}
    (hμ : 1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x) : ∃ n : ℤ, HasClassMultiplicity SymmetricProductSpace.mk
      (fun j => range (a j)) (fun j => range (b j)) z (Quot.mk _ ⟨u, h.isWhitneyDisk⟩) n ∧
        1 ≤ μ + 2 * (k - l - n) ∧ (μ + 2 * (k - l - n) = 1 → μ = 1 ∧ n = k - l ∧
          ∀ ζ ∈ verticalStrip 0 1, ∀ p, N ζ p ≠ ⊤) := by
  classical
  obtain ⟨n, hn, hln, htop⟩ := h.exists_multiplicity
  refine ⟨n, hn, ?_, fun h1 => ⟨by omega, by omega, htop (by omega)⟩⟩
  obtain h1 | ⟨rfl, hu⟩ := hμ
  · omega
  by_contra h1
  have h2 : l + n = k := by omega
  have hu' (w : ℂ) : diskExtension u w = x := by
    rw [diskExtension]
    split_ifs
    exacts [hu _, hu _]
  have h4 := eq_zero_of_forall_eq h.isWhitneyDisk hu hza hzb hn
  obtain ⟨ζ, hζ, p, -, hp, hpN⟩ := hN (by omega)
  refine hpN ?_
  rw [← h.count_eq ζ hζ (htop h2 ζ hζ) p, stripForm, hu', Multiset.count_eq_zero.2 hp,
    Nat.cast_zero]

end FloerAnalysis
