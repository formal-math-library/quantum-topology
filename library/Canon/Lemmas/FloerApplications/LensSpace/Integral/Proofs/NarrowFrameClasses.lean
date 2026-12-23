/-
The classes of the winding diagrams of a narrow frame at a given slope.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.NarrowClasses
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingRank

/-!
# The classes of a narrow frame

For a frame with `d` circles whose turns lie in `[1 - d, 0]`, and a slope `n > d`, each label
`t` with `0 ≤ t ≤ d - 1` is that of a class of some winding diagram of slope `n` that lies over the
generators of the knot's diagram.  The label is kept along Whitney discs and all its classes are
odd.  This is what the comparison of a class with a hook and the count of classes take.

## Main results

* `FarFloer.LensSpace.exists_frame_class`
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {Hb H : Fin d → ℝ → ℝ}

/-- **The class of a label at a slope.**  For lifts with no turn between the meridian and the
longitude where they cross and with turns in `[1 - d, 0]`, the winding diagram of some split of a
slope `n > d` has a label that discs keep, with odd classes, one of which lies over the generators
of the knot's diagram with `k = a + t` plus their turns full turns. -/
theorem exists_frame_class
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hC : H F.μ 0 = Hb F.μ F.s₀)
    (hbase : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ ∈ Icc (1 - (d : ℤ)) 0)
    (hlong : ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
      longTurns H τ ∈ Icc (1 - (d : ℤ)) 0)
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) {n t : ℤ}
    (hn : (d : ℤ) < n) (ht : t ∈ Icc 0 ((d : ℤ) - 1)) :
    ∃ a b : ℕ, ((a + b + 1 : ℕ) : ℤ) = n ∧
      ∃ lab : (F.tripleW a b).Generator 0 1 → ZMod (a + b + 1),
        (∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
          x.1 y.1) → lab y = lab x) ∧
        (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∃ (r : ZMod (a + b + 1))
          (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
            {x // lab x ∈ ({r} : Set (ZMod (a + b + 1)))}),
          ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
            v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
            t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
            (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
              (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j) := by
  classical
  have : T2Space S := F.isOfType.t2Space
  obtain ⟨a, b, hab, hclass⟩ := exists_narrow_class hW WindingFrame.isMiddle (by norm_num)
    F.isCurveFamily_core F.isCurveFamily_winding (C := 0) (by simp [hC]) (m := 1 - (d : ℤ))
    (M := 0) (by have := F.μ.isLt; omega) hbase (fun τ hτ => by simpa using hlong τ hτ)
    (n := n) (t := t) (by omega) (by have := ht.1; omega) (by have := ht.2; omega)
  obtain ⟨Hw, hHw, h0⟩ :=
    exists_windingLift_init hW.isRadius hW.isBand a b WindingFrame.isMiddle (by norm_num)
      (hW.isLift F.μ)
  obtain ⟨E, hE⟩ := hclass hHw h0
  refine ⟨a, b, hab, fun x => surgeryLabel (a + b + 1) (F.winding a b) (update H F.μ Hw) x.1, ?_⟩
  -- the degrees
  have hHmG : ∀ s, Circle.exp (Hb F.μ s) = F.map (F.band F.μ (s, 0)) := fun s => by
    rw [hW.isLift_meridian.2, hW.meridian]
  obtain ⟨-, hdeg⟩ := hW.isRadius.windingLift_outside hW.isBand WindingFrame.isMiddle (by norm_num)
    hW.isLift_meridian.1 hHmG hW.degree_meridian (hW.isLift F.μ) hHw h0 (n := 0)
    (fun θ => by simp [hW.degree_zero F.μ θ])
  let deg : Fin d → ℤ := fun j => if j = F.μ then 0 - (a + b + 1 : ℤ) else 0
  have hH : ∀ j, IsCircleLift F.map (F.winding a b j) (update H F.μ Hw j) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [WindingFrame.winding, windingFamily] using hHw
    · simpa [WindingFrame.winding, windingFamily, hj] using hW.isLift j
  have hdj : ∀ j θ, update H F.μ Hw j (θ + 2 * π) = update H F.μ Hw j θ + deg j * (2 * π) :=
    fun j θ => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [deg] using hdeg θ
    · simpa [deg, hj] using hW.degree_zero j θ
  have hN : ∀ j, (deg j : ZMod (a + b + 1)) = 0 := fun j => by
    simp only [deg]
    split_ifs
    · rw [zero_sub, Int.cast_neg, neg_eq_zero]
      exact_mod_cast ZMod.natCast_self (a + b + 1)
    · exact Int.cast_zero
  obtain ⟨Φ, R, m, hΦ, hμ, hw⟩ := F.exists_cutPotential
  refine ⟨fun x y ⟨ψ⟩ => surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
      (F.isCurveFamily_winding a b) hW.apply_one hH hdj hN ψ,
    fun l => odd_card_surgeryLabel hΦ hW.apply_one hW.disjoint (F.isCurveFamily_winding a b)
      (hw a b) hH hdj hN (F.finite_winding_lower a b) (F.isCurveFamily_core.continuous F.μ) hμ
      hW.isLift_meridian hW.degree_meridian (F.finite_core_lower F.μ)
      (r₀ := ((0 - a - t : ℤ) : ZMod (a + b + 1))) (Nat.card_congr E ▸ hodd) l,
    _, E, hE⟩

end FarFloer.LensSpace
