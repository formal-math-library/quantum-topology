/-
Tests of the standard systems of six curves.
-/
import Canon.DAHA.GenusTwo.Curves
import Canon.DAHA.GenusTwo.Curves.Witnesses.Standard
import Canon.Lemmas.Surface.SmoothLoop

/-!
# Tests for the six curves of a surface of genus two
-/

noncomputable section

namespace GenusTwoDAHA

namespace CurveTests

open Surface Set
open scoped Manifold ContDiff

/-- On the standard surface of genus two the seams and the three ovals on the axis form a standard
system. -/
theorem exists_isStandardLoopSystem : ∃ (Sg : Surface.ClosedOriented (standard 2) 2)
    (C : Loop → Set (standard 2)), IsStandardLoopSystem Sg C :=
  ⟨⟨standardOrientation 2, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩,
    StandardSurface.standardLoops, StandardSurface.isStandardLoopSystem_standardLoops _⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S}

/-- Each of the six curves is connected. -/
theorem isPreconnected_curve (h : IsStandardLoopSystem Sg C) (l : Loop) : IsPreconnected (C l) := by
  obtain ⟨γ, hγ, -, -, hl⟩ := h.isSmoothLoop l
  exact hl ▸ isPreconnected_range hγ.continuous

/-- Each `B` curve meets the two `A` curves of the other indices. -/
theorem inter_nonempty (h : IsStandardLoopSystem Sg C) {i k : Fin 3} (hik : i ≠ k) :
    (C (.A i) ∩ C (.B k)).Nonempty := by
  obtain ⟨φ, -, hφ, -, -⟩ := h.crossOnce i k hik
  rw [hφ]
  exact singleton_nonempty _

/-- The three `A` curves are three different curves. -/
theorem injective_A (h : IsStandardLoopSystem Sg C) :
    Function.Injective fun k => C (.A k) := by
  intro i j he
  by_contra hij
  obtain ⟨k, hk⟩ : ∃ k, i ≠ k := (by decide : ∀ i : Fin 3, ∃ k, i ≠ k) i
  obtain ⟨x, hx, -⟩ := inter_nonempty h hk
  exact Set.disjoint_left.1 (h.disjointA hij) hx ((congrArg (x ∈ ·) he).mp hx)

/-- One curve repeated six times is not a standard system. -/
theorem not_isStandardLoopSystem_const (c : Set S) :
    ¬ IsStandardLoopSystem Sg fun _ => c := fun h =>
  absurd (injective_A h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Interchanging two `A` curves and keeping the `B` curves destroys the incidence. -/
theorem not_isStandardLoopSystem_swap (h : IsStandardLoopSystem Sg C) :
    ¬ IsStandardLoopSystem Sg (fun
      | .A k => C (.A (Equiv.swap 0 1 k))
      | .B k => C (.B k)) := by
  intro h'
  obtain ⟨x, hx⟩ := inter_nonempty h' (i := 1) (k := 0) (by decide)
  simp only [Equiv.swap_apply_right] at hx
  exact Set.disjoint_left.1 (h.disjointAB 0) hx.1 hx.2

/-- Of the nine pairs of an `A` and a `B` curve six meet: each `B` curve
misses exactly the `A` curve of its index. -/
theorem disjoint_iff (h : IsStandardLoopSystem Sg C) (i k : Fin 3) :
    Disjoint (C (.A i)) (C (.B k)) ↔ i = k := by
  refine ⟨fun hd => ?_, fun e => e ▸ h.disjointAB i⟩
  by_contra hik
  obtain ⟨x, hx, hx'⟩ := inter_nonempty h hik
  exact Set.disjoint_left.1 hd hx hx'

/-- Two of the six curves are disjoint unless they are the same curve or an `A` curve and a `B`
curve of different indices: the pattern of the figure. -/
theorem disjoint_curves_iff (h : IsStandardLoopSystem Sg C) (l l' : Loop) :
    Disjoint (C l) (C l') ↔ l ≠ l' ∧ ∀ i k : Fin 3, i ≠ k →
      ¬ (l = .A i ∧ l' = .B k) ∧ ¬ (l = .B k ∧ l' = .A i) := by
  refine ⟨fun hd => ⟨?_, fun i k hik => ⟨?_, ?_⟩⟩, fun hl => ?_⟩
  · rintro rfl
    obtain ⟨γ, -, -, -, hγ⟩ := h.isSmoothLoop l
    exact Set.disjoint_left.1 hd (hγ ▸ mem_range_self 1) (hγ ▸ mem_range_self 1)
  · rintro ⟨rfl, rfl⟩
    exact hik ((disjoint_iff h i k).1 hd)
  · rintro ⟨rfl, rfl⟩
    exact hik ((disjoint_iff h i k).1 hd.symm)
  · rcases l with i | i <;> rcases l' with j | j
    · exact h.disjointA fun e => hl.1 (e ▸ rfl)
    · rcases eq_or_ne i j with rfl | hij
      · exact h.disjointAB i
      · exact absurd ⟨rfl, rfl⟩ (hl.2 i j hij).1
    · rcases eq_or_ne j i with rfl | hij
      · exact (h.disjointAB j).symm
      · exact absurd ⟨rfl, rfl⟩ (hl.2 j i hij).2
    · exact h.disjointB fun e => hl.1 (e ▸ rfl)

end CurveTests

end GenusTwoDAHA

end
