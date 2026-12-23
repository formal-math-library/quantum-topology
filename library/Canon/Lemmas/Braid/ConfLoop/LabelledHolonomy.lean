/-
The labelled holonomy of a winding system of curves.
-/
import Canon.Lemmas.Braid.ConfLoop.AngularClosure
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.SlotConj

/-!
# The labelled holonomy of a winding system of curves

The holonomy of a system of closed curves that wind around the vertical axis is a braid whose
slots are the points of the curves in the half-plane at the angle `0`, from the outermost to
the innermost; labelling every slot by the curve through it gives a labelled braid
(`Braid.IsLHolonomyOf`).  The labelled holonomies of the two ends of a continuous family of
winding systems are labelled Markov equivalent, and the labelled holonomy of the closed braid
of a word is the braid of the word with the slots labelled by the components.
-/

open Real Set

open scoped Manifold

namespace Braid

variable {C : Type*}

/-- The braid `g` on `m + 1` strands, with the labels `lab` of its slots, is the labelled
holonomy of the system of curves `γ`, which winds around the vertical axis: `g` is the holonomy
of the strands of `γ` over a full turn, and the slot `j` has the label `c` if the point in the
slot `j` at the angle `0` lies on the curve `γ c`. -/
def IsLHolonomyOf {m : ℕ} (γ : C → ℝ → EuclideanSpace ℝ (Fin 3)) (g : BraidGroup (m + 1))
    (lab : Fin (m + 1) → C) : Prop :=
  ∃ (d : C → ℕ) (Θ : C → ℝ → ℝ) (e : (Σ c, Fin (d c)) ≃ Fin (m + 1)), IsAngle γ d Θ ∧
    Holonomy (fun a => strandRadius γ d Θ (e.symm a)) (fun a => strandHeight γ d Θ (e.symm a))
      0 (2 * π) g ∧
    ∀ j, lab j = (e.symm (slotPerm (fun a => strandRadius γ d Θ (e.symm a) 0)
      (fun a => strandHeight γ d Θ (e.symm a) 0) j)).1

/-- Forgetting the labels of a labelled holonomy. -/
theorem IsLHolonomyOf.isHolonomyOf {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} {lab : Fin (m + 1) → C} (h : IsLHolonomyOf γ g lab) :
    IsHolonomyOf γ g := by
  obtain ⟨d, Θ, e, hΘ, hg, -⟩ := h
  exact ⟨d, Θ, e, hΘ, hg⟩

/-- A holonomy can be labelled. -/
theorem IsHolonomyOf.exists_isLHolonomyOf {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} (h : IsHolonomyOf γ g) : ∃ lab, IsLHolonomyOf γ g lab := by
  obtain ⟨d, Θ, e, hΘ, hg⟩ := h
  exact ⟨_, d, Θ, e, hΘ, hg, fun _ => rfl⟩

/-- **The labelled holonomy does not depend on the parametrisation of the curves.** -/
theorem IsLHolonomyOf.comp {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} {lab : Fin (m + 1) → C} (h : IsLHolonomyOf γ g lab)
    {φ : C → ℝ → ℝ} (hφc : ∀ c, Continuous (φ c)) (hφm : ∀ c, StrictMono (φ c))
    (hφ : ∀ c t, φ c (t + 2 * π) = φ c t + 2 * π) :
    IsLHolonomyOf (fun c t => γ c (φ c t)) g lab := by
  obtain ⟨d, Θ, e, hΘ, hg, hlab⟩ := h
  refine ⟨d, fun c t => Θ c (φ c t), e, hΘ.comp hφc hφm hφ, ?_, ?_⟩
  · rw [hΘ.strandRadius_comp hφc hφm hφ, hΘ.strandHeight_comp hφc hφm hφ]
    exact hg
  · rw [hΘ.strandRadius_comp hφc hφm hφ, hΘ.strandHeight_comp hφc hφm hφ]
    exact hlab

/-- The labelled holonomy does not change when the parameters of the curves are translated. -/
theorem IsLHolonomyOf.comp_add_const {m : ℕ} {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : BraidGroup (m + 1)} {lab : Fin (m + 1) → C} (h : IsLHolonomyOf γ g lab) (a : C → ℝ) :
    IsLHolonomyOf (fun c t => γ c (t + a c)) g lab :=
  h.comp (fun c => continuous_id.add continuous_const)
    (fun c _ _ hst => (add_lt_add_iff_right (a c)).2 hst) (fun c t => by ring)

/-- **The labelled holonomies of the two ends of a continuous family of winding systems are
conjugate as labelled braids.**  Labelled form of `Braid.IsHolonomyOf.markovEquiv_of_family`. -/
theorem IsLHolonomyOf.lConjEquiv_of_family {m m' : ℕ}
    {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) {g : BraidGroup (m + 1)}
    {g' : BraidGroup (m' + 1)} {lab : Fin (m + 1) → C} {lab' : Fin (m' + 1) → C}
    (hg : IsLHolonomyOf (Γ 0) g lab) (hg' : IsLHolonomyOf (Γ 1) g' lab') :
    LConjEquiv (⟨m + 1, g, lab⟩ : (n : ℕ) × BraidGroup n × (Fin n → C))
      ⟨m' + 1, g', lab'⟩ := by
  obtain ⟨d, Θ, e, hΘ, hg, hlab⟩ := hg
  obtain ⟨d', Θ', e', hΘ', hg', hlab'⟩ := hg'
  obtain rfl : d = d' := hΘ.winding_eq_of_family hΓ hw hΘ'
  obtain rfl : m = m' := by
    have h1 := Fin.equiv_iff_eq.1 ⟨e.symm.trans e'⟩
    omega
  obtain ⟨c, rfl, hc⟩ := exists_conj_of_winding_family hΓ hw hΘ hΘ' e e' hg hg'
  have h1 : lab' = lab ∘ BraidGroup.toPerm (m + 1) c := by
    funext k
    rw [hlab' k, hc k, Function.comp_apply, hlab]
  rw [h1]
  exact LConjEquiv.conj c g lab

/-- **The labelled holonomy of the closed braid of a word is the braid of the word, its slots
labelled by the components**: the slot `k` has the number of the component that passes through
it. -/
theorem IsClosedBraidFrom.isLHolonomyOf {n l : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}
    {f : Fin l → Fin (n + 1)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (h : IsClosedBraidFrom w f L) {lab : Fin (n + 1) → Fin l}
    (hlab : ∀ k, lab (strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c) :
    IsLHolonomyOf (fun c => L c) (BraidGroup.mk (n + 1) (FreeGroup.mk w)) lab := by
  obtain ⟨hΘ, hR, hZ⟩ := h.isAngle_and_strands
  have hs : slotPerm (fun a => (ClosedBraid.strandPos w a 0).1)
      (fun a => (ClosedBraid.strandPos w a 0).2) = 1 := by
    have h1 := slotPerm_eq_of_idle (z := fun a => (ClosedBraid.strandPos w a 0).2)
      (ClosedBraid.readsOn_strandPos w).idle_start
    rw [h1]
    rfl
  have hpow : ∀ (k : ℕ) (x : Fin (n + 1)), lab ((strandPerm w ^ k) x) = lab x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih, hlab]
  refine ⟨_, _, cycleSlotEquiv (strandPerm w) f h.1, hΘ, ?_, fun j => ?_⟩
  · rw [hR, hZ]
    simp only [Equiv.apply_symm_apply]
    exact (ClosedBraid.readsOn_strandPos w).holonomy
  · rw [hR, hZ]
    simp only [Equiv.apply_symm_apply]
    rw [hs, Equiv.Perm.one_apply]
    have hj := cycleSlotEquiv_apply (strandPerm w) f h.1
      ((cycleSlotEquiv (strandPerm w) f h.1).symm j)
    rw [Equiv.apply_symm_apply] at hj
    have h2 := hpow ((cycleSlotEquiv (strandPerm w) f h.1).symm j).2.val
      (f ((cycleSlotEquiv (strandPerm w) f h.1).symm j).1)
    rw [← hj, hf] at h2
    exact h2

end Braid
