import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop.Trans

/-!
# Loops of configurations along the strands of a braid

A family of paths in the picture plane that lead from the points `0, …, n - 1` to the same
points in another order, like the strands of the geometric braid of a word, is wound around the
vertical axis at any speed that fits it into one turn, and gives a loop of configurations of
points of the half-plane. This file provides these loops and the three facts by which closed
braids of different words are compared:

* two families of paths that have the same order pattern at every depth give homotopic loops;
* the loop along the strands of a word, at any speed, is homotopic to the loop of the closed
  braid of the word;
* homotopic loops of configurations close up to isotopic links.

## Main definitions

* `Braid.IsBraidPath σ p Λ`: the paths `p` lead from the points `0, …, n - 1` to their images
  under `σ`, between the depths `0` and `Λ`.
* `Braid.pathLoopR`, `Braid.pathLoopZ`: the radii and heights of the loop of configurations
  along such paths, the depth `Λ` being reached after one turn.

## Main results

* `Braid.confHomotopic_pathLoop`: the order pattern criterion for loops along paths.
* `Braid.confHomotopic_strandPos_pathLoop`: the loop of the closed braid of a word is homotopic
  to the loop along the strands of the word at any speed.
* `Braid.ClosedBraid.isotopic_of_confHomotopic`: homotopic loops give isotopic links.
-/

open scoped ContDiff Manifold

namespace Braid

variable {n : ℕ}

/-- The paths `p a`, for `a = 0, …, n - 1`, are smooth paths in the picture plane that start at
the point `a` of the real axis, rest there before the depth `0`, rest at the point `σ a` from
the depth `Λ` on, and stay to the left of the point `n`. -/
structure IsBraidPath (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ → ℂ) (Λ : ℝ) : Prop where
  /-- The final depth is not negative. -/
  nonneg : 0 ≤ Λ
  /-- The paths are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (p a)
  /-- Before the depth `0` the path `a` rests at the point `a`. -/
  of_nonpos : ∀ a t, t ≤ 0 → p a t = (a.val : ℂ)
  /-- From the depth `Λ` on the path `a` rests at the point `σ a`. -/
  of_le : ∀ a t, Λ ≤ t → p a t = ((σ a).val : ℂ)
  /-- The paths stay to the left of the point `n`. -/
  re_lt : ∀ a t, (p a t).re < n

/-- The radii of the loop of configurations along the paths `p`: during the first turn the
strand `a` is at the distance `n - x` from the axis, where `x` is the first coordinate of the
path `p a` at the depth that grows from `0` to `Λ` with the angle; the loop is continued to all
angles by the monodromy `σ`. -/
noncomputable def pathLoopR (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ → ℂ) (Λ : ℝ) :
    Fin n → ℝ → ℝ :=
  monodromyExtend σ fun a θ => (n : ℝ) - (p a (Λ * (θ / (2 * Real.pi)))).re

/-- The heights of the loop of configurations along the paths `p`: during the first turn the
strand `a` is at the height `-y`, where `y` is the second coordinate of the path `p a` at the
depth that grows from `0` to `Λ` with the angle. -/
noncomputable def pathLoopZ (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ → ℂ) (Λ : ℝ) :
    Fin n → ℝ → ℝ :=
  monodromyExtend σ fun a θ => -(p a (Λ * (θ / (2 * Real.pi)))).im

section PathLoop

variable {σ : Equiv.Perm (Fin n)} {p q : Fin n → ℝ → ℂ} {Λ : ℝ}

theorem pathLoopR_add_two_pi (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ → ℂ) (Λ : ℝ) (a : Fin n)
    (θ : ℝ) : pathLoopR σ p Λ a (θ + 2 * Real.pi) = pathLoopR σ p Λ (σ a) θ :=
  monodromyExtend_add_two_pi _ _ _ _

theorem pathLoopZ_add_two_pi (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ → ℂ) (Λ : ℝ) (a : Fin n)
    (θ : ℝ) : pathLoopZ σ p Λ a (θ + 2 * Real.pi) = pathLoopZ σ p Λ (σ a) θ :=
  monodromyExtend_add_two_pi _ _ _ _

/-- On the closed first turn the radii of the loop along paths are given by the paths. -/
theorem pathLoopR_of_mem_Icc (h : IsBraidPath σ p Λ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    pathLoopR σ p Λ a θ = (n : ℝ) - (p a (Λ * (θ / (2 * Real.pi)))).re := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have h1 := pathLoopR_add_two_pi σ p Λ a 0
    rw [zero_add] at h1
    rw [h1, pathLoopR, monodromyExtend_of_mem_Ico _ _ _ ⟨le_rfl, hpi⟩, zero_div, mul_zero,
      h.of_nonpos _ _ le_rfl, div_self hpi.ne', mul_one, h.of_le _ _ le_rfl]
  · rw [pathLoopR, monodromyExtend_of_mem_Ico _ _ _ ⟨hθ.1, hlt⟩]

/-- On the closed first turn the heights of the loop along paths are given by the paths. -/
theorem pathLoopZ_of_mem_Icc (h : IsBraidPath σ p Λ) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    pathLoopZ σ p Λ a θ = -(p a (Λ * (θ / (2 * Real.pi)))).im := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have h1 := pathLoopZ_add_two_pi σ p Λ a 0
    rw [zero_add] at h1
    rw [h1, pathLoopZ, monodromyExtend_of_mem_Ico _ _ _ ⟨le_rfl, hpi⟩, zero_div, mul_zero,
      h.of_nonpos _ _ le_rfl, div_self hpi.ne', mul_one, h.of_le _ _ le_rfl]
  · rw [pathLoopZ, monodromyExtend_of_mem_Ico _ _ _ ⟨hθ.1, hlt⟩]

/-- The depth reached at a non-positive angle is not positive. -/
theorem depth_nonpos (hΛ : 0 ≤ Λ) {θ : ℝ} (hθ : θ ≤ 0) : Λ * (θ / (2 * Real.pi)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hΛ (div_nonpos_of_nonpos_of_nonneg hθ (by positivity))

/-- The depth reached after a full turn is at least the final depth. -/
theorem le_depth (hΛ : 0 ≤ Λ) {θ : ℝ} (hθ : 2 * Real.pi ≤ θ) : Λ ≤ Λ * (θ / (2 * Real.pi)) := by
  have h1 : 1 ≤ θ / (2 * Real.pi) := (one_le_div (by positivity)).2 hθ
  nlinarith

/-- The radii of the loop along paths are smooth functions of the angle. -/
theorem contDiff_pathLoopR (h : IsBraidPath σ p Λ) (a : Fin n) :
    ContDiff ℝ ∞ (pathLoopR σ p Λ a) := by
  refine contDiff_monodromyExtend (fun a => ?_) (fun a => (n : ℝ) - (a.val : ℝ))
    (fun a θ hθ => ?_) (fun a θ hθ => ?_) a
  · exact contDiff_const.sub (Complex.reCLM.contDiff.comp
      ((h.contDiff a).comp (contDiff_const.mul (contDiff_id.div_const _))))
  · rw [h.of_nonpos _ _ (depth_nonpos h.nonneg hθ), Complex.natCast_re]
  · rw [h.of_le _ _ (le_depth h.nonneg hθ), Complex.natCast_re]

/-- The heights of the loop along paths are smooth functions of the angle. -/
theorem contDiff_pathLoopZ (h : IsBraidPath σ p Λ) (a : Fin n) :
    ContDiff ℝ ∞ (pathLoopZ σ p Λ a) := by
  refine contDiff_monodromyExtend (fun a => ?_) (fun _ => (0 : ℝ))
    (fun a θ hθ => ?_) (fun a θ hθ => ?_) a
  · exact (Complex.imCLM.contDiff.comp
      ((h.contDiff a).comp (contDiff_const.mul (contDiff_id.div_const _)))).neg
  · rw [h.of_nonpos _ _ (depth_nonpos h.nonneg hθ), Complex.natCast_im, neg_zero]
  · rw [h.of_le _ _ (le_depth h.nonneg hθ), Complex.natCast_im, neg_zero]

/-- The radii of the loop along paths are positive. -/
theorem pathLoopR_pos (h : IsBraidPath σ p Λ) (a : Fin n) (θ : ℝ) : 0 < pathLoopR σ p Λ a θ :=
  sub_pos.2 (h.re_lt _ _)

/-- **The loop along paths that never meet is a loop of configurations.** -/
theorem isConfLoop_pathLoop (h : IsBraidPath σ p Λ)
    (hinj : ∀ t, Function.Injective fun a => p a t) :
    IsConfLoop σ (pathLoopR σ p Λ) (pathLoopZ σ p Λ) where
  contDiff_r := contDiff_pathLoopR h
  contDiff_z := contDiff_pathLoopZ h
  pos := pathLoopR_pos h
  inj θ a b hr hz := by
    have hr' : (p ((σ ^ turns θ) a) (Λ * ((θ - turns θ * (2 * Real.pi)) / (2 * Real.pi)))).re =
        (p ((σ ^ turns θ) b) (Λ * ((θ - turns θ * (2 * Real.pi)) / (2 * Real.pi)))).re := by
      have : pathLoopR σ p Λ a θ = pathLoopR σ p Λ b θ := hr
      simp only [pathLoopR, monodromyExtend] at this
      linarith
    have hz' : (p ((σ ^ turns θ) a) (Λ * ((θ - turns θ * (2 * Real.pi)) / (2 * Real.pi)))).im =
        (p ((σ ^ turns θ) b) (Λ * ((θ - turns θ * (2 * Real.pi)) / (2 * Real.pi)))).im := by
      have : pathLoopZ σ p Λ a θ = pathLoopZ σ p Λ b θ := hz
      simp only [pathLoopZ, monodromyExtend] at this
      linarith
    exact (σ ^ turns θ).injective (hinj _ (Complex.ext hr' hz'))
  shift_r := pathLoopR_add_two_pi σ p Λ
  shift_z := pathLoopZ_add_two_pi σ p Λ

/-- Configurations with the same order pattern as another configuration consist of distinct
points. -/
theorem SameOrderPattern.injective {ι : Type*} {p q : ι → ℂ} (h : SameOrderPattern p q) :
    Function.Injective p := by
  intro a b hab
  by_contra hne
  rcases h a b hne with h1 | h1
  · rw [hab, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1
  · rw [hab, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1

/-- **The order pattern criterion for loops along paths.** If two families of paths with the
same end points have the same order pattern at every depth, the loops of configurations along
them are homotopic. -/
theorem confHomotopic_pathLoop (hp : IsBraidPath σ p Λ) (hq : IsBraidPath σ q Λ)
    (hpat : ∀ t, SameOrderPattern (fun a => p a t) (fun a => q a t)) :
    ConfHomotopic σ (pathLoopR σ p Λ) (pathLoopZ σ p Λ) (pathLoopR σ q Λ) (pathLoopZ σ q Λ) := by
  refine ConfHomotopic.of_pattern_Ico (isConfLoop_pathLoop hp fun t => (hpat t).injective)
    (contDiff_pathLoopR hq) (contDiff_pathLoopZ hq) (pathLoopR_pos hq)
    (pathLoopR_add_two_pi σ q Λ) (pathLoopZ_add_two_pi σ q Λ) fun θ hθ a b hab => ?_
  have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.le⟩
  rw [pathLoopR_of_mem_Icc hp a hθ', pathLoopR_of_mem_Icc hp b hθ',
    pathLoopR_of_mem_Icc hq a hθ', pathLoopR_of_mem_Icc hq b hθ',
    pathLoopZ_of_mem_Icc hp a hθ', pathLoopZ_of_mem_Icc hp b hθ',
    pathLoopZ_of_mem_Icc hq a hθ', pathLoopZ_of_mem_Icc hq b hθ']
  rcases hpat (Λ * (θ / (2 * Real.pi))) a b hab with h1 | h1
  · left
    simp only at h1
    linarith [h1, (by ring : ((n : ℝ) - (p a (Λ * (θ / (2 * Real.pi)))).re -
      ((n : ℝ) - (p b (Λ * (θ / (2 * Real.pi)))).re)) *
      ((n : ℝ) - (q a (Λ * (θ / (2 * Real.pi)))).re -
      ((n : ℝ) - (q b (Λ * (θ / (2 * Real.pi)))).re)) =
      ((p a (Λ * (θ / (2 * Real.pi)))).re - (p b (Λ * (θ / (2 * Real.pi)))).re) *
      ((q a (Λ * (θ / (2 * Real.pi)))).re - (q b (Λ * (θ / (2 * Real.pi)))).re))]
  · right
    simp only at h1
    linarith [h1, (by ring : (-(p a (Λ * (θ / (2 * Real.pi)))).im -
      -(p b (Λ * (θ / (2 * Real.pi)))).im) *
      (-(q a (Λ * (θ / (2 * Real.pi)))).im - -(q b (Λ * (θ / (2 * Real.pi)))).im) =
      ((p a (Λ * (θ / (2 * Real.pi)))).im - (p b (Λ * (θ / (2 * Real.pi)))).im) *
      ((q a (Λ * (θ / (2 * Real.pi)))).im - (q b (Λ * (θ / (2 * Real.pi)))).im))]

end PathLoop

/-! ### The strands of a word, at any speed -/

/-- The strands of the geometric braid of a word are paths from the points `0, …, n - 1` to
their images under the permutation of the strands, for every final depth that is at least the
length of the word. -/
theorem isBraidPath_strand (w : List (Fin (n - 1) × Bool)) {Λ : ℝ} (hΛ : (w.length : ℝ) ≤ Λ) :
    IsBraidPath (strandPerm w) (strand w) Λ where
  nonneg := (Nat.cast_nonneg _).trans hΛ
  contDiff := contDiff_strand w
  of_nonpos a _ ht := strand_of_nonpos w a ht
  of_le a _ ht := strand_of_length_le w a (hΛ.trans ht)
  re_lt a t := by
    have := (strand_re_mem w a t).2
    linarith

/-- The loop along the strands of a word, at any speed that fits the word into one turn, reads
the word. -/
theorem readsOn_pathLoop_strand (w : List (Fin (n - 1) × Bool)) {Λ : ℝ}
    (hΛ : (w.length : ℝ) ≤ Λ) (hΛ0 : 0 < Λ) :
    ReadsOn (pathLoopR (strandPerm w) (strand w) Λ) (pathLoopZ (strandPerm w) (strand w) Λ) w
      (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hδ : (0 : ℝ) < 2 * Real.pi / Λ := div_pos hpi hΛ0
  have harg : ∀ θ : ℝ, (θ - 0) / (2 * Real.pi / Λ) = Λ * (θ / (2 * Real.pi)) := by
    intro θ
    rw [sub_zero]
    field_simp
  have hpath := isBraidPath_strand w hΛ
  refine readsOn_of_strand (n : ℝ) hδ w (Equiv.refl (Fin n)) hpi ?_ ?_ ?_
  · rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hΛ0]
    nlinarith
  · intro θ hθ a
    rw [pathLoopR_of_mem_Icc hpath a hθ, harg]
    rfl
  · intro θ hθ a
    rw [pathLoopZ_of_mem_Icc hpath a hθ, harg]
    rfl

/-- **The speed does not matter.** The loop of configurations of the closed braid of a word is
homotopic to the loop along the strands of the word that reaches any given depth, at least the
length of the word, after one turn. -/
theorem confHomotopic_strandPos_pathLoop (w : List (Fin (n - 1) × Bool)) {Λ : ℝ}
    (hΛ : (w.length : ℝ) ≤ Λ) (hΛ0 : 0 < Λ) :
    ConfHomotopic (strandPerm w) (fun k θ => (ClosedBraid.strandPos w k θ).1)
      (fun k θ => (ClosedBraid.strandPos w k θ).2)
      (pathLoopR (strandPerm w) (strand w) Λ) (pathLoopZ (strandPerm w) (strand w) Λ) := by
  have hc := ClosedBraid.isConfLoop_strandPos w
  have hc' := isConfLoop_pathLoop (isBraidPath_strand w hΛ) (strand_injective w)
  obtain ⟨Φ, hΦ, hΦs, H⟩ := ReadsOn.confHomotopic hc hc' (ClosedBraid.readsOn_strandPos w)
    (readsOn_pathLoop_strand w hΛ hΛ0)
  exact H.trans (ConfHomotopic.comp_reparam hc' hΦ hΦs).symm

namespace ClosedBraid

/-- **Homotopic loops of configurations close up to isotopic links.** Two links that wind around
the axis along two homotopic loops of configurations, with components through the same base
slots, are isotopic. -/
theorem isotopic_of_confHomotopic {ρ : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}
    (h : ConfHomotopic ρ r z r' z') {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (r' (f c) (Function.minimalPeriod ρ (f c) * t),
      z' (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    L.IsotopicB L' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := h
  exact isotopic_of_strandFamily ρ f hf (fun u k θ => (R u k θ, Z u k θ))
    (fun k => (hR k).prodMk (hZ k))
    (fun u hu k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ))
    (fun u hu θ k l hkl => (h1 u hu).inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
    (fun u hu k θ => (h1 u hu).pos k θ) L L' hL hL'

end ClosedBraid

end Braid
