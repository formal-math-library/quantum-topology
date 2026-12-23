/-
How often points of the plane turn around zero and around each other.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.FactorizationHomology.Particles.ConfigurationPaths
import Canon.Lemmas.FactorizationHomology.Particles.EdgeCocycles

/-!
# The turns of configurations of points in the plane

The number of turns of all points of a configuration around zero, and that of all pairs of points
around each other, are cocycles.

* `FactorizationHomology.AnnulusReversal.isCocycle_turns`: turns around zero.
* `FactorizationHomology.AnnulusReversal.isCocycle_pairTurns`: turns around each other.
-/

open CategoryTheory Simplicial Opposite Topology Set SpinorCocycle
open scoped Real

noncomputable section

namespace FactorizationHomology.AnnulusReversal

/-- The number of turns of a path around zero. -/
def turn (f : C(stdSimplex ℝ (Fin 2), ℂ)) : ℝ :=
  logTurn f (stdSimplex.vertex 0) (stdSimplex.vertex 1)

/-- The number of turns by a logarithm. -/
theorem turn_eq {f l : C(stdSimplex ℝ (Fin 2), ℂ)} (h : ∀ p, Complex.exp (l p) = f p) :
    turn f = ((l (stdSimplex.vertex 1)).im - (l (stdSimplex.vertex 0)).im) / (2 * π) := by
  have := simplyConnectedSpace_stdSimplex 1
  exact logTurn_eq l.continuous h _ _

/-- The turns along the boundary of a triangle. -/
theorem turn_face {f : C(stdSimplex ℝ (Fin 3), ℂ)} (h : ∀ p, f p ≠ 0) :
    turn (f.comp (face 1)) = turn (f.comp (face 2)) + turn (f.comp (face 0)) := by
  obtain ⟨l, hl, he⟩ := exists_log f.continuous h
  let L : Fin 3 → ℝ := fun i => (l (stdSimplex.vertex i)).im
  have k (k : Fin 3) : turn (f.comp (face k)) =
      (L (k.succAbove 1) - L (k.succAbove 0)) / (2 * π) := by
    rw [turn_eq (f := f.comp (face k)) (l := (⟨l, hl⟩ : C(_, ℂ)).comp (face k)) fun p => he _]
    simp only [ContinuousMap.comp_apply, face, ContinuousMap.coe_mk, stdSimplex.map_vertex, L]
  rw [k, k, k]
  change (L 2 - L 0) / _ = (L 1 - L 0) / _ + (L 2 - L 1) / _
  ring

/-- The zero function does not turn. -/
theorem turn_zero : turn 0 = 0 :=
  dif_neg fun ⟨_, _, h⟩ => Complex.exp_ne_zero _ (h (stdSimplex.vertex 0))

/-- A path that avoids zero has a continuous logarithm. -/
theorem exists_exp_eq {f : C(stdSimplex ℝ (Fin 2), ℂ)} (h : ∀ p, f p ≠ 0) :
    ∃ l : C(stdSimplex ℝ (Fin 2), ℂ), ∀ p, Complex.exp (l p) = f p := by
  obtain ⟨l, hl, he⟩ := exists_log (n := 1) f.continuous h
  exact ⟨⟨l, hl⟩, he⟩

/-- The turns of the square of a difference. -/
theorem turn_sub_sq {f g : C(stdSimplex ℝ (Fin 2), ℂ)} (h : ∀ p, f p ≠ g p) :
    turn ((f - g) ^ 2) = turn (f - g) + turn (g - f) := by
  obtain ⟨l, hl⟩ := exists_exp_eq (f := f - g) fun p => sub_ne_zero.2 (h p)
  have h₁ (p) : Complex.exp ((l + .const _ (π * Complex.I)) p) = (g - f) p := by
    rw [ContinuousMap.add_apply, Complex.exp_add, hl]
    simp
  have h₂ (p) : Complex.exp ((l + l) p) = ((f - g) ^ 2) p := by
    rw [ContinuousMap.add_apply, Complex.exp_add, hl, ContinuousMap.pow_apply, sq]
  rw [turn_eq hl, turn_eq h₁, turn_eq h₂]
  simp
  ring

/-- A closed path that stays far away turns around both points alike. -/
theorem turn_sub_sq_of_lt {f g : C(stdSimplex ℝ (Fin 2), ℂ)} (h : ∀ p, ‖g p‖ < ‖f p‖)
    (hf : f (stdSimplex.vertex 0) = f (stdSimplex.vertex 1))
    (hg : g (stdSimplex.vertex 0) = g (stdSimplex.vertex 1)) : turn ((f - g) ^ 2) = 2 * turn f := by
  have h₀ (p) : f p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (h p))
  obtain ⟨l, hl⟩ := exists_exp_eq h₀
  have hm (p) : 1 - g p / f p ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg, norm_div]
    exact (div_lt_one (norm_pos_iff.2 (h₀ p))).2 (h p)
  let m : C(stdSimplex ℝ (Fin 2), ℂ) := ⟨fun p => Complex.log (1 - g p / f p),
    Continuous.clog (by fun_prop (disch := exact h₀)) hm⟩
  have h₁ (p) : Complex.exp ((l + m) p) = (f - g) p := by
    rw [ContinuousMap.add_apply, Complex.exp_add, hl]
    change f p * Complex.exp (Complex.log _) = f p - g p
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hm p)), mul_sub, mul_one,
      mul_div_cancel₀ _ (h₀ p)]
  have h₂ (p) : Complex.exp ((l + m + (l + m)) p) = ((f - g) ^ 2) p := by
    rw [ContinuousMap.add_apply, Complex.exp_add, h₁, ContinuousMap.pow_apply, sq]
  rw [turn_eq hl, turn_eq h₂]
  simp [m, hf, hg]
  ring

variable {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)}

/-- The number of turns of all points around zero. -/
def turns (z : C(X, ℂ)) (S : (TopCat.configurations X R) _⦋1⦌) : ℝ := ∑ᶠ f ∈ tracks z S, turn f

/-- The number of turns of all points around each other. -/
def pairTurns (z : C(X, ℂ)) (S : (TopCat.configurations X R) _⦋1⦌) : ℝ :=
  ∑ᶠ (f ∈ tracks z S) (g ∈ tracks z S), turn (f - g)

/-- The turns of one point. -/
theorem turns_eq {S : (TopCat.configurations X R) _⦋1⦌} {f} (h : tracks z S = {f}) :
    turns z S = turn f := by
  rw [turns, h, finsum_mem_singleton]

variable (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y)
include hz hR

/-- The turns of two points around each other. -/
theorem pairTurns_eq {S : (TopCat.configurations X R) _⦋1⦌} {f g} (h : tracks z S = {f, g})
    (hfg : f ≠ g) : pairTurns z S = turn ((f - g) ^ 2) := by
  have h' := ne_of_mem_tracks hz hR (h ▸ mem_insert _ _) (h ▸ mem_insert_of_mem _ rfl) hfg
  rw [turn_sub_sq h', pairTurns, h, finsum_mem_pair hfg, finsum_mem_pair hfg, finsum_mem_pair hfg,
    sub_self, sub_self, turn_zero, zero_add, add_zero]

/-- The turns around zero are a cocycle. -/
theorem isCocycle_turns (h : ∀ x, z x ≠ 0) :
    IsCocycle (turns z : (TopCat.configurations X R) _⦋1⦌ → ℝ) := fun S => by
  have k (k : Fin 3) : turns z ((TopCat.configurations X R).δ k S) =
      ∑ᶠ f ∈ tracks z S, turn (f.comp (face k)) := by
    rw [turns, tracks_δ, finsum_mem_image (injOn_comp_face hz hR S k)]
  rw [k, k, k, ← finsum_mem_add_distrib (finite_tracks S)]
  refine finsum_mem_congr rfl fun f hf => turn_face fun p => ?_
  obtain ⟨x, hx⟩ := mem_range_of_mem_tracks hf p
  exact hx ▸ h x

/-- The turns around each other are a cocycle. -/
theorem isCocycle_pairTurns :
    IsCocycle (pairTurns z : (TopCat.configurations X R) _⦋1⦌ → ℝ) := fun S => by
  have k (k : Fin 3) : pairTurns z ((TopCat.configurations X R).δ k S) =
      ∑ᶠ (f ∈ tracks z S) (g ∈ tracks z S), turn ((f - g).comp (face k)) := by
    rw [pairTurns, tracks_δ, finsum_mem_image (injOn_comp_face hz hR S k)]
    refine finsum_mem_congr rfl fun f _ => ?_
    rw [finsum_mem_image (injOn_comp_face hz hR S k)]
    rfl
  rw [k, k, k, ← finsum_mem_add_distrib (finite_tracks S)]
  refine finsum_mem_congr rfl fun f hf => ?_
  rw [← finsum_mem_add_distrib (finite_tracks S)]
  refine finsum_mem_congr rfl fun g hg => ?_
  rcases eq_or_ne f g with rfl | hfg
  · simp only [sub_self, ContinuousMap.zero_comp, turn_zero, add_zero]
  · exact turn_face fun p => sub_ne_zero.2 (ne_of_mem_tracks hz hR hf hg hfg p)

end FactorizationHomology.AnnulusReversal
