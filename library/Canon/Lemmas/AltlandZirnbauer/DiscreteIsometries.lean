/-
Discrete groups of isometries.
-/
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Discrete groups of isometries

A group of isometries of a proper metric space, such as Euclidean space, is discrete in the
topology of pointwise convergence exactly if only finitely many of its elements move a given point
by at most a given distance.

## Main results

* `Subgroup.isDiscrete_isometries_iff`: the two conditions agree.
-/

open Set Filter Topology

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- **Discrete groups of isometries** of a proper metric space, such as Euclidean space, are those
in which only finitely many elements move a given point `p` by at most a given distance. -/
theorem Subgroup.isDiscrete_isometries_iff (Γ : Subgroup (E ≃ᵢ E)) (p : E) :
    IsDiscrete ((fun f : E ≃ᵢ E => (f : E → E)) '' Γ) ↔
      ∀ R : ℝ, {f | f ∈ Γ ∧ dist (f p) p ≤ R}.Finite := by
  have hinj : Function.Injective fun f : E ≃ᵢ E => (f : E → E) := fun f g h =>
    IsometryEquiv.ext (congrFun h)
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  refine ⟨fun h R => by_contra fun hA => ?_, ?_⟩
  · obtain ⟨u, hu, hΓ⟩ := h _ ⟨1, Γ.one_mem, rfl⟩
    obtain ⟨I, t, ht, hI⟩ := isOpen_pi_iff.1 hu _ (hΓ.symm.subset rfl).1
    choose! ε hε hIt using fun x hx => Metric.isOpen_iff.1 (ht x hx).1 _ (ht x hx).2
    -- infinitely many elements lie in a product of balls and accumulate at some map `g`
    obtain ⟨g, -, hg⟩ := (Set.Infinite.image hinj.injOn hA).exists_accPt_of_subset_isCompact
      (K := univ.pi fun x => Metric.closedBall p (dist x p + R))
      (isCompact_univ_pi fun x => isCompact_closedBall p (dist x p + R)) <| by
      rintro _ ⟨f, hf, rfl⟩ x -
      exact (dist_triangle _ (f p) _).trans (add_le_add (f.dist_eq x p).le hf.2)
    have hV : ∀ᶠ f in 𝓝 g, ∀ x ∈ I, dist (f x) (g x) < ε x / 2 :=
      (eventually_all_finset I).2 fun x hx => ((continuous_apply x).tendsto g).eventually
        (Metric.ball_mem_nhds (g x) (half_pos (hε x hx)))
    -- two of them differ by an element near the identity
    obtain ⟨_, ⟨h₁, f₁, hf₁, rfl⟩, hne⟩ := accPt_iff_nhds.1 hg _ hV
    obtain ⟨_, ⟨h₂, f₂, hf₂, rfl⟩, -⟩ := accPt_iff_nhds.1 hg _
      (hV.and (isOpen_ne.mem_nhds hne.symm))
    refine h₂.2 (congrArg _ (inv_mul_eq_one.1 (hinj (hΓ.subset ⟨hI fun x hx => hIt x hx ?_,
      f₁⁻¹ * f₂, Γ.mul_mem (Γ.inv_mem hf₁.1) hf₂.1, rfl⟩)))).symm
    have h₃ : dist (f₁⁻¹ (f₂ x)) x = dist (f₂ x) (f₁ x) := by
      rw [← f₁.dist_eq, IsometryEquiv.apply_inv_self]
    refine h₃.trans_lt ((dist_triangle_right (f₂ x) (f₁ x) (g x)).trans_lt ?_)
    linarith [h₁ x hx, h₂.1 x hx]
  · rintro h _ ⟨f, hf, rfl⟩
    have hfin := ((h (dist (f p) p + 1)).image fun f : E ≃ᵢ E => (f : E → E)).subset
      (sdiff_subset (t := {(f : E → E)}))
    refine ⟨{g | dist (g p) (f p) < 1} ∩ _, (isOpen_lt (by fun_prop) (by fun_prop)).inter
      hfin.isClosed.isOpen_compl, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨h₁, h₂⟩, g, hg, rfl⟩
      by_contra hne
      refine h₂ ⟨⟨g, ⟨hg, ?_⟩, rfl⟩, hne⟩
      have := dist_triangle (g p) (f p) p
      linarith [show dist (g p) (f p) < 1 from h₁]
    · rintro _ rfl
      exact ⟨⟨by simp, fun h => h.2 rfl⟩, f, hf, rfl⟩
