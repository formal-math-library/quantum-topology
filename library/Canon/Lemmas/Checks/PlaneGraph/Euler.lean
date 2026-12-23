/-
Euler's formula for graphs drawn in the plane.
-/
import Canon.Lemmas.Checks.PlaneGraph.Directions
import Canon.Lemmas.Checks.PlaneGraph.Edges
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion

/-!
# Euler's formula for plane graphs

The half edges of a plane graph with straight starts turn around their vertices, counterclockwise,
and with this rotation the graph satisfies Euler's formula: every flow is the coboundary of its
winding numbers on the right of the half edges.

## Main results

* `Checks.PlaneGraph.StraightStarts.euler`, `Checks.PlaneGraph.StraightStarts.exists_rotation`
-/

open Set CombinatorialMapB

namespace Checks.PlaneGraph.StraightStarts

variable {D : Type*} {α : Equiv.Perm D} (A : StraightStarts α)

/-- The rotation of the half edges around their vertices. -/
theorem exists_next [Finite D] : ∃ σ : Equiv.Perm D, (∀ d, A.base (σ d) = A.base d) ∧
    (∀ d d', A.base d = A.base d' → σ.SameCycle d d') ∧ ∀ d, ∃ τ : ℝ, 0 < τ ∧
      A.bend (σ d) - A.base (σ d) = Complex.exp (τ * Complex.I) * (A.bend d - A.base d) ∧
        ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
          A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend d - A.base d) := by
  have h := fun v => exists_perm_next (X := {d // A.base d = v})
    (u := fun d => A.bend d - A.base d) (r := A.r) (fun d d' h => Subtype.ext <| by
      simp only [d.2, d'.2] at h
      exact A.bend_injective (sub_left_injective h)) A.r_pos
    fun d => by rw [← dist_eq_norm, A.dist_bend]
  choose σ hσ hτ using h
  let s : Equiv.Perm D := (Equiv.sigmaFiberEquiv A.base).permCongr (Equiv.sigmaCongrRight σ)
  have hs : ∀ v (d : {d // A.base d = v}), s d = σ v d := by
    rintro _ ⟨d, rfl⟩
    rfl
  refine ⟨s, fun d => (σ (A.base d) ⟨d, rfl⟩).2, fun d d' h => ?_, fun d => ?_⟩
  · obtain ⟨i, hi⟩ := (hσ _ ⟨d, rfl⟩ ⟨d', h.symm⟩).exists_nat_pow_eq
    have hpow : ∀ i : ℕ, (s ^ i) d = (σ _ ^ i) ⟨d, rfl⟩ := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hs]
    exact ⟨i, by rw [zpow_natCast, hpow, hi]⟩
  · obtain ⟨τ, h1, h2, h3⟩ := hτ _ ⟨d, rfl⟩
    exact ⟨τ, h1, h2, fun θ hθ e he => h3 θ hθ ⟨e, he⟩⟩

/-- **Euler's formula.** If the half edges of a graph in the plane turn around their vertices
counterclockwise, each to the next one, then `V + F = E + 2 c`. -/
theorem euler [Fintype D] [DecidableEq D] (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    {σ : Equiv.Perm D} (hσ : ∀ d, A.base (σ d) = A.base d)
    (hnext : ∀ d, ∃ τ : ℝ, 0 < τ ∧
      A.bend (σ d) - A.base (σ d) = Complex.exp (τ * Complex.I) * (A.bend d - A.base d) ∧
        ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
          A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend d - A.base d)) :
    numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
      numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)) := by
  refine euler_of_integer_cycles_coboundaries σ α hα hα' fun z hz hcyc => ?_
  have hc : ∀ v, ∑ d, (if A.base d = v then z d else 0) = 0 := by
    classical
    intro v
    have h4 := hcyc (fun d => if A.base d = v then 1 else 0) fun d => by simp only [hσ]
    simpa using h4
  have hcorner : ∀ d, A.side z 1 d = A.side z (-1) (σ d) := by
    intro d
    obtain ⟨τ, h4, h5, h6⟩ := hnext d
    exact side_eq_side_of_next hz hc h4 (hσ d) h5 h6
  have hflip := fun d => side_flip (A := A) hα hα' hz hc d
  have hint : ∀ d, ∃ n : ℤ, A.side z (-1) d = n * (2 * Real.pi * Complex.I) := by
    intro d
    have := A.neBot_side d (ε := -1) (by norm_num)
    obtain ⟨q, h4, h5, h6⟩ := ((eventually_winding_eq_side hz hc d (Or.inr rfl)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_notMem_graph d)).and
        self_mem_nhdsWithin)).exists
    obtain ⟨n, hn⟩ := exists_int_winding hz hc (h5 fun h0 => by simp [h0] at h6)
    exact ⟨n, h4.symm.trans hn⟩
  choose n hn using hint
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨fun d => -(n d : ℚ), fun d => ?_, fun d => ?_⟩
  · have h4 : (n (σ (α d)) : ℂ) = n d := by
      refine mul_right_cancel₀ hpi ?_
      rw [← hn, ← hn, ← hcorner, hflip]
    simp only [neg_inj]
    exact_mod_cast h4
  · have h4 : (z d : ℂ) = n (α d) - n d := by
      refine mul_right_cancel₀ hpi ?_
      have h5 := hflip (α d)
      rw [hα] at h5
      rw [sub_mul, ← hn, ← hn, ← h5]
      simp only [side]
      push_cast
      ring
    have h5 : z d = n (α d) - n d := by exact_mod_cast h4
    rw [h5]
    push_cast
    ring

/-- The half edges of a graph in the plane turn around their vertices in such a way that
`V + F = E + 2 c`. -/
theorem exists_rotation [Fintype D] [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) :
    ∃ σ : Equiv.Perm D, (∀ d, A.base (σ d) = A.base d) ∧
      (∀ d d', A.base d = A.base d' → σ.SameCycle d d') ∧
      numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
        numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)) := by
  obtain ⟨σ, h1, h2, h3⟩ := A.exists_next
  exact ⟨σ, h1, h2, A.euler hα hα' h1 h3⟩

end Checks.PlaneGraph.StraightStarts
