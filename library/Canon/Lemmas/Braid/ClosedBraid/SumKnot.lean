import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.SumLoopConf

/-!
# The knot of the model loop of `(w₁ ⊗ w₂) σ_k^{±1}`

When the permutation of the strands of the word `Braid.sumWord w₁ w₂ b` is one cycle, the model
loop `Braid.sumLoop w₁ w₂ b R` closes to a knot, which is a closure of the braid of the word.

* `Braid.minimalPeriod_eq_of_forall_sameCycle`: every slot of a permutation of `n` slots that is
  one cycle has the period `n`.
* `Braid.IsClosure.sameCycle_strandPerm`: the permutation of the strands of a word whose braid a
  knot closes is one cycle.
* `Braid.exists_isClosure_sumLoop`: the knot of the model loop.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid Knot

/-- Every slot of a permutation of `n` slots that is one cycle has the period `n`. -/
theorem minimalPeriod_eq_of_forall_sameCycle {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : ∀ i j, π.SameCycle i j) (a : Fin n) : Function.minimalPeriod π a = n := by
  have hp := minimalPeriod_pos π a
  have hbij : Function.Bijective
      fun i : Fin (Function.minimalPeriod π a) => (π ^ i.val) a := by
    constructor
    · intro i j hij
      refine Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := a)
        (Set.mem_Iio.2 i.isLt) (Set.mem_Iio.2 j.isLt) ?_)
      simpa only [Equiv.Perm.iterate_eq_pow] using hij
    · intro j
      obtain ⟨i, hi⟩ := (h a j).exists_nat_pow_eq
      refine ⟨⟨i % Function.minimalPeriod π a, Nat.mod_lt _ hp⟩, ?_⟩
      show (π ^ (i % Function.minimalPeriod π a)) a = j
      rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
        Equiv.Perm.iterate_eq_pow, hi]
  simpa using Fintype.card_of_bijective hbij

/-- The permutation of the strands of a word whose braid a knot closes is one cycle. -/
theorem IsClosure.sameCycle_strandPerm {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) (i j : Fin n) :
    (strandPerm w).SameCycle i j := by
  obtain ⟨v, L', hv, ⟨f, hf, -⟩, -⟩ := h
  have e : strandPerm w = strandPerm v := by
    rw [strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv, hv]
  rw [e]
  obtain ⟨c, hc, -⟩ := hf i
  obtain ⟨c', hc', -⟩ := hf j
  rw [Subsingleton.elim c' c] at hc'
  exact hc.symm.trans hc'

variable {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
  (b : Bool) {R : ℝ}

/-- **The knot of the model loop.**  If the permutation of the strands of `(w₁ ⊗ w₂) σ_k^{±1}`
is one cycle, the model loop closes, from any strand `a`, to a knot that runs through all the
`k + 1 + (l + 1)` turns, and this knot is a closure of the braid of the word. -/
theorem exists_isClosure_sumLoop (hR : (l : ℝ) + 1 < R)
    (hcyc : ∀ i j, (strandPerm (sumWord w₁ w₂ b)).SameCycle i j) (a : Fin (k + 1 + (l + 1))) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk (sumWord w₁ w₂ b))) K ∧
      ∀ t, K 0 t = cyl ((sumLoop w₁ w₂ b R a (((k + 1 + (l + 1) : ℕ) : ℝ) * t)).1,
        (sumLoop w₁ w₂ b R a (((k + 1 + (l + 1) : ℕ) : ℝ) * t)).2)
        (((k + 1 + (l + 1) : ℕ) : ℝ) * t) := by
  have hloop := isConfLoop_sumLoop w₁ w₂ b hR
  have hf : ∀ x : Fin (k + 1 + (l + 1)), ∃! c : Fin 1,
      (strandPerm (sumWord w₁ w₂ b)).SameCycle ((fun _ : Fin 1 => a) c) x :=
    fun x => ⟨0, hcyc a x, fun _ _ => Subsingleton.elim _ _⟩
  have hP : ∀ x, ContDiff ℝ ∞ fun θ => sumLoop w₁ w₂ b R x θ := fun x =>
    (hloop.contDiff_r x).prodMk (hloop.contDiff_z x)
  -- the knot of the model loop, and the closed braid of the word
  refine ⟨strandLink (strandPerm (sumWord w₁ w₂ b)) (fun x θ => sumLoop w₁ w₂ b R x θ)
    (fun _ : Fin 1 => a) hf hP
    (fun x θ => Prod.ext (hloop.shift_r x θ) (hloop.shift_z x θ))
    (fun θ x y hxy => hloop.inj θ x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    (fun x θ => hloop.pos x θ), ⟨sumWord w₁ w₂ b, closedBraid (sumWord w₁ w₂ b) _ hf, rfl,
      isClosedBraid_closedBraid _ _ hf,
      isotopic_of_confHomotopic (confHomotopic_strandPos_sumLoop w₁ w₂ b hR) _ hf _ _
        (fun _ _ => rfl) (fun _ _ => rfl)⟩, fun t => ?_⟩
  show cyl (sumLoop w₁ w₂ b R a (Function.minimalPeriod (strandPerm (sumWord w₁ w₂ b)) a * t))
    (Function.minimalPeriod (strandPerm (sumWord w₁ w₂ b)) a * t) = _
  rw [minimalPeriod_eq_of_forall_sameCycle hcyc a]

end Braid
