/-
Sums over permutations by the places of the two places in front.
-/
import Canon.Lemmas.FieldTheory.BV.PermSum
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Insert

/-!
# Sums over permutations by the places of a pair

A term of a second order operator puts the two arguments of a kernel, which stand in front, into
some places of a tensor product.  The sum of a function on all permutations splits by the places
`(i, j)` of the pair in front; the part of `(i, j)` is the sum over one coset of the permutations
of the places behind.

## Main definitions and results

* `BVTheory.frontPerm`: a permutation of the places behind the pair as one of all places.
* `BVTheory.pairPart`, `BVTheory.sum_pairPart`: the parts and the splitting.
* `BVTheory.sum_frontPerm`: a part as a sum over the permutations of the places behind.
* `BVTheory.sum_perm_pairPart`, `BVTheory.sum_pairPart_of_invariant`: sums of parts over
  permutations of some of the places.
-/

open scoped Manifold
open Finset

noncomputable section

universe u

namespace BVTheory

variable {m N : ℕ}

/-- A permutation of the places behind the pair in front as a permutation of all places. -/
def frontPerm (h : 2 + m = N) (θ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin N) :=
  (finCongr h).permCongr (blockPerm (1 : Equiv.Perm (Fin 2)) θ)

/-- The places of the pair in front. -/
def frontPlace (h : 2 + m = N) (a : Fin 2) : Fin N :=
  Fin.cast h (Fin.castAdd m a)

/-- The value of a place in front. -/
@[simp]
theorem val_frontPlace (h : 2 + m = N) (a : Fin 2) : (frontPlace h a : ℕ) = a := rfl

/-- Permutations of the places behind fix those in front. -/
@[simp]
theorem frontPerm_frontPlace (h : 2 + m = N) (θ : Equiv.Perm (Fin m)) (a : Fin 2) :
    frontPerm h θ (frontPlace h a) = frontPlace h a := by
  subst h
  simp [frontPerm, frontPlace]

/-- Different permutations of the places behind are different. -/
theorem frontPerm_injective (h : 2 + m = N) : Function.Injective (frontPerm h) := fun θ θ' e =>
  Equiv.ext fun i => Fin.natAdd_injective _ 2 <| by
    rw [← blockPerm_natAdd 1 θ, ← blockPerm_natAdd 1 θ', (finCongr h).permCongr.injective e]

/-- A permutation that fixes the places in front permutes those behind. -/
theorem exists_frontPerm_eq (h : 2 + m = N) {ρ : Equiv.Perm (Fin N)}
    (hρ : ∀ a, ρ (frontPlace h a) = frontPlace h a) : ∃ θ, frontPerm h θ = ρ := by
  subst h
  simp only [frontPlace, Fin.cast_eq_self] at hρ
  have hne : ∀ i : Fin m, ∃ j : Fin m, ρ (Fin.natAdd 2 i) = Fin.natAdd 2 j := fun i => by
    obtain ⟨z, hz⟩ : ∃ z, ρ (Fin.natAdd 2 i) = z := ⟨_, rfl⟩
    revert hz
    refine Fin.addCases (fun a ha => ?_) (fun j hj => ⟨j, hj⟩) z
    have := ρ.injective (ha.trans (hρ a).symm)
    simp [Fin.ext_iff] at this
    omega
  choose f hf using hne
  have hinj : Function.Injective f := fun i j hij =>
    Fin.natAdd_injective _ _ (ρ.injective (by rw [hf, hf, hij]))
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, Equiv.ext fun i =>
    Fin.addCases (fun a => by simp [frontPerm, hρ])
      (fun j => by simp [frontPerm, hf]) i⟩

/-- Some permutation puts the pair in front into any two different places. -/
theorem exists_perm_frontPlace (h : 2 + m = N) {i j : Fin N} (hij : i ≠ j) :
    ∃ ρ : Equiv.Perm (Fin N), ρ (frontPlace h 0) = i ∧ ρ (frontPlace h 1) = j := by
  set p := frontPlace h 0
  set q := frontPlace h 1
  have hpq : p ≠ q := fun e => by simpa [p, q] using congrArg Fin.val e
  set σ := Equiv.swap p i
  refine ⟨Equiv.swap (σ q) j * σ, ?_, by simp⟩
  have hq : σ q ≠ i := fun e => hpq (σ.injective ((Equiv.swap_apply_left p i).trans e.symm))
  simp [σ, Equiv.swap_apply_of_ne_of_ne hq.symm hij]

/-- The part of the sum of a function on the permutations where the pair in front goes to the
places `i` and `j`. -/
def pairPart (h : 2 + m = N) (f : Equiv.Perm (Fin N) → ℝ) (i j : Fin N) : ℝ :=
  ∑ ρ with ρ (frontPlace h 0) = i ∧ ρ (frontPlace h 1) = j, f ρ

/-- The two places of the pair are different. -/
theorem pairPart_self (h : 2 + m = N) (f : Equiv.Perm (Fin N) → ℝ) (i : Fin N) :
    pairPart h f i i = 0 := by
  refine Finset.sum_eq_zero fun ρ hρ => absurd ?_ (show frontPlace h 0 ≠ frontPlace h 1 from
    fun e => by simpa using congrArg Fin.val e)
  rw [Finset.mem_filter] at hρ
  exact ρ.injective (hρ.2.1.trans hρ.2.2.symm)

/-- **The splitting**: a weighted sum over all permutations by the places of the pair. -/
theorem sum_pairPart (h : 2 + m = N) (f : Equiv.Perm (Fin N) → ℝ) (c : Fin N → Fin N → ℝ) :
    ∑ ρ, c (ρ (frontPlace h 0)) (ρ (frontPlace h 1)) * f ρ =
      ∑ i, ∑ j, c i j * pairPart h f i j := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin N => c p.1 p.2 * pairPart h f p.1 p.2),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ρ : Equiv.Perm (Fin N) => (ρ (frontPlace h 0), ρ (frontPlace h 1)))
      fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairPart, Finset.mul_sum]
  refine Finset.sum_congr (by simp [Prod.ext_iff]) fun ρ hρ => ?_
  rw [Finset.mem_filter] at hρ
  rw [hρ.2.1, hρ.2.2]

/-- **A part as a sum over the permutations of the places behind.** -/
theorem sum_frontPerm (h : 2 + m = N) (f : Equiv.Perm (Fin N) → ℝ) (ρ₀ : Equiv.Perm (Fin N)) :
    ∑ θ, f (ρ₀ * frontPerm h θ) =
      pairPart h f (ρ₀ (frontPlace h 0)) (ρ₀ (frontPlace h 1)) := by
  refine Finset.sum_bij (fun θ _ => ρ₀ * frontPerm h θ) (fun θ _ => by simp)
    (fun θ _ θ' _ e => frontPerm_injective h (mul_left_cancel e)) (fun ρ hρ => ?_) fun _ _ => rfl
  rw [Finset.mem_filter] at hρ
  obtain ⟨θ, hθ⟩ := exists_frontPerm_eq h (ρ := ρ₀⁻¹ * ρ) fun a => by
    fin_cases a <;> simp [hρ.2.1, hρ.2.2]
  exact ⟨θ, Finset.mem_univ _, by rw [hθ, mul_inv_cancel_left]⟩

/-- Parts of functions related by a permutation from the left. -/
theorem pairPart_apply (h : 2 + m = N) {f g : Equiv.Perm (Fin N) → ℝ} {σ : Equiv.Perm (Fin N)}
    (hf : ∀ ρ, g (σ * ρ) = f ρ) (i j : Fin N) :
    pairPart h g (σ i) (σ j) = pairPart h f i j :=
  (Finset.sum_equiv (Equiv.mulLeft σ) (fun ρ => by simp) fun ρ _ => (hf ρ).symm).symm

/-- **Sums of parts over the permutations of some of the places.** -/
theorem sum_perm_pairPart {q r : ℕ} (h : 2 + m = N) (h' : 2 + q = r)
    (f : Equiv.Perm (Fin N) → ℝ) (ι : Fin r → Fin N) (c : Fin r → Fin r → ℝ) :
    ∑ π : Equiv.Perm (Fin r), c (π (frontPlace h' 0)) (π (frontPlace h' 1)) *
        pairPart h f (ι (π (frontPlace h' 0))) (ι (π (frontPlace h' 1))) =
      (q.factorial : ℝ) * ∑ i, ∑ j, c i j * pairPart h f (ι i) (ι j) := by
  refine (Finset.sum_congr rfl fun π _ => (mul_one _).symm).trans
    ((sum_pairPart h' (fun _ => 1) fun i j => c i j * pairPart h f (ι i) (ι j)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [pairPart_self]
  · obtain ⟨ρ, hi, hj⟩ := exists_perm_frontPlace h' hij
    rw [← hi, ← hj, ← sum_frontPerm h' (fun _ => (1 : ℝ)) ρ]
    simp [Fintype.card_perm]
    ring

/-- Parts that are the same for all pairs from some of the places are their mean. -/
theorem sum_pairPart_of_invariant {q r : ℕ} (h : 2 + m = N) (h' : 2 + q = r)
    (f : Equiv.Perm (Fin N) → ℝ) (ι : Fin r → Fin N)
    (hf : ∀ (π : Equiv.Perm (Fin r)) i j,
      pairPart h f (ι (π i)) (ι (π j)) = pairPart h f (ι i) (ι j)) :
    (q.factorial : ℝ) * ∑ i, ∑ j, pairPart h f (ι i) (ι j) =
      (r.factorial : ℝ) * pairPart h f (ι (frontPlace h' 0)) (ι (frontPlace h' 1)) := by
  have h1 := sum_perm_pairPart h h' f ι fun _ _ => 1
  simp only [one_mul] at h1
  rw [← h1, Finset.sum_congr rfl fun π _ => hf π _ _]
  simp [Fintype.card_perm]

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- Permuting the places behind a kernel in front. -/
theorem reindex_frontPerm_insertKernel (h : 2 + m = N) (K : Kernel E 2) (θ : Equiv.Perm (Fin m))
    (w : Kernel E m) : reindex (frontPerm h θ) (castKernel h (insertKernel K w)) =
      castKernel h (insertKernel K (reindex θ w)) := by
  rw [frontPerm, reindex_castKernel, reindex_blockPerm_insertKernel]

end BVTheory
