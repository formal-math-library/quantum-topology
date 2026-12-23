/-
The end classes of winding diagrams from the comparison of neighbouring turns.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingAssembly

/-!
# The chain of comparisons of the end classes

The class `C - a - t` of the winding diagram with `a` and `b` turns is pure when `B - t < a` and
`B + t ≤ b`, and is then the hook of `t + κ`, whose rank `R (t + κ)` is one far from zero.  The
complexes depend on a path of complex structures: if for each of them some path one turn further
keeps the rank of every class from dropping, a class that is not pure, which is one with `t` near
`-a`, is after some `2 B` such steps a pure class with very negative `t`, of rank one.  Being odd,
it has rank one itself.  So the homology has the sum of `R` over the window as its dimension for
all large numbers of turns and all these paths.

## Main results

* `FloerAnalysis.Surgery.eq_one_of_steps`: the chain.
* `FloerAnalysis.Surgery.exists_finrank_endClass_eq_one`: the classes that are not pure.
* `FloerAnalysis.Surgery.exists_finrank_eq_sum_of_steps`: the large surgery formula.
-/

open HeegaardFloer Finsupp Module

namespace FloerAnalysis.Surgery

variable {Pth : ℕ → ℕ → Type*}

/-- A rank that some path one turn further keeps from dropping, is kept so by `m` turns. -/
theorem le_of_steps {r : ∀ a b, Pth a b → ℤ → ℕ} {N : ℕ}
    (step : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ J : Pth a (b + 1),
      ∃ J' : Pth (a + 1) b, ∀ t, r a (b + 1) J t ≤ r (a + 1) b J' t) :
    ∀ m a b : ℕ, N ≤ a → N ≤ b → ∀ J : Pth a (b + m),
      ∃ J' : Pth (a + m) b, ∀ t, r a (b + m) J t ≤ r (a + m) b J' t := by
  intro m
  induction m with
  | zero => exact fun a b _ _ J => ⟨J, fun _ => le_rfl⟩
  | succ m ih =>
    intro a b ha hb J
    obtain ⟨J₁, h₁⟩ := step a (b + m) ha (by omega) J
    obtain ⟨J₂, h₂⟩ := ih (a + 1) b (by omega) hb J₁
    have key : ∀ n, n = a + 1 + m → ∃ J' : Pth n b, ∀ t,
        r a (b + (m + 1)) J t ≤ r n b J' t := by
      rintro n rfl
      exact ⟨J₂, fun t => (h₁ t).trans (h₂ t)⟩
    exact key (a + (m + 1)) (by omega)

/-- **The chain.**  If the rank of `t` does not drop along a step, is positive, and is at most one
where it is pure and `t` is very negative, then it is one at the `t` near `-a`. -/
theorem eq_one_of_steps {r : ∀ a b, Pth a b → ℤ → ℕ} {N : ℕ} {B M : ℤ}
    (step : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ J : Pth a (b + 1),
      ∃ J' : Pth (a + 1) b, ∀ t, r a (b + 1) J t ≤ r (a + 1) b J' t)
    (pos : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ J t, 1 ≤ r a b J t)
    (top : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ t : ℤ, B - t < a → B + t ≤ b → t ≤ -M →
      ∀ J, r a b J t ≤ 1) :
    ∃ N' : ℕ, ∀ a b : ℕ, N' ≤ a → N' ≤ b → ∀ t : ℤ, -(a : ℤ) - B ≤ t → t ≤ B - a →
      ∀ J, r a b J t = 1 := by
  refine ⟨2 * N + 4 * B.natAbs + M.natAbs + 2, fun a b ha hb t h1 h2 J => le_antisymm ?_
    (pos a b (by omega) (by omega) J t)⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + (2 * B.natAbs + 1) := ⟨b - (2 * B.natAbs + 1), by omega⟩
  obtain ⟨J', hJ'⟩ := le_of_steps step (2 * B.natAbs + 1) a b' (by omega) (by omega) J
  exact (hJ' t).trans (top _ _ (by omega) (by omega) t (by omega) (by omega) (by omega) J')

variable {X : ℕ → ℕ → Type*} [∀ a b, Finite (X a b)] {lab : ∀ a b, X a b → ZMod (a + b + 1)}
  {δ : ∀ a b, Pth a b → (X a b →₀ ZMod 2) →ₗ[ZMod 2] (X a b →₀ ZMod 2)} {R : ℤ → ℕ}
  {N M : ℕ} {B C₀ κ : ℤ}
  (sq : ∀ a b, N ≤ a → N ≤ b → ∀ J, δ a b J ∘ₗ δ a b J = 0)
  (hlab : ∀ a b, N ≤ a → N ≤ b → ∀ J x y, δ a b J (single x 1) y ≠ 0 → lab a b y = lab a b x)
  (hodd : ∀ a b, N ≤ a → N ≤ b → ∀ l,
    Odd (Nat.card {x : X a b // lab a b x ∈ ({l} : Set (ZMod (a + b + 1)))}))
  (middle : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ J, ∀ t : ℤ, B - t < a → B + t ≤ b →
    finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
      {((C₀ - a - t : ℤ) : ZMod (a + b + 1))} (δ a b J))) = R (t + κ))
  (step : ∀ a b : ℕ, N ≤ a → N ≤ b → ∀ J : Pth a (b + 1), ∃ J' : Pth (a + 1) b, ∀ t : ℤ,
    finrank (ZMod 2) (differentialHomology (levelComponent (lab a (b + 1)) (lab a (b + 1))
      {((C₀ - a - t : ℤ) : ZMod (a + (b + 1) + 1))} (δ a (b + 1) J))) ≤
      finrank (ZMod 2) (differentialHomology (levelComponent (lab (a + 1) b) (lab (a + 1) b)
        {((C₀ - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1))} (δ (a + 1) b J'))))
  (hfar : ∀ s : ℤ, M ≤ s.natAbs → R s = 1)

include sq hlab hodd middle step hfar in
/-- **The end classes**: for large numbers of turns every class that is not pure has rank one. -/
theorem exists_finrank_endClass_eq_one :
    ∃ N' : ℕ, ∀ a b : ℕ, N' ≤ a → N' ≤ b → ∀ J, ∀ l : ZMod (a + b + 1),
      (∀ t : ℤ, B - t < a → B + t ≤ b → l ≠ ((C₀ - a - t : ℤ) : ZMod (a + b + 1))) →
      finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b) {l} (δ a b J))) =
        1 := by
  obtain ⟨N', hN'⟩ := eq_one_of_steps (M := M + |κ|) (B := B)
    (r := fun a b J t => finrank (ZMod 2) (differentialHomology (levelComponent (lab a b) (lab a b)
      {((C₀ - a - t : ℤ) : ZMod (a + b + 1))} (δ a b J))))
    step (fun a b ha hb J t => (odd_finrank_classHomology (hlab a b ha hb J) (sq a b ha hb J)
      (hodd a b ha hb _)).pos) fun a b ha hb t h1 h2 h3 J => ((middle a b ha hb J t h1 h2).trans
        (hfar _ (by
          have := le_abs_self κ
          have := neg_abs_le κ
          omega))).le
  refine ⟨max N' N, fun a b ha hb J l hl => ?_⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective l
  set n : ℤ := ((a + b + 1 : ℕ) : ℤ) with hn
  set t := (C₀ - a - z + a + B) % n - a - B with ht
  have h0 := Int.emod_nonneg (C₀ - a - z + a + B) (show n ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (C₀ - a - z + a + B) (show 0 < n by omega)
  have hz : (z : ZMod (a + b + 1)) = ((C₀ - a - t : ℤ) : ZMod (a + b + 1)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨(C₀ - a - z + a + B) / n, ?_⟩
    rw [← hn, ht]
    have := Int.emod_add_mul_ediv (C₀ - a - z + a + B) n
    omega
  rw [hz]
  refine hN' a b (le_trans (le_max_left _ _) ha) (le_trans (le_max_left _ _) hb) t (by omega) ?_ J
  by_contra h2
  exact hl t (by omega) (by omega) hz

include sq hlab hodd middle step hfar in
/-- **The large surgery formula from the classes and the steps.**  For all large numbers of turns
the homology has the sum of `R` over the window of `a + b + 1` as its dimension. -/
theorem exists_finrank_eq_sum_of_steps :
    ∃ N' : ℕ, ∀ a b : ℕ, N' ≤ a → N' ≤ b → ∀ J,
      finrank (ZMod 2) (differentialHomology (δ a b J)) =
        ∑ s ∈ slopeWindow ((a + b + 1 : ℕ) : ℤ), R s := by
  obtain ⟨N', hN'⟩ := exists_finrank_endClass_eq_one sq hlab hodd middle step hfar
  refine ⟨max (max N' N) (M + κ.natAbs + B.natAbs + 1), fun a b ha hb J => ?_⟩
  simp only [max_le_iff] at ha hb
  refine finrank_eq_sum_slopeWindow_of_classes (hlab a b (by omega) (by omega) J)
    (C₀ - a + κ) (P := fun s => B - (s - κ) < a ∧ B + (s - κ) ≤ b) (fun s hs => ?_)
    (fun l hl => hN' a b (by omega) (by omega) J l fun t h1 h2 => ?_) fun s hs => hfar s ?_
  · rw [show C₀ - a + κ - s = C₀ - a - (s - κ) by ring,
      middle a b (by omega) (by omega) J (s - κ) hs.1 hs.2, sub_add_cancel]
  · have := hl (t + κ) ⟨by omega, by omega⟩
    rwa [show C₀ - a + κ - (t + κ) = C₀ - a - t by ring] at this
  · rw [mem_slopeWindow] at hs
    omega

end FloerAnalysis.Surgery
