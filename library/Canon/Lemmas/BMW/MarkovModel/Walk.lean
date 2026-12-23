import Canon.Lemmas.BMW.MarkovModel.Graph
import Mathlib.Data.Finset.Sigma

/-!
# Walks from the root of a walk graph

The walks of length `n` from the root, sorted by their end points; the finite set of all of them;
which vertices are end points of walks of length `n`; and the fact that the root has exactly one
neighbour.
-/

namespace BMW

namespace WalkGraph

variable {r q : ℂˣ} (Γ : WalkGraph r q)

/-- A vertex that walks of length `n` from the root can reach: its degree is at most `n` and has
the parity of `n`. -/
def Reach (n : ℕ) (a : Γ.V) : Prop :=
  Γ.deg a ≤ n ∧ Γ.deg a % 2 = n % 2

/-- A walk of length `n` from the root to the vertex `a`. -/
inductive Walk : ℕ → Γ.V → Type
  | nil : Walk 0 Γ.root
  | cons {n : ℕ} {a : Γ.V} (t : Walk n a) (b : Γ.V) (h : b ∈ Γ.nbr a) : Walk (n + 1) b

variable {Γ}

/-- The end point of a walk of length `n` is reached at `n`. -/
theorem Walk.reach {n : ℕ} {a : Γ.V} (t : Γ.Walk n a) : Γ.Reach n a := by
  induction t with
  | nil => simp [Reach, Γ.deg_root]
  | @cons n a t b h ih =>
    rcases Γ.deg_nbr h with h' | h' <;> obtain ⟨h1, h2⟩ := ih <;>
      exact ⟨by omega, by omega⟩

variable (Γ)

/-- Prolonging a walk by one step, as an injection. -/
def extendWalk (n : ℕ) :
    (Σ t : (Σ a : Γ.V, Γ.Walk n a), {b // b ∈ Γ.nbr t.1}) ↪ (Σ b : Γ.V, Γ.Walk (n + 1) b) where
  toFun p := ⟨p.2.1, .cons p.1.2 p.2.1 p.2.2⟩
  inj' := by
    rintro ⟨⟨a, t⟩, ⟨b, hb⟩⟩ ⟨⟨a', t'⟩, ⟨b', hb'⟩⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    simp only at h1
    subst h1
    injection (eq_of_heq h2) with _ e1 e2
    subst e1
    obtain rfl := eq_of_heq e2
    rfl

/-- All walks of length `n` from the root, with their end points. -/
noncomputable def walks : (n : ℕ) → Finset (Σ a : Γ.V, Γ.Walk n a)
  | 0 => {⟨Γ.root, .nil⟩}
  | n + 1 => ((walks n).sigma fun t => (Γ.nbr t.1).attach).map (Γ.extendWalk n)

variable {Γ}

/-- Every walk is listed. -/
theorem mem_walks {n : ℕ} {a : Γ.V} (t : Γ.Walk n a) : (⟨a, t⟩ : Σ a, Γ.Walk n a) ∈ Γ.walks n := by
  induction t with
  | nil => exact Finset.mem_singleton_self _
  | @cons n a t b h ih =>
    rw [walks, Finset.mem_map]
    exact ⟨⟨⟨a, t⟩, ⟨b, h⟩⟩, Finset.mem_sigma.mpr ⟨ih, Finset.mem_attach _ _⟩, rfl⟩

/-- A sum over the walks of length `n + 1` is a double sum. -/
theorem sum_walks_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Σ a : Γ.V, Γ.Walk (n + 1) a) → M) :
    ∑ s ∈ Γ.walks (n + 1), f s =
      ∑ t ∈ Γ.walks n, ∑ b ∈ (Γ.nbr t.1).attach, f ⟨b.1, .cons t.2 b.1 b.2⟩ := by
  rw [walks, Finset.sum_map, Finset.sum_sigma]
  rfl

/-- The only walk of length zero. -/
theorem sum_walks_zero {M : Type*} [AddCommMonoid M] (f : (Σ a : Γ.V, Γ.Walk 0 a) → M) :
    ∑ s ∈ Γ.walks 0, f s = f ⟨Γ.root, .nil⟩ :=
  Finset.sum_singleton _ _

/-- A vertex has a neighbour, as soon as the loop value is not zero. -/
theorem nbr_nonempty (hx : BWMAlgebra.loopValue (r : ℂ) q ≠ 0) (a : Γ.V) : (Γ.nbr a).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hs := Γ.sum_D a
  rw [h, Finset.sum_empty] at hs
  exact absurd hs.symm (mul_ne_zero hx (Γ.D_ne_zero a))

/-- Every vertex that can be reached at `n` is the end point of a walk of length `n`. -/
theorem exists_walk (hx : BWMAlgebra.loopValue (r : ℂ) q ≠ 0) :
    ∀ {n : ℕ} {a : Γ.V}, Γ.Reach n a → Nonempty (Γ.Walk n a)
  | 0, a, h => by
    obtain rfl := Γ.eq_root_of_deg (Nat.le_zero.mp h.1)
    exact ⟨.nil⟩
  | n + 1, a, h => by
    obtain ⟨h1, h2⟩ := h
    have hb : ∃ b ∈ Γ.nbr a, Γ.Reach n b := by
      rcases Nat.lt_or_ge (Γ.deg a) (n + 1) with hlt | hge
      · obtain ⟨b, hb⟩ := nbr_nonempty hx a
        refine ⟨b, hb, ?_⟩
        rcases Γ.deg_nbr hb with h' | h' <;> exact ⟨by omega, by omega⟩
      · have ha : a ≠ Γ.root := by
          rintro rfl
          rw [Γ.deg_root] at hge
          omega
        obtain ⟨b, hb, hdeg⟩ := Γ.exists_lower ha
        exact ⟨b, hb, by omega, by omega⟩
    obtain ⟨b, hb, hreach⟩ := hb
    obtain ⟨t⟩ := exists_walk hx hreach
    exact ⟨.cons t a (Γ.mem_nbr_symm hb)⟩

/-- The root has exactly one neighbour. -/
theorem eq_of_mem_nbr_root {a b : Γ.V} (ha : a ∈ Γ.nbr Γ.root) (hb : b ∈ Γ.nbr Γ.root) :
    a = b := by
  have hdeg : ∀ c ∈ Γ.nbr Γ.root, Γ.deg c = Γ.deg Γ.root + 1 := fun c hc => by
    rcases Γ.deg_nbr hc with h | h
    · exact h
    · rw [Γ.deg_root] at h; omega
  exact Γ.val_injOn ha hb (hdeg a ha) (hdeg b hb) (by rw [Γ.val_root ha, Γ.val_root hb])

/-- A neighbour of a vertex reached at `n` is reached at `n + 1`. -/
theorem Reach.nbr {n : ℕ} {a b : Γ.V} (h : Γ.Reach n a) (hb : b ∈ Γ.nbr a) :
    Γ.Reach (n + 1) b := by
  rcases Γ.deg_nbr hb with h' | h' <;> exact ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- A neighbour at level `n + 1` of a vertex reached at `n` is either reached at `n - 1` or has
degree `n + 1`. -/
theorem Reach.deg_cases {n : ℕ} {a b : Γ.V} (h : Γ.Reach (n + 1) a) (hb : b ∈ Γ.nbr a) :
    Γ.Reach n b ∨ (Γ.deg b = n + 2 ∧ Γ.deg a = n + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases Γ.deg_nbr hb with h' | h'
  · rcases Nat.lt_or_ge (Γ.deg a) (n + 1) with h3 | h3
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

end WalkGraph

end BMW
