/-
Histories through a sequence of levels with related components, and sums over the paths of a
sequence of matrices in which every path is determined by its first entry.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Histories through a sequence of levels whose graph of components is connected

Let levels `k = 0, …, N` be given, each with a set `C k` of components, and let the components
of consecutive levels be related by `ρ k : C k → C (k + 1) → Prop`.  The pairs `(k, i)` with the
relations `ρ` form a graph, which is called connected here when the only families of functions
`C k → ZMod 2` that agree on related components are the constants.

Suppose every level carries a set `A k` on which the functions `C k → ZMod 2` act freely
(through a difference `d k x y : C k → ZMod 2`), and consecutive levels are related by
`R k : A k → A (k + 1) → Prop`, two pairs related by `R k` differing exactly by functions that
agree on related components.  A *history* is a family `h k ∈ A k` with `R k (h k) (h (k + 1))`
for all `k` (`Histories.IsHistoryFrom`).  Then:

* `Histories.eq_of_isHistoryFrom`: a history is determined, from any level on, by its entry at
  that level;
* `Histories.exists_smul_eq_of_isHistoryFrom`: if vectors `u k x` satisfy
  `u k x = ∑ y, M k x y • u (k + 1) y` with `M k x y ≠ 0` exactly for `R k x y`, then along a
  history `u 0 (h 0)` is a nonzero multiple of `u N (h N)`.

In the application the levels are the frames of a movie of link diagrams, `C k` numbers the
components of the `k`-th frame, `A k` is the set of canonical generators of its Lee homology,
and `u k x` is the image of the generator `x` under the map of the part of the movie above the
level `k`.
-/

namespace Histories

variable {N : ℕ} {C : Fin (N + 1) → Type*}

/-- If the only families of functions on the components that agree on related components are
the constants, and the first and the last level have a component, then every level has one. -/
theorem nonempty_of_connected (ρ : ∀ k : Fin N, C k.castSucc → C k.succ → Prop)
    (hconn : ∀ f : ∀ k, C k → ZMod 2,
      (∀ (k : Fin N) (i : C k.castSucc) (j : C k.succ), ρ k i j → f k.castSucc i = f k.succ j) →
        ∀ k i k' i', f k i = f k' i')
    [Nonempty (C 0)] [Nonempty (C (Fin.last N))] (k₁ : Fin (N + 1)) : Nonempty (C k₁) := by
  by_contra hemp
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (C 0))
  obtain ⟨iN⟩ := (inferInstance : Nonempty (C (Fin.last N)))
  have h := hconn (fun k _ => if k < k₁ then 0 else 1) (fun k i j _ => by
    by_cases h1 : k.castSucc < k₁
    · by_cases h2 : k.succ < k₁
      · rw [if_pos h1, if_pos h2]
      · refine absurd ⟨?_⟩ hemp
        have e : k₁ = k.succ := by
          apply Fin.ext
          have h1' : (k.castSucc : ℕ) < k₁ := h1
          have h2' : (k₁ : ℕ) ≤ k.succ := not_lt.1 h2
          simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2' ⊢
          omega
        exact e ▸ j
    · have h2 : ¬ k.succ < k₁ := fun h2 =>
        h1 ((Fin.castSucc_lt_succ (i := k)).trans h2)
      rw [if_neg h1, if_neg h2]) 0 i₀ (Fin.last N) iN
  have h0 : (0 : Fin (N + 1)) < k₁ :=
    Fin.pos_of_ne_zero fun e => hemp ⟨e ▸ i₀⟩
  rw [if_pos h0, if_neg (not_lt.2 (Fin.le_last k₁))] at h
  exact zero_ne_one h

/-! ### Histories -/

variable {A : Fin (N + 1) → Type*}

/-- A family `h k ∈ A k` is a history from the level `k₀` for the relations `R` if
`R k (h k) (h (k + 1))` holds for every `k` from `k₀` on.  The entries below `k₀` play no
role. -/
def IsHistoryFrom (R : ∀ k : Fin N, A k.castSucc → A k.succ → Prop) (k₀ : Fin (N + 1))
    (h : ∀ k, A k) : Prop :=
  ∀ k : Fin N, k₀ ≤ k.castSucc → R k (h k.castSucc) (h k.succ)

section

variable {R : ∀ k : Fin N, A k.castSucc → A k.succ → Prop}

/-- A history from the level `k + 1` is continued downwards by an element related to its entry
at `k + 1`. -/
theorem IsHistoryFrom.update [DecidableEq (Fin (N + 1))] {k : Fin N} {h : ∀ k, A k}
    (hh : IsHistoryFrom R k.succ h) {x : A k.castSucc} (hx : R k x (h k.succ)) :
    IsHistoryFrom R k.castSucc (Function.update h k.castSucc x) := by
  intro k' hk'
  have hle : (k : ℕ) ≤ k' := hk'
  have h1 : k'.succ ≠ k.castSucc := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    omega
  rw [Function.update_of_ne h1]
  by_cases hkk : k' = k
  · subst hkk
    rw [Function.update_self]
    exact hx
  · have h2 : k'.castSucc ≠ k.castSucc := fun e => hkk (Fin.castSucc_injective _ e)
    rw [Function.update_of_ne h2]
    refine hh k' ?_
    have hlt : (k : ℕ) < k' := lt_of_le_of_ne hle (fun e => hkk (Fin.ext e.symm))
    show (k.succ : ℕ) ≤ k'.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

/-- A history from a level is a history from the next level. -/
theorem IsHistoryFrom.succ {k : Fin N} {h : ∀ k, A k} (hh : IsHistoryFrom R k.castSucc h) :
    IsHistoryFrom R k.succ h := fun k' hk' =>
  hh k' ((Fin.castSucc_lt_succ (i := k)).le.trans hk')

end

section Torsor

variable (d : ∀ k, A k → A k → C k → ZMod 2)
  (hd_add : ∀ k x y z, d k x y + d k y z = d k x z)
  (hd_inj : ∀ k x y, d k x y = 0 → x = y)
  (ρ : ∀ k : Fin N, C k.castSucc → C k.succ → Prop)
  (R : ∀ k : Fin N, A k.castSucc → A k.succ → Prop)
  (hR : ∀ (k : Fin N) x y x' y', R k x y →
    (R k x' y' ↔ ∀ i j, ρ k i j → d k.castSucc x x' i = d k.succ y y' j))
  (hconn : ∀ f : ∀ k, C k → ZMod 2,
    (∀ (k : Fin N) (i : C k.castSucc) (j : C k.succ), ρ k i j → f k.castSucc i = f k.succ j) →
      ∀ k i k' i', f k i = f k' i')

include hd_add in
/-- The difference of an element and itself is zero. -/
theorem d_self (k : Fin (N + 1)) (x : A k) : d k x x = 0 :=
  add_eq_left.1 (hd_add k x x x)

include hd_add hd_inj hR hconn in
/-- **Uniqueness of histories upwards.**  Let the functions `C k → ZMod 2` act freely on
`A k`, with difference `d k`, and let two pairs related by `R k` differ exactly by functions
that agree on the components related by `ρ k`.  If the graph of the components is connected and
every level has a component, two histories from a level `k₀` with the same entry at `k₀` have
the same entries at all levels from `k₀` on. -/
theorem eq_of_isHistoryFrom [∀ k, Nonempty (C k)] {k₀ : Fin (N + 1)} {h h' : ∀ k, A k}
    (hh : IsHistoryFrom R k₀ h) (hh' : IsHistoryFrom R k₀ h') (h0 : h k₀ = h' k₀)
    {j : Fin (N + 1)} (hj : k₀ ≤ j) : h j = h' j := by
  classical
  let g : ∀ k, C k → ZMod 2 := fun k => if k₀ ≤ k then d k (h k) (h' k) else 0
  have hg : ∀ (k : Fin N) (i : C k.castSucc) (j : C k.succ), ρ k i j →
      g k.castSucc i = g k.succ j := by
    intro k i j hij
    by_cases hk : k₀ ≤ k.castSucc
    · have hk' : k₀ ≤ k.succ := hk.trans (Fin.castSucc_lt_succ (i := k)).le
      show (if k₀ ≤ k.castSucc then d k.castSucc (h k.castSucc) (h' k.castSucc) else 0) i =
        (if k₀ ≤ k.succ then d k.succ (h k.succ) (h' k.succ) else 0) j
      rw [if_pos hk, if_pos hk']
      exact (hR k _ _ _ _ (hh k hk)).1 (hh' k hk) i j hij
    · show (if k₀ ≤ k.castSucc then d k.castSucc (h k.castSucc) (h' k.castSucc) else 0) i =
        (if k₀ ≤ k.succ then d k.succ (h k.succ) (h' k.succ) else 0) j
      rw [if_neg hk]
      by_cases hk' : k₀ ≤ k.succ
      · have e : k₀ = k.succ := by
          apply Fin.ext
          have h1 : (k.castSucc : ℕ) < k₀ := lt_of_not_ge hk
          have h2 : (k₀ : ℕ) ≤ k.succ := hk'
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
          omega
        have h0' : h k.succ = h' k.succ := e ▸ h0
        rw [if_pos hk', h0', d_self d hd_add]
        rfl
      · rw [if_neg hk']
        rfl
  have hgc := hconn g hg
  apply hd_inj
  funext i
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (C k₀))
  have h1 : g j i = g k₀ i₀ := hgc j i k₀ i₀
  have h2 : g j i = d j (h j) (h' j) i := by
    show (if k₀ ≤ j then d j (h j) (h' j) else 0) i = _
    rw [if_pos hj]
  have h3 : g k₀ i₀ = 0 := by
    show (if k₀ ≤ k₀ then d k₀ (h k₀) (h' k₀) else 0) i₀ = _
    rw [if_pos le_rfl, h0, d_self d hd_add]
    rfl
  rw [← h2, h1, h3]
  rfl

end Torsor

/-! ### The sum over the paths -/

section PathSum

variable {R : ∀ k : Fin N, A k.castSucc → A k.succ → Prop}
  {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [∀ k, Fintype (A k)]

/-- **The sum over the paths along a history.**  Let `u k x` be vectors, for `x ∈ A k`, with
`u k x = ∑ y, M k x y • u (k + 1) y`, where the coefficient `M k x y` is nonzero exactly when
`R k x y`.  If histories are determined, from any level on, by their entry at that level, then
along a history `h` from the level `k₀` the vector `u k₀ (h k₀)` is a nonzero multiple of the
vector of the last entry of `h`. -/
theorem exists_smul_eq_of_isHistoryFrom (u : ∀ k, A k → W)
    (M : ∀ k : Fin N, A k.castSucc → A k.succ → K)
    (hu : ∀ (k : Fin N) (x : A k.castSucc), u k.castSucc x = ∑ y, M k x y • u k.succ y)
    (hM : ∀ (k : Fin N) (x : A k.castSucc) (y : A k.succ), M k x y ≠ 0 ↔ R k x y)
    (huniq : ∀ (k₀ : Fin (N + 1)) (h h' : ∀ k, A k), IsHistoryFrom R k₀ h →
      IsHistoryFrom R k₀ h' → h k₀ = h' k₀ → ∀ j, k₀ ≤ j → h j = h' j)
    {k₀ : Fin (N + 1)} {h : ∀ k, A k} (hh : IsHistoryFrom R k₀ h) :
    ∃ w : K, w ≠ 0 ∧ u k₀ (h k₀) = w • u (Fin.last N) (h (Fin.last N)) := by
  classical
  have key : ∀ k₀ : Fin (N + 1),
      (∀ h : ∀ k, A k, IsHistoryFrom R k₀ h →
        ∃ w : K, w ≠ 0 ∧ u k₀ (h k₀) = w • u (Fin.last N) (h (Fin.last N))) ∧
      (∀ x : A k₀, (∀ h : ∀ k, A k, IsHistoryFrom R k₀ h → h k₀ ≠ x) → u k₀ x = 0) := by
    intro k₀
    induction k₀ using Fin.reverseInduction with
    | last =>
      refine ⟨fun h _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩, fun x hx => ?_⟩
      refine absurd (Function.update_self (Fin.last N) x h) (hx _ ?_)
      intro k hk
      exact absurd hk (not_le.2 (Fin.castSucc_lt_last k))
    | cast k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun h hh => ?_, fun x hx => ?_⟩
      · obtain ⟨w, hw, hwe⟩ := ih1 h hh.succ
        refine ⟨M k (h k.castSucc) (h k.succ) * w,
          mul_ne_zero ((hM k _ _).2 (hh k le_rfl)) hw, ?_⟩
        rw [hu, Finset.sum_eq_single (h k.succ), hwe, smul_smul]
        · intro y _ hy
          by_cases hMy : M k (h k.castSucc) y = 0
          · rw [hMy, zero_smul]
          · rw [ih2 y, smul_zero]
            intro h₂ hh₂ e
            have hh₂' : IsHistoryFrom R k.castSucc
                (Function.update h₂ k.castSucc (h k.castSucc)) :=
              hh₂.update (by rw [e]; exact (hM k _ _).1 hMy)
            have e2 := huniq k.castSucc _ _ hh₂' hh (Function.update_self ..) k.succ
              (Fin.castSucc_lt_succ (i := k)).le
            rw [Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne'] at e2
            exact hy (e.symm.trans e2)
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · rw [hu]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hMy : M k x y = 0
        · rw [hMy, zero_smul]
        · rw [ih2 y, smul_zero]
          intro h₂ hh₂ e
          have hh₂' : IsHistoryFrom R k.castSucc (Function.update h₂ k.castSucc x) :=
            hh₂.update (by rw [e]; exact (hM k _ _).1 hMy)
          exact hx _ hh₂' (Function.update_self ..)
  exact (key k₀).1 h hh

end PathSum

end Histories
