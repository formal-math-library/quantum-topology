/-
Towers of partial totalisations whose cochains are exact above some stage.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# Finite totalisations

In the tower of partial totalisations of a cosimplicial object the fibre of the `s`th stage over
the one before has as homotopy groups the `s`th normalised cochains, and the composite of the two
connecting maps is their differential. If the cochains are exact above a stage `N`, the image of
each stage in the one before no longer changes from `N` on. So the groups of the limit are the
image of stage `N + 1` in stage `N`, and only these two stages enter.

Groups are indexed by the stage and the total degree.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.exists_sub_r_eq`
* `DerivedGeometry.SupportConditions.TotalisationTower.Limit.injective_π`
* `DerivedGeometry.SupportConditions.TotalisationTower.Limit.range_π_eq`
-/

universe u

namespace DerivedGeometry.SupportConditions

/-- The groups of a tower of partial totalisations, with the cochains separating the stages and
the exact sequences that join them. -/
structure TotalisationTower where
  /-- The cochains. -/
  C : ℕ → ℤ → AddCommGrpCat.{u}
  /-- The stages. -/
  T : ℕ → ℤ → AddCommGrpCat.{u}
  /-- The restriction to the stage before. -/
  r : ∀ s i, T (s + 1) i →+ T s i
  /-- The inclusion of the fibre. -/
  a : ∀ s i, C s i →+ T s i
  /-- The connecting map. -/
  δ : ∀ s i, T s i →+ C (s + 1) (i + 1)
  /-- The fibre is the kernel of the restriction. -/
  exact_a_r : ∀ s i, Function.Exact (a (s + 1) i) (r s i)
  /-- What restricts is killed by the connecting map. -/
  exact_r_δ : ∀ s i, Function.Exact (r s i) (δ s i)
  /-- The connecting map fills the kernel of the next inclusion. -/
  exact_δ_a : ∀ s i, Function.Exact (δ s i) (a (s + 1) (i + 1))
  /-- The first stage is the first cochain group. -/
  bijective_a_zero : ∀ i, Function.Bijective (a 0 i)

namespace TotalisationTower

variable (X : TotalisationTower.{u})

/-- The differential of the cochains. -/
def d (s : ℕ) (i : ℤ) : X.C s i →+ X.C (s + 1) (i + 1) :=
  (X.δ s i).comp (X.a s i)

/-- The differential on an element. -/
theorem d_apply (s : ℕ) (i : ℤ) (c : X.C s i) : X.d s i c = X.δ s i (X.a s i c) :=
  rfl

/-- The cochains are exact beyond stage `N`. -/
def IsExactAbove (N : ℕ) : Prop :=
  ∀ s i, N ≤ s → Function.Exact (X.d s i) (X.d (s + 1) (i + 1))

variable {X}

/-- A bound may be enlarged. -/
theorem IsExactAbove.mono {M N : ℕ} (h : X.IsExactAbove M) (hMN : M ≤ N) : X.IsExactAbove N :=
  fun s i hs => h s i (hMN.trans hs)

variable {N : ℕ} (h : X.IsExactAbove N)
include h

/-- What comes from the stage after comes from two stages after. -/
theorem IsExactAbove.exists_lift {s : ℕ} (hs : N ≤ s + 1) (i : ℤ) (x : X.T (s + 1) i) :
    ∃ z : X.T (s + 2) i, X.r s i (X.r (s + 1) i z) = X.r s i x := by
  obtain ⟨c, hc⟩ := (h (s + 1) i hs (X.δ (s + 1) i x)).1 (by
    rw [d_apply, (X.exact_δ_a (s + 1) i).apply_apply_eq_zero, map_zero])
  obtain ⟨z, hz⟩ := (X.exact_r_δ (s + 1) i (x - X.a (s + 1) i c)).1 (by
    rw [map_sub, ← d_apply, hc, sub_self])
  exact ⟨z, by rw [hz, map_sub, (X.exact_a_r s i).apply_apply_eq_zero, sub_zero]⟩

/-- An element of stage `s + 1` that comes from the next stage and vanishes at stage `s` is
zero. -/
theorem IsExactAbove.r_eq_zero {s : ℕ} (hs : N ≤ s) {i : ℤ} {z : X.T (s + 2) i}
    (hz : X.r s i (X.r (s + 1) i z) = 0) : X.r (s + 1) i z = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c, hc⟩ := (X.exact_a_r s (j + 1) _).1 hz
  obtain ⟨c', hc'⟩ := (h s j hs c).1 (by
    rw [d_apply, hc, (X.exact_r_δ (s + 1) (j + 1)).apply_apply_eq_zero])
  rw [← hc, ← hc', d_apply, (X.exact_δ_a s j).apply_apply_eq_zero]

/-- A family can be solved for telescoping with any correction at stage `N` that comes from the
stage after; in particular there is no derived limit. -/
theorem exists_sub_r_eq (i : ℤ) (y : ∀ s, X.T s i) {u₀ : X.T N i}
    (hu₀ : u₀ ∈ (X.r N i).range) :
    ∃ x : ∀ s, X.T s i, (∀ s, x s - X.r s i (x (s + 1)) = y s) ∧ x N = y N + u₀ := by
  classical
  -- a correction coming from the stage after, from `N` on
  let P (s : ℕ) := {u : X.T s i // u ∈ (X.r s i).range}
  let pin (s : ℕ) : P s :=
    if e : N = s then e ▸ ⟨u₀, hu₀⟩ else ⟨0, zero_mem _⟩
  have hstep : ∀ s, N ≤ s → ∀ u : P s, ∃ u' : P (s + 1),
      X.r s i u'.1 = u.1 - X.r s i (y (s + 1)) := by
    rintro s hs ⟨_, x, rfl⟩
    obtain ⟨z, hz⟩ := h.exists_lift (Nat.le_succ_of_le hs) i (x - y (s + 1))
    exact ⟨⟨_, z, rfl⟩, hz.trans (map_sub _ _ _)⟩
  let u : ∀ s, P s := fun s =>
    Nat.rec (motive := P) (pin 0)
      (fun s u => if hs : N ≤ s then (hstep s hs u).choose else pin (s + 1)) s
  have hu : ∀ s, N ≤ s → X.r s i (u (s + 1)).1 = (u s).1 - X.r s i (y (s + 1)) := fun s hs => by
    simp only [u, dif_pos hs]
    exact (hstep s hs _).choose_spec
  have huN' : ∀ s (e : N = s), u s = e ▸ (⟨u₀, hu₀⟩ : P N) := by
    rintro (_ | s) e
    · exact dif_pos e
    · exact (dif_neg (show ¬ N ≤ s by omega)).trans (dif_pos e)
  have huN : (u N).1 = u₀ := congrArg Subtype.val (huN' N rfl)
  -- below `N` the equations are solved downwards
  suffices ∀ M ≤ N, ∃ x : ∀ s, X.T s i,
      (∀ s, M ≤ s → x s - X.r s i (x (s + 1)) = y s) ∧ x N = y N + u₀ by
    obtain ⟨x, hx, hxN⟩ := this 0 N.zero_le
    exact ⟨x, fun s => hx s s.zero_le, hxN⟩
  intro M hM
  induction hM using Nat.decreasingInduction with
  | self =>
    refine ⟨fun s => y s + (u s).1, fun s hs => ?_, congrArg (y N + ·) huN⟩
    rw [map_add, hu s hs, add_sub_cancel]
    exact add_sub_cancel_right _ _
  | of_succ M hM ih =>
    obtain ⟨x, hx, hxN⟩ := ih
    refine ⟨Function.update x M (y M + X.r M i (x (M + 1))), fun s hs => ?_, ?_⟩
    · rw [Function.update_of_ne (show s + 1 ≠ M by omega)]
      obtain rfl | hs := hs.eq_or_lt
      · rw [Function.update_self, add_sub_cancel_right]
      · rw [Function.update_of_ne hs.ne', hx s hs]
    · rw [Function.update_of_ne (show N ≠ M by omega), hxN]

omit h

/-- The groups of the limit, with the Milnor sequence. -/
structure Limit (X : TotalisationTower.{u}) where
  /-- The groups. -/
  G : ℤ → AddCommGrpCat.{u}
  /-- The projections. -/
  π : ∀ s i, G i →+ X.T s i
  /-- The projections are compatible. -/
  r_π : ∀ s i g, X.r s i (π (s + 1) i g) = π s i g
  /-- Compatible families come from the limit. -/
  exists_eq : ∀ i (x : ∀ s, X.T s i), (∀ s, X.r s i (x (s + 1)) = x s) → ∃ g, ∀ s, π s i g = x s
  /-- Without derived limit in the degree before, the projections detect the zero element. -/
  eq_zero : ∀ i, (∀ y : ∀ s, X.T s i, ∃ x : ∀ s, X.T s i, ∀ s, x s - X.r s i (x (s + 1)) = y s) →
    ∀ g : G (i + 1), (∀ s, π s (i + 1) g = 0) → g = 0

variable (L : Limit X)
include h

/-- The limit embeds in stage `N`. -/
theorem Limit.injective_π (i : ℤ) : Function.Injective (L.π N i) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine L.eq_zero j (fun y => ?_) g fun s => ?_
  · obtain ⟨x, hx, -⟩ := exists_sub_r_eq h j y (zero_mem _)
    exact ⟨x, hx⟩
  · rcases le_total N s with hs | hs
    · induction s, hs using Nat.le_induction with
      | base => exact hg
      | succ s hs ih =>
        rw [← L.r_π (s + 1)]
        exact h.r_eq_zero hs (by rw [L.r_π, L.r_π, ih])
    · induction hs using Nat.decreasingInduction with
      | self => exact hg
      | of_succ s _ ih => rw [← L.r_π, ih, map_zero]

/-- The limit is the image of stage `N + 1` in stage `N`. -/
theorem Limit.range_π_eq (i : ℤ) : (L.π N i).range = (X.r N i).range := by
  refine le_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, L.r_π N i g⟩
  · obtain ⟨x, hx, hxN⟩ := exists_sub_r_eq h i 0 hu
    obtain ⟨g, hg⟩ := L.exists_eq i x fun s => (sub_eq_zero.1 (hx s)).symm
    exact ⟨g, by rw [hg, hxN, Pi.zero_apply, zero_add]⟩

omit h

end TotalisationTower

end DerivedGeometry.SupportConditions
