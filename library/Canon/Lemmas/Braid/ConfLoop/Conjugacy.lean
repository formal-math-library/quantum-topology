import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Mathlib.Data.Prod.Lex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The holonomy of a loop of configurations

A path of configurations of `m + 1` points of the half-plane has a holonomy, a braid on `m + 1`
strands; along a path that reads a word it is the braid of the word. If a loop of configurations
is deformed, its holonomy stays in its conjugacy class (`Braid.Holonomy.isConj_of_family`, in
`Canon/Lemmas/Braid/ConfLoop/HolonomyPerm.lean`, where the permutation of the conjugating braid
is found as well). This is the direction of Artin's description of braids by motions of points
that does not follow from the relations of the braid group: the conjugacy class of the braid is
an invariant of the homotopy class of the loop.

The proof does not analyse how the word changes during the homotopy.

* A configuration of `m + 1` points is given by the radii `r` and the heights `z` of its points.
  Two configurations have the same pattern (`Braid.SamePattern`) if any two points are in the
  same strict radial order in both, or in the same strict vertical order in both. The points of
  a configuration are numbered by slots, from the outermost to the innermost, points at the same
  distance from the axis from the lowest to the highest (`Braid.slotPerm`). The braid between
  two configurations with the same pattern (`Braid.transport`) is a quotient of two sorting
  braids: the points exchange their slots, and of two points that exchange their radial order
  the higher one passes in the way prescribed by the heights.
* For three configurations with pairwise the same pattern these braids compose
  (`Braid.transport_mul_transport`); the braid between two configurations with the same slots is
  trivial, and the braid of a crossing is a generator or its inverse
  (`Braid.transport_of_cross`).
* A path of configurations has a holonomy (`Braid.Holonomy`): it is cut into pieces on which all
  configurations have the same pattern, and the holonomy is the product of the braids between the
  ends of the pieces. It does not depend on the pieces (`Braid.Holonomy.unique`), and along a
  path that reads a word it is the braid of the word (`Braid.ReadsOn.holonomy`).
* The square of a homotopy is cut into small squares on which all configurations have the same
  pattern (`Braid.exists_pos_samePattern`); the composition rule on each small square then shows
  that the holonomies of neighbouring rows are conjugate by the braid between their first
  configurations (`Braid.Holonomy.slotConj_of_family`).
-/

namespace Braid

open Garside.Perm

open scoped ContDiff

variable {m : ℕ}

/-! ### The braid between two configurations with the same pattern -/
/-- Two configurations have the same pattern if any two distinct points are in the same strict
radial order in both configurations, or in the same strict vertical order in both. -/
def SamePattern (r z r' z' : Fin (m + 1) → ℝ) : Prop :=
  ∀ a b, a ≠ b → 0 < (r a - r b) * (r' a - r' b) ∨ 0 < (z a - z b) * (z' a - z' b)

theorem SamePattern.symm {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r' z') :
    SamePattern r' z' r z := by
  intro a b hab
  rcases h a b hab with h1 | h1
  · exact Or.inl (by rwa [mul_comm])
  · exact Or.inr (by rwa [mul_comm])

/-- The key by which the points of a configuration are put into slots: decreasing radius first,
then increasing height. -/
def radialKey (r z : Fin (m + 1) → ℝ) (a : Fin (m + 1)) : ℝᵒᵈ ×ₗ ℝ :=
  toLex (OrderDual.toDual (r a), z a)

theorem radialKey_lt_iff {r z : Fin (m + 1) → ℝ} {a b : Fin (m + 1)} :
    radialKey r z a < radialKey r z b ↔ r b < r a ∨ r a = r b ∧ z a < z b := by
  unfold radialKey
  rw [Prod.Lex.toLex_lt_toLex]
  simp

/-- In a configuration of distinct points, distinct points have distinct keys. -/
theorem radialKey_injective {r z : Fin (m + 1) → ℝ} (h : SamePattern r z r z) :
    Function.Injective (radialKey r z) := by
  intro a b hab
  by_contra hne
  have h1 : r a = r b := by
    have := congrArg (fun p => OrderDual.ofDual (ofLex p).1) hab
    simpa [radialKey] using this
  have h2 : z a = z b := by
    have := congrArg (fun p => (ofLex p).2) hab
    simpa [radialKey] using this
  rcases h a b hne with h3 | h3
  · rw [h1] at h3
    simp at h3
  · rw [h2] at h3
    simp at h3

/-- The slots of a configuration: `slotPerm r z j` is the point in the slot `j`, where the slots
number the points from the outermost to the innermost, and points at the same distance from the
axis from the lowest to the highest. -/
noncomputable def slotPerm (r z : Fin (m + 1) → ℝ) : Equiv.Perm (Fin (m + 1)) :=
  Tuple.sort (radialKey r z)

/-- In a configuration of distinct points the point `a` is in an earlier slot than the point `b`
if and only if it is farther from the axis, or at the same distance and lower. -/
theorem slotPerm_inv_lt_iff {r z : Fin (m + 1) → ℝ} (h : SamePattern r z r z)
    {a b : Fin (m + 1)} :
    (slotPerm r z)⁻¹ a < (slotPerm r z)⁻¹ b ↔ r b < r a ∨ r a = r b ∧ z a < z b := by
  rw [← radialKey_lt_iff]
  refine ⟨fun hlt => ?_, fun hlt => sort_symm_lt_of_lt _ hlt⟩
  rcases lt_trichotomy (radialKey r z a) (radialKey r z b) with h1 | h1 | h1
  · exact h1
  · rw [radialKey_injective h h1] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd (sort_symm_lt_of_lt (radialKey r z) h1) (not_lt.2 hlt.le)

/-- If the radii of a configuration are in the strict order given by the slots `e`, these are
the slots of the configuration. -/
theorem slotPerm_eq_of_idle {r z : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (h : ∀ a b, e a < e b → r b < r a) : slotPerm r z = e.symm := by
  symm
  refine Tuple.eq_sort_iff.2 ⟨fun j k hjk => ?_, fun j k hjk hkey => ?_⟩
  · rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · refine (radialKey_lt_iff.2 (Or.inl (h _ _ ?_))).le
      simpa using hlt
  · have h1 : r (e.symm k) < r (e.symm j) := h _ _ (by simpa using hjk)
    have h2 : r (e.symm j) = r (e.symm k) := by
      have := congrArg (fun p => OrderDual.ofDual (ofLex p).1) hkey
      simpa [radialKey] using this
    rw [h2] at h1
    exact absurd h1 (lt_irrefl _)

/-- Renumbering the points of a configuration of distinct points renumbers its slots. -/
theorem slotPerm_relabel {r z : Fin (m + 1) → ℝ} (h : SamePattern r z r z)
    (π : Equiv.Perm (Fin (m + 1))) :
    slotPerm (r ∘ π) (z ∘ π) = π⁻¹ * slotPerm r z := by
  symm
  refine Tuple.eq_sort_iff.2 ⟨fun j k hjk => ?_, fun j k hjk hkey => ?_⟩
  · have h1 := Tuple.monotone_sort (radialKey r z) hjk
    simpa [radialKey, slotPerm] using h1
  · have h1 : radialKey r z (slotPerm r z j) = radialKey r z (slotPerm r z k) := by
      simpa [radialKey] using hkey
    have h2 := (slotPerm r z).injective (radialKey_injective h h1)
    exact absurd h2 hjk.ne

/-- The braid between two configurations with the same pattern: the quotient of the sorting braid
of the heights of the first configuration, taken in the slots of the first configuration, by the
sorting braid of the same heights taken in the slots of the second configuration. -/
noncomputable def transport (r z r' z' : Fin (m + 1) → ℝ) : BraidGroup (m + 1) :=
  sortBraid (z ∘ slotPerm r z) * (sortBraid (z ∘ slotPerm r' z'))⁻¹

/-- The braid between a configuration and itself is trivial. -/
@[simp]
theorem transport_self (r z : Fin (m + 1) → ℝ) : transport r z r z = 1 :=
  mul_inv_cancel _

/-- The braid between two configurations with the same slots is trivial. -/
theorem transport_eq_one_of_slotPerm_eq {r z r' z' : Fin (m + 1) → ℝ}
    (h : slotPerm r z = slotPerm r' z') : transport r z r' z' = 1 := by
  rw [transport, h, mul_inv_cancel]

/-- Renumbering the points of two configurations does not change the braid between them. -/
theorem transport_relabel {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r z)
    (h' : SamePattern r' z' r' z') (π : Equiv.Perm (Fin (m + 1))) :
    transport (r ∘ π) (z ∘ π) (r' ∘ π) (z' ∘ π) = transport r z r' z' := by
  have key : ∀ s : Equiv.Perm (Fin (m + 1)), (z ∘ π) ∘ ⇑(π⁻¹ * s) = z ∘ s := by
    intro s
    funext k
    simp
  rw [transport, transport, slotPerm_relabel h, slotPerm_relabel h', key, key]

/-- If two points are in a different order of slots in two configurations with the same pattern,
their heights are in the same strict order in both. -/
theorem SamePattern.height_of_inverted {r z r' z' : Fin (m + 1) → ℝ}
    (h : SamePattern r z r' z') (hp : SamePattern r z r z) (hp' : SamePattern r' z' r' z')
    {a b : Fin (m + 1)} (hab : (slotPerm r z)⁻¹ a < (slotPerm r z)⁻¹ b)
    (hba : (slotPerm r' z')⁻¹ b < (slotPerm r' z')⁻¹ a) :
    0 < (z a - z b) * (z' a - z' b) := by
  have hne : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hab
  rw [slotPerm_inv_lt_iff hp] at hab
  rw [slotPerm_inv_lt_iff hp'] at hba
  rcases h a b hne with h1 | h1
  · exfalso
    rcases hab with h2 | ⟨h2, -⟩
    · rcases hba with h3 | ⟨h3, -⟩
      · nlinarith
      · rw [h3] at h1
        simp at h1
    · rw [h2] at h1
      simp at h1
  · exact h1

/-- **The braids between configurations compose.** For three configurations that have pairwise
the same pattern, the braid from the first to the second followed by the braid from the second to
the third is the braid from the first to the third. -/
theorem transport_mul_transport {r z r' z' r'' z'' : Fin (m + 1) → ℝ}
    (h₁₂ : SamePattern r z r' z') (h₂₃ : SamePattern r' z' r'' z'')
    (h₁₃ : SamePattern r z r'' z'') :
    transport r z r' z' * transport r' z' r'' z'' = transport r z r'' z'' := by
  have hp : SamePattern r z r z := fun a b hab => by
    rcases h₁₂ a b hab with h | h
    · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
    · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
  have hp' : SamePattern r' z' r' z' := fun a b hab => by
    rcases h₁₂ a b hab with h | h
    · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
    · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
  have hp'' : SamePattern r'' z'' r'' z'' := fun a b hab => by
    rcases h₂₃ a b hab with h | h
    · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
    · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
  set s := slotPerm r z with hs
  set s' := slotPerm r' z' with hs'
  set s'' := slotPerm r'' z'' with hs''
  have hcomp : ∀ ζ : Fin (m + 1) → ℝ, (ζ ∘ s') ∘ ⇑(s''⁻¹ * s')⁻¹ = ζ ∘ s'' := by
    intro ζ
    funext k
    simp
  have key := sortBraid_mul_inv_congr (z' ∘ s') (z ∘ s') (s''⁻¹ * s') (fun j k hjk hv => by
    have hab : s'⁻¹ (s' j) < s'⁻¹ (s' k) := by simpa using hjk
    have hba : s''⁻¹ (s' k) < s''⁻¹ (s' j) := by simpa using hv
    have hne : s' j ≠ s' k := fun h0 => hjk.ne (s'.injective h0)
    -- the heights of the two points are in the same order in the second and third configuration
    have h1 := h₂₃.height_of_inverted hp' hp'' hab hba
    -- and in the first and second
    have h2 : 0 < (z (s' j) - z (s' k)) * (z' (s' j) - z' (s' k)) := by
      rcases h₁₂ _ _ hne with h3 | h3
      · rcases h₁₃ _ _ hne with h4 | h4
        · exfalso
          rw [slotPerm_inv_lt_iff hp'] at hab
          rw [slotPerm_inv_lt_iff hp''] at hba
          rcases hab with h5 | ⟨h5, -⟩
          · rcases hba with h6 | ⟨h6, -⟩
            · have h7 : 0 < r (s' j) - r (s' k) := by nlinarith
              nlinarith
            · rw [h6] at h4
              simp at h4
          · rw [h5] at h3
            simp at h3
        · by_contra hcon
          have h5 : (z (s' j) - z (s' k)) * (z' (s' j) - z' (s' k)) ≤ 0 := not_lt.1 hcon
          nlinarith [mul_pos h1 h4, mul_nonneg (sq_nonneg (z'' (s' j) - z'' (s' k)))
            (sq_nonneg (z (s' j) - z (s' k)))]
      · exact h3
    simp only [Function.comp_apply]
    rcases lt_trichotomy (z' (s' j)) (z' (s' k)) with h3 | h3 | h3
    · left
      refine ⟨h3, ?_⟩
      nlinarith
    · rw [h3] at h2
      simp at h2
    · right
      refine ⟨h3, ?_⟩
      nlinarith)
  rw [hcomp, hcomp] at key
  unfold transport
  rw [← hs, ← hs', ← hs'', key]
  group

/-- The braid between two configurations whose radii are in the strict order given by the same
slots is trivial. -/
theorem transport_eq_one_of_idle {r z r' z' : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (h : ∀ a b, e a < e b → r b < r a) (h' : ∀ a b, e a < e b → r' b < r' a) :
    transport r z r' z' = 1 :=
  transport_eq_one_of_slotPerm_eq ((slotPerm_eq_of_idle h).trans (slotPerm_eq_of_idle h').symm)

/-- The transposition of two neighbouring slots is the adjacent transposition. -/
theorem slotSwap_eq_garsideAdjSwap (i : Fin m) : slotSwap (N := m + 1) i = adjSwap i :=
  rfl

/-- **The braid of a crossing.** Let the radii of a first configuration be in the strict order
given by the slots `e`, and those of a second configuration in the order given by these slots
with the slots `i` and `i + 1` exchanged. The braid between the two configurations is the
generator `σ i` if in the first configuration the point in the slot `i` is lower than the point in
the slot `i + 1`, and the inverse of `σ i` if it is higher. -/
theorem transport_of_cross {r z r' z' : Fin (m + 1) → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    (i : Fin m) (h : ∀ a b, e a < e b → r b < r a)
    (h' : ∀ a b, (e.trans (slotSwap (N := m + 1) i)) a < (e.trans (slotSwap (N := m + 1) i)) b →
      r' b < r' a) :
    (z (e.symm i.castSucc) < z (e.symm i.succ) →
        transport r z r' z' = BraidGroup.σ (n := m + 1) i) ∧
      (z (e.symm i.succ) < z (e.symm i.castSucc) →
        transport r z r' z' = (BraidGroup.σ (n := m + 1) i)⁻¹) := by
  have h1 : slotPerm r z = e.symm := slotPerm_eq_of_idle h
  have h2 : slotPerm r' z' = (e.trans (slotSwap (N := m + 1) i)).symm := slotPerm_eq_of_idle h'
  have h3 : z ∘ ⇑(e.trans (slotSwap (N := m + 1) i)).symm = (z ∘ ⇑e.symm) ∘ ⇑(adjSwap i) := by
    funext k
    have h4 : (adjSwap i).symm = adjSwap i := adjSwap_inv i
    simp [slotSwap_eq_garsideAdjSwap, h4]
  unfold transport
  rw [h1, h2, h3]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [sortBraid_eq_σ_mul (z ∘ ⇑e.symm) i hz, mul_inv_cancel_right]
  · rw [sortBraid_eq_σ_inv_mul (z ∘ ⇑e.symm) i hz, mul_inv_cancel_right]

/-! ### Paths of configurations with a constant pattern -/

/-- Over the angles from `α` to `β` all the configurations of the path `r`, `z` have pairwise the
same pattern. -/
def PatternOn (r z : Fin (m + 1) → ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ θ ∈ Set.Icc α β, ∀ θ' ∈ Set.Icc α β,
    SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r a θ') (fun a => z a θ')

theorem PatternOn.mono {r z : Fin (m + 1) → ℝ → ℝ} {α β α' β' : ℝ} (h : PatternOn r z α β)
    (hα : α ≤ α') (hβ : β' ≤ β) : PatternOn r z α' β' :=
  fun θ hθ θ' hθ' => h θ ⟨hα.trans hθ.1, hθ.2.trans hβ⟩ θ' ⟨hα.trans hθ'.1, hθ'.2.trans hβ⟩

/-- The braid between the configurations of a path at two angles. -/
noncomputable def transportAt (r z : Fin (m + 1) → ℝ → ℝ) (θ θ' : ℝ) : BraidGroup (m + 1) :=
  transport (fun a => r a θ) (fun a => z a θ) (fun a => r a θ') (fun a => z a θ')

/-- On a path with a constant pattern the braids between its configurations compose. -/
theorem PatternOn.transportAt_mul {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} (h : PatternOn r z α β)
    {θ₁ θ₂ θ₃ : ℝ} (h₁ : θ₁ ∈ Set.Icc α β) (h₂ : θ₂ ∈ Set.Icc α β) (h₃ : θ₃ ∈ Set.Icc α β) :
    transportAt r z θ₁ θ₂ * transportAt r z θ₂ θ₃ = transportAt r z θ₁ θ₃ :=
  transport_mul_transport (h θ₁ h₁ θ₂ h₂) (h θ₂ h₂ θ₃ h₃) (h θ₁ h₁ θ₃ h₃)

/-- An interval on which every strand stays in its slot has a constant pattern. -/
theorem IdleOn.patternOn {r : Fin (m + 1) → ℝ → ℝ} (z : Fin (m + 1) → ℝ → ℝ)
    {e : Fin (m + 1) ≃ Fin (m + 1)} {α β : ℝ} (h : IdleOn r e α β) : PatternOn r z α β :=
  fun θ hθ θ' hθ' _ _ hab =>
    orderPattern_of_idle (r := r) (z := z) (r' := r) (z' := z) (h θ hθ) (h θ' hθ') hab

/-- The interval of a crossing has a constant pattern. -/
theorem CrossOn.patternOn {r z : Fin (m + 1) → ℝ → ℝ} {e : Fin (m + 1) ≃ Fin (m + 1)}
    {l : Fin (m + 1 - 1) × Bool} {α β : ℝ} (h : CrossOn r z e l α β) : PatternOn r z α β :=
  fun _ hθ _ hθ' _ _ hab => orderPattern_of_cross h h hθ hθ' hab

/-! ### The holonomy of a path of configurations -/

/-- `Holonomy r z α β g` says that the braid `g` is the holonomy of the path of configurations
`r`, `z` over the angles from `α` to `β`: the interval can be cut into finitely many pieces with
a constant pattern, and `g` is the product of the braids between the configurations at the two
ends of the pieces. -/
inductive Holonomy (r z : Fin (m + 1) → ℝ → ℝ) : ℝ → ℝ → BraidGroup (m + 1) → Prop
  | piece {α β : ℝ} (hαβ : α ≤ β) (h : PatternOn r z α β) : Holonomy r z α β (transportAt r z α β)
  | trans {α β γ : ℝ} {g g' : BraidGroup (m + 1)} (h : Holonomy r z α β g)
      (h' : Holonomy r z β γ g') : Holonomy r z α γ (g * g')

namespace Holonomy

variable {r z : Fin (m + 1) → ℝ → ℝ}

theorem le {α β : ℝ} {g : BraidGroup (m + 1)} (h : Holonomy r z α β g) : α ≤ β := by
  induction h with
  | piece hαβ _ => exact hαβ
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A path with a holonomy can be cut at any angle, and the holonomy is the product of the
holonomies of the two parts. -/
theorem split {α β : ℝ} {g : BraidGroup (m + 1)} (h : Holonomy r z α β g) {γ : ℝ}
    (hγ : γ ∈ Set.Icc α β) :
    ∃ g₁ g₂, Holonomy r z α γ g₁ ∧ Holonomy r z γ β g₂ ∧ g = g₁ * g₂ := by
  induction h with
  | @piece α β hαβ hp =>
    exact ⟨_, _, piece hγ.1 (hp.mono le_rfl hγ.2), piece hγ.2 (hp.mono hγ.1 le_rfl),
      (hp.transportAt_mul ⟨le_rfl, hαβ⟩ hγ ⟨hαβ, le_rfl⟩).symm⟩
  | @trans α β δ g g' h h' ih ih' =>
    rcases le_total γ β with hle | hle
    · obtain ⟨g₁, g₂, h1, h2, rfl⟩ := ih ⟨hγ.1, hle⟩
      exact ⟨g₁, g₂ * g', h1, Holonomy.trans h2 h', mul_assoc _ _ _⟩
    · obtain ⟨g₁, g₂, h1, h2, rfl⟩ := ih' ⟨hle, hγ.2⟩
      exact ⟨g * g₁, g₂, Holonomy.trans h h1, h2, (mul_assoc _ _ _).symm⟩

/-- The holonomy of a path with a constant pattern is the braid between its two ends. -/
theorem eq_transportAt {α β : ℝ} {g : BraidGroup (m + 1)} (h : Holonomy r z α β g)
    (hp : PatternOn r z α β) : g = transportAt r z α β := by
  induction h with
  | piece _ _ => rfl
  | @trans α β γ g g' h h' ih ih' =>
    rw [ih (hp.mono le_rfl h'.le), ih' (hp.mono h.le le_rfl)]
    exact hp.transportAt_mul ⟨le_rfl, h.le.trans h'.le⟩ ⟨h.le, h'.le⟩ ⟨h.le.trans h'.le, le_rfl⟩

/-- **The holonomy of a path does not depend on the way the path is cut into pieces.** -/
theorem unique {α β : ℝ} {g g' : BraidGroup (m + 1)} (h : Holonomy r z α β g)
    (h' : Holonomy r z α β g') : g = g' := by
  induction h generalizing g' with
  | piece _ hp => exact (h'.eq_transportAt hp).symm
  | @trans α β γ g₁ g₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨g₁', g₂', h1, h2, rfl⟩ := h'.split ⟨h₁.le, h₂.le⟩
    rw [ih₁ h1, ih₂ h2]

end Holonomy

/-- **The holonomy of a path that reads a word is the braid of the word.** -/
theorem ReadsOn.holonomy {r z : Fin (m + 1) → ℝ → ℝ} :
    ∀ {w : List (Fin (m + 1 - 1) × Bool)} {e : Fin (m + 1) ≃ Fin (m + 1)} {α β : ℝ},
      ReadsOn r z w e α β → Holonomy r z α β (BraidGroup.mk (m + 1) (FreeGroup.mk w))
  | [], e, α, β, h => by
    have h1 := Holonomy.piece h.1.le (IdleOn.patternOn z h.2)
    have h2 : transportAt r z α β = 1 :=
      transport_eq_one_of_idle (e := e) (h.2 α ⟨le_rfl, h.1.le⟩) (h.2 β ⟨h.1.le, le_rfl⟩)
    rw [h2] at h1
    have h3 : BraidGroup.mk (m + 1) (FreeGroup.mk ([] : List (Fin (m + 1 - 1) × Bool))) = 1 :=
      map_one _
    rw [h3]
    exact h1
  | l :: w, e, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ => by
    have hrec := ReadsOn.holonomy h6
    have hidle : Holonomy r z α t 1 := by
      have h7 := Holonomy.piece h1.le (IdleOn.patternOn z h4)
      have h8 : transportAt r z α t = 1 :=
        transport_eq_one_of_idle (e := e) (h4 α ⟨le_rfl, h1.le⟩) (h4 t ⟨h1.le, le_rfl⟩)
      rwa [h8] at h7
    have hcross : Holonomy r z t s
        (cond l.2 (BraidGroup.σ (n := m + 1) l.1) (BraidGroup.σ (n := m + 1) l.1)⁻¹) := by
      have h7 := Holonomy.piece h2.le h5.patternOn
      have hval := transport_of_cross (r := fun a => r a t) (z := fun a => z a t)
        (r' := fun a => r a s) (z' := fun a => z a s) (e := e) l.1 (h4 t ⟨h1.le, le_rfl⟩)
        h6.idle_start
      have hz := (h5 t ⟨le_rfl, h2.le⟩).2 (e.symm (Fin.castSucc (n := m) l.1))
        (e.symm (Fin.succ (n := m) l.1)) (by simp) (by simp)
      cases hl : l.2
      · simp only [hl, Bool.false_eq_true, if_false] at hz
        have h8 : transportAt r z t s = (BraidGroup.σ (n := m + 1) l.1)⁻¹ := hval.2 hz
        rw [h8] at h7
        exact h7
      · simp only [hl, if_true] at hz
        have h8 : transportAt r z t s = BraidGroup.σ (n := m + 1) l.1 := hval.1 hz
        rw [h8] at h7
        exact h7
    have h9 := (hidle.trans hcross).trans hrec
    have h10 : BraidGroup.mk (m + 1) (FreeGroup.mk (l :: w)) =
        1 * cond l.2 (BraidGroup.σ (n := m + 1) l.1) (BraidGroup.σ (n := m + 1) l.1)⁻¹ *
          BraidGroup.mk (m + 1) (FreeGroup.mk w) := by
      rw [BraidGroup.mk_eq_lift, FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons,
        List.prod_cons, one_mul]
    rw [h10]
    exact h9

/-! ### Small squares of a homotopy -/

/-- For a continuous family of configurations of distinct points, parametrised by a rectangle,
configurations at nearby parameters have the same pattern. -/
theorem exists_pos_samePattern {R Z : ℝ → Fin (m + 1) → ℝ → ℝ}
    (hR : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b, a ≠ b →
      R u a θ ≠ R u b θ ∨ Z u a θ ≠ Z u b θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ u' ∈ Set.Icc (0 : ℝ) 1,
      ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ θ' ∈ Set.Icc 0 (2 * Real.pi), |u - u'| < δ →
        |θ - θ'| < δ →
        SamePattern (fun a => R u a θ) (fun a => Z u a θ) (fun a => R u' a θ')
          (fun a => Z u' a θ') := by
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have pair : ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 ≠ p.2}, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
        0 < (R x.1 p.1.1 x.2 - R x.1 p.1.2 x.2) * (R y.1 p.1.1 y.2 - R y.1 p.1.2 y.2) ∨
        0 < (Z x.1 p.1.1 x.2 - Z x.1 p.1.2 x.2) * (Z y.1 p.1.1 y.2 - Z y.1 p.1.2 y.2) := by
    rintro ⟨⟨a, b⟩, hab⟩
    simp only at hab ⊢
    have hfc : Continuous fun x : ℝ × ℝ => R x.1 a x.2 - R x.1 b x.2 := (hR a).sub (hR b)
    have hgc : Continuous fun x : ℝ × ℝ => Z x.1 a x.2 - Z x.1 b x.2 := (hZ a).sub (hZ b)
    let c : Bool × Bool → Set (ℝ × ℝ) := fun i =>
      {x | cond i.1 (cond i.2 (0 < Z x.1 a x.2 - Z x.1 b x.2) (Z x.1 a x.2 - Z x.1 b x.2 < 0))
        (cond i.2 (0 < R x.1 a x.2 - R x.1 b x.2) (R x.1 a x.2 - R x.1 b x.2 < 0))}
    have hc₁ : ∀ i, IsOpen (c i) := by
      rintro ⟨_ | _, _ | _⟩
      · exact isOpen_lt hfc continuous_const
      · exact isOpen_lt continuous_const hfc
      · exact isOpen_lt hgc continuous_const
      · exact isOpen_lt continuous_const hgc
    have hc₂ : K ⊆ ⋃ i, c i := by
      rintro ⟨u, θ⟩ hx
      rcases hinj u hx.1 θ hx.2 a b hab with h | h
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact Set.mem_iUnion.2 ⟨(false, false), show R u a θ - R u b θ < 0 by linarith⟩
        · exact Set.mem_iUnion.2 ⟨(false, true), show 0 < R u a θ - R u b θ by linarith⟩
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact Set.mem_iUnion.2 ⟨(true, false), show Z u a θ - Z u b θ < 0 by linarith⟩
        · exact Set.mem_iUnion.2 ⟨(true, true), show 0 < Z u a θ - Z u b θ by linarith⟩
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hKc hc₁ hc₂
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨i, hi⟩ := hball x hx
    have hxi : x ∈ c i := hi (Metric.mem_ball_self hδ)
    have hyi : y ∈ c i := hi (by rwa [Metric.mem_ball, dist_comm])
    rcases i with ⟨_ | _, _ | _⟩
    · exact Or.inl (mul_pos_of_neg_of_neg hxi hyi)
    · exact Or.inl (mul_pos hxi hyi)
    · exact Or.inr (mul_pos_of_neg_of_neg hxi hyi)
    · exact Or.inr (mul_pos hxi hyi)
  choose δp hδp hp using pair
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_of_finite δp hδp
  refine ⟨δ, hδ, fun u hu u' hu' θ hθ θ' hθ' h1 h2 a b hab => ?_⟩
  exact hp ⟨(a, b), hab⟩ (u, θ) ⟨hu, hθ⟩ (u', θ') ⟨hu', hθ'⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact lt_of_lt_of_le (max_lt h1 h2) (hle _))

end Braid
