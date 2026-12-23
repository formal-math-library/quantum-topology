import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Abel

/-!
# Descent of cocycles for two pieces

Let sections over the elements of a lattice be given, with restrictions, and let them glue on two
pieces `U i₀` and `U i₁`. Then a cocycle on a family is determined by its value on `U i₀ ⊓ U i₁`,
up to coboundaries.

## Main results

* `ComplementaryLemmas.DeRham.existsUnique_of_cocycle`: a cocycle is a coboundary if it is one on the two
  pieces.
* `ComplementaryLemmas.DeRham.exists_cocycle`: the values of cocycles on `U i₀ ⊓ U i₁`.
-/

namespace ComplementaryLemmas.DeRham

variable {L : Type*} [Lattice L] {F : L → Type*} [∀ V, AddCommGroup (F V)]
  {ρ : ∀ {U V : L}, V ≤ U → F U →+ F V} {P : L → Prop} {ι : Type*} {U : ι → L} {i₀ i₁ : ι}

variable
  (hρ : ∀ {U V W : L} (h : V ≤ U) (h' : W ≤ V) (s : F U), ρ h' (ρ h s) = ρ (h'.trans h) s)
  (hρ' : ∀ {U : L} (s : F U), ρ le_rfl s = s)
  (hglue : ∀ V, P V → ∀ {s₀ : F (V ⊓ U i₀)} {s₁ : F (V ⊓ U i₁)},
    ρ (inf_le_left : V ⊓ U i₀ ⊓ (V ⊓ U i₁) ≤ V ⊓ U i₀) s₀ = ρ inf_le_right s₁ →
      ∃! s : F V, ρ inf_le_left s = s₀ ∧ ρ inf_le_left s = s₁)
  (hP : ∀ i, P (U i)) (hP' : ∀ i j, P (U i ⊓ U j))

include hρ hρ' hglue hP hP'

/-- **Descent for two pieces.** Let sections glue on the pieces `U i₀` and `U i₁`. Then a cocycle on
a family is the coboundary of a unique family of sections with given values on the pieces. -/
theorem existsUnique_of_cocycle {c : ∀ i j, F (U i ⊓ U j)}
    (hc : ∀ i j k, ρ (inf_le_inf_right _ inf_le_right) (c j k) -
      ρ (inf_le_inf_right _ inf_le_left) (c i k) + ρ inf_le_left (c i j) =
        (0 : F (U i ⊓ U j ⊓ U k)))
    {s₀ : F (U i₀)} {s₁ : F (U i₁)} (h : ρ inf_le_right s₁ - ρ inf_le_left s₀ = c i₀ i₁) :
    ∃! s : ∀ i, F (U i), (∀ i j, ρ inf_le_right (s j) - ρ inf_le_left (s i) = c i j) ∧
      s i₀ = s₀ ∧ s i₁ = s₁ := by
  have hc' (i j k) (V : L) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) :
      ρ (le_inf hi hk) (c i k) = ρ (le_inf hi hj) (c i j) + ρ (le_inf hj hk) (c j k) := by
    have := congrArg (ρ (le_inf (le_inf hi hj) hk)) (hc i j k)
    simp only [map_add, map_sub, map_zero, hρ] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have hsep (V) (hV : P V) {s s' : F V}
      (h₀ : ρ (inf_le_left : V ⊓ U i₀ ≤ V) s = ρ inf_le_left s')
      (h₁ : ρ (inf_le_left : V ⊓ U i₁ ≤ V) s = ρ inf_le_left s') : s = s' :=
    (hglue V hV (by rw [hρ, hρ])).unique ⟨h₀, h₁⟩ ⟨rfl, rfl⟩
  have hex (k) : ∃! s : F (U k),
      ρ inf_le_left s = ρ inf_le_right s₀ + ρ (inf_comm _ _).le (c i₀ k) ∧
      ρ inf_le_left s = ρ inf_le_right s₁ + ρ (inf_comm _ _).le (c i₁ k) := by
    refine hglue _ (hP k) ?_
    have h' := congrArg (ρ (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right) : U k ⊓ U i₀ ⊓ (U k ⊓ U i₁) ≤ U i₀ ⊓ U i₁)) h
    simp only [map_add, map_sub, hρ] at h' ⊢
    rw [hc' i₀ i₁ k _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
      (inf_le_left.trans inf_le_left), ← h']
    abel
  have hself (i) (V : L) (hi : V ≤ U i) : ρ (le_inf hi hi) (c i i) = 0 := by
    have := hc' i i i V hi hi hi
    rwa [left_eq_add] at this
  choose s hs hs' using hex
  dsimp only at hs hs'
  have hr₀ (k V) (h : V ≤ U k) (h₀ : V ≤ U i₀) :
      ρ h (s k) = ρ h₀ s₀ + ρ (le_inf h₀ h) (c i₀ k) := by
    have := congrArg (ρ (le_inf h h₀)) (hs k).1
    rwa [map_add, hρ, hρ, hρ] at this
  have hr₁ (k V) (h : V ≤ U k) (h₁ : V ≤ U i₁) :
      ρ h (s k) = ρ h₁ s₁ + ρ (le_inf h₁ h) (c i₁ k) := by
    have := congrArg (ρ (le_inf h h₁)) (hs k).2
    rwa [map_add, hρ, hρ, hρ] at this
  refine ⟨s, ⟨fun i j => hsep _ (hP' i j) ?_ ?_, ?_, ?_⟩, fun s' ⟨h', h₀, h₁⟩ => funext fun k =>
    hs' k _ ⟨?_, ?_⟩⟩
  · rw [map_sub, hρ, hρ, hr₀ _ _ _ inf_le_right, hr₀ _ _ _ inf_le_right,
      hc' i₀ i j _ inf_le_right (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]
    abel
  · rw [map_sub, hρ, hρ, hr₁ _ _ _ inf_le_right, hr₁ _ _ _ inf_le_right,
      hc' i₁ i j _ inf_le_right (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]
    abel
  · have := hr₀ i₀ _ le_rfl le_rfl
    rwa [hρ', hρ', hself _ _ le_rfl, add_zero] at this
  · have := hr₁ i₁ _ le_rfl le_rfl
    rwa [hρ', hρ', hself _ _ le_rfl, add_zero] at this
  · rw [← h₀, ← h' i₀ k, map_sub, hρ, hρ, add_sub_cancel]
  · rw [← h₁, ← h' i₁ k, map_sub, hρ, hρ, add_sub_cancel]

/-- Let sections glue on the pieces `U i₀` and `U i₁`, and let every section on the common part of
the pieces be a difference of sections on them. Then every section on `U i₀ ⊓ U i₁` is, up to such
differences, the value of a cocycle. -/
theorem exists_cocycle
    (hsurj : ∀ V, P V → ∀ b : F (V ⊓ U i₀ ⊓ (V ⊓ U i₁)),
      ∃ (s₀ : F (V ⊓ U i₀)) (s₁ : F (V ⊓ U i₁)), ρ inf_le_right s₁ - ρ inf_le_left s₀ = b)
    (hP'' : ∀ i j k, P (U i ⊓ U j ⊓ U k)) (b : F (U i₀ ⊓ U i₁)) : ∃ c : ∀ i j, F (U i ⊓ U j),
      (∀ i j k, ρ (inf_le_inf_right _ inf_le_right) (c j k) -
        ρ (inf_le_inf_right _ inf_le_left) (c i k) + ρ inf_le_left (c i j) =
          (0 : F (U i ⊓ U j ⊓ U k))) ∧
      ∃ (s₀ : F (U i₀)) (s₁ : F (U i₁)), c i₀ i₁ = b + ρ inf_le_right s₁ - ρ inf_le_left s₀ := by
  have hsep (V) (hV : P V) {s s' : F V}
      (h₀ : ρ (inf_le_left : V ⊓ U i₀ ≤ V) s = ρ inf_le_left s')
      (h₁ : ρ (inf_le_left : V ⊓ U i₁ ≤ V) s = ρ inf_le_left s') : s = s' :=
    (hglue V hV (by rw [hρ, hρ])).unique ⟨h₀, h₁⟩ ⟨rfl, rfl⟩
  choose t₀ t₁ ht using fun k => hsurj _ (hP k) (-ρ (inf_le_inf inf_le_right inf_le_right) b)
  -- on every part of `U k` the difference of the two sections is `b`
  have ht' (k V) (hk : V ≤ U k) (h₀ : V ≤ U i₀) (h₁ : V ≤ U i₁) :
      ρ (le_inf hk h₀) (t₀ k) = ρ (le_inf h₀ h₁) b + ρ (le_inf hk h₁) (t₁ k) := by
    have := congrArg (ρ (le_inf (le_inf hk h₀) (le_inf hk h₁))) (ht k)
    rw [map_sub, map_neg, hρ, hρ, hρ, ← neg_sub, neg_inj] at this
    exact sub_eq_iff_eq_add.1 this
  have hex (i j) : ∃! s : F (U i ⊓ U j),
      ρ inf_le_left s = ρ (inf_le_inf_right _ inf_le_right) (t₀ j) -
        ρ (inf_le_inf_right _ inf_le_left) (t₀ i) ∧
      ρ inf_le_left s = ρ (inf_le_inf_right _ inf_le_right) (t₁ j) -
        ρ (inf_le_inf_right _ inf_le_left) (t₁ i) := by
    refine hglue _ (hP' i j) ?_
    simp only [map_sub, hρ]
    have h₀ : U i ⊓ U j ⊓ U i₀ ⊓ (U i ⊓ U j ⊓ U i₁) ≤ U i₀ := inf_le_left.trans inf_le_right
    have h₁ : U i ⊓ U j ⊓ U i₀ ⊓ (U i ⊓ U j ⊓ U i₁) ≤ U i₁ := inf_le_right.trans inf_le_right
    rw [ht' i _ (inf_le_left.trans (inf_le_left.trans inf_le_left)) h₀ h₁,
      ht' j _ (inf_le_left.trans (inf_le_left.trans inf_le_right)) h₀ h₁, add_sub_add_left_eq_sub]
  choose c hc _ using hex
  dsimp only at hc
  have hr₀ (i j V) (hi : V ≤ U i) (hj : V ≤ U j) (h₀ : V ≤ U i₀) :
      ρ (le_inf hi hj) (c i j) = ρ (le_inf hj h₀) (t₀ j) - ρ (le_inf hi h₀) (t₀ i) := by
    have := congrArg (ρ (le_inf (le_inf hi hj) h₀)) (hc i j).1
    rwa [map_sub, hρ, hρ, hρ] at this
  have hr₁ (i j V) (hi : V ≤ U i) (hj : V ≤ U j) (h₁ : V ≤ U i₁) :
      ρ (le_inf hi hj) (c i j) = ρ (le_inf hj h₁) (t₁ j) - ρ (le_inf hi h₁) (t₁ i) := by
    have := congrArg (ρ (le_inf (le_inf hi hj) h₁)) (hc i j).2
    rwa [map_sub, hρ, hρ, hρ] at this
  refine ⟨c, fun i j k => hsep _ (hP'' i j k) ?_ ?_, ρ (le_inf le_rfl le_rfl) (t₀ i₀),
    ρ (le_inf le_rfl le_rfl) (t₁ i₁), ?_⟩
  · have hi : U i ⊓ U j ⊓ U k ⊓ U i₀ ≤ U i := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hj : U i ⊓ U j ⊓ U k ⊓ U i₀ ≤ U j := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hk : U i ⊓ U j ⊓ U k ⊓ U i₀ ≤ U k := inf_le_left.trans inf_le_right
    rw [map_add, map_sub, map_zero, hρ, hρ, hρ, hr₀ _ _ _ hj hk inf_le_right,
      hr₀ _ _ _ hi hk inf_le_right, hr₀ _ _ _ hi hj inf_le_right]
    abel
  · have hi : U i ⊓ U j ⊓ U k ⊓ U i₁ ≤ U i := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hj : U i ⊓ U j ⊓ U k ⊓ U i₁ ≤ U j := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hk : U i ⊓ U j ⊓ U k ⊓ U i₁ ≤ U k := inf_le_left.trans inf_le_right
    rw [map_add, map_sub, map_zero, hρ, hρ, hρ, hr₁ _ _ _ hj hk inf_le_right,
      hr₁ _ _ _ hi hk inf_le_right, hr₁ _ _ _ hi hj inf_le_right]
    abel
  · have := hr₀ i₀ i₁ _ inf_le_left inf_le_right inf_le_left
    rw [ht' i₁ _ inf_le_right inf_le_left inf_le_right] at this
    rwa [hρ', hρ', ← hρ (le_inf le_rfl le_rfl) inf_le_right,
      ← hρ (le_inf le_rfl le_rfl) inf_le_left] at this

end ComplementaryLemmas.DeRham
