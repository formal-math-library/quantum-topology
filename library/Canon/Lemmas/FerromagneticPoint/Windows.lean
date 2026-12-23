/-
Rules for windows of a network that overlap in witness sets.
-/
import Canon.Lemmas.FerromagneticPoint.Witness

/-!
# Windows of a network

A window is a set `W` of vertices with the bonds between them.  Two windows that overlap in a set
`W` are glued by a witness for the bonds in `W`: the truth and the sample of the witness differ by a
configuration `τ` on `W`, and if `τ` has the same value `a` all along a barrier between two sides of
`W`, then the truth can be replaced behind the barrier by the sample plus `a`.

## Main definitions

* `ComparisonTheorems.RandomBond.inside`: the bonds in a window.
* `ComparisonTheorems.RandomBond.Linked`: vertices that are linked in a window by a path with a property.

## Main results

* `ComparisonTheorems.RandomBond.exists_rule_of_barriers`: gluing of rules for windows.
* `ComparisonTheorems.RandomBond.witnessMean_not_linked_le`: constant paths in a witness set.
-/

open Finset
open scoped Classical Function

namespace ComparisonTheorems.RandomBond

variable {V E : Type*}

/-- The bonds with both ends in the window `W`. -/
def inside (ends : E → V × V) (W : Set V) : Set E :=
  {e | (ends e).1 ∈ W ∧ (ends e).2 ∈ W}

/-- Two vertices are linked in the window `W` by a path with the property `P`. -/
def Linked (ends : E → V × V) (W : Set V) (P : V → Prop) : V → V → Prop :=
  Relation.ReflTransGen fun u v =>
    (P u ∧ P v) ∧ ∃ e ∈ inside ends W, ends e = (u, v) ∨ ends e = (v, u)

variable {ends : E → V × V} {W A B : Set V} {τ : V → ZMod 2} {a : ZMod 2}

/-- The part of `W` behind a barrier with the value `a`, seen from `A`, times `τ + a`. -/
noncomputable def behind (ends : E → V × V) (W A : Set V) (τ : V → ZMod 2) (a : ZMod 2) (v : V) :
    ZMod 2 :=
  if v ∈ W ∧ ∀ u ∈ A, ¬Linked ends W (fun w => τ w ≠ a) u v then τ v + a else 0

/-- The part behind a barrier is cut off along bonds where the barrier stands. -/
theorem cut_behind {e : E} (he : e ∈ inside ends W) :
    cut ends (behind ends W A τ a) e = 0 ∨ cut ends (behind ends W A τ a) e = cut ends τ e := by
  have h {x y : V} (hxy : ends e = (x, y) ∨ ends e = (y, x)) (hx : τ x ≠ a) (hy : τ y ≠ a)
      (h : ∀ u ∈ A, ¬Linked ends W (fun w => τ w ≠ a) u y) (u : V) (hu : u ∈ A) :
      ¬Linked ends W (fun w => τ w ≠ a) u x := fun h' => h u hu (h'.tail ⟨⟨hx, hy⟩, e, he, hxy⟩)
  have h1 := h (x := (ends e).1) (y := (ends e).2) (.inl rfl)
  have h2 := h (x := (ends e).2) (y := (ends e).1) (.inr rfl)
  simp only [cut_apply, behind, he.1, he.2, true_and]
  have key : ∀ x y a : ZMod 2, (x + a + (y + a) = x + y) ∧ (x = a ∨ y = a →
      (x + a = 0 ∨ x + a = x + y) ∧ (y + a = 0 ∨ y + a = x + y)) := by decide
  obtain ⟨k1, k2⟩ := key (τ (ends e).1) (τ (ends e).2) a
  by_cases hx : ∀ u ∈ A, ¬Linked ends W (fun w => τ w ≠ a) u (ends e).1 <;>
    by_cases hy : ∀ u ∈ A, ¬Linked ends W (fun w => τ w ≠ a) u (ends e).2
  · exact .inr (by rw [if_pos hx, if_pos hy, k1])
  · rw [if_pos hx, if_neg hy, add_zero]
    refine (k2 ?_).1
    by_contra! hc
    exact hy (h2 hc.2 hc.1 hx)
  · rw [if_neg hx, if_pos hy, zero_add]
    refine (k2 ?_).2
    by_contra! hc
    exact hx (h1 hc.1 hc.2 hy)
  · exact .inl (by rw [if_neg hx, if_neg hy, add_zero])

/-- Nothing changes before the barrier. -/
theorem behind_eq_zero {v : V} (hv : v ∈ W → v ∈ A) : behind ends W A τ a v = 0 :=
  if_neg fun h => h.2 v (hv h.1) .refl

/-- What changes behind the barrier. -/
theorem behind_eq {v : V} (hv : v ∈ W) (h : ∀ u ∈ A, ¬Linked ends W (fun w => τ w ≠ a) u v) :
    behind ends W A τ a v = τ v + a :=
  if_pos ⟨hv, h⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {p : E → ℝ}

/-- **Constant paths.** A rule for the window `W` that tells the relative sign of `A` and `B` forces
the difference between the truth and the sample of a witness to be constant along a path from `A` to
`B` in `W`, but for twice its error. -/
theorem witnessMean_not_linked_le (h : ∀ e, 0 < p e ∧ p e < 1) {H : Set E} (hH : inside ends W ⊆ H)
    (hW : ∀ e ∈ H, e ∉ inside ends W → (ends e).1 ∉ W ∧ (ends e).2 ∉ W)
    {F : (E → ZMod 2) → ℝ} (hF : ∀ c, 0 ≤ F c) (hFW : DependsOn F (inside ends W))
    (hFAB : ∀ c σ a b, a ≠ b → (∀ v ∈ A, σ v = a) → (∀ v ∈ B, σ v = b) →
      1 ≤ F c + F (c + cut ends σ)) (hA : A ⊆ W) :
    witnessMean ends p H (fun _ τ => if ∃ a, ∃ u ∈ A, ∃ v ∈ B, Linked ends W (fun w => τ w = a) u v
      then 0 else 1) ≤ 2 * noiseMean p F := by
  set D : Set (V → ZMod 2) :=
    {τ | ¬∃ a, ∃ u ∈ A, ∃ v ∈ B, Linked ends W (fun w => τ w = a) u v} with hD
  -- the vertices that are linked to `A` by a constant path
  set χ : (V → ZMod 2) → V → ZMod 2 := fun τ v =>
    if ∃ u ∈ A, Linked ends W (fun w => τ w = τ v) u v then 1 else 0 with hχ
  have h0 : ∀ τ, ∀ v ∉ W, χ τ v = 0 := fun τ v hv => if_neg fun ⟨u, hu, h⟩ => by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, -, -, e, he, hwv | hwv⟩
    · exact hv (hA hu)
    · exact hv (by simpa [hwv] using he.2)
    · exact hv (by simpa [hwv] using he.1)
  have h1 : ∀ τ, ∀ e ∈ inside ends W, τ (ends e).1 = τ (ends e).2 →
      χ τ (ends e).1 = χ τ (ends e).2 := fun τ e he h => by
    refine if_congr ⟨fun ⟨u, hu, h'⟩ => ⟨u, hu, ?_⟩, fun ⟨u, hu, h'⟩ => ⟨u, hu, ?_⟩⟩ rfl rfl
    · rw [h] at h'
      exact h'.tail ⟨⟨h, rfl⟩, e, he, .inl rfl⟩
    · rw [← h] at h'
      exact h'.tail ⟨⟨h.symm, rfl⟩, e, he, .inr rfl⟩
  have h2 : ∀ a b c d : ZMod 2, (a = b → c = d) → c + d = 0 ∨ c + d = a + b := by decide
  refine le_of_eq_of_le ?_ (witnessMean_le_two_mul (ends := ends) (H := H) (D := D) (χ := χ) h hF
    hFW (fun τ _ e he => ?_) (fun τ _ e he he' => absurd (hH he) he') fun τ hτ c =>
      hFAB c _ 1 0 one_ne_zero (fun v hv => if_pos ⟨v, hv, .refl⟩) fun v hv =>
        if_neg fun ⟨u, hu, h⟩ => hτ ⟨_, u, hu, v, hv, h⟩)
  · simp only [hD, Set.mem_ofPred_eq, ite_not]
  · by_cases he' : e ∈ inside ends W
    · exact h2 _ _ _ _ (h1 τ e he')
    · exact .inl (by rw [cut_apply, h0 τ _ (hW e he he').1, h0 τ _ (hW e he he').2, add_zero])

/-- **Gluing of windows.** The rules `F j` look at the bonds in `Q j`, and enter the disjoint
witness sets `W k` through the sides `A j k` only.  If for every change of sign `s` of the witness
sets one of the rules sees the alternative `z` from the opposite sides `B j k`, then there is a rule
for these alternatives.  Its error is at most the sum of the given errors and of the probability
that there is no barrier between the sides of some witness set. -/
theorem exists_rule_of_barriers (h : ∀ e, 0 < p e ∧ p e < 1) {J K : Type*} [Fintype J] [Fintype K]
    {F : J → (E → ZMod 2) → ℝ} {Q : J → Set E} (hF : ∀ j c, 0 ≤ F j c)
    (hQ : ∀ j, DependsOn (F j) (Q j)) {W : K → Set V} (hW : Pairwise (Disjoint on W))
    {A B : J → K → Set V} (hB : ∀ j k, B j k ⊆ W k)
    (hA : ∀ j k, ∀ e ∈ Q j, e ∉ inside ends (W k) →
      ((ends e).1 ∈ W k → (ends e).1 ∈ A j k) ∧ ((ends e).2 ∈ W k → (ends e).2 ∈ A j k))
    {X : Set ((E → ZMod 2) × (V → ZMod 2))}
    (hX : ∀ z ∈ X, ∀ k, ∀ e ∈ inside ends (W k), z.1 e = cut ends z.2 e)
    (hN : ∀ z ∈ X, ∀ s : K → ZMod 2, ∃ j, ∀ χ : V → ZMod 2,
      (∀ k, ∀ v ∈ B j k, χ v = z.2 v + s k) → (∀ v, (∀ k, v ∈ W k → v ∈ A j k) → χ v = 0) →
        ∀ c, 1 ≤ F j c + F j (c + z.1 + cut ends χ)) :
    ∃ F' : (E → ZMod 2) → ℝ, (∀ c, 0 ≤ F' c) ∧
      DependsOn F' ((⋃ k, inside ends (W k)) ∪ ⋃ j, Q j) ∧
      (∀ z ∈ X, ∀ c, 1 ≤ F' c + F' (c + z.1)) ∧
      noiseMean p F' ≤ ∑ j, noiseMean p (F j) +
        witnessMean ends p (⋃ k, inside ends (W k)) fun _ τ =>
          if ∀ k, ∃ a, ∀ j, ∀ u ∈ A j k, ∀ v ∈ B j k, ¬Linked ends (W k) (fun w => τ w ≠ a) u v
          then 0 else 1 := by
  set N : Set (V → ZMod 2) := {τ | ∀ k, ∃ a, ∀ j, ∀ u ∈ A j k, ∀ v ∈ B j k,
    ¬Linked ends (W k) (fun w => τ w ≠ a) u v} with hN'
  have h1 : ∀ τ k, ∃ a, τ ∈ N → ∀ j, ∀ u ∈ A j k, ∀ v ∈ B j k,
      ¬Linked ends (W k) (fun w => τ w ≠ a) u v := fun τ k => by
    by_cases hτ : τ ∈ N
    · exact (hτ k).imp fun a ha _ => ha
    · exact ⟨0, fun h => absurd h hτ⟩
  choose a ha using h1
  -- the change of the truth for the rule `j`
  set χ : J → (V → ZMod 2) → V → ZMod 2 := fun j τ v =>
    ∑ k, behind ends (W k) (A j k) τ (a τ k) v with hχ
  have hχk : ∀ j τ k, ∀ v ∈ W k, χ j τ v = behind ends (W k) (A j k) τ (a τ k) v :=
    fun j τ k v hv => sum_eq_single k (fun k' _ hk => behind_eq_zero fun hv' =>
      absurd hv' (Set.disjoint_left.1 (hW hk.symm) hv)) fun hk => absurd (mem_univ k) hk
  have hχ0 : ∀ j τ v, (∀ k, v ∈ W k → v ∈ A j k) → χ j τ v = 0 := fun j τ v hv =>
    sum_eq_zero fun k _ => behind_eq_zero (hv k)
  have key := exists_rule_of_witness (ends := ends) (H := ⋃ k, inside ends (W k)) (N := N) (χ := χ)
    (X := X) h hF hQ (fun j τ _ e he => ?_) (fun j τ _ e he he' => ?_) (fun z hz e he => ?_)
    fun z hz τ hτ hτ' => ?_
  · simpa only [hN', Set.mem_ofPred_eq] using key
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
    rw [cut_apply, hχk j τ k _ hk.1, hχk j τ k _ hk.2]
    exact cut_behind hk
  · have he'' : ∀ k, e ∉ inside ends (W k) := fun k hk => he' (Set.mem_iUnion.2 ⟨k, hk⟩)
    rw [cut_apply, hχ0 j τ _ fun k => (hA j k e he (he'' k)).1,
      hχ0 j τ _ fun k => (hA j k e he (he'' k)).2, add_zero]
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 he
    exact hX z hz k e hk
  · obtain ⟨j, hj⟩ := hN z hz fun k => a τ k + a (τ + z.2) k
    refine ⟨j, fun c => ?_⟩
    have := hj (χ j τ + χ j (τ + z.2)) (fun k v hv => ?_) (fun v hv => ?_) (c + cut ends (χ j τ))
    · rw [map_add] at this
      convert this using 3
      have h2 : cut ends (χ j τ) + cut ends (χ j τ) = 0 :=
        funext fun e => CharTwo.add_self_eq_zero _
      linear_combination -h2
    · rw [Pi.add_apply, hχk j τ k v (hB j k hv), hχk j _ k v (hB j k hv),
        behind_eq (hB j k hv) fun u hu => ha τ k hτ j u hu v hv,
        behind_eq (hB j k hv) fun u hu => ha _ k hτ' j u hu v hv, Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (τ v)
    · rw [Pi.add_apply, hχ0 j τ v hv, hχ0 j _ v hv, add_zero]

end ComparisonTheorems.RandomBond
