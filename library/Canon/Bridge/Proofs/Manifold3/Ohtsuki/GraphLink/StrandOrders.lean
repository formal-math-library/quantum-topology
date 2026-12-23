/-
Signs realised by orders of the strands.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchedBoxes

/-!
# Signs from orders of the strands

An order of the strands gives a sign to each box, that of its strands taken in increasing order.
If the classes of the signs that come from orders lie in a space with the next step, so do those
of all signs: at a box two of whose strands lead to different boxes one of them moves just before
or just after the other, which changes the sign of this box and possibly one more sign along the
moved strand, and signs along a strand change in pairs; two boxes that meet along all their
strands have inverse signs only when the class vanishes.

## Main definitions

* `Canon.BraidGroup.IsOrdered`: signs that come from an order of the strands.

## Main results

* `Canon.BraidGroup.exists_isOrdered`, `Canon.BraidGroup.matchedAlternation_mem_of_isOrdered`.
-/

noncomputable section

open Function Set

namespace Canon.BraidGroup

variable {N d j : ℕ} {τ : Equiv.Perm (Fin d × Fin 3)} {t : Fin d → Fin 3 → Fin N} {σ : Bool}

/-- The signs `ε` come from an order of the strands: each box with sign `ε` is the box of sign `σ`
on the same strands taken in increasing order. -/
def IsOrdered (t : Fin d → Fin 3 → Fin N) (σ : Bool) (ε : Fin d → Bool) : Prop :=
  ∃ (g : Equiv.Perm (Fin N)) (π : Fin d → Equiv.Perm (Fin 3)),
    (∀ v, StrictMono (g ∘ t v ∘ π v)) ∧ ∀ v, modTerm (pureBraidGroup N) 2
      (signedBox (t v ∘ π v) σ) = modTerm (pureBraidGroup N) 2 (signedBox (t v) (ε v))

/-- Every order gives signs. -/
theorem exists_isOrdered (hinj : ∀ v, Injective (t v)) (σ : Bool) :
    ∃ ε, IsOrdered t σ ε := by
  choose ε hε using fun v => exists_signedBox_perm (hinj v) (Tuple.sort (t v)) σ
  exact ⟨ε, 1, fun v => Tuple.sort (t v), fun v =>
    (Tuple.monotone_sort (t v)).strictMono_of_injective
      ((hinj v).comp (Tuple.sort (t v)).injective), hε⟩

/-- An order of finitely many different numbers is made by a permutation. -/
theorem exists_perm_lt_iff (κ : Fin N → ℤ) (hκ : Injective κ) :
    ∃ g : Equiv.Perm (Fin N), ∀ c e, g c < g e ↔ κ c < κ e := by
  have h := (Tuple.monotone_sort κ).strictMono_of_injective
    (hκ.comp (Tuple.sort κ).injective)
  refine ⟨(Tuple.sort κ).symm, fun c e => ?_⟩
  rw [← h.lt_iff_lt]
  simp

/-- Signs from an order changed at a box two strands of which lead to different boxes. -/
theorem IsOrdered.exists_move (hinj : ∀ v, Injective (t v))
    (ht : ∀ a b : Fin d × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    {ε : Fin d → Bool} (h : IsOrdered t σ ε) {v : Fin d} {i k : Fin 3}
    (hik : (τ (v, i)).1 ≠ (τ (v, k)).1) :
    ∃ δ : Fin d → Bool, IsOrdered t σ δ ∧ IsOrdered t σ (update δ v (!δ v)) ∧
      ∀ w, w ≠ v → w ≠ (τ (v, k)).1 → δ w = ε w := by
  classical
  obtain ⟨g, π, hmono, hcls⟩ := h
  set a := t v i
  set b := t v k
  set u := (τ (v, k)).1
  have hab : a ≠ b := fun e => hik (by rw [hinj v e])
  -- only the box `v` meets both strands
  have honly : ∀ w p q, t w p = a → t w q = b → w = v := fun w p q hp hq => by
    rcases (ht (v, i) (w, p)).1 hp.symm with e | e
    · exact (congrArg Prod.fst e).symm
    rcases (ht (v, k) (w, q)).1 hq.symm with e' | e'
    · exact (congrArg Prod.fst e').symm
    exact absurd ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm) hik
  have hoff : ∀ w, w ≠ v → w ≠ u → ∀ q, t w q ≠ b := fun w hw hw' q hq => by
    rcases (ht (v, k) (w, q)).1 hq.symm with e | e
    · exact hw (congrArg Prod.fst e).symm
    · exact hw' (congrArg Prod.fst e).symm
  -- the strand `b` just after or just before `a`
  set after : Fin N → ℤ := fun c => if c = b then 2 * (g a : ℕ) + 1 else 2 * (g c : ℕ)
  set before : Fin N → ℤ := fun c => if c = b then 2 * (g a : ℕ) - 1 else 2 * (g c : ℕ)
  have hval : ∀ {c e : Fin N}, (g c : ℕ) = g e → c = e := fun h => g.injective (Fin.ext h)
  obtain ⟨gA, hgA⟩ := exists_perm_lt_iff after fun c e h => by
    simp only [after] at h; split_ifs at h with hc he <;> first | (subst hc he; rfl) | omega |
      exact hval (by omega)
  obtain ⟨gB, hgB⟩ := exists_perm_lt_iff before fun c e h => by
    simp only [before] at h; split_ifs at h with hc he <;> first | (subst hc he; rfl) | omega |
      exact hval (by omega)
  let πA : Fin d → Equiv.Perm (Fin 3) := fun w =>
    if w = v ∨ w = u then Tuple.sort (gA ∘ t w) else π w
  let πB : Fin d → Equiv.Perm (Fin 3) := fun w =>
    if w = v then Equiv.swap i k * πA v else πA w
  have hA : ∀ w, StrictMono (gA ∘ t w ∘ πA w) := fun w => by
    simp only [πA]
    split_ifs with hw
    · exact (Tuple.monotone_sort (gA ∘ t w)).strictMono_of_injective
        ((gA.injective.comp (hinj w)).comp (Tuple.sort _).injective)
    · push Not at hw
      intro p q hpq
      have := hmono w hpq
      simp only [comp_apply, Fin.lt_def] at this
      simp only [comp_apply, hgA, after, if_neg (hoff w hw.1 hw.2 _)]
      omega
  -- away from `v` both new orders agree
  have hsame : ∀ w, w ≠ v → ∀ p q, after (t w p) < after (t w q) →
      before (t w p) < before (t w q) := fun w hw p q h => by
    have hne : ∀ p q, t w p = b → (g (t w q) : ℕ) ≠ g a := fun p q hp e =>
      hw (honly w q p (hval e) hp)
    simp only [after, before] at h ⊢
    by_cases hp : t w p = b <;> by_cases hq : t w q = b
    · simp only [if_pos hp, if_pos hq] at h ⊢; omega
    · have := hne p q hp; simp only [if_pos hp, if_neg hq] at h ⊢; omega
    · have := hne q p hq; simp only [if_neg hp, if_pos hq] at h ⊢; omega
    · simp only [if_neg hp, if_neg hq] at h ⊢; omega
  -- at `v` the exchange of the two strands makes up for the change
  have hswap : ∀ p q, after (t v p) < after (t v q) →
      before (t v (Equiv.swap i k p)) < before (t v (Equiv.swap i k q)) := by
    have hev : ∀ r, (after (t v r) = 2 * (g a : ℕ) ∧
        before (t v (Equiv.swap i k r)) = 2 * (g a : ℕ) - 1) ∨
        (after (t v r) = 2 * (g a : ℕ) + 1 ∧ before (t v (Equiv.swap i k r)) = 2 * (g a : ℕ)) ∨
        ∃ C : ℕ, C ≠ (g a : ℕ) ∧ after (t v r) = 2 * C ∧
          before (t v (Equiv.swap i k r)) = 2 * C := fun r => by
      have hbk : t v k = b := rfl
      have hai : t v i = a := rfl
      rcases eq_or_ne r i with rfl | h₁
      · exact .inl ⟨by simp only [after, hai, if_neg hab],
          by simp only [before, Equiv.swap_apply_left, hbk, if_true]⟩
      rcases eq_or_ne r k with rfl | h₂
      · exact .inr (.inl ⟨by simp only [after, hbk, if_true],
          by simp only [before, Equiv.swap_apply_right, hai, if_neg hab]⟩)
      have hr : t v r ≠ b := fun e => h₂ (hinj v e)
      exact .inr (.inr ⟨g (t v r), fun e => h₁ (hinj v (hval e)), by simp only [after, if_neg hr],
        by simp only [before, Equiv.swap_apply_of_ne_of_ne h₁ h₂, if_neg hr]⟩)
    intro p q h
    rcases hev p with hp | hp | ⟨C, hC, hp⟩ <;> rcases hev q with hq | hq | ⟨D, hD, hq⟩ <;> omega
  have hB : ∀ w, StrictMono (gB ∘ t w ∘ πB w) := fun w => by
    intro p q hpq
    have hlt := (hgA _ _).1 (hA w hpq)
    simp only [comp_apply, hgB] at hlt ⊢
    by_cases hw : w = v
    · subst hw
      simp only [πB, if_pos, Equiv.Perm.mul_apply]
      exact hswap _ _ hlt
    · simp only [πB, if_neg hw]
      exact hsame w hw _ _ hlt
  choose δ₀ hδ₀ using fun w => exists_signedBox_perm (hinj w) (πA w) σ
  set δ : Fin d → Bool := fun w => if w = v ∨ w = u then δ₀ w else ε w
  have hδ : ∀ w, modTerm (pureBraidGroup N) 2 (signedBox (t w ∘ πA w) σ) =
      modTerm (pureBraidGroup N) 2 (signedBox (t w) (δ w)) := fun w => by
    by_cases hw : w = v ∨ w = u
    · simp only [δ, if_pos hw]; exact hδ₀ w
    · simp only [δ, πA, if_neg hw]; exact hcls w
  refine ⟨δ, ⟨gA, πA, hA, hδ⟩, ⟨gB, πB, hB, fun w => ?_⟩, fun w hw hw' => by simp [δ, hw, hw']⟩
  by_cases hw : w = v
  · subst hw
    have hne : (πA w).symm i ≠ (πA w).symm k := fun e =>
      hab (by rw [show a = b from congrArg (t w) ((πA w).symm.injective e)])
    have e : t w ∘ ⇑(Equiv.swap i k * πA w) =
        (t w ∘ πA w) ∘ Equiv.swap ((πA w).symm i) ((πA w).symm k) := by
      rw [comp_assoc, ← Equiv.Perm.coe_mul, Equiv.mul_swap_eq_swap_mul, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    simp only [πB, if_pos rfl, update_self]
    rw [e, signedBox_swap ((hinj w).comp (πA w).injective) hne, signedBox_not, map_inv, hδ,
      ← map_inv, ← signedBox_not]
  · simp only [πB, if_neg hw, update_of_ne hw]
    exact hδ w

/-- **All signs from those of orders.** -/
theorem matchedAlternation_mem_of_isOrdered (hj : 3 * j ≤ 2 * N)
    (hloop : ∀ a, (τ a).1 ≠ a.1)
    (ht : ∀ a b : Fin d × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (hinj : ∀ v, Injective (t v)) {P : Submodule ℚ (HomologySphereClass →₀ ℚ)}
    (hY : yGraphFiltration ℚ (j + 1) ≤ P)
    (hP : ∀ ε, IsOrdered t σ ε → matchedAlternation t ε ∈ P) :
    ∀ ε, matchedAlternation t ε ∈ P := by
  classical
  suffices key : ∀ k ε ε', IsOrdered t σ ε' →
      (Finset.univ.filter fun w => ε w ≠ ε' w).card = k → matchedAlternation t ε ∈ P by
    obtain ⟨ε', h'⟩ := exists_isOrdered hinj σ
    exact fun ε => key _ ε ε' h' rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ε ε' h' hk
  by_cases hD : ∀ w, ε w = ε' w
  · rw [funext hD]; exact hP ε' h'
  push Not at hD
  obtain ⟨v, hv⟩ := hD
  have hflip : ∀ i, matchedAlternation t (update (update ε v (!ε v)) (τ (v, i)).1
      (!ε (τ (v, i)).1)) ∈ P → matchedAlternation t ε ∈ P := fun i h => by
    simpa using add_mem (hY (matchedAlternation_flip hj hloop ht hinj v i ε)) h
  have hlt : ∀ δ δ' : Fin d → Bool, δ v = δ' v → (∀ w, δ w ≠ δ' w → ε w ≠ ε' w) →
      (Finset.univ.filter fun w => δ w ≠ δ' w).card < k := fun δ δ' h₁ h₂ => by
    rw [← hk]
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
    · simpa using h₂ w (by simpa using hw)
    · have := h (show v ∈ _ from (by simpa using hv :
        v ∈ Finset.univ.filter fun w => ε w ≠ ε' w))
      simp [h₁] at this
  by_cases hsplit : ∃ i, (τ (v, 0)).1 ≠ (τ (v, i)).1
  · obtain ⟨i, hi⟩ := hsplit
    set u := (τ (v, i)).1
    have huv : u ≠ v := hloop (v, i)
    obtain ⟨δ, hδ, hδ', hδe⟩ := h'.exists_move hinj ht hi
    -- agree at `v` exactly when at `u`
    obtain ⟨γ, hγ, hγe, hiff⟩ : ∃ γ, IsOrdered t σ γ ∧ (∀ w, w ≠ v → w ≠ u → γ w = ε' w) ∧
        (ε v = γ v ↔ ε u = γ u) := by
      by_cases h : ε v = δ v ↔ ε u = δ u
      · exact ⟨δ, hδ, hδe, h⟩
      · refine ⟨_, hδ', fun w h₁ h₂ => by rw [update_of_ne h₁]; exact hδe w h₁ h₂, ?_⟩
        rw [update_self, update_of_ne huv]
        revert h
        cases ε v <;> cases δ v <;> cases ε u <;> cases δ u <;> simp
    by_cases hγv : ε v = γ v
    · refine ih _ (hlt ε γ hγv fun w hw => ?_) ε γ hγ rfl
      have h₁ : w ≠ v := fun e => hw (e ▸ hγv)
      have h₂ : w ≠ u := fun e => hw (e ▸ hiff.1 hγv)
      rwa [hγe w h₁ h₂] at hw
    · refine hflip i (ih _ (hlt _ γ ?_ fun w hw => ?_) _ γ hγ rfl)
      · rw [update_of_ne huv.symm, update_self]
        revert hγv; cases ε v <;> cases γ v <;> simp
      · have h₂ : w ≠ u := fun e => hw (by
          rw [e, update_self]
          have := mt hiff.2 hγv
          revert this; cases ε u <;> cases γ u <;> simp)
        have h₁ : w ≠ v := fun e => hw (by
          rw [e, update_of_ne huv.symm, update_self]
          revert hγv; cases ε v <;> cases γ v <;> simp)
        rwa [update_of_ne h₂, update_of_ne h₁, hγe w h₁ h₂] at hw
  · -- the box meets one other along its three strands
    push Not at hsplit
    set u := (τ (v, 0)).1
    have huv : u ≠ v := hloop (v, 0)
    by_cases hu : ε u = ε' u
    · -- the two boxes are inverse to each other
      obtain ⟨g, π, hmono, hcls⟩ := h'
      refine hY (matchedAlternation_mem_of_theta hj hloop ht hinj v ε ?_)
      have hrange : ∀ p, p ∈ range (g ∘ t v ∘ π v) ↔ p ∈ range (g ∘ t u ∘ π u) := by
        intro p
        rw [← comp_assoc, ← comp_assoc, (π v).surjective.range_comp, (π u).surjective.range_comp]
        have hsub : range (g ∘ t v) ⊆ range (g ∘ t u) := by
          rintro _ ⟨i, rfl⟩
          refine ⟨(τ (v, i)).2, congrArg g ?_⟩
          have e := (ht (v, i) (τ (v, i))).2 (.inr rfl)
          rw [show t u = t (τ (v, i)).1 by rw [← hsplit i]]
          exact e.symm
        have hcard : ∀ w, (Finset.univ.image (g ∘ t w)).card = 3 := fun w => by
          simp [Finset.card_image_of_injective _ (g.injective.comp (hinj w))]
        have heq := Finset.eq_of_subset_of_card_le (s := Finset.univ.image (g ∘ t v))
          (t := Finset.univ.image (g ∘ t u)) (fun q hq => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
            obtain ⟨r, hr⟩ := hsub ⟨i, rfl⟩
            exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩) (by rw [hcard, hcard])
        simpa using Finset.ext_iff.1 heq p
      have he : t v ∘ π v = t u ∘ π u := g.injective.comp_left
        ((hmono v).range_inj (hmono u) |>.1 (Set.ext hrange))
      have hv' : ε v = !ε' v := by revert hv; cases ε v <;> cases ε' v <;> simp
      rw [hv', signedBox_not, map_inv, ← hcls v, he, hcls u, ← map_inv, ← signedBox_not, hu]
    · refine hflip 0 (ih _ (hlt _ ε' ?_ fun w hw => ?_) _ ε' h' rfl)
      · rw [update_of_ne huv.symm, update_self]
        revert hv; cases ε v <;> cases ε' v <;> simp
      · have h₂ : w ≠ u := fun e => hw (by
          rw [e, update_self]; revert hu; cases ε u <;> cases ε' u <;> simp)
        have h₁ : w ≠ v := fun e => hw (by
          rw [e, update_of_ne huv.symm, update_self]
          revert hv; cases ε v <;> cases ε' v <;> simp)
        rwa [update_of_ne h₂, update_of_ne h₁] at hw

end Canon.BraidGroup

end
