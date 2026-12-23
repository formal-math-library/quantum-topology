/-
Fibre integrals of graphs with one outgoing edge at each point of a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenSwap

/-!
# Graphs with at most one edge from each point

In a collapse of at least three points in the interior a graph in which each point is the second
end of at most one edge has a vanishing fibre integral: a point with at most one edge, or two
points whose edges form a loop, may be moved alone; otherwise a point has one edge on either side
and may be reflected.

## Main results

* `BVBFV.integral_interiorFaceValue_eq_zero`: **the fibre integral vanishes.**
-/

open Set Filter Module MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- In a list of at least two positions on `N` points, each at most once on one side, some point
stands at most once altogether or all of them once on either side. -/
theorem exists_count_le_one_or_nodup {N : ℕ} {es : List (Fin N × Fin N)}
    (hB : (es.map Prod.snd).Nodup) :
    (∃ v, (es.map Prod.fst).count v + (es.map Prod.snd).count v ≤ 1) ∨
      ∀ v, (es.map Prod.fst).count v = 1 ∧ (es.map Prod.snd).count v = 1 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  have h2 : ∀ v, (es.map Prod.snd).count v ≤ 1 := List.nodup_iff_count_le_one.1 hB
  have h1 : ∀ v, 1 ≤ (es.map Prod.fst).count v := fun v => by have := h v; have := h2 v; omega
  have hsum : ∀ f : Fin N × Fin N → Fin N, ∑ v, (es.map f).count v = es.length := fun f => by
    have := Multiset.sum_count_eq_card (s := (Finset.univ : Finset (Fin N)))
      (m := (↑(es.map f) : Multiset (Fin N))) fun a _ => Finset.mem_univ a
    simpa using this
  have hlen : es.length ≤ N := by
    calc es.length = ∑ v, (es.map Prod.snd).count v := (hsum _).symm
      _ ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum fun v _ => h2 v
      _ = N := by simp
  have hall : ∀ v, (es.map Prod.fst).count v = 1 := fun v => by
    by_contra hne
    have hlt : ∑ _v : Fin N, 1 < ∑ w, (es.map Prod.fst).count w :=
      Finset.sum_lt_sum (fun w _ => h1 w) ⟨v, Finset.mem_univ v, by have := h1 v; omega⟩
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  exact fun v => ⟨hall v, le_antisymm (h2 v) (by have := h v; have := hall v; omega)⟩

variable {n j q : ℕ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- Rearranging the edges multiplies the product by a sign. -/
theorem interiorFaceValue_perm {ε : ℝ} {es es' : List (Fin (j + 2) × Fin (j + 2))}
    (h : es.Perm es') (hnd : es.Nodup) :
    ∃ c : ℝ, ∀ (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (u : ConfigurationVector n j 1),
      interiorFaceValue α ε es v u = c * interiorFaceValue α ε es' v u := by
  classical
  let g : Fin (j + 2) × Fin (j + 2) → ℕ := fun e => Fintype.equivFin _ e
  have hg : (es.map g).Nodup := hnd.map fun a b hab =>
    (Fintype.equivFin _).injective (Fin.ext hab)
  refine ⟨signValue (sortingSign (keyed (fun _ => (n : ℤ)) g es)) *
    signValue (sortingSign (keyed (fun _ => (n : ℤ)) g es')), fun v u => ?_⟩
  have := wedgeValue_perm (interiorEdgeForm α ε u) h hg
    (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))
  calc interiorFaceValue α ε es v u
      = signValue (sortingSign (keyed (fun _ => (n : ℤ)) g es)) *
          (signValue (sortingSign (keyed (fun _ => (n : ℤ)) g es)) *
            interiorFaceValue α ε es v u) := by
        rw [← mul_assoc, signValue_mul_self, one_mul]
    _ = _ := by rw [mul_assoc]; exact congrArg _ this

/-- **The fibre integral of a graph with at most one edge from each point vanishes.** -/
theorem integral_interiorFaceValue_eq_zero
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hj : 1 ≤ j) {ε : ℝ} (hε : ε ≠ 0) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hB : (es.map Prod.snd).Nodup)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ u in interiorDomain ε, interiorFaceValue α ε es v u = 0 := by
  classical
  -- a displacement annihilates the product pointwise
  have hdisp : (∀ u : ConfigurationVector n j 1, Function.Injective (interiorRelative ε u) →
      ∃ d : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)),
        (∀ e ∈ es, ∃ c : ℝ,
          d e.2 - d e.1 = c • (interiorRelative ε u e.2 - interiorRelative ε u e.1)) ∧
        ∃ p p' p'', p ≠ p' ∧ d p = d p' ∧ d p'' ≠ d p) →
      ∫ u in interiorDomain ε, interiorFaceValue α ε es v u = 0 := fun h =>
    setIntegral_eq_zero_of_forall_eq_zero fun u (hu : Function.Injective (interiorRelative ε u)) =>
      by
        obtain ⟨d, hd, p, p', p'', hpp, hpd, hne⟩ := h u hu
        exact interiorFaceValue_eq_zero_of_displacement hα hε
          (fun e he => hu.ne (hloop e he)) d hd (hu.ne hpp) hpd hne v
  have hunique : ∀ (f : Fin (j + 2) × Fin (j + 2) → Fin (j + 2)) (w : Fin (j + 2)),
      (es.map f).count w ≤ 1 → ∀ e ∈ es, ∀ e' ∈ es, f e = w → f e' = w → e = e' := by
    intro f w hw e he e' he' hfe hfe'
    by_contra hne
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have : e' ∈ l₁ ++ l₂ := by simpa [Ne.symm hne] using he'
    have h2 : 0 < ((l₁ ++ l₂).map f).count w :=
      List.count_pos_iff.2 (List.mem_map.2 ⟨e', this, hfe'⟩)
    rw [List.map_append, List.count_append] at hw h2
    rw [List.map_cons, hfe, List.count_cons_self] at hw
    omega
  rcases exists_count_le_one_or_nodup hB with ⟨v₀, hv₀⟩ | hall
  · -- at most one edge at `v₀`: it moves alone
    refine hdisp fun u hu => ?_
    obtain ⟨p, hp, p', hp', hpp⟩ : ∃ p, p ≠ v₀ ∧ ∃ p', p' ≠ v₀ ∧ p ≠ p' := by
      obtain ⟨p, p', hp, hp', hpp⟩ : ∃ p p' : Fin (j + 2),
          p ∈ ({v₀}ᶜ : Finset (Fin (j + 2))) ∧ p' ∈ ({v₀}ᶜ : Finset (Fin (j + 2))) ∧ p ≠ p' :=
        Finset.one_lt_card_iff.1 (by rw [Finset.card_compl, Fintype.card_fin]; simp; omega)
      exact ⟨p, by simpa using hp, p', by simpa using hp', hpp⟩
    obtain ⟨x, hx, hedge⟩ : ∃ x : EuclideanSpace ℝ (Fin (n + 1)), x ≠ 0 ∧ ∀ e ∈ es,
        ((e.1 = v₀ ∨ e.2 = v₀) →
          x = interiorRelative ε u e.2 - interiorRelative ε u e.1) := by
      by_cases hex : ∃ e ∈ es, e.1 = v₀ ∨ e.2 = v₀
      · obtain ⟨e, he, hev⟩ := hex
        refine ⟨_, sub_ne_zero.2 (hu.ne (hloop e he).symm), fun e' he' hev' => ?_⟩
        suffices e = e' by rw [this]
        have c1 : ∀ e ∈ es, e.1 = v₀ → 0 < (es.map Prod.fst).count v₀ := fun e he h =>
          List.count_pos_iff.2 (List.mem_map.2 ⟨e, he, h⟩)
        have c2 : ∀ e ∈ es, e.2 = v₀ → 0 < (es.map Prod.snd).count v₀ := fun e he h =>
          List.count_pos_iff.2 (List.mem_map.2 ⟨e, he, h⟩)
        rcases hev with h | h <;> rcases hev' with h' | h'
        · exact hunique _ v₀ (by omega) e he e' he' h h'
        · exact absurd (c1 e he h) (by have := c2 e' he' h'; omega)
        · exact absurd (c2 e he h) (by have := c1 e' he' h'; omega)
        · exact hunique _ v₀ (by omega) e he e' he' h h'
      · exact ⟨EuclideanSpace.single 0 1, by simp, fun e he h => absurd ⟨e, he, h⟩ hex⟩
    refine ⟨fun w => if w = v₀ then x else 0, fun e he => ?_, p, p', v₀, hpp, by simp [hp, hp'],
      by simp [hp, hx]⟩
    by_cases h2 : e.2 = v₀
    · exact ⟨1, by beta_reduce; rw [if_pos h2, if_neg fun h1 => hloop e he (h1.trans h2.symm),
        hedge e he (Or.inr h2), sub_zero, one_smul]⟩
    · by_cases h1 : e.1 = v₀
      · exact ⟨-1, by beta_reduce; rw [if_neg h2, if_pos h1, hedge e he (Or.inl h1), zero_sub, neg_one_smul]⟩
      · exact ⟨0, by simp [h1, h2]⟩
  -- one edge on either side at every point
  obtain ⟨i⟩ : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  set b := i.succ.succ with hb
  have hmem : ∀ (f : Fin (j + 2) × Fin (j + 2) → Fin (j + 2)) (w : Fin (j + 2)),
      (es.map f).count w = 1 → ∃ e ∈ es, f e = w := fun f w hw =>
    List.mem_map.1 (List.count_pos_iff.1 (by omega))
  obtain ⟨⟨a, b'⟩, he₁, hb₁ : b' = b⟩ := hmem Prod.snd b (hall b).2
  obtain ⟨⟨b'', c⟩, he₂, hb₂ : b'' = b⟩ := hmem Prod.fst b (hall b).1
  subst hb₁ hb₂
  have hab : a ≠ b := hloop _ he₁
  have hcb : c ≠ b := (hloop _ he₂).symm
  by_cases hac : a = c
  · -- a loop of two points moves alone
    subst hac
    refine hdisp fun u hu => ⟨fun w => if w = a ∨ w = b then EuclideanSpace.single 0 1 else 0,
      fun e he => ⟨0, ?_⟩, a, b, ?_⟩
    · have h1 : e.1 = a ↔ e.2 = b :=
        ⟨fun h => by rw [hunique Prod.fst a (hall a).1.le e he _ he₁ h rfl],
          fun h => by rw [hunique Prod.snd b (hall b).2.le e he _ he₁ h rfl]⟩
      have h2 : e.1 = b ↔ e.2 = a :=
        ⟨fun h => by rw [hunique Prod.fst b (hall b).1.le e he _ he₂ h rfl],
          fun h => by rw [hunique Prod.snd a (hall a).2.le e he _ he₂ h rfl]⟩
      have hiff : (e.2 = a ∨ e.2 = b) ↔ (e.1 = a ∨ e.1 = b) := by rw [h1, h2]; tauto
      simp only [hiff, sub_self, zero_smul]
    · obtain ⟨p'', hp''⟩ : ∃ p'' : Fin (j + 2), p'' ∈ ({a, b}ᶜ : Finset (Fin (j + 2))) := by
        refine Finset.card_pos.1 ?_
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_le_two (a := a) (b := b)
        omega
      refine ⟨p'', hab, by simp, ?_⟩
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp''
      simpa [hp''.1, hp''.2] using
        (show EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ≠ 0 by simp).symm
  · -- the edges at the point `b` are exchanged by its reflection
    set rest := (es.erase (a, b)).erase (b, c) with hrest
    have hnd : es.Nodup := hB.of_map _
    have hne : ((b, c) : Fin (j + 2) × Fin (j + 2)) ≠ (a, b) := fun h =>
      hab (congrArg Prod.fst h).symm
    have hperm : es.Perm ((a, b) :: (b, c) :: rest) :=
      (List.perm_cons_erase he₁).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne hne).2 he₂)).cons _)
    have hr : ∀ e ∈ rest, e.1 ≠ b ∧ e.2 ≠ b := by
      intro e he
      obtain ⟨h2, he'⟩ := (hnd.erase _).mem_erase_iff.1 he
      obtain ⟨h1, he''⟩ := hnd.mem_erase_iff.1 he'
      exact ⟨fun h => h2 (hunique Prod.fst b (hall b).1.le e he'' _ he₂ h rfl),
        fun h => h1 (hunique Prod.snd b (hall b).2.le e he'' _ he₁ h rfl)⟩
    obtain ⟨s, hs⟩ := interiorFaceValue_perm (α := α) (q := q) (ε := ε) hperm hnd
    simp only [hs, integral_const_mul]
    rw [integral_interiorFaceValue_consecutive hε hab hcb hr v, mul_zero]

end BVBFV
