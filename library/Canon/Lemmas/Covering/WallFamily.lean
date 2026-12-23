/-
Families of walls: paths which cross a wall twice.
-/
import Canon.Lemmas.Covering.PeriodicCrossing

/-!
# Families of walls

A *wall* of a space `X` is a set `L` with a *side function*, a function on `X` which is locally
constant off `L`.

* `Separation.eq_of_isPreconnected_of_disjoint`: a side function of a wall is constant on a
  preconnected set which misses the wall.
* `Separation.exists_succ_eq_of_eq`: a path which meets pairwise disjoint preconnected walls at
  finitely many times, changes the side of the wall at each of them and meets the same wall
  at two of these times, meets one wall at two consecutive times.
-/

open Set Filter Topology Function

namespace Separation

variable {X β : Type*} [TopologicalSpace X]

/-- A function which is locally constant off a set `L` is constant on every preconnected set
which does not meet `L`. -/
theorem eq_of_isPreconnected_of_disjoint {L : Set X} {f : X → β}
    (hf : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) {s : Set X} (hs : IsPreconnected s)
    (hsL : Disjoint s L) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have hloc : IsLocallyConstant fun z : s => f z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.eventually
      (hf z (disjoint_left.1 hsL z.2))
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **No backtracking.**  Let `L i` be pairwise disjoint preconnected walls with side functions
`f i`, and let `K` be a path which meets the walls exactly at the times `t 0 < ⋯ < t n`, the
wall `L (j k)` at the time `t k`, and which changes the side of this wall there.  If the path
is on the same wall at the times `t a` and `t b`, `a < b`, then it is on the same wall at two
consecutive times `t k` and `t (k + 1)`, `a ≤ k < b`. -/
theorem exists_succ_eq_of_eq {ι : Type*} {L : ι → Set X} {f : ι → X → β}
    (hL : ∀ i, IsPreconnected (L i)) (hd : Pairwise (Disjoint on L))
    (hf : ∀ i, ∀ x ∉ L i, ∀ᶠ y in 𝓝 x, f i y = f i x)
    {K : ℝ → X} {n : ℕ} {t : ℕ → ℝ} {j : ℕ → ι} (ht : StrictMono t)
    (hK : ContinuousOn K (Icc (t 0) (t n))) (hmem : ∀ k ≤ n, K (t k) ∈ L (j k))
    (hmiss : ∀ s ∈ Icc (t 0) (t n), ∀ i, K s ∈ L i → ∃ k ≤ n, s = t k)
    (hcross : ∀ k, 0 < k → k < n → ∃ s ∈ Ioo (t (k - 1)) (t k),
      ∃ s' ∈ Ioo (t k) (t (k + 1)), f (j k) (K s) ≠ f (j k) (K s'))
    {a b : ℕ} (hab : a < b) (hb : b ≤ n) (h : j a = j b) :
    ∃ k, a ≤ k ∧ k < b ∧ j k = j (k + 1) := by
  induction hd' : b - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
  -- a closer pair of times on one wall gives the conclusion by induction
  have hcloser : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b → b' - a' < b - a → j a' = j b' →
      ∃ k, a ≤ k ∧ k < b ∧ j k = j (k + 1) := by
    intro a' b' haa' ha'b' hb'b hlt he
    obtain ⟨k, hk1, hk2, hk3⟩ := ih (b' - a') (hd' ▸ hlt) ha'b' (hb'b.trans hb) he rfl
    exact ⟨k, haa'.trans hk1, hk2.trans_le hb'b, hk3⟩
  rcases (Nat.succ_le_of_lt hab).eq_or_lt with hab1 | hab1
  · exact ⟨a, le_rfl, hab, by rw [h, ← hab1]⟩
  by_contra hcon
  have hmono := ht.monotone
  have hsub : Icc (t a) (t b) ⊆ Icc (t 0) (t n) :=
    Icc_subset_Icc (hmono (Nat.zero_le a)) (hmono hb)
  -- the path meets the wall of the time `t (a + 1)` only at that time between `t a` and `t b`
  have honly : ∀ s ∈ Icc (t a) (t b), K s ∈ L (j (a + 1)) → s = t (a + 1) := by
    intro s hs hsL
    obtain ⟨k, hk, rfl⟩ := hmiss s (hsub hs) _ hsL
    have hak : a ≤ k := ht.le_iff_le.1 hs.1
    have hkb : k ≤ b := ht.le_iff_le.1 hs.2
    have hjk : j k = j (a + 1) := by
      by_contra hne
      exact (disjoint_left.1 (hd hne) (hmem k hk)) hsL
    by_contra hne
    have hne' : k ≠ a + 1 := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hka : k = a := by omega
      subst hka
      exact hcon (hcloser k (k + 1) le_rfl (Nat.lt_succ_self k) hab1.le (by omega) hjk)
    · exact hcon (hcloser (a + 1) k (Nat.le_succ a) hgt hkb (by omega) hjk.symm)
  have hne1 : j a ≠ j (a + 1) := fun e =>
    hcon (hcloser a (a + 1) le_rfl (Nat.lt_succ_self a) hab1.le (by omega) e)
  obtain ⟨s, hs, s', hs', hss'⟩ := hcross (a + 1) (Nat.succ_pos a) (hab1.trans_le hb)
  rw [Nat.add_sub_cancel] at hs
  have hs'b : s' ≤ t b := hs'.2.le.trans (hmono (by omega))
  have hsa : t a ≤ s' := (ht (Nat.lt_succ_self a)).le.trans hs'.1.le
  have hsb : s ≤ t b := hs.2.le.trans (hmono hab1.le)
  have e1 : f (j (a + 1)) (K (t a)) = f (j (a + 1)) (K s) :=
    eq_of_continuousOn_of_notMem (hf _) hs.1.le
      (hK.mono ((Icc_subset_Icc le_rfl hsb).trans hsub)) fun r hr hrL =>
        (honly r ⟨hr.1, hr.2.trans hsb⟩ hrL ▸ hr.2).not_gt hs.2
  have e2 : f (j (a + 1)) (K s') = f (j (a + 1)) (K (t b)) :=
    eq_of_continuousOn_of_notMem (hf _) hs'b
      (hK.mono ((Icc_subset_Icc hsa le_rfl).trans hsub)) fun r hr hrL =>
        (honly r ⟨hsa.trans hr.1, hr.2⟩ hrL ▸ hr.1).not_gt hs'.1
  have e3 : f (j (a + 1)) (K (t a)) = f (j (a + 1)) (K (t b)) :=
    eq_of_isPreconnected_of_disjoint (hf _) (hL (j a)) (hd hne1) (hmem a (hab.le.trans hb))
      (h ▸ hmem b hb)
  exact hss' (e1.symm.trans (e3.trans e2.symm))

end Separation
