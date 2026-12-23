/-
The angle by which an arc of a link winds, on the brackets of admissible graph schemes.
-/
import Canon.Clasper.GraphScheme
import Canon.Clasper.SchemeBracket
import Canon.Lemmas.Clasper.AWinding

/-!
# The winding of an arc on the brackets of graph schemes

A continuous map `w` from a Hausdorff 3-manifold to the circle gives an invariant of links with
arcs: the angle by which `w` turns along an arc.  Disjoint surgeries change it by amounts that add
up, and surgery on one graph clasper of `A`-degree at least two keeps it.  So its additive extension
vanishes on the brackets of the graph schemes of `A`-degree at least two.

## Main definitions and results

* `Clasper.pathAngle w α`, `Clasper.Link.arcAngle w i`: the angle along a path, and its additive
  extension for the `i`-th arc of links.
* `Clasper.Link.IsSchemeBracket.arcAngle_eq_zero`: it vanishes on the brackets of `A`-degree at
  least two.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The angle by which the map `w` to the circle turns along the path `α` on `[0, 1]`, if `w` is
continuous along it, and zero otherwise. -/
def pathAngle {X : Type*} (w : X → Circle) (α : unitInterval → X) : ℝ :=
  open Classical in
  if h : Continuous fun s => w (α s) then
    (exists_angle_of_continuous h).choose 1 - (exists_angle_of_continuous h).choose 0
  else 0

/-- The angle is the increase of any continuous angle function. -/
theorem pathAngle_eq {X : Type*} {w : X → Circle} {α : unitInterval → X} {β : ℝ → ℝ}
    (hβ : Continuous β) (h : ∀ s : unitInterval, w (α s) = Circle.exp (β s)) :
    pathAngle w α = β 1 - β 0 := by
  have hc : Continuous fun s => w (α s) := by
    simp_rw [h]
    exact Circle.exp.continuous.comp (hβ.comp continuous_subtype_val)
  obtain ⟨h₁, h₂⟩ := (exists_angle_of_continuous hc).choose_spec
  rw [pathAngle, dif_pos hc]
  exact SameAngle.refl w α _ _ h₁ hβ h₂ h

/-- If at every time the directions of two paths multiply to those of two others, the angles add
up in the same way. -/
theorem pathAngle_add_eq {X : Type*} {w : X → Circle} {α α' β β' : unitInterval → X}
    (hα : Continuous fun s => w (α s)) (hα' : Continuous fun s => w (α' s))
    (hβ : Continuous fun s => w (β s)) (hβ' : Continuous fun s => w (β' s))
    (h : ∀ s, w (α s) * w (α' s) = w (β s) * w (β' s)) :
    pathAngle w α + pathAngle w α' = pathAngle w β + pathAngle w β' := by
  obtain ⟨a, ha, ha'⟩ := exists_angle_of_continuous hα
  obtain ⟨b, hb, hb'⟩ := exists_angle_of_continuous hα'
  obtain ⟨c, hc, hc'⟩ := exists_angle_of_continuous hβ
  obtain ⟨d, hd, hd'⟩ := exists_angle_of_continuous hβ'
  rw [pathAngle_eq ha ha', pathAngle_eq hb hb', pathAngle_eq hc hc', pathAngle_eq hd hd']
  have key := SameAngle.refl id (fun s : unitInterval => w (α s) * w (α' s)) (a + b) (c + d)
    (ha.add hb) (hc.add hd) (fun s => by
      simp only [id, ha', hb', Pi.add_apply, Circle.exp_add]) fun s => by
      simp only [id, h, hc', hd', Pi.add_apply, Circle.exp_add]
  simp only [Pi.add_apply] at key
  linarith

/-- Paths that wind by the same angle have the same angle. -/
theorem SameAngle.pathAngle_eq {X : Type*} {w : X → Circle} {α α' : unitInterval → X}
    (h : SameAngle w α α') (hα : Continuous fun s => w (α s)) (hα' : Continuous fun s => w (α' s)) :
    pathAngle w α = pathAngle w α' := by
  obtain ⟨a, ha, ha'⟩ := exists_angle_of_continuous hα
  obtain ⟨b, hb, hb'⟩ := exists_angle_of_continuous hα'
  rw [Clasper.pathAngle_eq ha ha', Clasper.pathAngle_eq hb hb', h a b ha hb ha' hb']

/-- An alternating sum over the subsets of a finite set vanishes if one of the elements does not
count. -/
theorem sum_sign_smul_eq_zero {G : Type*} [AddCommGroup G] {l : ℕ} {g : Finset (Fin l) → G}
    (k : Fin l) (hg : ∀ s, k ∉ s → g (insert k s) = g s) :
    ∑ s : Finset (Fin l), (-1 : ℤ) ^ (l - s.card) • g s = 0 := by
  have hterm : ∀ s : Finset (Fin l), k ∉ s → (-1 : ℤ) ^ (l - s.card) • g s +
      (-1 : ℤ) ^ (l - (insert k s).card) • g (insert k s) = 0 := fun s hs => by
    have hc : s.card + 1 ≤ l := by
      simpa [Finset.card_insert_of_notMem hs] using (insert k s).card_le_univ
    rw [hg s hs, Finset.card_insert_of_notMem hs, show l - s.card = l - (s.card + 1) + 1 by omega,
      pow_succ, ← add_smul]
    simp
  refine Finset.sum_involution (fun s _ => if k ∈ s then s.erase k else insert k s)
    (fun s _ => ?_) (fun s _ _ => ?_) (fun s _ => Finset.mem_univ _) fun s _ => ?_
  · by_cases hs : k ∈ s
    · have h := hterm (s.erase k) (Finset.notMem_erase k s)
      rw [Finset.insert_erase hs] at h
      rw [if_pos hs, add_comm]
      exact h
    · rw [if_neg hs]
      exact hterm s hs
  · by_cases hs : k ∈ s
    · rw [if_pos hs]
      exact fun h => Finset.notMem_erase k s (h.symm ▸ hs)
    · rw [if_neg hs]
      exact fun h => hs (h ▸ Finset.mem_insert_self k s)
  · by_cases hs : k ∈ s
    · simp [hs, Finset.insert_erase]
    · simp [hs]

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {a c : ℕ} {P : Fin a × Bool → M}

/-- The angle by which the map `w` to the circle turns along the `i`-th arc of a link, extended
additively to the formal sums of classes of links. -/
def arcAngle (w : C(M, Circle)) (i : Fin a) :
    FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ ℝ :=
  FreeAbelianGroup.lift (Quot.lift (fun γ => pathAngle w (γ.arc i)) fun γ γ' h =>
    (h.sameAngle w.continuous i).pathAngle_eq (w.continuous.comp (γ.continuous_arc i))
      (w.continuous.comp (γ'.continuous_arc i)))

omit [IsManifold I 1 M] in
/-- The value at the class of a link. -/
theorem arcAngle_of (w : C(M, Circle)) (i : Fin a) (γ : Link I M P c) :
    arcAngle w i (FreeAbelianGroup.of (Quot.mk _ γ)) = pathAngle w (γ.arc i) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The map of a subfamily with one member is the map of that member. -/
theorem apply_singleton {X : Type*} {l : ℕ} {N : Fin l → Set X} {f : Fin l → X → X}
    {F : Finset (Fin l) → X → X} {j : Fin l} (hf : ∀ p, p ∉ N j → f j p = p)
    (hF : ∀ s, ∀ j ∈ s, ∀ p ∈ N j, F s p = f j p) (hF' : ∀ s p, (∀ j ∈ s, p ∉ N j) → F s p = p)
    (p : X) : F {j} p = f j p := by
  by_cases hp : p ∈ N j
  · exact hF {j} j (Finset.mem_singleton_self j) p hp
  · rw [hF' {j} p fun k hk => by rwa [Finset.mem_singleton.1 hk], hf p hp]

omit [IsManifold I 1 M] in
/-- Let the links `R s` be the results of surgery on the subfamilies of a scheme, the surgeries
taking place in disjoint sets.  Then the changes of the angle along an arc add up. -/
theorem pathAngle_surgeries (w : C(M, Circle)) (i : Fin a) {l : ℕ} {γ : Link I M P c}
    {N : Fin l → Set M} {f : Fin l → M → M} {F : Finset (Fin l) → M → M}
    {R : Finset (Fin l) → Link I M P c} (hN : Pairwise fun i j => Disjoint (N i) (N j))
    (hf : ∀ j, ∀ p, p ∉ N j → f j p = p) (hF : ∀ s, ∀ j ∈ s, ∀ p ∈ N j, F s p = f j p)
    (hF' : ∀ s p, (∀ j ∈ s, p ∉ N j) → F s p = p) (hR : ∀ s t, (R s).arc i t = F s (γ.arc i t))
    (s : Finset (Fin l)) : pathAngle w ((R s).arc i) =
      pathAngle w (γ.arc i) + ∑ j ∈ s, (pathAngle w ((R {j}).arc i) - pathAngle w (γ.arc i)) := by
  have hc : ∀ L : Link I M P c, Continuous fun t => w (L.arc i t) := fun L =>
    w.continuous.comp (L.continuous_arc i)
  have hone : ∀ j p, F {j} p = f j p := fun j => apply_singleton (hf j) hF hF'
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (R ∅).arc i = γ.arc i := funext fun t => by
      rw [hR, hF' ∅ _ fun j hj => absurd hj (Finset.notMem_empty j)]
    rw [h0, Finset.sum_empty, add_zero]
  | insert j s hj ih =>
    have key := pathAngle_add_eq (hc (R (insert j s))) (hc γ) (hc (R s)) (hc (R {j})) fun t => by
      rw [hR, hR, hR, hone]
      by_cases hp : γ.arc i t ∈ N j
      · rw [hF _ j (Finset.mem_insert_self j s) _ hp, hF' s _ fun k hk h => Set.disjoint_left.1
          (hN fun e : k = j => hj (e ▸ hk)) h hp, mul_comm]
      · rw [hf j _ hp]
        congr 2
        by_cases hq : ∃ k ∈ s, γ.arc i t ∈ N k
        · obtain ⟨k, hk, hpk⟩ := hq
          rw [hF _ k (Finset.mem_insert_of_mem hk) _ hpk, hF s k hk _ hpk]
        · have hq' : ∀ k ∈ s, γ.arc i t ∉ N k := fun k hk h => hq ⟨k, hk, h⟩
          rw [hF' s _ hq', hF' _ _ fun k hk => ?_]
          rcases Finset.mem_insert.1 hk with rfl | hk
          exacts [hp, hq' k hk]
    rw [Finset.sum_insert hj]
    linarith

/-- **The angle along an arc vanishes on the brackets of the admissible graph schemes of `A`-degree
at least two.** -/
theorem IsSchemeBracket.arcAngle_eq_zero [T2Space M] (w : C(M, Circle)) (i : Fin a) {l : ℕ}
    {γ : Link I M P c} {S : Fin l → GraphClasper o γ.carrier}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : γ.IsSchemeBracket S x) (hk : 2 ≤ ∑ j, (S j).aDegree) : arcAngle w i x = 0 := by
  obtain ⟨N, f, F, R, hN, hS, hF, hF', hR, rfl⟩ := hx
  have key := pathAngle_surgeries w i hN (fun j => (hS j).2.2) hF hF' fun s t => (hR s).1 i t
  obtain ⟨k⟩ : Nonempty (Fin l) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hk
  -- with one member only, its surgery keeps the angle
  have hδ : ∀ j : Fin l, (∀ k, k = j) → pathAngle w ((R {j}).arc i) = pathAngle w (γ.arc i) := by
    intro j hj
    have hs : γ.IsSurgery (S j) (R {j}) := by
      have h : ∀ p, F {j} p = f j p := apply_singleton (fun p hp => (hS j).2.2 p hp) hF hF'
      exact ⟨f j, (hS j).2.1, fun i t => by rw [(hR _).1, h], fun i t => by rw [(hR _).2, h]⟩
    have hdeg : 2 ≤ (S j).aDegree := by
      rwa [Fintype.sum_eq_single j fun k hkj => absurd (hj k) hkj] at hk
    exact ((hs.sameAngle_of_two_le_aDegree hdeg w.continuous i).pathAngle_eq
      (w.continuous.comp (γ.continuous_arc i)) (w.continuous.comp ((R {j}).continuous_arc i))).symm
  rw [map_sum, Finset.sum_congr rfl fun s _ => show _ =
      (-1 : ℤ) ^ (l - s.card) • pathAngle w (γ.arc i) + ∑ j, (-1 : ℤ) ^ (l - s.card) •
        if j ∈ s then pathAngle w ((R {j}).arc i) - pathAngle w (γ.arc i) else 0 by
    rw [map_zsmul, arcAngle_of, key s, smul_add, ← Finset.smul_sum, Finset.sum_ite_mem,
      Finset.univ_inter]]
  rw [Finset.sum_add_distrib, sum_sign_smul_eq_zero k fun _ _ => rfl, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : ∀ k, k = j
  · exact Finset.sum_eq_zero fun s _ => by rw [hδ j hj, sub_self, ite_self, smul_zero]
  · obtain ⟨m, hm⟩ := not_forall.1 hj
    exact sum_sign_smul_eq_zero m fun s _ => by simp [Finset.mem_insert, Ne.symm hm]

end Link

end Clasper
