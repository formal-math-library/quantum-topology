import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.LMO.GlueGraft
import Mathlib.Data.Set.Card

/-!
# Closed circles of a gluing, and their behaviour under gluing in stages

The circles without vertices that arise when the legs of a graph are glued are the classes of
joined half-edges that contain no half-edge left alone by the gluing. In this form their number
is additive when a gluing is done in two stages, and for a disjoint union.

## Main definitions

* `FiniteTypeFoundations.joinClass`: the half-edges joined to a given one.
* `FiniteTypeFoundations.loopClasses`: the classes without a free half-edge.

## Main results

* `FiniteTypeFoundations.glueLoops_eq_ncard_loopClasses`.
* `FiniteTypeFoundations.glueLoops_two_stage`, `glueLoops_sum`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram

section classes

variable {V L : Type*} (D : Diagram V L) (m : L → L)

/-- The half-edges joined to `z` by chains of edges and glued legs. -/
def joinClass (z : HalfEdge V L) : Set (HalfEdge V L) :=
  {y | D.Reach m z y}

/-- A half-edge from which no half-edge left alone by the gluing can be reached. -/
def OnCircle (z : HalfEdge V L) : Prop :=
  ∀ y, D.Reach m z y → legMap m y ≠ y

/-- The classes of joined half-edges that form closed circles. -/
def loopClasses : Set (Set (HalfEdge V L)) :=
  {C | ∃ z, OnCircle D m z ∧ C = joinClass D m z}

variable {D m}

/-- A half-edge lies in its class. -/
theorem mem_joinClass_self (z : HalfEdge V L) : z ∈ joinClass D m z :=
  Reach.refl D m z

/-- A half-edge on a circle is a leg. -/
theorem OnCircle.exists_leg {z : HalfEdge V L} (h : OnCircle D m z) : ∃ l, z = Sum.inr l := by
  rcases z with a | l
  · exact absurd (legMap_inl m a) (h _ (Reach.refl D m _))
  · exact ⟨l, rfl⟩

/-- What is joined to a half-edge on a circle is on a circle. -/
theorem OnCircle.of_reach {z y : HalfEdge V L} (h : OnCircle D m z) (hy : D.Reach m z y) :
    OnCircle D m y :=
  fun _ hw => h _ (hy.trans hw)

/-- Joined half-edges have the same class. -/
theorem joinClass_eq_of_reach (hm : ∀ l, m (m l) = l) {z y : HalfEdge V L}
    (h : D.Reach m z y) : joinClass D m y = joinClass D m z :=
  Set.ext fun _ => ⟨fun hw => h.trans hw, fun hw => (h.symm hm).trans hw⟩

/-- Half-edges with the same class are joined. -/
theorem reach_of_joinClass_eq {z y : HalfEdge V L} (h : joinClass D m z = joinClass D m y) :
    D.Reach m z y :=
  show y ∈ joinClass D m z from h ▸ mem_joinClass_self y

/-- The orbit description of a class: a half-edge joined to `z` is a power of the rotation
applied to `z` or to its image under the gluing. -/
theorem exists_zpow_of_reach {γ : Equiv.Perm (HalfEdge V L)} (hγ : ∀ z, γ z = legMap m z)
    (hm : ∀ l, m (m l) = l) {z y : HalfEdge V L} (h : D.Reach m z y) :
    ∃ i : ℤ, y = ((D.pair * γ) ^ i) z ∨ y = γ (((D.pair * γ) ^ i) z) := by
  have hγγ : ∀ x, γ (γ x) = x := fun x => by rw [hγ, hγ, legMap_legMap hm]
  induction h with
  | refl => exact ⟨0, Or.inl rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨i, rfl | rfl⟩ := ih
    · rcases hbc with rfl | rfl
      · refine ⟨i - 1, Or.inr ?_⟩
        have h1 : ((D.pair * γ) ^ i) z = D.pair (γ (((D.pair * γ) ^ (i - 1)) z)) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add,
            add_sub_cancel]
        rw [h1, D.pair_pair]
      · exact ⟨i, Or.inr (hγ _).symm⟩
    · rcases hbc with rfl | rfl
      · refine ⟨1 + i, Or.inl ?_⟩
        rw [zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      · exact ⟨i, Or.inl (by rw [← hγ, hγγ])⟩

/-- A power of the rotation is joined to its start. -/
theorem reach_zpow {γ : Equiv.Perm (HalfEdge V L)} (hγ : ∀ z, γ z = legMap m z)
    (hm : ∀ l, m (m l) = l) (i : ℤ) (z : HalfEdge V L) :
    D.Reach m z (((D.pair * γ) ^ i) z) := by
  have hpos : ∀ (k : ℕ) (x : HalfEdge V L), D.Reach m x (((D.pair * γ) ^ k) x) := by
    intro k
    induction k with
    | zero => exact fun x => Reach.refl D m x
    | succ k ih =>
      intro x
      refine (ih x).trans ?_
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hγ]
      exact (reach_legMap D m _).trans (reach_pair D m _)
  rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hpos k z
  · refine Reach.symm hm ?_
    have h := hpos k (((D.pair * γ) ^ (-(k : ℤ))) z)
    rwa [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h

variable [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V]

/-- The chain from a leg ends exactly when the leg is not on a circle. -/
theorem onCircle_iff_chase (hm : ∀ l, m (m l) = l) (z : HalfEdge V L) :
    OnCircle D m z ↔
      legMap m (D.chase m (Fintype.card L) z) ≠ D.chase m (Fintype.card L) z := by
  constructor
  · exact fun h => h _ (reach_chase D m _ _)
  · intro h y hy hfix
    have hγ : ∀ z, (Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm)) z
        = legMap m z := fun z => rfl
    obtain ⟨n, hn⟩ := ((hy.symm hm).sameCycle hγ hm hfix).symm.exists_nat_pow_eq
    obtain ⟨n', hn'⟩ := D.exists_chase_fixed_of_iterate m n z (by
      have hiter : (fun w => D.pair (legMap m w))^[n] z = y := by
        rw [← hn, ← Equiv.Perm.iterate_eq_pow]
        rfl
      rw [hiter]
      exact hfix)
    exact h (D.chase_card_fixed_of_exists (Function.LeftInverse.injective hm) _ ⟨n', hn'⟩)

/-- The legs on the circle of a leg are the legs joined to it. -/
theorem mem_chainLegs_iff (hm : ∀ l, m (m l) = l) {l : L}
    (hl : OnCircle D m (Sum.inr l)) (l' : L) :
    l' ∈ D.chainLegs m l ↔ D.Reach m (Sum.inr l) (Sum.inr l') := by
  set γ : Equiv.Perm (HalfEdge V L) :=
    Function.Involutive.toPerm (legMap m) (legMap_legMap (V := V) hm) with hγdef
  have hγ : ∀ z, γ z = legMap m z := fun z => rfl
  have hiter : ∀ i : ℕ, (fun z => D.pair (legMap m z))^[i] (Sum.inr l) =
      ((D.pair * γ) ^ i) (Sum.inr l) := fun i => by
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  have hmem : l' ∈ D.chainLegs m l ↔ ∃ i < Fintype.card L,
      ((D.pair * γ) ^ i) (Sum.inr l) = Sum.inr l' ∨
        γ (((D.pair * γ) ^ i) (Sum.inr l)) = Sum.inr l' := by
    simp only [chainLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, hiter]
    refine exists_congr fun i => and_congr_right fun _ => or_congr Iff.rfl ?_
    rw [hγ]
    constructor
    · intro h
      rw [h, legMap_inr, hm]
    · intro h
      rw [← legMap_inr m, ← h, legMap_legMap hm]
  rw [hmem]
  constructor
  · rintro ⟨i, -, h | h⟩
    · rw [← h, ← zpow_natCast]
      exact reach_zpow hγ hm _ _
    · rw [← h, hγ, ← zpow_natCast]
      exact (reach_zpow hγ hm _ _).trans (reach_legMap D m _)
  · intro h
    have : Finite (HalfEdge V L) := inferInstance
    obtain ⟨i, hi⟩ := exists_zpow_of_reach hγ hm h
    have hcyc : (D.pair * γ).SameCycle (Sum.inr l) (((D.pair * γ) ^ i) (Sum.inr l)) := ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hcyc.exists_nat_pow_eq
    have hlegs : ∀ k : ℕ, ∃ l₁, ((D.pair * γ) ^ k) (Sum.inr l) = Sum.inr l₁ := fun k =>
      (hl.of_reach (by rw [← zpow_natCast]; exact reach_zpow hγ hm _ _)).exists_leg
    have hP : Function.minimalPeriod (⇑(D.pair * γ)) (Sum.inr l) ≤ Fintype.card L := by
      choose f hf using hlegs
      have hinj : Set.InjOn f
          (Set.Iio (Function.minimalPeriod (⇑(D.pair * γ)) (Sum.inr l))) := by
        intro a ha b hb hab
        refine (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (f := ⇑(D.pair * γ)) (x := (Sum.inr l : HalfEdge V L)) ha hb).mp ?_
        rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow, hf, hf, hab]
      simpa using Finset.card_le_card_of_injOn f
        (s := Finset.range (Function.minimalPeriod (⇑(D.pair * γ)) (Sum.inr l)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (by simpa using hinj)
    have hpos : 0 < Function.minimalPeriod (⇑(D.pair * γ)) (Sum.inr l) :=
      HalfTurn.minimalPeriod_pos _ _
    refine ⟨n % Function.minimalPeriod (⇑(D.pair * γ)) (Sum.inr l),
      lt_of_lt_of_le (Nat.mod_lt _ hpos) hP, ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
      Equiv.Perm.iterate_eq_pow, hn]
    exact hi.imp Eq.symm Eq.symm

/-- **The circles are the classes without a free half-edge.** -/
theorem glueLoops_eq_ncard_loopClasses (hm : ∀ l, m (m l) = l) :
    D.glueLoops m = (loopClasses D m).ncard := by
  classical
  unfold glueLoops
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun s _ => {y : HalfEdge V L | ∃ l ∈ s, y = Sum.inr l}) ?_ ?_ ?_
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hs
    have hl' : OnCircle D m (Sum.inr l) :=
      (onCircle_iff_chase hm _).mpr (Finset.mem_filter.mp hl).2
    refine ⟨Sum.inr l, hl', Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨l', hl'', rfl⟩
      exact (mem_chainLegs_iff hm hl' l').mp hl''
    · intro hy
      obtain ⟨l', rfl⟩ := (hl'.of_reach hy).exists_leg
      exact ⟨l', (mem_chainLegs_iff hm hl' l').mpr hy, rfl⟩
  · intro s t _ _ h
    ext l
    have := congrArg (fun C : Set (HalfEdge V L) => Sum.inr l ∈ C) h
    simpa using this
  · rintro C ⟨z, hz, rfl⟩
    obtain ⟨l, rfl⟩ := hz.exists_leg
    refine ⟨D.chainLegs m l, Finset.mem_image.mpr
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (onCircle_iff_chase hm _).mp hz⟩, rfl⟩,
      Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨l', hl', rfl⟩
      exact (mem_chainLegs_iff hm hz l').mp hl'
    · intro hy
      obtain ⟨l', rfl⟩ := (hz.of_reach hy).exists_leg
      exact ⟨l', (mem_chainLegs_iff hm hz l').mpr hy, rfl⟩

end classes

section twoStage

variable {V L V' L' : Type*} [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V]
  [DecidableEq V'] [DecidableEq L'] [Fintype L'] [Finite V']
  (G : Diagram V L) (G' : Diagram V' L') {m m₂ : L → L} {m' : L' → L'}
  (hm : ∀ l, m (m l) = l) (hm₂ : ∀ l, m₂ (m₂ l) = l) (hm' : ∀ l, m' (m' l) = l)
  (hsub : ∀ l, m₂ l = l ∨ m₂ l = m l)
  (j : HalfEdge V' L' → HalfEdge V L) (hj : Function.Injective j)
  (hfix : ∀ a, legMap m₂ (j a) = j a)
  (hsurj : ∀ z, legMap m₂ z = z → ∃ a, j a = z)
  (hpair : ∀ a, j (G'.pair a) = G.glueEnd m₂ (j a))
  (hleg : ∀ a, j (legMap m' a) = legMap m (j a))

omit [DecidableEq V'] [DecidableEq L'] [Fintype L'] [Finite V'] in
include hm₂ hm' hsub hj hfix hsurj hpair hleg in
/-- Half-edges of the glued graph that are joined in the original graph are joined in it. -/
theorem reach_of_reach_two_stage {a b : HalfEdge V' L'} (h : G.Reach m (j a) (j b)) :
    G'.Reach m' a b := by
  have hends : ∀ b c : HalfEdge V' L', G.Reach m₂ (j c) (j b) → G'.Reach m' b c := by
    intro b c hcb
    rcases eq_or_ne b c with rfl | hne
    · exact Reach.refl G' m' _
    · have h1 := G.glueEnd_eq_of_reach hm₂ (hfix c) (hfix b) (fun h => hne (hj h)) hcb
      rw [← hpair] at h1
      rw [← hj h1]
      exact (reach_pair G' m' c).symm hm'
  have key : ∀ w, G.Reach m (j a) w → ∃ b, G.Reach m₂ w (j b) ∧ G'.Reach m' a b := by
    intro w hw
    induction hw with
    | refl => exact ⟨_, Reach.refl G m₂ _, Reach.refl G' m' _⟩
    | @tail w w' _ hww' ih =>
      obtain ⟨b, hwb, hab⟩ := ih
      rcases hww' with rfl | rfl
      · exact ⟨b, ((reach_pair G m₂ w).symm hm₂).trans hwb, hab⟩
      · by_cases hw2 : legMap m₂ w = w
        · obtain ⟨c, rfl⟩ := hsurj w hw2
          refine ⟨legMap m' c, ?_, hab.trans ((hends b c hwb).trans (reach_legMap G' m' c))⟩
          rw [hleg]
          exact Reach.refl G m₂ _
        · rw [legMap_eq_of_sub_of_ne hsub hw2]
          exact ⟨b, ((reach_legMap G m₂ w).symm hm₂).trans hwb, hab⟩
  obtain ⟨c, hc, hac⟩ := key _ h
  exact hac.trans (hends c b hc)

omit [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V] in
include hsub in
/-- On a circle of the first stage the two gluings join the same half-edges. -/
theorem reach_of_onCircle_sub {z y : HalfEdge V L} (hz : OnCircle G m₂ z)
    (h : G.Reach m z y) : G.Reach m₂ z y := by
  induction h with
  | refl => exact Reach.refl G m₂ _
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (reach_pair G m₂ b)
    · rw [legMap_eq_of_sub_of_ne hsub (hz b ih)]
      exact ih.trans (reach_legMap G m₂ b)

omit [DecidableEq V'] [DecidableEq L'] [Fintype L'] [Finite V'] in
include hm hm₂ hm' hsub hj hfix hsurj hpair hleg in
/-- The circles of a gluing at once are those of the first stage and those of the second. -/
theorem loopClasses_two_stage :
    loopClasses G m = loopClasses G m₂ ∪
      (fun S : Set (HalfEdge V' L') => {y | ∃ a ∈ S, G.Reach m (j a) y}) '' loopClasses G' m' := by
  have hclass : ∀ a : HalfEdge V' L',
      {y | ∃ a' ∈ joinClass G' m' a, G.Reach m (j a') y} = joinClass G m (j a) := by
    intro a
    ext y
    constructor
    · rintro ⟨a', ha', hy⟩
      exact (reach_two_stage G G' hsub j hpair hleg ha').trans hy
    · exact fun hy => ⟨a, mem_joinClass_self a, hy⟩
  apply Set.ext
  intro C
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases h2 : OnCircle G m₂ z
    · exact Or.inl ⟨z, h2, Set.ext fun y =>
        ⟨reach_of_onCircle_sub G hsub h2, fun hy => Reach.mono hsub hy⟩⟩
    · simp only [OnCircle, not_forall, not_not, exists_prop] at h2
      obtain ⟨y, hzy, hy⟩ := h2
      obtain ⟨a, rfl⟩ := hsurj y hy
      have hja : joinClass G m (j a) = joinClass G m z :=
        joinClass_eq_of_reach hm (hzy.mono hsub)
      refine Or.inr ⟨joinClass G' m' a, ⟨a, fun b hab hb => ?_, rfl⟩,
        (hclass a).trans hja⟩
      refine hz (j b) ((hzy.mono hsub).trans (reach_two_stage G G' hsub j hpair hleg hab)) ?_
      rw [← hleg, hb]
  · rintro (⟨z, hz, rfl⟩ | ⟨S, ⟨a, ha, rfl⟩, rfl⟩)
    · refine ⟨z, fun y hy hfixed => ?_, Set.ext fun y =>
        ⟨fun hy => Reach.mono hsub hy, reach_of_onCircle_sub G hsub hz⟩⟩
      exact hz y (reach_of_onCircle_sub G hsub hz hy) (legMap_eq_self_of_sub hsub hfixed)
    · refine ⟨j a, fun y hy hfixed => ?_, hclass a⟩
      obtain ⟨b, rfl⟩ := hsurj y (legMap_eq_self_of_sub hsub hfixed)
      refine ha b (reach_of_reach_two_stage G G' hm₂ hm' hsub j hj hfix hsurj hpair hleg hy) ?_
      exact hj (by rw [hleg, hfixed])

include hm hm₂ hm' hsub hj hfix hsurj hpair hleg in
/-- **The number of circles is additive in two stages.** -/
theorem glueLoops_two_stage : G.glueLoops m = G.glueLoops m₂ + G'.glueLoops m' := by
  rw [glueLoops_eq_ncard_loopClasses hm, glueLoops_eq_ncard_loopClasses hm₂,
    glueLoops_eq_ncard_loopClasses hm',
    loopClasses_two_stage G G' hm hm₂ hm' hsub j hj hfix hsurj hpair hleg,
    Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.InjOn.ncard_image]
  · rintro S ⟨a, ha, rfl⟩ T ⟨b, hb, rfl⟩ h
    have h' : j b ∈ {y | ∃ a' ∈ joinClass G' m' a, G.Reach m (j a') y} := by
      rw [show {y | ∃ a' ∈ joinClass G' m' a, G.Reach m (j a') y} = _ from h]
      exact ⟨b, mem_joinClass_self b, Reach.refl G m _⟩
    obtain ⟨a', ha', hab⟩ := h'
    exact (joinClass_eq_of_reach hm' (Reach.trans ha'
      (reach_of_reach_two_stage G G' hm₂ hm' hsub j hj hfix hsurj hpair hleg hab))).symm
  · rw [Set.disjoint_left]
    rintro C ⟨z, hz, rfl⟩ ⟨S, ⟨a, -, rfl⟩, h⟩
    have h' : j a ∈ joinClass G m₂ z := by
      rw [← h]
      exact ⟨a, mem_joinClass_self a, Reach.refl G m _⟩
    exact hz _ h' (hfix a)

end twoStage

section sum

variable {V W L M : Type*} (D : Diagram V L) (E : Diagram W M) (m : L → L) (n : M → M)

/-- A class of the first side of a disjoint union is a class of that side. -/
theorem reach_sum_inl_iff (x : HalfEdge V L) (y : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (D.sum E).Reach (Sum.map m n) (sumEquiv V W L M (Sum.inl x)) y ↔
      ∃ x', y = sumEquiv V W L M (Sum.inl x') ∧ D.Reach m x x' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, rfl, Reach.refl D m x⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x', rfl, hx'⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨D.pair x', sum_pair_inl D E x', hx'.trans (reach_pair D m x')⟩
      · exact ⟨legMap m x', by rcases x' with a | l <;> rfl, hx'.trans (reach_legMap D m x')⟩
  · rintro ⟨x', rfl, h⟩
    induction h with
    | refl => exact Reach.refl _ _ _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | rfl
      · rw [← sum_pair_inl D E b]
        exact reach_pair _ _ _
      · refine Relation.ReflTransGen.single (Or.inr ?_)
        rcases b with a | l <;> rfl

/-- A class of the second side of a disjoint union is a class of that side. -/
theorem reach_sum_inr_iff (x : HalfEdge W M) (y : HalfEdge (V ⊕ W) (L ⊕ M)) :
    (D.sum E).Reach (Sum.map m n) (sumEquiv V W L M (Sum.inr x)) y ↔
      ∃ x', y = sumEquiv V W L M (Sum.inr x') ∧ E.Reach n x x' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, rfl, Reach.refl E n x⟩
    | @tail b c _ hbc ih =>
      obtain ⟨x', rfl, hx'⟩ := ih
      rcases hbc with rfl | rfl
      · exact ⟨E.pair x', sum_pair_inr D E x', hx'.trans (reach_pair E n x')⟩
      · exact ⟨legMap n x', by rcases x' with a | l <;> rfl, hx'.trans (reach_legMap E n x')⟩
  · rintro ⟨x', rfl, h⟩
    induction h with
    | refl => exact Reach.refl _ _ _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with rfl | rfl
      · rw [← sum_pair_inr D E b]
        exact reach_pair _ _ _
      · refine Relation.ReflTransGen.single (Or.inr ?_)
        rcases b with a | l <;> rfl

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype M]
  [Finite V] [Finite W]

/-- **The circles of a disjoint union glued side by side.** -/
theorem glueLoops_sum (hm : ∀ l, m (m l) = l) (hn : ∀ l, n (n l) = l) :
    (D.sum E).glueLoops (Sum.map m n) = D.glueLoops m + E.glueLoops n := by
  have hmn : ∀ l, Sum.map m n (Sum.map m n l) = l := by
    rintro (l | l) <;> simp [hm, hn]
  rw [glueLoops_eq_ncard_loopClasses hm, glueLoops_eq_ncard_loopClasses hn,
    glueLoops_eq_ncard_loopClasses hmn]
  set i₁ : HalfEdge V L → HalfEdge (V ⊕ W) (L ⊕ M) := fun x => sumEquiv V W L M (Sum.inl x)
  set i₂ : HalfEdge W M → HalfEdge (V ⊕ W) (L ⊕ M) := fun x => sumEquiv V W L M (Sum.inr x)
  have hi₁ : Function.Injective i₁ := (sumEquiv V W L M).injective.comp Sum.inl_injective
  have hi₂ : Function.Injective i₂ := (sumEquiv V W L M).injective.comp Sum.inr_injective
  have hc₁ : ∀ x, joinClass (D.sum E) (Sum.map m n) (i₁ x) = i₁ '' joinClass D m x := fun x =>
    Set.ext fun y => (reach_sum_inl_iff D E m n x y).trans
      ⟨fun ⟨x', h, h'⟩ => ⟨x', h', h.symm⟩, fun ⟨x', h', h⟩ => ⟨x', h.symm, h'⟩⟩
  have hc₂ : ∀ x, joinClass (D.sum E) (Sum.map m n) (i₂ x) = i₂ '' joinClass E n x := fun x =>
    Set.ext fun y => (reach_sum_inr_iff D E m n x y).trans
      ⟨fun ⟨x', h, h'⟩ => ⟨x', h', h.symm⟩, fun ⟨x', h', h⟩ => ⟨x', h.symm, h'⟩⟩
  have hl₁ : ∀ x, legMap (Sum.map m n) (i₁ x) = i₁ (legMap m x) := by rintro (a | l) <;> rfl
  have hl₂ : ∀ x, legMap (Sum.map m n) (i₂ x) = i₂ (legMap n x) := by rintro (a | l) <;> rfl
  have ho₁ : ∀ x, OnCircle (D.sum E) (Sum.map m n) (i₁ x) ↔ OnCircle D m x := fun x => by
    refine ⟨fun h y hy he => h (i₁ y) ((reach_sum_inl_iff D E m n x _).mpr ⟨y, rfl, hy⟩)
      (by rw [hl₁, he]), fun h y hy he => ?_⟩
    obtain ⟨x', rfl, hx'⟩ := (reach_sum_inl_iff D E m n x y).mp hy
    exact h x' hx' (hi₁ ((hl₁ x').symm.trans he))
  have ho₂ : ∀ x, OnCircle (D.sum E) (Sum.map m n) (i₂ x) ↔ OnCircle E n x := fun x => by
    refine ⟨fun h y hy he => h (i₂ y) ((reach_sum_inr_iff D E m n x _).mpr ⟨y, rfl, hy⟩)
      (by rw [hl₂, he]), fun h y hy he => ?_⟩
    obtain ⟨x', rfl, hx'⟩ := (reach_sum_inr_iff D E m n x y).mp hy
    exact h x' hx' (hi₂ ((hl₂ x').symm.trans he))
  have hset : loopClasses (D.sum E) (Sum.map m n) =
      Set.image i₁ '' loopClasses D m ∪ Set.image i₂ '' loopClasses E n := by
    apply Set.ext
    intro C
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x | x, rfl⟩ := (sumEquiv V W L M).surjective z
      · exact Or.inl ⟨_, ⟨x, (ho₁ x).mp hz, rfl⟩, (hc₁ x).symm⟩
      · exact Or.inr ⟨_, ⟨x, (ho₂ x).mp hz, rfl⟩, (hc₂ x).symm⟩
    · rintro (⟨S, ⟨x, hx, rfl⟩, rfl⟩ | ⟨S, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨i₁ x, (ho₁ x).mpr hx, (hc₁ x).symm⟩
      · exact ⟨i₂ x, (ho₂ x).mpr hx, (hc₂ x).symm⟩
  rw [hset, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr hi₁),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr hi₂)]
  rw [Set.disjoint_left]
  rintro C ⟨S, ⟨x, -, rfl⟩, rfl⟩ ⟨T, ⟨y, -, rfl⟩, h⟩
  obtain ⟨w, -, hw⟩ : i₁ x ∈ i₂ '' joinClass E n y :=
    h ▸ ⟨x, mem_joinClass_self x, rfl⟩
  exact Sum.inl_ne_inr ((sumEquiv V W L M).injective hw).symm

end sum

end FiniteTypeFoundations

end
