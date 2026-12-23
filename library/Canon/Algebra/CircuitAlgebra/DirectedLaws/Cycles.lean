import Canon.Algebra.CircuitAlgebra.DirectedLaws.Reindex
import Canon.Algebra.CircuitAlgebra.DirectedLaws.Staged

namespace DirectedCircuitAlgebra.WiringDiagram

section Steps

variable {T U G : Type}

/-- One step of a gluing: a head stays where it is, a glued point moves along the gluing. -/
def gluingStep (F : T ⊕ G ≃ U ⊕ G) : U ⊕ G → U ⊕ G :=
  Sum.elim Sum.inl fun g => F (Sum.inr g)

/-- A glued point moves along the gluing. -/
theorem gluingStep_inr (F : T ⊕ G ≃ U ⊕ G) (g : G) : gluingStep F (Sum.inr g) = F (Sum.inr g) :=
  rfl

/-- A glued point lies on a cycle when no number of steps takes it to a head. -/
def OnCycle (F : T ⊕ G ≃ U ⊕ G) (g : G) : Prop :=
  ∀ k, ((gluingStep F)^[k] (Sum.inr g)).isRight

/-- Steps from a point on a cycle reach points on a cycle. -/
theorem OnCycle.of_iterate {F : T ⊕ G ≃ U ⊕ G} {g g' : G} (h : OnCycle F g) {k : ℕ}
    (hk : (gluingStep F)^[k] (Sum.inr g) = Sum.inr g') : OnCycle F g' := by
  intro m
  have := h (m + k)
  rwa [Function.iterate_add_apply, hk] at this

/-- The step from a point on a cycle is a glued point. -/
theorem OnCycle.step {F : T ⊕ G ≃ U ⊕ G} {g : G} (h : OnCycle F g) :
    ∃ g', F (Sum.inr g) = Sum.inr g' :=
  Sum.isRight_iff.mp (h 1)

/-- Equal numbers of steps from two points on cycles meet only if the points are equal. -/
theorem OnCycle.iterate_injective {F : T ⊕ G ≃ U ⊕ G} {a b : G} (ha : OnCycle F a)
    (hb : OnCycle F b) (k : ℕ)
    (h : (gluingStep F)^[k] (Sum.inr a) = (gluingStep F)^[k] (Sum.inr b)) : a = b := by
  induction k generalizing a b with
  | zero => exact Sum.inr_injective h
  | succ k ih =>
    obtain ⟨a', ha'⟩ := ha.step
    obtain ⟨b', hb'⟩ := hb.step
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, gluingStep_inr, gluingStep_inr,
      ha', hb'] at h
    have := ih (ha.of_iterate (k := 1) ha') (hb.of_iterate (k := 1) hb') h
    exact Sum.inr_injective (F.injective (by rw [ha', hb', this]))

/-- A point on a cycle comes back to itself. -/
theorem OnCycle.periodic [Finite G] {F : T ⊕ G ≃ U ⊕ G} {g : G} (h : OnCycle F g) :
    ∃ p, (gluingStep F)^[p + 1] (Sum.inr g) = Sum.inr g := by
  have key : ∀ {m n : ℕ}, m < n →
      (gluingStep F)^[m] (Sum.inr g) = (gluingStep F)^[n] (Sum.inr g) →
      ∃ p, (gluingStep F)^[p + 1] (Sum.inr g) = Sum.inr g := by
    intro m n hmn he
    obtain ⟨p, rfl⟩ : ∃ p, n = m + (p + 1) := ⟨n - m - 1, by omega⟩
    obtain ⟨g', hg'⟩ := Sum.isRight_iff.mp (h (p + 1))
    rw [Function.iterate_add_apply, hg'] at he
    exact ⟨p, hg'.trans (congrArg Sum.inr (h.iterate_injective (h.of_iterate hg') m he).symm)⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun k => ((gluingStep F)^[k] (Sum.inr g)).getRight (h k)
  have hR : ∀ k, (gluingStep F)^[k] (Sum.inr g) =
      Sum.inr (((gluingStep F)^[k] (Sum.inr g)).getRight (h k)) :=
    fun k => (Sum.inr_getRight _ _).symm
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key hlt ((hR m).trans ((congrArg Sum.inr he).trans (hR n).symm))
  · exact key hlt ((hR n).trans ((congrArg Sum.inr he.symm).trans (hR m).symm))

variable [Fintype G]

/-- On a cycle for the number of glued points is on a cycle for ever. -/
theorem onCycle_iff (F : T ⊕ G ≃ U ⊕ G) (g : G) :
    OnCycle F g ↔ ((gluingStep F)^[Fintype.card G] (Sum.inr g)).isRight :=
  (iterate_card_isRight_iff F _).symm

/-- The classes that `cycleCount` counts: glued points on cycles, up to one step. -/
abbrev Cycles (F : T ⊕ G ≃ U ⊕ G) : Type :=
  Quot fun a b : {g // ((gluingStep F)^[Fintype.card G] (Sum.inr g)).isRight} =>
    F (Sum.inr a.1) = Sum.inr b.1

/-- `cycleCount` counts the classes of cycles. -/
theorem cycleCount_eq_card (F : T ⊕ G ≃ U ⊕ G) : cycleCount F = Nat.card (Cycles F) :=
  rfl

/-- The class of a point on a cycle. -/
def cycleClass (F : T ⊕ G ≃ U ⊕ G) (g : G) (h : OnCycle F g) : Cycles F :=
  Quot.mk _ ⟨g, (onCycle_iff F g).mp h⟩

/-- Every class is the class of a point on a cycle. -/
theorem cycleClass_surjective (F : T ⊕ G ≃ U ⊕ G) (q : Cycles F) :
    ∃ g h, cycleClass F g h = q := by
  induction q using Quot.ind with
  | mk a => exact ⟨a.1, (onCycle_iff F a.1).mpr a.2, rfl⟩

/-- Steps keep the class. -/
theorem cycleClass_eq_of_iterate {F : T ⊕ G ≃ U ⊕ G} {g g' : G} (h : OnCycle F g)
    (h' : OnCycle F g') {k : ℕ} (hk : (gluingStep F)^[k] (Sum.inr g) = Sum.inr g') :
    cycleClass F g h = cycleClass F g' h' := by
  induction k generalizing g with
  | zero =>
    obtain rfl : g = g' := Sum.inr_injective hk
    rfl
  | succ k ih =>
    obtain ⟨g₁, h₁⟩ := h.step
    rw [Function.iterate_succ_apply, gluingStep_inr, h₁] at hk
    exact (Quot.sound h₁ :
      cycleClass F g h = cycleClass F g₁ (h.of_iterate (k := 1) h₁)).trans
      (ih (h.of_iterate (k := 1) h₁) hk)

/-- Two points of one class: some steps carry the first to the second. -/
theorem exists_iterate_of_cycleClass_eq {F : T ⊕ G ≃ U ⊕ G} {g g' : G} {h : OnCycle F g}
    {h' : OnCycle F g'} (he : cycleClass F g h = cycleClass F g' h') :
    ∃ k, (gluingStep F)^[k] (Sum.inr g) = Sum.inr g' := by
  suffices ∀ a b, Relation.EqvGen
      (fun a b : {g // ((gluingStep F)^[Fintype.card G] (Sum.inr g)).isRight} =>
        F (Sum.inr a.1) = Sum.inr b.1) a b →
      ∃ k, (gluingStep F)^[k] (Sum.inr a.1) = Sum.inr b.1 from
    this _ _ (Quot.eqvGen_exact he)
  intro a b hab
  induction hab with
  | rel x y hxy => exact ⟨1, hxy⟩
  | refl x => exact ⟨0, rfl⟩
  | symm x y _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨p, hp⟩ := ((onCycle_iff F x.1).mpr x.2).periodic
    refine ⟨p * k, ?_⟩
    rw [← hk, ← Function.iterate_add_apply, show p * k + k = (p + 1) * k by ring,
      Function.iterate_mul]
    exact Function.iterate_fixed hp k
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁
    obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩

end Steps

section Staged

/-- The re-sorting sends a point of `G₁` to itself. -/
theorem stageEquiv_inr (X G₁ G₂ : Type) (a : G₁) :
    stageEquiv X G₁ G₂ (Sum.inr a) = Sum.inr (Sum.inl a) :=
  rfl

/-- The re-sorting sends a point of `G₂` to itself. -/
theorem stageEquiv_inl_inr (X G₁ G₂ : Type) (b : G₂) :
    stageEquiv X G₁ G₂ (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inr b) :=
  rfl

/-- The re-sorting sends a tail or head to itself. -/
theorem stageEquiv_inl_inl (X G₁ G₂ : Type) (x : X) :
    stageEquiv X G₁ G₂ (Sum.inl (Sum.inl x)) = Sum.inl x :=
  rfl

variable {T U G₁ G₂ : Type} (F : T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂))

/-- The first stage: the gluing `F` with the points of `G₂` among its tails and heads. -/
def stageOne : (T ⊕ G₂) ⊕ G₁ ≃ (U ⊕ G₂) ⊕ G₁ :=
  (stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)

/-- From a point of `G₁`, a step of `F` is a step of the first stage, read back. -/
theorem gluingStep_inr_inl (a : G₁) :
    gluingStep F (Sum.inr (Sum.inl a)) =
      stageEquiv U G₁ G₂ (gluingStep (stageOne F) (Sum.inr a)) := by
  rw [gluingStep_inr, gluingStep_inr]
  exact (stage_apply F (Sum.inr a)).symm

/-- A walk of the first stage that ends at `v` is a run of steps of `F` through points of `G₁`
that ends at `v`, read back. -/
theorem exists_iterate_of_stageOne (n : ℕ) (y : (U ⊕ G₂) ⊕ G₁) (v : U ⊕ G₂)
    (h : (gluingStep (stageOne F))^[n] y = Sum.inl v) :
    ∃ k, (gluingStep F)^[k] (stageEquiv U G₁ G₂ y) = stageEquiv U G₁ G₂ (Sum.inl v) ∧
      ∀ j < k, ∃ a, (gluingStep F)^[j] (stageEquiv U G₁ G₂ y) = Sum.inr (Sum.inl a) := by
  induction n generalizing y with
  | zero => exact ⟨0, by rw [← h]; rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases y with w | a
    · exact ih _ h
    · obtain ⟨k, hk, hj⟩ := ih _ h
      rw [stageEquiv_inr]
      refine ⟨k + 1, ?_, fun j hjk => ?_⟩
      · rw [Function.iterate_succ_apply, gluingStep_inr_inl]
        exact hk
      · rcases j with _ | j
        · exact ⟨a, rfl⟩
        · rw [Function.iterate_succ_apply, gluingStep_inr_inl]
          exact hj j (by omega)

/-- From a point of `G₁` on a cycle of the first stage, steps of `F` are steps of the first
stage, read back. -/
theorem iterate_of_onCycle_stageOne {a : G₁} (h : OnCycle (stageOne F) a) (k : ℕ) :
    (gluingStep F)^[k] (Sum.inr (Sum.inl a)) =
      stageEquiv U G₁ G₂ ((gluingStep (stageOne F))^[k] (Sum.inr a)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a₁, h₁⟩ := h.step
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, gluingStep_inr_inl,
      gluingStep_inr, h₁]
    exact ih (h.of_iterate (k := 1) h₁)

/-- A point of `G₁` on a cycle of the first stage is on a cycle of `F`. -/
theorem onCycle_inl_of_stageOne {a : G₁} (h : OnCycle (stageOne F) a) :
    OnCycle F (Sum.inl a) := by
  intro k
  obtain ⟨a', ha'⟩ := Sum.isRight_iff.mp (h k)
  rw [iterate_of_onCycle_stageOne F h, ha']
  rfl

/-- The walk of the second stage from a point `b` of `G₂` is a run of steps of `F` from `b`
through points of `G₁`, read back. -/
theorem exists_iterate_of_walkEquiv (b : G₂) [Fintype G₁] :
    ∃ k, (gluingStep F)^[k + 1] (Sum.inr (Sum.inr b)) =
        stageEquiv U G₁ G₂ (Sum.inl (walkEquiv (stageOne F) (Sum.inr b))) ∧
      ∀ j < k, ∃ a, (gluingStep F)^[j + 1] (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inl a) := by
  obtain ⟨k, hk, hj⟩ := exists_iterate_of_stageOne F _ _ _
    (Sum.eq_left_iff_getLeft_eq.mpr ⟨walk_ends (stageOne F) (Sum.inr b), rfl⟩ :
      (gluingStep (stageOne F))^[Fintype.card G₁] (stageOne F (Sum.inl (Sum.inr b))) =
        Sum.inl (walkEquiv (stageOne F) (Sum.inr b)))
  have h0 : stageEquiv U G₁ G₂ (stageOne F (Sum.inl (Sum.inr b))) =
      gluingStep F (Sum.inr (Sum.inr b)) :=
    stage_apply F _
  refine ⟨k, ?_, fun j hjk => ?_⟩
  · rw [Function.iterate_succ_apply, ← h0]
    exact hk
  · rw [Function.iterate_succ_apply, ← h0]
    exact hj j hjk

/-- A step of the second stage between points of `G₂` is a run of steps of `F`. -/
theorem exists_iterate_of_walkEquiv_eq [Fintype G₁] {b b' : G₂}
    (h : walkEquiv (stageOne F) (Sum.inr b) = Sum.inr b') :
    ∃ k, (gluingStep F)^[k] (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b') := by
  obtain ⟨k, hk, -⟩ := exists_iterate_of_walkEquiv F b
  rw [h, stageEquiv_inl_inr] at hk
  exact ⟨k + 1, hk⟩

/-- From a point of `G₂` on a cycle of `F`, the walk of the second stage reaches a point of `G₂`
on a cycle of `F`. -/
theorem walkEquiv_stageOne_of_onCycle [Fintype G₁] {b : G₂} (h : OnCycle F (Sum.inr b)) :
    ∃ b', walkEquiv (stageOne F) (Sum.inr b) = Sum.inr b' ∧ OnCycle F (Sum.inr b') := by
  obtain ⟨k, hk, -⟩ := exists_iterate_of_walkEquiv F b
  rcases hv : walkEquiv (stageOne F) (Sum.inr b) with u | b'
  · have := h (k + 1)
    rw [hk, hv, stageEquiv_inl_inl] at this
    simp at this
  · rw [hv, stageEquiv_inl_inr] at hk
    exact ⟨b', rfl, h.of_iterate hk⟩

/-- A point of `G₂` on a cycle of `F` is on a cycle of the second stage. -/
theorem onCycle_walkEquiv_of_onCycle [Fintype G₁] {b : G₂} (h : OnCycle F (Sum.inr b)) :
    OnCycle (walkEquiv (stageOne F)) b := by
  suffices ∀ k, ∃ b', (gluingStep (walkEquiv (stageOne F)))^[k] (Sum.inr b) = Sum.inr b' ∧
      OnCycle F (Sum.inr b') by
    intro k
    obtain ⟨b', hb', -⟩ := this k
    rw [hb']
    rfl
  intro k
  induction k with
  | zero => exact ⟨b, rfl, h⟩
  | succ k ih =>
    obtain ⟨b₁, hb₁, h₁⟩ := ih
    obtain ⟨b₂, hb₂, h₂⟩ := walkEquiv_stageOne_of_onCycle F h₁
    exact ⟨b₂, by rw [Function.iterate_succ_apply', hb₁, gluingStep_inr, hb₂], h₂⟩

/-- From a point of `G₂` on a cycle of the second stage, no step of `F` reaches a head, and the
points of `G₂` that steps of `F` reach are reached by steps of the second stage. -/
theorem iterate_of_onCycle_walkEquiv [Fintype G₁] (k : ℕ) (b : G₂)
    (h : OnCycle (walkEquiv (stageOne F)) b) :
    ((gluingStep F)^[k] (Sum.inr (Sum.inr b))).isRight ∧
      ∀ b', (gluingStep F)^[k] (Sum.inr (Sum.inr b)) = Sum.inr (Sum.inr b') →
        ∃ m, (gluingStep (walkEquiv (stageOne F)))^[m] (Sum.inr b) = Sum.inr b' := by
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
  obtain ⟨b₁, hb₁⟩ := h.step
  obtain ⟨k₁, hk₁, hj⟩ := exists_iterate_of_walkEquiv F b
  rw [hb₁, stageEquiv_inl_inr] at hk₁
  rcases Nat.lt_or_ge k (k₁ + 1) with hlt | hge
  · rcases k with _ | j
    · exact ⟨rfl, fun b' hb' =>
        ⟨0, congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective hb'))⟩⟩
    · obtain ⟨a, ha⟩ := hj j (by omega)
      rw [ha]
      exact ⟨rfl, fun b' hb' => by simp at hb'⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [Nat.add_comm (k₁ + 1) i, Function.iterate_add_apply, hk₁]
    obtain ⟨hr, hm⟩ := ih i (by omega) b₁ (h.of_iterate (k := 1) hb₁)
    refine ⟨hr, fun b' hb' => ?_⟩
    obtain ⟨m, hm'⟩ := hm b' hb'
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, gluingStep_inr, hb₁]; exact hm'⟩

/-- A point of `G₁` on a cycle of the first stage and a point of `G₂` never share a class. -/
theorem cycleClass_inl_ne_inr {a : G₁} (ha : OnCycle (stageOne F) a) {b : G₂}
    (hb : OnCycle F (Sum.inr b)) [Fintype G₁] [Fintype G₂] :
    cycleClass F (Sum.inl a) (onCycle_inl_of_stageOne F ha) ≠ cycleClass F (Sum.inr b) hb := by
  intro he
  obtain ⟨k, hk⟩ := exists_iterate_of_cycleClass_eq he
  obtain ⟨a', ha'⟩ := Sum.isRight_iff.mp (ha k)
  rw [iterate_of_onCycle_stageOne F ha, ha', stageEquiv_inr] at hk
  simp at hk

variable [Fintype G₁] [Fintype G₂]

/-- The cycles through `G₁ ⊕ G₂` are those inside `G₁` and those of the second stage. -/
theorem cycleCount_stageOne :
    cycleCount F = cycleCount (stageOne F) + cycleCount (walkEquiv (stageOne F)) := by
  let Φ : Cycles (stageOne F) ⊕ Cycles (walkEquiv (stageOne F)) → Cycles F :=
    Sum.elim
      (Quot.lift (fun a => cycleClass F (Sum.inl a.1)
          (onCycle_inl_of_stageOne F ((onCycle_iff _ _).mpr a.2)))
        fun a a' h => cycleClass_eq_of_iterate _ _ (k := 1)
          (by rw [Function.iterate_one, gluingStep_inr_inl, gluingStep_inr, h]; rfl))
      (Quot.lift (fun b => cycleClass F (Sum.inr b.1)
          fun k => (iterate_of_onCycle_walkEquiv F k b.1 ((onCycle_iff _ _).mpr b.2)).1)
        fun b b' h => by
          obtain ⟨_, hk⟩ := exists_iterate_of_walkEquiv_eq F h
          exact cycleClass_eq_of_iterate _ _ hk)
  have hinj : Function.Injective Φ := by
    rintro (q | q) (q' | q') he
    · obtain ⟨a, ha, rfl⟩ := cycleClass_surjective _ q
      obtain ⟨a', ha', rfl⟩ := cycleClass_surjective _ q'
      obtain ⟨k, hk⟩ := exists_iterate_of_cycleClass_eq (g := Sum.inl a) (g' := Sum.inl a')
        (h := onCycle_inl_of_stageOne F ha) (h' := onCycle_inl_of_stageOne F ha') he
      rw [iterate_of_onCycle_stageOne F ha, ← stageEquiv_inr U G₁ G₂ a'] at hk
      exact congrArg Sum.inl (cycleClass_eq_of_iterate ha ha' ((stageEquiv U G₁ G₂).injective hk))
    · obtain ⟨a, ha, rfl⟩ := cycleClass_surjective _ q
      obtain ⟨b, hb, rfl⟩ := cycleClass_surjective _ q'
      exact absurd he
        (cycleClass_inl_ne_inr F ha fun k => (iterate_of_onCycle_walkEquiv F k b hb).1)
    · obtain ⟨b, hb, rfl⟩ := cycleClass_surjective _ q
      obtain ⟨a, ha, rfl⟩ := cycleClass_surjective _ q'
      exact absurd he.symm
        (cycleClass_inl_ne_inr F ha fun k => (iterate_of_onCycle_walkEquiv F k b hb).1)
    · obtain ⟨b, hb, rfl⟩ := cycleClass_surjective _ q
      obtain ⟨b', hb', rfl⟩ := cycleClass_surjective _ q'
      obtain ⟨k, hk⟩ := exists_iterate_of_cycleClass_eq (g := Sum.inr b) (g' := Sum.inr b')
        (h := fun k => (iterate_of_onCycle_walkEquiv F k b hb).1)
        (h' := fun k => (iterate_of_onCycle_walkEquiv F k b' hb').1) he
      obtain ⟨m, hm⟩ := (iterate_of_onCycle_walkEquiv F k b hb).2 b' hk
      exact congrArg Sum.inr (cycleClass_eq_of_iterate hb hb' hm)
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨c, hc, rfl⟩ := cycleClass_surjective _ q
    rcases c with a | b
    · rcases hy : (gluingStep (stageOne F))^[Fintype.card G₁] (Sum.inr a) with v | a'
      · obtain ⟨k, hk, -⟩ := exists_iterate_of_stageOne F _ (Sum.inr a) v hy
        rw [stageEquiv_inr] at hk
        rcases v with u | b
        · have := hc k
          rw [hk, stageEquiv_inl_inl] at this
          simp at this
        · rw [stageEquiv_inl_inr] at hk
          have hb := hc.of_iterate hk
          exact ⟨Sum.inr (cycleClass _ b (onCycle_walkEquiv_of_onCycle F hb)),
            (cycleClass_eq_of_iterate hc hb hk).symm⟩
      · exact ⟨Sum.inl (cycleClass _ a ((onCycle_iff _ _).mpr (by rw [hy]; rfl))), rfl⟩
    · exact ⟨Sum.inr (cycleClass _ b (onCycle_walkEquiv_of_onCycle F hc)), rfl⟩
  have := Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩
  rw [Nat.card_sum] at this
  exact this.symm

/-- Sub-lemma A3: the cycles through `G₁ ⊕ G₂` are those inside `G₁` and those of the second
stage. -/
theorem stagedCycles : StagedCycles :=
  fun _ _ _ _ _ _ F => cycleCount_stageOne F

end Staged

/-- A passing bijection beside a gluing adds no cycles: the cycle half of `SpectatorWalk`. -/
theorem cycleCount_sumSpectator {T U G A B : Type} [Fintype G] (F : T ⊕ G ≃ U ⊕ G) (E : A ≃ B) :
    cycleCount (sumSpectator F E) = cycleCount F := by
  have hS : ∀ g, sumSpectator F E (Sum.inr g) = Sum.map Sum.inl _root_.id (F (Sum.inr g)) := by
    intro g
    rcases h : F (Sum.inr g) with u | g' <;> simp [sumSpectator, h]
  have hit : ∀ k x, (gluingStep (sumSpectator F E))^[k] (Sum.map Sum.inl _root_.id x) =
      Sum.map Sum.inl _root_.id ((gluingStep F)^[k] x) := fun k x =>
    (Function.Semiconj.iterate_right (f := Sum.map Sum.inl _root_.id) (fun y => by
      rcases y with u | g
      · rfl
      · exact (hS g).symm) k x).symm
  have hc : ∀ g, OnCycle (sumSpectator F E) g ↔ OnCycle F g := fun g =>
    forall_congr' fun k => by
      rw [show (Sum.inr g : (U ⊕ B) ⊕ G) = Sum.map Sum.inl _root_.id (Sum.inr g) from rfl, hit]
      simp
  unfold cycleCount
  refine Nat.card_congr (Quot.congr (Equiv.subtypeEquiv (Equiv.refl G) fun g =>
    (onCycle_iff _ g).symm.trans ((hc g).trans (onCycle_iff F g))) fun a b => ?_)
  show sumSpectator F E (Sum.inr a.1) = Sum.inr b.1 ↔ F (Sum.inr a.1) = Sum.inr b.1
  rw [hS]
  rcases F (Sum.inr a.1) with u | g <;> simp

/-- Sub-lemma H1: a passing bijection beside a gluing rides along its walks and adds no cycle. -/
theorem spectatorWalk : SpectatorWalk :=
  fun T U G A B _ F E => ⟨spectatorWalk_arc T U G A B F E, cycleCount_sumSpectator F E⟩

/-- Gluings side by side add up their cycles: the cycle half of `SigmaFamilyWalk`. -/
theorem cycleCount_sigmaGlue {J : Type} [Fintype J] {T U G : J → Type} [∀ j, Fintype (G j)]
    (F : ∀ j, T j ⊕ G j ≃ U j ⊕ G j) :
    cycleCount (sigmaGlue F) = ∑ j, cycleCount (F j) := by
  have hS : ∀ j g, sigmaGlue F (Sum.inr ⟨j, g⟩) =
      Sum.map (Sigma.mk j) (Sigma.mk j) (F j (Sum.inr g)) := by
    intro j g
    rcases h : F j (Sum.inr g) with u | g' <;> simp [sigmaGlue, Equiv.sigmaSumDistrib, Sigma.map, h]
  have hit : ∀ j k x, (gluingStep (sigmaGlue F))^[k] (Sum.map (Sigma.mk j) (Sigma.mk j) x) =
      Sum.map (Sigma.mk j) (Sigma.mk j) ((gluingStep (F j))^[k] x) := fun j k x =>
    (Function.Semiconj.iterate_right (f := Sum.map (Sigma.mk j) (Sigma.mk j)) (fun y => by
      rcases y with u | g
      · rfl
      · exact (hS j g).symm) k x).symm
  have hmk : ∀ j (g : G j), (Sum.inr ⟨j, g⟩ : (Σ j, U j) ⊕ (Σ j, G j)) =
      Sum.map (Sigma.mk j) (Sigma.mk j) (Sum.inr g) := fun _ _ => rfl
  have hc : ∀ j g, OnCycle (sigmaGlue F) ⟨j, g⟩ ↔ OnCycle (F j) g := fun j g =>
    forall_congr' fun k => by
      rw [hmk, hit]
      simp
  let Φ : (Σ j, Cycles (F j)) → Cycles (sigmaGlue F) := fun p =>
    Quot.lift (fun a => cycleClass (sigmaGlue F) ⟨p.1, a.1⟩
        ((hc _ _).mpr ((onCycle_iff _ _).mpr a.2)))
      (fun a b h => cycleClass_eq_of_iterate _ _ (k := 1)
        (by rw [Function.iterate_one, gluingStep_inr, hS, h]; rfl)) p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨j, q⟩ ⟨j', q'⟩ he
    obtain ⟨g, hg, rfl⟩ := cycleClass_surjective _ q
    obtain ⟨g', hg', rfl⟩ := cycleClass_surjective _ q'
    obtain ⟨k, hk⟩ := exists_iterate_of_cycleClass_eq (F := sigmaGlue F) (g := ⟨j, g⟩)
      (g' := ⟨j', g'⟩) he
    obtain ⟨g'', hg''⟩ := Sum.isRight_iff.mp (hg k)
    rw [hmk, hit, hg''] at hk
    simp only [Sum.map_inr, Sum.inr.injEq, Sigma.mk.injEq] at hk
    obtain ⟨rfl, hh⟩ := hk
    obtain rfl := eq_of_heq hh
    exact congrArg (Sigma.mk j) (cycleClass_eq_of_iterate hg hg' hg'')
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨⟨j, g⟩, hg, rfl⟩ := cycleClass_surjective _ q
    exact ⟨⟨j, cycleClass (F j) g ((hc j g).mp hg)⟩, rfl⟩
  rw [cycleCount_eq_card, ← Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_sigma]
  rfl

/-- Sub-lemma H2: gluings side by side walk side by side, and their cycles add up. -/
theorem sigmaFamilyWalk : SigmaFamilyWalk :=
  fun J _ T U G _ F => ⟨sigmaFamilyWalk_arc J T U G F, cycleCount_sigmaGlue F⟩

end DirectedCircuitAlgebra.WiringDiagram
