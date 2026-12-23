/-
Amalgamation of indexed pieces, class by class.
-/
import Canon.Other.Proofs.LinkHomology.BarNatan.Gluing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Amalgamation of indexed pieces

Pieces are indexed by a finite type with a relation whose related pieces share an atom, and pieces
that share an atom lie in one class of the relation.  Gluing them gives one component for each
class, the sum of its pieces.

## Main result

* `Canon.BarNatan.amalgamate_map_univ`.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan

open ComponentData

variable {A ι : Type*} [DecidableEq A]

/-- The glued components are sums of non-empty groups of pieces. -/
theorem exists_grouping_ne_zero (X : Multiset (ComponentData A)) :
    ∃ D : Multiset (Multiset (ComponentData A)), D.join = X ∧
      amalgamate X = D.map Multiset.sum ∧ ∀ P ∈ D, P ≠ 0 := by
  induction X using Multiset.induction with
  | empty => exact ⟨0, by simp [amalgamate]⟩
  | cons p X ih =>
    obtain ⟨D, hjoin, hsum, hne⟩ := ih
    refine ⟨(p ::ₘ (D.filter fun P => Meets p P.sum).join) ::ₘ
      D.filter (fun P => ¬Meets p P.sum), ?_, ?_, ?_⟩
    · rw [Multiset.join_cons, Multiset.cons_add, ← Multiset.join_add, Multiset.filter_add_not,
        hjoin]
    · simp only [amalgamate] at hsum ⊢
      rw [Multiset.foldr_cons, hsum, insertComponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.sum_join, Multiset.filter_map, Multiset.filter_map]
      simp only [Function.comp_def]
    · intro P hP
      rcases Multiset.mem_cons.1 hP with rfl | hP
      · exact Multiset.cons_ne_zero
      · exact hne P (Multiset.mem_of_mem_filter hP)

/-- Linked pieces glue to one component. -/
theorem amalgamate_eq_singleton {X : Multiset (ComponentData A)} {p₀ : ComponentData A}
    (h₀ : p₀ ∈ X)
    (hX : ∀ p ∈ X, Relation.EqvGen (fun a b => a ∈ X ∧ b ∈ X ∧ Meets a b) p₀ p)
    (hne : ∀ p ∈ X, p.boundary.Nonempty) : amalgamate X = {X.sum} := by
  obtain ⟨D, hjoin, hsum, hD⟩ := exists_grouping_ne_zero X
  have hgroup : ∀ p ∈ X, ∃ P ∈ D, p ∈ P := fun p hp => Multiset.mem_join.1 (hjoin ▸ hp)
  have hsub : ∀ {p : ComponentData A} {P : Multiset (ComponentData A)}, p ∈ P →
      ∀ a ∈ p.boundary, a ∈ P.sum.boundary :=
    fun hp a ha => mem_boundary_sum.2 ⟨_, hp, ha⟩
  have huniq : ∀ {P Q : Multiset (ComponentData A)} {a}, P ∈ D → Q ∈ D → a ∈ P.sum.boundary →
      a ∈ Q.sum.boundary → P = Q := by
    intro P Q a hP hQ ha hb
    by_contra hne'
    obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hP
    have h := isSeparated_amalgamate X a
    rw [hsum, Multiset.map_cons, Multiset.countP_cons, if_pos ha] at h
    have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary)
      (Multiset.mem_map_of_mem Multiset.sum
        ((Multiset.mem_cons.1 hQ).resolve_left (Ne.symm hne'))) hb
    omega
  obtain ⟨P₀, hP₀, hp₀⟩ := hgroup p₀ h₀
  have step : ∀ p q, Relation.EqvGen (fun a b => a ∈ X ∧ b ∈ X ∧ Meets a b) p q →
      ((∀ P ∈ D, p ∈ P → P = P₀) ↔ ∀ P ∈ D, q ∈ P → P = P₀) := by
    intro p q h
    induction h with
    | rel a b hab =>
      obtain ⟨ha, hb, hm⟩ := hab
      obtain ⟨x, hxa, hxb⟩ := meets_iff.1 hm
      obtain ⟨P, hP, haP⟩ := hgroup a ha
      obtain ⟨Q, hQ, hbQ⟩ := hgroup b hb
      constructor
      · intro h R hR hbR
        rw [← huniq hP hR (hsub haP x hxa) (hsub hbR x hxb)]
        exact h P hP haP
      · intro h R hR haR
        rw [huniq hR hQ (hsub haR x hxa) (hsub hbQ x hxb)]
        exact h Q hQ hbQ
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hall : ∀ P ∈ D, P = P₀ := by
    intro P hP
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (hD P hP)
    have hpX : p ∈ X := hjoin ▸ Multiset.mem_join.2 ⟨P, hP, hp⟩
    refine (step p₀ p (hX p hpX)).1 (fun Q hQ hQp => ?_) P hP hp
    obtain ⟨a, ha⟩ := hne p₀ h₀
    exact huniq hQ hP₀ (hsub hQp a ha) (hsub hp₀ a ha)
  have hcard : D.card = 1 := by
    refine le_antisymm ?_ (Multiset.card_pos_iff_exists_mem.2 ⟨_, hP₀⟩)
    obtain ⟨a, ha⟩ := hne p₀ h₀
    have h := isSeparated_amalgamate X a
    rwa [hsum, Multiset.countP_eq_card.2 fun r hr => by
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hr
      rw [hall P hP]
      exact hsub hp₀ a ha, Multiset.card_map] at h
  obtain ⟨P, rfl⟩ := Multiset.card_eq_one.1 hcard
  rw [hsum, Multiset.map_singleton, ← hjoin]
  simp

variable [Fintype ι]

/-- Indexed pieces glue class by class. -/
theorem amalgamate_map_univ (R : ι → ι → Prop) [Fintype (Quot R)] (piece : ι → ComponentData A)
    (hR : ∀ i j, R i j → Meets (piece i) (piece j))
    (hm : ∀ i j, Meets (piece i) (piece j) → Quot.mk R i = Quot.mk R j) :
    amalgamate (Finset.univ.val.map piece) =
      (Finset.univ : Finset (Quot R)).val.map fun c =>
        ∑ i ∈ Finset.univ.filter fun i => Quot.mk R i = c, piece i := by
  set P : Quot R → Multiset (ComponentData A) := fun c =>
    (Finset.univ.filter fun i => Quot.mk R i = c).val.map piece with hP
  have hone : ∀ c, amalgamate (P c) = {(P c).sum} := by
    intro c
    obtain ⟨i₀, rfl⟩ := Quot.mk_surjective c
    by_cases hsingle : ∀ i, Quot.mk R i = Quot.mk R i₀ → i = i₀
    · have : (Finset.univ.filter fun i => Quot.mk R i = Quot.mk R i₀) = {i₀} := by
        ext i
        simpa using ⟨hsingle i, fun h => h ▸ rfl⟩
      rw [hP, show amalgamate _ = amalgamate ({piece i₀} : Multiset _) by simp [this],
        IsSeparated.amalgamate_eq fun a => (Multiset.countP_le_card _ _).trans (by simp)]
      simp [this]
    · have hlink : ∀ i j, Relation.EqvGen R i j → Quot.mk R i = Quot.mk R i₀ →
          Relation.EqvGen (fun a b => a ∈ P (Quot.mk R i₀) ∧ b ∈ P (Quot.mk R i₀) ∧ Meets a b)
            (piece i) (piece j) ∧ (i ≠ j → (piece i).boundary.Nonempty ∧
              (piece j).boundary.Nonempty) := by
        intro i j h
        induction h with
        | rel a b hab =>
          intro ha
          obtain ⟨x, hxa, hxb⟩ := meets_iff.1 (hR a b hab)
          refine ⟨.rel _ _ ⟨?_, ?_, hR a b hab⟩, fun _ => ⟨⟨x, hxa⟩, ⟨x, hxb⟩⟩⟩ <;>
            refine Multiset.mem_map_of_mem piece (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
          exacts [ha, (Quot.sound hab).symm.trans ha]
        | refl a => exact fun _ => ⟨.refl _, fun h => absurd rfl h⟩
        | symm a b h ih =>
          intro hb
          obtain ⟨h₁, h₂⟩ := ih ((Quot.eqvGen_sound h).trans hb)
          exact ⟨.symm _ _ h₁, fun hne => (h₂ hne.symm).symm⟩
        | trans a b c h h' ih ih' =>
          intro ha
          obtain ⟨h₁, h₂⟩ := ih ha
          obtain ⟨h₁', h₂'⟩ := ih' ((Quot.eqvGen_sound h).symm.trans ha)
          refine ⟨.trans _ _ _ h₁ h₁', fun hac => ?_⟩
          rcases eq_or_ne a b with rfl | hab
          · exact h₂' hac
          rcases eq_or_ne b c with rfl | hbc
          · exact h₂ hab
          exact ⟨(h₂ hab).1, (h₂' hbc).2⟩
      obtain ⟨j, hj, hne⟩ : ∃ j, Quot.mk R j = Quot.mk R i₀ ∧ j ≠ i₀ := by simpa using hsingle
      refine amalgamate_eq_singleton (p₀ := piece i₀)
        (Multiset.mem_map_of_mem piece (by simp)) (fun p hp => ?_) fun p hp => ?_ <;>
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hp <;>
        replace hi := (Finset.mem_filter.1 hi).2
      · exact (hlink i₀ i (Quot.eqvGen_exact hi.symm) rfl).1
      · rcases eq_or_ne i i₀ with rfl | hii
        · exact ((hlink _ j (Quot.eqvGen_exact hj.symm) rfl).2 hne.symm).1
        · exact ((hlink _ _ (Quot.eqvGen_exact hi) hi).2 hii).1
  have key : ∀ C : Finset (Quot R),
      amalgamate (∑ c ∈ C, P c) = ∑ c ∈ C, ({(P c).sum} : Multiset _) := by
    intro C
    induction C using Finset.induction_on with
    | empty => rfl
    | insert c C hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc, amalgamate_add_of_not_meets, hone, ih]
      intro p hp q hq hpq
      obtain ⟨d, hd, hq⟩ := Multiset.mem_sum.1 hq
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hq
      exact hc ((((Finset.mem_filter.1 hi).2.symm.trans (hm i j hpq)).trans
        (Finset.mem_filter.1 hj).2) ▸ hd)
  have hsplit : (∑ c : Quot R, P c) = Finset.univ.val.map piece := by
    have e : ∀ s : Finset ι, s.val.map piece = ∑ i ∈ s, ({piece i} : Multiset _) := fun s => by
      refine (Multiset.sum_map_singleton _).symm.trans ?_
      rw [Multiset.map_map]
      rfl
    simp only [hP, e]
    exact Finset.sum_fiberwise (Finset.univ : Finset ι) (Quot.mk R) fun i =>
        ({piece i} : Multiset _)
  rw [← hsplit, key, Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]
  rfl

end Canon.BarNatan

end
