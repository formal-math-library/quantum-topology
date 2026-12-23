import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Lemmas.LMO.GlueGraft
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Joining

/-!
# Gluing all legs in pairs in the two parts of the library

For an involution without fixed points of the legs, the contraction of this library followed by
the identification of the empty set of remaining legs is the joining of legs of the other part of the library,
circles without vertices counting the same scalar.

## Main results

* `Jacobi.Diagram.glueLoops_eq_numJoinCircles`: the two counts of circles agree.
* `Jacobi.Space.legged_contract`: the two operations agree on classes.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi

namespace Diagram

variable {V L : Type}

/-- The half-edges of a graph among the ports of the same graph with no further legs. -/
def joinPort (V L : Type) : HalfEdge V L ≃ LeggedPort V (L ⊕ Empty) :=
  (Equiv.refl _).sumCongr (Equiv.sumEmpty L Empty).symm

/-- A graph of this library, ready to have all its legs joined in the other part of the library. -/
def joinable (D : Diagram V L) : LeggedGraph V (L ⊕ Empty) :=
  D.toLegged.mapLegs (Equiv.sumEmpty L Empty).symm

theorem joinable_mate (D : Diagram V L) (x : HalfEdge V L) :
    D.joinable.mate (joinPort V L x) = joinPort V L (D.pair x) :=
  LeggedGraph.map_mate _ D.toLegged x

theorem legGluing_joinPort (σ : Equiv.Perm L) (x : HalfEdge V L) :
    legGluing σ (joinPort V L x) = joinPort V L (legMap σ x) := by
  rcases x with a | l <;> rfl

variable {σ : Equiv.Perm L}

/-- Joined half-edges are those on one component of the other part of the library. -/
theorem joined_iff_mk_eq (D : Diagram V L) (x y : HalfEdge V L) :
    D.Joined σ x y ↔ Quot.mk (ArcStep D.joinable.mate (legGluing σ)) (joinPort V L x) =
      Quot.mk _ (joinPort V L y) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rw [← joinable_mate, mk_arc]
      · rw [← legGluing_joinPort, mk_glue]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro h
    have key : ∀ p q, ArcStep D.joinable.mate (legGluing σ) p q →
        D.Joined σ ((joinPort V L).symm p) ((joinPort V L).symm q) := by
      intro p q hpq
      obtain ⟨a, rfl⟩ := (joinPort V L).surjective p
      rcases hpq with rfl | rfl
      · simpa [joinable_mate] using Joined.pair D σ a
      · simpa [legGluing_joinPort] using Joined.legMap D σ a
    have h' := Quot.eqvGen_exact h
    have : ∀ p q, Relation.EqvGen (ArcStep D.joinable.mate (legGluing σ)) p q →
        D.Joined σ ((joinPort V L).symm p) ((joinPort V L).symm q) := by
      intro p q hpq
      induction hpq with
      | rel a b hab => exact key a b hab
      | refl a => exact Joined.refl D σ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    simpa using this _ _ h'

variable [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V]

omit [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V] in
/-- The step of a chain, as a permutation of the half-edges. -/
theorem step_eq_perm (D : Diagram V L) :
    (fun z => D.pair (legMap σ z)) =
      ⇑(D.pair * (Equiv.refl (V × Fin 3)).sumCongr σ) := by
  funext z
  rcases z with a | l <;> rfl

omit [Fintype L] [Finite V] in
/-- The iterates of a chain that never ends are legs. -/
theorem noEnd_iterate {D : Diagram V L} {y : HalfEdge V L} (h : D.NoEnd σ y) :
    ∀ i, D.NoEnd σ ((fun z => D.pair (legMap σ z))^[i] y)
  | 0 => h
  | i + 1 => by rw [Function.iterate_succ_apply']; exact (noEnd_iterate h i).next

omit [Finite V] in
/-- On a closed circle, a half-edge joined to a leg is a leg of its chain or the partner of
one. -/
theorem eq_iterate_of_joined (hσ : ∀ l, σ (σ l) = l) {D : Diagram V L} {l : L}
    (h : D.NoEnd σ (Sum.inr l)) {z : HalfEdge V L} (hz : D.Joined σ (Sum.inr l) z) :
    ∃ i < Fintype.card L, z = (fun z => D.pair (legMap σ z))^[i] (Sum.inr l) ∨
      z = legMap σ ((fun z => D.pair (legMap σ z))^[i] (Sum.inr l)) := by
  set f : HalfEdge V L → HalfEdge V L := fun z => D.pair (legMap σ z) with hf
  have hleg := fun i => (noEnd_iterate h i).exists_leg
  choose g hg using hleg
  have hinj : Function.Injective f := by
    rw [hf, step_eq_perm]
    exact Equiv.injective _
  obtain ⟨p, hp, hpL, hper⟩ :
      ∃ p, 0 < p ∧ p ≤ Fintype.card L ∧ f^[p] (Sum.inr l) = Sum.inr l := by
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card L + 1) => g i) (by simp)
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hne.symm hab.symm (by have := Fin.val_ne_of_ne hne; omega)
    refine ⟨b - a, by omega, by omega, hinj.iterate a ?_⟩
    rw [← Function.iterate_add_apply, show (a : ℕ) + (b - a) = b by omega, hg b, hg a]
    exact congrArg Sum.inr hab.symm
  have hmod : ∀ i, ∃ j < Fintype.card L, f^[i] (Sum.inr l) = f^[j] (Sum.inr l) := fun i => by
    refine ⟨i % p, (Nat.mod_lt i hp).trans_le hpL, ?_⟩
    conv_lhs => rw [← Nat.mod_add_div i p, Function.iterate_add_apply, Function.iterate_mul]
    rw [Function.iterate_fixed hper]
  let T : HalfEdge V L → Prop := fun z =>
    ∃ i, z = f^[i] (Sum.inr l) ∨ z = legMap σ (f^[i] (Sum.inr l))
  have hTγ : ∀ a, T a → T (legMap σ a) := by
    rintro a ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl (legMap_legMap hσ _)⟩
  have hTπ : ∀ a, T a → T (D.pair a) := by
    rintro a ⟨i, rfl | rfl⟩
    · rcases i with - | i
      · refine ⟨p - 1, Or.inr ?_⟩
        have h' : f (f^[p - 1] (Sum.inr l)) = Sum.inr l := by
          rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
        conv_lhs => rw [Function.iterate_zero, id_eq, ← h', hf, D.pair_pair]
      · refine ⟨i, Or.inr ?_⟩
        rw [Function.iterate_succ_apply', hf, D.pair_pair]
    · exact ⟨i + 1, Or.inl (by rw [Function.iterate_succ_apply'])⟩
  have hT : ∀ a b, D.Joined σ a b → (T a ↔ T b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨hTπ a, fun h => by simpa using hTπ _ h⟩
      · exact ⟨hTγ a, fun h => by simpa [legMap_legMap hσ] using hTγ _ h⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨i, hi⟩ := (hT _ _ hz).1 ⟨0, Or.inl rfl⟩
  obtain ⟨j, hj, hij⟩ := hmod i
  exact ⟨j, hj, by rwa [hij] at hi⟩

omit [Finite V] in
/-- On a closed circle the legs of the chain through a leg are the legs joined to it. -/
theorem mem_chainLegs_iff (hσ : ∀ l, σ (σ l) = l) {D : Diagram V L} {l : L}
    (h : D.NoEnd σ (Sum.inr l)) (l' : L) :
    l' ∈ D.chainLegs σ l ↔ D.Joined σ (Sum.inr l) (Sum.inr l') := by
  simp only [chainLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  have hj : ∀ i, D.Joined σ (Sum.inr l) ((fun z => D.pair (legMap σ z))^[i] (Sum.inr l)) := by
    intro i
    induction i with
    | zero => exact Joined.refl D σ _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.trans (Joined.legMap D σ _)).trans (Joined.pair D σ _)
  constructor
  · rintro ⟨i, -, hi | hi⟩
    · exact hi ▸ hj i
    · refine ((hi ▸ hj i).trans (Joined.legMap D σ (Sum.inr (σ l')))).trans ?_
      rw [legMap_inr, hσ]
      exact Joined.refl D σ _
  · intro hjoin
    obtain ⟨i, hi, hi' | hi'⟩ := eq_iterate_of_joined hσ h hjoin
    · exact ⟨i, hi, Or.inl hi'.symm⟩
    · refine ⟨i, hi, Or.inr ?_⟩
      rw [← legMap_inr, hi', legMap_legMap hσ]

omit [Finite V] in
/-- A chain never ends exactly when everything joined to its start is a glued leg. -/
theorem noEnd_iff_forall_joined (hσ : ∀ l, σ (σ l) = l) (hne : ∀ l, σ l ≠ l) (D : Diagram V L)
    (l : L) :
    D.NoEnd σ (Sum.inr l) ↔ ∀ z, D.Joined σ (Sum.inr l) z → legMap σ z ≠ z := by
  constructor
  · intro h z hz hfix
    rcases z with a | l'
    · obtain ⟨i, -, hi | hi⟩ := eq_iterate_of_joined hσ h hz
      · exact (noEnd_iterate h i).ne (hi ▸ hfix)
      · obtain ⟨l₀, hl₀⟩ := (noEnd_iterate h i).exists_leg
        rw [hl₀] at hi
        exact absurd hi (by simp [legMap_inr])
    · exact hne l' (Sum.inr_injective hfix)
  · exact fun h n => h _ (joined_chase D σ n _)

omit [Finite V] in
/-- The two counts of the circles that arise from joining all legs agree. -/
theorem glueLoops_eq_numJoinCircles (hσ : ∀ l, σ (σ l) = l) (hne : ∀ l, σ l ≠ l)
    (D : Diagram V L) : D.glueLoops σ = numJoinCircles D.joinable σ := by
  classical
  set S := Finset.univ.filter fun l : L =>
    legMap σ (D.chase σ (Fintype.card L) (Sum.inr l)) ≠ D.chase σ (Fintype.card L) (Sum.inr l)
  have hS : ∀ l, l ∈ S ↔ D.NoEnd σ (Sum.inr l) := fun l => by
    simp [S, noEnd_iff D σ.injective]
  let C : L → ArcComponent D.joinable.mate (legGluing σ) :=
    fun l => Quot.mk _ (joinPort V L (Sum.inr l))
  have hclosed : ∀ l ∈ S, ∀ p, Quot.mk (ArcStep D.joinable.mate (legGluing σ)) p = C l →
      legGluing σ p ≠ p := by
    intro l hl p hp
    obtain ⟨z, rfl⟩ := (joinPort V L).surjective p
    rw [legGluing_joinPort]
    exact (joinPort V L).injective.ne ((noEnd_iff_forall_joined hσ hne D l).1 ((hS l).1 hl) z
      (((joined_iff_mk_eq D z (Sum.inr l)).2 hp).symm))
  have e₂ : ∀ a ∈ S, ∀ b ∈ S, (D.chainLegs σ a = D.chainLegs σ b ↔ C a = C b) := by
    intro a ha b hb
    rw [← joined_iff_mk_eq]
    constructor
    · intro h
      have hb' : b ∈ D.chainLegs σ a := by
        rw [h, mem_chainLegs_iff hσ ((hS b).1 hb)]
        exact Joined.refl D σ _
      exact (mem_chainLegs_iff hσ ((hS a).1 ha) b).1 hb'
    · intro h
      ext l
      rw [mem_chainLegs_iff hσ ((hS a).1 ha), mem_chainLegs_iff hσ ((hS b).1 hb)]
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  rw [glueLoops, numJoinCircles, numCircles]
  change (S.image (D.chainLegs σ)).card = _
  let φ : ClosedComponent D.joinable.mate (legGluing σ) → S.image (D.chainLegs σ) := fun c =>
    have h : ∃ l ∈ S, C l = c.1 := by
      obtain ⟨p, hp⟩ := Quot.exists_rep c.1
      obtain ⟨z, rfl⟩ := (joinPort V L).surjective p
      have hz := c.2 _ hp
      rw [legGluing_joinPort] at hz
      rcases z with a | l
      · exact absurd rfl hz
      · refine ⟨l, (hS l).2 ((noEnd_iff_forall_joined hσ hne D l).2 fun z hz' hfix => ?_), hp⟩
        exact c.2 _ (((joined_iff_mk_eq D _ z).1 hz').symm.trans hp)
          (by rw [legGluing_joinPort, hfix])
    ⟨D.chainLegs σ h.choose, Finset.mem_image_of_mem _ h.choose_spec.1⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro c c' h
      have hc : ∀ c : ClosedComponent D.joinable.mate (legGluing σ),
          ∃ l ∈ S, C l = c.1 ∧ (φ c).1 = D.chainLegs σ l := fun c =>
        ⟨_, Exists.choose_spec (p := fun l => l ∈ S ∧ C l = c.1) _ |>.1,
          Exists.choose_spec (p := fun l => l ∈ S ∧ C l = c.1) _ |>.2, rfl⟩
      obtain ⟨a, ha, hca, hφa⟩ := hc c
      obtain ⟨b, hb, hcb, hφb⟩ := hc c'
      apply Subtype.ext
      rw [← hca, ← hcb, ← e₂ a ha b hb, ← hφa, ← hφb, h]
    · rintro ⟨s, hs⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
      refine ⟨⟨C l, hclosed l hl⟩, Subtype.ext ?_⟩
      exact (e₂ _ (Exists.choose_spec (p := fun x => x ∈ S ∧ C x = C l) _).1 l hl).2
        (Exists.choose_spec (p := fun x => x ∈ S ∧ C x = C l) _).2
  rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [DecidableEq L] in
/-- Joining all legs gives the glued graph of the other part of the library. -/
theorem toLegged_glue [DecidableEq L] [Fintype V] (hσ : Function.Involutive σ)
    (hne : ∀ l, σ l ≠ l) (D : Diagram V L) (e : {l // σ l = l} ≃ Empty) :
    ((D.glue σ (D.glueValid_of_involutive hσ)).relabelLegs e).toLegged =
      joinLegs D.joinable σ hσ hne := by
  refine LeggedGraph.eq_of_mate fun p => ?_
  obtain ⟨q, rfl⟩ := ((Equiv.refl (V × Fin 3)).sumCongr e).surjective p
  symm
  refine joinLegs_mate_eq _ _ hσ hne ?_ ?_
  · rcases q with a | l
    swap; · exact (e l).elim
    have hpair : ((D.glue σ (D.glueValid_of_involutive hσ)).relabelLegs e).pair (Sum.inl a) =
        Equiv.sumCongr (Equiv.refl _) e
          ((D.glue σ (D.glueValid_of_involutive hσ)).pair (Sum.inl a)) :=
      map_pair_apply (legEquiv V e) _ (Sum.inl a)
    have hfree : ∀ x : HalfEdge V {l // σ l = l},
        (freePort (Equiv.sumCongr (Equiv.refl (V × Fin 3)) e x) : LeggedPort V (L ⊕ Empty)) =
          joinPort V L (glueIncl σ x) := by
      rintro (b | l')
      · rfl
      · exact (e l').elim
    change Quot.mk _ (freePort (((D.glue σ _).relabelLegs e).pair (Sum.inl a))) = _
    rw [hpair, hfree, hfree, ← joined_iff_mk_eq, glueIncl_glue_pair]
    exact ((Joined.pair D σ _).trans (joined_chase D σ _ _)).symm
  · exact ((D.glue σ (D.glueValid_of_involutive hσ)).relabelLegs e).toLegged.mate_ne _

end Diagram

namespace Space

variable {R : Type*} [CommRing R] {L : Type} [DecidableEq L] [Fintype L]

/-- Contracting all legs along an involution without fixed points is joining them in the other
part of the library. -/
theorem legged_contract (c : R) (σ : Equiv.Perm L) (hσ : Function.Involutive σ)
    (hne : ∀ l, σ l ≠ l) (e : {l // σ l = l} ≃ Empty) (x : Space R L) :
    legged R Empty (Space.relabelLegs R e (Space.contract R c σ (fun l => hσ l) x)) =
      joinLegsCls R c hσ hne
        (mapLegsCls R (Equiv.sumEmpty L Empty).symm (legged R L x)) := by
  refine LinearMap.congr_fun (f := (legged R Empty).toLinearMap ∘ₗ Space.relabelLegs R e ∘ₗ
      Space.contract R c σ (fun l => hσ l))
    (g := joinLegsCls R c hσ hne ∘ₗ mapLegsCls R (Equiv.sumEmpty L Empty).symm ∘ₗ
      (legged R L).toLinearMap) (Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  rw [Space.contract_cls, map_smul, map_smul, Space.relabelLegs_cls, legged_cls, legged_cls,
    mapLegsCls_cls, joinLegsCls_cls, joinValue, Diagram.toLegged_glue hσ hne D e,
    Diagram.glueLoops_eq_numJoinCircles hσ hne]
  rfl

end Space

end Jacobi

end
