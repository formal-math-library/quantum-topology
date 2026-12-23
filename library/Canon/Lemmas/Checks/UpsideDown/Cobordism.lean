/-
Cobordisms turned upside down.
-/
import Canon.Lemmas.BarNatan.CompAssoc

/-!
# Cobordisms turned upside down

A cobordism from `O` to `O'`, turned upside down, is a cobordism from `O'` to `O`.

## Main definitions

* `Checks.UpsideDown.turn`: the cobordism turned upside down.

## Main results

* `Checks.UpsideDown.turn_turn`, `Checks.UpsideDown.turn_id`, `Checks.UpsideDown.turn_comp`:
  turning is an involution that keeps products and reverses the order of a stack.
-/

open Finset BarNatan

namespace Checks.UpsideDown

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- A port of a cobordism as a port of the cobordism turned upside down. -/
def turnPort (O O' : Smoothing k) : Port O O' ≃ Port O' O :=
  (Equiv.refl _).sumCongr (Equiv.sumComm _ _)

/-- **A cobordism turned upside down**: the same surface, with its bottom and top exchanged. -/
def turn (C : Cobordism O O') : Cobordism O' O where
  rel := C.rel.comap (turnPort O' O)
  decRel := fun x y => C.decRel (turnPort O' O x) (turnPort O' O y)
  rel_pair := C.rel_pair'
  rel_pair' := C.rel_pair
  genus := fun x => C.genus (turnPort O' O x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  closed := C.closed

/-- Turning twice changes nothing at a port. -/
theorem turnPort_turnPort (x : Port O O') : turnPort O' O (turnPort O O' x) = x := by
  rcases x with i | l | l <;> rfl

/-- **Turning twice changes nothing.** -/
theorem turn_turn (C : Cobordism O O') : turn (turn C) = C :=
  Cobordism.ext' (fun x y => by
    change C.rel.r (turnPort O' O (turnPort O O' x)) (turnPort O' O (turnPort O O' y)) ↔ _
    rw [turnPort_turnPort, turnPort_turnPort])
    (fun x => congrArg C.genus (turnPort_turnPort x)) rfl

/-- **A product turned upside down** is the product. -/
theorem turn_id (O : Smoothing k) : turn (Cobordism.id O) = Cobordism.id O :=
  Cobordism.ext' (fun x y => by
    change Cobordism.idLabel O _ = Cobordism.idLabel O _ ↔
      Cobordism.idLabel O x = Cobordism.idLabel O y
    rcases x with i | l | l <;> rcases y with j | m | m <;> rfl) (fun _ => rfl) rfl

/-- The circles of the closed curve made of two smoothings do not depend on their order. -/
theorem sameCircle_comm (i j : Fin k) : O.SameCircle O' i j ↔ O'.SameCircle O i j := by
  have key : ∀ O O' : Smoothing k, O.SameCircle O' i j → O'.SameCircle O i j := by
    intro O O' h
    have he := Smoothing.sameCircle_equivalence O' O
    have ht : ∀ n, O'.SameCircle O i ((O.turn O')^[n] i) := fun n => by
      induction n with
      | zero => exact he.refl i
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact he.trans ih (he.trans (O'.sameCircle_pair' O _) (O'.sameCircle_pair O _))
    obtain ⟨n, rfl | rfl⟩ := h
    exacts [ht n, he.trans (ht n) (O'.sameCircle_pair' O _)]
  exact ⟨key O O', key O' O⟩

/-- The weight of a set of ports does not change when the cobordism is turned upside down. -/
theorem partWeight_turn (g : ℕ) {K : Finset (Port O' O)} {K' : Finset (Port O O')}
    (h : ∀ x, x ∈ K ↔ turnPort O' O x ∈ K') : partWeight O' O g K = partWeight O O' g K' := by
  have hp : ∀ i, Sum.inl i ∈ K ↔ Sum.inl i ∈ K' := fun i => h (.inl i)
  have hl : ∀ l : O'.Loop ⊕ O.Loop, Sum.inr l ∈ K ↔ Sum.inr l.swap ∈ K' := fun l => h (.inr l)
  have hc : circleCount O' O K = circleCount O O' K' := by
    unfold circleCount
    congr 1
    · simp only [hp, fun i j => propext (sameCircle_comm (O := O') (O' := O) i j)]
    · refine card_nbij' Sum.swap Sum.swap (fun l h => ?_) (fun l h => ?_)
        (fun l _ => l.swap_swap) fun l _ => l.swap_swap <;>
        rw [mem_coe, mem_filter] at h ⊢
      exacts [⟨mem_univ _, (hl l).1 h.2⟩, ⟨mem_univ _, (hl _).2 (l.swap_swap.symm ▸ h.2)⟩]
  unfold partWeight pointCount
  simp only [hc, hp]

/-- The components of a cobordism turned upside down are those of the cobordism. -/
theorem mem_cls_turn (C : Cobordism O O') (x y : Port O' O) :
    y ∈ (turn C).cls x ↔ turnPort O' O y ∈ C.cls (turnPort O' O x) := by
  rw [Cobordism.mem_cls, Cobordism.mem_cls]
  rfl

/-- The weights of a cobordism turned upside down are those of the cobordism. -/
theorem weight_turn (C : Cobordism O O') (x : Port O' O) :
    (turn C).weight x = C.weight (turnPort O' O x) :=
  partWeight_turn _ fun y => mem_cls_turn C x y

/-- A port of a stack of two cobordisms as a port of the stack turned upside down. -/
def turnMid : Cobordism.Mid O O' O'' → Cobordism.Mid O'' O' O
  | .inl i => .inl i
  | .inr (.inl l) => .inr (.inr (.inr l))
  | .inr (.inr (.inl l)) => .inr (.inr (.inl l))
  | .inr (.inr (.inr l)) => .inr (.inl l)

/-- Turning a stack twice changes nothing at a port. -/
theorem turnMid_turnMid (z : Cobordism.Mid O O' O'') : turnMid (turnMid z) = z := by
  rcases z with i | l | l | l <;> rfl

/-- A port of the lower cobordism of a stack is one of the upper cobordism of the turned stack. -/
theorem turnMid_lowPort (p : Port O O') :
    turnMid (Cobordism.lowPort O'' p) = Cobordism.upPort O'' (turnPort O O' p) := by
  rcases p with i | l | l <;> rfl

/-- A port of the upper cobordism of a stack is one of the lower cobordism of the turned stack. -/
theorem turnMid_upPort (p : Port O' O'') :
    turnMid (Cobordism.upPort O p) = Cobordism.lowPort O (turnPort O' O'' p) := by
  rcases p with i | l | l <;> rfl

/-- A port of the composite is one of the turned composite. -/
theorem turnMid_keepPort (x : Port O O'') :
    turnMid (Cobordism.keepPort O' x) = Cobordism.keepPort O' (turnPort O O'' x) := by
  rcases x with i | l | l <;> rfl

/-- The components of a turned stack are those of the stack. -/
theorem glue_turn_iff (C : Cobordism O O') (C' : Cobordism O' O'') (z w : Cobordism.Mid O'' O' O) :
    ((turn C').glue (turn C)).r z w ↔ (C.glue C').r (turnMid z) (turnMid w) := by
  have key : ∀ {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O''),
      (turn C').glue (turn C) ≤ (C.glue C').comap turnMid := by
    intro O O' O'' C C'
    refine Setoid.eqvGen_le fun a b hab => ?_
    rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
    · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hq]
      change (C.glue C').r (turnMid _) (turnMid _)
      rw [turnMid_lowPort, turnMid_lowPort]
      exact C.glue_upPort C' hpq
    · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hq]
      change (C.glue C').r (turnMid _) (turnMid _)
      rw [turnMid_upPort, turnMid_upPort]
      exact C.glue_lowPort C' hpq
  refine ⟨fun h => key C C' h, fun h => ?_⟩
  rw [← turn_turn C, ← turn_turn C'] at h
  have h' := key (turn C') (turn C) h
  change ((turn C').glue (turn C)).r (turnMid (turnMid z)) (turnMid (turnMid w)) at h'
  rwa [turnMid_turnMid, turnMid_turnMid] at h'

/-- The glued components of a turned stack are those of the stack. -/
theorem mem_glueCls_turn (C : Cobordism O O') (C' : Cobordism O' O'')
    (z w : Cobordism.Mid O'' O' O) :
    w ∈ (turn C').glueCls (turn C) z ↔ turnMid w ∈ C.glueCls C' (turnMid z) := by
  rw [Cobordism.mem_glueCls, Cobordism.mem_glueCls, glue_turn_iff]

/-- A component of a turned cobordism, as a set of ports of the cobordism. -/
theorem map_cls_turn (C : Cobordism O O') (x : Port O' O) :
    ((turn C).cls x).map (turnPort O' O).toEmbedding = C.cls (turnPort O' O x) := by
  ext y
  rw [mem_map_equiv, mem_cls_turn]
  exact iff_of_eq (congrArg (· ∈ _) ((turnPort O' O).apply_symm_apply y))

/-- The weights of the components inside a set of ports, for a turned cobordism. -/
theorem sum_partWeight_turn (C : Cobordism O O') {S : Finset (Port O' O)} {S' : Finset (Port O O')}
    (h : ∀ x, x ∈ S ↔ turnPort O' O x ∈ S') :
    ∑ r ∈ S.image (turn C).cls, partWeight O' O (r.sup (turn C).genus) r =
      ∑ r ∈ S'.image C.cls, partWeight O O' (r.sup C.genus) r := by
  have hS : S'.image C.cls = (S.image (turn C).cls).map
      (mapEmbedding (turnPort O' O).toEmbedding).toEmbedding := by
    ext r
    simp only [mem_image, mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := (turnPort O' O).surjective x
      exact ⟨_, ⟨x, (h x).2 hx, rfl⟩, map_cls_turn C x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, (h x).1 hx, (map_cls_turn C x).symm⟩
  rw [hS, sum_map]
  refine sum_congr rfl fun r _ => ?_
  refine (partWeight_turn _ fun x =>
    (mem_map' (turnPort O' O).toEmbedding (a := x) (s := r)).symm).trans ?_
  exact congrArg (partWeight O O' · _) (sup_map r (turnPort O' O).toEmbedding C.genus).symm

/-- The weight of a glued component of a turned stack is that of the glued component. -/
theorem glueWeight_turn (C : Cobordism O O') (C' : Cobordism O' O'')
    {K : Finset (Cobordism.Mid O'' O' O)} {K' : Finset (Cobordism.Mid O O' O'')}
    (h : ∀ z, z ∈ K ↔ turnMid z ∈ K') : (turn C').glueWeight (turn C) K = C.glueWeight C' K' := by
  unfold Cobordism.glueWeight
  rw [add_comm]
  refine congrArg₂ (· + ·) (sum_partWeight_turn C fun p => ?_) (sum_partWeight_turn C' fun p => ?_)
  · simp only [mem_filter, mem_univ, true_and, h, turnMid_upPort]
  · simp only [mem_filter, mem_univ, true_and, h, turnMid_lowPort]

/-- The bijection between the ports of a stack and those of the turned stack. -/
def midEquiv (O O' O'' : Smoothing k) : Cobordism.Mid O O' O'' ≃ Cobordism.Mid O'' O' O :=
  ⟨turnMid, turnMid, turnMid_turnMid, turnMid_turnMid⟩

/-- A glued component of a turned stack, as a set of ports of the stack. -/
theorem map_glueCls_turn (C : Cobordism O O') (C' : Cobordism O' O'')
    (z : Cobordism.Mid O'' O' O) :
    ((turn C').glueCls (turn C) z).map (midEquiv O'' O' O).toEmbedding =
      C.glueCls C' (turnMid z) := by
  ext w
  rw [mem_map_equiv, mem_glueCls_turn]
  exact iff_of_eq (congrArg (· ∈ _) (turnMid_turnMid w))

/-- The closed components of a turned stack that are glued from its two cobordisms have the genera
of those of the stack. -/
theorem closed_turn (C : Cobordism O O') (C' : Cobordism O' O'') :
    ((univ.image ((turn C').glueCls (turn C))).filter
        fun K => ∀ x, Cobordism.keepPort O' x ∉ K).val.map ((turn C').glueGenus (turn C)) =
      ((univ.image (C.glueCls C')).filter
        fun K => ∀ x, Cobordism.keepPort O' x ∉ K).val.map (C.glueGenus C') := by
  have hkeep : ∀ K : Finset (Cobordism.Mid O'' O' O), (∀ x, Cobordism.keepPort O' x ∉ K) ↔
      ∀ x, Cobordism.keepPort O' x ∉ K.map (midEquiv O'' O' O).toEmbedding := fun K => by
    refine (turnPort O O'').surjective.forall.trans (forall_congr' fun x => not_congr ?_)
    rw [mem_map_equiv, ← turnMid_keepPort]
    rfl
  have hF : (univ.image (C.glueCls C')).filter (fun K => ∀ x, Cobordism.keepPort O' x ∉ K) =
      ((univ.image ((turn C').glueCls (turn C))).filter
        fun K => ∀ x, Cobordism.keepPort O' x ∉ K).map
          (mapEmbedding (midEquiv O'' O' O).toEmbedding).toEmbedding := by
    ext K
    simp only [mem_filter, mem_image, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, rfl⟩, hK⟩
      have hz := map_glueCls_turn C C' (turnMid z)
      rw [turnMid_turnMid] at hz
      exact ⟨_, ⟨⟨turnMid z, rfl⟩, (hkeep _).2 (hz ▸ hK)⟩, hz⟩
    · rintro ⟨_, ⟨⟨z, rfl⟩, hK⟩, rfl⟩
      exact ⟨⟨turnMid z, (map_glueCls_turn C C' z).symm⟩, (hkeep _).1 hK⟩
  rw [hF, map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun K hK => ?_
  have hK' := (mem_filter.1 hK).2
  rw [Function.comp_apply, Cobordism.glueGenus_of_forall_keepPort_notMem _ _ _ hK']
  refine Eq.symm ((Cobordism.glueGenus_of_forall_keepPort_notMem C C' _ ((hkeep K).1 hK')).trans ?_)
  rw [glueWeight_turn C C' (K' := K.map (midEquiv O'' O' O).toEmbedding) fun z =>
    (mem_map' (midEquiv O'' O' O).toEmbedding (a := z) (s := K)).symm]

/-- **Turning a stack upside down** turns its two cobordisms and exchanges them. -/
theorem turn_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    turn (C.comp C') = (turn C').comp (turn C) := by
  refine Cobordism.ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · refine Iff.trans ?_
      (glue_turn_iff C C' (Cobordism.keepPort O' x) (Cobordism.keepPort O' y)).symm
    rw [turnMid_keepPort, turnMid_keepPort]
    rfl
  · rw [weight_turn, Cobordism.weight_comp, Cobordism.weight_comp]
    refine (glueWeight_turn C C' fun z => ?_).symm
    rw [mem_glueCls_turn, turnMid_keepPort]
  · exact congrArg₂ (· + ·) (add_comm _ _) (closed_turn C C').symm

end Checks.UpsideDown
