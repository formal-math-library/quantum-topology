/-
Composites with cobordisms that cap new loops.
-/
import Canon.BarNatan.DottedCobordism

/-!
# Capping off new loops

For a smoothing `O` and a number `n`, a *cap cobordism* from `O` to `O` with `n` further loops is
made of the product `O × I` and of surfaces bounded by the new loops.  This file computes the
composite of such a cobordism with an arbitrary cobordism `D` from `O` with `n` further loops to
a smoothing `O'`, in two cases:

* `BarNatan.Cobordism.disksOn_comp`: every new loop `j` bounds its own surface, of genus `g j`
  (a disk when `g j = 0`).  The composite is `D` with the new loops capped off,
  `BarNatan.Cobordism.capOff`: the components of `D` are kept, a component gains the genera of
  the surfaces glued to it, and the components of `D` that meet only new loops become closed.
* `BarNatan.Cobordism.neckOn_comp`: `n = 2` and the two new loops bound an annulus.  The
  composite is `BarNatan.Cobordism.neckOff`: the components of `D` through the two new loops are
  joined into one, whose genus is the sum of their genera, or one more than the genus when the
  two new loops lie on one component of `D`.

Both are proved as `BarNatan.Cobordism.id_comp` is: the ports of the stack are sent to the ports
of `D` (`dropCap`), two ports of the stack are glued exactly when their images are related by the
relation that `D` and the cap generate (`glue_capOn_iff`), and the weights are added.
-/

namespace BarNatan

open Finset

variable {k : ℕ}

namespace Smoothing

variable (O : Smoothing k) {n : ℕ}

/-- Distinct loops of `O` stay distinct among the loops of `O` with `n` further loops. -/
theorem oldLoop_injective : Function.Injective (O.oldLoop n) := fun _ _ h => Sum.inl.inj h

/-- The `n` new loops are distinct. -/
theorem newLoop_injective : Function.Injective (O.newLoop (n := n)) := fun _ _ h => Sum.inr.inj h

/-- A loop of `O` is not one of the new loops. -/
theorem oldLoop_ne_newLoop (l : O.Loop) (j : Fin n) : O.oldLoop n l ≠ O.newLoop j :=
  fun h => Sum.inl_ne_inr h

/-- Counting the loops of `O` with `n` further loops that satisfy a condition. -/
theorem card_filter_addLoops (p : (O.addLoops n).Loop → Prop) [hp : DecidablePred p] :
    (univ.filter p).card =
      (univ.filter fun l => p (O.oldLoop n l)).card + (univ.filter fun j => p (O.newLoop j)).card :=
  @card_filter_sum O.Loop (Fin n) _ _ p hp

end Smoothing

namespace Cobordism

variable {O O' : Smoothing k} {n : ℕ}

/-! ### The ports of the stack -/

/-- A port of a cobordism from `O` to `O'` as a port of a cobordism from `O` with `n` further
loops to `O'`. -/
def oldPort (n : ℕ) : Port O O' → Port (O.addLoops n) O'
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (O.oldLoop n l))
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr l)

/-- The new loop `j` as a port of a cobordism from `O` with `n` further loops to `O'`. -/
def newPort (O O' : Smoothing k) (j : Fin n) : Port (O.addLoops n) O' :=
  Sum.inr (Sum.inl (O.newLoop j))

/-- Every port of a cobordism from `O` with `n` further loops is an old port or a new loop. -/
theorem exists_oldPort_or_newPort (p : Port (O.addLoops n) O') :
    (∃ x, p = oldPort n x) ∨ ∃ j, p = newPort O O' j := by
  rcases p with i | m | l
  · exact Or.inl ⟨Sum.inl i, rfl⟩
  · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · exact Or.inl ⟨Sum.inr (Sum.inr l), rfl⟩

/-- The function on the ports of a cobordism from `O` with `n` further loops to `O'` that is
`f` on the old ports and `g` on the new loops. -/
def portExt {L : Type*} (f : Port O O' → L) (g : Fin n → L) : Port (O.addLoops n) O' → L
  | Sum.inl i => f (Sum.inl i)
  | Sum.inr (Sum.inl m) => Sum.elim (fun l => f (Sum.inr (Sum.inl l))) g (O.splitLoop m)
  | Sum.inr (Sum.inr l) => f (Sum.inr (Sum.inr l))

/-- The extension of `f` by `g` is `f` on the old ports. -/
@[simp] theorem portExt_oldPort {L : Type*} (f : Port O O' → L) (g : Fin n → L) (x : Port O O') :
    portExt f g (oldPort n x) = f x := by
  rcases x with i | l | l <;> rfl

/-- The extension of `f` by `g` is `g` on the new loops. -/
@[simp] theorem portExt_newPort {L : Type*} (f : Port O O' → L) (g : Fin n → L) (j : Fin n) :
    portExt f g (newPort O O' j) = g j :=
  rfl

/-- The port of `D` that a port of the stack of a cap cobordism and `D` stands for: the bottom
copy and the middle copy of a loop of `O` both stand for that loop. -/
def dropCap : Mid O (O.addLoops n) O' → Port (O.addLoops n) O'
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (O.oldLoop n l))
  | Sum.inr (Sum.inr (Sum.inl m)) => Sum.inr (Sum.inl m)
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr l)

/-- A port of the upper cobordism of the stack stands for itself. -/
theorem dropCap_upPort (p : Port (O.addLoops n) O') : dropCap (upPort O p) = p := by
  rcases p with i | l | l <;> rfl

/-- A port of the composite stands, in the stack, for itself as a port of `D`. -/
theorem dropCap_keepPort (x : Port O O') : dropCap (keepPort (O.addLoops n) x) = oldPort n x := by
  rcases x with i | l | l <;> rfl

/-! ### The glued components -/

/-- The relation on the ports of `D` generated by the components of `D` and by the surfaces of a
cap cobordism, which join the new loops `j`, `j'` with `lab j = lab j'`. -/
def capMerge (D : Cobordism (O.addLoops n) O') (lab : Fin n → Fin n) :
    Setoid (Port (O.addLoops n) O') :=
  Relation.EqvGen.setoid fun p q =>
    D.rel.r p q ∨ ∃ j j', p = newPort O O' j ∧ q = newPort O O' j' ∧ lab j = lab j'

/-- Two ports on one component of `D` are related by `capMerge`. -/
theorem capMerge_of_rel (D : Cobordism (O.addLoops n) O') (lab : Fin n → Fin n)
    {p q : Port (O.addLoops n) O'} (h : D.rel.r p q) : (capMerge D lab).r p q :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Two boundary points lie on one component of a cap cobordism exactly when they are the ends
of one arc. -/
theorem capOn_rel_inl_iff (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) (i j : Fin k) :
    (capOn O lab g).rel.r (Sum.inl i) (Sum.inl j) ↔ j = i ∨ j = O.pair i := by
  change capLabel O lab (Sum.inl i) = capLabel O lab (Sum.inl j) ↔ _
  simp only [capLabel_inl, Sum.inl.injEq]
  constructor
  · intro h
    rcases min_choice i (O.pair i) with h1 | h1 <;> rcases min_choice j (O.pair j) with h2 | h2
    · exact Or.inl (by rw [← h2, ← h, h1])
    · refine Or.inr ?_
      have h3 : i = O.pair j := by rw [← h1, h, h2]
      rw [h3, O.pair_pair]
    · exact Or.inr (by rw [← h2, ← h, h1])
    · refine Or.inl ?_
      have h3 : O.pair i = O.pair j := by rw [← h1, h, h2]
      have h4 := congrArg O.pair h3
      rw [O.pair_pair, O.pair_pair] at h4
      exact h4.symm
  · rintro (rfl | rfl)
    · rfl
    · rw [O.pair_pair, min_comm]

/-- Ports on one component of a cap cobordism stand for ports that the cap joins. -/
theorem capMerge_dropCap_lowPort (D : Cobordism (O.addLoops n) O') (lab : Fin n → Fin n)
    (g : Fin n → ℕ) {p q : Port O (O.addLoops n)} (h : (capOn O lab g).rel.r p q) :
    (capMerge D lab).r (dropCap (lowPort O' p)) (dropCap (lowPort O' q)) := by
  have h' : capLabel O lab p = capLabel O lab q := h
  rcases capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases capPort_cases q with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
    simp only [capLabel_inl, capLabel_inr_inl, capLabel_oldLoop, capLabel_newLoop,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h'
  · refine capMerge_of_rel D lab ?_
    change D.rel.r (Sum.inl i) (Sum.inl i')
    rcases (capOn_rel_inl_iff O lab g i i').1 h with rfl | rfl
    · exact D.rel.refl _
    · exact D.rel_pair i
  · subst h'
    exact (capMerge D lab).refl _
  · subst h'
    exact (capMerge D lab).refl _
  · subst h'
    exact (capMerge D lab).refl _
  · subst h'
    exact (capMerge D lab).refl _
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨j, j', rfl, rfl, h'⟩)

/-- Two ports of the stack of a cap cobordism and `D` are glued exactly when the ports of `D`
they stand for are joined by `D` and the cap. -/
theorem glue_capOn_iff (D : Cobordism (O.addLoops n) O') (lab : Fin n → Fin n) (g : Fin n → ℕ)
    (z w : Mid O (O.addLoops n) O') :
    ((capOn O lab g).glue D).r z w ↔ (capMerge D lab).r (dropCap z) (dropCap w) := by
  constructor
  · intro h
    have key : (capOn O lab g).glue D ≤ (capMerge D lab).comap dropCap := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact capMerge_dropCap_lowPort D lab g hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change (capMerge D lab).r (dropCap (upPort O p)) (dropCap (upPort O q))
        rw [dropCap_upPort, dropCap_upPort]
        exact capMerge_of_rel D lab hpq
    exact key h
  · intro h
    have hx : ∀ z : Mid O (O.addLoops n) O',
        ((capOn O lab g).glue D).r z (upPort O (dropCap z)) := by
      intro z
      rcases z with i | l | l | l
      · exact ((capOn O lab g).glue D).refl _
      · exact (capOn O lab g).glue_lowPort D (p := Sum.inr (Sum.inl l))
          (q := Sum.inr (Sum.inr (O.oldLoop n l))) rfl
      · exact ((capOn O lab g).glue D).refl _
      · exact ((capOn O lab g).glue D).refl _
    have hup : ∀ p q : Port (O.addLoops n) O', (capMerge D lab).r p q →
        ((capOn O lab g).glue D).r (upPort O p) (upPort O q) := by
      intro p q hpq
      induction hpq with
      | rel p q hpq =>
        rcases hpq with hpq | ⟨j, j', rfl, rfl, hjj⟩
        · exact (capOn O lab g).glue_upPort D hpq
        · exact (capOn O lab g).glue_lowPort D (p := Sum.inr (Sum.inr (O.newLoop j)))
            (q := Sum.inr (Sum.inr (O.newLoop j'))) (congrArg (fun a => Sum.inr (Sum.inr a)) hjj)
      | refl p => exact ((capOn O lab g).glue D).refl _
      | symm p q _ ih => exact ((capOn O lab g).glue D).symm ih
      | trans p q r _ _ ih₁ ih₂ => exact ((capOn O lab g).glue D).trans ih₁ ih₂
    exact ((capOn O lab g).glue D).trans (hx z)
      (((capOn O lab g).glue D).trans (hup _ _ h) (((capOn O lab g).glue D).symm (hx w)))

/-! ### The weights of a cap cobordism -/

/-- A curtain of a cap cobordism has weight `0`. -/
theorem weight_capOn_inl (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) (i : Fin k) :
    (capOn O lab g).weight (Sum.inl i) = 0 := by
  have hpts : (univ.filter fun j : Fin k =>
      (Sum.inl j : Port O (O.addLoops n)) ∈ (capOn O lab g).cls (Sum.inl i)) = {i, O.pair i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_cls, capOn_rel_inl_iff, mem_insert,
      mem_singleton]
  have hloops : (univ.filter fun l : O.Loop ⊕ (O.addLoops n).Loop =>
      (Sum.inr l : Port O (O.addLoops n)) ∈ (capOn O lab g).cls (Sum.inl i)) = ∅ := by
    refine filter_eq_empty_iff.2 fun l _ hl => ?_
    rw [mem_cls] at hl
    change capLabel O lab (Sum.inl i) = capLabel O lab (Sum.inr l) at hl
    rcases l with l | m
    · simp at hl
    · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> simp at hl
  have hcirc : univ.filter (O.SameCircle (O.addLoops n) (O.pair i)) =
      univ.filter (O.SameCircle (O.addLoops n) i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (Smoothing.sameCircle_equivalence O _).trans (O.sameCircle_pair _ i) h,
      fun h => (Smoothing.sameCircle_equivalence O _).trans
        ((Smoothing.sameCircle_equivalence O _).symm (O.sameCircle_pair _ i)) h⟩
  have hne : i ≠ O.pair i := fun h => O.pair_ne i h.symm
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, image_insert, image_singleton, hcirc, pair_eq_singleton,
    card_singleton, card_empty, card_pair hne]
  rfl

/-- A cylinder of a cap cobordism has weight `0`. -/
theorem weight_capOn_inr_inl (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ)
    (l : O.Loop) : (capOn O lab g).weight (Sum.inr (Sum.inl l)) = 0 := by
  have hpts : (univ.filter fun j : Fin k =>
      (Sum.inl j : Port O (O.addLoops n)) ∈ (capOn O lab g).cls (Sum.inr (Sum.inl l))) = ∅ := by
    refine filter_eq_empty_iff.2 fun j _ hj => ?_
    rw [mem_cls] at hj
    change capLabel O lab (Sum.inr (Sum.inl l)) = capLabel O lab (Sum.inl j) at hj
    simp at hj
  have hloops : (univ.filter fun m : O.Loop ⊕ (O.addLoops n).Loop =>
      (Sum.inr m : Port O (O.addLoops n)) ∈ (capOn O lab g).cls (Sum.inr (Sum.inl l))) =
      {Sum.inl l, Sum.inr (O.oldLoop n l)} := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_cls, mem_insert, mem_singleton]
    change capLabel O lab (Sum.inr (Sum.inl l)) = capLabel O lab (Sum.inr m) ↔ _
    rcases m with m | m
    · simp only [capLabel_inr_inl, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
      exact eq_comm
    · rcases O.addLoops_cases m with ⟨l', rfl⟩ | ⟨j, rfl⟩
      · simp only [capLabel_inr_inl, capLabel_oldLoop, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq, false_or]
        exact ⟨fun h => by rw [h], fun h => (O.oldLoop_injective h).symm⟩
      · simp only [capLabel_inr_inl, capLabel_newLoop, Sum.inr.injEq, reduceCtorEq, false_or,
          false_iff]
        exact fun h => O.oldLoop_ne_newLoop l j h.symm
  have hne : (Sum.inl l : O.Loop ⊕ (O.addLoops n).Loop) ≠ Sum.inr (O.oldLoop n l) := by
    simp
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, image_empty, card_empty, card_pair hne]
  simp [capOn, capGenus]

/-- The surface of a cap cobordism through the new loop `j` has weight `2 - 2 g - b`, for its
genus `g` and the number `b` of new loops that bound it. -/
theorem weight_capOn_newLoop (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ)
    (j : Fin n) :
    (capOn O lab g).weight (Sum.inr (Sum.inr (O.newLoop j))) =
      2 - 2 * (g (lab j) : ℤ) - ((univ.filter fun j' => lab j' = lab j).card : ℤ) := by
  have hpts : (univ.filter fun i : Fin k => (Sum.inl i : Port O (O.addLoops n)) ∈
      (capOn O lab g).cls (Sum.inr (Sum.inr (O.newLoop j)))) = ∅ := by
    refine filter_eq_empty_iff.2 fun i _ hi => ?_
    rw [mem_cls] at hi
    change capLabel O lab (Sum.inr (Sum.inr (O.newLoop j))) = capLabel O lab (Sum.inl i) at hi
    simp at hi
  have hloops : (univ.filter fun m : O.Loop ⊕ (O.addLoops n).Loop =>
      (Sum.inr m : Port O (O.addLoops n)) ∈
        (capOn O lab g).cls (Sum.inr (Sum.inr (O.newLoop j)))) =
      (univ.filter fun j' => lab j' = lab j).map
        ⟨fun j' => (Sum.inr (O.newLoop j') : O.Loop ⊕ (O.addLoops n).Loop),
          fun a b h => O.newLoop_injective (Sum.inr.inj h)⟩ := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_cls, mem_map]
    change capLabel O lab (Sum.inr (Sum.inr (O.newLoop j))) = capLabel O lab (Sum.inr m) ↔
      ∃ j', lab j' = lab j ∧ (Sum.inr (O.newLoop j') : O.Loop ⊕ (O.addLoops n).Loop) = m
    rcases m with m | m
    · simp
    · rcases O.addLoops_cases m with ⟨l', rfl⟩ | ⟨j', rfl⟩
      · simp only [capLabel_newLoop, capLabel_oldLoop, Sum.inr.injEq, reduceCtorEq, false_iff,
          not_exists, not_and]
        exact fun j'' _ h => O.oldLoop_ne_newLoop l' j'' h.symm
      · simp only [capLabel_newLoop, Sum.inr.injEq]
        constructor
        · intro h
          exact ⟨j', h.symm, rfl⟩
        · rintro ⟨j'', h, h'⟩
          rw [← O.newLoop_injective h']
          exact h.symm
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, image_empty, card_empty, card_map]
  simp [capOn, capGenus]

/-- The components of the cap cobordism with an annulus contribute nothing to the weight of a
glued component. -/
theorem sum_partWeight_neckOn (O : Smoothing k) (S : Finset (Port O (O.addLoops 2))) :
    ∑ r ∈ S.image (neckOn O).cls, partWeight O (O.addLoops 2) (r.sup (neckOn O).genus) r = 0 := by
  refine sum_eq_zero fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  rw [sup_genus_cls]
  change (neckOn O).weight x = 0
  rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact weight_capOn_inl O _ _ i
  · exact weight_capOn_inr_inl O _ _ l
  · rw [← weight_congr (neckOn O) (p := Sum.inr (Sum.inl l))
      (q := Sum.inr (Sum.inr (O.oldLoop 2 l))) rfl]
    exact weight_capOn_inr_inl O _ _ l
  · rw [weight_capOn_newLoop]
    simp

/-- The components of the cap cobordism with surfaces of genera `g` on the new loops contribute
`1 - 2 g j` to the weight of a glued component for every new loop `j` on it. -/
theorem sum_partWeight_disksOn (O : Smoothing k) (g : Fin n → ℕ)
    (S : Finset (Port O (O.addLoops n))) :
    ∑ r ∈ S.image (disksOn O g).cls, partWeight O (O.addLoops n) (r.sup (disksOn O g).genus) r =
      ∑ j ∈ univ.filter (fun j : Fin n =>
        (Sum.inr (Sum.inr (O.newLoop j)) : Port O (O.addLoops n)) ∈ S), (1 - 2 * (g j : ℤ)) := by
  have hw : ∀ j : Fin n, (disksOn O g).weight (Sum.inr (Sum.inr (O.newLoop j))) =
      1 - 2 * (g j : ℤ) := by
    intro j
    rw [weight_capOn_newLoop]
    have : (univ.filter fun j' : Fin n => id j' = id j) = {j} := by
      ext j'
      simp
    rw [this, card_singleton]
    simp only [id_eq, Nat.cast_one]
    ring
  have hsub : (univ.filter (fun j : Fin n =>
      (Sum.inr (Sum.inr (O.newLoop j)) : Port O (O.addLoops n)) ∈ S)).image
        (fun j => (disksOn O g).cls (Sum.inr (Sum.inr (O.newLoop j)))) ⊆
      S.image (disksOn O g).cls := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    exact mem_image.2 ⟨_, (mem_filter.1 hj).2, rfl⟩
  rw [← sum_subset hsub]
  · rw [sum_image]
    · refine sum_congr rfl fun j _ => ?_
      rw [sup_genus_cls]
      exact hw j
    · intro j _ j' _ h
      have hj' : (Sum.inr (Sum.inr (O.newLoop j')) : Port O (O.addLoops n)) ∈
          (disksOn O g).cls (Sum.inr (Sum.inr (O.newLoop j))) := by
        change _ ∈ (fun j => (disksOn O g).cls (Sum.inr (Sum.inr (O.newLoop j)))) j
        rw [h, mem_cls]
      rw [mem_cls] at hj'
      change capLabel O id _ = capLabel O id _ at hj'
      simpa using hj'
  · intro r hr hr'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    rw [sup_genus_cls]
    change (disksOn O g).weight x = 0
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact weight_capOn_inl O _ _ i
    · exact weight_capOn_inr_inl O _ _ l
    · rw [← weight_congr (disksOn O g) (p := Sum.inr (Sum.inl l))
        (q := Sum.inr (Sum.inr (O.oldLoop n l))) rfl]
      exact weight_capOn_inr_inl O _ _ l
    · exact absurd (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩) hr'

/-! ### Counting the circles of a set of ports -/

/-- The boundary points among the old ports in a set of ports. -/
theorem pointCount_oldPort (K : Finset (Port (O.addLoops n) O')) :
    pointCount (univ.filter fun y : Port O O' => oldPort n y ∈ K) = pointCount K := by
  unfold pointCount
  refine congrArg card (filter_congr fun i _ => ?_)
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- The circles of a set of ports of a cobordism from `O` with `n` further loops: those of its
old ports, and its new loops. -/
theorem circleCount_oldPort (K : Finset (Port (O.addLoops n) O')) :
    circleCount (O.addLoops n) O' K =
      circleCount O O' (univ.filter fun y : Port O O' => oldPort n y ∈ K) +
        (univ.filter fun j : Fin n => newPort O O' j ∈ K).card := by
  have h1 : ((univ.filter fun i : Fin k => (Sum.inl i : Port (O.addLoops n) O') ∈ K).image
      fun i => univ.filter ((O.addLoops n).SameCircle O' i)) =
      ((univ.filter fun i : Fin k => (Sum.inl i : Port O O') ∈
        univ.filter fun y : Port O O' => oldPort n y ∈ K).image
          fun i => univ.filter (O.SameCircle O' i)) := by
    have : (univ.filter fun i : Fin k => (Sum.inl i : Port O O') ∈
        univ.filter fun y : Port O O' => oldPort n y ∈ K) =
        univ.filter fun i : Fin k => (Sum.inl i : Port (O.addLoops n) O') ∈ K := by
      refine filter_congr fun i _ => ?_
      simp only [mem_filter, mem_univ, true_and]
      rfl
    rw [this]
    rfl
  have h2 : (univ.filter fun l : (O.addLoops n).Loop ⊕ O'.Loop =>
      (Sum.inr l : Port (O.addLoops n) O') ∈ K).card =
      (univ.filter fun l : O.Loop ⊕ O'.Loop => (Sum.inr l : Port O O') ∈
        univ.filter fun y : Port O O' => oldPort n y ∈ K).card +
        (univ.filter fun j : Fin n => newPort O O' j ∈ K).card := by
    rw [card_filter_sum, card_filter_sum, O.card_filter_addLoops]
    have e1 : (univ.filter fun l : O.Loop => (Sum.inr (Sum.inl l) : Port O O') ∈
        univ.filter fun y : Port O O' => oldPort n y ∈ K) =
        univ.filter fun l : O.Loop =>
          (Sum.inr (Sum.inl (O.oldLoop n l)) : Port (O.addLoops n) O') ∈ K := by
      refine filter_congr fun l _ => ?_
      simp only [mem_filter, mem_univ, true_and]
      rfl
    have e2 : (univ.filter fun l : O'.Loop => (Sum.inr (Sum.inr l) : Port O O') ∈
        univ.filter fun y : Port O O' => oldPort n y ∈ K) =
        univ.filter fun l : O'.Loop => (Sum.inr (Sum.inr l) : Port (O.addLoops n) O') ∈ K := by
      refine filter_congr fun l _ => ?_
      simp only [mem_filter, mem_univ, true_and]
      rfl
    rw [e1, e2]
    unfold newPort
    omega
  unfold circleCount
  rw [h1, h2]
  omega

/-! ### Disks on the new loops -/

/-- The relation generated by `D` and by surfaces bounded by one new loop each is that of
`D`. -/
theorem capMerge_id_iff (D : Cobordism (O.addLoops n) O') (p q : Port (O.addLoops n) O') :
    (capMerge D id).r p q ↔ D.rel.r p q := by
  constructor
  · intro h
    have key : capMerge D id ≤ D.rel := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with hab | ⟨j, j', rfl, rfl, hjj⟩
      · exact hab
      · have : j = j' := hjj
        rw [this]
    exact key h
  · exact capMerge_of_rel D id

/-- Two ports of the stack of `disksOn O g` and `D` are glued exactly when they stand for ports
on one component of `D`. -/
theorem glue_disksOn_iff (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ)
    (z w : Mid O (O.addLoops n) O') :
    ((disksOn O g).glue D).r z w ↔ D.rel.r (dropCap z) (dropCap w) := by
  rw [glue_capOn_iff, capMerge_id_iff]

/-- The cobordism `D` with its `n` new bottom loops capped off by surfaces of genera `g`: the
components of `D` are kept, the component through a new loop `j` gains the genus `g j`, and the
components of `D` that meet only new loops become closed components. -/
def capOff (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ) : Cobordism O O' where
  rel := D.rel.comap (oldPort n)
  decRel := fun x y => D.decRel (oldPort n x) (oldPort n y)
  rel_pair := fun i => D.rel_pair i
  rel_pair' := fun i => D.rel_pair' i
  genus := fun x => D.genus (oldPort n x) +
    ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.cls (oldPort n x)), g j
  genus_congr := fun x y h => by
    have h' : D.rel.r (oldPort n x) (oldPort n y) := h
    rw [D.genus_congr _ _ h', D.cls_eq_of_rel h']
  closed := D.closed + (((univ.image D.cls).filter fun K => ∀ x, oldPort n x ∉ K).val.map
    fun K => K.sup D.genus + ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ K), g j)

/-- The old ports on a component of `D` with its new loops capped off. -/
theorem cls_capOff (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ) (x : Port O O') :
    (D.capOff g).cls x = univ.filter fun y : Port O O' => oldPort n y ∈ D.cls (oldPort n x) := by
  ext y
  simp only [mem_cls, mem_filter, mem_univ, true_and]
  rfl

/-- The weight that a component of `D` has once its new loops are capped off. -/
theorem partWeight_capOff (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ)
    (q : Port (O.addLoops n) O') :
    partWeight O O' (D.genus q + ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.cls q), g j)
        (univ.filter fun y : Port O O' => oldPort n y ∈ D.cls q) =
      D.weight q + ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.cls q), (1 - 2 * (g j : ℤ)) := by
  unfold weight partWeight
  rw [circleCount_oldPort (D.cls q), pointCount_oldPort, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The weight of a glued component of the stack of `disksOn O g` and `D`. -/
theorem glueWeight_disksOn (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ)
    (z : Mid O (O.addLoops n) O') :
    (disksOn O g).glueWeight D ((disksOn O g).glueCls D z) =
      D.weight (dropCap z) +
        ∑ j ∈ univ.filter (fun j => newPort O O' j ∈ D.cls (dropCap z)), (1 - 2 * (g j : ℤ)) := by
  unfold glueWeight
  rw [sum_partWeight_disksOn]
  have hS : (univ.filter fun p => upPort O p ∈ (disksOn O g).glueCls D z) = D.cls (dropCap z) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_glueCls, mem_cls, glue_disksOn_iff,
      dropCap_upPort]
  have hJ : (univ.filter fun j : Fin n => (Sum.inr (Sum.inr (O.newLoop j)) : Port O (O.addLoops n)) ∈
      univ.filter fun p => lowPort O' p ∈ (disksOn O g).glueCls D z) =
      univ.filter fun j => newPort O O' j ∈ D.cls (dropCap z) := by
    refine filter_congr fun j _ => ?_
    simp only [mem_filter, mem_univ, true_and, mem_glueCls, mem_cls, glue_disksOn_iff]
    rfl
  rw [hS, hJ, sum_partWeight_cls, add_comm]

/-- The composite of the cobordism that caps the `n` new loops by surfaces of genera `g` with a
cobordism `D` is `D` with its new loops capped off. -/
theorem disksOn_comp (D : Cobordism (O.addLoops n) O') (g : Fin n → ℕ) :
    (disksOn O g).comp D = D.capOff g := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · have h := glue_disksOn_iff D g (keepPort (O.addLoops n) x) (keepPort (O.addLoops n) y)
    rw [dropCap_keepPort, dropCap_keepPort] at h
    exact h
  · rw [weight_comp, glueWeight_disksOn, dropCap_keepPort, ← partWeight_capOff]
    unfold weight
    rw [cls_capOff]
    rfl
  · change (disksOn O g).closed + D.closed + _ = D.closed + _
    have h0 : (disksOn O g).closed = 0 := rfl
    rw [h0, zero_add]
    congr 1
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
      (fun K _ => univ.filter fun p => upPort O p ∈ K) ?_ ?_ ?_ ?_
    · intro K hK
      rw [Finset.mem_val, mem_filter, mem_image] at hK
      obtain ⟨⟨z, -, rfl⟩, hz⟩ := hK
      have hS : (univ.filter fun p => upPort O p ∈ (disksOn O g).glueCls D z) =
          D.cls (dropCap z) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_glueCls, mem_cls, glue_disksOn_iff,
          dropCap_upPort]
      rw [Finset.mem_val, mem_filter, hS]
      refine ⟨mem_image_of_mem _ (mem_univ _), fun x hx => hz x ?_⟩
      rw [mem_glueCls, glue_disksOn_iff, dropCap_keepPort]
      exact (mem_cls D).1 hx
    · intro K₁ hK₁ K₂ hK₂ h
      rw [Finset.mem_val, mem_filter, mem_image] at hK₁ hK₂
      obtain ⟨⟨z₁, -, rfl⟩, -⟩ := hK₁
      obtain ⟨⟨z₂, -, rfl⟩, -⟩ := hK₂
      have h2 : upPort O (dropCap z₂) ∈ (disksOn O g).glueCls D z₁ := by
        have : dropCap z₂ ∈ univ.filter fun p => upPort O p ∈ (disksOn O g).glueCls D z₂ := by
          simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_disksOn_iff,
            dropCap_upPort]
          exact D.rel.refl _
        rw [← h] at this
        exact (mem_filter.1 this).2
      rw [mem_glueCls, glue_disksOn_iff, dropCap_upPort] at h2
      exact ((disksOn O g).glueCls_eq_iff D).2 ((glue_disksOn_iff D g z₁ z₂).2 h2)
    · intro K' hK'
      rw [Finset.mem_val, mem_filter, mem_image] at hK'
      obtain ⟨⟨p, -, rfl⟩, hp⟩ := hK'
      have hS : (univ.filter fun p' => upPort O p' ∈ (disksOn O g).glueCls D (upPort O p)) =
          D.cls p := by
        ext p'
        simp only [mem_filter, mem_univ, true_and, mem_glueCls, mem_cls, glue_disksOn_iff,
          dropCap_upPort]
      refine ⟨(disksOn O g).glueCls D (upPort O p), ?_, hS⟩
      rw [Finset.mem_val, mem_filter]
      refine ⟨mem_image_of_mem _ (mem_univ _), fun x hx => hp x ?_⟩
      rw [mem_glueCls, glue_disksOn_iff, dropCap_keepPort, dropCap_upPort] at hx
      exact (mem_cls D).2 hx
    · intro K hK
      rw [Finset.mem_val, mem_filter, mem_image] at hK
      obtain ⟨⟨z, -, rfl⟩, hz⟩ := hK
      have hS : (univ.filter fun p => upPort O p ∈ (disksOn O g).glueCls D z) =
          D.cls (dropCap z) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_glueCls, mem_cls, glue_disksOn_iff,
          dropCap_upPort]
      rw [hS, sup_genus_cls]
      have h2 := (disksOn O g).two_mul_glueGenus D z
      have hkept : (univ.filter fun x => keepPort (O.addLoops n) x ∈ (disksOn O g).glueCls D z) =
          (∅ : Finset (Port O O')) :=
        filter_eq_empty_iff.2 fun x _ => hz x
      have hpts : pointCount ((disksOn O g).glueCls D z) = 0 := by
        unfold pointCount
        rw [card_eq_zero]
        exact filter_eq_empty_iff.2 fun i _ => hz (Sum.inl i)
      have hold : (univ.filter fun y : Port O O' => oldPort n y ∈ D.cls (dropCap z)) = ∅ := by
        refine filter_eq_empty_iff.2 fun x _ hx => hz x ?_
        rw [mem_glueCls, glue_disksOn_iff, dropCap_keepPort]
        exact (mem_cls D).1 hx
      have h3 := partWeight_capOff D g (dropCap z)
      rw [hold] at h3
      rw [hkept, hpts, glueWeight_disksOn, ← h3] at h2
      unfold partWeight circleCount pointCount at h2
      simp only [image_empty, card_empty, notMem_empty, filter_false,
        Nat.zero_div, Nat.cast_zero, add_zero] at h2
      omega

/-! ### An annulus on two new loops -/

/-- The weights of the components of a cobordism inside a union `S` of components add up to
twice their number, minus twice the sum of their genera, minus the number of circles of `S`,
minus half the number of boundary points of `S`. -/
theorem sum_partWeight_eq (C : Cobordism O O') (S : Finset (Port O O'))
    (hS : ∀ x ∈ S, ∀ y, C.rel.r x y → y ∈ S) :
    ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r =
      2 * ((S.image C.cls).card : ℤ) - 2 * ((∑ r ∈ S.image C.cls, r.sup C.genus : ℕ) : ℤ)
        - (circleCount O O' S : ℤ) - ((pointCount S / 2 : ℕ) : ℤ) := by
  have h := O.card_filter_eq_two_mul (fun i => (Sum.inl i : Port O O') ∈ S)
    (fun i hi => hS _ hi _ (C.rel_pair i))
  have h' : pointCount S / 2 =
      (univ.filter fun i : Fin k => Even (i : ℕ) ∧ (Sum.inl i : Port O O') ∈ S).card := by
    unfold pointCount
    rw [h]
    simp only [and_comm]
    omega
  rw [sum_partWeight C S hS, h']
  unfold circleCount
  push_cast
  ring

section Neck

variable (D : Cobordism (O.addLoops 2) O')

/-- A port of `D` lies on a component of `D` through one of the two new loops. -/
def OnNeck (p : Port (O.addLoops 2) O') : Prop :=
  D.rel.r (newPort O O' 0) p ∨ D.rel.r (newPort O O' 1) p

/-- Lying on a component through one of the two new loops is decidable. -/
instance instDecidablePredOnNeck : DecidablePred D.OnNeck :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

variable {D} in
/-- The ports on the components through the two new loops are a union of components. -/
theorem onNeck_of_rel {p q : Port (O.addLoops 2) O'} (h : D.rel.r p q) (hp : D.OnNeck p) :
    D.OnNeck q :=
  hp.imp (fun h' => D.rel.trans h' h) fun h' => D.rel.trans h' h

/-- The two new loops lie on the components through them. -/
theorem onNeck_newPort (j : Fin 2) : D.OnNeck (newPort O O' j) := by
  fin_cases j
  · exact Or.inl (D.rel.refl _)
  · exact Or.inr (D.rel.refl _)

/-- Two ports of `D` lie on one component of `D`, or both lie on components through the two new
loops: the relation generated by the components of `D` and an annulus on the two new loops. -/
def neckSetoid : Setoid (Port (O.addLoops 2) O') where
  r p q := D.rel.r p q ∨ (D.OnNeck p ∧ D.OnNeck q)
  iseqv :=
    { refl := fun p => Or.inl (D.rel.refl p)
      symm := fun {p q} h => h.imp (fun h' => D.rel.symm h') fun h' => ⟨h'.2, h'.1⟩
      trans := fun {p q r} h₁ h₂ => by
        rcases h₁ with h₁ | ⟨hp, hq⟩
        · rcases h₂ with h₂ | ⟨hq, hr⟩
          · exact Or.inl (D.rel.trans h₁ h₂)
          · exact Or.inr ⟨onNeck_of_rel (D.rel.symm h₁) hq, hr⟩
        · rcases h₂ with h₂ | ⟨-, hr⟩
          · exact Or.inr ⟨hp, onNeck_of_rel h₂ hq⟩
          · exact Or.inr ⟨hp, hr⟩ }

/-- The relation `neckSetoid` is decidable. -/
instance instDecidableRelNeckSetoid : DecidableRel D.neckSetoid.r :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- A port on a component through a new loop is related by `neckSetoid` to the ports on these
components. -/
theorem neckSetoid_iff_of_onNeck {p : Port (O.addLoops 2) O'} (hp : D.OnNeck p)
    (q : Port (O.addLoops 2) O') : D.neckSetoid.r p q ↔ D.OnNeck q :=
  ⟨fun h => h.elim (fun h' => onNeck_of_rel h' hp) fun h' => h'.2, fun h => Or.inr ⟨hp, h⟩⟩

/-- A port off the components through the new loops is related by `neckSetoid` to the ports of
its component of `D`. -/
theorem neckSetoid_iff_of_not_onNeck {p : Port (O.addLoops 2) O'} (hp : ¬ D.OnNeck p)
    (q : Port (O.addLoops 2) O') : D.neckSetoid.r p q ↔ D.rel.r p q :=
  ⟨fun h => h.elim id fun h' => absurd h'.1 hp, Or.inl⟩

/-- The relation generated by `D` and an annulus on the two new loops. -/
theorem capMerge_neck_iff (p q : Port (O.addLoops 2) O') :
    (capMerge D fun _ => 0).r p q ↔ D.neckSetoid.r p q := by
  constructor
  · intro h
    have key : (capMerge D fun _ => 0) ≤ D.neckSetoid := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with hab | ⟨j, j', rfl, rfl, -⟩
      · exact Or.inl hab
      · exact Or.inr ⟨D.onNeck_newPort j, D.onNeck_newPort j'⟩
    exact key h
  · have hab : (capMerge D fun _ => 0).r (newPort O O' 0) (newPort O O' 1) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨0, 1, rfl, rfl, rfl⟩)
    have h0 : ∀ p, D.OnNeck p → (capMerge D fun _ => 0).r (newPort O O' 0) p := by
      rintro p (hp | hp)
      · exact capMerge_of_rel D _ hp
      · exact (capMerge D fun _ => 0).trans hab (capMerge_of_rel D _ hp)
    rintro (h | ⟨hp, hq⟩)
    · exact capMerge_of_rel D _ h
    · exact (capMerge D fun _ => 0).trans ((capMerge D fun _ => 0).symm (h0 p hp)) (h0 q hq)

/-- Two ports of the stack of `neckOn O` and `D` are glued exactly when they stand for ports on
one component of `D` or on components of `D` through the two new loops. -/
theorem glue_neckOn_iff (z w : Mid O (O.addLoops 2) O') :
    ((neckOn O).glue D).r z w ↔ D.neckSetoid.r (dropCap z) (dropCap w) := by
  rw [glue_capOn_iff, capMerge_neck_iff]

/-- The genus of the component that an annulus on the two new loops makes of the components of
`D` through them: one more than the genus when they lie on one component of `D`, and the sum of
the two genera otherwise. -/
def neckGenus : ℕ :=
  D.genus (newPort O O' 0) +
    if D.rel.r (newPort O O' 0) (newPort O O' 1) then 1 else D.genus (newPort O O' 1)

/-- The cobordism `D` with an annulus glued to its two new bottom loops: the components of `D`
through the two new loops are joined into one component, of genus `D.neckGenus`, which is closed
when it meets no other port; the other components of `D` are kept. -/
def neckOff : Cobordism O O' where
  rel := D.neckSetoid.comap (oldPort 2)
  decRel := fun x y => D.instDecidableRelNeckSetoid (oldPort 2 x) (oldPort 2 y)
  rel_pair := fun i => Or.inl (D.rel_pair i)
  rel_pair' := fun i => Or.inl (D.rel_pair' i)
  genus := fun x => if D.OnNeck (oldPort 2 x) then D.neckGenus else D.genus (oldPort 2 x)
  genus_congr := fun x y h => by
    have h' : D.neckSetoid.r (oldPort 2 x) (oldPort 2 y) := h
    rcases h' with h' | ⟨hx, hy⟩
    · by_cases hx : D.OnNeck (oldPort 2 x)
      · rw [if_pos hx, if_pos (onNeck_of_rel h' hx)]
      · rw [if_neg hx, if_neg fun hy => hx (onNeck_of_rel (D.rel.symm h') hy)]
        exact D.genus_congr _ _ h'
    · rw [if_pos hx, if_pos hy]
  closed := D.closed + if ∀ x, ¬ D.OnNeck (oldPort 2 x) then {D.neckGenus} else 0

/-- The ports of `D` on the components through the two new loops form a union of components. -/
theorem onNeck_saturated : ∀ x ∈ univ.filter D.OnNeck, ∀ y, D.rel.r x y →
    y ∈ univ.filter D.OnNeck := by
  intro x hx y hxy
  rw [mem_filter] at hx ⊢
  exact ⟨mem_univ _, onNeck_of_rel hxy hx.2⟩

/-- The weights of the components of `D` through the two new loops, in terms of the genus of the
component that an annulus makes of them. -/
theorem sum_partWeight_onNeck :
    ∑ r ∈ (univ.filter D.OnNeck).image D.cls, partWeight (O.addLoops 2) O' (r.sup D.genus) r =
      4 - 2 * (D.neckGenus : ℤ) - (circleCount (O.addLoops 2) O' (univ.filter D.OnNeck) : ℤ)
        - ((pointCount (univ.filter D.OnNeck) / 2 : ℕ) : ℤ) := by
  rw [sum_partWeight_eq D _ D.onNeck_saturated]
  have himg : (univ.filter D.OnNeck).image D.cls =
      {D.cls (newPort O O' 0), D.cls (newPort O O' 1)} := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl (D.cls_eq_of_rel hp).symm
      · exact Or.inr (D.cls_eq_of_rel hp).symm
    · rintro (rfl | rfl)
      · exact ⟨_, D.onNeck_newPort 0, rfl⟩
      · exact ⟨_, D.onNeck_newPort 1, rfl⟩
  rw [himg]
  unfold neckGenus
  by_cases hab : D.rel.r (newPort O O' 0) (newPort O O' 1)
  · rw [if_pos hab, ← D.cls_eq_of_rel hab, pair_eq_singleton, card_singleton, sum_singleton,
      sup_genus_cls]
    push_cast
    ring
  · have hne : D.cls (newPort O O' 0) ≠ D.cls (newPort O O' 1) := fun h =>
      hab ((D.cls_eq_iff_mem).1 h.symm |> (mem_cls D).1)
    rw [if_neg hab, card_pair hne, sum_pair hne, sup_genus_cls, sup_genus_cls]
    push_cast
    exact rfl

/-- The weight of a glued component of the stack of `neckOn O` and `D`. -/
theorem glueWeight_neckOn (z : Mid O (O.addLoops 2) O') :
    (neckOn O).glueWeight D ((neckOn O).glueCls D z) =
      if D.OnNeck (dropCap z) then
        4 - 2 * (D.neckGenus : ℤ) - (circleCount (O.addLoops 2) O' (univ.filter D.OnNeck) : ℤ)
          - ((pointCount (univ.filter D.OnNeck) / 2 : ℕ) : ℤ)
      else D.weight (dropCap z) := by
  unfold glueWeight
  rw [sum_partWeight_neckOn, zero_add]
  split_ifs with h
  · have hS : (univ.filter fun p => upPort O p ∈ (neckOn O).glueCls D z) =
        univ.filter D.OnNeck := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_neckOn_iff, dropCap_upPort,
        D.neckSetoid_iff_of_onNeck h]
    rw [hS, sum_partWeight_onNeck]
  · have hS : (univ.filter fun p => upPort O p ∈ (neckOn O).glueCls D z) = D.cls (dropCap z) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_neckOn_iff, dropCap_upPort,
        D.neckSetoid_iff_of_not_onNeck h, mem_cls]
    rw [hS, sum_partWeight_cls]

/-- The old ports on a component of `D` with an annulus glued to its two new loops. -/
theorem cls_neckOff (x : Port O O') :
    D.neckOff.cls x = univ.filter fun y : Port O O' =>
      oldPort 2 y ∈ univ.filter fun p => D.neckSetoid.r (oldPort 2 x) p := by
  ext y
  simp only [mem_cls, mem_filter, mem_univ, true_and]
  rfl

/-- The weight of a component of `D` with an annulus glued to its two new loops. -/
theorem weight_neckOff (x : Port O O') :
    D.neckOff.weight x =
      if D.OnNeck (oldPort 2 x) then
        4 - 2 * (D.neckGenus : ℤ) - (circleCount (O.addLoops 2) O' (univ.filter D.OnNeck) : ℤ)
          - ((pointCount (univ.filter D.OnNeck) / 2 : ℕ) : ℤ)
      else D.weight (oldPort 2 x) := by
  unfold weight partWeight
  rw [cls_neckOff]
  split_ifs with h
  · have hS : (univ.filter fun p => D.neckSetoid.r (oldPort 2 x) p) = univ.filter D.OnNeck :=
      filter_congr fun p _ => D.neckSetoid_iff_of_onNeck h p
    have hnew : (univ.filter fun j : Fin 2 => newPort O O' j ∈ univ.filter D.OnNeck) = univ :=
      filter_true_of_mem fun j _ => mem_filter.2 ⟨mem_univ _, D.onNeck_newPort j⟩
    have hg : D.neckOff.genus x = D.neckGenus := if_pos h
    rw [hS, hg, circleCount_oldPort (univ.filter D.OnNeck), pointCount_oldPort, hnew]
    simp only [card_univ, Fintype.card_fin]
    push_cast
    ring
  · have hS : (univ.filter fun p => D.neckSetoid.r (oldPort 2 x) p) = D.cls (oldPort 2 x) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, D.neckSetoid_iff_of_not_onNeck h, mem_cls]
    have hnew : (univ.filter fun j : Fin 2 => newPort O O' j ∈ D.cls (oldPort 2 x)) = ∅ := by
      refine filter_eq_empty_iff.2 fun j _ hj => h ?_
      exact onNeck_of_rel (D.rel.symm ((mem_cls D).1 hj)) (D.onNeck_newPort j)
    have hg : D.neckOff.genus x = D.genus (oldPort 2 x) := if_neg h
    rw [hS, hg, circleCount_oldPort (D.cls (oldPort 2 x)), pointCount_oldPort, hnew]
    simp only [card_empty, add_zero]

/-- The composite of the cobordism that joins the two new loops by an annulus with a cobordism
`D` is `D` with an annulus glued to its two new loops. -/
theorem neckOn_comp : (neckOn O).comp D = D.neckOff := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · have h := D.glue_neckOn_iff (keepPort (O.addLoops 2) x) (keepPort (O.addLoops 2) y)
    rw [dropCap_keepPort, dropCap_keepPort] at h
    exact h
  · rw [weight_comp, glueWeight_neckOn, dropCap_keepPort, weight_neckOff]
  · change (neckOn O).closed + D.closed + _ = D.closed + _
    have h0 : (neckOn O).closed = 0 := rfl
    rw [h0, zero_add]
    congr 1
    have hkept : ∀ (z : Mid O (O.addLoops 2) O') (x : Port O O'),
        keepPort (O.addLoops 2) x ∈ (neckOn O).glueCls D z ↔
          D.neckSetoid.r (dropCap z) (oldPort 2 x) := by
      intro z x
      rw [mem_glueCls, glue_neckOn_iff, dropCap_keepPort]
    by_cases hc : ∀ x : Port O O', ¬ D.OnNeck (oldPort 2 x)
    · rw [if_pos hc]
      have hfil : ((univ.image ((neckOn O).glueCls D)).filter
          fun K => ∀ x, keepPort (O.addLoops 2) x ∉ K) =
          {(neckOn O).glueCls D (upPort O (newPort O O' 0))} := by
        ext K
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨z, rfl⟩, hz⟩
          rcases exists_oldPort_or_newPort (dropCap z) with ⟨x, hx⟩ | ⟨j, hj⟩
          · exact absurd ((hkept z x).2 (hx ▸ D.neckSetoid.refl _)) (hz x)
          · refine ((neckOn O).glueCls_eq_iff D).2 ?_
            rw [glue_neckOn_iff, dropCap_upPort, hj]
            exact Or.inr ⟨D.onNeck_newPort j, D.onNeck_newPort 0⟩
        · rintro rfl
          refine ⟨⟨_, rfl⟩, fun x hx => hc x ?_⟩
          rw [hkept, dropCap_upPort] at hx
          exact (D.neckSetoid_iff_of_onNeck (D.onNeck_newPort 0) _).1 hx
      rw [hfil]
      change Multiset.map _ {_} = _
      rw [Multiset.map_singleton]
      congr 1
      have h2 := (neckOn O).two_mul_glueGenus D (upPort O (newPort O O' 0))
      have hz : ∀ x, keepPort (O.addLoops 2) x ∉
          (neckOn O).glueCls D (upPort O (newPort O O' 0)) := by
        intro x hx
        rw [hkept, dropCap_upPort] at hx
        exact hc x ((D.neckSetoid_iff_of_onNeck (D.onNeck_newPort 0) _).1 hx)
      have hk : (univ.filter fun x => keepPort (O.addLoops 2) x ∈
          (neckOn O).glueCls D (upPort O (newPort O O' 0))) = (∅ : Finset (Port O O')) :=
        filter_eq_empty_iff.2 fun x _ => hz x
      have hpts : pointCount ((neckOn O).glueCls D (upPort O (newPort O O' 0))) = 0 := by
        unfold pointCount
        rw [card_eq_zero]
        exact filter_eq_empty_iff.2 fun i _ => hz (Sum.inl i)
      have hold : (univ.filter fun y : Port O O' => oldPort 2 y ∈ univ.filter D.OnNeck) = ∅ :=
        filter_eq_empty_iff.2 fun x _ hx => hc x (mem_filter.1 hx).2
      have hnew : (univ.filter fun j : Fin 2 => newPort O O' j ∈ univ.filter D.OnNeck) = univ :=
        filter_true_of_mem fun j _ => mem_filter.2 ⟨mem_univ _, D.onNeck_newPort j⟩
      have hcc := circleCount_oldPort (univ.filter D.OnNeck)
      have hpp := pointCount_oldPort (univ.filter D.OnNeck)
      rw [hold, hnew] at hcc
      rw [hold] at hpp
      rw [hk, hpts, glueWeight_neckOn, dropCap_upPort, if_pos (D.onNeck_newPort 0), hcc, ← hpp] at h2
      unfold circleCount pointCount at h2
      simp only [image_empty, card_empty, notMem_empty, filter_false, Nat.zero_div,
        Nat.cast_zero, add_zero, card_univ, Fintype.card_fin, zero_add] at h2
      omega
    · rw [if_neg hc]
      have hfil : ((univ.image ((neckOn O).glueCls D)).filter
          fun K => ∀ x, keepPort (O.addLoops 2) x ∉ K) = ∅ := by
        refine filter_eq_empty_iff.2 fun K hK hz => ?_
        obtain ⟨z, -, rfl⟩ := mem_image.1 hK
        rcases exists_oldPort_or_newPort (dropCap z) with ⟨x, hx⟩ | ⟨j, hj⟩
        · exact hz x ((hkept z x).2 (hx ▸ D.neckSetoid.refl _))
        · obtain ⟨x, hx⟩ := not_forall.1 hc
          refine hz x ((hkept z x).2 ?_)
          rw [hj]
          exact Or.inr ⟨D.onNeck_newPort j, not_not.1 hx⟩
      rw [hfil]
      rfl

end Neck

/-! ### The tube of the `4Tu` relation -/

/-- The cobordism `Cobordism.tube O a b` of the `4Tu` relation is a cap cobordism: the new loop
`b` lies on the surface of the new loop `a`, and every surface has genus `0`. -/
theorem tube_eq_capOn (O : Smoothing k) (a b : Fin 4) :
    Cobordism.tube O a b = capOn O (fun j => if j = b then a else j) fun _ => 0 := by
  have hl : ∀ x, tubeLabel O a b x = capLabel O (fun j => if j = b then a else j) x := by
    intro x
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · change tubeLabel O a b x = tubeLabel O a b y ↔ capLabel O _ x = capLabel O _ y
    rw [hl, hl]
  · rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl

end Cobordism

end BarNatan
