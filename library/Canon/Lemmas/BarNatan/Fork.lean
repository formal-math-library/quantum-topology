import Canon.Lemmas.BarNatan.CompId

/-!
# Gluing surfaces with one ingoing circle

A *fork* is a cobordism between collections of circles all of whose components have genus `0` and
exactly one ingoing circle. Gluing a fork with at least one outgoing circle on every component to a
cobordism changes neither the components of the cobordism nor their genera.

## Main definitions

* `BarNatan.Cobordism.fork f`: the fork whose outgoing circle `l` lies on the component of the
  ingoing circle `f l`.
* `BarNatan.Cobordism.pullTop f C`: the cobordism `C` with other outgoing circles.

## Main result

* `BarNatan.Cobordism.comp_fork`: the fork of `f` atop `C` is `C.pullTop f`.
-/

open Finset

namespace BarNatan

namespace Cobordism

variable {O P Q : Smoothing 0} (f : Q.Loop → P.Loop) (C : Cobordism O P)

/-- The component of a port of a fork. -/
def forkLabel : Port P Q → P.Loop :=
  Sum.elim (fun i => i.elim0) (Sum.elim id f)

/-- The surfaces of genus `0` on the circles of `P`: the circle `l` of `Q` lies on the surface of
the circle `f l` of `P`. -/
def fork : Cobordism P Q where
  rel := Setoid.ker (forkLabel f)
  decRel x y := inferInstanceAs (Decidable (forkLabel f x = forkLabel f y))
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus _ := 0
  genus_congr _ _ _ := rfl
  closed := 0

/-- The surface in which the circle `l` of `Q` lies on the component of the circle `f l` of `C`. -/
def pullTop : Cobordism O Q where
  rel := C.rel.comap (Sum.map id (Sum.map id f))
  decRel _ _ := C.decRel _ _
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus x := C.genus (Sum.map id (Sum.map id f) x)
  genus_congr _ _ h := C.genus_congr _ _ h
  closed := C.closed

/-- The port of `C` for a port of the stack of `C` and a fork. -/
def dropFork : Mid O P Q → Port O P :=
  Sum.map id (Sum.map id (Sum.elim id f))

/-- A port of `C` in the stack gives itself. -/
theorem dropFork_lowPort (p : Port O P) : dropFork f (lowPort Q p) = p := by
  rcases p with i | i | i <;> rfl

/-- An outer port of the stack gives the port of `C` on the same component. -/
theorem dropFork_keepPort (x : Port O Q) :
    dropFork f (keepPort P x) = Sum.map id (Sum.map id f) x := by
  rcases x with i | i | i <;> rfl

/-- A port of the fork gives the circle between the two surfaces on its component. -/
theorem dropFork_upPort (p : Port P Q) :
    dropFork f (upPort O p) = Sum.inr (Sum.inr (forkLabel f p)) := by
  rcases p with i | i | i
  · exact i.elim0
  · rfl
  · rfl

/-- Two ports of the stack of `C` and a fork are glued exactly if the corresponding ports of `C` lie
on one component. -/
theorem glue_fork_iff (x y : Mid O P Q) :
    (C.glue (fork f)).r x y ↔ C.rel.r (dropFork f x) (dropFork f y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : C.glue (fork f) ≤ C.rel.comap (dropFork f) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        change C.rel.r (dropFork f _) (dropFork f _)
        rwa [dropFork_lowPort, dropFork_lowPort]
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change C.rel.r (dropFork f _) (dropFork f _)
        rw [dropFork_upPort, dropFork_upPort, show forkLabel f p = forkLabel f q from hpq]
    exact key h
  · have hx : ∀ z, (C.glue (fork f)).r z (lowPort Q (dropFork f z)) := by
      rintro (i | i | i | i)
      · exact i.elim0
      · exact (C.glue (fork f)).refl _
      · exact (C.glue (fork f)).refl _
      · exact C.glue_upPort (fork f) (p := Sum.inr (Sum.inr i)) (q := Sum.inr (Sum.inl (f i))) rfl
    exact (C.glue (fork f)).trans (hx x)
      ((C.glue (fork f)).trans (C.glue_lowPort (fork f) h) ((C.glue (fork f)).symm (hx y)))

/-- The weight of a connected surface between circles. -/
theorem partWeight_eq (O P : Smoothing 0) (g : ℕ) (K : Finset (Port O P)) :
    partWeight O P g K =
      2 - 2 * (g : ℤ) - (univ.filter fun l : O.Loop => Sum.inr (Sum.inl l) ∈ K).card -
        (univ.filter fun l : P.Loop => Sum.inr (Sum.inr l) ∈ K).card := by
  have h := card_filter_sum fun l : O.Loop ⊕ P.Loop => (Sum.inr l : Port O P) ∈ K
  unfold partWeight circleCount pointCount
  rw [h]
  simp
  ring

/-- The weight of a component of a fork. -/
theorem weight_fork (i : P.Loop) : (fork f).weight (Sum.inr (Sum.inl i)) =
    1 - ((univ.filter fun j => f j = i).card : ℤ) := by
  have h : (univ.filter fun l : P.Loop =>
      Sum.inr (Sum.inl l) ∈ (fork f).cls (Sum.inr (Sum.inl i))) = {i} := by
    ext l
    rw [mem_filter, mem_cls, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩
  have h' : (univ.filter fun l : Q.Loop =>
      Sum.inr (Sum.inr l) ∈ (fork f).cls (Sum.inr (Sum.inl i))) =
        univ.filter fun j => f j = i := by
    ext l
    rw [mem_filter, mem_cls, mem_filter]
    exact and_congr_right fun _ => eq_comm
  rw [weight, partWeight_eq, h, h', card_singleton]
  simp [fork]

/-- Gluing a fork to a cobordism changes only the outgoing circles. -/
theorem comp_fork (hf : Function.Surjective f) : C.comp (fork f) = C.pullTop f := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · have h := glue_fork_iff f C (keepPort _ x) (keepPort _ y)
    rw [dropFork_keepPort, dropFork_keepPort] at h
    exact h
  · rw [weight_comp]
    unfold glueWeight
    set x' : Port O P := Sum.map id (Sum.map id f) x with hx'
    have h1 : (univ.filter fun p => lowPort Q p ∈ C.glueCls (fork f) (keepPort P x)) =
        C.cls x' := by
      ext p
      rw [mem_filter, mem_glueCls, mem_cls, glue_fork_iff, dropFork_keepPort, dropFork_lowPort]
      exact and_iff_right (mem_univ _)
    set I : Finset P.Loop := univ.filter fun i => Sum.inr (Sum.inr i) ∈ C.cls x' with hI
    have h2 : (univ.filter fun p => upPort O p ∈ C.glueCls (fork f) (keepPort P x)).image
        (fork f).cls = I.image fun i => (fork f).cls (Sum.inr (Sum.inl i)) := by
      ext r
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_glueCls, glue_fork_iff,
        dropFork_keepPort, dropFork_upPort, hI, mem_cls]
      refine ⟨fun ⟨p, hp, e⟩ => ⟨_, hp, ?_⟩, fun ⟨i, hi, e⟩ => ⟨Sum.inr (Sum.inl i), hi, e⟩⟩
      rw [← e]
      exact (fork f).cls_eq_of_rel rfl
    have h3 : Set.InjOn (fun i => (fork f).cls (Sum.inr (Sum.inl i))) (I : Set P.Loop) :=
      fun i _ j _ h => ((fork f).cls_eq_iff_mem.1 h.symm |> (fork f).mem_cls.1)
    have h4 : ∀ i, partWeight P Q (((fork f).cls (Sum.inr (Sum.inl i))).sup (fork f).genus)
        ((fork f).cls (Sum.inr (Sum.inl i))) = 1 - ((univ.filter fun j => f j = i).card : ℤ) :=
      fun i => by
        rw [sup_genus_cls]
        exact weight_fork f i
    have h5 : (univ.filter fun l : Q.Loop => Sum.inr (Sum.inr l) ∈ (C.pullTop f).cls x).card =
        ∑ i ∈ I, (univ.filter fun j => f j = i).card := by
      have hm : ∀ l, Sum.inr (Sum.inr l) ∈ (C.pullTop f).cls x ↔ f l ∈ I := fun l => by
        rw [hI, mem_filter, mem_cls, mem_cls]
        exact (and_iff_right (mem_univ _)).symm
      rw [card_eq_sum_card_fiberwise (f := f) (t := I) fun l hl => (hm l).1 (mem_filter.1 hl).2]
      refine sum_congr rfl fun i hi => congrArg card (ext fun l => ?_)
      simp only [mem_filter, mem_univ, true_and, hm]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
    rw [h1, sum_partWeight_cls, h2, sum_image h3, sum_congr rfl fun i _ => h4 i, weight, weight,
      partWeight_eq, partWeight_eq, h5]
    have h6 : (univ.filter fun l : O.Loop => Sum.inr (Sum.inl l) ∈ (C.pullTop f).cls x) =
        univ.filter fun l : O.Loop => Sum.inr (Sum.inl l) ∈ C.cls x' :=
      ext fun l => by simp only [mem_filter, mem_cls]; rfl
    rw [h6, ← hI, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    push_cast
    change _ = 2 - 2 * (C.genus x' : ℤ) - _ - _
    ring
  · have h : ((univ.image (C.glueCls (fork f))).filter fun K => ∀ x, keepPort P x ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨z, -, rfl⟩ := mem_image.1 hK
      obtain ⟨x, h⟩ : ∃ x : Port O Q, Sum.map id (Sum.map id f) x = dropFork f z := by
        rcases dropFork f z with i | l | l
        · exact i.elim0
        · exact ⟨Sum.inr (Sum.inl l), rfl⟩
        · obtain ⟨j, rfl⟩ := hf l
          exact ⟨Sum.inr (Sum.inr j), rfl⟩
      refine hx x ?_
      rw [mem_glueCls, glue_fork_iff, dropFork_keepPort, h]
    change C.closed + 0 + _ = C.closed
    rw [h]
    simp

end Cobordism

end BarNatan
