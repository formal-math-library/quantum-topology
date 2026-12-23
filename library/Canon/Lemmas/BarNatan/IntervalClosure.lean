/-
Closing the interval to a marked circle.
-/
import Canon.BarNatan.CobordismDegree
import Canon.Lemmas.BarNatan.DeformedMatrix
import Canon.Lemmas.BarNatan.IntervalGeneration
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Closing the interval

Closing the interval of a smoothing with two boundary points to a marked circle turns the
cobordisms between such smoothings into cobordisms between collections of circles.  It keeps the
weights of the components, so it commutes with composition.

## Main results

* `BarNatan.Cobordism.closeInterval_comp`, `BarNatan.Cobordism.closeInterval_id`: functoriality.
* `BarNatan.Cobordism.deformedEntry_mem_grading`: the matrices are homogeneous.
-/

namespace BarNatan

variable {O O' O'' : Smoothing 2}

/-- The circles of a smoothing with two boundary points, together with the interval closed to a
circle, the marked circle `none`. -/
def Smoothing.closeInterval (O : Smoothing 2) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Option O.Loop⟩

/-- The port that a port of the closed-up cobordism comes from, a marked circle standing for the
first side interval. -/
def closePort : Port O.closeInterval O'.closeInterval → Port O O'
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => l.elim (Sum.inl 0) fun l => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr l) => l.elim (Sum.inl 0) fun l => Sum.inr (Sum.inr l)

/-- A port as a port of the closed-up cobordism, a side interval standing for the marked circle
at the top. -/
def topPort : Port O O' → Port O.closeInterval O'.closeInterval
  | Sum.inl _ => Sum.inr (Sum.inr (none : Option O'.Loop))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (some l : Option O.Loop))
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (some l : Option O'.Loop))

/-- The place in the stack that a place in the stack of closed-up cobordisms comes from. -/
def closeMid : Cobordism.Mid O.closeInterval O'.closeInterval O''.closeInterval →
    Cobordism.Mid O O' O''
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => l.elim (Sum.inl 0) fun l => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => l.elim (Sum.inl 0) fun l => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr l)) => l.elim (Sum.inl 0) fun l => Sum.inr (Sum.inr (Sum.inr l))

/-- A place in the stack as one in the stack of closed-up cobordisms, a side interval standing for
the marked circle in the middle. -/
def midPort : Cobordism.Mid O O' O'' →
    Cobordism.Mid O.closeInterval O'.closeInterval O''.closeInterval
  | Sum.inl _ => Sum.inr (Sum.inr (Sum.inl (none : Option O'.Loop)))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (some l : Option O.Loop))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inl (some l : Option O'.Loop)))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr (some l : Option O''.Loop)))

namespace Cobordism

open Finset

theorem rel_inl_zero (C : Cobordism O O') (i : Fin 2) : C.rel.r (Sum.inl 0) (Sum.inl i) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact C.rel.refl _
  · have := C.rel_pair (0 : Fin 2)
    rwa [O.pair_eq_rev] at this

theorem rel_closePort_topPort (C : Cobordism O O') (p : Port O O') :
    C.rel.r p (closePort (topPort p)) := by
  rcases p with i | l | l
  · exact C.rel.symm (C.rel_inl_zero i)
  · exact C.rel.refl _
  · exact C.rel.refl _

/-- The cobordism between collections of circles obtained by closing the interval: the component
of the interval is bounded by the two marked circles in place of its boundary curve through the
side intervals. -/
def closeInterval (C : Cobordism O O') : Cobordism O.closeInterval O'.closeInterval where
  rel := Setoid.comap closePort C.rel
  decRel := fun x y => C.decRel (closePort x) (closePort y)
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus x := C.genus (closePort x)
  genus_congr _ _ h := C.genus_congr _ _ h
  closed := C.closed

theorem closePort_topPort_rel (C : Cobordism O O') (x : Port O.closeInterval O'.closeInterval) :
    C.closeInterval.rel.r x (topPort (closePort x)) :=
  C.rel_closePort_topPort (closePort x)

/-- Counting the elements of an option type with a property. -/
theorem card_filter_option {α : Type*} [Fintype α] (p : Option α → Prop) [DecidablePred p] :
    #{o | p o} = (if p none then 1 else 0) + #{a | p (some a)} := by
  rw [card_filter, Fintype.sum_option, ← card_filter]

/-- Closing the interval keeps the weights. -/
theorem weight_closeInterval (C : Cobordism O O') (x : Port O.closeInterval O'.closeInterval) :
    C.closeInterval.weight x = C.weight (closePort x) := by
  by_cases h : C.rel.r (closePort x) (Sum.inl 0)
  · have hp : ∀ i, C.rel.r (closePort x) (Sum.inl i) :=
      fun i => C.rel.trans h (C.rel_inl_zero i)
    have hc : circleCount O.closeInterval O'.closeInterval (C.closeInterval.cls x) =
        circleCount O O' (C.cls (closePort x)) + 1 := by
      have hf : (univ.filter fun i : Fin 2 => (Sum.inl i : Port O O') ∈ C.cls (closePort x)) =
          univ := filter_true_of_mem fun i _ => (mem_cls C).2 (hp i)
      have hcard : ((univ : Finset (Fin 2)).image fun i =>
          univ.filter (O.SameCircle O' i)).card = 1 := by
        have hs : ∀ i j : Fin 2, O.SameCircle O' i j := by
          intro i j
          refine ⟨0, ?_⟩
          simp only [Fin.val_zero, Function.iterate_zero, id_eq, Smoothing.pair_eq_rev]
          revert i j
          decide
        rw [show (fun i : Fin 2 => univ.filter (O.SameCircle O' i)) = fun _ => univ from
          funext fun i => filter_true_of_mem fun j _ => hs i j,
          image_const ⟨0, mem_univ _⟩, card_singleton]
      unfold circleCount
      rw [hf, hcard, univ_eq_empty, filter_empty, image_empty, card_empty, card_filter_sum,
        card_filter_sum]
      simp only [mem_cls]
      erw [card_filter_option (α := O.Loop) (fun o => C.closeInterval.rel.r x (Sum.inr (Sum.inl o))),
        card_filter_option (α := O'.Loop)
          (fun o => C.closeInterval.rel.r x (Sum.inr (Sum.inr o)))]
      erw [if_pos h]
      change 0 + (1 + #{a | C.rel.r (closePort x) (Sum.inr (Sum.inl a))} +
        (1 + #{a | C.rel.r (closePort x) (Sum.inr (Sum.inr a))})) = _
      omega
    have hp2 : pointCount (C.cls (closePort x)) = 2 := by
      rw [pointCount, filter_true_of_mem fun i _ => (mem_cls C).2 (hp i), card_univ,
        Fintype.card_fin]
    have hp0 : pointCount (C.closeInterval.cls x) = 0 := rfl
    unfold weight partWeight
    rw [hc, hp2, hp0]
    change (2 : ℤ) - 2 * ((C.genus (closePort x) : ℕ) : ℤ) - _ - _ = _
    push_cast
    omega
  · have hp : ∀ i, ¬ C.rel.r (closePort x) (Sum.inl i) :=
      fun i hi => h (C.rel.trans hi (C.rel.symm (C.rel_inl_zero i)))
    have hc : circleCount O.closeInterval O'.closeInterval (C.closeInterval.cls x) =
        circleCount O O' (C.cls (closePort x)) := by
      have hf : (univ.filter fun i : Fin 2 => (Sum.inl i : Port O O') ∈ C.cls (closePort x)) =
          ∅ := filter_eq_empty_iff.2 fun i _ hi => hp i ((mem_cls C).1 hi)
      unfold circleCount
      rw [hf, univ_eq_empty, filter_empty, image_empty, card_filter_sum, card_filter_sum]
      simp only [mem_cls]
      erw [card_filter_option (α := O.Loop) (fun o => C.closeInterval.rel.r x (Sum.inr (Sum.inl o))),
        card_filter_option (α := O'.Loop)
          (fun o => C.closeInterval.rel.r x (Sum.inr (Sum.inr o)))]
      erw [if_neg h]
      change _ + (0 + #{a | C.rel.r (closePort x) (Sum.inr (Sum.inl a))} +
        (0 + #{a | C.rel.r (closePort x) (Sum.inr (Sum.inr a))})) = _
      simp
    have hp2 : pointCount (C.cls (closePort x)) = 0 := by
      rw [pointCount, filter_eq_empty_iff.2 fun i _ hi => hp i ((mem_cls C).1 hi), card_empty]
    have hp0 : pointCount (C.closeInterval.cls x) = 0 := rfl
    unfold weight partWeight
    rw [hc, hp2, hp0]
    rfl

theorem closePort_eq_lowPort (x : Port O.closeInterval O'.closeInterval) :
    closeMid (lowPort O''.closeInterval x) = lowPort O'' (closePort x) := by
  rcases x with i | (_ | l) | (_ | l)
  · exact i.elim0
  all_goals rfl

theorem closePort_eq_upPort (x : Port O'.closeInterval O''.closeInterval) :
    closeMid (upPort O.closeInterval x) = upPort O (closePort x) := by
  rcases x with i | (_ | l) | (_ | l)
  · exact i.elim0
  all_goals rfl

theorem closePort_eq_keepPort (x : Port O.closeInterval O''.closeInterval) :
    closeMid (keepPort O'.closeInterval x) = keepPort O' (closePort x) := by
  rcases x with i | (_ | l) | (_ | l)
  · exact i.elim0
  all_goals rfl

/-- Two places of the stack of closed-up cobordisms are glued exactly when the places they come
from are. -/
theorem glue_closeInterval (C : Cobordism O O') (C' : Cobordism O' O'')
    (x y : Mid O.closeInterval O'.closeInterval O''.closeInterval) :
    (C.closeInterval.glue C'.closeInterval).r x y ↔ (C.glue C').r (closeMid x) (closeMid y) := by
  set G := C.closeInterval.glue C'.closeInterval with hG
  have hlow : ∀ p : Port O O',
      G.r (lowPort O''.closeInterval (topPort p)) (midPort (lowPort O'' p)) := by
    rintro (i | l | l) <;> exact G.refl _
  have hup : ∀ p : Port O' O'',
      G.r (upPort O.closeInterval (topPort p)) (midPort (upPort O p)) := by
    rintro (i | l | l)
    · refine C.closeInterval.glue_upPort C'.closeInterval (q := Sum.inr (Sum.inl none)) ?_
      exact C'.rel.refl _
    all_goals exact G.refl _
  constructor
  · intro h
    have key : G ≤ Setoid.comap closeMid (C.glue C') := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        change (C.glue C').r (closeMid _) (closeMid _)
        rw [closePort_eq_lowPort, closePort_eq_lowPort]
        exact C.glue_lowPort C' hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change (C.glue C').r (closeMid _) (closeMid _)
        rw [closePort_eq_upPort, closePort_eq_upPort]
        exact C.glue_upPort C' hpq
    exact key h
  · intro h
    have hback : ∀ z, G.r z (midPort (closeMid z)) := by
      rintro (i | (_ | l) | (_ | l) | (_ | l))
      · exact i.elim0
      · refine C.closeInterval.glue_lowPort C'.closeInterval (p := Sum.inr (Sum.inl none))
          (q := Sum.inr (Sum.inr none)) ?_
        exact C.rel.refl _
      · exact G.refl _
      · exact G.refl _
      · exact G.refl _
      · refine C.closeInterval.glue_upPort C'.closeInterval (p := Sum.inr (Sum.inr none))
          (q := Sum.inr (Sum.inl none)) ?_
        exact C'.rel.refl _
      · exact G.refl _
    have key : C.glue C' ≤ Setoid.comap midPort G := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        refine G.trans (G.symm (hlow p)) (G.trans ?_ (hlow q))
        refine C.closeInterval.glue_lowPort C'.closeInterval ?_
        exact C.rel.trans (C.rel.symm (C.rel_closePort_topPort p))
          (C.rel.trans hpq (C.rel_closePort_topPort q))
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        refine G.trans (G.symm (hup p)) (G.trans ?_ (hup q))
        refine C.closeInterval.glue_upPort C'.closeInterval ?_
        exact C'.rel.trans (C'.rel.symm (C'.rel_closePort_topPort p))
          (C'.rel.trans hpq (C'.rel_closePort_topPort q))
    exact G.trans (hback x) (G.trans (key h) (G.symm (hback y)))

/-- The weights of the components of a closed-up cobordism over a union of components. -/
theorem sum_partWeight_closeInterval (C : Cobordism O O') (S : Finset (Port O O'))
    (hS : ∀ x ∈ S, ∀ y, C.rel.r x y → y ∈ S) :
    ∑ r ∈ (univ.filter fun p => closePort p ∈ S).image C.closeInterval.cls,
        partWeight O.closeInterval O'.closeInterval (r.sup C.closeInterval.genus) r =
      ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r := by
  refine sum_nbij' (fun r => univ.filter fun p => ∃ q ∈ r, C.rel.r (closePort q) p)
    (fun r => univ.filter fun q => closePort q ∈ r) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    refine mem_image.2 ⟨closePort q, (mem_filter.1 hq).2, ?_⟩
    ext p
    simp only [mem_cls, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨q, C.closeInterval.rel.refl q, h⟩,
      fun ⟨q', h, h'⟩ => C.rel.trans h h'⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    have hm := hS p hp _ (C.rel_closePort_topPort p)
    refine mem_image.2 ⟨topPort p, mem_filter.2 ⟨mem_univ _, hm⟩, ?_⟩
    ext q
    simp only [mem_cls, mem_filter, mem_univ, true_and]
    exact ⟨fun h => C.rel.trans (C.rel_closePort_topPort p) h,
      fun h => C.rel.trans (C.rel.symm (C.rel_closePort_topPort p)) h⟩
  · intro r hr
    obtain ⟨q, -, rfl⟩ := mem_image.1 hr
    ext q'
    simp only [mem_cls, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨u, hu, hu'⟩ => C.rel.trans hu hu', fun h => ⟨q, C.closeInterval.rel.refl q, h⟩⟩
  · intro r hr
    obtain ⟨p, -, rfl⟩ := mem_image.1 hr
    ext p'
    simp only [mem_cls, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨u, hu, hu'⟩ => C.rel.trans hu hu', fun h => ⟨topPort p,
      C.rel_closePort_topPort p, C.rel.trans (C.rel.symm (C.rel_closePort_topPort p)) h⟩⟩
  · intro r hr
    obtain ⟨q, -, rfl⟩ := mem_image.1 hr
    have h : (univ.filter fun p => ∃ u ∈ C.closeInterval.cls q, C.rel.r (closePort u) p) =
        C.cls (closePort q) := by
      ext p
      simp only [mem_cls, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨u, hu, hu'⟩ => C.rel.trans hu hu', fun h => ⟨q, C.closeInterval.rel.refl q, h⟩⟩
    rw [h, sup_genus_cls, sup_genus_cls]
    exact C.weight_closeInterval q

theorem glueWeight_closeInterval (C : Cobordism O O') (C' : Cobordism O' O'')
    (z : Mid O.closeInterval O'.closeInterval O''.closeInterval) :
    C.closeInterval.glueWeight C'.closeInterval (C.closeInterval.glueCls C'.closeInterval z) =
      C.glueWeight C' (C.glueCls C' (closeMid z)) := by
  unfold glueWeight
  congr 1
  · rw [← sum_partWeight_closeInterval C _ fun x hx y hxy => mem_filter.2
      ⟨mem_univ _, C.lowPort_mem_glueCls C' _ (mem_filter.1 hx).2 hxy⟩]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_closeInterval,
      closePort_eq_lowPort]
  · rw [← sum_partWeight_closeInterval C' _ fun x hx y hxy => mem_filter.2
      ⟨mem_univ _, C.upPort_mem_glueCls C' _ (mem_filter.1 hx).2 hxy⟩]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_closeInterval,
      closePort_eq_upPort]

theorem midPort_closeMid_of_not_keep (C : Cobordism O O') (C' : Cobordism O' O'')
    {u : Mid O O' O''} (hu : ∀ x, keepPort O' x ∉ C.glueCls C' u) :
    closeMid (midPort u) = u := by
  rcases u with i | l | l | l
  · exact absurd ((mem_glueCls C C').2 ((C.glue C').refl _)) (hu (Sum.inl i))
  all_goals rfl

/-- **Closing the interval commutes with composition.** -/
theorem closeInterval_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    (C.comp C').closeInterval = C.closeInterval.comp C'.closeInterval := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · refine Iff.trans ?_ (glue_closeInterval C C' (keepPort _ x) (keepPort _ y)).symm
    rw [closePort_eq_keepPort, closePort_eq_keepPort]
    exact Iff.rfl
  · rw [weight_closeInterval, weight_comp, weight_comp, glueWeight_closeInterval,
      closePort_eq_keepPort]
  · change C.closed + C'.closed + _ = C.closed + C'.closed + _
    congr 1
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (nodup _) (nodup _)
      (fun K _ => univ.filter fun z => closeMid z ∈ K) ?_ ?_ ?_ ?_
    · intro K hK
      rw [mem_val, mem_filter] at hK ⊢
      obtain ⟨hK, hkeep⟩ := hK
      obtain ⟨u, -, rfl⟩ := mem_image.1 hK
      refine ⟨mem_image.2 ⟨midPort u, mem_univ _, ?_⟩, fun x hx => hkeep (closePort x) ?_⟩
      · ext z
        simp only [mem_glueCls, glue_closeInterval, mem_filter, mem_univ, true_and,
          midPort_closeMid_of_not_keep C C' hkeep]
      · rw [mem_filter, closePort_eq_keepPort] at hx
        exact hx.2
    · intro K hK K' hK' h
      rw [mem_val, mem_filter] at hK hK'
      obtain ⟨u, -, rfl⟩ := mem_image.1 hK.1
      obtain ⟨u', -, rfl⟩ := mem_image.1 hK'.1
      have h' : midPort u ∈ univ.filter fun z => closeMid z ∈ C.glueCls C' u' := by
        rw [← h]
        simp only [mem_filter, mem_univ, true_and, mem_glueCls,
          midPort_closeMid_of_not_keep C C' hK.2]
        exact (C.glue C').refl _
      simp only [mem_filter, mem_univ, true_and, mem_glueCls,
        midPort_closeMid_of_not_keep C C' hK.2] at h'
      exact ((C.glueCls_eq_iff C').2 h').symm
    · intro K hK
      rw [mem_val, mem_filter] at hK
      obtain ⟨z, -, rfl⟩ := mem_image.1 hK.1
      have hz : ∀ x, keepPort O' x ∉ C.glueCls C' (closeMid z) := by
        intro x hx
        rcases x with i | l | l
        · refine hK.2 (Sum.inr (Sum.inl (none : Option O.Loop))) ?_
          rw [mem_glueCls, glue_closeInterval, closePort_eq_keepPort]
          rw [mem_glueCls] at hx
          exact (C.glue C').trans hx (C.glue_lowPort C' (C.rel.symm (C.rel_inl_zero i)))
        · refine hK.2 (Sum.inr (Sum.inl (some l : Option O.Loop))) ?_
          rw [mem_glueCls, glue_closeInterval, closePort_eq_keepPort]
          exact (mem_glueCls C C').1 hx
        · refine hK.2 (Sum.inr (Sum.inr (some l : Option O''.Loop))) ?_
          rw [mem_glueCls, glue_closeInterval, closePort_eq_keepPort]
          exact (mem_glueCls C C').1 hx
      refine ⟨C.glueCls C' (closeMid z),
        mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), hz⟩, ?_⟩
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_glueCls, glue_closeInterval]
    · intro K hK
      rw [mem_val, mem_filter] at hK
      obtain ⟨u, -, rfl⟩ := mem_image.1 hK.1
      have hu := midPort_closeMid_of_not_keep C C' hK.2
      have he : (univ.filter fun z => closeMid z ∈ C.glueCls C' u) =
          C.closeInterval.glueCls C'.closeInterval (midPort u) := by
        ext z
        simp only [mem_glueCls, glue_closeInterval, mem_filter, mem_univ, true_and, hu]
      rw [he]
      have h1 := C.two_mul_glueGenus C' u
      have h2 := C.closeInterval.two_mul_glueGenus C'.closeInterval (midPort u)
      rw [glueWeight_closeInterval, hu] at h2
      have hk1 : (univ.filter fun x => keepPort O' x ∈ C.glueCls C' u) = ∅ :=
        filter_eq_empty_iff.2 fun x _ => hK.2 x
      have hk2 : (univ.filter fun x => keepPort O'.closeInterval x ∈
          C.closeInterval.glueCls C'.closeInterval (midPort u)) = ∅ := by
        refine filter_eq_empty_iff.2 fun x _ hx => hK.2 (closePort x) ?_
        rw [← he, mem_filter, closePort_eq_keepPort] at hx
        exact hx.2
      have hp1 : pointCount (C.glueCls C' u) = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => hK.2 (Sum.inl i))
      have hp2 : pointCount (C.closeInterval.glueCls C'.closeInterval (midPort u)) = 0 := rfl
      rw [hk1, hp1] at h1
      rw [hk2, hp2] at h2
      simp [circleCount] at h1 h2
      omega

/-- **Closing the interval of a product gives a product.** -/
theorem closeInterval_id (O : Smoothing 2) :
    (Cobordism.id O).closeInterval = Cobordism.id O.closeInterval := by
  refine ext' (fun x y => ?_) (fun x => rfl) rfl
  have h0 : idLabel O (Sum.inl 0) = Sum.inl 0 := by
    change Sum.inl (min (0 : Fin 2) (O.pair 0)) = Sum.inl 0
    rw [O.pair_eq_rev]
    rfl
  change idLabel O (closePort x) = idLabel O (closePort y) ↔
    idLabel O.closeInterval x = idLabel O.closeInterval y
  rcases x with i | (_ | l) | (_ | l) <;> rcases y with j | (_ | m) | (_ | m) <;>
    first
    | exact i.elim0
    | exact j.elim0
    | (simp only [closePort, Option.elim_none, Option.elim_some, h0] <;>
        simp [idLabel, Smoothing.closeInterval])

/-- The graded pieces of a ring absorb finite sums of degrees under products. -/
theorem multiset_prod_mem_graded {R : Type*} [CommRing R] {σ : Type*} [SetLike σ R]
    (𝒜 : ℤ → σ) [SetLike.GradedMonoid 𝒜] (s : Multiset ℕ) (d : ℕ → ℤ) (f : ℕ → R)
    (h : ∀ g, f g ∈ 𝒜 (d g)) : (s.map f).prod ∈ 𝒜 (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | cons g s ih => simpa using SetLike.GradedMul.mul_mem (h g) ih

/-- The matrices are homogeneous when `c` has degree `2`: a surface shifts the degrees of the
states by its degree, the power of `c` taken into account. -/
theorem deformedEntry_mem_grading {R : Type*} [CommRing R] (c : R) (𝒜 : ℤ → Submodule ℤ R)
    [SetLike.GradedMonoid 𝒜] (hc : c ∈ 𝒜 2) {A A' : Smoothing 0} (C : Cobordism A A')
    (S : Finset A.Loop) (S' : Finset A'.Loop) :
    deformedEntry c C S S' ∈ 𝒜 (A.stateDegree S + C.deg - A'.stateDegree S') := by
  have hnat : ∀ n : ℕ, (n : R) ∈ 𝒜 0 := fun n => by
    rw [← nsmul_one]
    exact nsmul_mem (SetLike.one_mem_graded 𝒜) n
  have hf : ∀ g m b, deformedFactor c g m b ∈ 𝒜 (2 - 2 * ((g + m : ℕ) : ℤ)) := by
    intro g m b
    unfold deformedFactor
    split_ifs with h1 h0
    · rw [h1]
      have : (2 : R) ^ g = ((2 ^ g : ℕ) : R) := by push_cast; rfl
      rw [this]
      exact hnat _
    · rw [h0]
      have := SetLike.GradedMul.mul_mem (sub_mem (hnat b) (SetLike.one_mem_graded 𝒜)) hc
      rw [zero_add] at this
      exact this
    · exact zero_mem _
  have hprod := SetLike.GradedMul.mul_mem
    (SetLike.prod_mem_graded (A := 𝒜)
      (fun r : Finset (Port A A') => 2 - 2 * ((r.sup C.genus + markCount S S' r : ℕ) : ℤ))
      (fun r => deformedFactor c (r.sup C.genus) (markCount S S' r) (topCount r))
      (F := univ.image C.cls) fun r _ => hf _ _ _)
    (multiset_prod_mem_graded 𝒜 C.closed (fun g => 2 - 2 * ((g + 0 : ℕ) : ℤ))
      (fun g => deformedFactor c g 0 0) fun g => hf g 0 0)
  unfold deformedEntry
  convert hprod using 2
  have hm : ∑ r ∈ univ.image C.cls, (markCount S S' r : ℤ) = (S.card : ℤ) + S'ᶜ.card := by
    simp only [markCount_eq, Nat.cast_add, sum_add_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, C.sum_card_filter_mem, C.sum_card_filter_mem,
      card_image_of_injective _ fun a b h => Sum.inl_injective (Sum.inr_injective h),
      card_image_of_injective _ fun a b h => Sum.inr_injective (Sum.inr_injective h)]
  have hcc : ∑ r ∈ univ.image C.cls, (circleCount A A' r : ℤ) =
      (Fintype.card A.Loop : ℤ) + Fintype.card A'.Loop := by
    simp only [circleCount_eq]
    rw [← Nat.cast_sum, C.sum_card_filter_mem, card_univ]
    simp [Port]
  have hcompl : (S'ᶜ.card : ℤ) = Fintype.card A'.Loop - S'.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ S')]
  unfold deg eulerChar Smoothing.stateDegree
  simp only [Nat.cast_add, add_zero, mul_add, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, hm, hcc, hcompl]
  norm_num
  ring

end Cobordism

end BarNatan
