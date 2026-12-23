/-
The matrices of connected surfaces and of disjoint unions.
-/
import Canon.Lemmas.BarNatan.IntervalMatrix
import Mathlib.Data.Finset.Sum

/-!
# Connected surfaces and disjoint unions in the field theory with one interval

The coefficient of a connected surface is a single factor; the coefficient of a disjoint union is
the product of the coefficients of its parts.

## Main results

* `BarNatan.Cobordism.intervalEntry_connected`.
* `BarNatan.Cobordism.deformedEntry_split`, `BarNatan.Cobordism.intervalEntry_disjointUnion`.
* `BarNatan.Cobordism.deformedEntry_transport`, `BarNatan.Cobordism.intervalEntry_transport`.
-/

namespace BarNatan

open Finset

namespace Cobordism

variable {R : Type*} [CommRing R] (c : R)

section Closed

variable {O O' P P' Q Q' : Smoothing 0}

/-- The entry of a connected surface with boundary is its factor. -/
theorem deformedEntry_connected (g : ℕ) (x : Port O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    deformedEntry c (connected O O' g) S S' =
      deformedFactor c g (S.card + S'ᶜ.card) (Fintype.card O'.Loop) := by
  have h : (univ : Finset (Port O O')).image (connected O O' g).cls = {univ} :=
    (image_congr fun y _ => connected_cls g y).trans (image_const ⟨x, mem_univ x⟩ univ)
  have hs : (univ : Finset (Port O O')).sup (connected O O' g).genus = g :=
    sup_const ⟨x, mem_univ x⟩ g
  have hm : markCount S S' (univ : Finset (Port O O')) = S.card + S'ᶜ.card := by
    simp [markCount]
  have ht : topCount (univ : Finset (Port O O')) = Fintype.card O'.Loop := by
    simp [topCount]
  rw [deformedEntry, h, prod_singleton, hs, hm, ht]
  exact mul_one _

/-- An embedding of the ports from embeddings of the loops. -/
def loopPort (a : P.Loop ↪ O.Loop) (b : P'.Loop ↪ O'.Loop) : Port P P' ↪ Port O O' :=
  (Function.Embedding.refl (Fin 0)).sumMap (a.sumMap b)

/-- The factor of a component read in a part of the loops. -/
theorem markCount_map (a : P.Loop ↪ O.Loop) (b : P'.Loop ↪ O'.Loop) (S : Finset O.Loop)
    (S' : Finset O'.Loop) (r : Finset (Port P P')) :
    markCount S S' (r.map (loopPort a b)) =
        markCount ({l | a l ∈ S}) ({l | b l ∈ S'}) r ∧
      topCount (r.map (loopPort a b)) = topCount r := by
  have e : ∀ l, Sum.inr (Sum.inl (a l)) = loopPort a b (Sum.inr (Sum.inl l)) := fun _ => rfl
  have e' : ∀ l, Sum.inr (Sum.inr (b l)) = loopPort a b (Sum.inr (Sum.inr l)) := fun _ => rfl
  refine ⟨congrArg₂ (· + ·) ?_ ?_, ?_⟩
  · rw [← card_map a]
    congr 1
    ext m
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hm, (i | l | l), hl, h⟩
      · exact i.elim0
      · obtain rfl : a l = m := Sum.inl.inj (Sum.inr.inj h)
        exact ⟨l, ⟨hm, hl⟩, rfl⟩
      · cases Sum.inr.inj h
    · rintro ⟨l, ⟨hS, hr⟩, rfl⟩
      exact ⟨hS, Sum.inr (Sum.inl l), hr, (e l).symm⟩
  · rw [← card_map b]
    congr 1
    ext m
    simp only [mem_filter, mem_map, mem_compl, mem_univ, true_and]
    constructor
    · rintro ⟨hm, (i | l | l), hl, h⟩
      · exact i.elim0
      · cases Sum.inr.inj h
      · obtain rfl : b l = m := Sum.inr.inj (Sum.inr.inj h)
        exact ⟨l, ⟨hm, hl⟩, rfl⟩
    · rintro ⟨l, ⟨hS, hr⟩, rfl⟩
      exact ⟨hS, Sum.inr (Sum.inr l), hr, (e' l).symm⟩
  · unfold topCount
    rw [← card_map b]
    congr 1
    ext m
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨(i | l | l), hl, h⟩
      · exact i.elim0
      · cases Sum.inr.inj h
      · exact ⟨l, hl, Sum.inr.inj (Sum.inr.inj h)⟩
    · rintro ⟨l, hr, rfl⟩
      exact ⟨Sum.inr (Sum.inr l), hr, (e' l).symm⟩

/-- A surface whose loops and components are those of two others has the product of their
entries. -/
theorem deformedEntry_split (C : Cobordism O O') (C₁ : Cobordism P P') (C₂ : Cobordism Q Q')
    (a : P.Loop ⊕ Q.Loop ≃ O.Loop) (b : P'.Loop ⊕ Q'.Loop ≃ O'.Loop)
    (hrel : ∀ u v : Port P P' ⊕ Port Q Q',
      C.rel.r
          (Sum.elim (loopPort (Function.Embedding.inl.trans a.toEmbedding)
              (Function.Embedding.inl.trans b.toEmbedding))
            (loopPort (Function.Embedding.inr.trans a.toEmbedding)
              (Function.Embedding.inr.trans b.toEmbedding)) u)
          (Sum.elim (loopPort (Function.Embedding.inl.trans a.toEmbedding)
              (Function.Embedding.inl.trans b.toEmbedding))
            (loopPort (Function.Embedding.inr.trans a.toEmbedding)
              (Function.Embedding.inr.trans b.toEmbedding)) v) ↔
        (sumSetoid C₁.rel C₂.rel).r u v)
    (hg₁ : ∀ p, C.genus (loopPort (Function.Embedding.inl.trans a.toEmbedding)
      (Function.Embedding.inl.trans b.toEmbedding) p) = C₁.genus p)
    (hg₂ : ∀ q, C.genus (loopPort (Function.Embedding.inr.trans a.toEmbedding)
      (Function.Embedding.inr.trans b.toEmbedding) q) = C₂.genus q)
    (hc : C.closed = C₁.closed + C₂.closed) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    deformedEntry c C S S' =
      deformedEntry c C₁ {l | a (Sum.inl l) ∈ S} {l | b (Sum.inl l) ∈ S'} *
        deformedEntry c C₂ {l | a (Sum.inr l) ∈ S} {l | b (Sum.inr l) ∈ S'} := by
  generalize hf : loopPort (Function.Embedding.inl.trans a.toEmbedding)
    (Function.Embedding.inl.trans b.toEmbedding) = f at hrel hg₁
  generalize hh : loopPort (Function.Embedding.inr.trans a.toEmbedding)
    (Function.Embedding.inr.trans b.toEmbedding) = h at hrel hg₂
  have cover : ∀ x : Port O O', (∃ p, f p = x) ∨ ∃ q, h q = x := by
    subst hf hh
    rintro (i | l | l)
    · exact i.elim0
    · obtain ⟨(p | q), rfl⟩ := a.surjective l
      exacts [Or.inl ⟨Sum.inr (Sum.inl p), rfl⟩, Or.inr ⟨Sum.inr (Sum.inl q), rfl⟩]
    · obtain ⟨(p | q), rfl⟩ := b.surjective l
      exacts [Or.inl ⟨Sum.inr (Sum.inr p), rfl⟩, Or.inr ⟨Sum.inr (Sum.inr q), rfl⟩]
  have clsL : ∀ p, C.cls (f p) = (C₁.cls p).map f := fun p => by
    ext x
    rw [mem_cls, mem_map]
    rcases cover x with ⟨p', rfl⟩ | ⟨q, rfl⟩
    · exact (hrel (Sum.inl p) (Sum.inl p')).trans
        ⟨fun k => ⟨p', (mem_cls C₁).2 k, rfl⟩,
          fun ⟨p'', k, e⟩ => (mem_cls C₁).1 (f.injective e ▸ k)⟩
    · refine ⟨fun k => ((hrel (Sum.inl p) (Sum.inr q)).1 k).elim, fun ⟨p', _, e⟩ => ?_⟩
      exact ((hrel (Sum.inl p') (Sum.inr q)).1 (show C.rel.r (f p') (h q) by rw [e])).elim
  have clsR : ∀ q, C.cls (h q) = (C₂.cls q).map h := fun q => by
    ext x
    rw [mem_cls, mem_map]
    rcases cover x with ⟨p, rfl⟩ | ⟨q', rfl⟩
    · refine ⟨fun k => ((hrel (Sum.inr q) (Sum.inl p)).1 k).elim, fun ⟨q', _, e⟩ => ?_⟩
      exact ((hrel (Sum.inr q') (Sum.inl p)).1 (show C.rel.r (h q') (f p) by rw [e])).elim
    · exact (hrel (Sum.inr q) (Sum.inr q')).trans
        ⟨fun k => ⟨q', (mem_cls C₂).2 k, rfl⟩,
          fun ⟨q'', k, e⟩ => (mem_cls C₂).1 (h.injective e ▸ k)⟩
  have himg : univ.image C.cls =
      (univ.image C₁.cls).image (map f) ∪ (univ.image C₂.cls).image (map h) := by
    ext r
    simp only [mem_union, mem_image, mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨x, rfl⟩
      rcases cover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      exacts [Or.inl ⟨p, (clsL p).symm⟩, Or.inr ⟨q, (clsR q).symm⟩]
    · rintro (⟨p, rfl⟩ | ⟨q, rfl⟩)
      exacts [⟨f p, clsL p⟩, ⟨h q, clsR q⟩]
  have hd : Disjoint ((univ.image C₁.cls).image (map f)) ((univ.image C₂.cls).image (map h)) := by
    rw [disjoint_left]
    rintro r hr hr'
    simp only [mem_image, mem_univ, true_and, exists_exists_eq_and] at hr hr'
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, e⟩ := hr'
    have k : f p ∈ (C₂.cls q).map h := e ▸ mem_map_of_mem f ((mem_cls C₁).2 (C₁.rel.refl p))
    obtain ⟨q', -, k⟩ := mem_map.1 k
    exact ((hrel (Sum.inr q') (Sum.inl p)).1 (show C.rel.r (h q') (f p) by rw [k])).elim
  rw [deformedEntry, himg, prod_union hd, prod_image (fun _ _ _ _ e => map_injective f e),
    prod_image (fun _ _ _ _ e => map_injective h e), hc, Multiset.map_add, Multiset.prod_add,
    deformedEntry, deformedEntry]
  have eL : ∀ r : Finset (Port P P'),
      deformedFactor c ((r.map f).sup C.genus) (markCount S S' (r.map f)) (topCount (r.map f)) =
        deformedFactor c (r.sup C₁.genus)
          (markCount {l | a (Sum.inl l) ∈ S} {l | b (Sum.inl l) ∈ S'} r) (topCount r) := fun r => by
    rw [sup_map, show C.genus ∘ f = C₁.genus from funext hg₁]
    subst hf
    rw [(markCount_map _ _ S S' r).1, (markCount_map _ _ S S' r).2]
    rfl
  have eR : ∀ r : Finset (Port Q Q'),
      deformedFactor c ((r.map h).sup C.genus) (markCount S S' (r.map h)) (topCount (r.map h)) =
        deformedFactor c (r.sup C₂.genus)
          (markCount {l | a (Sum.inr l) ∈ S} {l | b (Sum.inr l) ∈ S'} r) (topCount r) := fun r => by
    rw [sup_map, show C.genus ∘ h = C₂.genus from funext hg₂]
    subst hh
    rw [(markCount_map _ _ S S' r).1, (markCount_map _ _ S S' r).2]
    rfl
  rw [prod_congr rfl fun r _ => eL r, prod_congr rfl fun r _ => eR r]
  ring

/-- Renaming the circles renames the states. -/
theorem deformedEntry_transport (C : Cobordism O O') (a : O.Iso P) (b : O'.Iso P')
    (S : Finset P.Loop) (S' : Finset P'.Loop) :
    deformedEntry c (C.transport a b) S S' =
      deformedEntry c C (S.map a.loop.symm.toEmbedding) (S'.map b.loop.symm.toEmbedding) := by
  have hp : ∀ x : Port O O', loopPort
      (Function.Embedding.inl.trans
        ((@Equiv.sumEmpty O.Loop (Fin 0) inferInstance).trans a.loop).toEmbedding)
      (Function.Embedding.inl.trans
        ((@Equiv.sumEmpty O'.Loop (Fin 0) inferInstance).trans b.loop).toEmbedding) x =
      portEquiv a b x := by
    rintro (i | x | x) <;> first | exact i.elim0 | rfl
  refine (deformedEntry_split c (C.transport a b) C (Cobordism.id (Smoothing.circles 0))
    ((@Equiv.sumEmpty O.Loop (Fin 0) inferInstance).trans a.loop)
    ((@Equiv.sumEmpty O'.Loop (Fin 0) inferInstance).trans b.loop) ?_ ?_ ?_
    (add_zero _).symm S S').trans ?_
  · rintro (x | (i | l | l)) (y | (j | m | m))
    · refine Iff.trans (iff_of_eq (congrArg₂ (C.transport a b).rel.r (hp x) (hp y))) ?_
      change C.rel.r ((portEquiv a b).symm (portEquiv a b x))
        ((portEquiv a b).symm (portEquiv a b y)) ↔ _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact Iff.rfl
    all_goals first | exact i.elim0 | exact l.elim0 | exact j.elim0 | exact m.elim0
  · exact fun x => congrArg C.genus ((congrArg (portEquiv a b).symm (hp x)).trans
      ((portEquiv a b).symm_apply_apply x))
  · rintro (i | l | l) <;> first | exact i.elim0 | exact l.elim0
  · rw [deformedEntry_id, if_pos (Finset.ext fun l => l.elim0), mul_one]
    congr 1
    · ext l
      exact (mem_filter.trans (and_iff_right (mem_univ l))).trans
        (mem_map_equiv (f := a.loop.symm) (b := l)).symm
    · ext l
      exact (mem_filter.trans (and_iff_right (mem_univ l))).trans
        (mem_map_equiv (f := b.loop.symm) (b := l)).symm

/-- The field theory of circles is monoidal. -/
theorem deformedEntry_disjointUnion (C : Cobordism P P') (D : Cobordism Q Q')
    (S : Finset (P.union Q).Loop) (S' : Finset (P'.union Q').Loop) :
    deformedEntry c (C.disjointUnion D) S S' =
      deformedEntry c C (Finset.toLeft S) (Finset.toLeft S') *
        deformedEntry c D (Finset.toRight S) (Finset.toRight S') := by
  refine (deformedEntry_split c (C.disjointUnion D) C D (Equiv.refl _) (Equiv.refl _)
    ?_ ?_ ?_ rfl S S').trans ?_
  · rintro ((i | l | l) | (i | l | l)) ((j | m | m) | (j | m | m)) <;>
      first | exact i.elim0 | exact j.elim0 | exact Iff.rfl
  · rintro (i | l | l) <;> first | exact i.elim0 | rfl
  · rintro (i | l | l) <;> first | exact i.elim0 | rfl
  · congr 2 <;> ext l <;>
      exact (mem_filter.trans (and_iff_right (mem_univ l))).trans (by
        first | exact mem_toLeft.symm | exact mem_toRight.symm)

end Closed

section Interval

variable {O O' B B' : Smoothing 2}

theorem card_closeInterval_loop (O : Smoothing 2) :
    Fintype.card O.closeInterval.Loop = Fintype.card O.Loop + 1 := Fintype.card_option

/-- The coefficient of a connected surface with an interval. -/
theorem intervalEntry_connected (g : ℕ) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    intervalEntry c (connected O O' g) S S' =
      TrivSqZeroExt.inl (deformedFactor c g (S.card + S'ᶜ.card + 1) (Fintype.card O'.Loop + 1)) +
        TrivSqZeroExt.inr (deformedFactor c g (S.card + S'ᶜ.card) (Fintype.card O'.Loop + 1)) := by
  have h : (connected O O' g).closeInterval = connected O.closeInterval O'.closeInterval g :=
    ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  have x : Port O.closeInterval O'.closeInterval := Sum.inr (Sum.inl (none : Option O.Loop))
  rw [intervalEntry, h, deformedEntry_connected c g x, deformedEntry_connected c g x]
  have hle := card_le_univ S'
  simp only [card_compl, card_closeInterval_loop, Smoothing.plainState, Smoothing.markedState,
    card_insert_of_notMem (Smoothing.markedLoop_notMem S'), card_map]
  congr 3 <;> omega

/-- **Disjoint union goes to the product.** -/
theorem intervalEntry_disjointUnion {A A' : Smoothing 0} (C : Cobordism A A') (D : Cobordism B B')
    (S : Finset (A.union B).Loop) (S' : Finset (A'.union B').Loop) :
    intervalEntry c (C.disjointUnion D) S S' =
      deformedEntry c C (Finset.toLeft S) (Finset.toLeft S') •
        intervalEntry c D (Finset.toRight S) (Finset.toRight S') := by
  let e : ∀ (P : Smoothing 0) (Q : Smoothing 2),
      P.Loop ⊕ Q.closeInterval.Loop ≃ (P.union Q).closeInterval.Loop := fun P Q =>
    { toFun := fun u => match u with
        | Sum.inl l => (some (Sum.inl l) : Option (P.Loop ⊕ Q.Loop))
        | Sum.inr none => (none : Option (P.Loop ⊕ Q.Loop))
        | Sum.inr (some l) => (some (Sum.inr l) : Option (P.Loop ⊕ Q.Loop))
      invFun := fun (o : Option (P.Loop ⊕ Q.Loop)) => match o with
        | none => Sum.inr (none : Option Q.Loop)
        | some (Sum.inl l) => Sum.inl l
        | some (Sum.inr l) => Sum.inr (some l : Option Q.Loop)
      left_inv := fun u => by rcases u with l | (_ | l) <;> rfl
      right_inv := fun o => by rcases o with _ | (l | l) <;> rfl }
  have key : ∀ T T', deformedEntry c (C.disjointUnion D).closeInterval T T' =
      deformedEntry c C {l | e A B (Sum.inl l) ∈ T} {l | e A' B' (Sum.inl l) ∈ T'} *
        deformedEntry c D.closeInterval {l | e A B (Sum.inr l) ∈ T}
          {l | e A' B' (Sum.inr l) ∈ T'} := fun T T' =>
    deformedEntry_split c _ C D.closeInterval (e A B) (e A' B')
      (by
        rintro ((i | l | l) | (i | (_ | l) | (_ | l))) ((j | m | m) | (j | (_ | m) | (_ | m))) <;>
          first | exact i.elim0 | exact j.elim0 | exact Iff.rfl)
      (by rintro (i | l | l) <;> first | exact i.elim0 | rfl)
      (by rintro (i | (_ | l) | (_ | l)) <;> first | exact i.elim0 | rfl)
      rfl T T'
  have hl : ∀ (P : Smoothing 0) (Q : Smoothing 2) (U : Finset (P.union Q).Loop),
      ({l | e P Q (Sum.inl l) ∈ Smoothing.plainState U} : Finset P.Loop) = Finset.toLeft U ∧
        ({l | e P Q (Sum.inl l) ∈ Smoothing.markedState U} : Finset P.Loop) = Finset.toLeft U ∧
        ({l | e P Q (Sum.inr l) ∈ Smoothing.plainState U} : Finset Q.closeInterval.Loop) =
          Smoothing.plainState (Finset.toRight U) ∧
        ({l | e P Q (Sum.inr l) ∈ Smoothing.markedState U} : Finset Q.closeInterval.Loop) =
          Smoothing.markedState (Finset.toRight U) := by
    intro P Q U
    have hi : ∀ m : P.Loop ⊕ Q.Loop,
        (some m : Option (P.Loop ⊕ Q.Loop)) ∈ Smoothing.plainState U ↔ m ∈ U :=
      fun m => mem_map' (P.union Q).otherLoop
    have hn : ¬ (none : Option (P.Loop ⊕ Q.Loop)) ∈ Smoothing.plainState U :=
      Smoothing.markedLoop_notMem U
    have hm : ∀ m : P.Loop ⊕ Q.Loop,
        (some m : Option (P.Loop ⊕ Q.Loop)) ∈ Smoothing.markedState U ↔ m ∈ U :=
      fun m => ⟨fun h => (hi m).1 ((mem_insert.1 h).resolve_left (Option.some_ne_none m)),
        fun h => mem_insert_of_mem ((hi m).2 h)⟩
    have hj : ∀ l : Q.Loop,
        (some l : Option Q.Loop) ∈ Smoothing.plainState (Finset.toRight U) ↔ Sum.inr l ∈ U :=
      fun l => (mem_map' Q.otherLoop).trans mem_toRight
    have hk : ¬ (none : Option Q.Loop) ∈ Smoothing.plainState (Finset.toRight U) :=
      Smoothing.markedLoop_notMem _
    have hjm : ∀ l : Q.Loop,
        (some l : Option Q.Loop) ∈ Smoothing.markedState (Finset.toRight U) ↔ Sum.inr l ∈ U :=
      fun l => ⟨fun h => (hj l).1 ((mem_insert.1 h).resolve_left (Option.some_ne_none l)),
        fun h => mem_insert_of_mem ((hj l).2 h)⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext l <;> refine (mem_filter.trans (and_iff_right (mem_univ l))).trans ?_
    · exact (hi (Sum.inl l)).trans mem_toLeft.symm
    · exact (hm (Sum.inl l)).trans mem_toLeft.symm
    · change Option Q.Loop at l
      rcases l with _ | l
      exacts [iff_of_false hn hk, (hi (Sum.inr l)).trans (hj l).symm]
    · change Option Q.Loop at l
      rcases l with _ | l
      exacts [iff_of_true (mem_insert_self _ _) (mem_insert_self _ _),
        (hm (Sum.inr l)).trans (hjm l).symm]
  obtain ⟨h1, -, h3, -⟩ := hl A B S
  obtain ⟨h1', h2', h3', h4'⟩ := hl A' B' S'
  rw [intervalEntry, intervalEntry, key, key, h1, h3, h1', h2', h3', h4']
  ext <;> simp

/-- Renaming the circles renames the states. -/
theorem intervalEntry_transport (C : Cobordism O O') (a : O.Iso B) (b : O'.Iso B')
    (S : Finset B.Loop) (S' : Finset B'.Loop) :
    intervalEntry c (C.transport a b) S S' =
      intervalEntry c C (S.map a.loop.symm.toEmbedding) (S'.map b.loop.symm.toEmbedding) := by
  let close : ∀ {P Q : Smoothing 2}, P.Iso Q → P.closeInterval.Iso Q.closeInterval :=
    fun u => ⟨fun i => i.elim0, u.loop.optionCongr⟩
  have hp : ∀ x : Port O.closeInterval O'.closeInterval,
      closePort (portEquiv (close a) (close b) x) = portEquiv a b (closePort x) := by
    rintro (i | (_ | l) | (_ | l)) <;> first | exact i.elim0 | rfl
  have h : (C.transport a b).closeInterval = C.closeInterval.transport (close a) (close b) := by
    have hs : ∀ y, (portEquiv a b).symm (closePort y) =
        closePort ((portEquiv (close a) (close b)).symm y) := fun y => by
      rw [Equiv.symm_apply_eq, ← hp, Equiv.apply_symm_apply]
    refine ext' (fun x y => ?_) (fun x => congrArg C.genus (hs x)) rfl
    change C.rel.r ((portEquiv a b).symm (closePort x)) ((portEquiv a b).symm (closePort y)) ↔ _
    rw [hs, hs]
    exact Iff.rfl
  have hm : ∀ {P Q : Smoothing 2} (u : P.Iso Q) (U : Finset Q.Loop),
      (Smoothing.plainState U).map (close u).loop.symm.toEmbedding =
          Smoothing.plainState (U.map u.loop.symm.toEmbedding) ∧
        (Smoothing.markedState U).map (close u).loop.symm.toEmbedding =
          Smoothing.markedState (U.map u.loop.symm.toEmbedding) := by
    intro P Q u U
    have hU : (U.map Q.otherLoop).map (close u).loop.symm.toEmbedding =
        (U.map u.loop.symm.toEmbedding).map P.otherLoop := by
      rw [map_map, map_map]
      rfl
    exact ⟨hU, (map_insert _ _ _).trans (congrArg (insert P.markedLoop) hU)⟩
  rw [intervalEntry, intervalEntry, h, deformedEntry_transport, deformedEntry_transport,
    (hm a S).1, (hm b S').1, (hm b S').2]

end Interval

end Cobordism

end BarNatan
