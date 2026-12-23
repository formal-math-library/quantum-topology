/-
The category of cobordisms modulo the local relations, turned upside down.
-/
import Canon.Lemmas.BarNatan.CapComp
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.Checks.UpsideDown.Cobordism

/-!
# The category of cobordisms turned upside down

The local relations `S`, `T` and `4Tu` hold upside down.  For `4Tu` the four disks then lie at the
top; bent cylinders carry them to the bottom, where the relation is one of the list.

## Main definitions

* `Checks.UpsideDown.upsideDown`: turning upside down, a contravariant functor from `Cob3l k` to
  itself.

## Main results

* `Checks.UpsideDown.capOn_comp_bend`: a cap on new loops, upside down, is the cap at the bottom
  with bent cylinders atop it.
* `Checks.UpsideDown.sum_homMk_turn_fourTu`: the relation `4Tu` upside down.
-/

open CategoryTheory Opposite Finset BarNatan BarNatan.Cobordism

noncomputable section

namespace Checks.UpsideDown

variable {k n : ℕ} {O O' : Smoothing k}

/-- An annulus between two loops has weight zero. -/
theorem partWeight_annulus {K : Finset (Port O O')} {l m : O.Loop ⊕ O'.Loop} (hlm : l ≠ m)
    (h : ∀ x, x ∈ K ↔ x = .inr l ∨ x = .inr m) : partWeight O O' 0 K = 0 := by
  have hp : (univ.filter fun i : Fin k => (Sum.inl i : Port O O') ∈ K) = ∅ :=
    filter_eq_empty_iff.2 fun i _ hi => by simp [h] at hi
  have hl : (univ.filter fun x : O.Loop ⊕ O'.Loop => (Sum.inr x : Port O O') ∈ K) = {l, m} := by
    ext x
    simp [h]
  unfold partWeight circleCount pointCount
  rw [hp, hl, card_pair hlm]
  simp

/-- A curtain over an arc has weight zero. -/
theorem partWeight_curtain {K : Finset (Port O O')} {i : Fin k}
    (h : ∀ x, x ∈ K ↔ x = .inl i ∨ x = .inl (O.pair i)) : partWeight O O' 0 K = 0 := by
  have hp : (univ.filter fun j : Fin k => (Sum.inl j : Port O O') ∈ K) = {i, O.pair i} := by
    ext x
    simp [h]
  have hl : (univ.filter fun x : O.Loop ⊕ O'.Loop => (Sum.inr x : Port O O') ∈ K) = ∅ :=
    filter_eq_empty_iff.2 fun x _ hx => by simp [h] at hx
  have he := Smoothing.sameCircle_equivalence O O'
  have hc : univ.filter (O.SameCircle O' (O.pair i)) = univ.filter (O.SameCircle O' i) :=
    filter_congr fun j _ => ⟨fun h => he.trans (O.sameCircle_pair O' i) h,
      fun h => he.trans (he.symm (O.sameCircle_pair O' i)) h⟩
  unfold partWeight circleCount pointCount
  rw [hp, hl, image_insert, image_singleton, hc, pair_eq_singleton, card_singleton,
    card_pair fun h => O.pair_ne i h.symm]
  rfl

/-- The component of a port on the bent cylinders: as on the product for the ports of `O`, and both
copies of a new loop on one annulus. -/
def bendLabel (O : Smoothing k) (lab : Fin n → Fin n) :
    Port ((O.addLoops n).addLoops n) O → Fin k ⊕ O.Loop ⊕ Fin n :=
  portExt (fun x => capLabel O lab (turnPort (O.addLoops n) O x)) fun j => .inr (.inr (lab j))

/-- **Bent cylinders**: the product of `O` with an interval, beside an annulus between the two
copies of each of the new loops. -/
def bend (O : Smoothing k) (n : ℕ) : Cobordism ((O.addLoops n).addLoops n) O :=
  Cobordism.ofLabel (bendLabel O id) (capLabel_pair O id) (capLabel_pair O id)

/-- Components of the bent cylinders are given by their labels. -/
theorem bend_rel (p q : Port ((O.addLoops n).addLoops n) O) :
    (bend O n).rel.r p q ↔ bendLabel O id p = bendLabel O id q :=
  Iff.rfl

/-- The ports of the bent cylinders: boundary points, the two copies of a loop of `O`, and the two
copies of a new loop. -/
theorem bendPort_cases (x : Port ((O.addLoops n).addLoops n) O) :
    (∃ i, x = .inl i) ∨
      (∃ l, x = .inr (.inl ((O.addLoops n).oldLoop n (O.oldLoop n l))) ∨ x = .inr (.inr l)) ∨
        ∃ j, x = .inr (.inl ((O.addLoops n).oldLoop n (O.newLoop j))) ∨
          x = .inr (.inl ((O.addLoops n).newLoop j)) := by
  rcases x with i | m | l
  · exact .inl ⟨i, rfl⟩
  · rcases (O.addLoops n).addLoops_cases m with ⟨m, rfl⟩ | ⟨j, rfl⟩
    · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
      exacts [.inr (.inl ⟨l, .inl rfl⟩), .inr (.inr ⟨j, .inl rfl⟩)]
    · exact .inr (.inr ⟨j, .inr rfl⟩)
  · exact .inr (.inl ⟨l, .inr rfl⟩)

/-- The component of a port at a boundary point. -/
@[simp] theorem bendLabel_inl (lab : Fin n → Fin n) (i : Fin k) :
    bendLabel O lab (.inl i) = .inl (min i (O.pair i)) :=
  rfl

/-- The component of a loop of `O` at the bottom. -/
@[simp] theorem bendLabel_oldLoop (lab : Fin n → Fin n) (l : O.Loop) :
    bendLabel O lab (.inr (.inl ((O.addLoops n).oldLoop n (O.oldLoop n l)))) = .inr (.inl l) :=
  rfl

/-- The component of a loop of `O` at the top. -/
@[simp] theorem bendLabel_top (lab : Fin n → Fin n) (l : O.Loop) :
    bendLabel O lab (.inr (.inr l)) = .inr (.inl l) :=
  rfl

/-- The component of the first copy of a new loop. -/
@[simp] theorem bendLabel_first (lab : Fin n → Fin n) (j : Fin n) :
    bendLabel O lab (.inr (.inl ((O.addLoops n).oldLoop n (O.newLoop j)))) =
      .inr (.inr (lab j)) :=
  rfl

/-- The component of the second copy of a new loop. -/
@[simp] theorem bendLabel_second (lab : Fin n → Fin n) (j : Fin n) :
    bendLabel O lab (.inr (.inl ((O.addLoops n).newLoop j))) = .inr (.inr (lab j)) :=
  rfl

/-- Every component of the bent cylinders has weight zero. -/
theorem weight_bend (p : Port ((O.addLoops n).addLoops n) O) : (bend O n).weight p = 0 := by
  have hc : ∀ q, q ∈ (bend O n).cls p ↔ bendLabel O id p = bendLabel O id q := fun q => by
    rw [mem_cls, bend_rel]
  have h₁ := fun l l' => (O.oldLoop_injective (n := n)).eq_iff (a := l) (b := l')
  have h₂ := fun l l' => ((O.addLoops n).oldLoop_injective (n := n)).eq_iff (a := l) (b := l')
  have h₃ := fun j j' => (O.newLoop_injective (n := n)).eq_iff (a := j) (b := j')
  have h₄ := fun j j' => ((O.addLoops n).newLoop_injective (n := n)).eq_iff (a := j) (b := j')
  have h₅ := fun l j => O.oldLoop_ne_newLoop (n := n) l j
  have h₆ := fun l j => (O.addLoops n).oldLoop_ne_newLoop (n := n) l j
  rcases bendPort_cases p with ⟨i, rfl⟩ | ⟨l, hl⟩ | ⟨j, hj⟩
  · refine partWeight_curtain (i := i) fun q => (hc q).trans ?_
    rcases bendPort_cases q with ⟨i', rfl⟩ | ⟨l, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
    · exact (capOn_rel_inl_iff O id (fun _ => 0) i i').trans
        (or_congr Sum.inl_injective.eq_iff.symm Sum.inl_injective.eq_iff.symm)
    all_goals simp
  · refine partWeight_annulus (l := .inl ((O.addLoops n).oldLoop n (O.oldLoop n l))) (m := .inr l)
      (by simp) fun q => (hc q).trans ?_
    rcases hl with rfl | rfl <;>
      rcases bendPort_cases q with ⟨i', rfl⟩ | ⟨l', rfl | rfl⟩ | ⟨j, rfl | rfl⟩ <;>
      simp [h₁, h₂, (h₅ _ _).symm, (h₆ _ _).symm, eq_comm]
  · refine partWeight_annulus (l := .inl ((O.addLoops n).oldLoop n (O.newLoop j)))
      (m := .inl ((O.addLoops n).newLoop j)) (by simpa using h₆ _ _) fun q => (hc q).trans ?_
    rcases hj with rfl | rfl <;>
      rcases bendPort_cases q with ⟨i', rfl⟩ | ⟨l', rfl | rfl⟩ | ⟨j', rfl | rfl⟩ <;>
      simp [h₂, h₃, h₄, (h₅ _ _).symm, (h₆ _ _).symm, eq_comm]

/-- The relation generated by the bent cylinders and a cap is given by the labels of the cap. -/
theorem capMerge_bend_iff (lab : Fin n → Fin n) (p q : Port ((O.addLoops n).addLoops n) O) :
    (capMerge (bend O n) lab).r p q ↔ bendLabel O lab p = bendLabel O lab q := by
  have hlab : ∀ p, bendLabel O lab p = Sum.map id (Sum.map id lab) (bendLabel O id p) := fun p => by
    rcases bendPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl | rfl⟩ | ⟨j, rfl | rfl⟩ <;> rfl
  constructor
  · intro h
    have key : capMerge (bend O n) lab ≤ Setoid.ker (bendLabel O lab) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      change bendLabel O lab a = bendLabel O lab b
      rcases hab with hab | ⟨j, j', rfl, rfl, hjj⟩
      · rw [hlab, hlab, (bend_rel a b).1 hab]
      · exact congrArg (fun a => Sum.inr (Sum.inr a)) hjj
    exact key h
  · intro h
    have hb : ∀ {p q}, bendLabel O id p = bendLabel O id q → (capMerge (bend O n) lab).r p q :=
      fun h => capMerge_of_rel _ lab h
    rw [hlab p, hlab q] at h
    rcases hp : bendLabel O id p with i | l | j <;>
      rcases hq : bendLabel O id q with i' | l' | j' <;>
      rw [hp, hq] at h <;> simp only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at h
    · exact hb (by rw [hp, hq, h])
    · exact hb (by rw [hp, hq, h])
    · refine (capMerge (bend O n) lab).trans (hb (q := newPort _ O j) hp)
        ((capMerge (bend O n) lab).trans (Relation.EqvGen.rel _ _ (.inr ⟨j, j', rfl, rfl, h⟩))
          (hb (p := newPort _ O j') hq.symm))

/-- The label of an old port on the bent cylinders is its label on the turned cap. -/
theorem bendLabel_oldPort (lab : Fin n → Fin n) (x : Port (O.addLoops n) O) :
    bendLabel O lab (oldPort n x) = capLabel O lab (turnPort (O.addLoops n) O x) :=
  portExt_oldPort _ _ x

/-- Two ports of the stack of a cap and the bent cylinders are glued exactly when the cap, turned
upside down, joins the ports that they stand for. -/
theorem glue_capOn_bend_iff (lab : Fin n → Fin n) (g : Fin n → ℕ)
    (z w : Mid (O.addLoops n) ((O.addLoops n).addLoops n) O) :
    ((capOn (O.addLoops n) lab g).glue (bend O n)).r z w ↔
      bendLabel O lab (dropCap z) = bendLabel O lab (dropCap w) := by
  rw [glue_capOn_iff, capMerge_bend_iff]

/-- The curtains and cylinders of a cap have weight zero. -/
theorem weight_capOn_of_ne (lab : Fin n → Fin n) (g : Fin n → ℕ) {p : Port O (O.addLoops n)}
    (hp : ∀ j, p ≠ .inr (.inr (O.newLoop j))) : (capOn O lab g).weight p = 0 := by
  rcases capPort_cases p with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
  · exact weight_capOn_inl O _ _ i
  · exact weight_capOn_inr_inl O _ _ l
  · rw [← weight_congr (capOn O lab g) (p := Sum.inr (Sum.inl l))
      (q := Sum.inr (Sum.inr (O.oldLoop n l))) rfl]
    exact weight_capOn_inr_inl O _ _ l
  · exact absurd rfl (hp j)

/-- The components of a cap inside the component of a port in its stack with the bent cylinders have
the weight of that port on the turned cap. -/
theorem sum_partWeight_capOn_bend (lab : Fin n → Fin n) (g : Fin n → ℕ)
    {S : Finset (Port (O.addLoops n) ((O.addLoops n).addLoops n))} {y : Port O (O.addLoops n)}
    (hS : ∀ p, p ∈ S ↔ capLabel O lab y = bendLabel O lab (dropCap (lowPort O p))) :
    ∑ r ∈ S.image (capOn (O.addLoops n) lab g).cls, partWeight (O.addLoops n)
        ((O.addLoops n).addLoops n) (r.sup (capOn (O.addLoops n) lab g).genus) r =
      (capOn O lab g).weight y := by
  have hsup : ∀ p, partWeight (O.addLoops n) ((O.addLoops n).addLoops n)
      (((capOn (O.addLoops n) lab g).cls p).sup (capOn (O.addLoops n) lab g).genus)
      ((capOn (O.addLoops n) lab g).cls p) = (capOn (O.addLoops n) lab g).weight p := fun p => by
    rw [sup_genus_cls]
    rfl
  by_cases hy : ∀ j, y ≠ .inr (.inr (O.newLoop j))
  · rw [weight_capOn_of_ne lab g hy]
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    rw [hsup]
    refine weight_capOn_of_ne lab g fun j hj => ?_
    subst hj
    have h := (hS _).1 hp
    rcases capPort_cases y with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j', rfl⟩
    exacts [Sum.inl_ne_inr h, Sum.inl_ne_inr (Sum.inr_injective h),
      Sum.inl_ne_inr (Sum.inr_injective h), hy j' rfl]
  · obtain ⟨j, rfl⟩ := not_forall_not.1 hy
    rw [sum_eq_single ((capOn (O.addLoops n) lab g).cls (.inr (.inr ((O.addLoops n).newLoop j)))),
      hsup, weight_capOn_newLoop, weight_capOn_newLoop]
    · intro r hr hne
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
      rw [hsup]
      refine weight_capOn_of_ne lab g fun j' hj => hne ?_
      subst hj
      exact cls_eq_of_rel _ (congrArg (fun a => Sum.inr (Sum.inr a))
        (Sum.inr_injective (Sum.inr_injective ((hS _).1 hp)))).symm
    · exact fun h => absurd (mem_image_of_mem _ ((hS _).2 rfl)) h

/-- **A cap with bent cylinders** atop it is the cap turned upside down. -/
theorem capOn_comp_bend (lab : Fin n → Fin n) (g : Fin n → ℕ) :
    (capOn (O.addLoops n) lab g).comp (bend O n) = turn (capOn O lab g) := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · refine (glue_capOn_bend_iff lab g _ _).trans ?_
    rw [dropCap_keepPort, dropCap_keepPort, bendLabel_oldPort, bendLabel_oldPort]
    rfl
  · rw [weight_comp, weight_turn]
    unfold glueWeight
    have hzero : ∀ S : Finset (Port ((O.addLoops n).addLoops n) O),
        ∑ r ∈ S.image (bend O n).cls,
          partWeight ((O.addLoops n).addLoops n) O (r.sup (bend O n).genus) r = 0 := fun S => by
      refine sum_eq_zero fun r hr => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hr
      rw [sup_genus_cls]
      exact weight_bend p
    rw [hzero, add_zero]
    refine sum_partWeight_capOn_bend lab g fun p => ?_
    rw [mem_filter, mem_glueCls, glue_capOn_bend_iff, dropCap_keepPort, bendLabel_oldPort]
    exact and_iff_right (mem_univ _)
  · have hempty : ((univ.image ((capOn (O.addLoops n) lab g).glueCls (bend O n))).filter
        fun K => ∀ x, keepPort ((O.addLoops n).addLoops n) x ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨z, -, rfl⟩ := mem_image.1 hK
      have hx' : ∀ x : Port (O.addLoops n) O,
          bendLabel O lab (dropCap z) ≠ bendLabel O lab (oldPort n x) := fun x h => hx x (by
        rwa [mem_glueCls, glue_capOn_bend_iff, dropCap_keepPort])
      rcases exists_oldPort_or_newPort (dropCap z) with ⟨x, h⟩ | ⟨j, h⟩
      · exact hx' x (congrArg _ h)
      · exact hx' (.inr (.inl (O.newLoop j))) ((congrArg (bendLabel O lab) h).trans rfl)
    change (capOn (O.addLoops n) lab g).closed + (bend O n).closed + _ = 0
    rw [hempty]
    rfl

/-- Cobordisms turned upside down, as a functor to the category of cobordisms modulo the local
relations, read backwards. -/
def turnCob (k : ℕ) : Cob3 k ⥤ (Cob3l k)ᵒᵖ where
  obj X := op (Cob3l.of (Cob3.smoothing X))
  map f := (Cob3l.homMk (turn (Cob3.cob f))).op
  map_id _ := congrArg Quiver.Hom.op ((congrArg Cob3l.homMk (turn_id _)).trans (Cob3l.homMk_id _))
  map_comp _ _ := congrArg Quiver.Hom.op
    ((congrArg Cob3l.homMk (turn_comp _ _)).trans (Cob3l.homMk_comp _ _).symm)

/-- The value on a cobordism. -/
theorem lift_turnCob_freeMk (C : Cobordism O O') :
    (Free.lift ℤ (turnCob k)).map (Cob3.freeMk C) = (Cob3l.homMk (turn C)).op :=
  (Free.lift_map_single ℤ (turnCob k) (Cob3.homMk C) 1).trans (one_smul ℤ _)

/-- **The relation `4Tu` turned upside down.** -/
theorem sum_homMk_turn_fourTu (D : Cobordism (O.addLoops 4) O') :
    (fourTuTerms.map fun t =>
      t.1 • (Cob3l.homMk (turn ((Cobordism.tube O t.2.1 t.2.2).comp D))).op).sum = 0 := by
  have h : ∀ a b : Fin 4, (Cob3l.homMk (turn ((Cobordism.tube O a b).comp D))).op =
      (Cob3l.homMk (turn D) ≫
        Cob3l.homMk ((Cobordism.tube (O.addLoops 4) a b).comp (bend O 4))).op := fun a b => by
    rw [Cob3l.homMk_comp, Cobordism.tube_eq_capOn (O.addLoops 4), capOn_comp_bend,
      ← Cobordism.tube_eq_capOn, turn_comp]
  have h' := congrArg (fun f => (Cob3l.homMk (turn D) ≫ f).op) (Cob3l.homMk_fourTu (bend O 4))
  simp only [Preadditive.comp_add, op_add] at h'
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, h]
  rw [← add_assoc, h']
  abel

/-- The combinations of cobordisms that the local relations set to zero vanish upside down. -/
theorem lift_turnCob_eq_zero_of_mem_localGen {x : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hx : x ∈ localGen O O') : (Free.lift ℤ (turnCob k)).map x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [lift_turnCob_freeMk, Cob3l.homMk_eq_zero_of_sphere (turn C) hC]
    rfl
  · rw [Functor.map_sub, Functor.map_add, lift_turnCob_freeMk, lift_turnCob_freeMk]
    exact sub_eq_zero.2 (congrArg Quiver.Hom.op (Cob3l.homMk_addClosed_one (turn C)))
  · have h := sum_homMk_turn_fourTu D
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Functor.map_add, Functor.map_zsmul, lift_turnCob_freeMk] at h ⊢
    exact h

/-- Combinations of cobordisms that are related by the local relations are so upside down. -/
theorem lift_turnCob_eq_of_localRel {X Y : Free ℤ (Cob3 k)} (f g : X ⟶ Y) (h : localRel k f g) :
    (Free.lift ℤ (turnCob k)).map f = (Free.lift ℤ (turnCob k)).map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => (Free.lift ℤ (turnCob k)).map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [Functor.map_comp, Functor.map_comp, lift_turnCob_eq_zero_of_mem_localGen hx,
      Limits.zero_comp, Limits.comp_zero]
  · exact Functor.map_zero _ _ _
  · intro y z _ _ hy hz
    rw [Functor.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [Functor.map_neg, hy, neg_zero]

/-- **Turning upside down**, on the category of cobordisms modulo the local relations: a
contravariant functor, the identity on smoothings. -/
def upsideDown (k : ℕ) : Cob3l k ⥤ (Cob3l k)ᵒᵖ :=
  CategoryTheory.Quotient.lift (localRel k) (Free.lift ℤ (turnCob k))
    fun _ _ f g h => lift_turnCob_eq_of_localRel f g h

/-- The value on a cobordism is the cobordism turned upside down. -/
theorem upsideDown_map_homMk (C : Cobordism O O') :
    (upsideDown k).map (Cob3l.homMk C) = (Cob3l.homMk (turn C)).op :=
  lift_turnCob_freeMk C

/-- Turning upside down is additive. -/
instance upsideDown_additive (k : ℕ) : (upsideDown k).Additive :=
  have : (CategoryTheory.Quotient.functor (localRel k) ⋙ upsideDown k).Additive :=
    { map_add := fun {_ _ f g} => (Free.lift ℤ (turnCob k)).map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel k))
    (upsideDown k)

end Checks.UpsideDown
