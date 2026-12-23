/-
Tubes between the components of a cobordism.
-/
import Canon.Lemmas.BarNatan.DottedFourTu
import Canon.Lemmas.Checks.UpsideDown.Cobordism

/-!
# Holes in a cobordism, and tubes between its components

A hole may be made in the component of a cobordism through a port; its boundary is a further loop of
the bottom.  A tube between two holes joins their components.  Both operations are compatible with
the composition of cobordisms, and the relation `4Tu` becomes a relation between the four ways of
joining components.

## Main definitions and results

* `BarNatan.Cobordism.perforated C u`: the cobordism `C` with a hole next to each port `u j`.
* `BarNatan.Cobordism.perforated_comp`: holes in a composite.
* `BarNatan.Cobordism.join C p q`: the components of two ports joined by a tube.
* `BarNatan.Cobordism.join_comp`, `BarNatan.Cobordism.comp_join`: tubes in a composite.
* `BarNatan.Cobordism.tube_eq_join`: the tube of `4Tu` on two of four disks.
* `BarNatan.Cob3l.homMk_join`: the relation `4Tu`.
-/

open CategoryTheory Finset

namespace BarNatan

namespace Cobordism

open Checks.UpsideDown

variable {k n : ℕ} {O O' O'' : Smoothing k}

/-! ### Holes -/

/-- The port of `C` next to a port of `C` with holes. -/
def nextTo (u : Fin n → Port O O') : Port (O.addLoops n) O' → Port O O' := portExt id u

/-- The cobordism `C` with a hole next to each port `u j`, whose boundary is a further loop. -/
def perforated (C : Cobordism O O') (u : Fin n → Port O O') : Cobordism (O.addLoops n) O' where
  rel := C.rel.comap (nextTo u)
  decRel := fun x y => C.decRel (nextTo u x) (nextTo u y)
  rel_pair := fun i => C.rel_pair i
  rel_pair' := fun i => C.rel_pair' i
  genus := fun x => C.genus (nextTo u x)
  genus_congr := fun _ _ h => C.genus_congr _ _ h
  closed := C.closed

/-- The weight of a set of ports with holes. -/
theorem partWeight_addLoops (g : ℕ) (K : Finset (Port (O.addLoops n) O')) :
    partWeight (O.addLoops n) O' g K =
      partWeight O O' g (univ.filter fun x => oldPort n x ∈ K) - #{j | newPort O O' j ∈ K} := by
  unfold partWeight
  rw [circleCount_oldPort K, pointCount_oldPort K]
  push_cast
  ring

/-- The port next to an old port is that port. -/
theorem nextTo_oldPort (u : Fin n → Port O O') (x : Port O O') : nextTo u (oldPort n x) = x :=
  portExt_oldPort id u x

/-- The sum of the weights of some components of a cobordism with holes. -/
theorem sum_partWeight_perforated (C : Cobordism O O') (u : Fin n → Port O O')
    (T : Finset (Port O O')) (hT : ∀ x ∈ T, ∀ y, C.rel.r x y → y ∈ T) :
    ∑ r ∈ (univ.filter fun x => nextTo u x ∈ T).image (C.perforated u).cls,
        partWeight (O.addLoops n) O' (r.sup (C.perforated u).genus) r =
      ∑ r ∈ T.image C.cls, partWeight O O' (r.sup C.genus) r - #{j | u j ∈ T} := by
  let F : Finset (Port O O') → Finset (Port (O.addLoops n) O') := fun r =>
    univ.filter fun x => nextTo u x ∈ r
  have hF : ∀ r x, oldPort n x ∈ F r ↔ x ∈ r := fun r x => by
    rw [mem_filter, nextTo_oldPort]
    exact and_iff_right (mem_univ _)
  have hinj : Function.Injective F := fun r r' h => ext fun x => by rw [← hF, h, hF]
  have himg : (F T).image (C.perforated u).cls = (T.image C.cls).image F := by
    have hcls : ∀ x, (C.perforated u).cls x = F (C.cls (nextTo u x)) := fun x => by
      ext y
      rw [mem_cls, mem_filter, mem_cls]
      exact (and_iff_right (mem_univ _)).symm
    ext r
    simp only [mem_image, exists_exists_and_eq_and, hcls]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨nextTo u x, (mem_filter.1 hx).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨oldPort n x, (hF T x).2 hx, by rw [nextTo_oldPort]⟩
  have hterm : ∀ r, partWeight (O.addLoops n) O' ((F r).sup (C.perforated u).genus) (F r) =
      partWeight O O' (r.sup C.genus) r - #{j | u j ∈ r} := fun r => by
    have h1 : (F r).sup (C.perforated u).genus = r.sup C.genus := by
      refine le_antisymm (Finset.sup_le fun x hx => ?_) (Finset.sup_le fun x hx => ?_)
      · exact le_sup (f := C.genus) (mem_filter.1 hx).2
      · have h := le_sup (f := (C.perforated u).genus) ((hF r x).2 hx)
        change C.genus (nextTo u (oldPort n x)) ≤ _ at h
        rwa [nextTo_oldPort] at h
    have h2 : (univ.filter fun x => oldPort n x ∈ F r) = r := by
      ext x
      rw [mem_filter, hF]
      exact and_iff_right (mem_univ _)
    have h3 : (univ.filter fun j => newPort O O' j ∈ F r) = univ.filter fun j => u j ∈ r :=
      filter_congr fun j _ => mem_filter.trans (and_iff_right (mem_univ _))
    rw [partWeight_addLoops, h1, h2, h3]
  have hcard : #{j | u j ∈ T} = ∑ r ∈ T.image C.cls, #{j | u j ∈ r} := by
    rw [card_eq_sum_card_fiberwise (f := fun j => C.cls (u j)) (t := T.image C.cls) fun j hj =>
      mem_image_of_mem _ (mem_filter.1 hj).2]
    refine sum_congr rfl fun r hr => congrArg card ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [cls_eq_iff_mem]
    exact ⟨fun h => h.2, fun h => ⟨hT x hx _ ((mem_cls C).1 h), h⟩⟩
  change ∑ r ∈ (F T).image (C.perforated u).cls, _ = _
  rw [himg, sum_image hinj.injOn, sum_congr rfl fun r _ => hterm r, sum_sub_distrib, hcard]
  push_cast
  rfl

/-- The port of the stack of `A` and `C` next to a port of the stack of `A` with holes and `C`. -/
def nextToMid (v : Fin n → Port O O') : Mid (O.addLoops n) O' O'' → Mid O O' O''
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl m) =>
    Sum.elim (fun l => Sum.inr (Sum.inl l)) (fun j => lowPort O'' (v j)) (O.splitLoop m)
  | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)

/-- A port of the stack of `A` and `C` as a port of the stack of `A` with holes and `C`. -/
def oldMid (n : ℕ) : Mid O O' O'' → Mid (O.addLoops n) O' O''
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl (O.oldLoop n l))
  | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)

theorem nextToMid_oldMid (v : Fin n → Port O O') (z : Mid O O' O'') :
    nextToMid v (oldMid n z) = z := by
  rcases z with i | l | z <;> rfl

theorem nextToMid_lowPort (v : Fin n → Port O O') (p : Port (O.addLoops n) O') :
    nextToMid v (lowPort O'' p) = lowPort O'' (nextTo v p) := by
  rcases exists_oldPort_or_newPort p with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · rw [nextTo_oldPort]
    rcases x with i | l | l <;> rfl
  · rfl

theorem nextToMid_upPort (v : Fin n → Port O O') (p : Port O' O'') :
    nextToMid v (upPort (O.addLoops n) p) = upPort O p := by
  rcases p with i | l | l <;> rfl

theorem oldMid_lowPort (p : Port O O') :
    oldMid n (lowPort O'' p) = lowPort O'' (oldPort n p) := by
  rcases p with i | l | l <;> rfl

theorem oldMid_upPort (p : Port O' O'') :
    oldMid n (upPort O p) = upPort (O.addLoops n) p := by
  rcases p with i | l | l <;> rfl

theorem glue_perforated_iff (A : Cobordism O O') (C : Cobordism O' O'') (v : Fin n → Port O O')
    (z z' : Mid (O.addLoops n) O' O'') :
    ((A.perforated v).glue C).r z z' ↔ (A.glue C).r (nextToMid v z) (nextToMid v z') := by
  constructor
  · intro h
    have key : (A.perforated v).glue C ≤ (A.glue C).comap (nextToMid v) := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        change (A.glue C).r (nextToMid v (lowPort O'' p)) (nextToMid v (lowPort O'' q))
        rw [nextToMid_lowPort, nextToMid_lowPort]
        exact A.glue_lowPort C hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change (A.glue C).r (nextToMid v (upPort _ p)) (nextToMid v (upPort _ q))
        rw [nextToMid_upPort, nextToMid_upPort]
        exact A.glue_upPort C hpq
    exact key h
  · intro h
    have hz : ∀ z, ((A.perforated v).glue C).r z (oldMid n (nextToMid v z)) := by
      rintro (i | m | z)
      · exact ((A.perforated v).glue C).refl _
      · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
        · exact ((A.perforated v).glue C).refl _
        · change ((A.perforated v).glue C).r (lowPort O'' (newPort O O' j))
            (oldMid n (lowPort O'' (v j)))
          rw [oldMid_lowPort]
          refine (A.perforated v).glue_lowPort C ?_
          change A.rel.r (nextTo v (newPort O O' j)) (nextTo v (oldPort n (v j)))
          rw [nextTo_oldPort]
          exact A.rel.refl _
      · exact ((A.perforated v).glue C).refl _
    have hold : ∀ a b, (A.glue C).r a b →
        ((A.perforated v).glue C).r (oldMid n a) (oldMid n b) := by
      intro a b hab
      have key : A.glue C ≤ ((A.perforated v).glue C).comap (oldMid n) := by
        refine Setoid.eqvGen_le fun a b hab => ?_
        rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
        · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
          change ((A.perforated v).glue C).r (oldMid n (lowPort O'' p)) (oldMid n (lowPort O'' q))
          rw [oldMid_lowPort, oldMid_lowPort]
          refine (A.perforated v).glue_lowPort C ?_
          change A.rel.r (nextTo v (oldPort n p)) (nextTo v (oldPort n q))
          rwa [nextTo_oldPort, nextTo_oldPort]
        · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
          change ((A.perforated v).glue C).r (oldMid n (upPort O p)) (oldMid n (upPort O q))
          rw [oldMid_upPort, oldMid_upPort]
          exact (A.perforated v).glue_upPort C hpq
      exact key hab
    exact ((A.perforated v).glue C).trans (hz z) (((A.perforated v).glue C).trans (hold _ _ h)
      (((A.perforated v).glue C).symm (hz z')))

/-- The weights of the components of the stack of a cobordism with holes. -/
theorem glueWeight_perforated (A : Cobordism O O') (C : Cobordism O' O'') (v : Fin n → Port O O')
    (z : Mid O O' O'') :
    (A.perforated v).glueWeight C (univ.filter fun y => nextToMid v y ∈ A.glueCls C z) =
      A.glueWeight C (A.glueCls C z) - #{j | lowPort O'' (v j) ∈ A.glueCls C z} := by
  unfold glueWeight
  have h1 : (univ.filter fun p => lowPort O'' p ∈ univ.filter fun y =>
      nextToMid v y ∈ A.glueCls C z) =
      univ.filter fun p => nextTo v p ∈ univ.filter fun q => lowPort O'' q ∈ A.glueCls C z := by
    ext p
    simp only [mem_filter, mem_univ, true_and, nextToMid_lowPort]
  have h2 : (univ.filter fun p => upPort (O.addLoops n) p ∈ univ.filter fun y =>
      nextToMid v y ∈ A.glueCls C z) = univ.filter fun p => upPort O p ∈ A.glueCls C z := by
    ext p
    simp only [mem_filter, mem_univ, true_and, nextToMid_upPort]
  rw [h1, h2, sum_partWeight_perforated A v _ fun x hx y hxy => ?_]
  · simp only [mem_filter, mem_univ, true_and]
    ring
  · rw [mem_filter, mem_glueCls] at hx ⊢
    exact ⟨mem_univ _, (A.glue C).trans hx.2 (A.glue_lowPort C hxy)⟩

/-- **Holes in a composite.**  Holes in the lower cobordism are holes in the composite. -/
theorem perforated_comp (A : Cobordism O O') (C : Cobordism O' O'') (v : Fin n → Port O O')
    (w : Fin n → Port O O'')
    (h : ∀ j, (A.glue C).r (lowPort O'' (v j)) (keepPort O' (w j))) :
    (A.perforated v).comp C = (A.comp C).perforated w := by
  have hkeep : ∀ x : Port (O.addLoops n) O'',
      (A.glue C).r (nextToMid v (keepPort O' x)) (keepPort O' (nextTo w x)) := fun x => by
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · rw [nextTo_oldPort]
      rcases x with i | l | l <;> exact (A.glue C).refl _
    · exact h j
  have hcls : ∀ z, (A.perforated v).glueCls C z =
      univ.filter fun y => nextToMid v y ∈ A.glueCls C (nextToMid v z) := fun z => by
    ext y
    rw [mem_glueCls, mem_filter, mem_glueCls, glue_perforated_iff]
    exact (and_iff_right (mem_univ _)).symm
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · change ((A.perforated v).glue C).r _ _ ↔ (A.glue C).r _ _
    rw [glue_perforated_iff]
    exact ⟨fun h => (A.glue C).trans ((A.glue C).symm (hkeep x)) ((A.glue C).trans h (hkeep y)),
      fun h => (A.glue C).trans (hkeep x) ((A.glue C).trans h ((A.glue C).symm (hkeep y)))⟩
  · have hK : A.glueCls C (nextToMid v (keepPort O' x)) = A.glueCls C (keepPort O' (nextTo w x)) :=
      (A.glueCls_eq_iff C).2 (hkeep x)
    rw [weight_comp, hcls, hK, glueWeight_perforated, ← weight_comp]
    have h1 : (univ.filter fun y => oldPort n y ∈ ((A.comp C).perforated w).cls x) =
        (A.comp C).cls (nextTo w x) := by
      ext y
      rw [mem_filter, mem_cls, mem_cls]
      change _ ∧ (A.comp C).rel.r (nextTo w x) (nextTo w (oldPort n y)) ↔ _
      rw [nextTo_oldPort]
      exact and_iff_right (mem_univ _)
    have h2 : (univ.filter fun j => lowPort O'' (v j) ∈ A.glueCls C (keepPort O' (nextTo w x))) =
        univ.filter fun j => newPort O O'' j ∈ ((A.comp C).perforated w).cls x :=
      filter_congr fun j _ => by
        rw [mem_glueCls, mem_cls]
        exact ⟨fun h' => (A.glue C).trans h' (h j),
          fun h' => (A.glue C).trans h' ((A.glue C).symm (h j))⟩
    unfold weight
    rw [partWeight_addLoops, h1, h2]
    rfl
  · change A.closed + C.closed + _ = A.closed + C.closed + _
    congr 1
    let F : Finset (Mid O O' O'') ↪ Finset (Mid (O.addLoops n) O' O'') :=
      ⟨fun K => univ.filter fun y => nextToMid v y ∈ K, fun K K' hKK => ext fun z => by
        have := Finset.ext_iff.1 hKK (oldMid n z)
        simpa only [mem_filter, mem_univ, true_and, nextToMid_oldMid] using this⟩
    have himg : univ.image ((A.perforated v).glueCls C) = (univ.image (A.glueCls C)).map F := by
      ext K
      simp only [mem_image, mem_univ, true_and, mem_map, exists_exists_eq_and]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨nextToMid v z, (hcls z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨oldMid n z, by rw [hcls, nextToMid_oldMid]; rfl⟩
    have hfil : ∀ z, (∀ x, keepPort O' x ∉ F (A.glueCls C z)) ↔
        ∀ x, keepPort O' x ∉ A.glueCls C z := fun z => by
      have h1 : ∀ x : Port (O.addLoops n) O'', keepPort O' x ∈ F (A.glueCls C z) ↔
          keepPort O' (nextTo w x) ∈ A.glueCls C z := fun x => by
        change _ ∈ univ.filter _ ↔ _
        rw [mem_filter, mem_glueCls, mem_glueCls]
        exact ⟨fun h' => (A.glue C).trans h'.2 (hkeep x),
          fun h' => ⟨mem_univ _, (A.glue C).trans h' ((A.glue C).symm (hkeep x))⟩⟩
      refine ⟨fun h' x hx => h' (oldPort n x) ((h1 _).2 ?_), fun h' x hx => h' _ ((h1 x).1 hx)⟩
      rwa [nextTo_oldPort]
    rw [himg, filter_map, map_val, Multiset.map_map]
    have hset : (univ.image (A.glueCls C)).filter
        ((fun K => ∀ x : Port (O.addLoops n) O'', keepPort O' x ∉ K) ∘ F) =
        (univ.image (A.glueCls C)).filter fun K => ∀ x, keepPort O' x ∉ K :=
      filter_congr fun K hK => by
        obtain ⟨z, -, rfl⟩ := mem_image.1 hK
        exact hfil z
    rw [hset]
    refine Multiset.map_congr rfl fun K hK => ?_
    obtain ⟨hK, hno⟩ := mem_filter.1 (show K ∈ filter _ _ from hK)
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    rw [Function.comp_apply, glueGenus_of_forall_keepPort_notMem _ _ _ ((hfil z).2 hno),
      glueGenus_of_forall_keepPort_notMem _ _ _ hno]
    have h0 : (univ.filter fun j => lowPort O'' (v j) ∈ A.glueCls C z) = ∅ :=
      filter_eq_empty_iff.2 fun j _ hj => hno (w j)
        ((A.mem_glueCls C).2 ((A.glue C).trans ((A.mem_glueCls C).1 hj) (h j)))
    have hw := glueWeight_perforated A C v z
    rw [h0, card_empty, Nat.cast_zero, sub_zero] at hw
    exact congrArg (fun a => (1 - a / 2).toNat) hw

/-- Filling the holes of a cobordism by disks gives it back. -/
theorem disksOn_comp_perforated (C : Cobordism O O') (u : Fin n → Port O O') :
    (disksOn O fun _ => 0).comp (C.perforated u) = C := by
  rw [disksOn_comp]
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · change C.rel.r (nextTo u (oldPort n x)) (nextTo u (oldPort n y)) ↔ _
    rw [nextTo_oldPort, nextTo_oldPort]
  · change C.genus (nextTo u (oldPort n x)) + ∑ j ∈ _, 0 = _
    rw [nextTo_oldPort, sum_const_zero, add_zero]
  · have h : (univ.image (C.perforated u).cls).filter (fun K => ∀ x, oldPort n x ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨y, -, rfl⟩ := mem_image.1 hK
      refine hx (nextTo u y) ((mem_cls _).2 ?_)
      change C.rel.r (nextTo u y) (nextTo u (oldPort n _))
      rw [nextTo_oldPort]
    change C.closed + _ = C.closed
    rw [h]
    exact add_zero _

/-! ### Tubes -/

/-- The cobordism `C` with a tube between the components of the ports `p` and `q`, which is a
further handle if they lie on one component. -/
def join (C : Cobordism O O') (p q : Port O O') : Cobordism O O' :=
  (C.perforated ![p, q]).neckOff

/-- The components after two of them are joined. -/
theorem join_rel (C : Cobordism O O') (p q x y : Port O O') :
    (C.join p q).rel.r x y ↔
      C.rel.r x y ∨ (C.rel.r p x ∨ C.rel.r q x) ∧ (C.rel.r p y ∨ C.rel.r q y) := by
  change C.rel.r (nextTo _ (oldPort 2 x)) (nextTo _ (oldPort 2 y)) ∨
    (C.rel.r p (nextTo _ (oldPort 2 x)) ∨ C.rel.r q (nextTo _ (oldPort 2 x))) ∧
      (C.rel.r p (nextTo _ (oldPort 2 y)) ∨ C.rel.r q (nextTo _ (oldPort 2 y))) ↔ _
  rw [nextTo_oldPort, nextTo_oldPort]

/-- The genera after two components are joined. -/
theorem join_genus (C : Cobordism O O') (p q x : Port O O') :
    (C.join p q).genus x = if C.rel.r p x ∨ C.rel.r q x then
      C.genus p + (if C.rel.r p q then 1 else C.genus q) else C.genus x := by
  change (if C.rel.r p (nextTo _ (oldPort 2 x)) ∨ C.rel.r q (nextTo _ (oldPort 2 x)) then
    C.genus p + (if C.rel.r p q then 1 else C.genus q) else
      C.genus (nextTo _ (oldPort 2 x))) = _
  rw [nextTo_oldPort]

/-- Joining two components closes nothing up. -/
theorem join_closed (C : Cobordism O O') (p q : Port O O') : (C.join p q).closed = C.closed := by
  refine (congrArg (C.closed + ·) (if_neg fun h => h p (Or.inl ?_))).trans (add_zero _)
  change C.rel.r p (nextTo _ (oldPort 2 p))
  rw [nextTo_oldPort]

/-- **Tubes in the lower cobordism are tubes in the composite.** -/
theorem join_comp (A : Cobordism O O') (C : Cobordism O' O'') {p q : Port O O'} {p' q' : Port O O''}
    (hp : (A.glue C).r (lowPort O'' p) (keepPort O' p'))
    (hq : (A.glue C).r (lowPort O'' q) (keepPort O' q')) :
    (A.join p q).comp C = (A.comp C).join p' q' := by
  rw [join, join, ← neckOn_comp, ← neckOn_comp, comp_assoc, perforated_comp A C _ ![p', q']]
  intro j
  fin_cases j
  exacts [hp, hq]

/-- A tube in a cobordism turned upside down. -/
theorem turn_join (C : Cobordism O O') (p q : Port O O') :
    turn (C.join p q) = (turn C).join (turnPort O O' p) (turnPort O O' q) := by
  have h : ∀ x y, (turn C).rel.r (turnPort O O' x) y ↔ C.rel.r x (turnPort O' O y) := fun x y => by
    change C.rel.r (turnPort O' O (turnPort O O' x)) _ ↔ _
    rw [turnPort_turnPort]
  refine ext' (fun x y => ?_) (fun x => ?_) ?_
  · refine (join_rel C p q _ _).trans ?_
    rw [join_rel, h, h, h, h]
    rfl
  · refine (join_genus C p q _).trans ?_
    have hg : ∀ x, (turn C).genus (turnPort O O' x) = C.genus x := fun x =>
      congrArg C.genus (turnPort_turnPort x)
    rw [join_genus, hg, hg]
    simp only [h, turnPort_turnPort]
    rfl
  · exact (join_closed C p q).trans (join_closed (turn C) _ _).symm

/-- **Tubes in the upper cobordism are tubes in the composite.** -/
theorem comp_join (C : Cobordism O O') (A : Cobordism O' O'') {p q : Port O' O''}
    {p' q' : Port O O''} (hp : (C.glue A).r (upPort O p) (keepPort O' p'))
    (hq : (C.glue A).r (upPort O q) (keepPort O' q')) :
    C.comp (A.join p q) = (C.comp A).join p' q' := by
  have key : ∀ (p : Port O' O'') (p' : Port O O''), (C.glue A).r (upPort O p) (keepPort O' p') →
      ((turn A).glue (turn C)).r (lowPort O (turnPort O' O'' p))
        (keepPort O' (turnPort O O'' p')) := fun p p' h => by
      rwa [glue_turn_iff, turnMid_lowPort, turnMid_keepPort, turnPort_turnPort, turnPort_turnPort]
  rw [← turn_turn (C.comp (A.join p q)), turn_comp, turn_join,
    join_comp (turn A) (turn C) (key p p' hp) (key q q' hq), ← turn_comp, ← turn_join, turn_turn]

/-- The tube of `4Tu` on two of four disks is a tube between two disks. -/
theorem tube_eq_join (O : Smoothing k) {a b : Fin 4} (hab : a ≠ b) :
    tube O a b = (disksOn O fun _ => 0).join (Sum.inr (Sum.inr (O.newLoop a)))
      (Sum.inr (Sum.inr (O.newLoop b))) := by
  have hl : ∀ x, spreadLabel O a b x = capLabel O id (nextTo
      ![Sum.inr (Sum.inr (O.newLoop a)), Sum.inr (Sum.inr (O.newLoop b))] x) := fun x => by
    rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · rw [nextTo_oldPort, spreadLabel_oldPort]
    · fin_cases j <;> rfl
  rw [← neckOn_comp_spread O hab, join, ← neckOn_comp]
  congr 1
  refine ext' (fun x y => ?_) (fun x => ?_) rfl
  · change spreadLabel O a b x = spreadLabel O a b y ↔ _
    rw [hl, hl]
    rfl
  · change 0 = capGenus O id (fun _ => 0) _
    generalize nextTo _ x = y
    rcases capPort_cases y with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, rfl⟩ <;> rfl

/-- A tube of `4Tu` below a cobordism with four holes joins two components. -/
theorem tube_comp_perforated (C : Cobordism O O') (u : Fin 4 → Port O O') {a b : Fin 4}
    (hab : a ≠ b) : (tube O a b).comp (C.perforated u) = C.join (u a) (u b) := by
  have key : ∀ c, ((disksOn O fun _ => 0).glue (C.perforated u)).r
      (lowPort O' (Sum.inr (Sum.inr (O.newLoop c)))) (keepPort (O.addLoops 4) (u c)) := fun c => by
    rw [glue_disksOn_iff, dropCap_keepPort]
    change C.rel.r (u c) (nextTo u (oldPort 4 (u c)))
    rw [nextTo_oldPort]
  rw [tube_eq_join O hab, join_comp _ _ (key a) (key b), disksOn_comp_perforated]

end Cobordism

/-- **The relation `4Tu`** between the four ways of joining components. -/
theorem Cob3l.homMk_join {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') (p q r s : Port O O') :
    Cob3l.homMk (C.join p q) + Cob3l.homMk (C.join r s) =
      Cob3l.homMk (C.join p r) + Cob3l.homMk (C.join q s) := by
  have h := Cob3l.homMk_fourTu (C.perforated ![p, q, r, s])
  rwa [C.tube_comp_perforated _ (by decide), C.tube_comp_perforated _ (by decide),
    C.tube_comp_perforated _ (by decide), C.tube_comp_perforated _ (by decide)] at h

end BarNatan
