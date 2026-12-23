/-
Tubes between new loops, renamings of loops, and their weights.
-/
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.BarNatan.Cob3

/-!
# Tubes between new loops

The `4Tu` relation is made of the cobordisms `Cobordism.tube O a b`, from a smoothing `O` to `O`
with four further loops.  To place such a cobordism into one hole of an arc diagram, next to
product cobordisms in the other holes, this file provides a family that works for all holes at
once: `Cobordism.tubeN O m a b`, from `O` to `O` with `m` further loops, is the tube for `m = 4`
and a renaming of the loops for `m = 0`, where it is inverse to `Cobordism.dropLoops O`.

The file also contains the weights of the components of cobordisms given by labels, and the
bounds that show that a glued component has genus `0`.
-/

namespace BarNatan

variable {k : ℕ}

/-- The component of `Cobordism.tubeN O m a b` through a port. -/
def tubeNLabel (O : Smoothing k) (m a b : ℕ) : Port O (O.addLoops m) → Fin k ⊕ O.Loop ⊕ ℕ
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (if j.val = b then a else j.val))

/-- The cobordism from `O` to `O` with `m` further loops: the product `O × I`, a disk bounded by
each new loop, except that the new loops number `a` and `b` bound a tube. -/
def Cobordism.tubeN (O : Smoothing k) (m a b : ℕ) : Cobordism O (O.addLoops m) :=
  Cobordism.ofLabel (tubeNLabel O m a b)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)

/-- The component of `Cobordism.dropLoops O` through a port. -/
def dropLoopsLabel (O : Smoothing k) : Port (O.addLoops 0) O → Fin k ⊕ O.Loop
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inr l
  | Sum.inr (Sum.inl (Sum.inr j)) => j.elim0
  | Sum.inr (Sum.inr l) => Sum.inr l

/-- The product cobordism of `O`, read as a cobordism from `O` with no further loops to `O`. -/
def Cobordism.dropLoops (O : Smoothing k) : Cobordism (O.addLoops 0) O :=
  Cobordism.ofLabel (dropLoopsLabel O)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The component of `D.tubeRelabel O n` through a port. -/
def tubeRelabelLabel (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) :
    Port ((D.smoothing O).addLoops 4) (D.smoothing fun i => (O i).addLoops (n i)) →
      Fin k ⊕ D.SmoothingLoop O ⊕ ℕ
  | Sum.inl q => Sum.inl (min q ((D.smoothing O).pair q))
  | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inl (Sum.inr j)) => Sum.inr (Sum.inr j.val)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Sum.inl l⟩))) =>
      Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨i, l⟩)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, Sum.inr j⟩))) => Sum.inr (Sum.inr j.val)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))) => Sum.inr (Sum.inl (Sum.inr (Sum.inr γ)))

/-- Further loops in the holes do not change the arcs of the smoothing that a diagram builds. -/
theorem smoothing_addLoops_pair (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ)
    (q : Fin k) : (D.smoothing fun i => (O i).addLoops (n i)).pair q = (D.smoothing O).pair q :=
  rfl

set_option synthInstance.maxSize 1024 in
/-- The product cobordism of `D.smoothing O`, read as a cobordism from that smoothing with four
further loops to the smoothing obtained from the `O i` with `n i` further loops: the new loop `j`
of the bottom bounds an annulus with each new loop number `j` of the top. -/
def tubeRelabel (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) :
    Cobordism ((D.smoothing O).addLoops 4) (D.smoothing fun i => (O i).addLoops (n i)) :=
  Cobordism.ofLabel (D.tubeRelabelLabel O n)
    (fun i => congrArg Sum.inl ((congrArg (min ((D.smoothing O).pair i))
      ((D.smoothing O).pair_pair i)).trans (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min ((D.smoothing O).pair i))
      ((D.smoothing O).pair_pair i)).trans (min_comm _ _)).symm)

end ArcDiagram

namespace Cobordism

variable {O O' O'' : Smoothing k}

/-! ### Cobordisms given by labels -/

/-- Two cobordisms given by labels are equal when the two labellings have the same fibres. -/
theorem ofLabel_congr {L L' : Type} [DecidableEq L] [DecidableEq L'] {f : Port O O' → L}
    {g : Port O O' → L'} (hf : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (hf' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i)))
    (hg : ∀ i, g (Sum.inl i) = g (Sum.inl (O.pair i)))
    (hg' : ∀ i, g (Sum.inl i) = g (Sum.inl (O'.pair i)))
    (h : ∀ x y, f x = f y ↔ g x = g y) : ofLabel f hf hf' = ofLabel g hg hg' :=
  ext' h (fun _ => rfl) rfl

/-- Two boundary points have the same first end of their arcs exactly when they are the two
ends of one arc. -/
theorem min_pair_eq_iff (O : Smoothing k) (i j : Fin k) :
    min i (O.pair i) = min j (O.pair j) ↔ j = i ∨ j = O.pair i := by
  have h := id_rel_inl_iff O i j
  change idLabel O (Sum.inl i) = idLabel O (Sum.inl j) ↔ _ at h
  simp only [idLabel, Sum.inl.injEq] at h
  exact h

/-- A component of genus `0` that consists of the vertical lines over the two ends of an arc
has weight `0`: it is a curtain. -/
theorem weight_eq_zero_of_arc (C : Cobordism O O') (i : Fin k) (hg : C.genus (Sum.inl i) = 0)
    (hpt : ∀ j, C.rel.r (Sum.inl i) (Sum.inl j) → j = i ∨ j = O.pair i)
    (hloop : ∀ l, ¬ C.rel.r (Sum.inl i) (Sum.inr l)) : C.weight (Sum.inl i) = 0 := by
  have hpts : (Finset.univ.filter fun j : Fin k =>
      (Sum.inl j : Port O O') ∈ C.cls (Sum.inl i)) = {i, O.pair i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact hpt j
    · rintro (rfl | rfl)
      · exact C.rel.refl _
      · exact C.rel_pair _
  have hloops : (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop =>
      (Sum.inr l : Port O O') ∈ C.cls (Sum.inl i)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun l _ hl => hloop l ((mem_cls C).1 hl)
  have hcirc : Finset.univ.filter (O.SameCircle O' (O.pair i)) =
      Finset.univ.filter (O.SameCircle O' i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Smoothing.sameCircle_equivalence O O').trans (O.sameCircle_pair O' i) h,
      fun h => (Smoothing.sameCircle_equivalence O O').trans
        ((Smoothing.sameCircle_equivalence O O').symm (O.sameCircle_pair O' i)) h⟩
  have hne : i ≠ O.pair i := fun h => O.pair_ne i h.symm
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, hg, Finset.image_insert, Finset.image_singleton, hcirc,
    Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_empty, Finset.card_pair hne]
  rfl

/-- The weight of a component of genus `0` that meets no vertical line is `2` minus the number
of its loops. -/
theorem weight_of_loops (C : Cobordism O O') (l : O.Loop ⊕ O'.Loop)
    (hg : C.genus (Sum.inr l) = 0) (hpt : ∀ j, ¬ C.rel.r (Sum.inr l) (Sum.inl j)) :
    C.weight (Sum.inr l) =
      2 - ((Finset.univ.filter fun m : O.Loop ⊕ O'.Loop =>
        C.rel.r (Sum.inr l) (Sum.inr m)).card : ℤ) := by
  have hpts : (Finset.univ.filter fun j : Fin k =>
      (Sum.inl j : Port O O') ∈ C.cls (Sum.inr l)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ hj => hpt j ((mem_cls C).1 hj)
  have hloops : (Finset.univ.filter fun m : O.Loop ⊕ O'.Loop =>
      (Sum.inr m : Port O O') ∈ C.cls (Sum.inr l)) =
      Finset.univ.filter fun m => C.rel.r (Sum.inr l) (Sum.inr m) :=
    Finset.filter_congr fun m _ => mem_cls C
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, hg, Finset.image_empty, Finset.card_empty]
  simp

section ArcLabel

variable {L : Type} [DecidableEq L] {f : Port O O' → Fin k ⊕ L}
  (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
  (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i)))

/-- In a cobordism given by labels that label each vertical line by the first end of its arc,
and the loops otherwise, the component of a vertical line is a curtain, of weight `0`. -/
theorem weight_ofLabel_inl (hpt : ∀ i, f (Sum.inl i) = Sum.inl (min i (O.pair i)))
    (hloop : ∀ l, ∃ c, f (Sum.inr l) = Sum.inr c) (i : Fin k) :
    (ofLabel f h h').weight (Sum.inl i) = 0 := by
  refine weight_eq_zero_of_arc _ i rfl (fun j hj => ?_) (fun l hl => ?_)
  · change f (Sum.inl i) = f (Sum.inl j) at hj
    rw [hpt, hpt] at hj
    exact (min_pair_eq_iff O i j).1 (Sum.inl_injective hj)
  · change f (Sum.inl i) = f (Sum.inr l) at hl
    obtain ⟨c, hc⟩ := hloop l
    rw [hpt, hc] at hl
    exact Sum.inl_ne_inr hl

/-- In a cobordism given by labels that label each vertical line by the first end of its arc,
and the loops otherwise, the weight of the component of a loop is `2` minus the number of loops
with its label. -/
theorem weight_ofLabel_inr (hpt : ∀ i, f (Sum.inl i) = Sum.inl (min i (O.pair i)))
    (hloop : ∀ l, ∃ c, f (Sum.inr l) = Sum.inr c) (l : O.Loop ⊕ O'.Loop) :
    (ofLabel f h h').weight (Sum.inr l) =
      2 - ((Finset.univ.filter fun m : O.Loop ⊕ O'.Loop =>
        f (Sum.inr l) = f (Sum.inr m)).card : ℤ) := by
  refine weight_of_loops _ l rfl fun j hj => ?_
  change f (Sum.inr l) = f (Sum.inl j) at hj
  obtain ⟨c, hc⟩ := hloop l
  rw [hpt, hc] at hj
  exact Sum.inr_ne_inl hj

/-- In a cobordism given by labels that label each vertical line by the first end of its arc,
and at most two loops alike, every component has weight at least `0`. -/
theorem weight_ofLabel_nonneg (hpt : ∀ i, f (Sum.inl i) = Sum.inl (min i (O.pair i)))
    (hloop : ∀ l, ∃ c, f (Sum.inr l) = Sum.inr c)
    (h2 : ∀ l, (Finset.univ.filter fun m : O.Loop ⊕ O'.Loop =>
      f (Sum.inr l) = f (Sum.inr m)).card ≤ 2) (x : Port O O') :
    0 ≤ (ofLabel f h h').weight x := by
  rcases x with i | l
  · rw [weight_ofLabel_inl h h' hpt hloop]
  · rw [weight_ofLabel_inr h h' hpt hloop]
    have := h2 l
    omega

end ArcLabel

/-! ### Gluing: components, closed components, genus -/

/-- If a labelling of the ports of a stack of two cobordisms is constant on the components of
both, and every port is glued to a port that only depends on its label, then two ports are
glued exactly when they carry the same label. -/
theorem glue_iff_of_label {M : Type*} (C : Cobordism O O') (C' : Cobordism O' O'')
    (ml : Mid O O' O'' → M) (rep : M → Mid O O' O'')
    (h1 : ∀ p q, C.rel.r p q → ml (lowPort O'' p) = ml (lowPort O'' q))
    (h2 : ∀ p q, C'.rel.r p q → ml (upPort O p) = ml (upPort O q))
    (h3 : ∀ z, (C.glue C').r z (rep (ml z))) (x y : Mid O O' O'') :
    (C.glue C').r x y ↔ ml x = ml y := by
  constructor
  · intro h
    have key : C.glue C' ≤ Setoid.ker ml := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact h1 p q hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        exact h2 p q hpq
    exact key h
  · intro h
    have hx := h3 x
    rw [h] at hx
    exact (C.glue C').trans hx ((C.glue C').symm (h3 y))

/-- When every port of a stack of two cobordisms is glued to a port of the composite, the
gluing closes off no component. -/
theorem closed_comp_of_forall_glue (C : Cobordism O O') (C' : Cobordism O' O'')
    (h : ∀ z, ∃ x, (C.glue C').r z (keepPort O' x)) :
    (C.comp C').closed = C.closed + C'.closed := by
  have hempty : ((Finset.univ.image (C.glueCls C')).filter
      fun K => ∀ x, keepPort O' x ∉ K) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨x, hx'⟩ := h z
    exact hx x ((mem_glueCls C C').2 hx')
  change C.closed + C'.closed + _ = _
  rw [hempty]
  simp

/-- A glued component has genus `0` as soon as half the number of its boundary points, its
weight and the number of its boundary circles add up to at least `2`. -/
theorem glueGenus_eq_zero_of_le (C : Cobordism O O') (C' : Cobordism O' O'')
    (K : Finset (Mid O O' O''))
    (h : (2 : ℤ) ≤ (pointCount K / 2 : ℕ) + C.glueWeight C' K +
      circleCount O O'' (Finset.univ.filter fun x => keepPort O' x ∈ K)) :
    C.glueGenus C' K = 0 := by
  unfold glueGenus
  rw [Int.toNat_eq_zero]
  omega

/-- The weight of a glued component is at least `0` when the weights of the components of both
cobordisms are. -/
theorem glueWeight_nonneg (C : Cobordism O O') (C' : Cobordism O' O'')
    (hC : ∀ p, 0 ≤ C.weight p) (hC' : ∀ p, 0 ≤ C'.weight p) (K : Finset (Mid O O' O'')) :
    0 ≤ C.glueWeight C' K := by
  unfold glueWeight
  refine add_nonneg (Finset.sum_nonneg fun r hr => ?_) (Finset.sum_nonneg fun r hr => ?_)
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [partWeight_cls]
    exact hC p
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [partWeight_cls]
    exact hC' p

/-- The weight of a glued component is at least the weight of a component of the lower
cobordism inside it, when the weights of the components of both cobordisms are at least `0`. -/
theorem weight_le_glueWeight (C : Cobordism O O') (C' : Cobordism O' O'')
    (hC : ∀ p, 0 ≤ C.weight p) (hC' : ∀ p, 0 ≤ C'.weight p) {K : Finset (Mid O O' O'')}
    {p : Port O O'} (hp : lowPort O'' p ∈ K) : C.weight p ≤ C.glueWeight C' K := by
  unfold glueWeight
  have hmem : C.cls p ∈ (Finset.univ.filter fun p => lowPort O'' p ∈ K).image C.cls :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
  have hnn : ∀ r ∈ (Finset.univ.filter fun p => lowPort O'' p ∈ K).image C.cls,
      0 ≤ partWeight O O' (r.sup C.genus) r := by
    intro r hr
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    rw [partWeight_cls]
    exact hC q
  have h1 := Finset.single_le_sum hnn hmem
  rw [partWeight_cls] at h1
  have h2 : 0 ≤ ∑ r ∈ (Finset.univ.filter fun p => upPort O p ∈ K).image C'.cls,
      partWeight O' O'' (r.sup C'.genus) r := by
    refine Finset.sum_nonneg fun r hr => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    rw [partWeight_cls]
    exact hC' q
  linarith

end Cobordism

/-! ### Counting boundary points and boundary circles -/

/-- A set of ports that contains two vertical lines has at least two boundary points. -/
theorem two_le_pointCount {α : Type} [DecidableEq α] {K : Finset (Fin k ⊕ α)} {i j : Fin k}
    (hij : i ≠ j) (hi : Sum.inl i ∈ K) (hj : Sum.inl j ∈ K) : 2 ≤ pointCount K := by
  unfold pointCount
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter fun i => Sum.inl i ∈ K := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have h3 := Finset.card_le_card hsub
  rwa [Finset.card_pair hij] at h3

/-- A set of ports that contains a vertical line meets at least one circle. -/
theorem one_le_circleCount_of_inl {O O' : Smoothing k} {P : Finset (Port O O')} {i : Fin k}
    (hi : Sum.inl i ∈ P) : 1 ≤ circleCount O O' P := by
  unfold circleCount
  have h3 : 0 < ((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ P).image fun i =>
      Finset.univ.filter (O.SameCircle O' i)).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩
  omega

/-- A set of ports that contains a loop meets at least one circle. -/
theorem one_le_circleCount_of_inr {O O' : Smoothing k} {P : Finset (Port O O')}
    {l : O.Loop ⊕ O'.Loop} (hl : Sum.inr l ∈ P) : 1 ≤ circleCount O O' P := by
  unfold circleCount
  have h3 : 0 < (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ P).card :=
    Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩
  omega

/-- A set of ports that contains two loops meets at least two circles. -/
theorem two_le_circleCount_of_inr {O O' : Smoothing k} {P : Finset (Port O O')}
    {l m : O.Loop ⊕ O'.Loop} (hlm : l ≠ m) (hl : Sum.inr l ∈ P) (hm : Sum.inr m ∈ P) :
    2 ≤ circleCount O O' P := by
  unfold circleCount
  have hsub : ({l, m} : Finset (O.Loop ⊕ O'.Loop)) ⊆
      Finset.univ.filter fun l' => Sum.inr l' ∈ P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_pair hlm] at h3
  omega

/-- (T1) For four new loops `Cobordism.tubeN` is `Cobordism.tube`. -/
theorem Cobordism.tubeN_four (O : Smoothing k) (a b : Fin 4) :
    Cobordism.tubeN O 4 a b = Cobordism.tube O a b := by
  have key : ∀ x, tubeNLabel O 4 a b x =
      Sum.map id (Sum.map id Fin.val) (tubeLabel O a b x) := by
    rintro (i | l | l | j)
    · rfl
    · rfl
    · rfl
    · change Sum.inr (Sum.inr (if j.val = b.val then a.val else j.val)) =
        Sum.inr (Sum.inr (if j = b then a else j).val)
      by_cases hj : j = b
      · rw [if_pos hj, if_pos (congrArg Fin.val hj)]
      · rw [if_neg hj, if_neg fun h => hj (Fin.ext h)]
  have hinj : Function.Injective
      (Sum.map id (Sum.map id Fin.val) : Fin k ⊕ O.Loop ⊕ Fin 4 → Fin k ⊕ O.Loop ⊕ ℕ) :=
    Sum.map_injective.2 ⟨Function.injective_id,
      Sum.map_injective.2 ⟨Function.injective_id, Fin.val_injective⟩⟩
  refine Cobordism.ofLabel_congr _ _ _ _ fun x y => ?_
  rw [key, key]
  exact hinj.eq_iff

/-! ### The weights of the tubes and of the renamings -/

/-- Every component of `Cobordism.tubeN O m a b` has weight at least `0`: it is a curtain, a
cylinder, a disk or a tube. -/
theorem Cobordism.tubeN_weight_nonneg (O : Smoothing k) (m a b : ℕ)
    (x : Port O (O.addLoops m)) : 0 ≤ (Cobordism.tubeN O m a b).weight x := by
  refine Cobordism.weight_ofLabel_nonneg _ _ (fun _ => rfl)
    (fun l => by rcases l with l | l | j <;> exact ⟨_, rfl⟩) (fun l => ?_) x
  have hold : ∀ l₀ : O.Loop, (Finset.univ.filter fun m' : O.Loop ⊕ (O.addLoops m).Loop =>
      (Sum.inr (Sum.inl l₀) : Fin k ⊕ O.Loop ⊕ ℕ) = tubeNLabel O m a b (Sum.inr m')).card ≤ 2 := by
    intro l₀
    refine (Finset.card_le_card (t := {Sum.inl l₀, Sum.inr (Sum.inl l₀)}) ?_).trans
      Finset.card_le_two
    intro m' hm'
    have h1 := (Finset.mem_filter.1 hm').2
    rcases m' with l' | l' | j'
    · obtain rfl : l₀ = l' := Sum.inl_injective (Sum.inr_injective h1)
      exact Finset.mem_insert_self _ _
    · obtain rfl : l₀ = l' := Sum.inl_injective (Sum.inr_injective h1)
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
  rcases l with l | l | j
  · exact hold l
  · exact hold l
  · refine (Finset.card_le_card_of_injOn (t := ({if j.val = b then a else j.val, b} : Finset ℕ))
      (fun m' : O.Loop ⊕ (O.addLoops m).Loop =>
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Fin.val) m') ?_ ?_).trans Finset.card_le_two
    · intro m' hm'
      have h1 := (Finset.mem_filter.1 hm').2
      rcases m' with l' | l' | j'
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · have h2 : (if j.val = b then a else j.val) = if j'.val = b then a else j'.val :=
          Sum.inr_injective (Sum.inr_injective h1)
        change j'.val ∈ ({if j.val = b then a else j.val, b} : Finset ℕ)
        by_cases hb : j'.val = b
        · rw [hb]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [if_neg hb] at h2
          rw [h2]
          exact Finset.mem_insert_self _ _
    · intro x hx y hy hxy
      have h1 := (Finset.mem_filter.1 hx).2
      have h2 := (Finset.mem_filter.1 hy).2
      rcases x with l' | l' | j'
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · rcases y with l'' | l'' | j''
        · exact absurd (Sum.inr_injective h2) Sum.inr_ne_inl
        · exact absurd (Sum.inr_injective h2) Sum.inr_ne_inl
        · have h3 : j'.val = j''.val := hxy
          rw [Fin.ext h3]

/-- The component of `Cobordism.tubeN O m a b` through a new loop other than the loops `a`
and `b` is a disk, of weight `1`. -/
theorem Cobordism.tubeN_weight_disk (O : Smoothing k) (m a b : ℕ) (j : Fin m) (ha : j.val ≠ a)
    (hb : j.val ≠ b) :
    (Cobordism.tubeN O m a b).weight (Sum.inr (Sum.inr (Sum.inr j))) = 1 := by
  have h1 := Cobordism.weight_ofLabel_inr (f := tubeNLabel O m a b)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm) (fun _ => rfl)
    (fun l => by rcases l with l | l | j <;> exact ⟨_, rfl⟩) (Sum.inr (Sum.inr j))
  have h2 : (Finset.univ.filter fun m' : O.Loop ⊕ (O.addLoops m).Loop =>
      tubeNLabel O m a b (Sum.inr (Sum.inr (Sum.inr j))) = tubeNLabel O m a b (Sum.inr m')) =
      {(Sum.inr (Sum.inr j) : O.Loop ⊕ (O.addLoops m).Loop)} := by
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun m' hm' => ?_⟩
    have h := (Finset.mem_filter.1 hm').2
    rcases m' with l' | l' | j'
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
    · have h3 : (if j.val = b then a else j.val) = if j'.val = b then a else j'.val :=
        Sum.inr_injective (Sum.inr_injective h)
      rw [if_neg hb] at h3
      by_cases hb' : j'.val = b
      · rw [if_pos hb'] at h3
        exact absurd h3 ha
      · rw [if_neg hb'] at h3
        have h4 : j' = j := Fin.ext h3.symm
        subst h4
        rfl
  refine h1.trans ?_
  rw [h2, Finset.card_singleton]
  norm_num

/-- Every component of `Cobordism.dropLoops O` has weight `0` or more: it is a curtain or a
cylinder. -/
theorem Cobordism.dropLoops_weight_nonneg (O : Smoothing k) (x : Port (O.addLoops 0) O) :
    0 ≤ (Cobordism.dropLoops O).weight x := by
  refine Cobordism.weight_ofLabel_nonneg _ _ (fun _ => rfl)
    (fun l => by
      rcases l with (l | j) | l
      · exact ⟨_, rfl⟩
      · exact j.elim0
      · exact ⟨_, rfl⟩) (fun l => ?_) x
  have hold : ∀ l₀ : O.Loop, (Finset.univ.filter fun m' : (O.addLoops 0).Loop ⊕ O.Loop =>
      (Sum.inr l₀ : Fin k ⊕ O.Loop) = dropLoopsLabel O (Sum.inr m')).card ≤ 2 := by
    intro l₀
    refine (Finset.card_le_card (t := {Sum.inl (Sum.inl l₀), Sum.inr l₀}) ?_).trans
      Finset.card_le_two
    intro m' hm'
    have h1 := (Finset.mem_filter.1 hm').2
    rcases m' with (l' | j') | l'
    · obtain rfl : l₀ = l' := Sum.inr_injective h1
      exact Finset.mem_insert_self _ _
    · exact j'.elim0
    · obtain rfl : l₀ = l' := Sum.inr_injective h1
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases l with (l | j) | l
  · exact hold l
  · exact j.elim0
  · exact hold l

/-! ### The tube without new loops is a renaming -/

/-- The label of a port of the stack of `Cobordism.tubeN O 0 a b` and `Cobordism.dropLoops O`:
the first end of the arc of a vertical line, and the loop of `O` that a loop stands for. -/
def dropMidLabel (O : Smoothing k) : Cobordism.Mid O (O.addLoops 0) O → Fin k ⊕ O.Loop
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr l
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl l))) => Sum.inr l
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) => j.elim0
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr l

/-- The port of the composite that carries a given label in the stack of
`Cobordism.tubeN O 0 a b` and `Cobordism.dropLoops O`. -/
def dropMidRep (O : Smoothing k) : Fin k ⊕ O.Loop → Port O O
  | Sum.inl i => Sum.inl i
  | Sum.inr l => Sum.inr (Sum.inl l)

/-- Every port of the stack of `Cobordism.tubeN O 0 a b` and `Cobordism.dropLoops O` is glued to
the port of the composite with its label. -/
theorem glue_dropMidRep (O : Smoothing k) (a b : ℕ) (z : Cobordism.Mid O (O.addLoops 0) O) :
    ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).r z
      (Cobordism.keepPort (O.addLoops 0) (dropMidRep O (dropMidLabel O z))) := by
  have hmid : ∀ l : O.Loop, ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).r
      (Sum.inr (Sum.inr (Sum.inl (Sum.inl l)))) (Sum.inr (Sum.inl l)) := fun l =>
    (Cobordism.tubeN O 0 a b).glue_lowPort (Cobordism.dropLoops O)
      (p := Sum.inr (Sum.inr (Sum.inl l))) (q := Sum.inr (Sum.inl l)) rfl
  rcases z with i | l | (l | j) | l
  · change ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).r (Sum.inl i)
      (Sum.inl (min i (O.pair i)))
    rcases min_choice i (O.pair i) with h | h
    · exact h.symm ▸ ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).refl _
    · rw [h]
      exact (Cobordism.tubeN O 0 a b).glue_lowPort (Cobordism.dropLoops O)
        (p := Sum.inl i) (q := Sum.inl (O.pair i)) ((Cobordism.tubeN O 0 a b).rel_pair i)
  · exact ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).refl _
  · exact hmid l
  · exact j.elim0
  · exact ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).trans
      ((Cobordism.tubeN O 0 a b).glue_upPort (Cobordism.dropLoops O)
        (p := Sum.inr (Sum.inr l)) (q := Sum.inr (Sum.inl (Sum.inl l))) rfl) (hmid l)

/-- Two ports of the stack of `Cobordism.tubeN O 0 a b` and `Cobordism.dropLoops O` are glued
exactly when they carry the same label. -/
theorem glue_tubeN_zero_dropLoops_iff (O : Smoothing k) (a b : ℕ)
    (x y : Cobordism.Mid O (O.addLoops 0) O) :
    ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).r x y ↔
      dropMidLabel O x = dropMidLabel O y := by
  refine Cobordism.glue_iff_of_label _ _ (dropMidLabel O)
    (fun c => Cobordism.keepPort (O.addLoops 0) (dropMidRep O c)) ?_ ?_ (glue_dropMidRep O a b) x y
  · intro p q hpq
    change tubeNLabel O 0 a b p = tubeNLabel O 0 a b q at hpq
    have key : ∀ p, some (dropMidLabel O (Cobordism.lowPort O p)) =
        Sum.elim (fun i => some (Sum.inl i))
          (Sum.elim (fun l => some (Sum.inr l)) fun _ => none) (tubeNLabel O 0 a b p) := by
      rintro (i | l | l | j)
      · rfl
      · rfl
      · rfl
      · exact j.elim0
    exact Option.some_injective _ ((key p).trans ((congrArg _ hpq).trans (key q).symm))
  · intro p q hpq
    change dropLoopsLabel O p = dropLoopsLabel O q at hpq
    have key : ∀ p, dropMidLabel O (Cobordism.upPort O p) = dropLoopsLabel O p := by
      rintro (i | (l | j) | l)
      · rfl
      · rfl
      · exact j.elim0
      · rfl
    rw [key, key]
    exact hpq

/-- (T2) With no new loop `Cobordism.tubeN` is inverse to `Cobordism.dropLoops`. -/
theorem Cobordism.tubeN_zero_comp_dropLoops (O : Smoothing k) (a b : ℕ) :
    (Cobordism.tubeN O 0 a b).comp (Cobordism.dropLoops O) = Cobordism.id O := by
  have hglue := glue_tubeN_zero_dropLoops_iff O a b
  have hkeep : ∀ x : Port O O, Cobordism.idLabel O x =
      Sum.map id Sum.inl (dropMidLabel O (Cobordism.keepPort (O.addLoops 0) x)) := by
    rintro (i | l | l) <;> rfl
  have hkeep' : ∀ x : Port O O, dropMidLabel O (Cobordism.keepPort (O.addLoops 0) x) =
      Sum.map id (Sum.elim id id) (Cobordism.idLabel O x) := by
    rintro (i | l | l) <;> rfl
  have hrel : ∀ x y : Port O O,
      ((Cobordism.tubeN O 0 a b).glue (Cobordism.dropLoops O)).r
        (Cobordism.keepPort (O.addLoops 0) x) (Cobordism.keepPort (O.addLoops 0) y) ↔
      Cobordism.idLabel O x = Cobordism.idLabel O y := by
    intro x y
    rw [hglue]
    constructor
    · intro h
      rw [hkeep, hkeep, h]
    · intro h
      rw [hkeep', hkeep', h]
  refine Cobordism.ext' hrel (fun x => ?_) ?_
  · change (Cobordism.tubeN O 0 a b).glueGenus (Cobordism.dropLoops O)
      ((Cobordism.tubeN O 0 a b).glueCls (Cobordism.dropLoops O)
        (Cobordism.keepPort (O.addLoops 0) x)) = 0
    refine Cobordism.glueGenus_eq_zero_of_le _ _ _ ?_
    have hw := Cobordism.glueWeight_nonneg (Cobordism.tubeN O 0 a b) (Cobordism.dropLoops O)
      (Cobordism.tubeN_weight_nonneg O 0 a b) (Cobordism.dropLoops_weight_nonneg O)
      ((Cobordism.tubeN O 0 a b).glueCls (Cobordism.dropLoops O)
        (Cobordism.keepPort (O.addLoops 0) x))
    have hmem : ∀ y, Cobordism.idLabel O x = Cobordism.idLabel O y →
        Cobordism.keepPort (O.addLoops 0) y ∈
          (Cobordism.tubeN O 0 a b).glueCls (Cobordism.dropLoops O)
            (Cobordism.keepPort (O.addLoops 0) x) := fun y hy =>
      (Cobordism.mem_glueCls _ _).2 ((hrel x y).2 hy)
    have hmem' : ∀ y, Cobordism.idLabel O x = Cobordism.idLabel O y →
        y ∈ Finset.univ.filter fun y => Cobordism.keepPort (O.addLoops 0) y ∈
          (Cobordism.tubeN O 0 a b).glueCls (Cobordism.dropLoops O)
            (Cobordism.keepPort (O.addLoops 0) x) := fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem y hy⟩
    rcases x with i | l | l
    · have h1 := two_le_pointCount (O.pair_ne i).symm (hmem (Sum.inl i) rfl)
        (hmem (Sum.inl (O.pair i)) ((Cobordism.id O).rel_pair i))
      have h2 := one_le_circleCount_of_inl (hmem' (Sum.inl i) rfl)
      omega
    · have h2 := two_le_circleCount_of_inr (l := Sum.inl l) (m := Sum.inr l)
        Sum.inl_ne_inr (hmem' (Sum.inr (Sum.inl l)) rfl) (hmem' (Sum.inr (Sum.inr l)) rfl)
      omega
    · have h2 := two_le_circleCount_of_inr (l := Sum.inl l) (m := Sum.inr l)
        Sum.inl_ne_inr (hmem' (Sum.inr (Sum.inl l)) rfl) (hmem' (Sum.inr (Sum.inr l)) rfl)
      omega
  · rw [Cobordism.closed_comp_of_forall_glue _ _ fun z => ⟨_, glue_dropMidRep O a b z⟩]
    rfl

end BarNatan
