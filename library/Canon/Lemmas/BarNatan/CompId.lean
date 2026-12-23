/-
The product cobordism is a unit for the composition of cobordisms.
-/
import Canon.Lemmas.BarNatan.Genus

/-!
# The unit laws of the composition of cobordisms

The product cobordism `O × I` placed below or atop a cobordism `C` gives `C` back:
`BarNatan.Cobordism.id_comp` and `BarNatan.Cobordism.comp_id`.

Both proofs follow the same path.  The ports of the stack are sent back to the ports of `C`
(`dropLow`, `dropUp`), two ports of the stack are glued exactly when their images lie on one
component of `C`, the curtains and cylinders of the product cobordism have weight `0`, and no
glued component is closed.
-/

namespace BarNatan

namespace Cobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- The genus is constant on a component, so its supremum over the component is its value. -/
theorem sup_genus_cls (C : Cobordism O O') (x : Port O O') : (C.cls x).sup C.genus = C.genus x := by
  refine le_antisymm (Finset.sup_le fun y hy => ?_) (Finset.le_sup (f := C.genus) ?_)
  · exact (C.genus_congr x y ((mem_cls C).1 hy)).ge
  · exact (mem_cls C).2 (C.rel.refl x)

/-- Two cobordisms with the same components, the same weights and the same closed components
are equal. -/
theorem ext_of_weight {C D : Cobordism O O'} (hr : ∀ x y, C.rel.r x y ↔ D.rel.r x y)
    (hw : ∀ x, C.weight x = D.weight x) (hc : C.closed = D.closed) : C = D := by
  refine ext' hr (fun x => ?_) hc
  have hcls : C.cls x = D.cls x := by
    ext y
    rw [mem_cls, mem_cls]
    exact hr x y
  have h := hw x
  unfold weight partWeight at h
  rw [hcls] at h
  omega

/-! ### The weights of the product cobordism -/

/-- Two boundary points lie on one component of the product cobordism exactly when they are the
ends of one arc. -/
theorem id_rel_inl_iff (O : Smoothing k) (i j : Fin k) :
    (Cobordism.id O).rel.r (Sum.inl i) (Sum.inl j) ↔ j = i ∨ j = O.pair i := by
  change idLabel O (Sum.inl i) = idLabel O (Sum.inl j) ↔ _
  simp only [idLabel, Sum.inl.injEq]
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

/-- A curtain of the product cobordism has weight `0`. -/
theorem weight_id_inl (O : Smoothing k) (i : Fin k) : (Cobordism.id O).weight (Sum.inl i) = 0 := by
  have hpts : (Finset.univ.filter fun j : Fin k =>
      (Sum.inl j : Port O O) ∈ (Cobordism.id O).cls (Sum.inl i)) = {i, O.pair i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, id_rel_inl_iff,
      Finset.mem_insert, Finset.mem_singleton]
  have hloops : (Finset.univ.filter fun l : O.Loop ⊕ O.Loop =>
      (Sum.inr l : Port O O) ∈ (Cobordism.id O).cls (Sum.inl i)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun l _ hl => ?_
    rw [mem_cls] at hl
    change idLabel O (Sum.inl i) = idLabel O (Sum.inr l) at hl
    rcases l with l | l <;> simp [idLabel] at hl
  have hcirc : Finset.univ.filter (O.SameCircle O (O.pair i)) =
      Finset.univ.filter (O.SameCircle O i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Smoothing.sameCircle_equivalence O O).trans (O.sameCircle_pair O i) h,
      fun h => (Smoothing.sameCircle_equivalence O O).trans
        ((Smoothing.sameCircle_equivalence O O).symm (O.sameCircle_pair O i)) h⟩
  have hne : i ≠ O.pair i := fun h => O.pair_ne i h.symm
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, Finset.image_insert, Finset.image_singleton, hcirc, Finset.pair_eq_singleton,
    Finset.card_singleton, Finset.card_empty, Finset.card_pair hne]
  rfl

/-- Two loops lie on one component of the product cobordism exactly when they are copies of one
loop. -/
theorem id_rel_inr_iff (O : Smoothing k) (l m : O.Loop ⊕ O.Loop) :
    (Cobordism.id O).rel.r (Sum.inr l) (Sum.inr m) ↔ Sum.elim id id l = Sum.elim id id m := by
  change idLabel O (Sum.inr l) = idLabel O (Sum.inr m) ↔ _
  rcases l with l | l <;> rcases m with m | m <;> simp [idLabel]

/-- A cylinder of the product cobordism has weight `0`. -/
theorem weight_id_inr (O : Smoothing k) (l : O.Loop ⊕ O.Loop) :
    (Cobordism.id O).weight (Sum.inr l) = 0 := by
  have hpts : (Finset.univ.filter fun j : Fin k =>
      (Sum.inl j : Port O O) ∈ (Cobordism.id O).cls (Sum.inr l)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
    rw [mem_cls] at hj
    change idLabel O (Sum.inr l) = idLabel O (Sum.inl j) at hj
    rcases l with l | l <;> simp [idLabel] at hj
  have hloops : (Finset.univ.filter fun m : O.Loop ⊕ O.Loop =>
      (Sum.inr m : Port O O) ∈ (Cobordism.id O).cls (Sum.inr l)) =
      {Sum.inl (Sum.elim id id l), Sum.inr (Sum.elim id id l)} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, id_rel_inr_iff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases m with m | m
    · simp only [Sum.elim_inl, id_eq, Sum.inl.injEq, reduceCtorEq, or_false]
      exact eq_comm
    · simp only [Sum.elim_inr, id_eq, Sum.inr.injEq, reduceCtorEq, false_or]
      exact eq_comm
  unfold weight partWeight circleCount pointCount
  rw [hpts, hloops, Finset.image_empty, Finset.card_empty,
    Finset.card_pair (by simp)]
  simp [Cobordism.id]

/-- Every component of the product cobordism has weight `0`. -/
theorem weight_id (O : Smoothing k) (x : Port O O) : (Cobordism.id O).weight x = 0 := by
  rcases x with i | l
  · exact weight_id_inl O i
  · exact weight_id_inr O l

/-- The components of the product cobordism contribute nothing to the weight of a glued
component. -/
theorem sum_partWeight_id (O : Smoothing k) (S : Finset (Port O O)) :
    ∑ r ∈ S.image (Cobordism.id O).cls,
      partWeight O O (r.sup (Cobordism.id O).genus) r = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hr
  rw [sup_genus_cls]
  exact weight_id O x

/-- The components of a cobordism inside one of its components contribute its weight. -/
theorem sum_partWeight_cls (C : Cobordism O O') (x : Port O O') :
    ∑ r ∈ (C.cls x).image C.cls, partWeight O O' (r.sup C.genus) r = C.weight x := by
  have h : (C.cls x).image C.cls = {C.cls x} := by
    ext r
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_cls] at hy
      exact (C.cls_eq_of_rel hy).symm
    · rintro rfl
      exact ⟨x, (mem_cls C).2 (C.rel.refl x), rfl⟩
  rw [h, Finset.sum_singleton, sup_genus_cls]
  rfl

/-! ### The product cobordism below -/

/-- The port of `C` that a port of the stack of the product cobordism and `C` stands for: the
bottom copy and the middle copy of a loop of `O` both stand for that loop. -/
def dropLow : Mid O O O' → Port O O'
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr l)

theorem dropLow_upPort (p : Port O O') : dropLow (upPort O p) = p := by
  rcases p with i | l | l <;> rfl

theorem dropLow_keepPort (x : Port O O') : dropLow (keepPort O x) = x := by
  rcases x with i | l | l <;> rfl

/-- Ports on one component of the product cobordism stand for ports on one component of `C`. -/
theorem rel_dropLow_lowPort (C : Cobordism O O') {p q : Port O O}
    (h : (Cobordism.id O).rel.r p q) :
    C.rel.r (dropLow (lowPort O' p)) (dropLow (lowPort O' q)) := by
  rcases p with i | l <;> rcases q with j | m
  · rcases (id_rel_inl_iff O i j).1 h with rfl | rfl
    · exact C.rel.refl _
    · exact C.rel_pair i
  · exfalso
    change idLabel O (Sum.inl i) = idLabel O (Sum.inr m) at h
    rcases m with m | m <;> simp [idLabel] at h
  · exfalso
    change idLabel O (Sum.inr l) = idLabel O (Sum.inl j) at h
    rcases l with l | l <;> simp [idLabel] at h
  · have h' := (id_rel_inr_iff O l m).1 h
    rcases l with l | l <;> rcases m with m | m <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h' <;> subst h' <;> exact C.rel.refl _

/-- Two ports of the stack of the product cobordism and `C` are glued exactly when they stand
for ports on one component of `C`. -/
theorem glue_id_left_iff (C : Cobordism O O') (x y : Mid O O O') :
    ((Cobordism.id O).glue C).r x y ↔ C.rel.r (dropLow x) (dropLow y) := by
  constructor
  · intro h
    have key : (Cobordism.id O).glue C ≤ C.rel.comap dropLow := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact rel_dropLow_lowPort C hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        change C.rel.r (dropLow (upPort O p)) (dropLow (upPort O q))
        rw [dropLow_upPort, dropLow_upPort]
        exact hpq
    exact key h
  · intro h
    have hx : ∀ z : Mid O O O', ((Cobordism.id O).glue C).r z (upPort O (dropLow z)) := by
      intro z
      rcases z with i | l | l | l
      · exact ((Cobordism.id O).glue C).refl _
      · exact (Cobordism.id O).glue_lowPort C (p := Sum.inr (Sum.inl l))
          (q := Sum.inr (Sum.inr l)) rfl
      · exact ((Cobordism.id O).glue C).refl _
      · exact ((Cobordism.id O).glue C).refl _
    exact ((Cobordism.id O).glue C).trans (hx x)
      (((Cobordism.id O).glue C).trans ((Cobordism.id O).glue_upPort C h)
        (((Cobordism.id O).glue C).symm (hx y)))

/-- The product cobordism placed below a cobordism `C` gives `C`. -/
theorem id_comp (C : Cobordism O O') : (Cobordism.id O).comp C = C := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · have h := glue_id_left_iff C (keepPort O x) (keepPort O y)
    rw [dropLow_keepPort, dropLow_keepPort] at h
    exact h
  · rw [weight_comp]
    unfold glueWeight
    rw [sum_partWeight_id, zero_add]
    have hS : (Finset.univ.filter fun p =>
        upPort O p ∈ (Cobordism.id O).glueCls C (keepPort O x)) = C.cls x := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_glueCls, mem_cls,
        glue_id_left_iff, dropLow_keepPort, dropLow_upPort]
    rw [hS, sum_partWeight_cls]
  · have hempty : ((Finset.univ.image ((Cobordism.id O).glueCls C)).filter
        fun K => ∀ x, keepPort O x ∉ K) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
      refine hx (dropLow z) ?_
      rw [mem_glueCls, glue_id_left_iff, dropLow_keepPort]
    change (Cobordism.id O).closed + C.closed + _ = C.closed
    rw [hempty]
    simp [Cobordism.id]

/-! ### The product cobordism atop -/

/-- The port of `C` that a port of the stack of `C` and the product cobordism stands for: the
middle copy and the top copy of a loop of `O'` both stand for that loop. -/
def dropUp : Mid O O' O' → Port O O'
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr l)
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr l)

theorem dropUp_lowPort (p : Port O O') : dropUp (lowPort O' p) = p := by
  rcases p with i | l | l <;> rfl

theorem dropUp_keepPort (x : Port O O') : dropUp (keepPort O' x) = x := by
  rcases x with i | l | l <;> rfl

/-- Ports on one component of the product cobordism stand for ports on one component of `C`. -/
theorem rel_dropUp_upPort (C : Cobordism O O') {p q : Port O' O'}
    (h : (Cobordism.id O').rel.r p q) :
    C.rel.r (dropUp (upPort O p)) (dropUp (upPort O q)) := by
  rcases p with i | l <;> rcases q with j | m
  · rcases (id_rel_inl_iff O' i j).1 h with rfl | rfl
    · exact C.rel.refl _
    · exact C.rel_pair' i
  · exfalso
    change idLabel O' (Sum.inl i) = idLabel O' (Sum.inr m) at h
    rcases m with m | m <;> simp [idLabel] at h
  · exfalso
    change idLabel O' (Sum.inr l) = idLabel O' (Sum.inl j) at h
    rcases l with l | l <;> simp [idLabel] at h
  · have h' := (id_rel_inr_iff O' l m).1 h
    rcases l with l | l <;> rcases m with m | m <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h' <;> subst h' <;> exact C.rel.refl _

/-- Two ports of the stack of `C` and the product cobordism are glued exactly when they stand
for ports on one component of `C`. -/
theorem glue_id_right_iff (C : Cobordism O O') (x y : Mid O O' O') :
    (C.glue (Cobordism.id O')).r x y ↔ C.rel.r (dropUp x) (dropUp y) := by
  constructor
  · intro h
    have key : C.glue (Cobordism.id O') ≤ C.rel.comap dropUp := by
      refine Setoid.eqvGen_le fun a b hab => ?_
      rcases hab with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        change C.rel.r (dropUp (lowPort O' p)) (dropUp (lowPort O' q))
        rw [dropUp_lowPort, dropUp_lowPort]
        exact hpq
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        exact rel_dropUp_upPort C hpq
    exact key h
  · intro h
    have hx : ∀ z : Mid O O' O', (C.glue (Cobordism.id O')).r z (lowPort O' (dropUp z)) := by
      intro z
      rcases z with i | l | l | l
      · exact (C.glue (Cobordism.id O')).refl _
      · exact (C.glue (Cobordism.id O')).refl _
      · exact (C.glue (Cobordism.id O')).refl _
      · exact C.glue_upPort (Cobordism.id O') (p := Sum.inr (Sum.inr l))
          (q := Sum.inr (Sum.inl l)) rfl
    exact (C.glue (Cobordism.id O')).trans (hx x)
      ((C.glue (Cobordism.id O')).trans (C.glue_lowPort (Cobordism.id O') h)
        ((C.glue (Cobordism.id O')).symm (hx y)))

/-- The product cobordism placed atop a cobordism `C` gives `C`. -/
theorem comp_id (C : Cobordism O O') : C.comp (Cobordism.id O') = C := by
  refine ext_of_weight (fun x y => ?_) (fun x => ?_) ?_
  · have h := glue_id_right_iff C (keepPort O' x) (keepPort O' y)
    rw [dropUp_keepPort, dropUp_keepPort] at h
    exact h
  · rw [weight_comp]
    unfold glueWeight
    rw [sum_partWeight_id, add_zero]
    have hS : (Finset.univ.filter fun p =>
        lowPort O' p ∈ C.glueCls (Cobordism.id O') (keepPort O' x)) = C.cls x := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_glueCls, mem_cls,
        glue_id_right_iff, dropUp_keepPort, dropUp_lowPort]
    rw [hS, sum_partWeight_cls]
  · have hempty : ((Finset.univ.image (C.glueCls (Cobordism.id O'))).filter
        fun K => ∀ x, keepPort O' x ∉ K) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun K hK hx => ?_
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hK
      refine hx (dropUp z) ?_
      rw [mem_glueCls, glue_id_right_iff, dropUp_keepPort]
    change C.closed + (Cobordism.id O').closed + _ = C.closed
    rw [hempty]
    simp [Cobordism.id]

/-! ### The components of a composite -/

section Glue

open Finset

variable {O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')

/-- A port has the component of `p` exactly when it lies in it. -/
theorem cls_eq_iff_mem {x p : Port O O'} : C.cls x = C.cls p ↔ x ∈ C.cls p := by
  constructor
  · intro h
    rw [← h, mem_cls]
  · intro h
    exact (C.cls_eq_of_rel ((C.mem_cls).1 h)).symm

/-- Two ports of the stack have the same glued component exactly when they are glued. -/
theorem glueCls_eq_iff {z z' : Mid O O' O''} :
    C.glueCls C' z = C.glueCls C' z' ↔ (C.glue C').r z z' := by
  constructor
  · intro h
    have : z' ∈ C.glueCls C' z := by
      rw [h, mem_glueCls]
    exact (C.mem_glueCls C').1 this
  · intro h
    ext w
    rw [mem_glueCls, mem_glueCls]
    exact ⟨fun h' => (C.glue C').trans ((C.glue C').symm h) h', fun h' => (C.glue C').trans h h'⟩

/-- The ports of the composite on a set `K` of ports of the stack. -/
def keptPorts (O' : Smoothing k) (K : Finset (Mid O O' O'')) : Finset (Port O O'') :=
  univ.filter fun y => keepPort O' y ∈ K

/-- The genus of a component of the composite is the genus of the glued component. -/
theorem sup_genus_keptPorts {z : Mid O O' O''} {x : Port O O''}
    (hx : keepPort O' x ∈ C.glueCls C' z) :
    (keptPorts O' (C.glueCls C' z)).sup (C.comp C').genus = C.glueGenus C' (C.glueCls C' z) := by
  have hc : ∀ y ∈ keptPorts O' (C.glueCls C' z),
      (C.comp C').genus y = C.glueGenus C' (C.glueCls C' z) := by
    intro y hy
    rw [keptPorts, mem_filter, mem_glueCls] at hy
    change C.glueGenus C' (C.glueCls C' (keepPort O' y)) = _
    rw [(C.glueCls_eq_iff C').2 hy.2]
  rw [sup_congr rfl hc]
  exact sup_const ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩ _

/-- The components of the composite are the glued components that meet the bottom smoothing,
the top smoothing or a vertical line. -/
theorem image_cls_comp :
    univ.image (C.comp C').cls =
      ((univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K).image
        (keptPorts O') := by
  ext s
  simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨C.glueCls C' (keepPort O' x), ⟨⟨_, rfl⟩, x, (C.mem_glueCls C').2 ((C.glue C').refl _)⟩,
      (C.cls_comp C' x).symm⟩
  · rintro ⟨K, ⟨⟨z, rfl⟩, x, hx⟩, rfl⟩
    refine ⟨x, ?_⟩
    rw [cls_comp, (C.glueCls_eq_iff C').2 ((C.mem_glueCls C').1 hx)]
    rfl

/-- Different glued components that meet the bottom, the top or a vertical line give different
components of the composite. -/
theorem keptPorts_injOn {K₁ K₂ : Finset (Mid O O' O'')}
    (h₁ : K₁ ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K)
    (h₂ : K₂ ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K)
    (h : keptPorts O' K₁ = keptPorts O' K₂) : K₁ = K₂ := by
  simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at h₁ h₂
  obtain ⟨⟨z₁, rfl⟩, x, hx⟩ := h₁
  obtain ⟨⟨z₂, rfl⟩, -⟩ := h₂
  have hx' : x ∈ keptPorts O' (C.glueCls C' z₂) := by
    rw [← h]
    exact mem_filter.2 ⟨mem_univ _, hx⟩
  rw [keptPorts, mem_filter, mem_glueCls] at hx'
  rw [mem_glueCls] at hx
  exact (C.glueCls_eq_iff C').2 ((C.glue C').trans hx ((C.glue C').symm hx'.2))

end Glue

end Cobordism

end BarNatan
