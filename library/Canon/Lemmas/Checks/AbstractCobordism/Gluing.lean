/-
The record of a gluing of abstract cobordisms is the composite of the records.
-/
import Canon.Lemmas.Checks.AbstractCobordism.Count
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep
import Canon.Lemmas.OpenClosedTFT.Marked.GluingDatum

/-!
# The record of a gluing

If a surface is glued from two cobordisms along the middle smoothing, its components are the
classes of the ports of the stack and the old closed components, and the Euler characteristics of
the pieces add up, less one for every middle arc.  So its record is the composite of the two
records.

## Main results

* `Checks.AbstractCobordism.glue_iff`: the components of the stack.
* `Checks.AbstractCobordism.eulerChar_glued`: the Euler characteristic of a glued component.
* `Checks.AbstractCobordism.IsGlued.describes`: the record of the gluing is the composite.
-/

open Set Function

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan BarNatan.Cobordism OpenClosedTFT
open SurfaceDatum (middleSwap)

variable {k : ℕ} {O O' O'' : Smoothing k} {C₁ : Cobordism O O'} {C₂ : Cobordism O' O''}
  {d₁ : Datum O O'} {d₂ : Datum O' O''} {e : Datum O O''}

/-- The datum `e` is that of a surface glued from surfaces of the data `d₁` and `d₂` along the arcs
and the loops of the middle smoothing. -/
abbrev IsGlued (d₁ : Datum O O') (d₂ : Datum O' O'') (e : Datum O O'') : Prop :=
  (d₁.disjointUnion d₂).IsContraction e (middleSwap O.Loop O'.Loop O''.Loop)
    (middleSwap (Start k) (Start k) (Start k)) (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr)

/-- Two components of the two surfaces share a middle arc or a middle loop. -/
abbrev seamRel (d₁ : Datum O O') (d₂ : Datum O' O'') :
    d₁.Comp ⊕ d₂.Comp → d₁.Comp ⊕ d₂.Comp → Prop :=
  (d₁.disjointUnion d₂).glueRel (middleSwap O.Loop O'.Loop O''.Loop)
    (middleSwap (Start k) (Start k) (Start k))

section Succ

variable (h₁ : d₁.succ = sideSucc O O') (h₂ : d₂.succ = sideSucc O' O'')
include h₁ h₂

/-- From an outer arc the boundary leads to a middle arc, and from there to the next outer arc. -/
theorem step_step (x : Start k ⊕ Start k) :
    let T := (d₁.disjointUnion d₂).succ * middleSwap (Start k) (Start k) (Start k)
    T (Sum.map Sum.inl Sum.inr x) ∉ range (Sum.map Sum.inl Sum.inr : Start k ⊕ Start k → _) ∧
      T (T (Sum.map Sum.inl Sum.inr x)) = Sum.map Sum.inl Sum.inr (sideSucc O O'' x) := by
  intro T
  have hT : ∀ y, T y = Sum.map (sideSucc O O') (sideSucc O' O'')
      (middleSwap (Start k) (Start k) (Start k) y) := fun y => by
    rw [← h₁, ← h₂]
    rfl
  simp only [hT]
  rcases x with a | a
  · refine ⟨?_, ?_⟩
    · rintro ⟨y | y, hy⟩ <;> simp [middleSwap, sideSucc] at hy
    · simp [middleSwap, sideSucc, O'.pair_pair]
  · refine ⟨?_, ?_⟩
    · rintro ⟨y | y, hy⟩ <;> simp [middleSwap, sideSucc] at hy
    · simp [middleSwap, sideSucc]

/-- The successor of the glued datum follows the arcs and the vertical lines. -/
theorem IsGlued.succ_eq (he : IsGlued d₁ d₂ e) : e.succ = sideSucc O O'' := by
  refine Equiv.ext fun x => ?_
  obtain ⟨hT, hTT⟩ := step_step h₁ h₂ x
  obtain ⟨n, hn, hx, hmin⟩ := he.isFirstReturn x
  obtain rfl | rfl | hn : n = 1 ∨ n = 2 ∨ 2 < n := by omega
  · exact absurd ⟨_, hx.symm⟩ hT
  · exact he.injective_intervals (hx.symm.trans hTT)
  · exact absurd ⟨_, hTT.symm⟩ (hmin 2 two_pos hn)

/-- No boundary circle of the pieces lies in the middle arcs, so the gluing creates no window. -/
theorem IsGlued.windows_eq (he : IsGlued d₁ d₂ e) (hw₁ : ∀ p, d₁.windows p = 0)
    (hw₂ : ∀ p, d₂.windows p = 0) (p : e.Comp) : e.windows p = 0 := by
  obtain ⟨q, -, -, -, -, hp⟩ := he.exists_merge
  set T := (d₁.disjointUnion d₂).succ * middleSwap (Start k) (Start k) (Start k) with hT
  have hfix : ∀ a, ∃ b, T.SameCycle a b ∧ middleSwap (Start k) (Start k) (Start k) b = b := by
    have hT' : ∀ y, T y = Sum.map (sideSucc O O') (sideSucc O' O'')
        (middleSwap (Start k) (Start k) (Start k) y) := fun y => by
      rw [← h₁, ← h₂]
      rfl
    rintro ((a | a) | (a | a))
    · exact ⟨_, Equiv.Perm.SameCycle.refl _ _, rfl⟩
    · exact ⟨T (.inl (.inr a)), ⟨1, rfl⟩, by rw [hT']; rfl⟩
    · exact ⟨T (.inr (.inl a)), ⟨1, rfl⟩, by rw [hT']; rfl⟩
    · exact ⟨_, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  rw [(hp p).1, finsum_mem_eq_zero_of_forall_eq_zero, zero_add,
    show {a | q ((d₁.disjointUnion d₂).intv a) = p ∧ ∀ b, T.SameCycle a b →
      middleSwap (Start k) (Start k) (Start k) b ≠ b} = ∅ from
      eq_empty_of_forall_notMem fun a ⟨_, ha⟩ => let ⟨b, hb, hb'⟩ := hfix a; ha b hb hb',
    SurfaceDatum.cycleCount, image_empty, ncard_empty]
  rintro (x | x) -
  exacts [hw₁ x, hw₂ x]

end Succ

/-- The component of the two surfaces at a port of the stack. -/
def midComp (d₁ : Datum O O') (d₂ : Datum O' O'') : Mid O O' O'' → d₁.Comp ⊕ d₂.Comp
  | .inl i => .inl (portComp d₁ (.inl i))
  | .inr (.inl l) => .inl (d₁.circ (.inl l))
  | .inr (.inr (.inl l)) => .inl (d₁.circ (.inr l))
  | .inr (.inr (.inr l)) => .inr (d₂.circ (.inr l))

/-- A port of the stack lies on a component of one of the two surfaces. -/
def Over (d₁ : Datum O O') (d₂ : Datum O' O'') (z : Mid O O' O'') (u : d₁.Comp ⊕ d₂.Comp) : Prop :=
  (∃ p, z = lowPort O'' p ∧ u = .inl (portComp d₁ p)) ∨
    ∃ p, z = upPort O p ∧ u = .inr (portComp d₂ p)

/-- A port lies on its component. -/
theorem over_midComp (z : Mid O O' O'') : Over d₁ d₂ z (midComp d₁ d₂ z) := by
  rcases z with i | l | l | l
  · exact Or.inl ⟨.inl i, rfl, rfl⟩
  · exact Or.inl ⟨.inr (.inl l), rfl, rfl⟩
  · exact Or.inl ⟨.inr (.inr l), rfl, rfl⟩
  · exact Or.inr ⟨.inr (.inr l), rfl, rfl⟩

/-- The components of the lower surface that carry a port. -/
theorem exists_over_inl {u : d₁.Comp} :
    (∃ x, Over d₁ d₂ x (.inl u)) ↔ u ∈ range (portComp d₁) := by
  constructor
  · rintro ⟨x, ⟨p, -, hp⟩ | ⟨p, -, hp⟩⟩
    · exact ⟨p, (Sum.inl.inj hp).symm⟩
    · exact absurd hp Sum.inl_ne_inr
  · rintro ⟨p, rfl⟩
    exact ⟨_, Or.inl ⟨p, rfl, rfl⟩⟩

/-- The components of the upper surface that carry a port. -/
theorem exists_over_inr {u : d₂.Comp} :
    (∃ x, Over d₁ d₂ x (.inr u)) ↔ u ∈ range (portComp d₂) := by
  constructor
  · rintro ⟨x, ⟨p, -, hp⟩ | ⟨p, -, hp⟩⟩
    · exact absurd hp Sum.inr_ne_inl
    · exact ⟨p, (Sum.inr.inj hp).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, Or.inr ⟨p, rfl, rfl⟩⟩

section Merge

variable (h₁ : Describes C₁ d₁) (h₂ : Describes C₂ d₂)
include h₁ h₂

/-- Two ports on one component are glued. -/
theorem Over.glue {z z' : Mid O O' O''} {u : d₁.Comp ⊕ d₂.Comp} (h : Over d₁ d₂ z u)
    (h' : Over d₁ d₂ z' u) : (C₁.glue C₂).r z z' := by
  rcases h with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩ <;> rcases h' with ⟨p', rfl, h⟩ | ⟨p', rfl, h⟩
  · exact C₁.glue_lowPort C₂ ((h₁.rel_iff _ _).2 (Sum.inl.inj h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact C₁.glue_upPort C₂ ((h₂.rel_iff _ _).2 (Sum.inr.inj h))

omit h₂ in
/-- A middle arc of the upper surface is glued to the arc of the lower surface at the same boundary
point. -/
theorem eqvGen_upPort (p : Port O' O'') : Relation.EqvGen (seamRel d₁ d₂)
    (midComp d₁ d₂ (upPort O p)) (.inr (portComp d₂ p)) := by
  rcases p with i | l | l
  · refine .rel _ _ (Or.inr ⟨.inl (.inr (arcAt O' i)), ?_, rfl⟩)
    exact congrArg Sum.inl (intv_arcAt h₁.succ_eq i).symm
  · exact .rel _ _ (Or.inl ⟨.inl (.inr l), rfl, rfl⟩)
  · exact .refl _

omit h₂ in
/-- All components at a port become one component of the glued surface. -/
theorem Over.eqvGen {z : Mid O O' O''} {u : d₁.Comp ⊕ d₂.Comp} (h : Over d₁ d₂ z u) :
    Relation.EqvGen (seamRel d₁ d₂) (midComp d₁ d₂ z) u := by
  rcases h with ⟨p, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · rcases p with i | l | l <;> exact .refl _
  · exact eqvGen_upPort h₁ p

/-- Components which become one component of the glued surface are equal or carry glued ports. -/
theorem eq_or_over {u v : d₁.Comp ⊕ d₂.Comp} (h : Relation.EqvGen (seamRel d₁ d₂) u v) :
    u = v ∨ ∃ x y, Over d₁ d₂ x u ∧ Over d₁ d₂ y v ∧ (C₁.glue C₂).r x y := by
  induction h with
  | rel u v h =>
    have hc : ∀ l : O'.Loop, ∃ x, Over d₁ d₂ x (.inl (d₁.circ (.inr l))) ∧
        Over d₁ d₂ x (.inr (d₂.circ (.inl l))) := fun l =>
      ⟨_, Or.inl ⟨.inr (.inr l), rfl, rfl⟩, Or.inr ⟨.inr (.inl l), rfl, rfl⟩⟩
    have ha : ∀ a : Start k, ∃ x, Over d₁ d₂ x (.inl (d₁.intv (.inr a))) ∧
        Over d₁ d₂ x (.inr (d₂.intv (.inl a))) := fun a =>
      ⟨_, Or.inl ⟨.inl a, rfl, congrArg Sum.inl (intv_eq_portComp h₁.succ_eq (.inr a))⟩,
        Or.inr ⟨.inl a, rfl, congrArg Sum.inr (intv_eq_portComp h₂.succ_eq (.inl a))⟩⟩
    rcases h with ⟨(l | l) | (l | l), rfl, rfl⟩ | ⟨(a | a) | (a | a), rfl, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨x, hx, hx'⟩ := hc l
      exact Or.inr ⟨x, x, hx, hx', (C₁.glue C₂).refl x⟩
    · obtain ⟨x, hx, hx'⟩ := hc l
      exact Or.inr ⟨x, x, hx', hx, (C₁.glue C₂).refl x⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · obtain ⟨x, hx, hx'⟩ := ha a
      exact Or.inr ⟨x, x, hx, hx', (C₁.glue C₂).refl x⟩
    · obtain ⟨x, hx, hx'⟩ := ha a
      exact Or.inr ⟨x, x, hx', hx, (C₁.glue C₂).refl x⟩
    · exact Or.inl rfl
  | refl u => exact Or.inl rfl
  | symm u v _ ih =>
    rcases ih with rfl | ⟨x, y, hx, hy, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, x, hy, hx, (C₁.glue C₂).symm h⟩
  | trans u v w _ _ ih ih' =>
    rcases ih with rfl | ⟨x, y, hx, hy, h⟩
    · exact ih'
    rcases ih' with rfl | ⟨x', y', hx', hy', h'⟩
    · exact Or.inr ⟨x, y, hx, hy, h⟩
    · exact Or.inr ⟨x, y', hx, hy', (C₁.glue C₂).trans h
        ((C₁.glue C₂).trans (hy.glue h₁ h₂ hx') h')⟩

/-- **The components of the stack.**  Two ports are glued exactly when their components become one
component of the glued surface. -/
theorem glue_iff (x y : Mid O O' O'') : (C₁.glue C₂).r x y ↔
    Relation.EqvGen (seamRel d₁ d₂) (midComp d₁ d₂ x) (midComp d₁ d₂ y) := by
  have hlow : ∀ p : Port O O', midComp d₁ d₂ (lowPort O'' p) = .inl (portComp d₁ p) := by
    rintro (i | l | l) <;> rfl
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨p, hp, r, hr, h⟩ | ⟨p, hp, r, hr, h⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hr, hlow, hlow,
          (h₁.rel_iff p r).1 h]
        exact .refl _
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hr]
        refine .trans _ _ _ (eqvGen_upPort h₁ p) ?_
        rw [(h₂.rel_iff p r).1 h]
        exact .symm _ _ (eqvGen_upPort h₁ r)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    rcases eq_or_over h₁ h₂ h with h | ⟨x', y', hx, hy, h⟩
    · exact (over_midComp x).glue h₁ h₂ (h ▸ over_midComp y)
    · exact (C₁.glue C₂).trans ((over_midComp x).glue h₁ h₂ hx)
        ((C₁.glue C₂).trans h (hy.glue h₁ h₂ (over_midComp y)))

variable {q : d₁.Comp ⊕ d₂.Comp → e.Comp}
  (hq : ∀ x y, q x = q y ↔ Relation.EqvGen (seamRel d₁ d₂) x y)
include hq

/-- The ports of the lower surface on a glued component. -/
theorem lowPort_mem_iff (z : Mid O O' O'') (p : Port O O') :
    lowPort O'' p ∈ C₁.glueCls C₂ z ↔ q (.inl (portComp d₁ p)) = q (midComp d₁ d₂ z) := by
  rw [mem_glueCls, glue_iff h₁ h₂, ← hq, eq_comm,
    show midComp d₁ d₂ (lowPort O'' p) = .inl (portComp d₁ p) by rcases p with i | l | l <;> rfl]

/-- The ports of the upper surface on a glued component. -/
theorem upPort_mem_iff (z : Mid O O' O'') (p : Port O' O'') :
    upPort O p ∈ C₁.glueCls C₂ z ↔ q (.inr (portComp d₂ p)) = q (midComp d₁ d₂ z) := by
  rw [mem_glueCls, glue_iff h₁ h₂, ← hq, eq_comm, (hq _ _).2 (eqvGen_upPort h₁ p)]

/-- The components in a glued component that carries a port carry ports themselves. -/
theorem exists_over {v : d₁.Comp ⊕ d₂.Comp} {z : Mid O O' O''} (h : q v = q (midComp d₁ d₂ z)) :
    ∃ x, Over d₁ d₂ x v := by
  rcases eq_or_over h₁ h₂ ((hq _ _).1 h) with rfl | ⟨x, -, hx, -, -⟩
  · exact ⟨z, over_midComp z⟩
  · exact ⟨x, hx⟩

/-- **The Euler characteristic of a glued component** is the sum of the weights of its pieces plus
the number of its vertical lines over even boundary points. -/
theorem eulerChar_glued (z : Mid O O' O'')
    (hχ : 2 * e.eulerChar (q (midComp d₁ d₂ z)) +
      ({a | q ((d₁.disjointUnion d₂).intv a) = q (midComp d₁ d₂ z) ∧
        middleSwap (Start k) (Start k) (Start k) a ≠ a}.ncard : ℤ) =
      2 * ∑ᶠ x ∈ q ⁻¹' {q (midComp d₁ d₂ z)}, (d₁.disjointUnion d₂).eulerChar x) :
    e.eulerChar (q (midComp d₁ d₂ z)) = C₁.glueWeight C₂ (C₁.glueCls C₂ z) +
      (pointCount (C₁.glueCls C₂ z) / 2 : ℕ) := by
  classical
  have := Fintype.ofFinite d₁.Comp
  have := Fintype.ofFinite d₂.Comp
  set K := C₁.glueCls C₂ z with hK
  set p := q (midComp d₁ d₂ z) with hp
  have hn := pointCount_div_two O K (C₁.inl_pair_mem_glueCls C₂ z)
  set B := Finset.univ.filter fun a : Start k => (Sum.inl (a : Fin k) : Mid O O' O'') ∈ K with hB
  have hs₁ := sum_partWeight_eq h₁ (Finset.univ.filter fun x => lowPort O'' x ∈ K)
    (Finset.univ.filter fun u => q (.inl u) = p)
    (fun x => by
      rw [Finset.mem_filter, Finset.mem_filter, lowPort_mem_iff h₁ h₂ hq, ← hp]
      simp only [Finset.mem_univ, true_and])
    fun u hu => exists_over_inl.1 (exists_over h₁ h₂ hq (Finset.mem_filter.1 hu).2)
  have hs₂ := sum_partWeight_eq h₂ (Finset.univ.filter fun x => upPort O x ∈ K)
    (Finset.univ.filter fun u => q (.inr u) = p)
    (fun x => by
      rw [Finset.mem_filter, Finset.mem_filter, upPort_mem_iff h₁ h₂ hq, ← hp]
      simp only [Finset.mem_univ, true_and])
    fun u hu => exists_over_inr.1 (exists_over h₁ h₂ hq (Finset.mem_filter.1 hu).2)
  have hB₁ : (Finset.univ.filter fun a : Start k => (Sum.inl (a : Fin k) : Port O O') ∈
      Finset.univ.filter fun x => lowPort O'' x ∈ K) = B :=
    Finset.filter_congr fun a _ => by
      rw [Finset.mem_filter, lowPort_inl]
      simp only [Finset.mem_univ, true_and]
  have hB₂ : (Finset.univ.filter fun a : Start k => (Sum.inl (a : Fin k) : Port O' O'') ∈
      Finset.univ.filter fun x => upPort O x ∈ K) = B :=
    Finset.filter_congr fun a _ => by
      rw [Finset.mem_filter, upPort_inl]
      simp only [Finset.mem_univ, true_and]
  rw [hB₁] at hs₁
  rw [hB₂] at hs₂
  have hcard : {a | q ((d₁.disjointUnion d₂).intv a) = p ∧
      middleSwap (Start k) (Start k) (Start k) a ≠ a}.ncard = 2 * B.card := by
    have h1 : ∀ b : Start k, q (.inl (d₁.intv (.inr b))) = p ↔ b ∈ B := fun b => by
      rw [intv_eq_portComp h₁.succ_eq, hp, ← lowPort_mem_iff h₁ h₂ hq, Finset.mem_filter]
      exact (and_iff_right (Finset.mem_univ _)).symm
    have h2 : ∀ b : Start k, q (.inr (d₂.intv (.inl b))) = p ↔ b ∈ B := fun b => by
      rw [intv_eq_portComp h₂.succ_eq, hp, ← upPort_mem_iff h₁ h₂ hq, Finset.mem_filter]
      exact (and_iff_right (Finset.mem_univ _)).symm
    have hset : {a | q ((d₁.disjointUnion d₂).intv a) = p ∧
        middleSwap (Start k) (Start k) (Start k) a ≠ a} =
        (fun b => .inl (.inr b)) '' (B : Set (Start k)) ∪ (fun b => .inr (.inl b)) '' B := by
      ext ((a | a) | (a | a))
      · simp [middleSwap]
      · show q (.inl (d₁.intv (.inr a))) = p ∧ _ ↔ _
        simpa [middleSwap] using h1 a
      · show q (.inr (d₂.intv (.inl a))) = p ∧ _ ↔ _
        simpa [middleSwap] using h2 a
      · simp [middleSwap]
    rw [hset, ncard_union_eq, ncard_image_of_injective _ fun _ _ h => by simpa using h,
      ncard_image_of_injective _ fun _ _ h => by simpa using h, ncard_coe_finset, two_mul]
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact Sum.inr_ne_inl h
  have hsum : ∑ᶠ x ∈ q ⁻¹' {p}, (d₁.disjointUnion d₂).eulerChar x =
      ∑ u ∈ Finset.univ.filter (fun u => q (.inl u) = p), d₁.eulerChar u +
        ∑ u ∈ Finset.univ.filter (fun u => q (.inr u) = p), d₂.eulerChar u := by
    refine (finsum_mem_sum_type _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [← finsum_mem_coe_finset]
      exact finsum_mem_congr (by ext; simp) fun u _ => d₁.eulerChar_disjointUnion_inl d₂ u
    · rw [← finsum_mem_coe_finset]
      exact finsum_mem_congr (by ext; simp) fun u _ => d₁.eulerChar_disjointUnion_inr d₂ u
  rw [hcard, hsum] at hχ
  rw [hn, glueWeight, hs₁, hs₂]
  push_cast at hχ
  omega

/-- A component of the two surfaces without boundary is a component of the glued surface. -/
theorem eq_of_closed {v w : d₁.Comp ⊕ d₂.Comp} (hv : ∀ x, ¬ Over d₁ d₂ x v) (h : q v = q w) :
    w = v := by
  rcases eq_or_over h₁ h₂ ((hq _ _).1 h) with h | ⟨x, -, hx, -, -⟩
  · exact h.symm
  · exact absurd hx (hv x)

open Classical in
/-- **The closed components of the glued surface** are those of the two surfaces and the glued
components all of whose ports lie on middle loops. -/
theorem count_closed_comp (hqs : Surjective q)
    (hport : ∀ x, portComp e x = q (midComp d₁ d₂ (keepPort O' x)))
    (hgen : ∀ z, e.genus (q (midComp d₁ d₂ z)) = C₁.glueGenus C₂ (C₁.glueCls C₂ z))
    (hcl : ∀ v, (∀ x, ¬ Over d₁ d₂ x v) → e.genus (q v) = Sum.elim d₁.genus d₂.genus v) (g : ℕ) :
    (C₁.comp C₂).closed.count g =
      Nat.card {p : e.Comp // p ∉ range (portComp e) ∧ e.genus p = g} := by
  have := Finite.of_surjective _ hqs
  have hrel : ∀ x y, (C₁.glue C₂).r x y ↔ q (midComp d₁ d₂ x) = q (midComp d₁ d₂ y) := fun x y =>
    (glue_iff h₁ h₂ x y).trans (hq _ _).symm
  set K := (Finset.univ.image (C₁.glueCls C₂)).filter fun K => ∀ x, keepPort O' x ∉ K with hK
  have hmem : ∀ z, C₁.glueCls C₂ z ∈ K ↔ q (midComp d₁ d₂ z) ∉ range (portComp e) := fun z => by
    rw [hK, Finset.mem_filter, and_iff_right (Finset.mem_image_of_mem _ (Finset.mem_univ z))]
    refine ⟨fun h ⟨x, hx⟩ => h x ?_, fun h x hx => h ⟨x, ?_⟩⟩
    · rw [mem_glueCls, hrel, ← hport, hx]
    · rw [mem_glueCls, hrel] at hx
      rw [hport, hx]
  set A := {v | (∀ x, ¬ Over d₁ d₂ x v) ∧ Sum.elim d₁.genus d₂.genus v = g} with hA
  set B := {p | ∃ z, q (midComp d₁ d₂ z) = p ∧ C₁.glueCls C₂ z ∈ K ∧
    C₁.glueGenus C₂ (C₁.glueCls C₂ z) = g} with hB
  have hset : {p : e.Comp | p ∉ range (portComp e) ∧ e.genus p = g} = q '' A ∪ B := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      obtain ⟨v, rfl⟩ := hqs p
      by_cases hv : ∃ x, Over d₁ d₂ x v
      · obtain ⟨z, hz⟩ := hv
        rw [← (hq _ _).2 (hz.eqvGen h₁)] at hp1 hp2 ⊢
        exact Or.inr ⟨z, rfl, (hmem z).2 hp1, (hgen z).symm.trans hp2⟩
      · rw [not_exists] at hv
        exact Or.inl ⟨v, ⟨hv, (hcl v hv).symm.trans hp2⟩, rfl⟩
    · rintro (⟨v, ⟨hv, hg⟩, rfl⟩ | ⟨z, rfl, hz, hg⟩)
      · refine ⟨fun ⟨x, hx⟩ => ?_, (hcl v hv).trans hg⟩
        exact hv _ (eq_of_closed h₁ h₂ hq hv (hx.symm.trans (hport x)) ▸ over_midComp _)
      · exact ⟨(hmem z).1 hz, (hgen z).trans hg⟩
  have hdisj : Disjoint (q '' A) B := Set.disjoint_left.2 <| by
    rintro _ ⟨v, ⟨hv, -⟩, rfl⟩ ⟨z, hz, -⟩
    exact hv _ (eq_of_closed h₁ h₂ hq hv hz.symm ▸ over_midComp _)
  have hold : (q '' A).ncard = C₁.closed.count g + C₂.closed.count g := by
    rw [InjOn.ncard_image fun v hv w _ h => (eq_of_closed h₁ h₂ hq hv.1 h).symm,
      h₁.closed_eq, h₂.closed_eq,
      show A = Sum.inl '' {u | u ∉ range (portComp d₁) ∧ d₁.genus u = g} ∪
        Sum.inr '' {u | u ∉ range (portComp d₂) ∧ d₂.genus u = g} from ?_,
      ncard_union_eq disjoint_image_inl_image_inr, ncard_image_of_injective _ Sum.inl_injective,
      ncard_image_of_injective _ Sum.inr_injective]
    · rfl
    · ext (u | u)
      · simp [hA, ← exists_over_inl (d₂ := d₂)]
      · simp [hA, ← exists_over_inr (d₁ := d₁)]
  have hnew : B.ncard = (K.val.map (C₁.glueGenus C₂)).count g := by
    let F : e.Comp → Finset (Mid O O' O'') := fun p =>
      Finset.univ.filter fun z => q (midComp d₁ d₂ z) = p
    have hF : ∀ z, F (q (midComp d₁ d₂ z)) = C₁.glueCls C₂ z := fun z =>
      Finset.filter_congr fun x _ => by rw [hrel, eq_comm]
    have hinj : InjOn F B := by
      rintro _ ⟨z, rfl, -⟩ p - h
      have hz : z ∈ F (q (midComp d₁ d₂ z)) := Finset.mem_filter.2 ⟨Finset.mem_univ z, rfl⟩
      rw [h] at hz
      exact (Finset.mem_filter.1 hz).2
    rw [Multiset.count_map, ← hinj.ncard_image, ← Finset.filter_val, ← Finset.card_def,
      ← ncard_coe_finset]
    congr 1
    ext L
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨z, rfl, hz, hg⟩, rfl⟩
      rw [hF]
      exact ⟨hz, hg.symm⟩
    · rintro ⟨hL, hg⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL).1
      exact ⟨_, ⟨z, rfl, hL, hg.symm⟩, hF z⟩
  refine Eq.trans ?_ (congrArg ncard hset).symm
  rw [ncard_union_eq hdisj, hold, hnew]
  exact (Multiset.count_add _ _ _).trans (congrArg (· + _) (Multiset.count_add _ _ _))

end Merge

/-- Every arc lies on a component that carries a port. -/
theorem exists_over_intv (h₁ : d₁.succ = sideSucc O O') (h₂ : d₂.succ = sideSucc O' O'') (a) :
    ∃ x, Over d₁ d₂ x ((d₁.disjointUnion d₂).intv a) := by
  rcases a with a | a
  · exact ⟨_, Or.inl ⟨_, rfl, congrArg Sum.inl (intv_eq_portComp h₁ a)⟩⟩
  · exact ⟨_, Or.inr ⟨_, rfl, congrArg Sum.inr (intv_eq_portComp h₂ a)⟩⟩

/-- Every loop lies on a component that carries a port. -/
theorem exists_over_circ (c) : ∃ x, Over d₁ d₂ x ((d₁.disjointUnion d₂).circ c) := by
  rcases c with c | c
  · exact ⟨_, Or.inl ⟨.inr c, rfl, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨.inr c, rfl, rfl⟩⟩

/-- **The record of a gluing.**  If `C₁` and `C₂` describe two data then their composite describes
the datum of the glued surface. -/
theorem IsGlued.describes (h₁ : Describes C₁ d₁) (h₂ : Describes C₂ d₂) (he : IsGlued d₁ d₂ e) :
    Describes (C₁.comp C₂) e := by
  classical
  have := Fintype.ofFinite d₁.Comp
  have := Fintype.ofFinite d₂.Comp
  have := Fintype.ofFinite e.Comp
  have hsucc := he.succ_eq h₁.succ_eq h₂.succ_eq
  have hwin := he.windows_eq h₁.succ_eq h₂.succ_eq h₁.windows_eq h₂.windows_eq
  obtain ⟨q, hqs, hqc, hqa, hq, hp⟩ := he.exists_merge
  have hport : ∀ x : Port O O'', portComp e x = q (midComp d₁ d₂ (keepPort O' x)) := by
    rintro (i | l | l)
    · exact (hqa (.inl (arcAt O i))).symm
    · exact (hqc (.inl l)).symm
    · exact (hqc (.inr l)).symm
  have hrel : ∀ x y, (C₁.glue C₂).r x y ↔ q (midComp d₁ d₂ x) = q (midComp d₁ d₂ y) := fun x y =>
    (glue_iff h₁ h₂ x y).trans (hq _ _).symm
  have hgen : ∀ z, e.genus (q (midComp d₁ d₂ z)) = C₁.glueGenus C₂ (C₁.glueCls C₂ z) := by
    intro z
    have h3 := eulerChar_glued h₁ h₂ hq z (hp _).2
    have h4 := C₁.two_mul_glueGenus C₂ z
    have h5 := boundaryCount_eq hsucc hwin (q (midComp d₁ d₂ z))
    rw [show (Finset.univ.filter fun x => portComp e x = q (midComp d₁ d₂ z)) =
      Finset.univ.filter fun x => keepPort O' x ∈ C₁.glueCls C₂ z from
      Finset.filter_congr fun x _ => by rw [hport, mem_glueCls, hrel, eq_comm]] at h5
    rw [SurfaceDatum.eulerChar, h5] at h3
    omega
  -- the closed components of the two surfaces
  have hcl : ∀ v : (d₁.disjointUnion d₂).Comp, (∀ x, ¬ Over d₁ d₂ x v) →
      e.genus (q v) = (d₁.disjointUnion d₂).genus v := by
    intro v hv
    have hr : ∀ x, portComp e x ≠ q v := fun x hx => by
      rw [hport] at hx
      exact hv _ (eq_of_closed h₁ h₂ hq hv hx.symm ▸ over_midComp _)
    have h3 := (hp (q v)).2
    have h4 : q ⁻¹' {q v} = {v} := Set.ext fun w =>
      ⟨fun h => eq_of_closed h₁ h₂ hq hv (Eq.symm h), fun h => congrArg q h⟩
    have h5 : ∀ a, q ((d₁.disjointUnion d₂).intv a) ≠ q v := fun a ha => by
      obtain ⟨x, hx⟩ := exists_over_intv h₁.succ_eq h₂.succ_eq a
      exact hv x (eq_of_closed h₁ h₂ hq hv ha.symm ▸ hx)
    have h6 : (d₁.disjointUnion d₂).boundaryCount v = 0 := by
      rw [SurfaceDatum.boundaryCount,
        show (d₁.disjointUnion d₂).circ ⁻¹' {v} = ∅ from eq_empty_of_forall_notMem fun c hc =>
          let ⟨x, hx⟩ := exists_over_circ c; hv x ((show _ = v from hc) ▸ hx),
        show (d₁.disjointUnion d₂).intv ⁻¹' {v} = ∅ from eq_empty_of_forall_notMem fun a ha =>
          h5 a (congrArg q ha), ncard_empty, SurfaceDatum.cycleCount, image_empty, ncard_empty]
      rw [zero_add, add_zero]
      rcases v with v | v
      exacts [h₁.windows_eq v, h₂.windows_eq v]
    have h7 : e.boundaryCount (q v) = 0 := by
      rw [boundaryCount_eq hsucc hwin, Finset.filter_false_of_mem fun x _ => hr x]
      simp [circleCount]
    rw [h4, finsum_mem_singleton, SurfaceDatum.eulerChar, SurfaceDatum.eulerChar, h6, h7,
      show {a | q ((d₁.disjointUnion d₂).intv a) = q v ∧
        middleSwap (Start k) (Start k) (Start k) a ≠ a} = ∅ from
        eq_empty_of_forall_notMem fun a ha => h5 a ha.1, ncard_empty] at h3
    omega
  refine ⟨hsucc, hwin, fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [hport, hport]
    exact hrel _ _
  · rw [hport]
    exact hgen _
  · exact count_closed_comp h₁ h₂ hq hqs hport hgen
      (fun v hv => (hcl v hv).trans (by cases v <;> rfl)) g

end Checks.AbstractCobordism
