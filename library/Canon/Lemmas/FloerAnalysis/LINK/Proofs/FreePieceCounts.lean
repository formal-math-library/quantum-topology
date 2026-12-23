/-
The lens and the two bigons of a small free pair are counted oddly.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeBigons
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.LocalCount
import Mathlib.GroupTheory.Perm.List

/-!
# The counts in the three regions of a small free pair

Each of the lens and the two bigons is an embedded bigon without flat domains below it, so its
class has an odd number of orbits for a generic path.  The bigons avoid the basepoints.  The lens
holds the new one; it avoids the basepoints of a diagram with the same circles whose basepoints
are marked points of the two bigons and of the regions that an alternating cycle through the
region of the coordinate runs through.  In an admissible diagram there is such a cycle: otherwise
the pieces of the upper circles reachable from that region less those of the lower circles would
be a non-negative periodic domain.

## Main results

* `FloerAnalysis.Link.exists_perm_region`: the cycle through a region.
* `FloerAnalysis.Link.holdsForGenericPath_odd_freeRegion`: the three counts are odd.
-/

open Set Metric Filter Function Complex Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-! ### A cycle through a region -/

/-- What can be reached along a relation is reached by a path without repetition. -/
theorem exists_nodup_isChain_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r b a) : ∃ xs : List α, (b :: xs).Nodup ∧ (b :: xs).IsChain r ∧
      (b :: xs).getLast (List.cons_ne_nil b xs) = a := by
  classical
  induction h with
  | refl => exact ⟨[], by simp, List.isChain_singleton b, rfl⟩
  | @tail c a' _ hstep ih =>
    obtain ⟨xs, hnd, hch, hlast⟩ := ih
    by_cases hm : a' ∈ b :: xs
    · -- the path up to the first visit
      obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm
      refine ⟨xs.take n, ?_, ?_, ?_⟩
      · rw [← List.take_succ_cons]
        exact hnd.sublist (List.take_sublist _ _)
      · rw [← List.take_succ_cons]
        exact hch.take _
      · have : (b :: xs.take n).getLast (List.cons_ne_nil _ _) = (b :: xs)[n] := by
          simp only [← List.take_succ_cons]
          rw [List.getLast_eq_getElem, List.getElem_take]
          congr 1
          simp at hn ⊢
          omega
        rw [this, he]
    · refine ⟨xs ++ [a'], ?_, ?_, by simp⟩
      · rw [← List.cons_append]
        exact hnd.append (List.nodup_singleton a') (by simpa using hm)
      · rw [← List.cons_append]
        refine hch.append (List.isChain_singleton a') fun x hx y hy => ?_
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b xs), hlast] at hx
        cases hx
        cases hy
        exact hstep

/-- **A cycle along a relation.**  If `a` can be reached from `b` along a reflexive relation, some
permutation sends `a` to `b` and every other element to a related one. -/
theorem exists_perm_of_reflTransGen {α : Type*} {r : α → α → Prop} (hr : ∀ i, r i i) {a b : α}
    (h : Relation.ReflTransGen r b a) : ∃ π : Equiv.Perm α, π a = b ∧ ∀ i ≠ a, r i (π i) := by
  classical
  obtain ⟨xs, hnd, hch, hlast⟩ := exists_nodup_isChain_of_reflTransGen h
  refine ⟨(b :: xs).formPerm, by rw [← hlast, List.formPerm_apply_getLast], fun i hi => ?_⟩
  by_cases hm : i ∈ b :: xs
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
    have hn1 : n + 1 < (b :: xs).length := by
      by_contra hge
      refine hi ?_
      rw [← hlast, List.getLast_eq_getElem]
      congr 1
      omega
    rw [List.formPerm_apply_lt_getElem _ hnd _ hn1]
    exact List.isChain_iff_getElem.1 hch n hn1
  · rw [List.formPerm_apply_of_notMem hm]
    exact hr i

/-- **A cycle through a region.**  In an admissible diagram let a point off the circles lie in the
piece of the lower circles of the basepoint `a` and in that of the upper circles of `b`.  There is
a permutation that sends `a` to `b` and every other index to one whose upper piece meets the lower
piece of the index in a region. -/
theorem exists_perm_region {D : PointedDiagram} (hadm : D.IsAdmissible) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {a b : Fin D.k}
    (ha : D.w a ∈ connectedComponentIn (circleSet D.lower)ᶜ q)
    (hb : D.w b ∈ connectedComponentIn (circleSet D.upper)ᶜ q) :
    ∃ π : Equiv.Perm (Fin D.k), π a = b ∧ ∀ i ≠ a, ∃ p ∈ offCurves (range ∘ D.lower)
      (range ∘ D.upper), D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ p ∧
        D.w (π i) ∈ connectedComponentIn (circleSet D.upper)ᶜ p := by
  classical
  set r : Fin D.k → Fin D.k → Prop := fun i j => ∃ p ∈ offCurves (range ∘ D.lower)
    (range ∘ D.upper), D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ p ∧
      D.w j ∈ connectedComponentIn (circleSet D.upper)ᶜ p with hr
  have hrefl : ∀ i, r i i := fun i =>
    ⟨D.w i, D.w_notMem i, mem_connectedComponentIn fun h => D.w_notMem i (Or.inl h),
      mem_connectedComponentIn fun h => D.w_notMem i (Or.inr h)⟩
  -- the pieces reachable from `b` give a non-negative periodic domain
  have hreach : Relation.ReflTransGen r b a := by
    by_contra hn
    set T : Set (Fin D.k) := {i | Relation.ReflTransGen r b i}
    set fa : D.Surface → ℤ := fun p =>
      if ∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ p then -1 else 0 with hfa
    set fb : D.Surface → ℤ := fun p =>
      if ∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.upper)ᶜ p then 1 else 0 with hfb
    have hA : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ fa :=
      isPeriodicDomain_of_forall_lower_component (fun x _ y hy => by
        rw [← compl_eq_univ_sdiff] at hy
        simp only [hfa, connectedComponentIn_eq hy]) (fun y hy => absurd hy (notMem_empty y))
    have hB : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) ∅ fb :=
      isPeriodicDomain_of_forall_upper_component (fun x _ y hy => by
        rw [← compl_eq_univ_sdiff] at hy
        simp only [hfb, connectedComponentIn_eq hy]) (fun y hy => absurd hy (notMem_empty y))
    have hlow : ∀ m, ∀ i, D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w m) → i = m :=
      fun m i h => (D.w_mem_lowerComponent_iff m i).1 h
    have hup : ∀ m, ∀ i, D.w i ∈ connectedComponentIn (circleSet D.upper)ᶜ (D.w m) → i = m :=
      fun m i h => (D.upper_component _ fun h' => D.w_notMem m (Or.inr h')).unique h
        (mem_connectedComponentIn fun h' => D.w_notMem m (Or.inr h'))
    have hw0 : ∀ y ∈ range D.w, fa y + fb y = 0 := by
      rintro _ ⟨m, rfl⟩
      have e1 : (∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w m)) ↔ m ∈ T :=
        ⟨fun ⟨i, hi, h⟩ => hlow m i h ▸ hi, fun h => ⟨m, h,
          mem_connectedComponentIn fun h' => D.w_notMem m (Or.inl h')⟩⟩
      have e2 : (∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.upper)ᶜ (D.w m)) ↔ m ∈ T :=
        ⟨fun ⟨i, hi, h⟩ => hup m i h ▸ hi, fun h => ⟨m, h,
          mem_connectedComponentIn fun h' => D.w_notMem m (Or.inr h')⟩⟩
      simp only [hfa, hfb, e1, e2]
      split_ifs <;> norm_num
    have h0 := hadm _ (hA.add hB hw0) (fun y hy => ?_) q ⟨mem_univ q, hq⟩
    · have eb : ∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.upper)ᶜ q :=
        ⟨b, Relation.ReflTransGen.refl, hb⟩
      have ea : ¬∃ i ∈ T, D.w i ∈ connectedComponentIn (circleSet D.lower)ᶜ q :=
        fun ⟨i, hi, h⟩ => hn ((D.lower_component q fun h' => hq (Or.inl h')).unique h ha ▸ hi)
      simp [hfa, hfb, eb, ea] at h0
    · simp only [hfa, hfb]
      split_ifs with h1 h2 <;> try norm_num
      obtain ⟨i, hi, h⟩ := h1
      obtain ⟨j, hj, -⟩ := D.upper_component y fun h' => hy.2 (Or.inr h')
      exact absurd ⟨j, hi.tail ⟨y, hy.2, h, hj⟩, hj⟩ h2
  exact exists_perm_of_reflTransGen hrefl hreach

/-- Points in the pieces of the basepoints, matched by a bijection, meet each piece once. -/
theorem existsUnique_mem_component_of_equiv {X : Type*} [TopologicalSpace X] {L : Set X}
    {ι κ : Type*} {u : ι → X} {w : κ → X} (σ : ι ≃ κ)
    (hu : ∀ i, u i ∈ connectedComponentIn Lᶜ (w (σ i)))
    (hw : ∀ q ∉ L, ∃! m, w m ∈ connectedComponentIn Lᶜ q) :
    ∀ q ∉ L, ∃! i, u i ∈ connectedComponentIn Lᶜ q := by
  intro q hq
  refine (σ.existsUnique_congr fun {i} => ?_).2 (hw q hq)
  constructor <;> intro h
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq (hu i)]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hu i⟩)
  · rw [connectedComponentIn_eq h]
    exact hu i

/-! ### The regions -/

variable {τ l : ℝ} {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

include hτ in
/-- At a generator a region has point measure one quarter. -/
theorem pointMeasure_freeRegion (i : Fin 3) (x : D.Generator) (a : Bool) :
    pointMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1)
      (freeGenerators hc hdis h (x, a)).1 = 1 / 4 := by
  rw [indicator_freeRegion_eq,
    pointMeasure_freeDomain hc hdis h hτ (fun _ _ => Eventually.of_forall fun _ => rfl)]
  have h0 : pointMeasure (range ∘ D.lower) (range ∘ D.upper) (fun _ => 0) x.1 = 0 := by
    refine Multiset.sum_eq_zero fun v hv => ?_
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hv
    simp [pointMeasureAt]
  rw [h0]
  fin_cases i <;> simp

include hτ in
/-- **No flat domains below a region**: a non-negative domain below it is zero or has Euler
measure one half. -/
theorem eq_zero_of_le_freeRegion (i : Fin 3)
    {x y : (freePairData hc hdis h).addPair.Generator}
    {φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1}
    {g : D.Surface → ℤ} {μ : ℤ}
    (hg : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ g)
    (hpos : ∀ q ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper), 0 ≤ g q)
    (hle : ∀ q ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper),
      g q ≤ (freeRegion c τ l i).indicator 1 q)
    (hμ : (μ : ℚ) = eulerMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) g +
      pointMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) g x.1 +
      pointMeasure (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) g y.1)
    (hμ0 : μ ≤ 0) :
    (∀ q ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper), g q = 0) ∧ x = y := by
  have hreg := BP.eq_on_regions (D := (freePairData hc hdis h).addPair)
          (BP.eventually_domain_eq (freePairData hc hdis h).addPair hg)
  obtain ⟨z₀, hz₀, hR⟩ := freeRegion_mem_regions hc hdis h hτ i
  have hout : ∀ q ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper),
      q ∉ freeRegion c τ l i → g q = 0 := fun q hq hn =>
    le_antisymm (by simpa [hn] using hle q hq) (hpos q hq)
  have hin : ∀ q ∈ freeRegion c τ l i, g q = g z₀ := fun q hq => hreg z₀ hz₀ q (hR ▸ hq)
  have hz₀R : z₀ ∈ freeRegion c τ l i := hR ▸ mem_connectedComponentIn hz₀
  have h01 : g z₀ = 0 ∨ g z₀ = 1 := by
    have h1 := hle z₀ hz₀
    have h2 := hpos z₀ hz₀
    simp [hz₀R] at h1
    omega
  classical
  rcases h01 with h0 | h1
  · have hz : ∀ q ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper), g q = 0 :=
      fun q hq => if hm : q ∈ freeRegion c τ l i then (hin q hm).trans h0 else hout q hq hm
    exact ⟨hz, Cells.eq_of_dartValue_eq_zero hg (funext fun e =>
      hz _ ((Cells.cellPair (freePairData hc hdis h).addPair).cornerPoint_mem_off e))⟩
  · exfalso
    have heq : EqOn g ((freeRegion c τ l i).indicator 1)
        (offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper)) := fun q hq => by
      by_cases hm : q ∈ freeRegion c τ l i
      · simp [hm, hin q hm, h1]
      · simp [hm, hout q hq hm]
    obtain ⟨⟨x₀, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x
    obtain ⟨⟨y₀, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y
    rw [eulerMeasure_congr heq, pointMeasure_congr heq, pointMeasure_congr heq,
      eulerMeasure_freeRegion hc hdis h hτ i, pointMeasure_freeRegion hc hdis h hτ,
      pointMeasure_freeRegion hc hdis h hτ] at hμ
    have : (μ : ℚ) ≤ 0 := by exact_mod_cast hμ0
    rw [hμ] at this
    norm_num at this

include hc in
/-- The coordinate lies in one piece of the complement of a family of circles. -/
theorem source_subset_component {L : Set D.Surface} (hL : (c.coord 0).source ⊆ Lᶜ) {y : D.Surface}
    (hy : y ∈ connectedComponentIn Lᶜ (c.point 0)) :
    (c.coord 0).source ⊆ connectedComponentIn Lᶜ y :=
  connectedComponentIn_eq hy ▸
    (isPreconnected_source hc).subset_connectedComponentIn (c.point_mem 0) hL

/-- The disc in the surface with centre `k` and radius `r` holds the points of the disc in the
coordinate. -/
theorem freePoint_mem_image_freeDisc {r : ℝ} {k e : ℂ} (hr : 0 < r) (he : e ∈ ball k r) :
    freePoint c l e ∈ freeDisc c l r k '' ball 0 1 := by
  refine ⟨(e - k) / r, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm] at he
    rwa [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
  · have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp [freePoint, freeDisc, mul_div_cancel₀ _ hr', ← mul_add, mul_assoc]

/-- The closed disc in the surface with centre `k` and radius `r` holds no other points than those
of the closed disc in the coordinate. -/
theorem image_freeDisc_subset {r : ℝ} (hr : 0 < r) (k : ℂ) :
    freeDisc c l r k '' closedBall 0 1 ⊆ freePoint c l '' closedBall k r := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨k + r * z, ?_, by simp [freePoint, freeDisc, mul_add, mul_assoc]⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)

/-- **Marked points of the old regions.**  The lower piece of a point misses the coordinate.  Then
some marked point lies in the same two pieces as that point. -/
theorem exists_marked_mem_components (A : AnalyticData (freePairData hc hdis h).addPair)
    {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hps : Disjoint (connectedComponentIn (circleSet D.lower)ᶜ p) (c.coord 0).source) :
    ∃ z ∈ A.marked, z ∈ connectedComponentIn (circleSet D.lower)ᶜ p ∧
      z ∈ connectedComponentIn (circleSet D.upper)ᶜ p := by
  have hpc := mem_connectedComponentIn (F := (circleSet D.lower)ᶜ) fun h' => hp (Or.inl h')
  have hp' : p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) := by
    have hpsrc : p ∉ (c.coord 0).source := disjoint_left.1 hps hpc
    show p ∉ circleSet (freePairData hc hdis h).addPair.lower ∪
      circleSet (freePairData hc hdis h).addPair.upper
    rw [(freePairData hc hdis h).circleSet_lower, (freePairData hc hdis h).circleSet_upper]
    rintro ((hm | hm) | (hm | hm))
    exacts [hpsrc ((range_subset_source hc h).1 hm), hp (Or.inl hm),
      hpsrc ((range_subset_source hc h).2 hm), hp (Or.inr hm)]
  rw [offCurves_eq] at hp'
  obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion p hp'
  rw [← offCurves_eq] at hzc
  have hz' := connectedComponentIn_mono p (freePairData hc hdis h).offCurves_subset hzc
  exact ⟨z, hz, connectedComponentIn_mono p (compl_subset_compl.2 subset_union_left) hz',
    connectedComponentIn_mono p (compl_subset_compl.2 subset_union_right) hz'⟩

include hτ in
/-- **Basepoints off the lens.**  Marked points of the two bigons and of the regions of a cycle
through that of the coordinate: one in each piece of each family, none in the lens. -/
theorem exists_lens_basepoints (hadm : D.IsAdmissible)
    (A : AnalyticData (freePairData hc hdis h).addPair) :
    ∃ w : Fin (D.k + 1) → D.Surface, Injective w ∧ (∀ m, w m ∈ A.marked) ∧
      (∀ q ∉ ⋃ i, range ((freePairData hc hdis h).addPair.lower i), ∃! m, w m ∈
        connectedComponentIn (⋃ i, range ((freePairData hc hdis h).addPair.lower i))ᶜ q) ∧
      (∀ q ∉ ⋃ i, range ((freePairData hc hdis h).addPair.upper i), ∃! m, w m ∈
        connectedComponentIn (⋃ i, range ((freePairData hc hdis h).addPair.upper i))ᶜ q) ∧
      ∀ m, w m ∉ freeRegion c τ l 0 := by
  classical
  have hsrcoff := source_subset_offCurves (c := c) hdis
  set q := c.point 0
  have hq : q ∈ (c.coord 0).source := c.point_mem 0
  obtain ⟨a, ha, -⟩ := D.lower_component q fun h' => hsrcoff hq (Or.inl h')
  obtain ⟨b, hb, -⟩ := D.upper_component q fun h' => hsrcoff hq (Or.inr h')
  obtain ⟨π, hπa, hπ⟩ := exists_perm_region hadm (hsrcoff hq) ha hb
  have hcompA : (c.coord 0).source ⊆ connectedComponentIn (circleSet D.lower)ᶜ (D.w a) :=
    source_subset_component hc (fun y hy h' => hsrcoff hy (Or.inl h')) ha
  have hcompB : (c.coord 0).source ⊆ connectedComponentIn (circleSet D.upper)ᶜ (D.w b) :=
    source_subset_component hc (fun y hy h' => hsrcoff hy (Or.inr h')) hb
  -- a marked point in each of the new regions
  have hbig : ∀ i, ∃ e ∈ freePiece τ i, freePoint c l e ∈ A.marked := fun i => by
    obtain ⟨y, hy, hR⟩ := freeRegion_mem_regions hc hdis h hτ i
    rw [offCurves_eq] at hy hR
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion y hy
    obtain ⟨e, he, rfl⟩ := (hR ▸ hzc : z ∈ freeRegion c τ l i)
    exact ⟨e, he, hz⟩
  choose e he hem using hbig
  have hold : ∀ i ≠ a, ∃ z ∈ A.marked, z ∉ (c.coord 0).source ∧
      z ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w i) ∧
      z ∈ connectedComponentIn (circleSet D.upper)ᶜ (D.w (π i)) := by
    intro i hi
    obtain ⟨p, hp, hpA, hpB⟩ := hπ i hi
    have hps : Disjoint (connectedComponentIn (circleSet D.lower)ᶜ (D.w i)) (c.coord 0).source :=
      disjoint_left.2 fun x hx hs => hi ((D.w_mem_lowerComponent_iff a i).1 (by
        rw [connectedComponentIn_eq (hcompA hs), ← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn fun h' => D.w_notMem i (Or.inl h')))
    have hpA' := connectedComponentIn_eq hpA
    have hpB' := connectedComponentIn_eq hpB
    obtain ⟨z, hz, hzA, hzB⟩ := exists_marked_mem_components hc hdis h A hp (hpA' ▸ hps)
    exact ⟨z, hz, disjoint_left.1 hps (hpA' ▸ hzA), hpA' ▸ hzA, hpB' ▸ hzB⟩
  choose u hum hus huA huB using hold
  -- the lists for the two families
  set pt : Fin 3 → D.Surface := fun i => freePoint c l (e i)
  have hsrc : ∀ i, pt i ∈ (c.coord 0).source := fun i =>
    freePoint_mem_source hc h (freePiece_subset_scaled h hτ i (he i))
  let U : D.Surface → Fin D.k → D.Surface := fun s i => if hi : i = a then s else u i hi
  have hψ := isDisc_freePoint (c := c) hc h.pos
  have hdisc : ∀ {r : ℝ} {k : ℂ}, 0 < r →
      (∀ z ∈ closedBall k (3 / 2 * r), (l : ℂ) * z ∈ (c.coord 0).target) → ∀ i,
      (e i ∈ ball k r → pt i ∈ freeDisc c l r k '' ball 0 1) ∧
      (e i ∉ closedBall k r → ∀ m, U (pt i) m ∉ freeDisc c l r k '' closedBall 0 1) := by
    intro r k hr hk i
    refine ⟨freePoint_mem_image_freeDisc hr, fun hi m hmem => ?_⟩
    obtain ⟨z, hz, hzm⟩ := image_freeDisc_subset hr k hmem
    have ht : (l : ℂ) * z ∈ (c.coord 0).target :=
      hk _ (closedBall_subset_closedBall (by linarith) hz)
    by_cases hm : m = a
    · simp only [U, dif_pos hm] at hzm
      exact hi (hψ.injOn ((mem_ball_iff_mem_target hc h.pos).2 ht)
        (freePiece_subset_scaled h hτ i (he i)) hzm ▸ hz)
    · simp only [U, dif_neg hm] at hzm
      exact hus m hm (hzm ▸ (c.coord 0).map_target ht)
  have hs1 := he 1
  have hs2 := he 2
  simp only [freePiece, freeSign, mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val,
    one_mul, neg_mul, Left.neg_pos_iff] at hs1 hs2
  -- the lower family
  have hU1 : ∀ i, U (pt 2) i ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w i) := fun i => by
    by_cases hi : i = a
    · subst hi
      simpa [U] using hcompA (hsrc 2)
    · simpa [U, hi] using huA i hi
  have hex₁ : ∀ p ∉ circleSet D.lower, ∃! m, U (pt 2) m ∈
      connectedComponentIn (circleSet D.lower)ᶜ p :=
    existsUnique_mem_component_of_equiv (Equiv.refl _) hU1 D.lower_component
  have hlow := BP.existsUnique_mem_component_disc (isDisc_freeDisc h.pos h.norm_lt.2.2.1 _)
    (by norm_num : (1 : ℝ) < 3 / 2) (ball_subset_domain h.norm_lt.2.2.1 (h.mem_target hc).1)
    (disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis
      (image_freeDisc_subset_source h.norm_lt.2.2.1 (h.mem_target hc).1 hx) (Or.inl (Or.inl hx')))
    ((hdisc h.norm_lt.2.2.1 (h.mem_target hc).1 2).2 ((lowerFn_sign hτ _).2.1 hs2.2))
    ((hdisc h.norm_lt.2.2.1 (h.mem_target hc).1 1).1 ((lowerFn_sign hτ _).1.1 hs1.2)) hex₁
  -- the upper family
  have hex₂ : ∀ p ∉ circleSet D.upper, ∃! m, U (pt 1) m ∈
      connectedComponentIn (circleSet D.upper)ᶜ p :=
    existsUnique_mem_component_of_equiv π (fun i => by
      by_cases hi : i = a
      · subst hi
        simpa [U, hπa] using hcompB (hsrc 1)
      · simpa [U, hi] using huB i hi) D.upper_component
  have hupp := BP.existsUnique_mem_component_disc (isDisc_freeDisc h.pos h.norm_lt.2.2.2 _)
    (by norm_num : (1 : ℝ) < 3 / 2) (ball_subset_domain h.norm_lt.2.2.2 (h.mem_target hc).2)
    (disjoint_left.2 fun x hx hx' => notMem_of_mem_source hdis
      (image_freeDisc_subset_source h.norm_lt.2.2.2 (h.mem_target hc).2 hx) (Or.inl (Or.inr hx')))
    ((hdisc h.norm_lt.2.2.2 (h.mem_target hc).2 1).2 ((upperFn_sign _).2.1 hs1.1))
    ((hdisc h.norm_lt.2.2.2 (h.mem_target hc).2 2).1 ((upperFn_sign _).1.1 hs2.1)) hex₂
  set w : Fin (D.k + 1) → D.Surface := Fin.cons (pt 1) (U (pt 2))
  set σ : Equiv.Perm (Fin (D.k + 1)) := Equiv.swap 0 a.succ
  have hσ : w ∘ σ = Fin.cons (pt 2) (U (pt 1)) := by
    funext m
    induction m using Fin.cases with
    | zero => simp [w, σ, U]
    | succ m =>
      by_cases hm : m = a
      · subst hm
        simp [w, σ, U]
      · simp [w, σ, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero m)
          (fun e => hm (Fin.succ_injective _ e)), U, hm]
  refine ⟨w, Fin.cons_injective_iff.2 ⟨?_, fun i j hij => ?_⟩, fun m => ?_, ?_, ?_, fun m => ?_⟩
  · rintro ⟨m, hm⟩
    by_cases hma : m = a
    · simp only [U, dif_pos hma] at hm
      exact absurd (eq_of_mem_freeRegion hc h hτ (mem_image_of_mem _ (he 2))
        (show freePoint c l (e 2) ∈ freeRegion c τ l 1 from
          (show freePoint c l (e 2) = freePoint c l (e 1) from hm) ▸ mem_image_of_mem _ (he 1)))
        (by decide)
    · simp only [U, dif_neg hma] at hm
      exact hus m hma (hm ▸ hsrc 1)
  · refine ((D.w_mem_lowerComponent_iff j i).1 ?_)
    have h1 := hU1 i
    rw [hij] at h1
    rw [connectedComponentIn_eq (hU1 j), ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn fun h' => D.w_notMem i (Or.inl h')
  · induction m using Fin.cases with
    | zero => simpa [w] using hem 1
    | succ m =>
      by_cases hm : m = a
      · simpa [w, U, hm] using hem 2
      · simpa [w, U, hm] using hum m hm
  · simp only [BP.PairData.iUnion_range_cons]
    exact hlow
  · simp only [BP.PairData.iUnion_range_cons]
    intro p hp
    have := hupp p hp
    rw [← hσ] at this
    exact (σ.existsUnique_congr fun {m} => Iff.rfl).1 this
  · induction m using Fin.cases with
    | zero => exact fun hm => absurd (eq_of_mem_freeRegion hc h hτ hm
        (mem_image_of_mem _ (he 1))) (by decide)
    | succ m =>
      intro hm
      by_cases hma : m = a
      · simp only [w, Fin.cons_succ, U, dif_pos hma] at hm
        exact absurd (eq_of_mem_freeRegion hc h hτ hm (mem_image_of_mem _ (he 2))) (by decide)
      · simp only [w, Fin.cons_succ, U, dif_neg hma] at hm
        exact hus m hma (freeRegion_subset_source hc h hτ 0 hm)

/-! ### The counts -/

/-- At a path where the polygons without flat domains below are counted oddly, so is the class of
a region that avoids the basepoints. -/
theorem odd_ncard_unparametrizedModuli_of_eq {i : Fin 3}
    {x y : (freePairData hc hdis h).addPair.Generator}
    {φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1}
    (hφ : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l i).indicator 1))
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
    (hodd : Odd (⋃ (ψ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) ψ ((freeRegion c τ l i).indicator 1)),
      unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J
        (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1 ψ).ncard) :
    Odd (unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J
      (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1 φ).ncard := by
  refine (congrArg (fun s => Odd (Set.ncard s)) ?_).mp hodd
  ext O
  simp only [mem_iUnion]
  exact ⟨fun ⟨ψ, hψ, hO⟩ => eq_of_isDomain_free hc hdis h hψ hφ (fun _ _ => rfl) ▸ hO,
    fun hO => ⟨φ, hφ, hO⟩⟩

include hτ in
/-- A class with a region as domain has index one. -/
theorem isMaslovIndex_freeRegion (i : Fin 3)
    {x y : (freePairData hc hdis h).addPair.Generator}
    {φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1}
    (hφ : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l i).indicator 1)) :
    IsMaslovIndex (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ 1 := by
  obtain ⟨⟨μ, hμ, -⟩, -, hform⟩ :=
    existsUnique_isMaslovIndex_and_index_formula_proved (freePairData hc hdis h).addPair x y φ
  have e := hform μ _ hμ hφ
  obtain ⟨⟨x₀, a⟩, rfl⟩ := (freeGenerators hc hdis h).surjective x
  obtain ⟨⟨y₀, b⟩, rfl⟩ := (freeGenerators hc hdis h).surjective y
  rw [eulerMeasure_freeRegion hc hdis h hτ i, pointMeasure_freeRegion hc hdis h hτ,
    pointMeasure_freeRegion hc hdis h hτ] at e
  obtain rfl : μ = 1 := by
    have : (μ : ℚ) = 1 := by rw [e]; norm_num
    exact_mod_cast this
  exact hμ

include hτ in
/-- **The lens is counted oddly** for a generic path, whatever the generators.  It holds a basepoint,
so the count is made in the diagram with the same circles and basepoints off the lens. -/
theorem holdsForGenericPath_odd_lens (hadm : D.IsAdmissible)
    (A : AnalyticData (freePairData hc hdis h).addPair) :
    A.HoldsForGenericPath fun J => ∀ (x y : (freePairData hc hdis h).addPair.Generator)
      (φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1),
      IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l 0).indicator 1) →
      Odd (unparametrizedModuli 𝓘(ℝ, Fin (freePairData hc hdis h).addPair.d → ℂ) J
        (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1 φ).ncard := by
  obtain ⟨w, hwi, hwm, hwl, hwu, hw0⟩ := exists_lens_basepoints hc hdis h hτ hadm A
  obtain ⟨K, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  let D₂ : PointedDiagram :=
    { (freePairData hc hdis h).addPair with
      w := w
      w_injective := hwi
      w_notMem := fun m hm => disjoint_left.1 hoff (hwm m) (by rwa [iUnion_union_distrib])
      lower_component := hwl
      upper_component := hwu }
  let A₂ : AnalyticData D₂ :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := A.disjoint_closure
      w_mem := hwm }
  obtain ⟨G, hG, hGd, hP⟩ := NICE.holdsForGenericPath_odd_of_below A₂
  refine ⟨G, hG, hGd, fun J hJ x y φ hφ =>
    odd_ncard_unparametrizedModuli_of_eq hc hdis h hφ ?_⟩
  exact hP J hJ x y φ _ hφ (fun m => indicator_of_notMem (hw0 m) _)
    (isMaslovIndex_freeRegion hc hdis h hτ 0 hφ)
    (fun _ _ _ _ _ hg _ hpos hle => eq_zero_of_le_freeRegion hc hdis h hτ 0 hg hpos hle)
    (Or.inl (isPolygonDomain_freeRegion hc hdis h hτ 0 φ hφ))

include hτ in
/-- **The two bigons are counted oddly** for a generic path, whatever the generators.  They hold no
basepoint. -/
theorem holdsForGenericPath_odd_bigon (A : AnalyticData (freePairData hc hdis h).addPair) :
    A.HoldsForGenericPath fun J => ∀ i ≠ 0, ∀ (x y : (freePairData hc hdis h).addPair.Generator)
      (φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1),
      IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l i).indicator 1) →
      Odd (unparametrizedModuli 𝓘(ℝ, Fin (freePairData hc hdis h).addPair.d → ℂ) J
        (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1 φ).ncard := by
  obtain ⟨G, hG, hGd, hP⟩ := NICE.holdsForGenericPath_odd_of_below A
  refine ⟨G, hG, hGd, fun J hJ i hi x y φ hφ =>
    odd_ncard_unparametrizedModuli_of_eq hc hdis h hφ ?_⟩
  refine hP J hJ x y φ _ hφ (fun m => indicator_of_notMem ?_ _)
    (isMaslovIndex_freeRegion hc hdis h hτ i hφ)
    (fun _ _ _ _ _ hg _ hpos hle => eq_zero_of_le_freeRegion hc hdis h hτ i hg hpos hle)
    (Or.inl (isPolygonDomain_freeRegion hc hdis h hτ i φ hφ))
  intro hm
  induction m using Fin.cases with
  | zero => exact hi (eq_of_mem_freeRegion hc h hτ hm (point_mem_freeRegion hτ))
  | succ m =>
    exact notMem_of_mem_source hdis (freeRegion_subset_source hc h hτ i hm) (Or.inr ⟨m, rfl⟩)

include hτ in
/-- **The three regions are counted oddly** for a generic path, whatever the generators. -/
theorem holdsForGenericPath_odd_freeRegion (hadm : D.IsAdmissible)
    (A : AnalyticData (freePairData hc hdis h).addPair) :
    A.HoldsForGenericPath fun J => ∀ (i : Fin 3)
      (x y : (freePairData hc hdis h).addPair.Generator)
      (φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1),
      IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l i).indicator 1) →
      Odd (unparametrizedModuli 𝓘(ℝ, Fin (freePairData hc hdis h).addPair.d → ℂ) J
        (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1 φ).ncard := by
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ := holdsForGenericPath_odd_lens hc hdis h hτ hadm A
  obtain ⟨G₂, hG₂, hd₂, hP₂⟩ := holdsForGenericPath_odd_bigon hc hdis h hτ A
  have := A.toNearlySymmetricData.baireSpace_nearlySymmetricPaths
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, Dense.inter_of_Gδ hG₁ hG₂ hd₁ hd₂,
    fun J hJ i x y φ hφ => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  exacts [hP₁ J hJ.1 x y φ hφ, hP₂ J hJ.2 i hi x y φ hφ]

end FloerAnalysis.Link

end
