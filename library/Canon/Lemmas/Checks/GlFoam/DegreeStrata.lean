/-
The degree of a foam as a sum over its facets, interval bindings and singular points.
-/
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.Checks.GlFoam.BoundaryPoints

/-!
# The degree of a foam over its strata

Robert and Wagner define the degree of a foam, closed or with boundary, as minus the sum over the
facets of `a (N - a)` times the Euler characteristic, plus the sum over the bindings that are
intervals of `a b + (a + b) (N - a - b)`, minus the sum over the singular points of
`a b + b c + c d + d a + a c + b d` with `d = N - a - b - c`.  This file proves that
`GlFoam.Foam.degree`, which counts weights over the vertices, edges and triangles of a
triangulation, is this number.  Along the boundary the weights cancel: at a vertex of a boundary web
the weight is half the sum of those of the edges of the web that meet there.

## Main statements

* `Checks.FoamDegree.facetEuler`: the Euler characteristic of a facet as a surface with boundary.
* `Checks.FoamDegree.Binding`, `Checks.FoamDegree.IsArc`: the bindings, and those of them that end,
  at singular points or on the boundary.
* `Checks.FoamDegree.degree_eq_sum_contributions`: the formula.
* `Checks.FoamDegree.degree_eq_sum_strata`: the formula for closed foams.
-/

namespace Checks.FoamDegree

open GlFoam Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- A thickness `T` times `N - T`. -/
def topProduct (N T : ℕ) : ℤ := (T : ℤ) * (N - T)

/-- The weight of a binding at which facets of thicknesses `a` and `b` join. -/
def bindingWeight (N a b : ℕ) : ℤ := (a : ℤ) * b + (a + b) * (N - a - b)

/-- The weight of a singular point at which facets of thicknesses `a`, `b` and `c` join. -/
def singularWeight (N a b c : ℕ) : ℤ :=
  (a : ℤ) * b + b * c + c * (N - a - b - c) + (N - a - b - c) * a + a * c + b * (N - a - b - c)

section Weights

variable (N : ℕ)

/-- The weight of a set of triangles is `T (N - T)` for the thickness `T` of a thickest one. -/
theorem topWeight_eq {A : Finset (Fin F.numTriangles)} {t : Fin F.numTriangles} (ht : t ∈ A)
    (hA : ∀ t' ∈ A, F.thickness (F.facet t') ≤ F.thickness (F.facet t)) :
    F.topWeight N A = topProduct N (F.thickness (F.facet t)) := by
  have : (A.sup fun t => F.thickness (F.facet t)) = F.thickness (F.facet t) :=
    le_antisymm (Finset.sup_le hA) (Finset.le_sup (f := fun t => F.thickness (F.facet t)) ht)
  rw [Foam.topWeight, this, topProduct]

/-- No side along the binding of a thick side is thicker than this side. -/
theorem label_le {p y : F.Side} (hp : IsThick F.vertex F.prev p)
    (hy : edge F.vertex y = edge F.vertex p) : label y ≤ label p := by
  by_cases h : y = p
  · rw [h]
  · exact (label_lt hp hy h).le

/-- An edge inside a facet of thickness `a`, or on the boundary of the foam, has the weight
`a (N - a)`. -/
theorem edgeWeight_of_not_isBinding {s : F.Side} (hs : ¬ IsBinding F.vertex s) :
    F.edgeWeight N (edge F.vertex s) = topProduct N (label s) := by
  classical
  rw [Foam.edgeWeight, Finset.sum_eq_zero fun p hp => ?_, add_zero]
  · refine topWeight_eq N (Finset.mem_image.2 ⟨s, by simp, rfl⟩) fun t ht => ?_
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht
    have he := (Finset.mem_filter.1 hs').2
    by_cases hr : Triangulation.IsRegular F.vertex s
    · rw [facet_eq_of_regular hr he]
    · rw [eq_of_isBoundary ((binding_or_boundary hr).resolve_left hs) he]
  · obtain ⟨-, h, hp⟩ := Finset.mem_filter.1 hp
    exact absurd ((isBinding_congr h).1 hp.1) hs

/-- An edge on a binding has the weight `T (N - T)` of its thick facet plus the product of the
thicknesses of the two thin facets. -/
theorem edgeWeight_of_thick {p : F.Side} (hp : IsThick F.vertex F.prev p) :
    F.edgeWeight N (edge F.vertex p) = topProduct N (label p) + F.thinProduct p := by
  classical
  have h : (Finset.univ.filter fun s => edge F.vertex s = edge F.vertex p ∧
      IsThick F.vertex F.prev s) = {p} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => eq_of_thick h.2 hp h.1, by rintro rfl; exact ⟨rfl, hp⟩⟩
  rw [Foam.edgeWeight, h, Finset.sum_singleton, topWeight_eq N (t := p.1)
    (Finset.mem_image.2 ⟨p, by simp, rfl⟩) fun t ht => ?_]
  · rfl
  · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht
    exact label_le hp (Finset.mem_filter.1 hs').2

/-- If the thin facets along a binding have the thicknesses `a` and `b`, their product is `a b`. -/
theorem thinProduct_eq {p : F.Side} {a b : ℕ} (h : HasThins p a b) : F.thinProduct p = a * b := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> unfold Foam.thinProduct <;> unfold label at h h' <;>
    rw [h, h']
  exact mul_comm _ _

/-- The thickness of the thick facet at a binding is the sum `a + b` of those of the thin facets. -/
theorem label_eq_add {p : F.Side} (hp : IsThick F.vertex F.prev p) {a b : ℕ} (h : HasThins p a b) :
    label p = a + b := by
  have h1 : label p = label (F.prev p) + label (F.prev (F.prev p)) := F.flow p hp
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

/-- The points of the triangulation are the vertices at which sides start. -/
theorem mem_points {v : α} : v ∈ points F.vertex ↔ ∃ c : F.Side, tail F.vertex c = v := by
  simp only [points, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

/-- The weight of a vertex, read off a thickest triangle there. -/
theorem vertexWeight_eq {v : α} {c : F.Side} (hc : tail F.vertex c = v)
    (hmax : ∀ d : F.Side, tail F.vertex d = v → label d ≤ label c) :
    F.vertexWeight N v = topProduct N (label c) +
      (∑ s ∈ F.thickAt v, F.thinProduct s) / max 1 (min 2 ((F.thickAt v).card : ℤ)) := by
  classical
  have h' : (Finset.univ.filter fun s => v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s) =
      F.thickAt v := by
    ext s; simp [mem_thickAt]
  rw [Foam.vertexWeight, h', topWeight_eq N (t := c.1) (by simpa using ⟨c.2, hc⟩) fun t ht => ?_]
  · rfl
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 ht).2
    exact hmax (t, k) hk

variable (F) in
/-- The vertex lies inside a facet: all edges there are regular. -/
def IsPlain (v : α) : Prop :=
  ∀ s : F.Side, v ∈ edge F.vertex s → Triangulation.IsRegular F.vertex s

/-- Inside a facet there are no thick sides. -/
theorem thickAt_of_isPlain {v : α} (h : IsPlain F v) : F.thickAt v = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hp =>
    not_isRegular_of_isBinding (mem_thickAt.1 hp).2.1 (h _ (mem_thickAt.1 hp).1)

/-- An inner point without thick sides lies inside a facet. -/
theorem isPlain_of_thickAt {v : α} (hv : IsInner F v) (h : F.thickAt v = ∅) : IsPlain F v :=
  fun s hs => by_contra fun hr => by
    obtain ⟨p, hp, -⟩ := exists_thick_along (hv.isBinding hs hr) hs
    exact absurd (h ▸ hp) (Finset.notMem_empty p)

/-- A vertex inside a facet of thickness `a` has the weight `a (N - a)`. -/
theorem vertexWeight_of_isPlain {c : F.Side} (h : IsPlain F (tail F.vertex c)) :
    F.vertexWeight N (tail F.vertex c) = topProduct N (label c) := by
  rw [vertexWeight_eq N rfl fun d hd => (congrArg F.thickness (facet_eq_of_surfacePoint
    (surfacePoint_eq_of_regular h hd rfl))).le, thickAt_of_isPlain h, Finset.sum_empty,
    Int.zero_ediv, add_zero]

/-- The weight of an inner point on a binding. -/
theorem vertexWeight_of_thick {v : α} (hv : IsInner F v) {p : F.Side} (hp : p ∈ F.thickAt v)
    (hmax : ∀ q ∈ F.thickAt v, label q ≤ label p) :
    F.vertexWeight N v = topProduct N (label p) +
      (∑ s ∈ F.thickAt v, F.thinProduct s) / max 1 (min 2 ((F.thickAt v).card : ℤ)) := by
  obtain ⟨hpv, hpT⟩ := mem_thickAt.1 hp
  obtain ⟨k, hk⟩ := mem_starTriangles.1 (mem_starTriangles_of_mem_edge hpv)
  refine vertexWeight_eq N (c := (p.1, k)) hk fun d hd => ?_
  obtain ⟨x, hx, hxd⟩ := exists_start_of_corner (not_isRegular_of_isBinding hpT.1) hpv hd
  have hxv : v ∈ edge F.vertex x :=
    ((tail_eq_of_surfacePoint hxd).trans hd) ▸ Sym2.mem_mk_left _ _
  obtain ⟨q, hq, e⟩ := exists_thick_along (hv.isBinding hxv hx) hxv
  exact (congrArg F.thickness (facet_eq_of_surfacePoint hxd).symm).le.trans
    ((label_le (mem_thickAt.1 hq).2 e).trans (hmax q hq))

/-- A vertex through which one binding passes has the weight of an edge of this binding. -/
theorem vertexWeight_of_through {p : F.Side} (hp : IsThick F.vertex F.prev p)
    (h : (F.thickAt (tail F.vertex p)).card = 2) :
    F.vertexWeight N (tail F.vertex p) = topProduct N (label p) + F.thinProduct p := by
  have hv := isInner_of_two_le h.ge
  obtain ⟨p', q, hp', hq, hset, hne, hl, a, b, ha, hb⟩ := exists_through hv h
  have hpm : p ∈ F.thickAt (tail F.vertex p) := mem_thickAt.2 ⟨Sym2.mem_mk_left _ _, hp⟩
  obtain rfl : p = p' := by
    rw [hset] at hpm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
    exact hpm.resolve_right fun e => tail_ne_head p (by rw [e] at hq ⊢; exact hq.symm)
  rw [vertexWeight_of_thick N hv hpm fun r hr => ?_, h, hset, Finset.sum_pair hne,
    thinProduct_eq ha, thinProduct_eq hb]
  · norm_num
    omega
  · rw [hset] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact le_rfl
    · exact hl.ge

/-- The weight of a singular point with the labels `a`, `b` and `c`. -/
theorem vertexWeight_of_labels {v : α} (h : (F.thickAt v).card = 4) {a b c : ℕ}
    (habc : HasLabels F v a b c) : F.vertexWeight N v = singularWeight N a b c := by
  obtain ⟨s₁, s₂, s₃, s₄, hset, h1, h2, h3, h4⟩ := habc
  have mem : ∀ s, s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄ → IsThick F.vertex F.prev s := fun s hs =>
    (mem_thickAt.1 (show s ∈ F.thickAt v by rw [hset]; simpa using hs)).2
  have l1 := label_eq_add (mem s₁ (by simp)) h1
  have l2 := label_eq_add (mem s₂ (by simp)) h2
  have l3 := label_eq_add (mem s₃ (by simp)) h3
  have l4 := label_eq_add (mem s₄ (by simp)) h4
  have hsum : ∑ s ∈ F.thickAt v, F.thinProduct s =
      2 * ((a : ℤ) * b + b * c + a * c) := by
    rw [hset] at h
    have n1 : s₁ ∉ ({s₂, s₃, s₄} : Finset F.Side) := fun hm => by
      rw [Finset.insert_eq_of_mem hm] at h
      have := Finset.card_le_three (a := s₂) (b := s₃) (c := s₄)
      omega
    rw [Finset.card_insert_of_notMem n1] at h
    have n2 : s₂ ∉ ({s₃, s₄} : Finset F.Side) := fun hm => by
      rw [Finset.insert_eq_of_mem hm] at h
      have := Finset.card_le_two (a := s₃) (b := s₄)
      omega
    rw [Finset.card_insert_of_notMem n2] at h
    have n3 : s₃ ≠ s₄ := fun hm => by
      rw [hm, Finset.pair_eq_singleton, Finset.card_singleton] at h
      omega
    rw [hset, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair n3, thinProduct_eq h1,
      thinProduct_eq h2, thinProduct_eq h3, thinProduct_eq h4]
    push_cast
    ring
  rw [vertexWeight_of_thick N (isInner_of_two_le (by omega)) (p := s₂) (by rw [hset]; simp)
    fun r hr => ?_, hsum, h, l2]
  · rw [show max 1 (min 2 ((4 : ℕ) : ℤ)) = 2 by norm_num, Int.mul_ediv_cancel_left _ two_ne_zero,
      topProduct, singularWeight]
    push_cast
    ring
  · rw [hset] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega

/-- **At a point of the boundary the weight is half the sum of those of the boundary edges
there.** -/
theorem sum_rimAt {v : α} (hv : ¬ IsInner F v) :
    ∑ s ∈ rimAt F v, topProduct N (label s) = 2 * F.vertexWeight N v := by
  rcases (F.thickAt v).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · obtain ⟨x, y, hset, hne, hl, hall⟩ := exists_rimAt_eq_pair hv h
    have hx := (mem_rimAt.1 (show x ∈ rimAt F v by rw [hset]; simp)).1
    obtain ⟨k, hk⟩ := mem_starTriangles.1 (mem_starTriangles_of_mem_edge hx)
    rw [vertexWeight_eq N (c := (x.1, k)) hk fun d hd => (hall d hd).le, h, hset,
      Finset.sum_pair hne, ← hl, Finset.sum_empty, Int.zero_ediv, add_zero, two_mul]
    rfl
  · have hset : F.thickAt v = {p} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
      Finset.card_le_one.1 (card_thickAt_le_one hv) q hq p hp⟩
    obtain ⟨m, hinj, hrim, hl, hmax⟩ := exists_rimAt_eq hv hset
    obtain ⟨hpv, hpT⟩ := mem_thickAt.1 hp
    obtain ⟨k, hk⟩ := mem_starTriangles.1 (mem_starTriangles_of_mem_edge hpv)
    obtain ⟨n1, n2, n3, hs⟩ := sidesAlong_of_binding hpT.1
    have hflow : label p = label (F.prev p) + label (F.prev (F.prev p)) := F.flow p hpT
    have hthin : F.thinProduct p = (label (F.prev p) : ℤ) * label (F.prev (F.prev p)) := rfl
    rw [vertexWeight_eq N (c := (p.1, k)) hk hmax, hset, hrim, Finset.sum_image hinj,
      Finset.sum_congr rfl fun b hb => by rw [hl b hb], hs,
      Finset.sum_insert (by simp [n1.symm, n2.symm]), Finset.sum_pair n3.symm,
      Finset.sum_singleton, Finset.card_singleton, hthin,
      show label ((p.1, k) : F.Side) = label p from rfl, hflow, topProduct, topProduct, topProduct]
    norm_num
    ring

end Weights

section Counting

variable {ι κ β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- Two maps with the same fibres on a finite set have equally many values there. -/
theorem card_image_eq_of_iff {R : Finset ι} {g : ι → β} {h : ι → γ}
    (hR : ∀ i ∈ R, ∀ j ∈ R, g i = g j ↔ h i = h j) : (R.image g).card = (R.image h).card := by
  have h1 : ((R.image fun i => (g i, h i)).image Prod.fst).card =
      (R.image fun i => (g i, h i)).card := Finset.card_image_of_injOn fun x hx y hy e => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact Prod.ext e ((hR i hi j hj).1 e)
  have h2 : ((R.image fun i => (g i, h i)).image Prod.snd).card =
      (R.image fun i => (g i, h i)).card := Finset.card_image_of_injOn fun x hx y hy e => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact Prod.ext ((hR i hi j hj).2 e) e
  rw [Finset.image_image] at h1 h2
  exact h1.trans h2.symm

/-- Values of a map that is injective on `B` and has the fibres of `h` on `R`. -/
theorem card_image_eq_add {C B R : Finset ι} {g : ι → β} {h : ι → γ}
    (hB : ∀ i ∈ B, ∀ j ∈ B, g i = g j → i = j) (hR : ∀ i ∈ R, ∀ j ∈ R, g i = g j ↔ h i = h j)
    (hBR : ∀ i ∈ B, ∀ j ∈ R, g i ≠ g j) (hBC : B ⊆ C) (hRC : R ⊆ C)
    (hC : ∀ i ∈ C, (∃ j ∈ B, g j = g i) ∨ i ∈ R) :
    (C.image g).card = B.card + (R.image h).card := by
  have e : C.image g = B.image g ∪ R.image g := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hC i hi).imp id fun h => ⟨i, h, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, hBC hi, rfl⟩
      · exact ⟨i, hRC hi, rfl⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injOn fun i hi j hj => hB i hi j hj,
    card_image_eq_of_iff hR]
  refine Finset.disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hy'
  exact hBR i hi j hj e.symm

/-- Numbers of values, weighted by classes on which they are constant. -/
theorem sum_mul_card_image [Fintype ι] [Fintype κ] [DecidableEq κ] (φ : ι → κ) (P : ι → Prop)
    [DecidablePred P] (h : ι → β) (w : κ → ℤ) (W : β → ℤ) (hW : ∀ i, P i → W (h i) = w (φ i))
    (hφ : ∀ i j, P i → P j → h i = h j → φ i = φ j) :
    ∑ k, w k * (((Finset.univ.filter fun i => φ i = k ∧ P i).image h).card : ℤ) =
      ∑ y ∈ (Finset.univ.filter P).image h, W y := by
  have e : (Finset.univ.filter P).image h =
      Finset.univ.biUnion fun k => (Finset.univ.filter fun i => φ i = k ∧ P i).image h := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi, hy⟩ => ⟨φ i, i, ⟨rfl, hi⟩, hy⟩, fun ⟨_, i, hi, hy⟩ => ⟨i, hi.2, hy⟩⟩
  rw [e, Finset.sum_biUnion fun k _ l _ hkl => Finset.disjoint_left.2 fun y hy hy' => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun y hy => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨-, hk, hi'⟩ := Finset.mem_filter.1 hi
    exact (hW i hi').trans (by rw [hk])
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hy'
    obtain ⟨-, hk, hi'⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hl, hj'⟩ := Finset.mem_filter.1 hj
    exact hkl (hk.symm.trans ((hφ i j hi' hj' e.symm).trans hl))

end Counting

section Facets

open scoped Classical in
/-- The Euler characteristic of a facet as a surface with boundary, glued from its triangles across
the regular edges. -/
noncomputable def facetEuler (F : Foam α) (f : Facet F.vertex) : ℤ :=
  eulerChar (fun t k => surfacePoint (F := F) (t, k)) (Finset.univ.filter fun t => F.facet t = f)

/-- Two sides are one edge of a facet if they are one side or lie along one regular edge. -/
theorem edge_surfacePoint_eq_iff {s s' : F.Side} :
    s(surfacePoint s, surfacePoint (after s)) = s(surfacePoint s', surfacePoint (after s')) ↔
      s = s' ∨ (Triangulation.IsRegular F.vertex s ∧ edge F.vertex s' = edge F.vertex s) := by
  have next : ∀ {s s' : F.Side}, Triangulation.IsRegular F.vertex s' →
      tail F.vertex s' = head F.vertex s → head F.vertex s' = tail F.vertex s →
        surfacePoint (after s) = surfacePoint s' := fun h h1 h2 =>
    Quot.sound ⟨h1.symm, by rw [before_after, h2], h⟩
  constructor
  · intro h
    have he : edge F.vertex s' = edge F.vertex s :=
      (congrArg (Sym2.map (Quot.lift (fun c : F.Side => tail F.vertex c) fun _ _ h => h.1)) h).symm
    by_cases hs : Triangulation.IsRegular F.vertex s
    · exact Or.inr ⟨hs, he⟩
    · have hs' : ¬ Triangulation.IsRegular F.vertex s' := fun h => hs ((isRegular_congr he).1 h)
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (eq_of_surfacePoint h1 hs hs')
      · exact absurd he.symm (Across.edge_ne
          ⟨hs, hs', rfl, (tail_eq_of_surfacePoint h1).symm, h1⟩)
  · rintro (rfl | ⟨hs, he⟩)
    · rfl
    · by_cases hne : s = s'
      · rw [hne]
      · have h1 := F.regular_opposite s s' hne he hs
        have h2 := F.regular_opposite s' s (Ne.symm hne) he.symm ((isRegular_congr he).2 hs)
        exact Sym2.eq_iff.2 (Or.inr ⟨(next hs h2 h1.symm).symm,
          next ((isRegular_congr he).2 hs) h1 h2.symm⟩)

open scoped Classical in
/-- **The Euler characteristic of a facet** is that of its interior: the boundary counts as `0`. -/
theorem facetEuler_eq (f : Facet F.vertex) : facetEuler F f =
    ((Finset.univ.filter fun c : F.Side => F.facet c.1 = f ∧
      IsPlain F (tail F.vertex c)).image fun c => tail F.vertex c).card -
    ((Finset.univ.filter fun s : F.Side => F.facet s.1 = f ∧
      Triangulation.IsRegular F.vertex s).image fun s => edge F.vertex s).card +
    (Finset.univ.filter fun t => F.facet t = f).card := by
  have mem : ∀ s : F.Side, s ∈ (Finset.univ.filter fun t => F.facet t = f) ×ˢ Finset.univ ↔
      F.facet s.1 = f := fun s => by simp
  have hv := card_image_eq_add (C := (Finset.univ.filter fun t => F.facet t = f) ×ˢ Finset.univ)
    (B := Finset.univ.filter fun x => F.facet x.1 = f ∧ ¬ Triangulation.IsRegular F.vertex x)
    (R := Finset.univ.filter fun c : F.Side => F.facet c.1 = f ∧ IsPlain F (tail F.vertex c))
    (g := surfacePoint) (h := fun c => tail F.vertex c)
    (fun x hx y hy h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact eq_of_surfacePoint h hx.2 hy.2)
    (fun c hc d hd => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hd
      exact ⟨tail_eq_of_surfacePoint, fun h => surfacePoint_eq_of_regular hd.2 h rfl⟩)
    (fun x hx c hc h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hc
      exact hx.2 (hc.2 x (tail_eq_of_surfacePoint h ▸ Sym2.mem_mk_left _ _)))
    (fun x hx => (mem x).2 (Finset.mem_filter.1 hx).2.1)
    (fun x hx => (mem x).2 (Finset.mem_filter.1 hx).2.1)
    (fun c hc => by
      have hf := (mem c).1 hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : IsPlain F (tail F.vertex c)
      · exact Or.inr ⟨hf, h⟩
      · simp only [IsPlain, not_forall] at h
        obtain ⟨p, hpv, hp⟩ := h
        obtain ⟨x, hx, hxc⟩ := exists_start_of_corner hp hpv rfl
        exact Or.inl ⟨x, ⟨(facet_eq_of_surfacePoint hxc).trans hf, hx⟩, hxc⟩)
  have he := card_image_eq_add (C := (Finset.univ.filter fun t => F.facet t = f) ×ˢ Finset.univ)
    (B := Finset.univ.filter fun x => F.facet x.1 = f ∧ ¬ Triangulation.IsRegular F.vertex x)
    (R := Finset.univ.filter fun c : F.Side => F.facet c.1 = f ∧ Triangulation.IsRegular F.vertex c)
    (g := fun s => s(surfacePoint s, surfacePoint (after s))) (h := fun c => edge F.vertex c)
    (fun x hx y hy h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact (edge_surfacePoint_eq_iff.1 h).resolve_right fun h => hx.2 h.1)
    (fun x hx y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [edge_surfacePoint_eq_iff]
      exact ⟨fun h => h.elim (fun e => e ▸ rfl) fun h => h.2.symm, fun h => Or.inr ⟨hx.2, h.symm⟩⟩)
    (fun x hx y hy h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases edge_surfacePoint_eq_iff.1 h with e | e
      · exact hx.2 (e ▸ hy.2)
      · exact hx.2 e.1)
    (fun x hx => (mem x).2 (Finset.mem_filter.1 hx).2.1)
    (fun x hx => (mem x).2 (Finset.mem_filter.1 hx).2.1)
    (fun s hs => by
      have hf := (mem s).1 hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : Triangulation.IsRegular F.vertex s
      · exact Or.inr ⟨hf, h⟩
      · exact Or.inl ⟨s, ⟨hf, h⟩, rfl⟩)
  have key : facetEuler F f =
    ((((Finset.univ.filter fun t => F.facet t = f) ×ˢ Finset.univ).image surfacePoint).card : ℤ) -
    (((Finset.univ.filter fun t => F.facet t = f) ×ˢ Finset.univ).image
      fun s => s(surfacePoint s, surfacePoint (after s))).card +
    (Finset.univ.filter fun t => F.facet t = f).card := rfl
  rw [key, hv, he]
  push_cast
  ring

end Facets

section Bindings

variable (F) in
/-- The vertex is a singular point of the foam: four bindings end there. -/
def IsSingular (v : α) : Prop := (F.thickAt v).card = 4

variable (F) in
/-- The thick sides of the bindings. -/
abbrev ThickSide : Type := {s : F.Side // IsThick F.vertex F.prev s}

/-- The thick side `s'` continues the thick side `s` in its binding: it starts where `s` ends, and
this is not a singular point. -/
def NextThick (s s' : ThickSide F) : Prop :=
  head F.vertex s.1 = tail F.vertex s'.1 ∧ ¬ IsSingular F (tail F.vertex s'.1)

variable (F) in
/-- The bindings of a foam, made up of edges that are joined away from the singular points. -/
def Binding : Type := Quot (NextThick (F := F))

/-- The binding of a thick side. -/
def bindingOf (s : ThickSide F) : Binding F := Quot.mk _ s

variable (F) in
/-- Bindings end at the vertex: it is a singular point or lies on the boundary. -/
def IsEnd (v : α) : Prop := IsSingular F v ∨ ¬ IsInner F v

/-- The binding is an interval: it has an end, at a singular point or on the boundary.  The others
are circles. -/
def IsArc (b : Binding F) : Prop :=
  ∃ s, bindingOf s = b ∧ (IsEnd F (tail F.vertex s.1) ∨ IsEnd F (head F.vertex s.1))

/-- The binding has an end at a singular point. -/
def IsInterval (b : Binding F) : Prop :=
  ∃ s, bindingOf s = b ∧ (IsSingular F (tail F.vertex s.1) ∨ IsSingular F (head F.vertex s.1))

/-- Where a binding passes through a vertex there are two thick sides. -/
theorem card_thickAt_eq_two {v : α} {s : F.Side} (hs : s ∈ F.thickAt v) (hv : ¬ IsEnd F v) :
    (F.thickAt v).card = 2 := by
  have h0 := Finset.card_pos.2 ⟨s, hs⟩
  simp only [IsEnd, not_or, not_not] at hv
  rcases card_thickAt_of_isInner hv.2 with h | h | h
  · omega
  · exact h
  · exact absurd h hv.1

/-- One thick side continues another where a binding passes through a vertex. -/
theorem nextThick_iff {s s' : ThickSide F} : NextThick s s' ↔
    head F.vertex s.1 = tail F.vertex s'.1 ∧ ¬ IsEnd F (tail F.vertex s'.1) := by
  refine ⟨fun h => ⟨h.1, fun hv => hv.elim h.2 fun hv => ?_⟩,
    fun h => ⟨h.1, fun hv => h.2 (.inl hv)⟩⟩
  have e := Finset.card_le_one.1 (card_thickAt_le_one hv) s.1
    (mem_thickAt.2 ⟨h.1 ▸ Sym2.mem_mk_right _ _, s.2⟩) s'.1 (mem_thickAt.2
      ⟨Sym2.mem_mk_left _ _, s'.2⟩)
  exact tail_ne_head s.1 (by rw [h.1, e])

/-- Where a binding passes through a vertex one thick side starts and one ends, and both join the
same two thin facets. -/
theorem exists_thick_through {v : α} {s : F.Side} (hs : s ∈ F.thickAt v) (hv : ¬ IsEnd F v) :
    ∃ p q : ThickSide F,
      (∀ r : ThickSide F, tail F.vertex r.1 = v ↔ r = p) ∧
      (∀ r : ThickSide F, head F.vertex r.1 = v ↔ r = q) ∧
      ∀ a b, HasThins p.1 a b ↔ HasThins q.1 a b := by
  have h2 := card_thickAt_eq_two hs hv
  obtain ⟨p, q, hp, hq, hset, -, -, a, b, ha, hb⟩ := exists_through (isInner_of_two_le h2.ge) h2
  have mem : ∀ r ∈ F.thickAt v, r = p ∨ r = q := fun r hr => by
    rw [hset] at hr
    simpa using hr
  have hpT := (mem_thickAt.1 (show p ∈ F.thickAt v by rw [hset]; simp)).2
  have hqT := (mem_thickAt.1 (show q ∈ F.thickAt v by rw [hset]; simp)).2
  refine ⟨⟨p, hpT⟩, ⟨q, hqT⟩, fun r => ⟨fun h => ?_, fun h => h ▸ hp⟩,
    fun r => ⟨fun h => ?_, fun h => h ▸ hq⟩, fun c d => ?_⟩
  · refine Subtype.ext ((mem r.1 (mem_thickAt.2 ⟨h ▸ Sym2.mem_mk_left _ _, r.2⟩)).resolve_right
      fun e => tail_ne_head r.1 (h.trans (e ▸ hq.symm)))
  · refine Subtype.ext ((mem r.1 (mem_thickAt.2 ⟨h ▸ Sym2.mem_mk_right _ _, r.2⟩)).resolve_left
      fun e => tail_ne_head r.1 ((e ▸ hp).trans h.symm))
  · change HasThins p c d ↔ HasThins q c d
    unfold HasThins at *
    omega

/-- A thick side lies at the vertex where it starts. -/
theorem mem_thickAt_tail (s : ThickSide F) : s.1 ∈ F.thickAt (tail F.vertex s.1) :=
  mem_thickAt.2 ⟨Sym2.mem_mk_left _ _, s.2⟩

/-- A thick side lies at the vertex where it ends. -/
theorem mem_thickAt_head (s : ThickSide F) : s.1 ∈ F.thickAt (head F.vertex s.1) :=
  mem_thickAt.2 ⟨Sym2.mem_mk_right _ _, s.2⟩

/-- Along a binding the thin facets keep their thicknesses. -/
theorem hasThins_iff_of_bindingOf {s s' : ThickSide F} (h : bindingOf s = bindingOf s') (a b : ℕ) :
    HasThins s.1 a b ↔ HasThins s'.1 a b := by
  refine Iff.of_eq (congrArg (Quot.lift (fun s : ThickSide F => HasThins s.1 a b)
    fun s s' h => propext ?_) h)
  obtain ⟨h1, h2⟩ := nextThick_iff.1 h
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_thick_through (mem_thickAt_tail s') h2
  rw [(hp s').1 rfl, (hq s).1 h1]
  exact (hpq a b).symm

variable (F) in
/-- **The labels of the thin facets at the bindings.** -/
theorem exists_thinLabels : ∃ a b : Binding F → ℕ,
    ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s)) := by
  choose f hf using fun b : Binding F => Quot.exists_rep b
  exact ⟨fun b => label (F.prev (f b).1), fun b => label (F.prev (F.prev (f b).1)), fun s =>
    (hasThins_iff_of_bindingOf (hf (bindingOf s)) _ _).1 (Or.inl ⟨rfl, rfl⟩)⟩

variable (F) in
/-- **The labels of the facets at the singular points.** -/
theorem exists_pointLabels : ∃ a b c : α → ℕ,
    ∀ v, IsSingular F v → HasLabels F v (a v) (b v) (c v) := by
  classical
  have key : ∀ v, ∃ l : ℕ × ℕ × ℕ, IsSingular F v → HasLabels F v l.1 l.2.1 l.2.2 := fun v => by
    by_cases h : IsSingular F v
    · obtain ⟨a, b, c, h'⟩ := exists_hasLabels (isInner_of_two_le (by rw [h]; norm_num)) h
      exact ⟨(a, b, c), fun _ => h'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose l hl using key
  exact ⟨fun v => (l v).1, fun v => (l v).2.1, fun v => (l v).2.2, hl⟩

/-- An interval has exactly one thick side that starts at one of its ends. -/
theorem existsUnique_first {b : Binding F} (hb : IsArc b) :
    ∃! s, bindingOf s = b ∧ IsEnd F (tail F.vertex s.1) := by
  let R : α → Prop := fun v => ¬ IsEnd F v
  let st : ThickSide F → α := fun x => tail F.vertex x.1
  let en : ThickSide F → α := fun x => head F.vertex x.1
  have hnext : NextThick (F := F) = Follows st en R := by
    funext x y
    exact propext nextThick_iff
  have eqv : ∀ {x y : ThickSide F},
      bindingOf x = bindingOf y ↔ Relation.EqvGen (Follows st en R) x y := fun {x y} => by
    rw [← hnext]
    exact ⟨fun h => Quot.eqvGen_exact h, fun h => Quot.eqvGen_sound h⟩
  have head_inj : ∀ x y, en x = en y → R (en x) → x = y := fun x y h hR => by
    obtain ⟨-, q, -, hq, -⟩ := exists_thick_through (mem_thickAt_head x) hR
    exact ((hq x).1 rfl).trans ((hq y).1 h.symm).symm
  have tail_inj : ∀ x y, st x = st y → R (st x) → x = y := fun x y h hR => by
    obtain ⟨p, -, hp, -⟩ := exists_thick_through (mem_thickAt_tail x) hR
    exact ((hp x).1 rfl).trans ((hp y).1 h.symm).symm
  have exists_head : ∀ x, R (st x) → ∃ y, en y = st x := fun x hR => by
    obtain ⟨-, q, -, hq, -⟩ := exists_thick_through (mem_thickAt_tail x) hR
    exact ⟨q, (hq q).2 rfl⟩
  have first : ∃ s, bindingOf s = b ∧ IsEnd F (tail F.vertex s.1) := by
    obtain ⟨s, rfl, h | h⟩ := hb
    · exact ⟨s, rfl, h⟩
    · obtain ⟨y, hy, hy'⟩ := exists_free tail_inj exists_head (x := s) (not_not.2 h)
      exact ⟨y, (eqv.2 (eqvGen_follows_swap hy)).symm, not_not.1 hy'⟩
  obtain ⟨s, rfl, hs⟩ := first
  exact ⟨s, ⟨rfl, hs⟩, fun y hy => eq_of_free head_inj (eqv.1 hy.1) (not_not.2 hy.2) (not_not.2 hs)⟩

end Bindings

section Sum

variable (N : ℕ)

open scoped Classical in
/-- The sum over the facets is the part of the degree inside them. -/
theorem sum_facetEuler :
    ∑ᶠ f, topProduct N (F.thickness f) * facetEuler F f =
      ∑ v ∈ (points F.vertex).filter (IsPlain F), F.vertexWeight N v -
        ∑ e ∈ (Finset.univ.filter fun s => Triangulation.IsRegular F.vertex s).image
          (edge F.vertex), F.edgeWeight N e + ∑ t, F.topWeight N {t} := by
  have := Fintype.ofFinite (Facet F.vertex)
  have hv := sum_mul_card_image (fun c : F.Side => F.facet c.1)
    (fun c => IsPlain F (tail F.vertex c)) (fun c => tail F.vertex c)
    (fun f => topProduct N (F.thickness f)) (F.vertexWeight N)
    (fun c hc => vertexWeight_of_isPlain N hc) fun c d hc hd h => facet_eq_of_surfacePoint
      (surfacePoint_eq_of_regular hd h rfl)
  have he := sum_mul_card_image (fun s : F.Side => F.facet s.1)
    (fun s => Triangulation.IsRegular F.vertex s) (edge F.vertex)
    (fun f => topProduct N (F.thickness f)) (F.edgeWeight N)
    (fun s hs => edgeWeight_of_not_isBinding N fun hb => not_isRegular_of_isBinding hb hs)
    fun s s' hs _ h => (facet_eq_of_regular hs h.symm).symm
  have ht : ∑ f, topProduct N (F.thickness f) *
      ((Finset.univ.filter fun t => F.facet t = f).card : ℤ) = ∑ t, F.topWeight N {t} := by
    rw [← Finset.sum_fiberwise Finset.univ F.facet]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [topWeight_eq N (Finset.mem_singleton_self t) fun t' ht' => by
      rw [Finset.mem_singleton.1 ht'], (Finset.mem_filter.1 ht).2]
  have hp : (points F.vertex).filter (IsPlain F) = (Finset.univ.filter
      fun c : F.Side => IsPlain F (tail F.vertex c)).image fun c => tail F.vertex c := by
    ext v
    simp only [Finset.mem_filter, mem_points, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨c, hc⟩, h⟩ => ⟨c, hc ▸ h, hc⟩, fun ⟨c, h, hc⟩ => ⟨⟨c, hc⟩, hc ▸ h⟩⟩
  rw [finsum_eq_sum_of_fintype, hp, ← hv, ← he, ← ht, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by rw [facetEuler_eq]; ring

open scoped Classical in
/-- The vertices inside the bindings take away the thick sides that start there. -/
theorem sum_through :
    ∑ v ∈ (points F.vertex).filter (fun v => F.thickAt v ≠ ∅ ∧ ¬ IsEnd F v), F.vertexWeight N v =
    ∑ s ∈ Finset.univ.filter fun s => IsThick F.vertex F.prev s ∧ ¬ IsEnd F (tail F.vertex s),
      F.edgeWeight N (edge F.vertex s) := by
  symm
  refine Finset.sum_bij (fun s _ => tail F.vertex s) (fun s hs => ?_) (fun s hs s' hs' h => ?_)
    (fun v hv => ?_) fun s hs => ?_
  · obtain ⟨-, hs, hs'⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨mem_points.2 ⟨s, rfl⟩, Finset.ne_empty_of_mem
      (mem_thickAt_tail ⟨s, hs⟩), hs'⟩
  · obtain ⟨-, hs, hv⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, hs', -⟩ := Finset.mem_filter.1 hs'
    obtain ⟨p, -, hp, -⟩ := exists_thick_through (mem_thickAt_tail ⟨s, hs⟩) hv
    exact congrArg Subtype.val (((hp ⟨s, hs⟩).1 rfl).trans ((hp ⟨s', hs'⟩).1 h.symm).symm)
  · obtain ⟨-, hv, hv'⟩ := Finset.mem_filter.1 hv
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hv
    obtain ⟨p, -, hp, -⟩ := exists_thick_through hs hv'
    have hpv := (hp p).2 rfl
    exact ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2, hpv ▸ hv'⟩, hpv⟩
  · obtain ⟨-, hs, hv⟩ := Finset.mem_filter.1 hs
    rw [vertexWeight_of_through N hs (card_thickAt_eq_two (mem_thickAt_tail ⟨s, hs⟩) hv),
      edgeWeight_of_thick N hs]

open scoped Classical in
/-- The thick sides that start at the ends of bindings count the intervals. -/
theorem sum_first {a b : Binding F → ℕ}
    (hab : ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s))) :
    ∑ s ∈ Finset.univ.filter fun s => IsThick F.vertex F.prev s ∧ IsEnd F (tail F.vertex s),
      F.edgeWeight N (edge F.vertex s) =
    ∑ᶠ i : {i : Binding F // IsArc i}, bindingWeight N (a i) (b i) := by
  have : Finite (Binding F) := inferInstanceAs (Finite (Quot _))
  have := Fintype.ofFinite {i : Binding F // IsArc i}
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun s hs => ⟨bindingOf ⟨s, (Finset.mem_filter.1 hs).2.1⟩, _, rfl,
    Or.inl (Finset.mem_filter.1 hs).2.2⟩) (fun _ _ => Finset.mem_univ _) (fun s hs s' hs' h => ?_)
    (fun i _ => ?_) fun s hs => ?_
  · obtain ⟨-, hs, hv⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, hs', hv'⟩ := Finset.mem_filter.1 hs'
    exact congrArg Subtype.val ((existsUnique_first (b := bindingOf ⟨s, hs⟩)
      ⟨_, rfl, Or.inl hv⟩).unique (y₁ := ⟨s, hs⟩) (y₂ := ⟨s', hs'⟩) ⟨rfl, hv⟩
        ⟨(congrArg Subtype.val h).symm, hv'⟩)
  · obtain ⟨s, ⟨hs, hv⟩, -⟩ := existsUnique_first i.2
    exact ⟨s.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2, hv⟩, Subtype.ext hs⟩
  · have h := hab ⟨s, (Finset.mem_filter.1 hs).2.1⟩
    have hs := (Finset.mem_filter.1 hs).2.1
    rw [edgeWeight_of_thick N hs, thinProduct_eq h, label_eq_add hs h, topProduct, bindingWeight]
    push_cast
    ring

open scoped Classical in
/-- **Along the boundary the vertices take away the edges.** -/
theorem sum_rim :
    ∑ v ∈ (points F.vertex).filter (fun v => ¬ IsInner F v), F.vertexWeight N v =
    ∑ s ∈ Finset.univ.filter fun s => IsBoundary F.vertex s,
      F.edgeWeight N (edge F.vertex s) := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  have h1 : ∑ v ∈ (points F.vertex).filter (fun v => ¬ IsInner F v),
      2 * F.vertexWeight N v = ∑ v ∈ points F.vertex, ∑ s ∈ rimAt F v, topProduct N (label s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : IsInner F v
    · rw [if_neg (not_not.2 hv), Finset.sum_eq_zero fun s hs =>
        absurd (mem_rimAt.1 hs).2 (hv s (mem_rimAt.1 hs).1)]
    · rw [if_pos hv, sum_rimAt N hv]
  rw [Finset.mul_sum, h1, Finset.mul_sum, Finset.sum_filter]
  simp only [rimAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · have h2 : (points F.vertex).filter (fun v => v ∈ edge F.vertex s) =
        {tail F.vertex s, head F.vertex s} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, edge, Sym2.mem_iff]
      refine and_iff_right_of_imp fun h => mem_points_of_mem_edge (s := s) ?_
      exact Sym2.mem_iff.2 h
    simp only [hs, and_true]
    rw [← Finset.sum_filter, h2, Finset.sum_pair (tail_ne_head s),
      edgeWeight_of_not_isBinding N fun hb => by unfold IsBinding IsBoundary at *; omega, two_mul]
  · simp [hs]

open scoped Classical in
/-- **The degree of a foam**, closed or with boundary, is minus the sum over the facets of
`a (N - a)` times the Euler characteristic, plus the sum of the weights of the interval bindings,
minus the sum of those of the singular points. -/
theorem degree_eq_sum_contributions {a b : Binding F → ℕ}
    (hab : ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s))) {x y z : α → ℕ}
    (hxyz : ∀ v, IsSingular F v → HasLabels F v (x v) (y v) (z v)) :
    F.degree N = -(∑ᶠ f, topProduct N (F.thickness f) * facetEuler F f) +
      ∑ᶠ i : {i : Binding F // IsArc i}, bindingWeight N (a i) (b i) -
        ∑ v ∈ (points F.vertex).filter (IsSingular F), singularWeight N (x v) (y v) (z v) := by
  -- the edges are regular, on the boundary or in the bindings
  have hE : ∑ e ∈ Finset.univ.image (edge F.vertex), F.edgeWeight N e =
      ∑ e ∈ (Finset.univ.filter fun s => Triangulation.IsRegular F.vertex s).image (edge F.vertex),
        F.edgeWeight N e +
      ∑ s ∈ Finset.univ.filter (fun s => IsBoundary F.vertex s), F.edgeWeight N (edge F.vertex s) +
      ∑ s ∈ Finset.univ.filter (fun s => IsThick F.vertex F.prev s),
        F.edgeWeight N (edge F.vertex s) := by
    have h1 : Finset.univ.image (edge F.vertex) =
        ((Finset.univ.filter fun s => Triangulation.IsRegular F.vertex s).image (edge F.vertex) ∪
          (Finset.univ.filter fun s => IsBoundary F.vertex s).image (edge F.vertex)) ∪
        (Finset.univ.filter fun s => IsThick F.vertex F.prev s).image (edge F.vertex) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, rfl⟩
        by_cases h : Triangulation.IsRegular F.vertex s
        · exact Or.inl (Or.inl ⟨s, h, rfl⟩)
        · rcases binding_or_boundary h with h | h
          · obtain ⟨p, hp, -⟩ := existsUnique_thick h
            exact Or.inr ⟨p, hp⟩
          · exact Or.inl (Or.inr ⟨s, h, rfl⟩)
      · rintro ((⟨s, -, h⟩ | ⟨s, -, h⟩) | ⟨s, -, h⟩) <;> exact ⟨s, h⟩
    rw [h1, Finset.sum_union, Finset.sum_union,
      Finset.sum_image fun s hs s' hs' h => eq_of_isBoundary (Finset.mem_filter.1 hs').2 h,
      Finset.sum_image fun s hs s' hs' h => eq_of_thick (Finset.mem_filter.1 hs).2
        (Finset.mem_filter.1 hs').2 h]
    · refine Finset.disjoint_left.2 fun e h h' => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨s', hs', e⟩ := Finset.mem_image.1 h'
      exact not_isRegular_of_isBoundary (Finset.mem_filter.1 hs').2
        ((isRegular_congr e).2 (Finset.mem_filter.1 hs).2)
    · refine Finset.disjoint_left.2 fun e h h' => ?_
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 h'
      have hb := (Finset.mem_filter.1 hs').2.1
      rcases Finset.mem_union.1 h with h | h <;> obtain ⟨s, hs, e⟩ := Finset.mem_image.1 h
      · exact not_isRegular_of_isBinding hb ((isRegular_congr e.symm).2 (Finset.mem_filter.1 hs).2)
      · have := (Finset.mem_filter.1 hs).2
        have hb' := (isBinding_congr e.symm).1 hb
        unfold IsBinding IsBoundary at *
        omega
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun s => IsThick F.vertex F.prev s)
    (fun s => IsEnd F (tail F.vertex s)) fun s => F.edgeWeight N (edge F.vertex s)
  rw [Finset.filter_filter, Finset.filter_filter, sum_first N hab, ← sum_through N] at h2
  -- the vertices are singular, on the boundary, inside facets or inside bindings
  have hV : ∑ v ∈ points F.vertex, F.vertexWeight N v =
      ∑ v ∈ (points F.vertex).filter (IsSingular F), singularWeight N (x v) (y v) (z v) +
      ∑ v ∈ (points F.vertex).filter (fun v => ¬ IsInner F v), F.vertexWeight N v +
      ∑ v ∈ (points F.vertex).filter (IsPlain F), F.vertexWeight N v +
      ∑ v ∈ (points F.vertex).filter (fun v => F.thickAt v ≠ ∅ ∧ ¬ IsEnd F v),
        F.vertexWeight N v := by
    have h1 : ∑ v ∈ (points F.vertex).filter (IsSingular F), singularWeight N (x v) (y v) (z v) =
        ∑ v ∈ (points F.vertex).filter (IsSingular F), F.vertexWeight N v :=
      Finset.sum_congr rfl fun v hv => (vertexWeight_of_labels N (Finset.mem_filter.1 hv).2
        (hxyz v (Finset.mem_filter.1 hv).2)).symm
    rw [h1]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : IsInner F v
    · rcases card_thickAt_of_isInner h1 with h | h | h
      · have h0 := Finset.card_eq_zero.1 h
        have hp := isPlain_of_thickAt h1 h0
        simp [IsSingular, h1, hp, h0]
      · have h0 : F.thickAt v ≠ ∅ := fun e => by rw [e] at h; simp at h
        have hp : ¬ IsPlain F v := fun hp => h0 (thickAt_of_isPlain hp)
        simp [IsSingular, IsEnd, h1, hp, h0, h]
      · have h0 : F.thickAt v ≠ ∅ := fun e => by rw [e] at h; simp at h
        have hp : ¬ IsPlain F v := fun hp => h0 (thickAt_of_isPlain hp)
        simp [IsSingular, IsEnd, h1, hp, h]
    · have h : ¬ IsSingular F v := fun h => h1 (isInner_of_two_le (by rw [h]; norm_num))
      have hp : ¬ IsPlain F v := fun hp => h1 fun s hs hb =>
        not_isRegular_of_isBoundary hb (hp s hs)
      simp [IsEnd, h1, hp, h]
  rw [Foam.degree, sum_facetEuler N, hE, ← h2, hV, sum_rim N]
  ring

end Sum

section Closed

/-! ### Closed foams -/

/-- In a closed foam bindings end at singular points only. -/
theorem isArc_iff (hF : F.IsClosed) {b : Binding F} : IsArc b ↔ IsInterval b := by
  simp only [IsArc, IsInterval, IsEnd, isInner_of_isClosed hF, not_true_eq_false, or_false]

/-- The labels of the thin facets at the bindings of a closed foam. -/
theorem exists_bindingLabels (_ : F.IsClosed) : ∃ a b : Binding F → ℕ,
    ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s)) :=
  exists_thinLabels F

/-- The labels of the facets at the singular points of a closed foam. -/
theorem exists_singularLabels (_ : F.IsClosed) : ∃ a b c : α → ℕ,
    ∀ v, IsSingular F v → HasLabels F v (a v) (b v) (c v) :=
  exists_pointLabels F

open scoped Classical in
/-- **The degree of a closed foam**: here the interval bindings are those that end at singular
points. -/
theorem degree_eq_sum_strata (N : ℕ) (hF : F.IsClosed) {a b : Binding F → ℕ}
    (hab : ∀ s, HasThins s.1 (a (bindingOf s)) (b (bindingOf s))) {x y z : α → ℕ}
    (hxyz : ∀ v, IsSingular F v → HasLabels F v (x v) (y v) (z v)) :
    F.degree N = -(∑ᶠ f, topProduct N (F.thickness f) * facetEuler F f) +
      ∑ᶠ i : {i : Binding F // IsInterval i}, bindingWeight N (a i) (b i) -
        ∑ v ∈ (points F.vertex).filter (IsSingular F), singularWeight N (x v) (y v) (z v) := by
  have h : IsArc (F := F) = IsInterval := funext fun _ => propext (isArc_iff hF)
  rw [degree_eq_sum_contributions N hab hxyz, h]

end Closed

end Checks.FoamDegree
