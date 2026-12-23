import Canon.Bordism.Higher.BoxBordism
import Canon.Lemmas.Bordism.Higher.Cap
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# Tests for the bordisms embedded in a box

* The pairs are the vertices of the levels of the space of embedded bordisms: every family
  over the one-point extended simplex gives a pair, and a pair comes from exactly one family.
* The conditions of the source: the intervals in each direction are ordered closed intervals
  with non-empty interior; the manifold lies in the box, has bounded image in `V`, is closed in
  `V` times the box and compact over the compact subsets of the box.
* Examples: the open box itself, with no ambient coordinates; the empty manifold; the cup, an
  arc of a parabola with two intervals; the cap of Example 5.2 of the source, an arc of a
  parabola with four intervals; a point in the gap between two intervals.
* Non-examples: the whole space; a box wider than the one spanned by the intervals; a point
  inside an interval; the cup with an interval that contains the critical value of its height.
* With one interval in each of more box directions than the dimension, the manifold is empty,
  and so it is with one interval in a direction from which more than `n` directions come.
* Several box directions: over an interval of the direction `i` the bordism is submersed onto
  all the directions from `i` on, so these are at most `n`; a curve in two box directions does
  not meet the intervals of the first direction. A vertical segment in the square, over the
  gap of the first direction, is a bordism; a horizontal segment is not.
* Manifolds: a point over the gap is no `1`-dimensional bordism, and the cross
  `v = ± (t - 1/2)`, singular over the gap, is no bordism.
* Boundedness: the curve `v = 1 / t` over the open unit interval is not a bordism.
-/

namespace HigherBord

namespace BoxBordismSanity

variable {r n d : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
  {M : Set ((Fin r → ℝ) × (Fin d → ℝ))}

/-! ### The vertices of the space of embedded bordisms -/

/-- Every family of bordisms over the one-point extended simplex gives a pair: its intervals
and its manifold at the only parameter value. -/
theorem isBoxBordism_of_vertex (σ : PBordSimplex r n d k 0) :
    IsBoxBordism r n
      (fun i => ((fun j => (σ.I i).a j (ExtSimplex.vertex 0)),
        (fun j => (σ.I i).b j (ExtSimplex.vertex 0))))
      {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M} := by
  refine ⟨σ, fun i s => by rw [ExtSimplex.eq_vertex_zero s], ?_⟩
  ext x
  have hx : x = (x.1, x.2.1, ExtSimplex.vertex 0) :=
    Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero x.2.2))
  constructor
  · intro h
    rw [hx] at h
    exact h
  · intro h
    rw [hx]
    exact h

/-- A pair comes from exactly one family over the one-point extended simplex. -/
theorem existsUnique_vertex (h : IsBoxBordism r n I M) :
    ∃! σ : PBordSimplex r n d k 0,
      (∀ i s, ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) = I i) ∧
        σ.M = {x | (x.1, x.2.1) ∈ M} := by
  obtain ⟨σ, hI, hM⟩ := h
  refine ⟨σ, ⟨hI, hM⟩, fun τ hτ => PBordSimplex.ext (funext fun i => ?_) (hτ.2.trans hM.symm)⟩
  have h := fun s => (hτ.1 i s).trans (hI i s).symm
  exact IntSimplex.ext
    (funext fun j => funext fun s => congrFun (congrArg Prod.fst (h s)) j)
    (funext fun j => funext fun s => congrFun (congrArg Prod.snd (h s)) j)

/-! ### The conditions of the source -/

/-- The intervals of a pair in each direction are ordered closed intervals with non-empty
interior: each left end point lies strictly below its right end point, and the left end points
and the right end points increase weakly. -/
theorem lt_and_monotone (h : IsBoxBordism r n I M) (i : Fin d) :
    (∀ j, (I i).1 j < (I i).2 j) ∧ Monotone (I i).1 ∧ Monotone (I i).2 := by
  obtain ⟨σ, hI, -⟩ := h
  rw [← hI i (ExtSimplex.vertex 0)]
  exact ⟨fun j => (σ.I i).lt j _, fun _ _ hab => (σ.I i).a_mono _ _ hab _,
    fun _ _ hab => (σ.I i).b_mono _ _ hab _⟩

/-- The manifold of a pair lies in `V` times the open box spanned by the intervals. -/
theorem subset_box (h : IsBoxBordism r n I M) (x : (Fin r → ℝ) × (Fin d → ℝ)) (hx : x ∈ M)
    (i : Fin d) : (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i)) := by
  obtain ⟨σ, hI, hM⟩ := h
  have hx' : ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
    rw [hM]
    exact hx
  have hbox := σ.subset_box _ hx' i
  rw [← hI i (ExtSimplex.vertex 0)]
  exact hbox

/-- The image in `V` of the manifold of a pair is bounded. -/
theorem isBounded (h : IsBoxBordism r n I M) : Bornology.IsBounded (Prod.fst '' M) := by
  obtain ⟨σ, -, hM⟩ := h
  refine σ.isBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(x.1, x.2, ExtSimplex.vertex 0), by rw [hM]; exact hx, rfl⟩

/-- The manifold of a pair is closed in `V` times the open box: a point of its closure that
lies over the box belongs to it. -/
theorem mem_of_mem_closure (h : IsBoxBordism r n I M) (x : (Fin r → ℝ) × (Fin d → ℝ))
    (hx : x ∈ closure M) (hbox : ∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))) :
    x ∈ M := by
  obtain ⟨σ, hI, hM⟩ := h
  have hc : Continuous fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
      ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0) := by fun_prop
  have hx' : ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ closure σ.M :=
    map_mem_closure (f := fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
      ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0)) hc hx fun y hy => by
      rw [hM]
      exact hy
  have hmem := σ.isClosed _ hx' fun i => by
    have := hbox i
    rw [← hI i (ExtSimplex.vertex 0)] at this
    exact this
  rw [hM] at hmem
  exact hmem

/-- The projection of the manifold of a pair to the box is proper: the part of the manifold
over a compact subset of the box is compact. -/
theorem isCompact_inter_preimage (h : IsBoxBordism r n I M) (K : Set (Fin d → ℝ))
    (hK : ∀ t ∈ K, ∀ i, (I i).1 0 < t i ∧ t i < (I i).2 (Fin.last (k i))) (hKc : IsCompact K) :
    IsCompact (M ∩ Prod.snd ⁻¹' K) := by
  obtain ⟨σ, hI, hM⟩ := h
  have hc := σ.proper ((fun t => (t, ExtSimplex.vertex 0)) '' K)
    (by
      rintro _ ⟨t, ht, rfl⟩ i
      have := hK t ht i
      rw [← hI i (ExtSimplex.vertex 0)] at this
      exact this)
    (hKc.image (by fun_prop))
  have himg : M ∩ Prod.snd ⁻¹' K =
      (fun x : Total r d 0 => (x.1, x.2.1)) ''
        (σ.M ∩ Prod.snd ⁻¹' ((fun t => (t, ExtSimplex.vertex 0)) '' K)) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      exact ⟨(y.1, y.2, ExtSimplex.vertex 0), ⟨by rw [hM]; exact hy, ⟨y.2, hyK, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, t, ht, hxt⟩, rfl⟩
      rw [hM] at hx
      exact ⟨hx, by
        have : x.2.1 = t := (congrArg Prod.fst hxt).symm
        show x.2.1 ∈ K
        rw [this]
        exact ht⟩
  rw [himg]
  exact hc.image (by fun_prop)

/-! ### Examples -/

/-- The open box spanned by tuples of ordered closed intervals with non-empty interior is a
bordism of the dimension of the box, with no ambient coordinates. -/
theorem isBoxBordism_box
    (hI : ∀ i, (∀ j, (I i).1 j < (I i).2 j) ∧ Monotone (I i).1 ∧ Monotone (I i).2) :
    IsBoxBordism 0 d I {x | ∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))} :=
  ⟨PBordSimplex.box fun i =>
      ⟨fun j _ => (I i).1 j, fun j _ => (I i).2 j, fun _ => ExtSimplex.isSmooth_const _,
        fun _ => ExtSimplex.isSmooth_const _, fun j _ => (hI i).1 j,
        fun _ _ hab _ => (hI i).2.1 hab, fun _ _ hab _ => (hI i).2.2 hab⟩,
    fun _ _ => rfl, rfl⟩

/-- The empty manifold is a bordism of every dimension, over any tuples of ordered closed
intervals with non-empty interior. -/
theorem isBoxBordism_empty (r n : ℕ)
    (hI : ∀ i, (∀ j, (I i).1 j < (I i).2 j) ∧ Monotone (I i).1 ∧ Monotone (I i).2) :
    IsBoxBordism r n I ∅ :=
  ⟨PBordSimplex.empty r n fun i =>
      ⟨fun j _ => (I i).1 j, fun j _ => (I i).2 j, fun _ => ExtSimplex.isSmooth_const _,
        fun _ => ExtSimplex.isSmooth_const _, fun j _ => (hI i).1 j,
        fun _ _ hab _ => (hI i).2.1 hab, fun _ _ hab _ => (hI i).2.2 hab⟩,
    fun _ _ => rfl, rfl⟩

/-- The open unit interval, with the interval `[0, 1]`, is a `1`-dimensional bordism embedded
in `ℝ^0 × ℝ`. -/
theorem isBoxBordism_unit_interval :
    IsBoxBordism 0 1 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | 0 < x.2 0 ∧ x.2 0 < 1} := by
  refine ⟨PBordSimplex.box fun _ => IntSimplex.const 0 0 0 1 one_pos, fun _ _ => rfl, ?_⟩
  ext x
  exact ⟨fun h => h 0, fun h i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

/-- The cup, the arc `t = 1/2 + 2 v^2`, `t < 1` of a parabola in the plane with coordinates
`(v, t)`, with the two intervals `[0, 1/4] ≤ [3/4, 1]`, is a `1`-dimensional bordism embedded
in `ℝ × ℝ`: a bordism from the empty set to two points. -/
theorem isBoxBordism_cup :
    IsBoxBordism 1 1 (k := fun _ : Fin 1 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.2 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2 0 < 1} :=
  ⟨PBordSimplex.cup, fun _ _ => rfl, rfl⟩

/-- The cap of Example 5.2 of the source: the arc `t = 3/2 - v^2`, `0 < t` of a parabola in the
plane with coordinates `(v, t)`, with the four intervals `[0, 1] ≤ [2, 3] ≤ [4, 5] ≤ [6, 7]`,
is a `1`-dimensional bordism embedded in `ℝ × ℝ`: a bordism from two points to the empty set,
followed by three empty bordisms. The critical value `3/2` of its height lies in the gap
between the first two intervals. -/
theorem isBoxBordism_cap :
    IsBoxBordism 1 1 (k := fun _ : Fin 1 => 3)
      (fun _ => ((![0, 2, 4, 6] : Fin 4 → ℝ), (![1, 3, 5, 7] : Fin 4 → ℝ)))
      {x | x.2 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2 0} := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_cap
  exact ⟨σ, fun i s => by rw [hI]; rfl, hM⟩

/-- A point in the gap between the intervals `[0, 1/4] ≤ [3/4, 1]` is a `0`-dimensional bordism
embedded in `ℝ^0 × ℝ`. -/
theorem isBoxBordism_gap_point :
    IsBoxBordism 0 0 (k := fun _ : Fin 1 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.2 0 = 1 / 2} := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_gapPoint (1 / 2) (by norm_num) (by norm_num)
  exact ⟨σ, fun i s => by rw [hI]; rfl, hM⟩

/-! ### Non-examples -/

/-- The whole space is not a bordism in the unit box. -/
theorem not_isBoxBordism_univ :
    ¬ IsBoxBordism 0 1 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      Set.univ := by
  intro h
  have h2 := (subset_box h ((fun i => i.elim0), (fun _ => 2)) (Set.mem_univ _) 0).2
  change (2 : ℝ) < 1 at h2
  norm_num at h2

/-- A manifold that leaves the box spanned by the intervals is not a bordism: the open interval
`(0, 2)` with the interval `[0, 1]`. -/
theorem not_isBoxBordism_wide_box :
    ¬ IsBoxBordism 0 1 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | 0 < x.2 0 ∧ x.2 0 < 2} := by
  intro h
  have h2 := (subset_box h ((fun i => i.elim0), (fun _ => 3 / 2))
    ⟨show (0 : ℝ) < 3 / 2 by norm_num, show (3 / 2 : ℝ) < 2 by norm_num⟩ 0).2
  change (3 / 2 : ℝ) < 1 at h2
  norm_num at h2

/-- A point inside an interval is not a `0`-dimensional bordism: it is not cut transversally
there. -/
theorem not_isBoxBordism_point_in_interval :
    ¬ IsBoxBordism 0 0 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | x.2 0 = 1 / 2} := by
  rintro ⟨σ, -, hM⟩
  have hx : (((fun i => i.elim0), (fun _ => 1 / 2), ExtSimplex.vertex 0) : Total 0 1 0) ∈ σ.M := by
    rw [hM]
    rfl
  rw [σ.eq_empty_of_lt (by norm_num)] at hx
  exact hx

/-- The cup cannot be cut at the critical value `1/2` of its height: with the intervals
`[0, 1/2] ≤ [3/4, 1]` it is not a bordism. -/
theorem not_isBoxBordism_cup_critical :
    ¬ IsBoxBordism 1 1 (k := fun _ : Fin 1 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 2, 1] : Fin 2 → ℝ)))
      {x | x.2 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2 0 < 1} := by
  rintro ⟨σ, hI, hM⟩
  refine σ.not_mem_interval_of_M_eq_cupSet hM 0 ⟨?_, ?_⟩
  · have h := congrFun (congrArg Prod.fst (hI 0 (ExtSimplex.vertex 0))) 0
    change (σ.I 0).a 0 (ExtSimplex.vertex 0) = 0 at h
    rw [h]
    norm_num
  · have h := congrFun (congrArg Prod.snd (hI 0 (ExtSimplex.vertex 0))) 0
    change (σ.I 0).b 0 (ExtSimplex.vertex 0) = 1 / 2 at h
    rw [h]

/-! ### Dimension -/

/-- With one interval in each box direction, a bordism of dimension less than the number of
box directions is empty. -/
theorem eq_empty_of_lt {I : ∀ _ : Fin d, (Fin (0 + 1) → ℝ) × (Fin (0 + 1) → ℝ)}
    (h : IsBoxBordism r n (k := fun _ => 0) I M) (hnd : n < d) : M = ∅ := by
  obtain ⟨σ, -, hM⟩ := h
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
    rw [hM]
    exact hx
  rw [σ.eq_empty_of_lt hnd] at hx'
  exact hx'

/-- With one interval in a box direction `i` such that more than `n` directions come from `i`
on, a bordism of dimension `n` is empty, whatever the intervals in the other directions. -/
theorem eq_empty_of_lt_of_eq_zero (h : IsBoxBordism r n I M) (i : Fin d) (hni : n + i < d)
    (hk : k i = 0) : M = ∅ := by
  obtain ⟨σ, -, hM⟩ := h
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
    rw [hM]
    exact hx
  rw [σ.eq_empty_of_lt_of_eq_zero i hni hk] at hx'
  exact hx'

/-! ### Several box directions -/

/-- At a point of a bordism over an interval of the box direction `i` the bordism is submersed
onto all box directions from `i` on, not only onto the direction `i`: there are at most `n` of
them. -/
theorem card_le_of_mem_interval (h : IsBoxBordism r n I M) (i : Fin d) (j : Fin (k i + 1))
    (x : (Fin r → ℝ) × (Fin d → ℝ)) (hx : x ∈ M) (h1 : (I i).1 j ≤ x.2 i)
    (h2 : x.2 i ≤ (I i).2 j) : Fintype.card {m : Fin d // i ≤ m} ≤ n := by
  obtain ⟨σ, hI, hM⟩ := h
  have hx' : ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := by
    rw [hM]
    exact hx
  have ha : (σ.I i).a j (ExtSimplex.vertex 0) = (I i).1 j :=
    congrFun (congrArg Prod.fst (hI i (ExtSimplex.vertex 0))) j
  have hb : (σ.I i).b j (ExtSimplex.vertex 0) = (I i).2 j :=
    congrFun (congrArg Prod.snd (hI i (ExtSimplex.vertex 0))) j
  exact σ.card_le_of_mem_interval i j _ hx' (ha.le.trans h1) (h2.trans hb.ge)

/-- A curve in two box directions never lies over an interval of the first direction: there it
would have to be submersed onto both directions. -/
theorem not_mem_interval_of_curve {k : Fin 2 → ℕ}
    {I : ∀ i : Fin 2, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
    {M : Set ((Fin r → ℝ) × (Fin 2 → ℝ))} (h : IsBoxBordism r 1 I M) (j : Fin (k 0 + 1))
    (x : (Fin r → ℝ) × (Fin 2 → ℝ)) (hx : x ∈ M) :
    ¬ ((I 0).1 j ≤ x.2 0 ∧ x.2 0 ≤ (I 0).2 j) := by
  rintro ⟨h1, h2⟩
  have hle := card_le_of_mem_interval h 0 j x hx h1 h2
  have hcard : Fintype.card {m : Fin 2 // (0 : Fin 2) ≤ m} = 2 := by decide
  omega

/-- A vertical segment in the square over the gap between the intervals `[0, 1/4] ≤ [3/4, 1]`
of the first box direction, with the same intervals in the second direction, is a
`1`-dimensional bordism embedded in `ℝ^0 × ℝ^2`: it does not meet the intervals of the first
direction, and over the intervals of the second direction it is submersed onto that
direction. -/
theorem isBoxBordism_vertical :
    IsBoxBordism 0 1 (k := fun _ : Fin 2 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1} := by
  let L : ((Fin 0 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ =>
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 2 → ℝ))
  have hLapp : ∀ e, L e = fun _ => e.2 0 := fun e => rfl
  have hL : Function.Surjective L := fun b =>
    ⟨(0, ![b 0, 0]), by rw [hLapp]; funext i; rw [Fin.fin_one_eq_zero i]; rfl⟩
  have hU : IsOpen {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | 0 < x.2 1 ∧ x.2 1 < 1} :=
    (isOpen_lt (f := fun _ : (Fin 0 → ℝ) × (Fin 2 → ℝ) => (0 : ℝ)) (g := fun x => x.2 1)
      continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun x : (Fin 0 → ℝ) × (Fin 2 → ℝ) => x.2 1) (g := fun _ => (1 : ℝ))
        (by fun_prop) continuous_const)
  have hM : {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1} ∩
      {x | 0 < x.2 1 ∧ x.2 1 < 1} = {e | L e = fun _ => 1 / 2} ∩ {x | 0 < x.2 1 ∧ x.2 1 < 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hLapp]
    constructor
    · rintro ⟨⟨h0, -⟩, h1⟩
      exact ⟨funext fun _ => h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨congrFun h0 0, h1⟩, h1⟩
  have hrank : 1 + 1 = Module.finrank ℝ ((Fin 0 → ℝ) × (Fin 2 → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hbox : ∀ y ∈ {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1},
      ∀ i : Fin 2, cupIntervals.a 0 (ExtSimplex.vertex 0) < y.2 i ∧
        y.2 i < cupIntervals.b (Fin.last 1) (ExtSimplex.vertex 0) := by
    rintro x ⟨h0, h1, h2⟩ i
    rw [cupIntervals_a, cupIntervals_b]
    fin_cases i
    · change (0 : ℝ) < x.2 0 ∧ x.2 0 < 1
      rw [h0]
      norm_num
    · exact ⟨h1, h2⟩
  have hbdd : Bornology.IsBounded (Prod.fst ''
      {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1}) :=
    (Bornology.isBounded_singleton (x := (0 : Fin 0 → ℝ))).subset fun y _ =>
      Subsingleton.elim y 0
  have hclosed : ∀ y ∈ closure
      {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1},
      (∀ i : Fin 2, cupIntervals.a 0 (ExtSimplex.vertex 0) < y.2 i ∧
        y.2 i < cupIntervals.b (Fin.last 1) (ExtSimplex.vertex 0)) →
      y ∈ {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1} := by
    intro x hx hb
    have hcl : IsClosed {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2} :=
      isClosed_eq (by fun_prop) continuous_const
    have h1 := hb 1
    rw [cupIntervals_a, cupIntervals_b] at h1
    exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, h1⟩
  have hsub : IsSubmanifold 1
      {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1} := fun x hx =>
    ⟨1, fun e => L e - fun _ => 1 / 2, hrank, isLocalEquation_affine L _ hL hU hx.2 hM⟩
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_of_isSubmanifold (fun _ : Fin 2 => cupIntervals)
    {x : (Fin 0 → ℝ) × (Fin 2 → ℝ) | x.2 0 = 1 / 2 ∧ 0 < x.2 1 ∧ x.2 1 < 1} hbox hbdd hclosed
    hsub (by
      intro i j x hx h1 h2
      rw [cupIntervals_a] at h1
      rw [cupIntervals_b] at h2
      fin_cases i
      · exfalso
        have h0 : x.2 0 = 1 / 2 := hx.1
        fin_cases j
        · change x.2 0 ≤ 1 / 4 at h2
          rw [h0] at h2
          norm_num at h2
        · change (3 / 4 : ℝ) ≤ x.2 0 at h1
          rw [h0] at h1
          norm_num at h1
      · refine isSubmersiveOnAt_affine L _ hL hrank hU hx.2 hM _ ⊤
          ((Set.ext_iff.1 hM _).1 ⟨hx, hx.2⟩).1 (fun _ _ => trivial) fun w _ => ?_
        refine ⟨(0, ![0, w ⟨1, le_rfl⟩]), by rw [hLapp]; rfl, funext fun m => ?_⟩
        have hm : m = ⟨1, le_rfl⟩ := Subtype.ext (le_antisymm (Fin.le_last _) m.2)
        rw [hm]
        rfl)
  exact ⟨σ, fun i s => by rw [hσI]; rfl, hσM⟩

/-- A horizontal segment in the square, with the intervals `[0, 1/4] ≤ [3/4, 1]` in both box
directions, is not a `1`-dimensional bordism: it lies over the intervals of the first
direction, where a curve is not submersed onto both directions. -/
theorem not_isBoxBordism_horizontal :
    ¬ IsBoxBordism 0 1 (k := fun _ : Fin 2 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.2 1 = 1 / 2 ∧ 0 < x.2 0 ∧ x.2 0 < 1} := by
  intro h
  refine not_mem_interval_of_curve h 0 ((fun i => i.elim0), ![1 / 8, 1 / 2]) ?_ ⟨?_, ?_⟩
  · exact ⟨by simp, by norm_num, by norm_num⟩
  · simp
  · simp; norm_num

/-! ### Boundedness -/

/-- The curve `v = 1 / t` over the open unit interval, with the interval `[0, 1]`, is not a
bordism: it is a submanifold that is closed in `V × (0, 1)` and on which the projection to the
box is proper and submersive, but its image in `V` is not bounded. -/
theorem not_isBoxBordism_hyperbola :
    ¬ IsBoxBordism 1 1 (k := fun _ : Fin 1 => 0) (fun _ => ((fun _ => 0), (fun _ => 1)))
      {x | x.1 0 * x.2 0 = 1 ∧ 0 < x.2 0 ∧ x.2 0 < 1} := by
  intro h
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).1 (isBounded h)
  have hR0 : 0 ≤ R := by
    have := hR ⟨((fun _ => 2), (fun _ => 1 / 2)), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  have hmem : ((fun _ => R + 2 : Fin 1 → ℝ), (fun _ => 1 / (R + 2) : Fin 1 → ℝ)) ∈
      {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.1 0 * x.2 0 = 1 ∧ 0 < x.2 0 ∧ x.2 0 < 1} := by
    refine ⟨?_, ?_, ?_⟩
    · change (R + 2) * (1 / (R + 2)) = 1
      field_simp
    · change 0 < 1 / (R + 2)
      positivity
    · change 1 / (R + 2) < 1
      rw [div_lt_one (by linarith)]
      linarith
  have h2 := hR ⟨_, hmem, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0] at h2
  have h3 := h2 0
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h3
  linarith

/-! ### Manifolds -/

/-- A point in the gap between two intervals is not a `1`-dimensional bordism: it has no local
equation by one function. -/
theorem not_isBoxBordism_gap_point_one :
    ¬ IsBoxBordism 0 1 (k := fun _ : Fin 1 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.2 0 = 1 / 2} := by
  rintro ⟨σ, -, hM⟩
  let x : Total 0 1 0 := ((fun i => i.elim0), (fun _ => 1 / 2), ExtSimplex.vertex 0)
  have hx : x ∈ σ.M := by
    rw [hM]
    rfl
  obtain ⟨-, c, F, hc, hF, -⟩ := σ.submersion x hx
  obtain rfl : c = 1 := by
    rw [finrank_ambient] at hc
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (fderiv ℝ F x.toAmbient : Ambient 0 1 0 →ₗ[ℝ] (Fin 1 → ℝ))) (by simp))
  obtain ⟨γ, hγ, -, hγM⟩ := hF.exists_curve ⟨x, hx, rfl⟩ (LinearMap.mem_ker.1 hv)
  refine hv0 (hγ.unique ((hasDerivAt_const (0 : ℝ) x.toAmbient).congr_of_eventuallyEq
    (hγM.mono fun s hs => ?_)))
  obtain ⟨z, hz, hzs⟩ := hs
  rw [hM] at hz
  have h1 : z.1 = x.1 := funext fun i => i.elim0
  have h2 : z.2.1 = x.2.1 := funext fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact hz
  have h3 : z.2.2 = x.2.2 := Subsingleton.elim _ _
  rw [← hzs, show z = x from Prod.ext h1 (Prod.ext h2 h3)]

/-- A singular set over the gap is not a bordism: the cross `v = ± (t - 1/2)` over the open unit
interval, with the intervals `[0, 1/4] ≤ [3/4, 1]`, is cut transversally over both intervals but
has no local equation at the point where its lines meet. -/
theorem not_isBoxBordism_cross :
    ¬ IsBoxBordism 1 1 (k := fun _ : Fin 1 => 1)
      (fun _ => ((![0, 3 / 4] : Fin 2 → ℝ), (![1 / 4, 1] : Fin 2 → ℝ)))
      {x | x.1 0 ^ 2 = (x.2 0 - 1 / 2) ^ 2 ∧ 0 < x.2 0 ∧ x.2 0 < 1} := by
  rintro ⟨σ, -, hM⟩
  let x : Total 1 1 0 := ((fun _ => 0), (fun _ => 1 / 2), ExtSimplex.vertex 0)
  have hx : x ∈ σ.M := by
    rw [hM]
    exact ⟨by simp [x], by norm_num [x], by norm_num [x]⟩
  obtain ⟨-, c, F, hc, hF, -⟩ := σ.submersion x hx
  obtain rfl : c = 2 := by
    rw [finrank_ambient] at hc
    omega
  have hkill : ∀ a : ℝ, a ^ 2 = 1 →
      fderiv ℝ F x.toAmbient ((fun _ => 1), (fun _ => a), 0) = 0 := fun a ha => by
    refine hF.fderiv_velocity_eq_zero
      (γ := fun s : ℝ => x.toAmbient + s • ((fun _ => 1), (fun _ => a), 0))
      (hasDerivAt_line _ _) (by simp) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hsa : |s * a| < 1 / 2 := by
      have : |a| = 1 := by
        rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp
      rw [abs_mul, this, mul_one]
      exact hs
    refine ⟨((fun _ => s), (fun _ => 1 / 2 + s * a), ExtSimplex.vertex 0), ?_, ?_⟩
    · rw [hM]
      refine ⟨?_, by linarith [(abs_lt.1 hsa).1], by linarith [(abs_lt.1 hsa).2]⟩
      linear_combination -s ^ 2 * ha
    · ext i <;> simp [x, Total.toAmbient]
  have hline : ∀ e, ∃ b : ℝ, fderiv ℝ F x.toAmbient e =
      b • fderiv ℝ F x.toAmbient (0, 0, fun _ => 1) := fun e => by
    refine ⟨e.2.2 0, ?_⟩
    have he : e = ((e.1 0 + e.2.1 0) / 2) • ((fun _ => 1), (fun _ => 1), 0) +
        ((e.1 0 - e.2.1 0) / 2) • ((fun _ => 1), (fun _ => -1), 0) +
        e.2.2 0 • ((0, 0, fun _ => 1) : Ambient 1 1 0) := by
      ext i <;> rw [Fin.fin_one_eq_zero i] <;> simp <;> ring
    conv_lhs => rw [he]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hkill 1 (by norm_num),
      hkill (-1) (by norm_num), smul_zero, smul_zero, zero_add, zero_add]
  obtain ⟨e₀, h₀⟩ := hF.2.1 ![1, 0]
  obtain ⟨e₁, h₁⟩ := hF.2.1 ![0, 1]
  obtain ⟨b₀, hb₀⟩ := hline e₀
  obtain ⟨b₁, hb₁⟩ := hline e₁
  rw [h₀] at hb₀
  rw [h₁] at hb₁
  have p : b₀ * fderiv ℝ F x.toAmbient (0, 0, fun _ => 1) 0 = 1 := (congrFun hb₀ 0).symm
  have q : b₀ * fderiv ℝ F x.toAmbient (0, 0, fun _ => 1) 1 = 0 := (congrFun hb₀ 1).symm
  have w : b₁ * fderiv ℝ F x.toAmbient (0, 0, fun _ => 1) 1 = 1 := (congrFun hb₁ 1).symm
  rcases mul_eq_zero.1 q with h | h
  · rw [h, zero_mul] at p
    exact zero_ne_one p
  · rw [h, mul_zero] at w
    exact zero_ne_one w

end BoxBordismSanity

end HigherBord
