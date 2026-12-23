import Canon.Bordism.Higher.IntSimplex
import Canon.Geometry.Manifold.Bordism.Interval
import Canon.Lemmas.ComplementaryLemmas.IntervalBundles
import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tests for smooth families of ordered closed intervals

Constant, staircase and moving families are built; families with a degenerate interval, a
non-smooth end point, a wrong order at a point outside the standard simplex or a reversed order
do not exist; the fibres of a family are ordered tuples of intervals with non-empty interior,
and the `0`-simplices are exactly such tuples, the
points of `Bordism.OrderedIntervals`, and the families over the extended `l`-simplex are the
`l`-simplices of `Bordism.intervalBundles`; families can be restricted along maps of extended
simplices, their intervals can be selected along monotone maps, they form a convex set, and
they contract to the unit interval compatibly with restriction; the box spanned by a family is
non-empty, contains all its intervals and is itself a family with one interval; lengths are
smooth and positive.
-/

namespace HigherBord

namespace IntSimplexSanity

open scoped ContDiff

open ExtSimplex

variable {k l : ℕ}

/-- Constant families: `k + 1` copies of one interval `[a, b]` with `a < b`. -/
theorem exists_const (k l : ℕ) (a b : ℝ) (h : a < b) :
    ∃ I : IntSimplex k l, ∀ j s, I.a j s = a ∧ I.b j s = b :=
  ⟨⟨fun _ _ => a, fun _ _ => b, fun _ => isSmooth_const a, fun _ => isSmooth_const b,
    fun _ _ => h, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The unit intervals `[j, j + 1]`, each touching the next one, form an ordered tuple. -/
theorem exists_stairs (k l : ℕ) :
    ∃ I : IntSimplex k l, ∀ j s, I.a j s = (j : ℕ) ∧ I.b j s = (j : ℕ) + 1 := by
  refine ⟨⟨fun j _ => (j : ℕ), fun j _ => (j : ℕ) + 1, fun j => isSmooth_const _,
    fun j => isSmooth_const _, fun j _ => lt_add_one _, fun i j h _ => ?_, fun i j h _ => ?_⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩
  · exact_mod_cast h
  · have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast h
    linarith

/-- A family over the extended `1`-simplex that moves with the parameter `x = x_1`: the two
overlapping intervals `[x, x + 1] ≤ [x + x², x + x² + 2]`. -/
theorem exists_moving :
    ∃ I : IntSimplex 1 1, ∀ s, I.a 0 s = s.1 1 ∧ I.b 0 s = s.1 1 + 1 ∧
      I.a 1 s = s.1 1 + s.1 1 ^ 2 ∧ I.b 1 s = s.1 1 + s.1 1 ^ 2 + 2 := by
  have hx : IsSmooth (fun s : ExtSimplex 1 => s.1 1) := isSmooth_coord 1
  have hx2 : IsSmooth (fun s : ExtSimplex 1 => s.1 1 + s.1 1 ^ 2) := by
    have h := hx.add (hx.mul hx)
    have e : (fun s : ExtSimplex 1 => s.1 1 + s.1 1 ^ 2) = fun s => s.1 1 + s.1 1 * s.1 1 := by
      funext s
      ring
    rw [e]
    exact h
  refine ⟨⟨![fun s => s.1 1, fun s => s.1 1 + s.1 1 ^ 2],
    ![fun s => s.1 1 + 1, fun s => s.1 1 + s.1 1 ^ 2 + 2], ?_, ?_, ?_, ?_, ?_⟩,
    fun s => ⟨rfl, rfl, rfl, rfl⟩⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hx, hx2⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hx.add (isSmooth_const 1), hx2.add (isSmooth_const 2)⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show s.1 1 < s.1 1 + 1
      linarith
    · show s.1 1 + s.1 1 ^ 2 < s.1 1 + s.1 1 ^ 2 + 2
      linarith
  · intro i j h s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · show s.1 1 ≤ s.1 1 + s.1 1 ^ 2
      nlinarith [sq_nonneg (s.1 1)]
    · exact absurd h (by decide)
    · exact le_rfl
  · intro i j h s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · show s.1 1 + 1 ≤ s.1 1 + s.1 1 ^ 2 + 2
      nlinarith [sq_nonneg (s.1 1)]
    · exact absurd h (by decide)
    · exact le_rfl

/-- There are at least two different `0`-simplices of intervals. -/
theorem exists_ne : ∃ I J : IntSimplex 0 0, I ≠ J := by
  obtain ⟨I, hI⟩ := exists_const 0 0 0 1 one_pos
  obtain ⟨J, hJ⟩ := exists_const 0 0 0 2 two_pos
  refine ⟨I, J, fun h => ?_⟩
  have h1 := (hI 0 (vertex 0)).2
  have h2 := (hJ 0 (vertex 0)).2
  rw [h] at h1
  rw [h1] at h2
  norm_num at h2

/-- No interval of a family is a single point. -/
theorem a_ne_b (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) : I.a j s ≠ I.b j s :=
  (I.lt j s).ne

/-- Each interval of a family has non-empty interior. -/
theorem interior_nonempty (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    (interior (Set.Icc (I.a j s) (I.b j s))).Nonempty := by
  rw [interior_Icc]
  exact Set.nonempty_Ioo.2 (I.lt j s)

/-- There is no family whose left end point is the absolute value of a coordinate: end
points depend smoothly on the parameter. -/
theorem not_exists_abs : ¬ ∃ I : IntSimplex 0 1, ∀ s, I.a 0 s = |s.1 1| := by
  rintro ⟨I, hI⟩
  have h := I.smooth_a 0
  have e : I.a 0 = fun s : ExtSimplex 1 => |s.1 1| := funext hI
  rw [e] at h
  exact not_isSmooth_abs h

/-- The order of the intervals is required over the whole extended simplex: the left end
points `0` and `x_0 x_1` are ordered at every point of the standard simplex, but not at the
point `(2, -1)`, and no family has them. -/
theorem not_exists_product :
    ¬ ∃ I : IntSimplex 1 1, ∀ s, I.a 0 s = 0 ∧ I.a 1 s = s.1 0 * s.1 1 := by
  rintro ⟨I, hI⟩
  have h := I.a_mono 0 1 (by decide) (segment (-1))
  rw [(hI _).1, (hI _).2, segment_val] at h
  norm_num at h

/-- A later interval does not start before an earlier one, and does not end before it. -/
theorem a_le_a_and_b_le_b (I : IntSimplex k l) {i j : Fin (k + 1)} (h : i ≤ j)
    (s : ExtSimplex l) : I.a i s ≤ I.a j s ∧ I.b i s ≤ I.b j s :=
  ⟨I.a_mono i j h s, I.b_mono i j h s⟩

/-- Each fibre of a family is an ordered tuple of intervals: a point of the space whose smooth
simplices the families are. -/
theorem fibre_mem (I : IntSimplex k l) (s : ExtSimplex l) :
    (∀ j, I.a j s < I.b j s) ∧ (Monotone fun j => I.a j s) ∧ Monotone fun j => I.b j s :=
  ⟨fun j => I.lt j s, fun i j h => I.a_mono i j h s, fun i j h => I.b_mono i j h s⟩

/-- Every ordered tuple of intervals is the value of a `0`-simplex. -/
theorem exists_of_point (k : ℕ) (a b : Fin (k + 1) → ℝ) (hlt : ∀ j, a j < b j)
    (ha : Monotone a) (hb : Monotone b) :
    ∃ I : IntSimplex k 0, ∀ j s, I.a j s = a j ∧ I.b j s = b j :=
  ⟨⟨fun j _ => a j, fun j _ => b j, fun _ => isSmooth_const _, fun _ => isSmooth_const _,
    fun j _ => hlt j, fun _ _ h _ => ha h, fun _ _ h _ => hb h⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A family is determined by its end points. -/
theorem eq_of_forall_eq (I J : IntSimplex k l)
    (h : ∀ j s, I.a j s = J.a j s ∧ I.b j s = J.b j s) : I = J :=
  IntSimplex.ext (funext fun j => funext fun s => (h j s).1)
    (funext fun j => funext fun s => (h j s).2)

/-- The restriction of a family along the map of extended simplices induced by a map of vertex
sets is again a family. -/
theorem exists_restriction {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) :
    ∃ J : IntSimplex k m, ∀ j s, J.a j s = I.a j (map f s) ∧ J.b j s = I.b j (map f s) :=
  ⟨⟨fun j s => I.a j (map f s), fun j s => I.b j (map f s), fun j => (I.smooth_a j).comp_map f,
    fun j => (I.smooth_b j).comp_map f, fun j s => I.lt j (map f s),
    fun i j h s => I.a_mono i j h (map f s), fun i j h s => I.b_mono i j h (map f s)⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- Selecting intervals of a family along a monotone map of index sets gives a family: one may
delete intervals and repeat intervals. -/
theorem exists_selection {k' : ℕ} (g : Fin (k' + 1) → Fin (k + 1)) (hg : Monotone g)
    (I : IntSimplex k l) : ∃ J : IntSimplex k' l, ∀ j, J.a j = I.a (g j) ∧ J.b j = I.b (g j) :=
  ⟨⟨fun j => I.a (g j), fun j => I.b (g j), fun j => I.smooth_a (g j), fun j => I.smooth_b (g j),
    fun j s => I.lt (g j) s, fun i j h s => I.a_mono (g i) (g j) (hg h) s,
    fun i j h s => I.b_mono (g i) (g j) (hg h) s⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The intervals of a family cannot be taken in another order: no family consists of an
interval starting at `2` followed by an interval starting at `0`. -/
theorem not_exists_reversed : ¬ ∃ I : IntSimplex 1 0, ∀ s, I.a 0 s = 2 ∧ I.a 1 s = 0 := by
  rintro ⟨I, hI⟩
  have h := I.a_mono 0 1 (by decide) (vertex 0)
  rw [(hI _).1, (hI _).2] at h
  norm_num at h

/-- The families with a given number of intervals over a given extended simplex form a convex
set: a convex combination of two families, with constant weights, is a family. -/
theorem exists_convex (I J : IntSimplex k l) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ K : IntSimplex k l, ∀ j s, K.a j s = (1 - t) * I.a j s + t * J.a j s ∧
      K.b j s = (1 - t) * I.b j s + t * J.b j s := by
  refine ⟨⟨fun j s => (1 - t) * I.a j s + t * J.a j s, fun j s => (1 - t) * I.b j s + t * J.b j s,
    fun j => ((isSmooth_const (1 - t)).mul (I.smooth_a j)).add
      ((isSmooth_const t).mul (J.smooth_a j)),
    fun j => ((isSmooth_const (1 - t)).mul (I.smooth_b j)).add
      ((isSmooth_const t).mul (J.smooth_b j)), fun j s => ?_, fun i j h s => ?_,
    fun i j h s => ?_⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  · have hI := I.lt j s
    have hJ := J.lt j s
    rcases h0.eq_or_lt with ht | ht
    · subst ht
      show (1 - 0) * I.a j s + 0 * J.a j s < (1 - 0) * I.b j s + 0 * J.b j s
      linarith
    · have e1 := mul_le_mul_of_nonneg_left hI.le (sub_nonneg.2 h1)
      have e2 := mul_lt_mul_of_pos_left hJ ht
      show (1 - t) * I.a j s + t * J.a j s < (1 - t) * I.b j s + t * J.b j s
      linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left (I.a_mono i j h s) (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (J.a_mono i j h s) h0)
  · exact add_le_add (mul_le_mul_of_nonneg_left (I.b_mono i j h s) (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (J.b_mono i j h s) h0)

/-- The families with `k + 1` intervals contract to the unit interval, the contractibility of
Lemma 4.5: to a family `I` over `|Δ^l|_e` and a map `c` from the vertices to `{0, 1}`, that is,
to a simplex of the product with the simplicial interval, there is assigned a family `H I c`
over `|Δ^l|_e`, compatibly with restriction along maps of vertex sets, such that `H I 0 = I`
and `H I 1` is the constant family of the unit interval. -/
theorem exists_contraction (k : ℕ) :
    ∃ H : ∀ l, IntSimplex k l → (Fin (l + 1) → Fin 2) → IntSimplex k l,
      (∀ l (I : IntSimplex k l), H l I (fun _ => 0) = I) ∧
      (∀ l (I : IntSimplex k l) j s,
        (H l I fun _ => 1).a j s = 0 ∧ (H l I fun _ => 1).b j s = 1) ∧
      ∀ l m (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) (J : IntSimplex k m)
        (c : Fin (l + 1) → Fin 2),
        (∀ j s, J.a j s = I.a j (map f s) ∧ J.b j s = I.b j (map f s)) →
        ∀ j s, (H m J (c ∘ f)).a j s = (H l I c).a j (map f s) ∧
          (H m J (c ∘ f)).b j s = (H l I c).b j (map f s) := by
  -- the smooth transition function applied to the affine function with the values `c`
  let w : ∀ l, (Fin (l + 1) → Fin 2) → ExtSimplex l → ℝ := fun l c s =>
    Real.smoothTransition (∑ i, s.1 i * ((c i : ℕ) : ℝ))
  have hw : ∀ l c, IsSmooth (w l c) := fun l c =>
    IsSmooth.comp_contDiff (c := fun s : ExtSimplex l => ∑ i, s.1 i * ((c i : ℕ) : ℝ))
      ⟨fun x => ∑ i, x i * ((c i : ℕ) : ℝ),
        ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const, fun _ => rfl⟩
      Real.smoothTransition.contDiff
  have hw0 : ∀ l c s, 0 ≤ w l c s := fun l c s => Real.smoothTransition.nonneg _
  have hw1 : ∀ l c s, w l c s ≤ 1 := fun l c s => Real.smoothTransition.le_one _
  have hwzero : ∀ l s, w l (fun _ => 0) s = 0 := fun l s => by
    simp [w]
  have hwone : ∀ l s, w l (fun _ => 1) s = 1 := fun l s => by
    have h : ∑ i, s.1 i = 1 := s.2
    simp [w, h]
  have hwmap : ∀ l m (f : Fin (m + 1) → Fin (l + 1)) c s, w l c (map f s) = w m (c ∘ f) s := by
    intro l m f c s
    simp only [w, map_val, pushforward_apply, Finset.sum_mul, Function.comp_apply]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  refine ⟨fun l I c =>
    ⟨fun j s => (1 - w l c s) * I.a j s, fun j s => (1 - w l c s) * I.b j s + w l c s,
      fun j => ((isSmooth_const 1).sub (hw l c)).mul (I.smooth_a j),
      fun j => (((isSmooth_const 1).sub (hw l c)).mul (I.smooth_b j)).add (hw l c),
      fun j s => ?_, fun i j h s => mul_le_mul_of_nonneg_left (I.a_mono i j h s)
        (sub_nonneg.2 (hw1 l c s)),
      fun i j h s => add_le_add_left (mul_le_mul_of_nonneg_left (I.b_mono i j h s)
        (sub_nonneg.2 (hw1 l c s))) _⟩, fun l I => ?_, fun l I j s => ?_,
    fun l m f I J c hJ j s => ?_⟩
  · have hd := I.lt j s
    rcases (hw0 l c s).eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.2 (hw1 l c s))
      linarith
  · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · show (1 - w l (fun _ => 0) s) * I.a j s = I.a j s
      rw [hwzero]
      ring
    · show (1 - w l (fun _ => 0) s) * I.b j s + w l (fun _ => 0) s = I.b j s
      rw [hwzero]
      ring
  · constructor
    · show (1 - w l (fun _ => 1) s) * I.a j s = 0
      rw [hwone]
      ring
    · show (1 - w l (fun _ => 1) s) * I.b j s + w l (fun _ => 1) s = 1
      rw [hwone]
      ring
  · constructor
    · show (1 - w m (c ∘ f) s) * J.a j s = (1 - w l c (map f s)) * I.a j (map f s)
      rw [hwmap, (hJ j s).1]
    · show (1 - w m (c ∘ f) s) * J.b j s + w m (c ∘ f) s =
        (1 - w l c (map f s)) * I.b j (map f s) + w l c (map f s)
      rw [hwmap, (hJ j s).2]

/-- The open box spanned by a family, from the first left end point to the last right end
point, is non-empty. -/
theorem a_zero_lt_b_last (I : IntSimplex k l) (s : ExtSimplex l) :
    I.a 0 s < I.b (Fin.last k) s :=
  lt_of_le_of_lt (I.a_mono 0 (Fin.last k) (Fin.zero_le _) s) (I.lt (Fin.last k) s)

/-- Every interval of a family lies in the closed interval from the first left end point to
the last right end point. -/
theorem Icc_subset_box (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    Set.Icc (I.a j s) (I.b j s) ⊆ Set.Icc (I.a 0 s) (I.b (Fin.last k) s) :=
  Set.Icc_subset_Icc (I.a_mono 0 j (Fin.zero_le _) s) (I.b_mono j (Fin.last k) (Fin.le_last _) s)

/-- The boxing map: the first left end point and the last right end point of a family are the
end points of exactly one family with a single interval. -/
theorem existsUnique_box (I : IntSimplex k l) :
    ∃! J : IntSimplex 0 l, J.a 0 = I.a 0 ∧ J.b 0 = I.b (Fin.last k) := by
  refine ⟨⟨fun _ => I.a 0, fun _ => I.b (Fin.last k), fun _ => I.smooth_a 0,
    fun _ => I.smooth_b _, fun _ s => a_zero_lt_b_last I s, fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl⟩, ⟨rfl, rfl⟩, fun J hJ => ?_⟩
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hJ.1
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hJ.2

/-- The fibre of a family at a parameter is a point of `Bordism.OrderedIntervals k`, the space of
ordered tuples of intervals, and the `0`-simplices are in bijection with these points. -/
theorem bijective_fibre (k : ℕ) :
    Function.Bijective fun I : IntSimplex k 0 =>
      (⟨fun j => (I.a j (vertex 0), I.b j (vertex 0)), (fibre_mem I (vertex 0)).1,
        (fibre_mem I (vertex 0)).2.1, (fibre_mem I (vertex 0)).2.2⟩ :
        Bordism.OrderedIntervals k) := by
  have hv : ∀ s : ExtSimplex 0, s = vertex 0 := fun s => Subtype.ext (funext fun i => by
    have h : ∑ j, s.1 j = 1 := s.2
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simpa [vertex] using h)
  refine ⟨fun I J h => ?_, fun x => ?_⟩
  · have h' := fun j => congrFun (congrArg Subtype.val h) j
    exact eq_of_forall_eq I J fun j s => by
      rw [hv s]; exact ⟨congrArg Prod.fst (h' j), congrArg Prod.snd (h' j)⟩
  · obtain ⟨I, hI⟩ := exists_of_point k _ _ x.2.1 x.2.2.1 x.2.2.2
    exact ⟨I, Subtype.ext (funext fun j =>
      Prod.ext (hI j (vertex 0)).1 (hI j (vertex 0)).2)⟩

/-- Link with `Bordism.intervalBundles`. Functions on the extended `l`-simplex are the end points of
an `l`-simplex of that simplicial set, at level `k`, exactly when they are those of a family; the
simplex is then the only one. -/
theorem existsUnique_bundle_iff (a b : Fin (k + 1) → ExtSimplex l → ℝ) :
    (∃! f : (Bordism.intervalBundles.obj (.op (.mk k))).obj (.op (.mk l)),
      ∀ s j, f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j = (a j s, b j s)) ↔
        ∃ I : IntSimplex k l, I.a = a ∧ I.b = b := by
  constructor
  · intro h
    obtain ⟨ha, hb, hab, hma, hmb⟩ :=
      (ComplementaryLemmas.IntervalBundles.exists_bundle_iff a b).1 h.exists
    exact ⟨⟨a, b, ha, hb, hab, hma, hmb⟩, rfl, rfl⟩
  · rintro ⟨I, rfl, rfl⟩
    obtain ⟨f, hf⟩ := (ComplementaryLemmas.IntervalBundles.exists_bundle_iff I.a I.b).2
      ⟨I.smooth_a, I.smooth_b, I.lt, I.a_mono, I.b_mono⟩
    exact ⟨f, hf, fun g hg => ComplementaryLemmas.IntervalBundles.bundle_ext fun s j =>
      (hg s j).trans (hf s j).symm⟩

/-- The length of each interval is a smooth function of the parameter. -/
theorem isSmooth_length (I : IntSimplex k l) (j : Fin (k + 1)) :
    IsSmooth fun s => I.b j s - I.a j s :=
  (I.smooth_b j).sub (I.smooth_a j)

/-- The length of each interval is positive. -/
theorem length_pos (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    0 < I.b j s - I.a j s :=
  sub_pos.2 (I.lt j s)

/-- Along the line through the two vertices of the extended `1`-simplex, the end points are
smooth functions of the real parameter. -/
theorem contDiff_segment (I : IntSimplex k 1) (j : Fin (k + 1)) :
    (ContDiff ℝ ∞ fun t : ℝ => I.a j (segment t)) ∧ ContDiff ℝ ∞ fun t : ℝ => I.b j (segment t) :=
  ⟨(I.smooth_a j).comp_curve ExtSimplex.contDiff_segment,
    (I.smooth_b j).comp_curve ExtSimplex.contDiff_segment⟩

end IntSimplexSanity

end HigherBord
