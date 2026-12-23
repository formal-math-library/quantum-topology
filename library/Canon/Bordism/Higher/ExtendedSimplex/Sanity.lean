import Canon.Bordism.Higher.ExtendedSimplex
import Canon.Geometry.Manifold.ExtendedSimplexAtlas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Tests for extended simplices

The extended simplex contains the standard simplex, is strictly larger and is its affine span;
it is an affine space of dimension `l`; the induced maps send vertices to vertices, are affine,
and give the face inclusions and the degeneracy maps; smoothness is smoothness of a function of
`l` free coordinates, equivalently smoothness in every chart of the smooth structure
`ExtendedSimplex.smoothAtlas` that the hyperplane inherits from `ℝ^(l+1)`, and it is neither mere
continuity nor analyticity.
-/

namespace HigherBord

namespace ExtSimplexSanity

open scoped ContDiff

open ExtSimplex

/-- Every point of the standard simplex is a point of the extended simplex. -/
theorem stdSimplex_subset (l : ℕ) (x : Fin (l + 1) → ℝ) (hx : x ∈ stdSimplex ℝ (Fin (l + 1))) :
    ∃ s : ExtSimplex l, s.1 = x :=
  ⟨⟨x, hx.2⟩, rfl⟩

/-- A point of the extended simplex with non-negative coordinates lies in the standard
simplex. -/
theorem mem_stdSimplex_of_nonneg (l : ℕ) (s : ExtSimplex l) (h : ∀ i, 0 ≤ s.1 i) :
    s.1 ∈ stdSimplex ℝ (Fin (l + 1)) :=
  ⟨h, s.2⟩

/-- The extended simplex is strictly larger than the standard simplex: the point `(2, -1)` of
the extended `1`-simplex has a negative coordinate. -/
theorem exists_not_mem_stdSimplex :
    ∃ s : ExtSimplex 1, s.1 = ![2, -1] ∧ s.1 ∉ stdSimplex ℝ (Fin 2) := by
  refine ⟨⟨![2, -1], by rw [Fin.sum_univ_two]; norm_num⟩, rfl, fun h => ?_⟩
  have := h.1 1
  norm_num at this

/-- The extended simplex is the affine span of the standard simplex: a point of `ℝ^(l+1)` is a
point of the extended simplex exactly when it lies in the smallest affine subspace that contains
the standard simplex. -/
theorem exists_eq_iff_mem_affineSpan_stdSimplex (l : ℕ) (x : Fin (l + 1) → ℝ) :
    (∃ s : ExtSimplex l, s.1 = x) ↔ x ∈ affineSpan ℝ (stdSimplex ℝ (Fin (l + 1))) := by
  constructor
  · rintro ⟨s, rfl⟩
    have h1 := affineCombination_mem_affineSpan (k := ℝ) (s := Finset.univ) (w := s.1) s.2
      (fun i : Fin (l + 1) => (Pi.single i 1 : Fin (l + 1) → ℝ))
    rw [Finset.affineCombination_eq_linear_combination _ _ _ s.2] at h1
    have h2 : ∑ i, s.1 i • (Pi.single i 1 : Fin (l + 1) → ℝ) = s.1 := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2] at h1
    exact affineSpan_mono ℝ (Set.range_subset_iff.2 fun i => single_mem_stdSimplex ℝ i) h1
  · intro hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    refine affineSpan_induction (p := fun y : Fin (l + 1) → ℝ => ∑ i, y i = 1) hx
      (fun y hy => hy.2) fun c u v w hu hv hw => ?_
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hv, hw]
    ring

/-- The point `(1, 1)`, with coordinate sum two, is not in the extended `1`-simplex. -/
theorem one_one_not_mem : ¬ ∃ s : ExtSimplex 1, s.1 = ![1, 1] := by
  rintro ⟨s, hs⟩
  have h := s.2
  rw [hs, Fin.sum_univ_two] at h
  norm_num at h

/-- The origin is not a point of any extended simplex. -/
theorem zero_not_mem (l : ℕ) : ¬ ∃ s : ExtSimplex l, s.1 = 0 := by
  rintro ⟨s, hs⟩
  have h := s.2
  rw [hs] at h
  simp at h

/-- The extended `0`-simplex is a single point. -/
theorem subsingleton_zero (s t : ExtSimplex 0) : s = t := by
  apply Subtype.ext
  funext i
  have hs : s.1 0 = 1 := (Fin.sum_univ_one s.1).symm.trans s.2
  have ht : t.1 0 = 1 := (Fin.sum_univ_one t.1).symm.trans t.2
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi, hs, ht]

/-- The coordinates of the `i`-th vertex. -/
theorem vertex_val (l : ℕ) (i : Fin (l + 1)) : (vertex i).1 = Pi.single i 1 :=
  rfl

/-- The vertices of the extended `1`-simplex are `(1, 0)` and `(0, 1)`. -/
theorem vertex_one_zero : (vertex (0 : Fin 2)).1 = ![1, 0] ∧ (vertex (1 : Fin 2)).1 = ![0, 1] := by
  constructor <;>
  · funext i
    fin_cases i <;> rfl

/-- Distinct vertices are distinct points. -/
theorem vertex_injective (l : ℕ) : Function.Injective (vertex : Fin (l + 1) → ExtSimplex l) := by
  intro i j h
  have h' : (Pi.single i (1 : ℝ) : Fin (l + 1) → ℝ) = Pi.single j 1 := congrArg Subtype.val h
  by_contra hij
  have h1 := congrFun h' i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

/-- The extended simplex of dimension `l` is an affine space of dimension `l`: forgetting the
coordinate `x_0` is a bijection onto `ℝ^l`. -/
theorem bijective_tail (l : ℕ) :
    Function.Bijective (fun (s : ExtSimplex l) (i : Fin l) => s.1 i.succ) := by
  constructor
  · intro s t h
    apply Subtype.ext
    have hs := s.2
    have ht := t.2
    rw [Fin.sum_univ_succ] at hs ht
    have htail : ∀ i : Fin l, s.1 i.succ = t.1 i.succ := fun i => congrFun h i
    funext j
    refine Fin.cases ?_ htail j
    have : ∑ i : Fin l, s.1 i.succ = ∑ i : Fin l, t.1 i.succ :=
      Finset.sum_congr rfl fun i _ => htail i
    linarith
  · intro y
    refine ⟨⟨Fin.cons (1 - ∑ i, y i) y, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp
    · funext i
      simp

/-- The pushforward adds the coordinates over each fibre. -/
theorem pushforward_apply_fibre {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (x : Fin (m + 1) → ℝ)
    (j : Fin (l + 1)) : pushforward f x j = ∑ i with f i = j, x i := by
  simp [pushforward]

/-- The constant map to the vertex `1` sends the vertex `0` of the extended `1`-simplex to the
vertex `1`. -/
theorem map_const_vertex : map (fun _ : Fin 2 => (1 : Fin 2)) (vertex 0) = vertex 1 := by
  apply Subtype.ext
  funext j
  show pushforward _ _ j = _
  rw [pushforward_apply_fibre]
  fin_cases j <;> simp [vertex, Finset.filter_true_of_mem]

/-- The pushforward along the constant map to `1` of the vector `(3, 4)` is `(0, 7)`. -/
theorem pushforward_const_value :
    pushforward (fun _ : Fin 2 => (1 : Fin 2)) ![3, 4] = ![0, 7] := by
  funext j
  rw [pushforward_apply_fibre]
  fin_cases j
  · simp
  · simp [Fin.sum_univ_two]
    norm_num

/-- The pushforward along the swap of the two vertices exchanges the coordinates. -/
theorem pushforward_swap_value :
    pushforward (fun i : Fin 2 => 1 - i) ![3, 4] = ![4, 3] := by
  funext j
  rw [pushforward_apply_fibre]
  fin_cases j
  · have : (Finset.univ.filter fun i : Fin 2 => 1 - i = (0 : Fin 2)) = {1} := by decide
    show ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => 1 - i = (0 : Fin 2)),
      (![3, 4] : Fin 2 → ℝ) i = 4
    rw [this, Finset.sum_singleton]
    rfl
  · have : (Finset.univ.filter fun i : Fin 2 => 1 - i = (1 : Fin 2)) = {0} := by decide
    show ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => 1 - i = (1 : Fin 2)),
      (![3, 4] : Fin 2 → ℝ) i = 3
    rw [this, Finset.sum_singleton]
    rfl

/-- The induced map sends each vertex to the vertex with the image index. -/
theorem map_vertex_eq {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (m + 1)) :
    map f (vertex i) = vertex (f i) := by
  apply Subtype.ext
  funext j
  show pushforward f (Pi.single i 1) j = (Pi.single (f i) 1 : Fin (l + 1) → ℝ) j
  rw [pushforward_apply_fibre]
  by_cases h : f i = j
  · subst h
    rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hi
      simp at hi
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : f b = j := by simpa using hb
    have : b ≠ i := by
      rintro rfl
      exact h hb'
    simp [this]

/-- The induced maps are affine: they preserve affine combinations of two points. -/
theorem map_affine {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s t : ExtSimplex m) (c : ℝ) :
    (map f ⟨(1 - c) • s.1 + c • t.1, by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, s.2, t.2]⟩).1 =
      (1 - c) • (map f s).1 + c • (map f t).1 := by
  show pushforward f _ = (1 - c) • pushforward f s.1 + c • pushforward f t.1
  simp

/-- The map induced by the `j`-th face inclusion lands in the hyperplane `x_j = 0`. -/
theorem map_succAbove_apply (l : ℕ) (j : Fin (l + 2)) (s : ExtSimplex l) :
    (map (Fin.succAbove j) s).1 j = 0 := by
  show pushforward _ _ j = 0
  rw [pushforward_apply_fibre]
  apply Finset.sum_eq_zero
  intro i hi
  simp at hi

/-- The map induced by the `j`-th face inclusion keeps the other coordinates. -/
theorem map_succAbove_apply_succAbove (l : ℕ) (j : Fin (l + 2)) (s : ExtSimplex l)
    (i : Fin (l + 1)) : (map (Fin.succAbove j) s).1 (j.succAbove i) = s.1 i := by
  show pushforward _ _ _ = _
  rw [pushforward_apply_fibre, Finset.sum_eq_single i]
  · intro b hb hbi
    have hb' : j.succAbove b = j.succAbove i := by simpa using hb
    exact absurd (Fin.succAbove_right_injective hb') hbi
  · intro hi
    simp at hi

/-- The induced maps preserve the part of the extended simplex with non-negative coordinates,
the standard simplex. -/
theorem map_nonneg {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m)
    (h : ∀ i, 0 ≤ s.1 i) (j : Fin (l + 1)) : 0 ≤ (map f s).1 j := by
  show 0 ≤ pushforward f s.1 j
  rw [pushforward_apply_fibre]
  exact Finset.sum_nonneg fun i _ => h i

/-- Constant functions on an extended simplex are smooth. -/
theorem isSmooth_const_real (l : ℕ) (c : ℝ) : IsSmooth (fun _ : ExtSimplex l => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The coordinate functions on an extended simplex are smooth. -/
theorem isSmooth_coordinate (l : ℕ) (i : Fin (l + 1)) : IsSmooth (fun s : ExtSimplex l => s.1 i) :=
  ⟨fun x => x i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩

/-- The extended `1`-simplex is a line: the coordinate `x_1` is a smooth function on it that
is a bijection onto the real line. -/
theorem exists_isSmooth_bijective : ∃ g : ExtSimplex 1 → ℝ, IsSmooth g ∧ Function.Bijective g := by
  refine ⟨fun s => s.1 1, isSmooth_coordinate 1 1, fun s t h => ?_, fun y => ?_⟩
  · have hs := s.2
    have ht := t.2
    rw [Fin.sum_univ_two] at hs ht
    have h1 : s.1 1 = t.1 1 := h
    apply Subtype.ext
    funext i
    fin_cases i
    · show s.1 0 = t.1 0
      linarith
    · exact h1
  · exact ⟨⟨![1 - y, y], by rw [Fin.sum_univ_two]; simp⟩, rfl⟩

/-- A function on the extended `1`-simplex is smooth exactly when it is a smooth function of
the coordinate `x_1`. -/
theorem isSmooth_one_iff (g : ExtSimplex 1 → ℝ) :
    IsSmooth g ↔ ContDiff ℝ ∞ fun t : ℝ =>
      g ⟨![1 - t, t], by rw [Fin.sum_univ_two]; simp⟩ := by
  constructor
  · rintro ⟨G, hG, hGg⟩
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (![1 - t, t] : Fin 2 → ℝ) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact contDiff_const.sub contDiff_id
      · exact contDiff_id
    have h2 : ContDiff ℝ ∞ fun t : ℝ => G ![1 - t, t] := hG.comp h1
    have h3 : (fun t : ℝ => g ⟨![1 - t, t], by rw [Fin.sum_univ_two]; simp⟩) =
        fun t : ℝ => G ![1 - t, t] := by
      funext t
      exact (hGg ⟨![1 - t, t], by rw [Fin.sum_univ_two]; simp⟩).symm
    rw [h3]
    exact h2
  · intro h
    refine ⟨fun x => g ⟨![1 - x 1, x 1], by rw [Fin.sum_univ_two]; simp⟩,
      h.comp (contDiff_apply ℝ ℝ (1 : Fin 2)), fun s => ?_⟩
    show g _ = g s
    congr 1
    apply Subtype.ext
    funext i
    have hs := s.2
    rw [Fin.sum_univ_two] at hs
    fin_cases i
    · show 1 - s.1 1 = s.1 0
      linarith
    · rfl

/-- The absolute value of the coordinate `x_1` is not a smooth function on the extended
`1`-simplex. -/
theorem not_isSmooth_abs : ¬ IsSmooth (fun s : ExtSimplex 1 => |s.1 1|) := by
  rw [isSmooth_one_iff]
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have := (h.differentiable (by simp)).differentiableAt (x := (0 : ℝ))
    simpa using this
  exact not_differentiableAt_abs_zero h1

/-- The degeneracy `[2] → [1]` that identifies the first two vertices adds the first two
coordinates, negative ones included: the point `(2, -3, 2)` goes to `(-1, 2)`. -/
theorem map_degeneracy_value :
    (map ![(0 : Fin 2), 0, 1] ⟨![2, -3, 2], by simp [Fin.sum_univ_three]; norm_num⟩).1 =
      ![-1, 2] := by
  funext j
  show pushforward ![(0 : Fin 2), 0, 1] ![2, -3, 2] j = _
  rw [pushforward_apply_fibre, Finset.sum_filter, Fin.sum_univ_three]
  have h0 : (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) 2 = 1 := rfl
  rw [h0]
  have h2 : (![2, -3, 2] : Fin 3 → ℝ) 2 = 2 := rfl
  rw [h2]
  fin_cases j <;> norm_num

/-- The coordinates `x_1, …, x_l` are a global smooth chart of the extended simplex: they give a
homeomorphism onto `ℝ^l`, smooth with smooth inverse. So the extended simplex is the smooth
manifold `ℝ^l`, without boundary or corners. -/
theorem exists_globalChart (l : ℕ) :
    ∃ e : ExtSimplex l ≃ₜ (Fin l → ℝ), (∀ s i, e s i = s.1 i.succ) ∧
      IsSmooth (fun s => e s) ∧ ContDiff ℝ ∞ fun y => (e.symm y).1 := by
  have hmem : ∀ y : Fin l → ℝ,
      ∑ i, (Fin.cons (1 - ∑ i, y i) y : Fin (l + 1) → ℝ) i = 1 := fun y => by
    rw [Fin.sum_univ_succ]
    simp
  have hinv : ContDiff ℝ ∞ fun y : Fin l → ℝ =>
      (Fin.cons (1 - ∑ i, y i) y : Fin (l + 1) → ℝ) := by
    rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)
    · simp only [Fin.cons_succ]
      exact contDiff_apply ℝ ℝ j
  refine ⟨{ toFun := fun s i => s.1 i.succ
            invFun := fun y => ⟨Fin.cons (1 - ∑ i, y i) y, hmem y⟩
            left_inv := fun s => ?_
            right_inv := fun y => ?_
            continuous_toFun :=
              continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
            continuous_invFun := Continuous.subtype_mk hinv.continuous _ },
    fun _ _ => rfl, ⟨fun x i => x i.succ, contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ,
      fun _ => rfl⟩, hinv⟩
  · apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := s.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero]
      linarith
    · simp only [Fin.cons_succ]
  · funext i
    simp

/-- A map on the extended simplex is smooth exactly when it is smooth as a function of the
coordinates `x_1, …, x_l`. -/
theorem isSmooth_iff_contDiff {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ExtSimplex l → F) :
    IsSmooth g ↔ ∀ e : ExtSimplex l ≃ₜ (Fin l → ℝ), (∀ s i, e s i = s.1 i.succ) →
      ContDiff ℝ ∞ fun y => g (e.symm y) := by
  constructor
  · rintro ⟨G, hG, hGg⟩ e he
    obtain ⟨e', he', -, hsymm⟩ := exists_globalChart l
    have hee : e = e' := Homeomorph.ext fun s => funext fun i => (he s i).trans (he' s i).symm
    subst hee
    have h1 : (fun y => g (e.symm y)) = fun y => G (e.symm y).1 := funext fun y => (hGg _).symm
    rw [h1]
    exact hG.comp hsymm
  · intro h
    obtain ⟨e, he, -, -⟩ := exists_globalChart l
    refine ⟨fun x => g (e.symm fun i => x i.succ),
      (h e he).comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ), fun s => ?_⟩
    show g (e.symm fun i => s.1 i.succ) = g s
    rw [← funext (he s), e.symm_apply_apply]

/-- The smooth structure that the extended simplex inherits from `ℝ^(l+1)` is
`ExtendedSimplex.smoothAtlas l`: a map is smooth exactly when it is smooth in each of its
charts. -/
theorem isSmooth_iff_smoothAtlas {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ExtSimplex l → F) :
    IsSmooth g ↔
      ∀ e ∈ ExtendedSimplex.smoothAtlas l, ContDiffOn ℝ ∞ (fun y => g (e.symm y)) e.target := by
  constructor
  · rintro ⟨G, hG, hGg⟩ e he
    exact (hG.comp_contDiffOn he.1).congr fun y _ => (hGg _).symm
  · intro h
    obtain ⟨c, hc, -, hcsymm⟩ := exists_globalChart l
    let L := (EuclideanSpace.equiv (Fin l) ℝ).symm
    let e := (c.trans L.toHomeomorph).toOpenPartialHomeomorph
    have he : e ∈ ExtendedSimplex.smoothAtlas l := by
      refine ⟨(hcsymm.comp L.symm.contDiff).contDiffOn, Set.univ, fun x => L fun i => x i.succ,
        isOpen_univ, Set.subset_univ _,
        (L.contDiff.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ)).contDiffOn,
        fun s _ => ?_⟩
      show L (fun i => s.1 i.succ) = L (c s)
      rw [← funext (hc s)]
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin l) => g (e.symm y) :=
      contDiffOn_univ.1 (h e he)
    refine ⟨fun x => g (e.symm (L fun i => x i.succ)),
      h1.comp (L.contDiff.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ)), fun s => ?_⟩
    show g (e.symm (L fun i => s.1 i.succ)) = g s
    rw [← funext (hc s)]
    show g ((c.trans L.toHomeomorph).symm ((c.trans L.toHomeomorph) s)) = g s
    rw [Homeomorph.symm_apply_apply]

/-- The induced maps are smooth, so precomposition with them takes smooth maps to smooth maps:
smooth maps on extended simplices form a simplicial set. -/
theorem isSmooth_comp_map {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : ExtSimplex l → ℝ)
    (hg : IsSmooth g) : IsSmooth fun s => g (map f s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => G (pushforward f x), hG.comp (pushforward f).contDiff,
    fun s => hGg (map f s)⟩

/-- A smooth function of the coordinate `x_1` that is not analytic is a smooth function on the
extended `1`-simplex: `exp (-1 / x_1)` for `x_1 > 0` and `0` otherwise. -/
theorem isSmooth_expNegInvGlue : IsSmooth fun s : ExtSimplex 1 => expNegInvGlue (s.1 1) :=
  ⟨fun x => expNegInvGlue (x 1), expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2)),
    fun _ => rfl⟩

/-- The maps induced by maps of vertex sets are the maps `ExtendedSimplex.map` of the manifolds. -/
theorem extendedSimplex_map_eq {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    _root_.ExtendedSimplex.map f s = map f s := by
  apply Subtype.ext
  funext j
  simp only [_root_.ExtendedSimplex.map, map, pushforward, FunOnFinite.linearMap_apply_apply,
    ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply]

open scoped Manifold in
/-- The maps that are smooth in this sense are the smooth maps out of the manifold
`ExtendedSimplex l`, whose structure is given by the chart `ExtendedSimplex.chart l`. -/
theorem isSmooth_iff_contMDiff {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ExtSimplex l → F) :
    IsSmooth g ↔ ContMDiff (𝓡 l) 𝓘(ℝ, F) ∞ g := by
  let L : EuclideanSpace ℝ (Fin l) ≃L[ℝ] (Fin l → ℝ) := EuclideanSpace.equiv (Fin l) ℝ
  let c := _root_.ExtendedSimplex.chart l
  have hc : ContMDiff (𝓡 l) (𝓡 l) ∞ c := by
    intro t
    have h := contMDiffOn_chart (I := 𝓡 l) (n := ∞) (x := t)
    exact h.contMDiffAt (by simp [chartAt, ChartedSpace.chartAt])
  have hcs : ContMDiff (𝓡 l) (𝓡 l) ∞ c.symm := by
    intro y
    have h := contMDiffOn_chart_symm (I := 𝓡 l) (n := ∞) (x := c.symm y)
    exact (h.contMDiffAt (by simp [chartAt, ChartedSpace.chartAt])).congr_of_eventuallyEq (by rfl)
  rw [isSmooth_iff_contDiff]
  constructor
  · intro h
    have h1 := (h (c.trans L.toHomeomorph) fun _ _ => rfl).comp L.contDiff
    have h2 : g = (fun y => g ((c.trans L.toHomeomorph).symm y)) ∘ L ∘ c := by
      funext t
      exact congrArg g ((c.trans L.toHomeomorph).symm_apply_apply t).symm
    rw [h2]
    exact h1.contMDiff.comp hc
  · intro h e he
    have hee : e = c.trans L.toHomeomorph := Homeomorph.ext fun t => funext fun i => he t i
    subst hee
    exact ((h.comp hcs).contDiff).comp L.symm.contDiff

end ExtSimplexSanity

end HigherBord
