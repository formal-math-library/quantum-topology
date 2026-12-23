import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Lattice

/-!
# Geometry of extended simplices

Elementary facts on the extended simplex `|Δ^l|_e` as a topological space: the extended
`0`-simplex is a point, every extended simplex is path connected, the extended `1`-simplex is
parametrised by the real line, and the standard simplex is a retract of the extended simplex.

The extended horn is the union of the hyperplanes of the extended simplex `|Δ^(l+1)|_e` on which
one of the barycentric coordinates other than the `i`-th vanishes. The second part of the file
constructs a continuous retraction of the extended simplex onto it and deduces that continuous
maps given on all faces but one, agreeing on the overlaps, extend to the whole extended simplex:
the geometric input of the horn-filling property of extended singular complexes.

## Main results

* `HigherBord.ExtSimplex.hornRetract`: the retraction onto the extended horn.
* `HigherBord.ExtSimplex.exists_horn_filler`: the extension of compatible continuous maps.
-/

namespace HigherBord

namespace ExtSimplex

variable {l : ℕ}

/-- The extended simplex of dimension zero is a single point. -/
theorem eq_vertex_zero (s : ExtSimplex 0) : s = vertex 0 := by
  apply ext
  funext i
  have h := s.2
  rw [Fin.sum_univ_one] at h
  fin_cases i
  simpa [vertex] using h

/-- The extended simplex is a convex subset of `ℝ^(l+1)`. -/
theorem convex_carrier (l : ℕ) : Convex ℝ {x : Fin (l + 1) → ℝ | ∑ i, x i = 1} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy]
  linarith

/-- The extended simplex is path connected. -/
theorem pathConnectedSpace (l : ℕ) : PathConnectedSpace (ExtSimplex l) :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_carrier l).isPathConnected ⟨(vertex (0 : Fin (l + 1))).1, (vertex 0).2⟩)

/-- A continuous map from an extended simplex to a discrete space is constant. -/
theorem apply_eq_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (σ : C(ExtSimplex l, X)) (s t : ExtSimplex l) : σ s = σ t := by
  have := pathConnectedSpace l
  exact PreconnectedSpace.constant inferInstance σ.continuous

/-- The point of the extended `1`-simplex with barycentric coordinates `(1 - t, t)`; this
parametrises the extended `1`-simplex by the real line, the vertices `0` and `1` sitting at
the parameters `0` and `1`. -/
def edgePoint (t : ℝ) : ExtSimplex 1 :=
  ⟨![1 - t, t], by simp⟩

/-- The parametrisation of the extended `1`-simplex by the real line is continuous. -/
theorem continuous_edgePoint : Continuous edgePoint := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const.sub continuous_id
  · exact continuous_id

/-- The parameter `0` gives the vertex `0` of the extended `1`-simplex. -/
theorem edgePoint_zero : edgePoint 0 = vertex 0 := by
  apply ext
  funext i
  fin_cases i <;> simp [edgePoint, vertex]

/-- The parameter `1` gives the vertex `1` of the extended `1`-simplex. -/
theorem edgePoint_one : edgePoint 1 = vertex 1 := by
  apply ext
  funext i
  fin_cases i <;> simp [edgePoint, vertex]

/-- The inclusion of the standard simplex into the extended simplex. -/
def ofStdSimplex (x : stdSimplex ℝ (Fin (l + 1))) : ExtSimplex l :=
  ⟨x.1, x.2.2⟩

/-- The inclusion of the standard simplex into the extended simplex is continuous. -/
theorem continuous_ofStdSimplex : Continuous (ofStdSimplex (l := l)) :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The positive parts of the coordinates of a point of the extended simplex have positive sum. -/
theorem sum_max_zero_pos (s : ExtSimplex l) : 0 < ∑ j, max (s.1 j) 0 := by
  have h : ∑ j, s.1 j ≤ ∑ j, max (s.1 j) 0 :=
    Finset.sum_le_sum fun j _ => le_max_left _ _
  rw [s.2] at h
  linarith

/-- A continuous retraction of the extended simplex onto the standard simplex: the negative
coordinates are replaced by zero and the result is rescaled to have sum one. -/
noncomputable def toStdSimplex (s : ExtSimplex l) : stdSimplex ℝ (Fin (l + 1)) :=
  ⟨fun i => max (s.1 i) 0 / ∑ j, max (s.1 j) 0,
    fun i => div_nonneg (le_max_right _ _) (sum_max_zero_pos s).le, by
      show ∑ i, max (s.1 i) 0 / ∑ j, max (s.1 j) 0 = 1
      rw [← Finset.sum_div]
      exact div_self (sum_max_zero_pos s).ne'⟩

/-- The retraction of the extended simplex onto the standard simplex is continuous. -/
theorem continuous_toStdSimplex : Continuous (toStdSimplex (l := l)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hc : ∀ j : Fin (l + 1), Continuous fun s : ExtSimplex l => max (s.1 j) 0 := fun j =>
    ((continuous_apply j).comp continuous_subtype_val).max continuous_const
  exact (hc i).div (continuous_finsetSum _ fun j _ => hc j) fun s => (sum_max_zero_pos s).ne'

/-- The retraction `toStdSimplex` restricts to the identity on the standard simplex. -/
theorem toStdSimplex_ofStdSimplex (x : stdSimplex ℝ (Fin (l + 1))) :
    toStdSimplex (ofStdSimplex x) = x := by
  apply Subtype.ext
  funext i
  have h0 : ∀ j, max (x.1 j) 0 = x.1 j := fun j => max_eq_left (x.2.1 j)
  simp only [toStdSimplex, ofStdSimplex, h0, x.2.2, div_one]

/-- The inclusions of standard simplices into extended simplices commute with the maps induced
by maps of vertex sets. -/
theorem map_ofStdSimplex {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (x : stdSimplex ℝ (Fin (m + 1))) :
    map f (ofStdSimplex x) = ofStdSimplex (stdSimplex.map f x) := by
  apply ext
  funext j
  rw [map_val, pushforward_apply]
  simp only [ofStdSimplex, stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  rfl

/-! ### Extended horns are retracts of extended simplices -/

section Horn

variable {l m : ℕ}

/-- The coordinate of a pushforward along an injective map at an index in the image is the
corresponding coordinate of the original vector. -/
theorem pushforward_apply_of_injective {f : Fin (m + 1) → Fin (l + 1)}
    (hf : Function.Injective f) (x : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    pushforward f x (f a) = x a := by
  rw [pushforward_apply, Finset.sum_eq_single a]
  · intro b hb hba
    exact absurd (hf (Finset.mem_filter.1 hb).2) hba
  · intro h
    simp at h

/-- The coordinates of a pushforward at indices outside the image vanish. -/
theorem pushforward_apply_of_forall_ne {f : Fin (m + 1) → Fin (l + 1)} (x : Fin (m + 1) → ℝ)
    {c : Fin (l + 1)} (hc : ∀ a, f a ≠ c) : pushforward f x c = 0 := by
  rw [pushforward_apply]
  exact Finset.sum_eq_zero fun b hb => absurd (Finset.mem_filter.1 hb).2 (hc b)

/-- The pushforward along a self-map of the index set fixing the support of a vector fixes
that vector. -/
theorem pushforward_eq_self {h : Fin (l + 1) → Fin (l + 1)} {x : Fin (l + 1) → ℝ}
    (hx : ∀ k, x k ≠ 0 → h k = k) : pushforward h x = x := by
  funext c
  rw [pushforward_apply, Finset.sum_filter]
  have key : ∀ k ∈ Finset.univ, (if h k = c then x k else 0) = if k = c then x k else 0 := by
    intro k _
    by_cases hk : x k = 0
    · simp [hk]
    · rw [hx k hk]
  rw [Finset.sum_congr rfl key]
  simp

/-- The face map of extended simplices omitting the vertex `j` lands in the hyperplane where
the `j`-th coordinate vanishes. -/
theorem map_succAbove_val_self (j : Fin (l + 2)) (z : ExtSimplex l) :
    (map j.succAbove z).1 j = 0 :=
  pushforward_apply_of_forall_ne z.1 fun a => Fin.succAbove_ne j a

/-- The remaining coordinates of a point in the image of a face map are the coordinates of the
original point. -/
theorem map_succAbove_val_succAbove (j : Fin (l + 2)) (z : ExtSimplex l) (a : Fin (l + 1)) :
    (map j.succAbove z).1 (j.succAbove a) = z.1 a :=
  pushforward_apply_of_injective Fin.succAbove_right_injective z.1 a

/-- A continuous left inverse of the face map of extended simplices omitting the vertex `j`,
induced by a left inverse of the inclusion of vertex sets. -/
noncomputable def faceProj (j : Fin (l + 2)) : ExtSimplex (l + 1) → ExtSimplex l :=
  map (Function.invFun j.succAbove)

/-- The projection `faceProj j` is continuous. -/
theorem continuous_faceProj (j : Fin (l + 2)) : Continuous (faceProj (l := l) j) :=
  continuous_map _

/-- The projection `faceProj j` is a left inverse of the `j`-th face map. -/
theorem faceProj_map (j : Fin (l + 2)) (z : ExtSimplex l) :
    faceProj j (map j.succAbove z) = z := by
  unfold faceProj
  rw [← map_comp]
  have h : Function.invFun j.succAbove ∘ j.succAbove = id :=
    funext (Function.leftInverse_invFun Fin.succAbove_right_injective)
  rw [h, map_id]

/-- On the hyperplane where the `j`-th coordinate vanishes, the `j`-th face map is a right
inverse of `faceProj j`. -/
theorem map_faceProj (j : Fin (l + 2)) (y : ExtSimplex (l + 1)) (hy : y.1 j = 0) :
    map j.succAbove (faceProj j y) = y := by
  unfold faceProj
  rw [← map_comp]
  apply ext
  rw [map_val]
  apply pushforward_eq_self
  intro k hk
  have hkj : k ≠ j := by
    rintro rfl
    exact hk hy
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hkj
  simp only [Function.comp_apply]
  rw [Function.leftInverse_invFun Fin.succAbove_right_injective b]

/-- The real number `t` moved towards zero by the amount `c`, for `0 ≤ c ≤ |t|`. -/
def clip (t c : ℝ) : ℝ :=
  max (t - c) 0 - max (-t - c) 0

/-- Moving a real number towards zero by the amount zero does nothing. -/
theorem clip_zero (t : ℝ) : clip t 0 = t := by
  unfold clip
  rcases le_total 0 t with h | h
  · rw [sub_zero, sub_zero, max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [sub_zero, sub_zero, max_eq_right h, max_eq_left (by linarith)]
    ring

/-- Moving a real number towards zero by its absolute value gives zero. -/
theorem clip_abs (t : ℝ) : clip t |t| = 0 := by
  unfold clip
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- The function `clip` is jointly continuous. -/
theorem continuous_clip : Continuous fun p : ℝ × ℝ => clip p.1 p.2 := by
  unfold clip
  fun_prop

/-- The least absolute value of the coordinates of a vector other than the `i`-th. -/
def minAbs (i : Fin (l + 2)) (x : Fin (l + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin (l + 1) => |x (i.succAbove k)|

/-- The least absolute value of the coordinates other than the `i`-th is continuous. -/
theorem continuous_minAbs (i : Fin (l + 2)) : Continuous (minAbs i) := by
  unfold minAbs
  apply Continuous.finset_inf'_apply
  intro k _
  exact (continuous_apply _).abs

/-- If a coordinate other than the `i`-th vanishes, the least absolute value of the coordinates
other than the `i`-th is zero. -/
theorem minAbs_eq_zero {i j : Fin (l + 2)} (hj : j ≠ i) {x : Fin (l + 2) → ℝ} (h : x j = 0) :
    minAbs i x = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  apply le_antisymm
  · have h0 := Finset.inf'_le (fun k : Fin (l + 1) => |x (i.succAbove k)|) (Finset.mem_univ k)
    rw [h, abs_zero] at h0
    exact h0
  · exact (Finset.le_inf'_iff _ _).2 fun k _ => abs_nonneg _

/-- A retraction of the extended simplex onto the extended horn, the union of the hyperplanes
where a coordinate other than the `i`-th vanishes: every coordinate other than the `i`-th is
moved towards zero by the least of their absolute values, and the `i`-th coordinate is
adjusted so that the sum stays one. -/
noncomputable def hornRetract (i : Fin (l + 2)) (x : ExtSimplex (l + 1)) : ExtSimplex (l + 1) :=
  ⟨i.insertNth (1 - ∑ k, clip (x.1 (i.succAbove k)) (minAbs i x.1))
      (fun k => clip (x.1 (i.succAbove k)) (minAbs i x.1)), by
    rw [Fin.sum_univ_succAbove _ i]
    simp⟩

/-- The coordinates other than the `i`-th of the image of a point under `hornRetract i`. -/
theorem hornRetract_val_succAbove (i : Fin (l + 2)) (x : ExtSimplex (l + 1)) (k : Fin (l + 1)) :
    (hornRetract i x).1 (i.succAbove k) = clip (x.1 (i.succAbove k)) (minAbs i x.1) := by
  simp [hornRetract]

/-- The retraction onto the extended horn is continuous. -/
theorem continuous_hornRetract (i : Fin (l + 2)) : Continuous (hornRetract (l := l) i) := by
  have hm : Continuous fun x : ExtSimplex (l + 1) => minAbs i x.1 :=
    (continuous_minAbs i).comp continuous_subtype_val
  have hc : ∀ k : Fin (l + 1), Continuous fun x : ExtSimplex (l + 1) =>
      clip (x.1 (i.succAbove k)) (minAbs i x.1) := fun k =>
    continuous_clip.comp
      (((continuous_apply (i.succAbove k)).comp continuous_subtype_val).prodMk hm)
  refine Continuous.subtype_mk ?_ _
  refine Continuous.finInsertNth i ?_ ?_
  · exact continuous_const.sub (continuous_finsetSum _ fun k _ => hc k)
  · exact continuous_pi hc

/-- The retraction `hornRetract i` takes its values in the extended horn: some coordinate other
than the `i`-th of every image point vanishes. -/
theorem exists_hornRetract_eq_zero (i : Fin (l + 2)) (x : ExtSimplex (l + 1)) :
    ∃ k, (hornRetract i x).1 (i.succAbove k) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun k : Fin (l + 1) => |x.1 (i.succAbove k)|
  refine ⟨k, ?_⟩
  rw [hornRetract_val_succAbove]
  have : minAbs i x.1 = |x.1 (i.succAbove k)| := hk
  rw [this, clip_abs]

/-- The retraction `hornRetract i` fixes every point of the extended horn. -/
theorem hornRetract_eq_self {i j : Fin (l + 2)} (hj : j ≠ i) {x : ExtSimplex (l + 1)}
    (h : x.1 j = 0) : hornRetract i x = x := by
  have hm := minAbs_eq_zero hj h
  have hc : ∀ k, (hornRetract i x).1 (i.succAbove k) = x.1 (i.succAbove k) := fun k => by
    rw [hornRetract_val_succAbove, hm, clip_zero]
  apply ext
  funext c
  rcases eq_or_ne c i with rfl | hci
  · have h1 := (hornRetract c x).2
    have h2 := x.2
    rw [Fin.sum_univ_succAbove _ c] at h1 h2
    simp only [hc] at h1
    linarith
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hci
    exact hc k


/-- Continuous maps on the faces of the extended simplex other than the `i`-th which agree on
the overlaps of the corresponding hyperplanes extend to a continuous map on the whole extended
simplex. -/
theorem exists_horn_filler {X : Type*} [TopologicalSpace X] (i : Fin (l + 2))
    (σ : ∀ j : Fin (l + 2), j ≠ i → C(ExtSimplex l, X))
    (hσ : ∀ (j k : Fin (l + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : ExtSimplex (l + 1)),
      y.1 j = 0 → y.1 k = 0 → σ j hj (faceProj j y) = σ k hk (faceProj k y)) :
    ∃ τ : C(ExtSimplex (l + 1), X), ∀ (j : Fin (l + 2)) (hj : j ≠ i) (z : ExtSimplex l),
      τ (map j.succAbove z) = σ j hj z := by
  classical
  let K : ExtSimplex (l + 1) → Fin (l + 1) := fun x =>
    Classical.choose (exists_hornRetract_eq_zero i x)
  have hK : ∀ x, (hornRetract i x).1 (i.succAbove (K x)) = 0 := fun x =>
    Classical.choose_spec (exists_hornRetract_eq_zero i x)
  let g : ExtSimplex (l + 1) → X := fun x =>
    σ (i.succAbove (K x)) (Fin.succAbove_ne i _) (faceProj (i.succAbove (K x)) (hornRetract i x))
  have hg : ∀ (j : Fin (l + 2)) (hj : j ≠ i) (x : ExtSimplex (l + 1)),
      (hornRetract i x).1 j = 0 → g x = σ j hj (faceProj j (hornRetract i x)) := fun j hj x hx =>
    hσ _ _ _ hj _ (hK x) hx
  have hcont : Continuous g := by
    refine LocallyFinite.continuous (f := fun j : {j : Fin (l + 2) // j ≠ i} =>
      {x : ExtSimplex (l + 1) | (hornRetract i x).1 j.1 = 0}) (locallyFinite_of_finite _) ?_ ?_ ?_
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
      exact ⟨⟨i.succAbove (K x), Fin.succAbove_ne i _⟩, hK x⟩
    · intro j
      exact isClosed_eq ((continuous_apply j.1).comp
        (continuous_subtype_val.comp (continuous_hornRetract i))) continuous_const
    · intro j
      have hc : Continuous fun x => σ j.1 j.2 (faceProj j.1 (hornRetract i x)) :=
        (σ j.1 j.2).continuous.comp ((continuous_faceProj j.1).comp (continuous_hornRetract i))
      exact hc.continuousOn.congr fun x hx => hg j.1 j.2 x hx
  refine ⟨⟨g, hcont⟩, fun j hj z => ?_⟩
  have h0 := map_succAbove_val_self j z
  have hr : hornRetract i (map j.succAbove z) = map j.succAbove z := hornRetract_eq_self hj h0
  have := hg j hj (map j.succAbove z) (by rw [hr]; exact h0)
  rw [hr, faceProj_map] at this
  exact this

end Horn

end ExtSimplex

end HigherBord
