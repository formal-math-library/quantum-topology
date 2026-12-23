/-
Isotopies of the triangles of an extended surface.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction

/-!
# Moving a triangle of a surface

The orientation of an extended surface is given by the charts of its positively oriented triangles.
Such a chart can be rotated in its triangle, and it can be turned through an edge into the next
triangle. Both movements are isotopies through embeddings.

## Main results

* `ComplementaryLemmas.PositiveCharts.isotopic_rotate`: the rotation in a triangle.
* `ComplementaryLemmas.PositiveCharts.isotopic_cross`: the turn through an edge.
-/

open ExtendedSurface Geometry Set Topology

noncomputable section

namespace ComplementaryLemmas.PositiveCharts

variable {Y : ExtendedSurface} {k : ℕ} {u : Fin k → EuclideanSpace ℝ (Fin Y.pl.N)}

/-- A convex combination of points of a face lies in its convex hull. -/
theorem sum_mem_convexHull {t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))} {w : Fin k → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hw : ∀ i, w i ≠ 0 → u i ∈ t) :
    ∑ i, w i • u i ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.pl.N))) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0) fun i _ h h' => h (by rw [h', zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi =>
    subset_convexHull ℝ _ (hw i (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_filter_of_ne fun i _ h => h, h1]

/-- The weights of a point with respect to different vertices are unique. -/
theorem weights_unique (hu : Function.Injective u) {t t' : Finset (EuclideanSpace ℝ (Fin Y.pl.N))}
    (ht : t ∈ Y.pl.complex.faces) (ht' : t' ∈ Y.pl.complex.faces) {w w' : Fin k → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h0' : ∀ i, 0 ≤ w' i) (h1 : ∑ i, w i = 1) (h1' : ∑ i, w' i = 1)
    (hw : ∀ i, w i ≠ 0 → u i ∈ t) (hw' : ∀ i, w' i ≠ 0 → u i ∈ t')
    (h : ∑ i, w i • u i = ∑ i, w' i • u i) : w = w' := by
  classical
  have key : ∀ {t : Finset (EuclideanSpace ℝ (Fin Y.pl.N))} {w : Fin k → ℝ}, ∑ i, w i = 1 →
      (∀ i, w i ≠ 0 → u i ∈ t) → DijkgraafWitten.Barycentric.IsWt t (∑ i, w i • u i)
        fun p => ∑ i, if u i = p then w i else 0 := fun {t w} h1 hw => by
    refine ⟨fun p hp => Finset.sum_eq_zero fun i _ => ?_, ?_, ?_⟩
    · split_ifs with hi
      · by_contra h
        exact hp (hi ▸ hw i h)
      · rfl
    · rw [Finset.sum_comm, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : w i = 0
      · simp [h]
      · rw [Finset.sum_ite_eq, if_pos (hw i h)]
    · simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : w i = 0
      · simp [h]
      · simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq, if_pos (hw i h)]
  have h2 := DijkgraafWitten.Barycentric.wt_unique Y.pl.complex ht ht' (sum_mem_convexHull h0 h1 hw)
    (h ▸ sum_mem_convexHull h0' h1' hw') (key h1 hw) (h ▸ key h1' hw')
  funext i
  simpa [hu.eq_iff] using congrFun h2 (u i)

/-- A family of triangles in an extended surface, given by the weights of their points, is an
isotopy. -/
theorem isotopic_of_weights (hu : Function.Injective u)
    {w : unitInterval → stdPLTriangle → Fin k → ℝ}
    (hw : ∀ i, Continuous fun q : unitInterval × stdPLTriangle => w q.1 q.2 i)
    (h0 : ∀ s x i, 0 ≤ w s x i) (h1 : ∀ s x, ∑ i, w s x i = 1)
    (ht : ∀ s x, ∃ t ∈ Y.pl.complex.faces, ∀ i, w s x i ≠ 0 → u i ∈ t)
    (hinj : ∀ s, Function.Injective (w s)) {c c' : C(stdPLTriangle, Y.carrier)}
    (hc : ∀ x, (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, w 0 x i • u i)
    (hc' : ∀ x, (Y.pl.homeo.symm (c' x) : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, w 1 x i • u i) :
    IsotopicThroughEmbeddings c c' := by
  have hK : ∀ s x, ∑ i, w s x i • u i ∈ Y.pl.complex.space := fun s x => by
    obtain ⟨t, h, h'⟩ := ht s x
    exact SimplicialComplex.mem_space_iff.2 ⟨t, h, sum_mem_convexHull (h0 s x) (h1 s x) h'⟩
  have hF : Continuous fun q : unitInterval × stdPLTriangle =>
      Y.pl.homeo ⟨∑ i, w q.1 q.2 i • u i, hK q.1 q.2⟩ :=
    Y.pl.homeo.continuous.comp (Continuous.subtype_mk
      (continuous_finsetSum _ fun i _ => (hw i).smul continuous_const) _)
  have : T2Space Y.carrier := (DijkgraafWitten.surfTop Y).2.1
  refine ⟨⟨_, hF⟩, fun s => ?_, fun x => ?_, fun x => ?_⟩
  · refine (Continuous.isClosedEmbedding (hF.comp (Continuous.prodMk_right s))
      fun x y hxy => hinj s ?_).isEmbedding
    obtain ⟨t, h, h'⟩ := ht s x
    obtain ⟨t', h₂, h₂'⟩ := ht s y
    exact weights_unique hu h h₂ (h0 s x) (h0 s y) (h1 s x) (h1 s y) h' h₂'
      (congrArg Subtype.val (Y.pl.homeo.injective hxy))
  · exact Y.pl.homeo.symm.injective (Subtype.ext (by simp [hc]))
  · exact Y.pl.homeo.symm.injective (Subtype.ext (by simp [hc']))

/-- The listing `v` of the vertices of a triangle gives the chart `c`. -/
def IsChart (v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)) (c : C(stdPLTriangle, Y.carrier)) :
    Prop :=
  ∀ x : stdPLTriangle, (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) =
    ∑ i, (x : Fin (2 + 1) → ℝ) i • v i

/-- The coordinates of the points of a triangle are continuous. -/
theorem continuous_coord (i : Fin (2 + 1)) :
    Continuous fun q : unitInterval × stdPLTriangle => q.2 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

/-- The coordinates of a point of a triangle have the sum `1`. -/
theorem coord_sum (x : stdPLTriangle) : x 0 + x 1 + x 2 = 1 := by
  rw [← Fin.sum_univ_three]
  exact x.2.2

/-- Points of a triangle with the same coordinates are equal. -/
theorem coord_ext {x y : stdPLTriangle} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y :=
  Subtype.ext (funext fun i => by fin_cases i; exacts [h0, h1, h2])

/-- A chart can be rotated in its triangle. -/
theorem isotopic_rotate {a p q : EuclideanSpace ℝ (Fin Y.pl.N)}
    (h : Y.pl.complex.IsOrderedFace (n := 2) ![a, p, q]) {c c' : C(stdPLTriangle, Y.carrier)}
    (hc : IsChart ![a, p, q] c) (hc' : IsChart ![p, q, a] c') : IsotopicThroughEmbeddings c c' := by
  have hx : ∀ (x : stdPLTriangle) i, 0 ≤ x i := fun x => x.2.1
  refine isotopic_of_weights (u := ![a, p, q]) h.1 (w := fun s x =>
    ![(1 - s) * x 0 + s * x 2, (1 - s) * x 1 + s * x 0, (1 - s) * x 2 + s * x 1])
    (fun i => ?_) (fun s x i => ?_) (fun s x => ?_)
    (fun s x => ⟨_, h.2, fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    (fun s x y hxy => ?_) (fun x => ?_) fun x => ?_
  · have h1 : Continuous fun q : unitInterval × stdPLTriangle => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 := continuous_coord
    fin_cases i
    · exact ((continuous_const.sub h1).mul (h2 0)).add (h1.mul (h2 2))
    · exact ((continuous_const.sub h1).mul (h2 1)).add (h1.mul (h2 0))
    · exact ((continuous_const.sub h1).mul (h2 2)).add (h1.mul (h2 1))
  · have h1 := s.2.1
    have h2 := sub_nonneg.2 s.2.2
    fin_cases i
    · exact add_nonneg (mul_nonneg h2 (hx x 0)) (mul_nonneg h1 (hx x 2))
    · exact add_nonneg (mul_nonneg h2 (hx x 1)) (mul_nonneg h1 (hx x 0))
    · exact add_nonneg (mul_nonneg h2 (hx x 2)) (mul_nonneg h1 (hx x 1))
  · rw [Fin.sum_univ_three]
    show (1 - (s : ℝ)) * x 0 + s * x 2 + ((1 - s) * x 1 + s * x 0) + ((1 - s) * x 2 + s * x 1) = 1
    linear_combination coord_sum x
  · have key : ∀ a b c : ℝ, (1 - s) * a + s * c = 0 → (1 - s) * b + s * a = 0 →
        (1 - s) * c + s * b = 0 → a = 0 := fun a b c h0 h1 h2 => by
      have h : (1 - 3 * (s : ℝ) + 3 * s ^ 2) * a = 0 := by
        linear_combination (1 - (s : ℝ)) ^ 2 * h0 - (1 - s) * s * h2 + s ^ 2 * h1
      exact (mul_eq_zero.1 h).resolve_left (by nlinarith [sq_nonneg (2 * (s : ℝ) - 1)])
    have e0 : (1 - (s : ℝ)) * x 0 + s * x 2 = (1 - s) * y 0 + s * y 2 := congrFun hxy 0
    have e1 : (1 - (s : ℝ)) * x 1 + s * x 0 = (1 - s) * y 1 + s * y 0 := congrFun hxy 1
    have e2 : (1 - (s : ℝ)) * x 2 + s * x 1 = (1 - s) * y 2 + s * y 1 := congrFun hxy 2
    exact coord_ext
      (sub_eq_zero.1 (key (x 0 - y 0) (x 1 - y 1) (x 2 - y 2) (by linear_combination e0)
        (by linear_combination e1) (by linear_combination e2)))
      (sub_eq_zero.1 (key (x 1 - y 1) (x 2 - y 2) (x 0 - y 0) (by linear_combination e1)
        (by linear_combination e2) (by linear_combination e0)))
      (sub_eq_zero.1 (key (x 2 - y 2) (x 0 - y 0) (x 1 - y 1) (by linear_combination e2)
        (by linear_combination e0) (by linear_combination e1)))
  · rw [hc x]
    simp [Fin.sum_univ_three]
  · rw [hc' x]
    simp [Fin.sum_univ_three]
    abel

/-- A chart can be turned through an edge into the next triangle. -/
theorem isotopic_cross {a b p q : EuclideanSpace ℝ (Fin Y.pl.N)}
    (ha : Y.pl.complex.IsOrderedFace (n := 2) ![a, p, q])
    (hb : Y.pl.complex.IsOrderedFace (n := 2) ![b, q, p]) (hab : a ≠ b)
    {c c' : C(stdPLTriangle, Y.carrier)} (hc : IsChart ![a, p, q] c) (hc' : IsChart ![b, q, p] c') :
    IsotopicThroughEmbeddings c c' := by
  have hu : Function.Injective ![a, b, p, q] := by
    have h1 : a ≠ p := fun h => absurd (@ha.1 0 1 h) (by decide)
    have h2 : a ≠ q := fun h => absurd (@ha.1 0 2 h) (by decide)
    have h3 : p ≠ q := fun h => absurd (@ha.1 1 2 h) (by decide)
    have h4 : b ≠ q := fun h => absurd (@hb.1 0 1 h) (by decide)
    have h5 : b ≠ p := fun h => absurd (@hb.1 0 2 h) (by decide)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hx : ∀ (x : stdPLTriangle) i, 0 ≤ x i := fun x => x.2.1
  let α (s : ℝ) : ℝ := 1 - 2 * s
  let β (s : ℝ) : ℝ := 1 - |1 - 2 * s|
  let T (s : ℝ) (x : stdPLTriangle) : ℝ := α s * x 0 - β s * (x 2 - x 1)
  let H (s : ℝ) (x : stdPLTriangle) : ℝ := α s * (x 2 - x 1) + β s * x 0
  have hTH : ∀ (s : unitInterval) x, |T s x| + |H s x| ≤ 1 := fun s x => by
    have hA : |1 - 2 * (s : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    have h1 : |T s x| ≤ |1 - 2 * (s : ℝ)| * x 0 + (1 - |1 - 2 * (s : ℝ)|) * |x 2 - x 1| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hx x 0), abs_of_nonneg (sub_nonneg.2 hA)]
    have h2 : |H s x| ≤ |1 - 2 * (s : ℝ)| * |x 2 - x 1| + (1 - |1 - 2 * (s : ℝ)|) * x 0 := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hx x 0), abs_of_nonneg (sub_nonneg.2 hA)]
    have h3 : |x 2 - x 1| ≤ x 1 + x 2 := abs_le.2 ⟨by linarith [hx x 2], by linarith [hx x 1]⟩
    linarith [coord_sum x]
  refine isotopic_of_weights (u := ![a, b, p, q]) hu (w := fun s x =>
    ![max (T s x) 0, max (-T s x) 0, (1 - |T s x| - H s x) / 2, (1 - |T s x| + H s x) / 2])
    (fun i => ?_) (fun s x i => ?_) (fun s x => ?_) (fun s x => ?_) (fun s x y hxy => ?_)
    (fun x => ?_) fun x => ?_
  · have h1 : Continuous fun q : unitInterval × stdPLTriangle => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 := continuous_coord
    have hα : Continuous fun q : unitInterval × stdPLTriangle => α q.1 :=
      continuous_const.sub (continuous_const.mul h1)
    have hβ : Continuous fun q : unitInterval × stdPLTriangle => β q.1 :=
      continuous_const.sub (continuous_const.sub (continuous_const.mul h1)).abs
    have hT : Continuous fun q : unitInterval × stdPLTriangle => T q.1 q.2 :=
      (hα.mul (h2 0)).sub (hβ.mul ((h2 2).sub (h2 1)))
    have hH : Continuous fun q : unitInterval × stdPLTriangle => H q.1 q.2 :=
      (hα.mul ((h2 2).sub (h2 1))).add (hβ.mul (h2 0))
    fin_cases i
    · exact hT.max continuous_const
    · exact hT.neg.max continuous_const
    · exact ((continuous_const.sub hT.abs).sub hH).div_const 2
    · exact ((continuous_const.sub hT.abs).add hH).div_const 2
  · have h := hTH s x
    have h1 := abs_le.1 (le_refl |H s x|)
    fin_cases i
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact div_nonneg (by linarith) two_pos.le
    · exact div_nonneg (by linarith) two_pos.le
  · rw [Fin.sum_univ_four]
    show max (T s x) 0 + max (-T s x) 0 + (1 - |T s x| - H s x) / 2 + (1 - |T s x| + H s x) / 2 = 1
    have := max_zero_add_max_neg_zero_eq_abs_self (T s x)
    linarith
  · rcases le_total 0 (T s x) with h | h
    · refine ⟨_, ha.2, fun i hi => ?_⟩
      fin_cases i
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      · exact absurd (max_eq_right (neg_nonpos.2 h)) hi
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 2)
    · refine ⟨_, hb.2, fun i hi => ?_⟩
      fin_cases i
      · exact absurd (max_eq_right h) hi
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 2)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  · have e0 : max (T s x) 0 = max (T s y) 0 := congrFun hxy 0
    have e1 : max (-T s x) 0 = max (-T s y) 0 := congrFun hxy 1
    have e2 : (1 - |T s x| - H s x) / 2 = (1 - |T s y| - H s y) / 2 := congrFun hxy 2
    have e3 : (1 - |T s x| + H s x) / 2 = (1 - |T s y| + H s y) / 2 := congrFun hxy 3
    have hT : T s x = T s y := by
      rw [← max_zero_sub_max_neg_zero_eq_self (T s x), e0, e1, max_zero_sub_max_neg_zero_eq_self]
    have hH : H s x = H s y := by linarith
    have h0 : α s ^ 2 + β s ^ 2 ≠ 0 := by
      have h1 : β s = 1 - |α s| := rfl
      rw [h1, ← sq_abs (α s)]
      nlinarith [sq_nonneg (2 * |α s| - 1)]
    have d0 : x 0 = y 0 := mul_left_cancel₀ h0 (by
      linear_combination (α s) * hT + (β s) * hH)
    have d1 : x 2 - x 1 = y 2 - y 1 := mul_left_cancel₀ h0 (by
      linear_combination (α s) * hH - (β s) * hT)
    have h1 := coord_sum x
    have h2 := coord_sum y
    exact coord_ext d0 (by linarith) (by linarith)
  · have hT : T 0 x = x 0 := by simp [T, α, β]
    have hH : H 0 x = x 2 - x 1 := by simp [H, α, β]
    have h := coord_sum x
    have h1 : (1 - x 0 - (x 2 - x 1)) / 2 = x 1 := by linarith
    have h2 : (1 - x 0 + (x 2 - x 1)) / 2 = x 2 := by linarith
    rw [hc x]
    simp only [Set.Icc.coe_zero, hT, hH, abs_of_nonneg (hx x 0), max_eq_left (hx x 0),
      max_eq_right (neg_nonpos.2 (hx x 0)), Fin.sum_univ_four, h1, h2]
    simp [Fin.sum_univ_three]
  · have hT : T 1 x = -x 0 := by norm_num [T, α, β]
    have hH : H 1 x = x 1 - x 2 := by norm_num [H, α, β]
    have h := coord_sum x
    have h1 : (1 - x 0 - (x 1 - x 2)) / 2 = x 2 := by linarith
    have h2 : (1 - x 0 + (x 1 - x 2)) / 2 = x 1 := by linarith
    rw [hc' x]
    simp only [Set.Icc.coe_one, hT, hH, abs_neg, abs_of_nonneg (hx x 0), neg_neg,
      max_eq_left (hx x 0), max_eq_right (neg_nonpos.2 (hx x 0)), Fin.sum_univ_four, h1, h2]
    simp [Fin.sum_univ_three]
    abel

end ComplementaryLemmas.PositiveCharts
