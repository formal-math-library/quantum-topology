/-
Coordinates of the level set in one simplex at a triangle of the shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelOrientation
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner

/-!
# The level set in a simplex at a triangle

Let the first three of the five listed vertices of a simplex be those of a triangle of the shadow
and the other two off it.  Two weights in the triangle and the share of the last vertex are then
coordinates of the level set: across the wall over the side of the first two vertices they go from
the piece of the triangle into the corner of the first, and they are positive for the level set
when the listing is positive.

## Main definitions

* `Canon.ShadowRow.sectionPoint`: the point with these coordinates;
* `Canon.ShadowRow.sectionFibre`: the segment of the fibre of the triangle in the simplex.

## Main results

* `Canon.ShadowRow.preservingAt_sectionPoint`: the coordinates are positive.
-/

open Set Filter Topology Function Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines
open Geometry.SimplicialComplex.Orientation (simplexPoint simplexPoint_eq_sum)
open HandleCalculus (hasSignedVolume_combination)
open scoped Matrix Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {k : Fin 5 → E} {u : R3}

/-- The weights of the point with the coordinates `u`. -/
def sectionWeight (u : R3) : Fin 5 → ℝ :=
  ![1 / 4 - u 0 / 8 - u 1 / 8, 1 / 8 + u 0 / 8, 1 / 8 + u 1 / 8, 1 / 2 - u 2, u 2]

/-- The point of the simplex with the coordinates `u`. -/
def sectionPoint (k : Fin 5 → E) (u : R3) : E :=
  ∑ i, sectionWeight u i • k i

/-- The point of the fibre with share `c` of the last vertex. -/
def sectionFibre (k : Fin 5 → E) (c : ℝ) : E :=
  sectionPoint k !₂[1 / 3, 1 / 3, c]

/-- The coordinates at which the first three weights are in range. -/
def sectionDomain : Set R3 :=
  {u | u 0 ∈ Ioo (0 : ℝ) (1 / 2) ∧ u 1 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ u 2 ∈ Ioo (0 : ℝ) (1 / 2) ∧
    2 * u 0 + u 1 < 1}

/-- The domain is open. -/
theorem isOpen_sectionDomain : IsOpen sectionDomain := by
  have h : ∀ i : Fin 3, Continuous fun u : R3 => u i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_Ioo.preimage (h 0)).inter ((isOpen_Ioo.preimage (h 1)).inter
    ((isOpen_Ioo.preimage (h 2)).inter
      (isOpen_lt (((h 0).const_mul 2).add (h 1)) continuous_const)))

/-- The weights add up to one. -/
theorem sum_sectionWeight (u : R3) : ∑ i, sectionWeight u i = 1 := by
  simp [Fin.sum_univ_five, sectionWeight]
  ring

/-- In the domain the weights are positive. -/
theorem sectionWeight_pos (hu : u ∈ sectionDomain) (i : Fin 5) : 0 < sectionWeight u i := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, -⟩ := hu
  fin_cases i <;> simp [sectionWeight] <;> linarith

omit [DecidableEq E] in
/-- The point is continuous in the coordinates. -/
theorem continuous_sectionPoint (k : Fin 5 → E) : Continuous (sectionPoint k) := by
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  fin_cases i <;> simp [sectionWeight] <;> fun_prop

variable (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hk : Injective k)
  (hσ : Finset.univ.image k ∈ K.faces) (hX : ∀ i, k i ∈ X ↔ (i : ℕ) < 3)

omit [DecidableEq E] in
theorem sectionPoint_eq (u : R3) :
    sectionPoint k u = ∑ i, sectionWeight u i • k i :=
  rfl

include hk hσ

/-- The weights of the point. -/
theorem bary_sectionPoint (hw : ∀ i, 0 ≤ sectionWeight u i) :
    sectionPoint k u ∈ convexHull ℝ ((Finset.univ.image k : Finset E) : Set E) ∧
      (∀ i, bary K (k i) (sectionPoint k u) = sectionWeight u i) ∧
      ∀ e, e ∉ range k → bary K e (sectionPoint k u) = 0 := by
  let w : E → ℝ := fun e => sectionWeight u (invFun k e)
  have hwk : ∀ i, w (k i) = sectionWeight u i := fun i => by
    simp only [w, leftInverse_invFun hk i]
  have hsum : ∑ e ∈ Finset.univ.image k, w e = 1 := by
    rw [Finset.sum_image hk.injOn, Finset.sum_congr rfl fun i _ => hwk i, sum_sectionWeight]
  have hpt : ∑ e ∈ Finset.univ.image k, w e • e = sectionPoint k u := by
    rw [Finset.sum_image hk.injOn]
    exact Finset.sum_congr rfl fun i _ => by rw [hwk]
  refine ⟨hpt ▸ (convex_convexHull ℝ _).sum_mem (fun e _ => hw _) hsum
    fun e he => subset_convexHull ℝ _ (Finset.mem_coe.2 he), fun i => ?_, fun e he => ?_⟩
  · rw [← hpt, bary_eq hσ (fun y _ => hw _) hsum, if_pos (by simp)]
    exact hwk i
  · rw [← hpt, bary_eq hσ (fun y _ => hw _) hsum, if_neg (by simpa using he)]

/-- The point determines the coordinates. -/
theorem injOn_sectionPoint : InjOn (sectionPoint k) {u | ∀ i, 0 ≤ sectionWeight u i} := by
  intro u hu u' hu' e
  have h : ∀ i, sectionWeight u i = sectionWeight u' i := fun i => by
    rw [← (bary_sectionPoint hk hσ hu).2.1 i, ← (bary_sectionPoint hk hσ hu').2.1 i, e]
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  simp [sectionWeight] at h1 h2 h4
  ext i
  fin_cases i <;> simp <;> linarith

include hX

/-- The point is on the level. -/
theorem sectionPoint_mem_levelSet (hw : ∀ i, 0 ≤ sectionWeight u i) :
    sectionPoint k u ∈ levelSet K X := by
  classical
  obtain ⟨hmem, hb, -⟩ := bary_sectionPoint hk hσ hw
  refine ⟨K.convexHull_subset_space hσ hmem, ?_⟩
  rw [weightIn_eq_sum hσ hmem, Finset.sum_filter, Finset.sum_image hk.injOn]
  simp [Fin.sum_univ_five, hb, hX, sectionWeight]
  ring

/-- The weights in the shadow at most one eighth are off the triangle. -/
theorem bary_le_of_notMem (hw : ∀ i, 0 ≤ sectionWeight u i) {e : E} (heX : e ∈ X)
    (he : e ∉ ({k 0, k 1, k 2} : Finset E)) : bary K e (sectionPoint k u) ≤ 1 / 8 := by
  rw [(bary_sectionPoint hk hσ hw).2.2 e ?_]
  · norm_num
  · rintro ⟨i, rfl⟩
    have := (hX i).1 heX
    fin_cases i <;> simp at this he

/-- On the side of the triangle the point is in its piece. -/
theorem sectionPoint_mem_levelPiece (hw : ∀ i, 0 ≤ sectionWeight u i)
    (hw3 : ∀ i : Fin 5, (i : ℕ) < 3 → 1 / 8 ≤ sectionWeight u i) :
    sectionPoint k u ∈ levelPiece K X {k 0, k 1, k 2} := by
  obtain ⟨-, hb, -⟩ := bary_sectionPoint hk hσ hw
  refine ⟨sectionPoint_mem_levelSet hk hσ hX hw, fun e he => ?_,
    fun e heX he => bary_le_of_notMem hk hσ hX hw heX he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> rw [hb] <;> exact hw3 _ (by decide)

/-- The point of the fibre. -/
theorem sectionFibre_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2)) :
    sectionFibre k c ∈ levelFibre K X {k 0, k 1, k 2} := by
  have hw : ∀ i, 0 ≤ sectionWeight (!₂[1 / 3, 1 / 3, c] : R3) i := fun i => by
    obtain ⟨h0, h1⟩ := hc
    fin_cases i <;> simp [sectionWeight] <;> linarith
  obtain ⟨-, hb, -⟩ := bary_sectionPoint hk hσ hw
  refine ⟨sectionPoint_mem_levelPiece hk hσ hX hw fun i hi => ?_, fun a ha b hb' => ?_⟩
  · fin_cases i <;> simp at hi <;> simp [sectionWeight] <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
    rcases ha with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      simp only [sectionFibre, hb] <;> simp [sectionWeight] <;> norm_num

omit hX in
/-- The segment of the fibre runs injectively. -/
theorem injOn_sectionFibre : InjOn (sectionFibre k) (Icc (0 : ℝ) (1 / 2)) := by
  intro c hc c' hc' e
  have hw : ∀ d ∈ Icc (0 : ℝ) (1 / 2), ∀ i, 0 ≤ sectionWeight (!₂[1 / 3, 1 / 3, d] : R3) i := by
    rintro d ⟨h0, h1⟩ i
    fin_cases i <;> simp [sectionWeight] <;> linarith
  simpa using congrArg (fun u : R3 => u 2) (injOn_sectionPoint hk hσ (hw c hc) (hw c' hc') e)

/-- On the near side of the wall the point is in the corner of the first vertex. -/
theorem sectionPoint_mem_cornerPiece (ht : ({k 0, k 1, k 2} : Finset E) ∈ (restrict K X).faces)
    (hu : u ∈ sectionDomain) (h1 : u 1 ≤ 0) :
    sectionPoint k u ∈ cornerPiece K X (k 0) := by
  have hw := fun i => (sectionWeight_pos hu i).le
  obtain ⟨-, hb, -⟩ := bary_sectionPoint hk hσ hw
  obtain ⟨⟨h0, h0'⟩, -, -, hsum⟩ := hu
  refine ⟨fun e heX => ?_, .inr ⟨{k 0, k 1}, ⟨(restrict K X).down_closed ht (by
      simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _), Finset.mem_insert_self _ _,
      Finset.card_pair fun e => absurd (hk e) (by decide)⟩, ?_⟩⟩
  · by_cases he : e ∈ ({k 0, k 1, k 2} : Finset E)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [hb, sectionWeight] <;> linarith
    · refine (bary_le_of_notMem hk hσ hX hw heX he).trans ?_
      simp [hb, sectionWeight]
      linarith
  · refine ⟨sectionPoint_mem_levelSet hk hσ hX hw, fun e he => ?_, fun e heX he => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [hb, sectionWeight] <;> linarith
    · by_cases he' : e = k 2
      · subst he'
        simp [hb, sectionWeight]
        linarith
      · exact bary_le_of_notMem hk hσ hX hw heX (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
          tauto)

/-- Beyond the wall the point is off the corner. -/
theorem sectionPoint_notMem_cornerPiece (hu : u ∈ sectionDomain) (h1 : 0 < u 1) :
    sectionPoint k u ∉ cornerPiece K X (k 0) := by
  have hw := fun i => (sectionWeight_pos hu i).le
  obtain ⟨-, hb, -⟩ := bary_sectionPoint hk hσ hw
  obtain ⟨⟨h0, h0'⟩, -, -, -⟩ := hu
  rintro ⟨-, h | ⟨e, ⟨-, hv, hec⟩, he⟩⟩
  · have := h.2.2 (k 2) ((hX 2).2 (by decide))
      (by simpa using fun e => absurd (hk e) (by decide))
    simp [hb, sectionWeight] at this
    linarith
  · have h2 : ∀ i : Fin 5, (i : ℕ) < 3 → k i ∈ e := fun i hi => by
      rcases eq_or_ne i 0 with rfl | hi0
      · exact hv
      · refine mem_of_lt_bary he ((hX i).2 hi) ?_
        rw [hb]
        fin_cases i <;> simp at hi hi0 <;> simp [sectionWeight] <;> linarith
    have := Finset.card_le_card (show ({k 0, k 1, k 2} : Finset E) ⊆ e by
      simp [Finset.insert_subset_iff, h2])
    rw [hec, Finset.card_insert_of_notMem (by simp [hk.eq_iff]),
      Finset.card_pair fun e => absurd (hk e) (by decide)] at this
    omega

omit hX in
/-- Over the triangle the coordinates give the place on the path and the point of the fibre. -/
theorem pathPlace_sectionPoint (hw : ∀ i, 0 ≤ sectionWeight u i) :
    pathPlace K {k 0, k 1, k 2} {k 0, k 1} {k 0, k 2} (sectionPoint k u) =
        1 / 2 + u 1 - u 0 ∧
      fibrePoint K {k 0, k 1, k 2} (sectionPoint k u) = sectionFibre k (u 2) := by
  obtain ⟨-, hb, -⟩ := bary_sectionPoint hk hσ hw
  have h01 : k 0 ≠ k 1 := fun e => absurd (hk e) (by decide)
  have h02 : k 0 ≠ k 2 := fun e => absurd (hk e) (by decide)
  have h12 : k 1 ≠ k 2 := fun e => absurd (hk e) (by decide)
  have hne : k 0 ∉ ({k 1, k 2} : Finset E) := by simp [h01, h02]
  have hc : (({k 0, k 1, k 2} : Finset E).card : ℝ) = 3 := by
    rw [Finset.card_insert_of_notMem hne, Finset.card_pair h12]
    norm_num
  have hm : meanWeight K {k 0, k 1, k 2} (sectionPoint k u) = 1 / 6 := by
    rw [meanWeight, hc, Finset.sum_insert hne, Finset.sum_pair h12, hb, hb, hb]
    simp [sectionWeight]
    ring
  refine ⟨?_, ?_⟩
  · simp only [pathPlace, pieceWeight, hm, hc, Finset.sum_pair h01, Finset.sum_pair h02, hb]
    simp [sectionWeight]
    ring
  · simp only [fibrePoint, hm, Finset.sum_insert hne, Finset.sum_pair h12, hb]
    simp [sectionFibre, sectionPoint_eq, Fin.sum_univ_five, sectionWeight]
    module

omit hk hσ hX in
/-- The determinant of the weights of a small tetrahedron with its apex at the first vertex. -/
theorem det_sectionRows (a b c d : ℝ) :
    Matrix.det !![1, 0, 0, 0, (0 : ℝ);
      1 / 4 - a / 8 - b / 8, 1 / 8 + a / 8, 1 / 8 + b / 8, 1 / 2 - c, c;
      1 / 4 - (a + d) / 8 - b / 8, 1 / 8 + (a + d) / 8, 1 / 8 + b / 8, 1 / 2 - c, c;
      1 / 4 - a / 8 - (b + d) / 8, 1 / 8 + a / 8, 1 / 8 + (b + d) / 8, 1 / 2 - c, c;
      1 / 4 - a / 8 - b / 8, 1 / 8 + a / 8, 1 / 8 + b / 8, 1 / 2 - (c + d), c + d] =
      d ^ 3 / 128 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

variable {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
  {Y : ClosedOrientedManifold 3} {Φ : levelSet K X ≃ₜ Y.carrier}

/-- **The coordinates are positive.** -/
theorem preservingAt_sectionPoint
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    {c₀ : ℝ} (hc : oW.HasSignedVolume k c₀) (hc₀ : 0 < c₀) {G : R3 → Y.carrier}
    (hG : ∀ u ∈ sectionDomain, ∀ z : levelSet K X, (z : E) = sectionPoint k u → G u = Φ z)
    (hu : u ∈ sectionDomain) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation G u := by
  classical
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 isOpen_sectionDomain u hu
  set δ : ℝ := ρ / 8
  have hδ : 0 < δ := by positivity
  set o : R3 := !₂[1 / 4, 1 / 4, 1 / 4]
  set A : R3 → R3 := fun y => u + δ • (y - o)
  have hA : ∀ y : R3, (∀ i, y i ∈ Icc (0 : ℝ) 1) → A y ∈ sectionDomain := fun y hy => hρU (by
    have hy' : ‖y - o‖ ≤ 3 := by
      rw [EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_sqrt (y := 9) ?_).trans ?_
      · rw [Fin.sum_univ_three]
        have : ∀ i : Fin 3, ‖(y - o) i‖ ^ 2 ≤ 1 := fun i => by
          obtain ⟨h0, h1⟩ := hy i
          have h' : |(y - o) i| ≤ 1 := by
            rw [abs_le]
            fin_cases i <;> simp [o] at h0 h1 ⊢ <;> constructor <;> linarith
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg ((y - o) i)]
        linarith [this 0, this 1, this 2]
      · rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have : δ * 8 = ρ := by simp [δ]
    nlinarith)
  let e : Fin 4 → R3 := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1]
  have he : ∀ j, A (e j) ∈ sectionDomain := fun j => hA _ fun i => by
    fin_cases j <;> fin_cases i <;> simp [e]
  let q : Fin 5 → E := Fin.cons (k 0) fun j => sectionPoint k (A (e j))
  let N : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of (Fin.cons ![1, 0, 0, 0, 0] fun j => sectionWeight (A (e j)))
  have hvol : oW.HasSignedVolume q (N.det * c₀) := by
    refine hasSignedVolume_combination hc (fun i j => ?_) (fun i => ?_) fun i => ?_
    · refine Fin.cases ?_ (fun i => ?_) i
      · fin_cases j <;> simp [N]
      · exact (sectionWeight_pos (he i) j).le
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [N, Fin.sum_univ_five]
      · simpa [N] using sum_sectionWeight (A (e i))
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [q, N, Fin.sum_univ_five]
      · simp [q, N, sectionPoint_eq]
  have hdet : N.det = δ ^ 3 / 128 := by
    have hN : N = !![1, 0, 0, 0, (0 : ℝ);
        1 / 4 - (A 0) 0 / 8 - (A 0) 1 / 8, 1 / 8 + (A 0) 0 / 8, 1 / 8 + (A 0) 1 / 8,
          1 / 2 - (A 0) 2, (A 0) 2;
        1 / 4 - ((A 0) 0 + δ) / 8 - (A 0) 1 / 8, 1 / 8 + ((A 0) 0 + δ) / 8, 1 / 8 + (A 0) 1 / 8,
          1 / 2 - (A 0) 2, (A 0) 2;
        1 / 4 - (A 0) 0 / 8 - ((A 0) 1 + δ) / 8, 1 / 8 + (A 0) 0 / 8, 1 / 8 + ((A 0) 1 + δ) / 8,
          1 / 2 - (A 0) 2, (A 0) 2;
        1 / 4 - (A 0) 0 / 8 - (A 0) 1 / 8, 1 / 8 + (A 0) 0 / 8, 1 / 8 + (A 0) 1 / 8,
          1 / 2 - ((A 0) 2 + δ), (A 0) 2 + δ] := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · fin_cases j <;> simp [N]
      · rw [show N i.succ j = sectionWeight (A (e i)) j from rfl]
        fin_cases i <;> fin_cases j <;> simp [e, A, sectionWeight] <;> ring
    rw [hN, det_sectionRows]
  have hσq : ∀ i, q i ∈ convexHull ℝ ((Finset.univ.image k : Finset E) : Set E) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact subset_convexHull ℝ _ (by simp [q])
    · simpa [q] using (bary_sectionPoint hk hσ fun i => (sectionWeight_pos (he j) i).le).1
  have hgt : 1 / 2 < weightIn K X (q 0) := by
    have h0 : ({k 0} : Finset E) ∈ K.faces :=
      K.down_closed hσ (by simp) (Finset.singleton_nonempty _)
    rw [show q 0 = k 0 from rfl, weightIn_eq_sum h0 (subset_convexHull ℝ _ (by simp)),
      Finset.filter_singleton, if_pos ((hX 0).2 (by decide)), Finset.sum_singleton, bary_self h0]
    norm_num
  have hsimp : ∀ y : R3, simplexPoint (fun i : Fin 4 => q i.succ) y = sectionPoint k (A y) := by
    intro y
    rw [simplexPoint_eq_sum]
    simp [q, e, Fin.sum_univ_succ, sectionPoint_eq, sectionWeight, A, o]
    module
  have hopen : ∀ y ∈ openCoords, A y ∈ sectionDomain := fun y hy => hA y fun i => by
    obtain ⟨h0, h1⟩ := hy
    rw [Fin.sum_univ_three] at h1
    refine ⟨(h0 i).le, ?_⟩
    have := h0 0; have := h0 1; have := h0 2
    fin_cases i <;> simp <;> linarith
  have hoc : o ∈ openCoords := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [o]
    · show (0 : ℝ) < 1 - ∑ i, o i
      simp [o, Fin.sum_univ_three]
      norm_num
  have hAo : A o = u := by simp [A]
  have hf : IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation
      (G ∘ A) o :=
    hflat _ hσ q _ hσq hvol (by rw [hdet]; positivity)
      (fun i => by simpa [q] using
        sectionPoint_mem_levelSet hk hσ hX fun j => (sectionWeight_pos (he i) j).le) hgt _
      (fun y hy z hz => hG _ (hopen y hy) z (hz.trans (hsimp y))) o hoc
  -- the change of coordinates is positive
  have hAd : HasFDerivAt A (δ • ContinuousLinearMap.id ℝ R3) o :=
    (((hasFDerivAt_id o).sub_const o).const_smul δ).const_add u
  have hAi : Injective A := fun a b h => by
    simpa [A, hδ.ne'] using h
  have hApos : IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (standardOrientation 3) A o := by
    refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      (by fun_prop : Continuous A).continuousOn hAi.injOn hAd.differentiableAt.mdifferentiableAt ?_
    rw [show differential (𝓡 3) (𝓡 3) A o = δ • ContinuousLinearMap.id ℝ R3 from
      hAd.hasMFDerivAt.mfderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp
    positivity
  have hGc : ContinuousOn G sectionDomain := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h' : Continuous fun y : sectionDomain => (⟨sectionPoint k y,
        sectionPoint_mem_levelSet hk hσ hX fun i => (sectionWeight_pos y.2 i).le⟩ : levelSet K X) :=
      Continuous.subtype_mk ((continuous_sectionPoint k).comp continuous_subtype_val) _
    exact (Φ.continuous.comp h').congr fun y => (hG y y.2 _ rfl).symm
  have hGi : InjOn G sectionDomain := fun a ha b hb h => by
    rw [hG a ha ⟨_, sectionPoint_mem_levelSet hk hσ hX fun i => (sectionWeight_pos ha i).le⟩ rfl,
      hG b hb ⟨_, sectionPoint_mem_levelSet hk hσ hX fun i => (sectionWeight_pos hb i).le⟩ rfl]
      at h
    exact injOn_sectionPoint hk hσ (fun i => (sectionWeight_pos ha i).le)
      (fun i => (sectionWeight_pos hb i).le) (congrArg Subtype.val (Φ.injective h))
  rw [← hAo]
  exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ o)
    (by fun_prop : Continuous A).continuousOn hAi.injOn isOpen_sectionDomain (hAo.symm ▸ hu)
    hGc hGi hApos).1 hf

end Canon.ShadowRow

end
