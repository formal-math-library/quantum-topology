/-
The lifts of the four tetrahedra of the Whitehead octahedron to hyperbolic space with its cusps.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Cusps
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Gluing
import Canon.Lemmas.Hyperbolic.Whitehead.Klein

/-!
# Lifts of the tetrahedra of the Whitehead octahedron

A point of one of the four tetrahedra that is not a vertex goes to the point with its Klein
coordinates in the placed octahedron, a vertex to the vertex of the placed octahedron. This is
continuous: near a vertex the height over the horoball coordinate of the vertex tends to infinity.

## Main definitions and results

* `FiniteTypeFoundations.Whitehead.vertexCusp`: the vertices of the placed octahedron.
* `FiniteTypeFoundations.Whitehead.octLift`: the lift of a tetrahedron.
-/

noncomputable section

open Matrix Complex Set Topology
open Hyperbolic hiding translation
open Hyperbolic.Picard Hyperbolic.Whitehead
open Hyperbolic.UpperHalfSpace (coords isOpenEmbedding_coords)
open Hyperbolic.IsBorromeanStructure (kleinCoord)
open scoped MatrixGroups OnePoint

namespace FiniteTypeFoundations.Whitehead

/-! ### The point with given Klein coordinates -/

/-- The third of the Klein coordinates of an inner point is less than `1`. -/
theorem one_sub_third_pos {k : Fin 3 → ℝ} (hk : ∑ j, k j ^ 2 < 1) : 0 < 1 - k 2 := by
  rw [Fin.sum_univ_three] at hk
  nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2 + 1)]

/-- The point of hyperbolic space with given Klein coordinates. -/
def kleinInv (k : Fin 3 → ℝ) (hk : ∑ j, k j ^ 2 < 1) : UpperHalfSpace :=
  UpperHalfSpace.mk ⟨k 0 / (1 - k 2), k 1 / (1 - k 2)⟩ (√(1 - ∑ j, k j ^ 2) / (1 - k 2))
    (div_pos (Real.sqrt_pos.2 (by linarith)) (one_sub_third_pos hk))

/-- It has these coordinates. -/
theorem kleinCoord_kleinInv {k : Fin 3 → ℝ} (hk : ∑ j, k j ^ 2 < 1) :
    kleinCoord (kleinInv k hk) = k := by
  obtain ⟨p, rfl⟩ := exists_kleinCoord_eq hk
  have hN := normSq_add_sq_pos p
  have hD : 1 - kleinCoord p 2 = 2 / (normSq p.z + p.t ^ 2 + 1) := by
    rw [kleinCoord_two]
    field_simp
    ring
  have e : kleinInv (kleinCoord p) hk = p := by
    refine UpperHalfSpace.ext ?_ ?_
    · rw [kleinInv, UpperHalfSpace.mk_z]
      apply Complex.ext
      · show kleinCoord p 0 / (1 - kleinCoord p 2) = p.z.re
        rw [hD, kleinCoord_zero]
        field_simp
      · show kleinCoord p 1 / (1 - kleinCoord p 2) = p.z.im
        rw [hD, kleinCoord_one]
        field_simp
    · rw [kleinInv, UpperHalfSpace.mk_t, one_sub_sum_sq_kleinCoord, hD,
        show 4 * p.t ^ 2 / (normSq p.z + p.t ^ 2 + 1) ^ 2 =
          (2 * p.t / (normSq p.z + p.t ^ 2 + 1)) ^ 2 by rw [div_pow]; ring,
        Real.sqrt_sq (by have := p.t_pos; positivity)]
      field_simp
  rw [e]

/-! ### The vertices of the placed octahedron -/

/-- Matrices that carry `∞` to the vertices of the placed octahedron. -/
def vertexMat : Fin 6 → SpecialLinearGroup (Fin 2) GaussianInt :=
  ![transl ⟨1, 1⟩ * invn, invn, transl ⟨0, 1⟩ * invn, transl 1 * invn, 1, baseTurn]

/-- The cusp of a vertex of the octahedron. -/
def vertexCls : Fin 6 → Fin 2 :=
  ![1, 1, 1, 1, 0, 0]

set_option maxRecDepth 100000 in
/-- Each vertex is a translate of the centre of its cusp. -/
theorem exists_cong_vertex : ∀ v : Fin 6, ∃ k : Fin 6,
    Cong (vertexMat v * (cuspMat (vertexCls v) * spinMat k)⁻¹) := by
  decide

/-- A matrix with vanishing lower left entry fixes `∞`. -/
theorem moebiusAtInfinity_toSL_infty {M : SpecialLinearGroup (Fin 2) GaussianInt}
    (h : M 1 0 = 0) : moebiusAtInfinity (toSL M) ∞ = ∞ :=
  OnePoint.smul_infty_eq_self_iff.2 (show toSL M 1 0 = 0 by rw [toSL_apply, h, map_zero])

/-- A vertex as a translate of the centre of its cusp. -/
theorem exists_vertex_eq (v : Fin 6) :
    ∃ A : SL(2, ℂ), moebius A ∈ model.Γ ∧
      moebiusAtInfinity (A * cuspChart (vertexCls v)) ∞ =
        moebiusAtInfinity (toSL (vertexMat v)) ∞ := by
  obtain ⟨k, hk⟩ := exists_cong_vertex v
  refine ⟨_, moebius_toSL_mem_group hk, ?_⟩
  conv_rhs => rw [← inv_mul_cancel_right (vertexMat v) (cuspMat (vertexCls v) * spinMat k)]
  rw [map_mul (Picard.toSL) _ (cuspMat (vertexCls v) * spinMat k), map_mul Picard.toSL (cuspMat _),
    ← mul_assoc, moebiusAtInfinity_mul _ (toSL (spinMat k)),
    moebiusAtInfinity_toSL_infty (spinMat_lower_left k)]
  rfl

/-- A vertex of the placed octahedron as a parabolic fixed point of the group. -/
def vertexCusp (v : Fin 6) :
    {p : OnePoint ℂ // IsParabolicFixedPoint Hyperbolic.Whitehead.group p} :=
  ⟨moebiusAtInfinity (toSL (vertexMat v)) ∞, by
    obtain ⟨A, hA, e⟩ := exists_vertex_eq v
    rw [← e]
    exact isCuspCoordinates.isParabolicFixedPoint_centre isOriented_model hA _⟩

/-- The distance of a point of the octahedron from a vertex, in a linear form. -/
def vertexGap (v : Fin 6) (k : Fin 3 → ℝ) : ℝ :=
  1 - ((signOf v : ℤ) : ℝ) * k (axisOf v)

set_option maxRecDepth 100000 in
/-- The first column of the matrix of a vertex. -/
theorem vertexMat_column : ∀ v, vertexMat v 0 0 = (![⟨1, 1⟩, 0, ⟨0, 1⟩, 1, 1, 1] : Fin 6 → _) v ∧
    vertexMat v 1 0 = (![1, 1, 1, 1, 0, ⟨1, -1⟩] : Fin 6 → GaussianInt) v := by
  decide

/-- The distance from a vertex and the denominator of its coordinate. -/
theorem vertexGap_mul (v : Fin 6) (p : UpperHalfSpace) :
    vertexGap v (kleinCoord p) * (normSq p.z + p.t ^ 2 + 1) =
      2 * UpperHalfSpace.denom (toSL (vertexMat v)⁻¹) (place p) := by
  have hN := normSq_add_sq_pos p
  have hre : (place p).z.re = (p.z.re - p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  have him : (place p).z.im = (p.z.re + p.z.im + 1) / 2 := by
    rw [place_apply_z]
    simp
    ring
  have hk : ∀ j, kleinCoord p j * (normSq p.z + p.t ^ 2 + 1) =
      ![2 * p.z.re, 2 * p.z.im, normSq p.z + p.t ^ 2 - 1] j := by
    intro j
    fin_cases j <;> simp [kleinCoord_zero, kleinCoord_one, kleinCoord_two] <;> field_simp
  rw [vertexGap, sub_mul, one_mul, mul_assoc, hk, denom_toSL, rowForm, (entry_inv_one _).1,
    (entry_inv_one _).2, (vertexMat_column v).1, (vertexMat_column v).2, place_apply_t_sq,
    normSq_apply p.z]
  fin_cases v <;>
    simp [signOf, axisOf, hre, him, GaussianInt.toComplex_def', normSq_apply] <;> ring

/-- **The height over the horoball coordinate of a vertex**, in Klein coordinates. -/
theorem height_sq (v : Fin 6) (p : UpperHalfSpace) :
    ((toSL (vertexMat v))⁻¹ • place p).t ^ 2 * (2 * vertexGap v (kleinCoord p) ^ 2) =
      1 - ∑ j, kleinCoord p j ^ 2 := by
  have hN := normSq_add_sq_pos p
  have hd := UpperHalfSpace.denom_pos (toSL (vertexMat v)⁻¹) (place p)
  have e := vertexGap_mul v p
  rw [← map_inv, UpperHalfSpace.smul_t, one_sub_sum_sq_kleinCoord, div_pow, place_apply_t_sq]
  generalize UpperHalfSpace.denom (toSL (vertexMat v)⁻¹) (place p) = d at e hd ⊢
  generalize vertexGap v (kleinCoord p) = g at e ⊢
  have hg : g = 2 * d / (normSq p.z + p.t ^ 2 + 1) := by
    rw [eq_div_iff (by linarith)]
    exact e
  rw [hg]
  field_simp
  ring

/-- Near a vertex the octahedron lies well inside the ball. -/
theorem gap_le (v : Fin 6) {k : Fin 3 → ℝ} (hk : ∑ j, |k j| ≤ 1) (hs : vertexGap v k ≤ 1 / 2) :
    vertexGap v k ≤ 1 - ∑ j, k j ^ 2 := by
  unfold vertexGap at hs ⊢
  rw [Fin.sum_univ_three] at hk ⊢
  have h0 := abs_nonneg (k 0)
  have h1 := abs_nonneg (k 1)
  have h2 := abs_nonneg (k 2)
  have s0 := sq_abs (k 0)
  have s1 := sq_abs (k 1)
  have s2 := sq_abs (k 2)
  have := le_abs_self (k 0)
  have := le_abs_self (k 1)
  have := le_abs_self (k 2)
  have := neg_abs_le (k 0)
  have := neg_abs_le (k 1)
  have := neg_abs_le (k 2)
  fin_cases v <;> simp [signOf, axisOf] at hs ⊢ <;> nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2,
    mul_nonneg h1 h2]

/-! ### The lifts -/

/-- A point of a tetrahedron that is not a vertex goes into hyperbolic space. -/
theorem sum_sq_kleinPoint_lt (t : Fin 4) {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ i, x ≠ stdSimplex.vertex i) : ∑ j, kleinPoint t x.1 j ^ 2 < 1 := by
  have hsum := x.2.2
  simp only [Fin.sum_univ_four] at hsum
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have h3 := x.2.1 3
  have hle : ∀ i, x.1 i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)).trans x.2.2.le
  have hlt : ∀ i, x.1 i < 1 := fun i => by
    refine lt_of_le_of_ne (hle i) fun e => hx i (Subtype.ext (funext fun j => ?_))
    have hj : ∀ j, j ≠ i → x.1 j = 0 := by
      intro j hj
      fin_cases i <;> fin_cases j <;> simp at hj e ⊢ <;> linarith
    rcases eq_or_ne j i with rfl | hne
    · simp [e]
    · simp [hj j hne, hne]
  have key : x.1 3 ^ 2 + x.1 2 ^ 2 + (x.1 0 - x.1 1) ^ 2 < 1 := by
    rcases h3.eq_or_lt with e | e
    · rcases h2.eq_or_lt with e' | e'
      · nlinarith [hlt 0, hlt 1]
      · nlinarith [hlt 2, mul_nonneg h0 h1]
    · nlinarith [hlt 3, mul_nonneg h0 h1, mul_nonneg h2 h2]
  fin_cases t <;> simp [kleinPoint, Fin.sum_univ_three] <;> linarith

/-- At a vertex the Klein coordinates are on the sphere. -/
theorem sum_sq_kleinPoint_vertex (t i : Fin 4) :
    ∑ j, kleinPoint t (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)).1 j ^ 2 = 1 := by
  show ∑ j, kleinPoint t (Pi.single i 1) j ^ 2 = 1
  rw [kleinPoint_single, Fin.sum_univ_three]
  rcases Int.units_eq_one_or (signOf (octVertex t i)) with e | e <;> rw [e] <;>
    generalize axisOf (octVertex t i) = a <;> fin_cases a <;> simp

/-- The vertex at a point on the sphere. -/
def topIndex (x : Fin 4 → ℝ) : Fin 4 :=
  if x 0 = 1 then 0 else if x 1 = 1 then 1 else if x 2 = 1 then 2 else 3

/-- The vertex at a vertex is this vertex. -/
theorem topIndex_vertex (i : Fin 4) : topIndex (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)).1 = i := by
  fin_cases i <;> simp [topIndex]

/-- The map of a tetrahedron into hyperbolic space with the vertices of the placed octahedron. -/
def octLiftFun (t : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    CuspidalHalfSpace Hyperbolic.Whitehead.group :=
  if h : ∑ j, kleinPoint t x.1 j ^ 2 < 1 then
    CuspidalHalfSpace.ofPoint (place (kleinInv _ h))
  else CuspidalHalfSpace.ofCusp (vertexCusp (octVertex t (topIndex x.1)))

/-- The value at a vertex. -/
theorem octLiftFun_vertex (t i : Fin 4) :
    octLiftFun t (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp (vertexCusp (octVertex t i)) := by
  rw [octLiftFun, dif_neg (by rw [sum_sq_kleinPoint_vertex]; norm_num), topIndex_vertex]

/-- The value elsewhere. -/
theorem octLiftFun_of_lt (t : Fin 4) (x : stdSimplex ℝ (Fin 4))
    (h : ∑ j, kleinPoint t x.1 j ^ 2 < 1) :
    octLiftFun t x = CuspidalHalfSpace.ofPoint (place (kleinInv _ h)) :=
  dif_pos h

/-- The Klein coordinates depend continuously on the point. -/
theorem continuous_kleinPoint (t : Fin 4) (j : Fin 3) :
    Continuous fun x : stdSimplex ℝ (Fin 4) => kleinPoint t x.1 j := by
  have c : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  fin_cases t <;> fin_cases j <;>
    first | exact c _ | exact (c _).neg | exact (c 0).sub (c 1)

/-- The lift is continuous. -/
theorem continuous_octLiftFun (t : Fin 4) : Continuous (octLiftFun t) := by
  have hk := continuous_kleinPoint t
  have hopen : IsOpen {x : stdSimplex ℝ (Fin 4) | ∑ j, kleinPoint t x.1 j ^ 2 < 1} :=
    isOpen_lt (continuous_finsetSum _ fun j _ => (hk j).pow 2) continuous_const
  let w : {x : stdSimplex ℝ (Fin 4) // ∑ j, kleinPoint t x.1 j ^ 2 < 1} → UpperHalfSpace :=
    fun x => place (kleinInv _ x.2)
  have hw : Continuous w := by
    refine place.continuous.comp (isOpenEmbedding_coords.isInducing.continuous_iff.2 ?_)
    have hne : ∀ x : {x : stdSimplex ℝ (Fin 4) // ∑ j, kleinPoint t x.1 j ^ 2 < 1},
        1 - kleinPoint t x.1.1 2 ≠ 0 := fun x => (one_sub_third_pos x.2).ne'
    have hk' : ∀ j, Continuous fun x : {x : stdSimplex ℝ (Fin 4) //
        ∑ j, kleinPoint t x.1 j ^ 2 < 1} => kleinPoint t x.1.1 j :=
      fun j => (hk j).comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((hk' 0).div (continuous_const.sub (hk' 2)) hne).prodMk
          ((hk' 1).div (continuous_const.sub (hk' 2)) hne))
    · exact (continuous_const.sub (continuous_finsetSum _ fun j _ => (hk' j).pow 2)).sqrt.div
        (continuous_const.sub (hk' 2)) hne
  refine ⟨fun U hU => isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  obtain ⟨hU₁, hU₂⟩ := CuspidalHalfSpace.isOpen_iff.1 hU
  by_cases h : ∀ i, x ≠ stdSimplex.vertex i
  · have hlt := sum_sq_kleinPoint_lt t h
    refine Filter.mem_of_superset ((hopen.isOpenMap_subtype_val _ (hU₁.preimage hw)).mem_nhds
      ⟨⟨x, hlt⟩, ?_, rfl⟩) ?_
    · rw [mem_preimage, octLiftFun_of_lt t x hlt] at hx
      exact hx
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_preimage, octLiftFun_of_lt t y.1 y.2]
      exact hy
  · push Not at h
    obtain ⟨i, rfl⟩ := h
    rw [mem_preimage, octLiftFun_vertex] at hx
    obtain ⟨A, hA, hAU⟩ := hU₂ _ hx
    obtain ⟨c, hc, hball⟩ := exists_horoball_eq_of_infty_eq
      (A := A) (B := toSL (vertexMat (octVertex t i))) hA
    have hpos : (0 : ℝ) < min (1 / 2) (1 / (2 * c ^ 2)) := by positivity
    have hs : Continuous fun y : stdSimplex ℝ (Fin 4) =>
        vertexGap (octVertex t i) (kleinPoint t y.1) :=
      continuous_const.sub (continuous_const.mul (hk _))
    have hgap : ∀ j, vertexGap (octVertex t i)
        (kleinPoint t (stdSimplex.vertex j : stdSimplex ℝ (Fin 4)).1) =
          if j = i then 0 else vertexGap (octVertex t i)
            (Pi.single (axisOf (octVertex t j)) ((signOf (octVertex t j) : ℤ) : ℝ)) := by
      intro j
      show vertexGap (octVertex t i) (kleinPoint t (Pi.single j 1)) = _
      rw [kleinPoint_single]
      split
      · subst j
        rcases Int.units_eq_one_or (signOf (octVertex t i)) with e | e <;>
          simp [vertexGap, e]
      · rfl
    have hfar : ∀ j, j ≠ i → 1 ≤ vertexGap (octVertex t i)
        (Pi.single (axisOf (octVertex t j)) ((signOf (octVertex t j) : ℤ) : ℝ)) := by
      intro j hj
      fin_cases t <;> fin_cases i <;> fin_cases j <;>
        simp [vertexGap, octVertex, axisOf, signOf, Pi.single, Function.update] at hj ⊢
    refine Filter.mem_of_superset ((isOpen_lt hs continuous_const).mem_nhds
      (show vertexGap _ _ < min (1 / 2) (1 / (2 * c ^ 2)) by
        rw [hgap, if_pos rfl]; exact hpos)) fun y hy => ?_
    change vertexGap _ _ < _ at hy
    by_cases hv : ∀ j, y ≠ stdSimplex.vertex j
    · have hlt := sum_sq_kleinPoint_lt t hv
      rw [mem_preimage, octLiftFun_of_lt t y hlt]
      refine hAU ?_
      rw [hball]
      refine ⟨(toSL (vertexMat (octVertex t i)))⁻¹ • place (kleinInv _ hlt), ?_,
        smul_inv_smul _ _⟩
      have hh := height_sq (octVertex t i) (kleinInv _ hlt)
      rw [kleinCoord_kleinInv] at hh
      set T := ((toSL (vertexMat (octVertex t i)))⁻¹ • place (kleinInv _ hlt)).t
      set s := vertexGap (octVertex t i) (kleinPoint t y.1)
      have hle : s ≤ 1 - ∑ j, kleinPoint t y.1 j ^ 2 :=
        gap_le _ (sum_abs_kleinPoint_le t y.2) (hy.le.trans (min_le_left _ _))
      have hs0 : 0 < s := by
        rcases lt_trichotomy s 0 with h | h | h
        · exfalso
          have h1 := sum_abs_kleinPoint_le t y.2
          have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (kleinPoint t y.1 j))
            (Finset.mem_univ (axisOf (octVertex t i)))
          have h3 : ((signOf (octVertex t i) : ℤ) : ℝ) * kleinPoint t y.1 (axisOf (octVertex t i)) ≤
              |kleinPoint t y.1 (axisOf (octVertex t i))| := by
            rcases Int.units_eq_one_or (signOf (octVertex t i)) with e | e <;>
              simp [e, le_abs_self, neg_le_abs]
          simp only [s, vertexGap] at h
          linarith
        · exfalso
          rw [h] at hh
          linarith
        · exact h
      have h2 : s * (2 * c ^ 2) < 1 := (lt_div_iff₀ (by positivity)).1
        (hy.trans_le (min_le_right _ _))
      show c < T
      have hT : 0 < T := UpperHalfSpace.t_pos _
      by_contra hcT
      have h4 : T ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hT.le (not_lt.1 hcT) 2
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg s), mul_lt_mul_of_pos_left h2 hs0]
    · push Not at hv
      obtain ⟨j, rfl⟩ := hv
      rw [hgap] at hy
      split at hy
      · subst j
        rw [mem_preimage, octLiftFun_vertex]
        exact hx
      · rename_i hj
        linarith [hfar j hj, hy.trans_le (min_le_left _ _)]

/-- **The lift of a tetrahedron.** -/
def octLift (t : Fin octGluing.numTet) :
    C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Hyperbolic.Whitehead.group) :=
  ⟨octLiftFun t, continuous_octLiftFun t⟩

end FiniteTypeFoundations.Whitehead

end
