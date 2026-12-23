import Canon.Cluster.Scattering.Consistent
import Canon.Lemmas.Cluster.PathOrdered
import Canon.Lemmas.Cluster.PolyhedralCone

/-!
# The scattering diagram of one line in the plane

The scattering diagram `Cluster.lineDiagram` whose only wall is the line `x₁ = 0` of the plane,
with the wall function `1 + X`, for the exchange matrix of type `A₂`; the paths
`t ↦ (f t, t)`, their admissibility and their crossings; and the values of the wall-crossing
automorphism of the line on the monomial `z ^ (1, 0)`.

## Main statements

* `Cluster.lineDiagram_isAdmissiblePath`: the path `t ↦ (f t, t)` is admissible when `f` does
  not vanish at `0` and `1` and has only simple zeros.
* `Cluster.lineDiagram_isCrossingList`: its crossings are the zeros of `f`.
* `Cluster.coeff_lineWall_crossing`: crossing towards the negative side maps `z ^ (1, 0)` to
  `z ^ (1, 0) * (1 + X)`.
-/

open scoped ContDiff

namespace Cluster

open Matrix

/-- The exchange matrix `(0, -1; 1, 0)` of rank two, with both indices exchangeable. -/
def lineB : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, -1; 1, 0] i j

/-- The matrix of the line is injective on integer vectors. -/
theorem lineB_injective : Function.Injective lineB.mulVec := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [lineB, Matrix.mulVec, dotProduct] at h0 h1
  funext j
  obtain ⟨j, hj⟩ := j
  fin_cases j <;> assumption

/-- The first basis vector of `N`. -/
noncomputable def lineNormal : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ :=
  Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1

/-- The covector of the first basis vector is `(1, 0)`. -/
theorem wallNormal_lineNormal : wallNormal lineNormal = ![1, 0] := by
  funext i
  have h := wallNormal_coe lineNormal ⟨i, Finset.mem_univ i⟩
  rw [show wallNormal lineNormal i = (lineNormal ⟨i, Finset.mem_univ i⟩ : ℤ) from h]
  fin_cases i
  · simp [lineNormal]
  · simp [lineNormal]

/-- The first basis vector pairs with a point of the plane to its first coordinate. -/
theorem intPairing_lineNormal (x : Fin 2 → ℝ) : intPairing (wallNormal lineNormal) x = x 0 := by
  rw [wallNormal_lineNormal]
  simp [intPairing, dotProduct, Fin.sum_univ_two]

/-- The hyperplane of the first basis vector is the line `x₁ = 0`. -/
theorem mem_wallHyperplane_lineNormal (x : Fin 2 → ℝ) :
    x ∈ wallHyperplane lineNormal ↔ x 0 = 0 := by
  change intPairing (wallNormal lineNormal) x = 0 ↔ x 0 = 0
  rw [intPairing_lineNormal]

/-- The hyperplane of the first basis vector as a polyhedral cone without inequalities. -/
theorem wallHyperplane_lineNormal_eq :
    wallHyperplane lineNormal =
      {x : Fin 2 → ℝ | (Int.cast ∘ wallNormal lineNormal : Fin 2 → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ (∅ : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
  ext x
  simp [wallHyperplane, intPairing]

/-- The covector of the first basis vector is not zero. -/
theorem cast_wallNormal_lineNormal_ne_zero :
    (Int.cast ∘ wallNormal lineNormal : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [wallNormal_lineNormal] at h0
  simp at h0

/-- The wall of the line `x₁ = 0` of the plane, with the wall function `1 + X`. -/
noncomputable def lineWall : Wall lineB ℚ where
  support := wallHyperplane lineNormal
  normal := lineNormal
  series := 1 + PowerSeries.X
  skew := by unfold lineB; decide
  injective := lineB_injective
  normal_primitive := by
    have h := Finset.gcd_dvd (f := lineNormal)
      (Finset.mem_univ (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 2))))
    rw [show lineNormal ⟨0, Finset.mem_univ 0⟩ = 1 from Finsupp.single_eq_same] at h
    exact Nat.dvd_one.1 h
  series_constantCoeff := by simp
  support_polyhedral := ⟨∅, by simp⟩
  support_dim := by
    rw [wallHyperplane_lineNormal_eq]
    exact finrank_span_polyhedralCone cast_wallNormal_lineNormal_ne_zero ∅ (p := 0) (by simp)
      (by simp)

/-- A point lies on the wall of the line exactly when its first coordinate vanishes. -/
theorem mem_lineWall_support (x : Fin 2 → ℝ) : x ∈ lineWall.support ↔ x 0 = 0 :=
  mem_wallHyperplane_lineNormal x

/-- The wall of the line is non-trivial to the order one. -/
theorem lineWall_nontrivialAt_one : lineWall.NontrivialAt 1 := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · change 1 * lineNormal.degree ≤ 1
    simp [lineNormal]
  · change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0
    simp

/-- The scattering diagram whose only wall is the line `x₁ = 0` of the plane, with the wall
function `1 + X`. -/
noncomputable def lineDiagram : ScatteringDiagram lineB ℚ where
  walls := {lineWall}
  finite_nontrivialAt := fun _ => (Set.finite_singleton lineWall).subset fun _ hW => hW.1

/-- The diagram of the line has no singular point. -/
theorem lineDiagram_singularLocus : lineDiagram.singularLocus = ∅ := by
  have hdim := lineWall.support_dim
  have hfr : intrinsicFrontier ℝ lineWall.support = ∅ := by
    change intrinsicFrontier ℝ (wallHyperplane lineNormal) = ∅
    rw [wallHyperplane_lineNormal_eq, intrinsicFrontier_polyhedralCone _ ∅ (p := 0) (by simp)
      (by simp)]
    simp
  ext x
  simp only [ScatteringDiagram.singularLocus, lineDiagram, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, exists_eq_left, hfr, Set.mem_empty_iff_false, false_or,
    Set.inter_self, iff_false]
  rintro ⟨-, h⟩
  rw [Set.inter_self] at h
  omega

/-- The support of the diagram of the line is the line. -/
theorem mem_lineDiagram_support (x : Fin 2 → ℝ) : x ∈ lineDiagram.support ↔ x 0 = 0 := by
  simp [ScatteringDiagram.support, lineDiagram, mem_lineWall_support]

/-- The velocity of the path `t ↦ (f t, t)`. -/
theorem hasDerivAt_linePath {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (![f s, s] : Fin 2 → ℝ)) ![f' t, 1] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hd t
  · simpa using hasDerivAt_id' t

/-- The path `t ↦ (f t, t)` is admissible for the diagram of the line when `f` does not vanish
at `0` and at `1` and its zeros between them are simple. -/
theorem lineDiagram_isAdmissiblePath {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 ≠ 0) (h1 : f 1 ≠ 0)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 → f' t ≠ 0) :
    lineDiagram.IsAdmissiblePath fun t : ℝ => (![f t, t] : Fin 2 → ℝ) := by
  refine lineDiagram.isAdmissiblePath_of_hasDerivAt (γ' := fun t => ![f' t, 1]) ?_
    (hasDerivAt_linePath hd) ?_ ?_ ?_ ?_ ?_
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using hf
    · exact contDiff_id
  · intro t _ h
    have := congrFun h 1
    simp at this
  · intro t _
    rw [lineDiagram_singularLocus]
    exact Set.notMem_empty _
  · rw [mem_lineDiagram_support]
    simpa using h0
  · rw [mem_lineDiagram_support]
    simpa using h1
  · intro t ht W hW hsupp
    obtain rfl : W = lineWall := hW
    rw [mem_lineWall_support] at hsupp
    change intPairing (wallNormal lineNormal) _ ≠ 0
    rw [intPairing_lineNormal]
    simpa using hs t ht (by simpa using hsupp)

/-- The crossings of the path `t ↦ (f t, t)` with the line, to the order one, are the zeros of
`f` strictly between `0` and `1`. -/
theorem lineDiagram_isCrossingList {f : ℝ → ℝ} {ts : List ℝ} (hts : ts.Pairwise (· < ·))
    (h : ∀ t, t ∈ ts ↔ 0 < t ∧ t < 1 ∧ f t = 0) :
    lineDiagram.IsCrossingList (fun t : ℝ => (![f t, t] : Fin 2 → ℝ)) 1
      (ts.map fun t => (t, lineWall)) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · exact (hts.imp ne_of_lt).map _ fun a b hab hp => hab (congrArg Prod.fst hp)
  · exact (hts.imp le_of_lt).map _ fun a b hab => hab
  · rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h0, h1, hz⟩ := (h t).1 ht
      refine ⟨h0, h1, rfl, lineWall_nontrivialAt_one, ?_⟩
      change (![f t, t] : Fin 2 → ℝ) ∈ lineWall.support
      rw [mem_lineWall_support]
      simpa using hz
    · rintro ⟨h0, h1, hW, -, hsupp⟩
      obtain ⟨t, W⟩ := x
      obtain rfl : W = lineWall := hW
      change (![f t, t] : Fin 2 → ℝ) ∈ lineWall.support at hsupp
      rw [mem_lineWall_support] at hsupp
      exact ⟨t, (h t).2 ⟨h0, h1, by simpa using hsupp⟩, rfl⟩

/-- The composite of two classical crossings of the line is their product: the exponents
`p*(j • e₁) = (0, j)` that they add do not change the height `⟨e₁, m⟩`. -/
theorem crossingComp_lineWall (σ₂ σ₁ : SignType) :
    crossingComp lineB (lineWall.crossing 1 σ₂) (lineWall.crossing 1 σ₁) =
      fun m => lineWall.crossing 1 σ₁ m * lineWall.crossing 1 σ₂ m := by
  funext m
  ext ν
  rw [coeff_crossingComp, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : MvPowerSeries.coeff p.1 (lineWall.crossing 1 σ₁ m) = 0
  · rw [h0, zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := lineWall.exists_eq_nsmul_of_coeff_crossing_ne_zero 1 σ₁ m h0
  have hh : wallHeight lineWall.normal (m + wallExponent lineB p.1) =
      wallHeight lineWall.normal m := by
    rw [hj]
    change wallHeight lineNormal (m + wallExponent lineB (j • lineNormal)) =
      wallHeight lineNormal m
    unfold wallHeight
    rw [wallNormal_lineNormal]
    simp [wallExponent, lineB, lineNormal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Finsupp.single_apply]
  have hc : lineWall.crossing 1 σ₂ (m + wallExponent lineB p.1) = lineWall.crossing 1 σ₂ m := by
    unfold Wall.crossing
    rw [hh]
  rw [hc]

/-- The first basis vector is not zero. -/
theorem lineNormal_ne_zero : lineNormal ≠ 0 :=
  lineWall.normal_ne_zero'

/-- The first basis vector has degree one. -/
theorem degree_lineNormal : lineNormal.degree = 1 := by
  simp [lineNormal]

/-- The monomial `z ^ (1, 0)` has height one on the line. -/
theorem wallHeight_lineNormal : wallHeight lineNormal ![1, 0] = 1 := by
  unfold wallHeight
  rw [wallNormal_lineNormal]
  simp [dotProduct]

/-- Crossing the line towards its negative side maps `z ^ (1, 0)` to `z ^ (1, 0) * (1 + X)`. -/
theorem lineWall_crossing_neg_one :
    lineWall.crossing 1 (-1) ![1, 0] = 1 + MvPowerSeries.monomial lineNormal (1 : ℚ) := by
  have hu : IsUnit (1 + MvPowerSeries.monomial lineNormal (1 : ℚ)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
      if_neg lineNormal_ne_zero.symm, add_zero]
    exact isUnit_one
  have h := lineWall.crossing_one_of_series_eq rfl (U := hu.unit) hu.unit_spec (σ := -1)
    (by decide) ![1, 0]
  have he : -((-1 : SignType) : ℤ) * wallHeight lineWall.normal ![1, 0] = 1 := by
    change -((-1 : SignType) : ℤ) * wallHeight lineNormal ![1, 0] = 1
    rw [wallHeight_lineNormal]
    simp
  rw [he, zpow_one] at h
  rw [h, hu.unit_spec]

/-- The coefficient of `X` in the image of `z ^ (1, 0)` under the crossing of the line towards
its negative side is `1`. -/
theorem coeff_lineWall_crossing :
    MvPowerSeries.coeff lineNormal (lineWall.crossing 1 (-1) ![1, 0]) = 1 := by
  rw [lineWall_crossing_neg_one, map_add, MvPowerSeries.coeff_monomial_same,
    MvPowerSeries.coeff_one, if_neg lineNormal_ne_zero, zero_add]

/-- The coefficient of `X` in `(1 + X) ^ 2`, the image of `z ^ (1, 0)` under two crossings of
the line towards its negative side, is `2`. -/
theorem coeff_lineWall_crossing_mul_self :
    MvPowerSeries.coeff lineNormal
      (lineWall.crossing 1 (-1) ![1, 0] * lineWall.crossing 1 (-1) ![1, 0]) = 2 := by
  have h2 : lineNormal ≠ lineNormal + lineNormal := fun h =>
    lineNormal_ne_zero (by simpa using h)
  rw [lineWall_crossing_neg_one]
  have hexp : (1 + MvPowerSeries.monomial lineNormal (1 : ℚ)) *
      (1 + MvPowerSeries.monomial lineNormal (1 : ℚ)) =
      1 + MvPowerSeries.monomial lineNormal (1 : ℚ) + MvPowerSeries.monomial lineNormal (1 : ℚ) +
        MvPowerSeries.monomial (lineNormal + lineNormal) (1 : ℚ) := by
    rw [add_mul, one_mul, mul_add, mul_one, MvPowerSeries.monomial_mul_monomial, one_mul]
    ring
  rw [hexp, map_add, map_add, map_add, MvPowerSeries.coeff_monomial_same,
    MvPowerSeries.coeff_one, if_neg lineNormal_ne_zero, MvPowerSeries.coeff_monomial,
    if_neg h2]
  norm_num

/-- The coefficient of `X` in `1` is `0`. -/
theorem coeff_lineNormal_one :
    MvPowerSeries.coeff lineNormal (1 : MvPowerSeries (Finset.univ : Finset (Fin 2)) ℚ) = 0 := by
  rw [MvPowerSeries.coeff_one, if_neg lineNormal_ne_zero]

/-- The path `t ↦ (1 - 2 t, t)` from `(1, 0)` to `(-1, 1)`, which crosses the line `x₁ = 0` once,
at the time `1 / 2`, towards its negative side. -/
noncomputable def lineCrossPath : ℝ → Fin 2 → ℝ :=
  fun t => ![1 - 2 * t, t]

/-- The path `t ↦ (c, t)` from `(c, 0)` to `(c, 1)`, which does not meet the line `x₁ = 0` when
`c ≠ 0`. -/
noncomputable def lineStayPath (c : ℝ) : ℝ → Fin 2 → ℝ :=
  fun t => ![c, t]

/-- The path `t ↦ ((4 t - 1) (4 t - 3), t)` from `(3, 0)` to `(3, 1)`, which crosses the line
`x₁ = 0` at the time `1 / 4` towards its negative side and at the time `3 / 4` back. -/
noncomputable def lineReturnPath : ℝ → Fin 2 → ℝ :=
  fun t => ![(4 * t - 1) * (4 * t - 3), t]

/-- The function `s ↦ 1 - 2 s` has the derivative `-2` at every point. -/
theorem hasDerivAt_lineCross (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
  simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub 1

/-- The function `s ↦ (4 s - 1) (4 s - 3)` has the derivative `32 t - 16` at `t`. -/
theorem hasDerivAt_lineReturn (t : ℝ) :
    HasDerivAt (fun s : ℝ => (4 * s - 1) * (4 * s - 3)) (32 * t - 16) t := by
  have h1 : HasDerivAt (fun s : ℝ => 4 * s - 1) 4 t := by
    simpa using ((hasDerivAt_id' t).const_mul (4 : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => 4 * s - 3) 4 t := by
    simpa using ((hasDerivAt_id' t).const_mul (4 : ℝ)).sub_const 3
  have h := h1.mul h2
  have he : 4 * (4 * t - 3) + (4 * t - 1) * 4 = 32 * t - 16 := by ring
  rw [he] at h
  exact h

/-- The path `lineCrossPath` is admissible for the diagram of the line. -/
theorem lineDiagram_isAdmissiblePath_lineCrossPath :
    lineDiagram.IsAdmissiblePath lineCrossPath :=
  lineDiagram_isAdmissiblePath (f' := fun _ => -2) (by fun_prop) hasDerivAt_lineCross
    (by norm_num) (by norm_num) fun _ _ _ => by norm_num

/-- The path `lineStayPath c` is admissible for the diagram of the line when `c ≠ 0`. -/
theorem lineDiagram_isAdmissiblePath_lineStayPath {c : ℝ} (hc : c ≠ 0) :
    lineDiagram.IsAdmissiblePath (lineStayPath c) :=
  lineDiagram_isAdmissiblePath (f := fun _ => c) (f' := fun _ => 0) contDiff_const
    (fun t => hasDerivAt_const t c) hc hc fun _ _ h => absurd h hc

/-- The path `lineReturnPath` is admissible for the diagram of the line. -/
theorem lineDiagram_isAdmissiblePath_lineReturnPath :
    lineDiagram.IsAdmissiblePath lineReturnPath :=
  lineDiagram_isAdmissiblePath (f' := fun t => 32 * t - 16) (by fun_prop) hasDerivAt_lineReturn
    (by norm_num) (by norm_num) fun t _ h => by
      rcases mul_eq_zero.1 h with h | h
      · have ht : t = 1 / 4 := by linarith
        rw [ht]
        norm_num
      · have ht : t = 3 / 4 := by linarith
        rw [ht]
        norm_num

/-- The path `lineCrossPath` crosses the line once, at the time `1 / 2`. -/
theorem lineDiagram_isCrossingList_lineCrossPath :
    lineDiagram.IsCrossingList lineCrossPath 1 [(1 / 2, lineWall)] :=
  lineDiagram_isCrossingList (f := fun s => 1 - 2 * s) (ts := [1 / 2]) (List.pairwise_singleton _ _)
    fun t => by
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        norm_num
      · rintro ⟨-, -, h⟩
        linarith

/-- The path `lineStayPath c` does not cross the line when `c ≠ 0`. -/
theorem lineDiagram_isCrossingList_lineStayPath {c : ℝ} (hc : c ≠ 0) :
    lineDiagram.IsCrossingList (lineStayPath c) 1 [] :=
  lineDiagram_isCrossingList (f := fun _ => c) (ts := []) List.Pairwise.nil fun t => by
    simp [hc]

/-- The path `lineReturnPath` crosses the line twice, at the times `1 / 4` and `3 / 4`. -/
theorem lineDiagram_isCrossingList_lineReturnPath :
    lineDiagram.IsCrossingList lineReturnPath 1 [(1 / 4, lineWall), (3 / 4, lineWall)] :=
  lineDiagram_isCrossingList (f := fun s => (4 * s - 1) * (4 * s - 3)) (ts := [1 / 4, 3 / 4])
    (by simp; norm_num) fun t => by
      rw [List.mem_cons, List.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> norm_num
      · rintro ⟨-, -, h⟩
        rcases mul_eq_zero.1 h with h | h
        · left
          linarith
        · right
          linarith

/-- The sign of the velocity of the path `t ↦ (f t, t)` on the normal of the line is the sign of
the derivative of `f`. -/
theorem sign_intPairing_deriv_linePath {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    SignType.sign (intPairing (wallNormal lineWall.normal)
      (deriv (fun s : ℝ => (![f s, s] : Fin 2 → ℝ)) t)) = SignType.sign (f' t) := by
  rw [(hasDerivAt_linePath hd t).deriv]
  change SignType.sign (intPairing (wallNormal lineNormal) ![f' t, 1]) = _
  rw [intPairing_lineNormal]
  simp

/-- The path-ordered product along `lineCrossPath` is the crossing of the line towards its
negative side. -/
theorem pathOrderedProduct_lineCrossPath :
    pathOrderedProduct 1 lineCrossPath [((1 / 2 : ℝ), lineWall)] = lineWall.crossing 1 (-1) := by
  rw [pathOrderedProduct_cons, pathOrderedProduct_nil, crossingComp_one_left]
  change lineWall.crossing 1 (SignType.sign (intPairing (wallNormal lineWall.normal)
    (deriv (fun s : ℝ => (![1 - 2 * s, s] : Fin 2 → ℝ)) (1 / 2)))) = _
  rw [sign_intPairing_deriv_linePath hasDerivAt_lineCross]
  congr 1
  simp

/-- The path-ordered product along `lineReturnPath` is the crossing of the line towards its
negative side followed by the crossing back. -/
theorem pathOrderedProduct_lineReturnPath :
    pathOrderedProduct 1 lineReturnPath [((1 / 4 : ℝ), lineWall), (3 / 4, lineWall)] =
      crossingComp lineB (lineWall.crossing 1 1) (lineWall.crossing 1 (-1)) := by
  rw [pathOrderedProduct_cons, pathOrderedProduct_cons, pathOrderedProduct_nil,
    crossingComp_one_left]
  change crossingComp lineB
    (lineWall.crossing 1 (SignType.sign (intPairing (wallNormal lineWall.normal)
      (deriv (fun s : ℝ => (![(4 * s - 1) * (4 * s - 3), s] : Fin 2 → ℝ)) (3 / 4)))))
    (lineWall.crossing 1 (SignType.sign (intPairing (wallNormal lineWall.normal)
      (deriv (fun s : ℝ => (![(4 * s - 1) * (4 * s - 3), s] : Fin 2 → ℝ)) (1 / 4))))) = _
  rw [sign_intPairing_deriv_linePath hasDerivAt_lineReturn,
    sign_intPairing_deriv_linePath hasDerivAt_lineReturn]
  have h1 : SignType.sign (32 * (3 / 4 : ℝ) - 16) = 1 := by
    rw [sign_eq_one_iff]
    norm_num
  have h2 : SignType.sign (32 * (1 / 4 : ℝ) - 16) = -1 := by
    rw [sign_eq_neg_one_iff]
    norm_num
  rw [h1, h2]

/-- Crossing the line towards its negative side and back is the identity. -/
theorem crossingComp_lineWall_crossing :
    crossingComp lineB (lineWall.crossing 1 1) (lineWall.crossing 1 (-1)) = fun _ => 1 := by
  have h := lineWall.crossingComp_crossing_neg 1 (σ := -1) (by decide)
  rwa [neg_neg] at h

end Cluster
