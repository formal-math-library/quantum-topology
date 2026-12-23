/-
Tests for closed curves that meet surfaces with the same parity.
-/
import Canon.InstantonFloer.Admissible.Models.BallCrossings
import Canon.InstantonFloer.Admissible.Sutured.Sanity
import Canon.InstantonFloer.Admissible.SuturedMonopole
import Canon.Lemmas.InstantonFloer.Admissible.ParityClass
import Canon.Lemmas.FurtherNotions.ProjectiveCrossing

/-!
# Tests for closed curves that meet surfaces with the same parity

For related curves every parametrisation gives the same parity, and a closed surface transverse to
them crosses them finitely often.  The relation is symmetric, a closed curve is related to itself,
and the relation restricts to smaller pieces.  In two closures of a sutured manifold links are
related exactly if their dual classes modulo two restrict to one class of it.  Closed curves that
miss the piece are related, so standard curves of two closures are.  In the closure of the ball on
the 3-torus a curve through the ball is related to the standard one.  In space the unit circle is
related to the empty curve, though a sphere crosses it twice.  In the 3-torus a circle factor is not
related to the empty curve, as a torus crosses it once, nor is a line in projective space, as a
projective plane crosses it once.  Points are no closed curves, and a map with a jump is excluded,
as is one that is only once continuously differentiable.
-/

noncomputable section

namespace InstantonFloer.Admissible.SameParitySanity

open scoped Manifold ContDiff
open Set Topology
open Manifold (FlatTorus)
open FurtherNotions FurtherNotions.CurveCrossing

/-! ### Properties -/

section General

variable {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [TopologicalSpace H] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {H' : Type*} [TopologicalSpace H'] {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  [IsManifold J ∞ M] [IsManifold I ∞ Y] [IsManifold I' ∞ Y'] {j : M → Y} {j' : M → Y'} {w : Set Y}
  {w' : Set Y'} {n n' : ℕ}

/-- For related curves every parametrisation gives the parity, and it is one of finite numbers: a
closed surface that is transverse to both crosses each finitely often. -/
theorem finite_and_modEq_of_meetSurfacesWithSameParity {L : Knot.Link I Y n}
    {L' : Knot.Link I' Y' n'} (h : MeetSurfacesWithSameParity J I I' j L.carrier j' L'.carrier)
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] (f : C^∞⟮𝓡 2, F; J, M⟯)
    (hf : range f ⊆ J.interior M)
    (ht : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I (j ∘ f) (L k))
    (ht' : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I' (j' ∘ f) (L' k)) :
    ((j ∘ f) ⁻¹' L.carrier).Finite ∧ ((j' ∘ f) ⁻¹' L'.carrier).Finite ∧
      ((j ∘ f) ⁻¹' L.carrier).ncard ≡ ((j' ∘ f) ⁻¹' L'.carrier).ncard [MOD 2] := by
  obtain ⟨hj, hj', m, m', K, K', hK, hK', h⟩ := h
  refine ⟨finite_preimage_carrier (hj.comp_contMDiff f.contMDiff fun x => hf ⟨x, rfl⟩) ht,
    finite_preimage_carrier (hj'.comp_contMDiff f.contMDiff fun x => hf ⟨x, rfl⟩) ht', ?_⟩
  have h1 := Nat.even_iff.1
    (h F f hf (transverse_of_carrier_eq hK.symm ht) (transverse_of_carrier_eq hK'.symm ht'))
  rw [Nat.ModEq]
  omega

/-- A closed curve has the same parity as itself. -/
theorem meetSurfacesWithSameParity_self (hj : ContMDiffOn J I ∞ j (J.interior M))
    (L : Knot.Link I Y n) : MeetSurfacesWithSameParity J I I j L.carrier j L.carrier :=
  ⟨hj, hj, n, n, L, L, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl⟩⟩

/-- The relation is symmetric. -/
theorem meetSurfacesWithSameParity_symm (h : MeetSurfacesWithSameParity J I I' j w j' w') :
    MeetSurfacesWithSameParity J I' I j' w' j w := by
  obtain ⟨hj, hj', n, n', L, L', hL, hL', h⟩ := h
  refine ⟨hj', hj, n', n, L', L, hL', hL, fun F _ _ _ _ _ f hf h₁ h₂ => ?_⟩
  rw [Nat.add_comm]
  exact h F f hf h₂ h₁

/-- The relation restricts to a smaller piece. -/
theorem meetSurfacesWithSameParity_comp {HN : Type*} [TopologicalSpace HN] {N : Type*}
    [TopologicalSpace N] [ChartedSpace HN N] {K : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HN}
    [IsManifold K ∞ N] (i : C^∞⟮K, N; J, M⟯) (hi : MapsTo i (K.interior N) (J.interior M))
    (h : MeetSurfacesWithSameParity J I I' j w j' w') :
    MeetSurfacesWithSameParity K I I' (j ∘ i) w (j' ∘ i) w' := by
  obtain ⟨hj, hj', n, n', L, L', hL, hL', h⟩ := h
  exact ⟨hj.comp i.contMDiff.contMDiffOn hi, hj'.comp i.contMDiff.contMDiffOn hi, n, n', L, L', hL,
    hL', fun F _ _ _ _ _ f hf => h F (i.comp f) (range_subset_iff.2 fun x => hi (hf ⟨x, rfl⟩))⟩

/-- Closed curves that miss the image of the interior have the same parity. -/
theorem meetSurfacesWithSameParity_disjoint (hj : ContMDiffOn J I ∞ j (J.interior M))
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M)) (L : Knot.Link I Y n) (L' : Knot.Link I' Y' n')
    (h : ∀ x ∈ J.interior M, j x ∉ L.carrier) (h' : ∀ x ∈ J.interior M, j' x ∉ L'.carrier) :
    MeetSurfacesWithSameParity J I I' j L.carrier j' L'.carrier :=
  meetSurfacesWithSameParity_of_disjoint hj hj' L L' h h'

/-- A point is no closed curve. -/
theorem not_meetSurfacesWithSameParity_singleton (y : Y) :
    ¬ MeetSurfacesWithSameParity J I I' j {y} j' w' := by
  rintro ⟨-, -, n, -, L, -, hL, -⟩
  obtain ⟨i, -⟩ := mem_iUnion.1 (hL.superset (mem_singleton y))
  have h (t : ℝ) : L i t = y := hL.subset (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨-, k, hk⟩ := L.injective ((h Real.pi).trans (h 0).symm)
  have h1 : (2 * k : ℝ) = 1 := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast h1
  omega

end General

section DualClasses

open AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace H' Y'] [IsManifold I' ∞ Y']
  {oY' : Manifold.Orientation I' Y'}

/-- Links in two closures of a sutured manifold `M` are related exactly if the classes modulo two
that are dual to them restrict to the same class in `H²(M; ℤ/2)`. -/
theorem meetSurfacesWithSameParity_iff_dualClasses (C : γ.Closure oY) (C' : γ.Closure oY')
    {n n' : ℕ} {L : Knot.Link I Y n} {L' : Knot.Link I' Y' n'}
    {c : singularCohomologyB (ZMod 2) Y (ZMod 2) 2}
    {c' : singularCohomologyB (ZMod 2) Y' (ZMod 2) 2} (hc : RefinedNotions.IsDualModTwo L c)
    (hc' : RefinedNotions.IsDualModTwo L' c') :
    MeetSurfacesWithSameParity (𝓡∂ 3) I I' C.inclM L.carrier C'.inclM L'.carrier ↔
      singularCohomologyB.map (ZMod 2) (ZMod 2) 2 C.inclM c =
        singularCohomologyB.map (ZMod 2) (ZMod 2) 2 C'.inclM c' :=
  RefinedNotions.meetSurfacesWithSameParity_iff_map_eq C C' hc hc'

end DualClasses

section Closures

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation I Y}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] [T2Space Y']
  {oY' : Manifold.Orientation I' Y'}

/-- Standard curves of two closures of one sutured manifold have the same parity on it. -/
theorem meetSurfacesWithSameParity_standard {C : γ.Closure oY} {C' : γ.Closure oY'} {w : Set Y}
    {w' : Set Y'} (hw : IsStandardCurve C w) (hw' : IsStandardCurve C' w') :
    MeetSurfacesWithSameParity (𝓡∂ 3) I I' C.inclM w C'.inclM w' :=
  meetSurfacesWithSameParity_of_isStandardCurve hw hw'

end Closures

open Sutured.Test SuturedSanity in
/-- In the closure of the ball on the 3-torus, two curves that may be used for the closure have the
same parity on the ball: the standard one, which misses the ball, and one that runs through it. -/
theorem meetSurfacesWithSameParity_centre :
    IsOddCurve torusClosure (range (productLoop (torusPlane 0))) ∧
      IsOddCurve torusClosure crossingCircle ∧
        ¬ Disjoint (range torusClosure.inclM) (range (productLoop (torusPlane 0))) ∧
          MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡∂ 3) (𝓡∂ 3)
            torusClosure.inclM (range (productLoop (torusPlane 0)))
            torusClosure.inclM crossingCircle := by
  obtain ⟨n, L, hL⟩ := isOddCurve_centre.1.1.exists_link
  obtain ⟨n', L', hL'⟩ := isOddCurve_crossingCircle.1.exists_link
  have hi := contMDiffOn_inclM_interior torusClosure
  refine ⟨isOddCurve_centre.1, isOddCurve_crossingCircle, ?_, hi, hi, n, n', L, L', hL, hL',
    fun F _ _ _ _ _ f hf h _ => ?_⟩
  · have hp : drumCoord (drumPoint (0, 0)) = (0, 0) := drumCoord_drumPoint (by simp) (by simp)
    refine fun h => disjoint_left.1 h
      ⟨.mk (drumPoint (0, 0)) (norm_drumPoint_le (by simp) (by simp)), rfl⟩ ?_
    rw [range_productLoop]
    show (circleTimesCoord (drumInclusion torusPlane (drumCoord (drumPoint (0, 0))))).2 = _
    rw [hp, drumInclusion, circleTimesCoord_mk]
  · have e : (torusClosure.inclM ∘ f) ⁻¹' crossingCircle = ∅ :=
      eq_empty_of_forall_notMem fun z hz =>
        disjoint_left.1 isStandardCurve_crossingCircle.disjoint_inclM hz (mem_range_self _)
    rw [e, ncard_empty, add_zero]
    exact even_ncard_crossings_centre contMDiff_torusPlane isOpenEmbedding_torusPlane.injective f
      (hf.trans (interior_subset_compl_corners ballSutured)) hL h

/-! ### Circles -/

/-- In space the unit circle has the parity of the empty curve: a closed surface crosses it an even
number of times. -/
theorem meetSurfacesWithSameParity_unknot :
    MeetSurfacesWithSameParity (𝓡 3) (𝓡 3) (𝓡 3) id Knot.unknot.carrier id (∅ : Set Space) := by
  refine ⟨contMDiffOn_id, contMDiffOn_id, 1, 0, Knot.unknot, emptyLink _ _, rfl,
    carrier_emptyLink _ _, fun F _ _ _ _ _ f _ h _ => ?_⟩
  rw [preimage_empty, ncard_empty, add_zero,
    show (id ∘ f) ⁻¹' Knot.unknot.carrier = (planeMap ∘ f) ⁻¹' {0} from
      ext fun x => mem_carrier_unknot]
  exact even_ncard_preimage_regular (contDiff_planeMap.contMDiff.comp f.contMDiff) fun x hx =>
    bijective_fderiv_planeMap_comp (h 0) (mem_carrier_unknot.2 hx)

/-- A unit sphere crosses the unit circle transversely in two points, so that equal counts would
tell it from the empty curve. -/
theorem exists_sphere_crossing_unknot_twice :
    ∃ f : C^∞⟮𝓡 2, Metric.sphere (0 : Space) 1; 𝓡 3, Space⟯,
      Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (Knot.unknot 0) ∧
        (f ⁻¹' Knot.unknot.carrier).ncard = 2 :=
  exists_sphere_crossing_twice

/-- In the 3-torus a circle factor does not have the parity of the empty curve. -/
theorem not_meetSurfacesWithSameParity_torusCircle :
    ¬ MeetSurfacesWithSameParity (𝓡 3) (𝓡 3) (𝓡 3) id torusCircle.carrier id
      (∅ : Set (FlatTorus 3)) := by
  rintro ⟨-, -, n, n', L, L', hL, hL', h⟩
  have h1 := h (FlatTorus 2) levelTorus (by simp [ModelWithCorners.interior_eq_univ])
    (transverse_of_carrier_eq hL.symm transverse_levelTorus)
    (transverse_of_carrier_eq ((carrier_emptyLink _ _).trans hL'.symm) fun k => k.elim0)
  rw [preimage_torusCircle, ncard_singleton, preimage_empty, ncard_empty] at h1
  exact absurd h1 (by decide)

/-- In projective space a line does not have the parity of the empty curve.  A projective plane,
which is not orientable, crosses it once. -/
theorem not_meetSurfacesWithSameParity_line :
    ¬ MeetSurfacesWithSameParity (𝓡 3) (𝓡 3) (𝓡 3) id ProjectiveCrossing.line.carrier id
      (∅ : Set (FinRealProjectiveSpace 3)) := by
  rintro ⟨-, -, n, n', L, L', hL, hL', h⟩
  have h1 := h (FinRealProjectiveSpace 2) ProjectiveCrossing.plane
    (by simp [ModelWithCorners.interior_eq_univ])
    (transverse_of_carrier_eq hL.symm ProjectiveCrossing.transverse_plane)
    (transverse_of_carrier_eq ((carrier_emptyLink _ _).trans hL'.symm) fun k => k.elim0)
  rw [ProjectiveCrossing.preimage_line, ncard_singleton, preimage_empty, ncard_empty] at h1
  exact absurd h1 (by decide)

/-- A map with a jump is excluded. -/
theorem not_meetSurfacesWithSameParity_jump :
    ¬ MeetSurfacesWithSameParity (𝓡 3) (𝓡 3) (𝓡 3)
      (fun x : Space => if x = 0 then EuclideanSpace.single 0 (1 : ℝ) else 0) (∅ : Set Space) id
      (∅ : Set Space) := by
  rintro ⟨h, -⟩
  rw [ModelWithCorners.interior_eq_univ, contMDiffOn_univ] at h
  have h1 : IsOpen ({0} : Set Space) := by
    convert! (isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.comp h.continuous))
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  exact not_isOpen_singleton _ h1

/-- The function `t ↦ t |t|` has the derivative `2 |t|`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [inv_mul_cancel_left₀ ht]
  · convert! (hasDerivAt_id t).mul (hasDerivAt_abs ht) using 1
    rw [id, one_mul, two_mul, self_mul_sign]

/-- A map that is only once continuously differentiable is excluded. -/
theorem not_meetSurfacesWithSameParity_mul_abs :
    ¬ MeetSurfacesWithSameParity (𝓡 3) (𝓡 3) (𝓡 3)
      (fun x : Space => EuclideanSpace.single 0 (x 0 * |x 0|)) (∅ : Set Space) id
      (∅ : Set Space) := by
  rintro ⟨h, -⟩
  rw [ModelWithCorners.interior_eq_univ, contMDiffOn_univ, contMDiff_iff_contDiff] at h
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t * |t| := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) : Space) :=
      contDiff_id.smul contDiff_const
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff.comp h).comp h2
  have h2 : ContDiff ℝ 1 (deriv fun t : ℝ => t * |t|) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (h1.of_le (by norm_cast))).2.2
  rw [funext fun t => (hasDerivAt_mul_abs t).deriv] at h2
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 2⁻¹ * (2 * |t|)) 0 :=
    (h2.differentiable one_ne_zero 0).const_mul _
  simp only [inv_mul_cancel_left₀ (two_ne_zero (α := ℝ))] at h3
  exact not_differentiableAt_abs_zero h3

end InstantonFloer.Admissible.SameParitySanity

end
