/-
Finitely many forms with small support that are enough for all values and first derivatives.
-/
import Canon.Lemmas.BareCurves.Linear.JetRange
import Canon.Lemmas.BareCurves.Linear.RealisedIndex
import Canon.Lemmas.BareCurves.Linear.TangentLines

/-!
# Finitely many forms for all jets

Let `D w = dbar w + A w` on the functions on a compact Riemann surface that are real on the
boundary.  There are finitely many forms with support in a given open set such that the functions
`w` with `D w` in their span take all values and all first derivatives at given points, for all
tuples of points in a compact set.

Near one tuple finitely many functions are enough, as to be a basis is an open condition.  The
vectors along the boundary of the charts at the points do not depend continuously on the points; but
where `D w = 0`, the derivative of `w` along one vector tells the derivatives along all.

## Main results

* `BareCurves.im_curveDeriv_single`
* `BareCurves.exists_forms_jet`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

private theorem symm_down : planeCoord.symm (0, -1) = EuclideanSpace.single 1 (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [planeCoord_symm_apply]

private theorem turn_single :
    turn (EuclideanSpace.single 0 1) = -EuclideanSpace.single 1 (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [turn]

/-- The derivatives along the boundary of functions that are real there are real. -/
theorem im_curveDeriv_single {w : S → Fin n → ℂ} (hw : w ∈ realFunctions S n) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (k : Fin n) :
    (curveDeriv (E := Fin n → ℂ) w p (EuclideanSpace.single 1 1) k).im = 0 := by
  have hx := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hq := coord_mem hx
  have h1 : coord p p = (0, (coord p p).2) :=
    Prod.ext ((param_mem_boundary_iff hq).1 (by rwa [param_coord hx])) rfl
  have h2 : Tendsto (fun τ : ℝ => ((0 : ℝ), τ)) (𝓝 (coord p p).2) (𝓝[halfPlane] (coord p p)) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      rw [h1]
      exact (Continuous.prodMk_right 0).tendsto _, .of_forall fun τ => le_refl (0 : ℝ)⟩
  have h3 := im_fderivWithin_eq_zero (v := w ∘ param p)
    (h1 ▸ differentiableWithinAt_comp_param hw.1 hq)
    ((h2.eventually (region_mem_nhdsWithin hq)).mono fun τ hτ k =>
      hw.2 _ ((param_mem_boundary_iff hτ).2 rfl) k) k
  rw [← h1, fderivWithin_comp_param hq (hw.1.mdifferentiable (by simp) _), param_coord hx,
    planeCoord_symm_I, tangentCoordChange_self hx, turn_single, map_neg] at h3
  exact neg_eq_zero.1 h3

/-- The derivative of functions at a point along a vector. -/
private def derivAt (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    realFunctions S n →ₗ[ℝ] Fin n → ℂ where
  toFun w := curveDeriv (E := Fin n → ℂ) w.1 p v
  map_add' w u := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ => L v)
    (mfderiv_add (w.2.1.mdifferentiable (by simp) p) (u.2.1.mdifferentiable (by simp) p))
  map_smul' c w := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ => L v)
    (const_smul_mfderiv (w.2.1.mdifferentiable (by simp) p) c)

omit [BorderedRiemannSurface S] in
private theorem derivAt_neg (p : S) (v : EuclideanSpace ℝ (Fin 2)) (w : realFunctions S n) :
    derivAt p (-v) w = -derivAt p v w := map_neg (curveDeriv (E := Fin n → ℂ) w.1 p) v

omit [BorderedRiemannSurface S] in
/-- The derivative of a function that is constant near a point. -/
private theorem derivAt_eq_zero {w : realFunctions S n} {p : S} {c : Fin n → ℂ}
    (h : w.1 =ᶠ[𝓝 p] fun _ => c) (v : EuclideanSpace ℝ (Fin 2)) : derivAt p v w = 0 :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L v)
    (h.mfderiv_eq.trans mfderiv_const)

/-- The form `dbar w + A w`. -/
private def fullForm (A : potentials S n) : realFunctions S n →ₗ[ℝ] antilinearForms S n :=
  dbarForm + termForm A

private theorem fullForm_apply (A : potentials S n) (w : realFunctions S n) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : (fullForm A w).1 p v =
      derivAt p v w + Complex.I • derivAt p (turn v) w + A.1 p (w.1 p) v := rfl

omit [BorderedRiemannSurface S] in
private theorem derivAt_add_smul (p : S) (s t : ℝ) (u v : EuclideanSpace ℝ (Fin 2))
    (w : realFunctions S n) :
    derivAt p (s • u + t • v) w = s • derivAt p u w + t • derivAt p v w :=
  (map_add (curveDeriv (E := Fin n → ℂ) w.1 p) _ _).trans
    (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

/-- Where the equation holds, one derivative tells the others. -/
private theorem derivAt_eq {A : potentials S n} {w : realFunctions S n} {p : S}
    (h : (fullForm A w).1 p = 0) (s t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    derivAt p (s • v + t • turn v) w =
      ((s : ℂ) + t * Complex.I) • derivAt p v w + (t * Complex.I) • A.1 p (w.1 p) v := by
  have h1 := fullForm_apply A w p v
  rw [h] at h1
  rw [derivAt_add_smul]
  ext k
  have h2 := congrFun h1 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.zero_apply,
    zero_apply] at h2 ⊢
  linear_combination t * Complex.I * h2 + t * derivAt p (turn v) w k * Complex.I_sq

/-- The vector along the boundary of the chart at `p` in terms of the one of the chart at `x`. -/
private theorem exists_single_eq {x p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) : ∃ s t : ℝ,
    EuclideanSpace.single 1 (1 : ℝ) =
      s • turn (inward x p) + t • turn (turn (inward x p)) ∧ (s : ℂ) + t * Complex.I ≠ 0 ∧
        (p ∈ (𝓡∂ 2).boundary S → t = 0) := by
  let z := tangentCoordChange (𝓡∂ 2) p x p (EuclideanSpace.single 1 (1 : ℝ))
  have hz : EuclideanSpace.single 1 (1 : ℝ) =
      -z 1 • turn (inward x p) + -z 0 • turn (turn (inward x p)) := by
    refine (eq_inward hp _).trans ?_
    rw [turn_turn]
    module
  refine ⟨-z 1, -z 0, hz, fun h0 => ?_, fun hb => ?_⟩
  · have h1 : -z 1 = 0 := by simpa using congrArg Complex.re h0
    have h2 : -z 0 = 0 := by simpa using congrArg Complex.im h0
    rw [h1, h2, zero_smul, zero_smul, add_zero] at hz
    simp at hz
  · rw [extChartAt_source] at hp
    exact neg_eq_zero.2 (Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero
      (n := 2) (mem_chart_source _ _) hp hb (by simp))

variable {m : ℕ}

variable (n) in
/-- The values and derivatives that are real at the points with an index in `B`. -/
private def jets (B : Set (Fin m)) : Submodule ℝ ((Fin m → Fin n → ℂ) × (Fin m → Fin n → ℂ)) where
  carrier := {x | ∀ i ∈ B, ∀ k, (x.1 i k).im = 0 ∧ (x.2 i k).im = 0}
  add_mem' hx hy i hi k := by simp [hx i hi k, hy i hi k]
  zero_mem' i _ k := by simp
  smul_mem' c x hx i hi k := by simp [hx i hi k]

/-- Values at the points `P`, and the derivatives along the vectors of the charts at the points
`P₀`. -/
private def jetAt (P₀ P : Fin m → S) :
    realFunctions S n →ₗ[ℝ] (Fin m → Fin n → ℂ) × (Fin m → Fin n → ℂ) :=
  (LinearMap.pi fun i => LinearMap.proj (P i) ∘ₗ (realFunctions S n).subtype).prod
    (LinearMap.pi fun i => derivAt (P i) (turn (inward (P₀ i) (P i))))

/-- Functions with independent jets have all jets. -/
private theorem exists_sum_eq {A : potentials S n} {P₀ P : Fin m → S} {B : Set (Fin m)}
    {w : Fin (Module.finrank ℝ (jets n B)) → realFunctions S n}
    (h1 : LinearIndependent ℝ (jetAt P₀ P ∘ w)) (h2 : ∀ l i, (fullForm A (w l)).1 (P i) = 0)
    (h3 : ∀ i, P i ∈ (extChartAt (𝓡∂ 2) (P₀ i)).source)
    (hPB : ∀ i, P i ∈ (𝓡∂ 2).boundary S ↔ i ∈ B) {a b : Fin m → Fin n → ℂ}
    (hab : ∀ i ∈ B, ∀ k, (a i k).im = 0 ∧ (b i k).im = 0) :
    ∃ u ∈ Submodule.span ℝ (range w), ∀ i, u.1 (P i) = a i ∧
      derivAt (P i) (EuclideanSpace.single 1 1) u = b i ∧ (fullForm A u).1 (P i) = 0 := by
  choose s t hst hs0 ht0 using fun i => exists_single_eq (h3 i)
  have hQT (l) : jetAt P₀ P (w l) ∈ jets n B := fun i hi k => by
    refine ⟨(w l).2.2 _ ((hPB i).2 hi) k, ?_⟩
    have h : (derivAt (P i) _ (w l) k).im = 0 := im_curveDeriv_single (w l).2 ((hPB i).2 hi) k
    have h4 := ht0 i ((hPB i).2 hi)
    have h5 : s i ≠ 0 := fun h0 => hs0 i (by simp [h0, h4])
    rw [hst, derivAt_add_smul, h4, zero_smul, add_zero] at h
    exact (mul_eq_zero.1 ((Complex.smul_im _ _).symm.trans h)).resolve_left h5
  have hind : LinearIndependent ℝ fun l => (⟨jetAt P₀ P (w l), hQT l⟩ : jets n B) :=
    .of_comp (jets n B).subtype h1
  have hspan := hind.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  let b' (i : Fin m) : Fin n → ℂ := ((s i : ℂ) + t i * Complex.I)⁻¹ •
    (b i - (t i * Complex.I) • A.1 (P i) (a i) (turn (inward (P₀ i) (P i))))
  have hb' : (a, b') ∈ jets n B := fun i hi k =>
    ⟨(hab i hi k).1, by
      simp [b', ht0 i ((hPB i).2 hi), (hab i hi k).2, ← Complex.ofReal_inv]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan.symm ▸ Submodule.mem_top (x := (⟨(a, b'), hb'⟩ : jets n B)))
  have hu : jetAt P₀ P (∑ l, c l • w l) = (a, b') := by
    simpa [map_sum] using congrArg (jets n B).subtype hc
  refine ⟨∑ l, c l • w l, (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, rfl⟩, fun i => ?_⟩
  have h4 : (∑ l, c l • w l).1 (P i) = a i := congrFun (congrArg Prod.fst hu) i
  have h5 : derivAt (P i) (turn (inward (P₀ i) (P i))) (∑ l, c l • w l) = b' i :=
    congrFun (congrArg Prod.snd hu) i
  have h6 : (fullForm A (∑ l, c l • w l)).1 (P i) = 0 := by
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul]
    change c l • (fullForm A (w l)).1 (P i) = 0
    rw [h2]
    exact ContinuousLinearMap.ext fun v => smul_zero (A := Fin n → ℂ) (c l)
  refine ⟨h4, ?_, h6⟩
  rw [hst i, derivAt_eq h6, h4, h5]
  simp only [b', smul_smul, mul_inv_cancel₀ (hs0 i), one_smul, sub_add_cancel]

variable [CompactSpace S]

/-- Functions with small support that have a given value and given derivatives at a point. -/
private theorem exists_function (x : S) {N : Set S} (hN : N ∈ 𝓝 x) {a b : Fin n → ℂ}
    (c : Fin n → ℂ) (hab : x ∈ (𝓡∂ 2).boundary S → ∀ k, (a k).im = 0 ∧ (b k).im = 0) :
    ∃ w : realFunctions S n, tsupport w.1 ⊆ N ∧ w.1 x = a ∧
      derivAt x (EuclideanSpace.single 1 1) w = b ∧
        derivAt x (EuclideanSpace.single 0 1) w = c := by
  have hx := mem_extChartAt_source (I := 𝓡∂ 2) x
  obtain ⟨O, hO, hxO, hON, hOb⟩ : ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ N ∩ (extChartAt (𝓡∂ 2) x).source ∧
      (x ∉ (𝓡∂ 2).boundary S → Disjoint O ((𝓡∂ 2).boundary S)) := by
    obtain ⟨O, hO, hO', hxO⟩ := mem_nhds_iff.1
      (inter_mem hN ((isOpen_extChartAt_source (I := 𝓡∂ 2) x).mem_nhds hx))
    by_cases hb : x ∈ (𝓡∂ 2).boundary S
    · exact ⟨O, hO', hxO, hO, fun h => (h hb).elim⟩
    · exact ⟨O \ (𝓡∂ 2).boundary S, hO'.sdiff ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)),
        ⟨hxO, hb⟩, sdiff_subset.trans hO, fun _ => disjoint_sdiff_left⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
    hO.isClosed_compl (isClosed_singleton (x := x)) (disjoint_singleton_right.2 fun h => h hxO)
  let q₀ := coord x x
  let L : ℝ × ℝ →L[ℝ] Fin n → ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  let U (q : ℝ × ℝ) : Fin n → ℂ := a + L (q - q₀)
  have hU : ContDiff ℝ ∞ U := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  let w (p : S) : Fin n → ℂ := χ p • U (coord x p)
  have hw0 {p} (hp : p ∉ O) : w =ᶠ[𝓝 p] fun _ => 0 :=
    (eventually_nhdsSet_iff_forall.1 hχ0 p hp).mono fun r hr => by simp [w, hr]
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ w := fun p => by
    by_cases hp : p ∈ O
    · exact χ.contMDiff.contMDiffAt.smul (contMDiffAt_comp_coord hU.contDiffWithinAt (hON hp).2)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hw0 hp)
  have hw1 : w =ᶠ[𝓝 x] U ∘ coord x :=
    (eventually_nhdsSet_iff_forall.1 hχ1 x rfl).mono fun r hr => by simp [w, hr]
  have hq := coord_mem hx
  have hpx : param x q₀ = x := param_coord hx
  have hd (r : ℝ × ℝ) : L r = curveDeriv (E := Fin n → ℂ) w x (planeCoord.symm r) := by
    have h1 := fderivWithin_comp_param (F := Fin n → ℂ) (w := w) (q := q₀) hq
      (hw.mdifferentiable (by simp) _) r
    rw [hpx, tangentCoordChange_self hx] at h1
    have h2 : w ∘ param x =ᶠ[𝓝[halfPlane] q₀] U := by
      have h3 : Tendsto (param x) (𝓝[halfPlane] q₀) (𝓝 x) := by
        have h := (continuousOn_param x q₀ hq).mono_of_mem_nhdsWithin (region_mem_nhdsWithin hq)
        rwa [ContinuousWithinAt, hpx] at h
      filter_upwards [h3.eventually hw1, region_mem_nhdsWithin hq] with r hr hr'
      exact hr.trans (congrArg U (coord_param hr'))
    have h3 : HasFDerivAt U L q₀ :=
      (L.hasFDerivAt.comp q₀ ((hasFDerivAt_id q₀).sub_const q₀)).const_add a
    rw [← h1, h2.fderivWithin_eq_of_mem (region_subset x hq),
      h3.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_halfPlane _ (region_subset x hq))]
  refine ⟨⟨w, hw, fun p hp k => ?_⟩, fun p hp => (hON ?_).1,
    hw1.self_of_nhds.trans (by simp [U, q₀]), ?_, ?_⟩
  · by_cases hpO : p ∈ O
    · have hxb : x ∈ (𝓡∂ 2).boundary S := by
        by_contra hxb
        exact disjoint_left.1 (hOb hxb) hpO hp
      have h1 {r : S} (hr : r ∈ (extChartAt (𝓡∂ 2) x).source) (hr' : r ∈ (𝓡∂ 2).boundary S) :
          (coord x r).1 = 0 := by
        rwa [← param_mem_boundary_iff (coord_mem hr), param_coord hr]
      simp [w, U, L, q₀, h1 (hON hpO).2 hp, h1 hx hxb, hab hxb k]
    · rw [(hw0 hpO).self_of_nhds]
      rfl
  · by_contra hpO
    exact notMem_tsupport_iff_eventuallyEq.2 (hw0 hpO) hp
  · rw [← symm_down]
    exact (hd _).symm.trans (by simp [L])
  · rw [← planeCoord_symm_one]
    exact (hd _).symm.trans (by simp [L])

/-- An open set that meets a component does so off finitely many points. -/
private theorem nonempty_inter_sdiff {O : Set S} (hO : IsOpen O) {p : S}
    (hp : (connectedComponent p ∩ O).Nonempty) {P : Set S} (hP : P.Finite) :
    (connectedComponent p ∩ (O \ P)).Nonempty := by
  have h (x : S) : NeBot (𝓝[≠] x) := by
    obtain ⟨w, -, -, -, hw⟩ := exists_function (n := 1) x univ_mem (a := 0) (b := 0) 1 (by simp)
    rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
    exact fun h => one_ne_zero (hw.symm.trans (derivAt_eq_zero (c := w.1 x)
      (mem_of_superset (h.mem_nhds rfl) (by rintro _ rfl; rfl)) _))
  obtain ⟨r, ⟨hr, hrO⟩, -, hrP⟩ := (dense_univ.sdiff_finite hP).inter_open_nonempty _
    ((BorderedRiemannSurface.isOpen_connectedComponent p).inter hO) hp
  exact ⟨r, hr, hrO, hrP⟩

/-- Functions with given values and derivatives at given points that solve the equation near these
points, up to a form with small support. -/
private theorem exists_solution (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {P : Fin m → S}
    (hP : Function.Injective P) {a b : Fin m → Fin n → ℂ}
    (hab : ∀ i, P i ∈ (𝓡∂ 2).boundary S → ∀ k, (a i k).im = 0 ∧ (b i k).im = 0) :
    ∃ w : realFunctions S n,
      (∀ i, w.1 (P i) = a i ∧ derivAt (P i) (EuclideanSpace.single 1 1) w = b i) ∧
        tsupport (fullForm A w).1 ⊆ O \ range P := by
  have h0 (i) : ∃ w : realFunctions S n, tsupport w.1 ⊆ {q | ∀ j ≠ i, q ≠ P j} ∧ w.1 (P i) = a i ∧
      derivAt (P i) (EuclideanSpace.single 1 1) w = b i ∧
        derivAt (P i) (EuclideanSpace.single 0 1) w =
          Complex.I • b i - A.1 (P i) (a i) (EuclideanSpace.single 0 1) := by
    refine exists_function (P i) (eventually_all.2 fun j => ?_) _ (hab i)
    by_cases hj : j = i
    · exact .of_forall fun _ h => (h hj).elim
    · exact (isOpen_ne.eventually_mem (hP.ne (Ne.symm hj))).mono fun _ h _ => h
  choose w hwP hwa hwb hwc using h0
  have hw {i j} (hj : j ≠ i) : (w j).1 =ᶠ[𝓝 (P i)] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hwP j h i hj.symm rfl
  have hWa (i) : (∑ j, w j).1 (P i) = a i := by
    rw [Submodule.coe_sum, Finset.sum_apply, ← hwa i]
    exact Finset.sum_eq_single i (fun j _ hj => (hw hj).self_of_nhds) (by simp)
  have hWd (i v) : derivAt (P i) v (∑ j, w j) = derivAt (P i) v (w i) := by
    rw [map_sum]
    exact Finset.sum_eq_single i (fun j _ hj => derivAt_eq_zero (hw hj) v) (by simp)
  have hD (i) : (fullForm A (∑ j, w j)).1 (P i) = 0 := by
    have hx := mem_extChartAt_source (I := 𝓡∂ 2) (P i)
    refine eq_of_apply_inward (x := P i) hx ((fullForm A _).2.2 (P i)) (fun v => by simp) ?_
    rw [show inward (P i) (P i) = EuclideanSpace.single 0 1 from tangentCoordChange_self hx,
      fullForm_apply, hWd, hWd, hWa, hwc, turn_single, derivAt_neg, hwb, smul_neg,
      zero_apply]
    abel
  obtain ⟨y, hy, hyP, h, hh, hhO, hyh⟩ := exists_dbar_add_eq_of_jet A
    (hO.sdiff (finite_range P).isClosed)
    (fun p => nonempty_inter_sdiff hO (hne p) (finite_range P)) (finite_range P)
    (fullForm A (∑ j, w j)).2 (by rintro _ ⟨i, rfl⟩; exact hD i)
  refine ⟨∑ j, w j - ⟨y, hy⟩, fun i => ⟨?_, ?_⟩, ?_⟩
  · refine (congrArg₂ (· - ·) (hWa i) (hyP _ (mem_range_self i)).1).trans (sub_zero _)
  · rw [map_sub, hWd, hwb, show derivAt (P i) (EuclideanSpace.single 1 1) ⟨y, hy⟩ = 0 from
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L (EuclideanSpace.single 1 1))
        (hyP _ (mem_range_self i)).2, sub_zero]
  · rwa [show (fullForm A (∑ j, w j - ⟨y, hy⟩)).1 = h by
      rw [map_sub]
      exact funext fun p => sub_eq_of_eq_add' (hyh p).symm]

/-- The statement near one tuple of points. -/
private theorem exists_local (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {P₀ : Fin m → S}
    (hP₀ : Function.Injective P₀) {B : Set (Fin m)}
    (hB : ∀ i, P₀ i ∈ (𝓡∂ 2).boundary S ↔ i ∈ B) :
    ∃ H : Set (antilinearForms S n), H.Finite ∧ (∀ h ∈ H, tsupport h.1 ⊆ O) ∧
      ∀ᶠ P in 𝓝 P₀, (∀ i, P i ∈ (𝓡∂ 2).boundary S ↔ i ∈ B) → ∀ a b : Fin m → Fin n → ℂ,
        (∀ i ∈ B, ∀ k, (a i k).im = 0 ∧ (b i k).im = 0) → ∃ w : realFunctions S n,
          (∀ i, w.1 (P i) = a i ∧ derivAt (P i) (EuclideanSpace.single 1 1) w = b i ∧
            (fullForm A w).1 (P i) = 0) ∧ fullForm A w ∈ Submodule.span ℝ H := by
  let e := Module.finBasis ℝ (jets n B)
  choose w hw hwO using fun l => exists_solution A hO hne hP₀ (a := (e l).1.1) (b := -(e l).1.2)
    fun i hi k => by
      have h := (e l).2 i ((hB i).1 hi) k
      exact ⟨h.1, by simp [h.2]⟩
  have hx (i) := mem_extChartAt_source (I := 𝓡∂ 2) (P₀ i)
  have hQ₀ : jetAt P₀ P₀ ∘ w = (jets n B).subtype ∘ e := by
    refine funext fun l => Prod.ext (funext fun i => (hw l i).1) (funext fun i => ?_)
    change derivAt (P₀ i) (turn (inward (P₀ i) (P₀ i))) (w l) = _
    rw [show turn (inward (P₀ i) (P₀ i)) = turn (EuclideanSpace.single 0 (1 : ℝ)) from
      congrArg turn (tangentCoordChange_self (hx i)), turn_single, derivAt_neg, (hw l i).2]
    exact neg_neg _
  have hc (l i) : ContinuousAt (fun p => derivAt p (turn (inward (P₀ i) p)) (w l)) (P₀ i) := by
    have h : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun p => (⟨p, turn (inward (P₀ i) p)⟩ : TangentBundle (𝓡∂ 2) S)) (P₀ i) :=
      contMDiff_turn.contMDiffAt.comp (P₀ i) (contMDiffAt_inward (hx i))
    exact ((contMDiffAt_mfderiv ((w l).2.1 (P₀ i))).comp (P₀ i) h).continuousAt
  have hQ : ContinuousAt (fun P => jetAt P₀ P ∘ w) P₀ :=
    continuousAt_pi.2 fun l => (continuousAt_pi.2 fun i =>
        (w l).2.1.continuous.continuousAt.comp (continuousAt_apply i P₀)).prodMk
      (continuousAt_pi.2 fun i => (hc l i).comp (f := fun P : Fin m → S => P i)
        (continuousAt_apply i P₀))
  have hlin : ∀ᶠ P in 𝓝 P₀, LinearIndependent ℝ (jetAt P₀ P ∘ w) :=
    hQ.eventually (LinearIndependent.eventually (𝕜 := ℝ) (f := jetAt P₀ P₀ ∘ w) (by
      rw [hQ₀]
      exact e.linearIndependent.map' _ (jets n B).ker_subtype))
  have hzero : ∀ᶠ P in 𝓝 P₀, ∀ l i, (fullForm A (w l)).1 (P i) = 0 :=
    eventually_all.2 fun l => eventually_all.2 fun i => (continuousAt_apply i P₀).eventually
      (notMem_tsupport_iff_eventuallyEq.1 fun h => (hwO l h).2 (mem_range_self i))
  have hsrc : ∀ᶠ P in 𝓝 P₀, ∀ i, P i ∈ (extChartAt (𝓡∂ 2) (P₀ i)).source :=
    eventually_all.2 fun i => (continuousAt_apply i P₀).eventually
      (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (P₀ i))
  refine ⟨range (fullForm A ∘ w), finite_range _, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact (hwO l).trans sdiff_subset
  filter_upwards [hlin, hzero, hsrc] with P h1 h2 h3 hPB a b hab
  obtain ⟨u, hu, h⟩ := exists_sum_eq h1 h2 h3 hPB hab
  refine ⟨u, h, ?_⟩
  rw [range_comp (fullForm A) w, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem hu

/-- If a set of vectors spans a space up to the range of a map with finite-dimensional cokernel,
then a finite part of it does so. -/
private theorem exists_finite_add_eq {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] (D : W →ₗ[ℝ] V) [FiniteDimensional ℝ (V ⧸ D.range)] {H : Set V}
    (hH : ∀ f, ∃ w, ∃ h ∈ H, D w + h = f) :
    ∃ H' ⊆ H, H'.Finite ∧ ∀ f, ∃ w, ∃ h ∈ Submodule.span ℝ H', D w + h = f := by
  let b := Module.finBasis ℝ (V ⧸ D.range)
  have h1 (j) : ∃ h ∈ H, D.range.mkQ h = b j := by
    obtain ⟨f, hf⟩ := D.range.mkQ_surjective (b j)
    obtain ⟨w, h, hh, rfl⟩ := hH f
    exact ⟨h, hh, hf ▸ (Submodule.Quotient.eq _).2 ⟨-w, by rw [map_neg]; abel⟩⟩
  choose h hH hb using h1
  refine ⟨range h, range_subset_iff.2 hH, finite_range h, fun f => ?_⟩
  have h2 : D.range.mkQ (f - ∑ j, b.repr (D.range.mkQ f) j • h j) = 0 := by
    simp only [map_sub, map_sum, map_smul, hb, b.sum_repr, sub_self]
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
  exact ⟨w, _, sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (mem_range_self j)), hw ▸ sub_add_cancel _ _⟩

/-- Finitely many forms with small support make the operator onto. -/
private theorem exists_finite_onto (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ H : Set (antilinearForms S n), H.Finite ∧ (∀ h ∈ H, tsupport h.1 ⊆ O) ∧
      ∀ f, ∃ w, ∃ h ∈ Submodule.span ℝ H, fullForm A w + h = f := by
  obtain ⟨e, -⟩ := (realisation S n).exists_cokerEquiv (D₀ := dbarForm + termForm A)
    (realises_operator A) (isFredholm_operator A) fun _ => rfl
  have := (isFredholm_operator A).finite_coker
  have := e.symm.finiteDimensional
  obtain ⟨H, hHO, hH, h⟩ := exists_finite_add_eq (dbarForm + termForm A)
      (H := {h : antilinearForms S n | tsupport h.1 ⊆ O}) fun f => by
    obtain ⟨w, hw, h, hh, hhO, hwh⟩ := exists_dbar_add_eq A hO hne f.2
    exact ⟨⟨w, hw⟩, ⟨h, hh⟩, hhO, Subtype.ext (funext hwh)⟩
  exact ⟨H, hH, hHO, h⟩

variable {K : Set (Fin m → S)} (hK : IsCompact K) {B : Set (Fin m)}
  (hKB : ∀ P ∈ K, Function.Injective P ∧ ∀ i, P i ∈ (𝓡∂ 2).boundary S ↔ i ∈ B)

include hK hKB

/-- Finitely many forms with small support are enough for all jets at the points of `K`. -/
private theorem exists_finite_jet (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ H : Set (antilinearForms S n), H.Finite ∧ (∀ h ∈ H, tsupport h.1 ⊆ O) ∧
      ∀ P ∈ K, ∀ a b : Fin m → Fin n → ℂ, (∀ i ∈ B, ∀ k, (a i k).im = 0 ∧ (b i k).im = 0) →
        ∃ w : realFunctions S n,
          (∀ i, w.1 (P i) = a i ∧ derivAt (P i) (EuclideanSpace.single 1 1) w = b i ∧
            (fullForm A w).1 (P i) = 0) ∧ fullForm A w ∈ Submodule.span ℝ H := by
  refine hK.induction_on ⟨∅, finite_empty, by simp, by simp⟩
    (fun s t hst ⟨H, h1, h2, h3⟩ => ⟨H, h1, h2, fun P hP => h3 P (hst hP)⟩)
    (fun s t ⟨H, h1, h2, h3⟩ ⟨H', h1', h2', h3'⟩ => ⟨H ∪ H', h1.union h1', fun h =>
      Or.rec (h2 h) (h2' h), fun P hP a b hab => ?_⟩) fun P₀ hP₀ => ?_
  · rcases hP with hP | hP
    · obtain ⟨w, h4, h5⟩ := h3 P hP a b hab
      exact ⟨w, h4, Submodule.span_mono subset_union_left h5⟩
    · obtain ⟨w, h4, h5⟩ := h3' P hP a b hab
      exact ⟨w, h4, Submodule.span_mono subset_union_right h5⟩
  · obtain ⟨H, h1, h2, h3⟩ := exists_local A hO hne (hKB P₀ hP₀).1 (hKB P₀ hP₀).2
    exact ⟨_, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h3), H, h1, h2,
      fun P hP => hP.2 (hKB P hP.1).2⟩

/-- **Finitely many forms for all jets.** Finitely many forms with support in `O` are enough to find
functions with given values and derivatives at `m` points that solve the equation there, for all
tuples of `m` points in the compact set `K`.  The derivative is the one along the boundary in the
chart at the point.  Up to these forms the operator is onto. -/
theorem exists_forms_jet (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ (N : ℕ) (h : Fin N → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)),
      (∀ j, h j ∈ antilinearForms S n ∧ tsupport (h j) ⊆ O) ∧
      (∀ f ∈ antilinearForms S n, ∃ w ∈ realFunctions S n, ∃ c : Fin N → ℝ,
        ∀ p, dbar w p + A.1 p (w p) + ∑ j, c j • h j p = f p) ∧
      ∀ P ∈ K, ∀ a b : Fin m → Fin n → ℂ, (∀ i ∈ B, ∀ k, (a i k).im = 0 ∧ (b i k).im = 0) →
        ∃ w ∈ realFunctions S n, ∃ c : Fin N → ℝ,
          (∀ i, w (P i) = a i ∧
            curveDeriv (E := Fin n → ℂ) w (P i) (EuclideanSpace.single 1 1) = b i ∧
            dbar w (P i) + A.1 (P i) (w (P i)) = 0) ∧
          ∀ p, dbar w p + A.1 p (w p) + ∑ j, c j • h j p = 0 := by
  obtain ⟨H₁, hH₁, hHO₁, hHK⟩ := exists_finite_jet hK hKB A hO hne
  obtain ⟨H₂, hH₂, hHO₂, hHf⟩ := exists_finite_onto A hO hne
  obtain ⟨N, h, -, hh⟩ := (hH₁.union hH₂).fin_param
  have hspan {f : antilinearForms S n} (hf : f ∈ Submodule.span ℝ (H₁ ∪ H₂)) :
      ∃ c : Fin N → ℝ, ∀ p, ∑ j, c j • (h j).1 p = f.1 p := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hh ▸ hf)
    refine ⟨c, fun p => ?_⟩
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  refine ⟨N, fun j => (h j).1, fun j => ⟨(h j).2, ?_⟩, fun f hf => ?_, fun P hP a b hab => ?_⟩
  · exact (hh ▸ mem_range_self j : h j ∈ H₁ ∪ H₂).elim (hHO₁ _) (hHO₂ _)
  · obtain ⟨w, g, hg, hwg⟩ := hHf ⟨f, hf⟩
    obtain ⟨c, hc⟩ := hspan (Submodule.span_mono subset_union_right hg)
    exact ⟨w.1, w.2, c, fun p => (congrArg _ (hc p)).trans
      (congrFun (congrArg Subtype.val hwg) p)⟩
  · obtain ⟨w, hw, hwH⟩ := hHK P hP a b hab
    obtain ⟨c, hc⟩ := hspan (Submodule.smul_mem _ (-1 : ℝ) (Submodule.span_mono
      subset_union_left hwH))
    refine ⟨w.1, w.2, c, hw, fun p => (congrArg _ (hc p)).trans
      (ContinuousLinearMap.ext fun v => ?_)⟩
    change (fullForm A w).1 p v + (-1 : ℝ) • (fullForm A w).1 p v = 0
    module

end BareCurves

end
