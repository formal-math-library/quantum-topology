/-
The crossings of a plane diagram are the transversal double points of its curve.
-/
import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The crossings of a plane diagram are its singularities

For Chmutov, Duzhin and Mostovoy, 1.3, the crossings of a knot diagram are the singular points of
the curve that is drawn, and two branches pass through each of them transversally.  Here the curve
is taken as a set of points of the plane, without its parametrisation.  At each of its points it is
smooth, that is an axis of some smooth coordinates, or it has a transversal double point, where it
is the union of both axes.  The crossings of the diagram are the points of the second kind.

## Main statements

* `Checks.PlaneDiagramCrossings.crossings_eq`: the crossings are the transversal double points of
  the curve.
* `Checks.PlaneDiagramCrossings.mem_crossings_iff`: they are the points of the curve at which it is
  not smooth.
-/

open scoped ContDiff Topology

namespace Checks.PlaneDiagramCrossings

open Diagram

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two components of `φ` are smooth coordinates of the plane near `p`, with origin `p`. -/
def IsCoordinateSystem (φ : Plane → ℝ × ℝ) (p : Plane) : Prop :=
  ContDiffAt ℝ ∞ φ p ∧ φ p = 0 ∧ Function.Bijective (fderiv ℝ φ p)

/-- The set `S` is a smooth curve near `p`: an axis of smooth coordinates with origin `p`. -/
def IsSmoothCurveAt (S : Set Plane) (p : Plane) : Prop :=
  ∃ φ, IsCoordinateSystem φ p ∧ ∀ᶠ x in 𝓝 p, x ∈ S ↔ (φ x).2 = 0

/-- The set `S` has a transversal double point at `p`: near `p` it is the union of the two axes of
smooth coordinates with origin `p`. -/
def IsTransversalDoublePoint (S : Set Plane) (p : Plane) : Prop :=
  ∃ φ, IsCoordinateSystem φ p ∧ ∀ᶠ x in 𝓝 p, x ∈ S ↔ (φ x).1 = 0 ∨ (φ x).2 = 0

/-- If the second coordinate vanishes along a curve, then it does so on its velocity. -/
theorem snd_fderiv_eq_zero {φ : Plane → ℝ × ℝ} {γ : ℝ → Plane} {s : ℝ} {v : Plane}
    (hφ : ContDiffAt ℝ ∞ φ (γ s)) (hγ : HasDerivAt γ v s) (h : ∀ᶠ t in 𝓝 s, (φ (γ t)).2 = 0) :
    (fderiv ℝ φ (γ s) v).2 = 0 := by
  have h1 := (hφ.differentiableAt (by simp)).hasFDerivAt.snd.comp_hasDerivAt s hγ
  exact h1.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h)

/-- A curve is not smooth at a transversal double point. -/
theorem IsTransversalDoublePoint.not_isSmoothCurveAt {S : Set Plane} {p : Plane}
    (h : IsTransversalDoublePoint S p) : ¬ IsSmoothCurveAt S p := by
  rintro ⟨ψ, ⟨hψ, -, hψb⟩, hψS⟩
  obtain ⟨φ, ⟨hφ, hφ0, hφb⟩, hφS⟩ := h
  let e : Plane ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective (fderiv ℝ φ p)
    (LinearMap.ker_eq_bot.2 hφb.1) (LinearMap.range_eq_top.2 hφb.2)
  have hs := hφ.hasStrictFDerivAt' (f' := (e : Plane →L[ℝ] ℝ × ℝ))
    (hφ.differentiableAt (by simp)).hasFDerivAt (by simp)
  have key : ∀ y : ℝ × ℝ, y.1 = 0 ∨ y.2 = 0 → (fderiv ℝ ψ p (e.symm y)).2 = 0 := fun y hy => by
    have hγ : HasDerivAt (fun a : ℝ => hs.localInverse φ e p (a • y)) (e.symm y) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const y
      rw [one_smul] at h1
      exact hs.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp [hφ0])
    have h0 : hs.localInverse φ e p ((0 : ℝ) • y) = p := by
      rw [zero_smul, ← hφ0, hs.localInverse_apply_image]
    have ht := hγ.continuousAt.tendsto
    have hr := hs.eventually_right_inverse
    rw [hφ0] at hr
    have hr' := ((by fun_prop : Continuous fun a : ℝ => a • y).tendsto' 0 0
      (zero_smul ℝ y)).eventually hr
    simp only [h0] at ht
    have := snd_fderiv_eq_zero (φ := ψ) (h0.symm ▸ hψ) hγ (by
      filter_upwards [hr', ht.eventually hφS, ht.eventually hψS] with a h1 h2 h3
      refine h3.1 (h2.2 ?_)
      rw [h1]
      exact hy.imp (fun h => by simp [h]) fun h => by simp [h])
    rwa [h0] at this
  obtain ⟨x, hx⟩ := hψb.2 (0, 1)
  have hx' : x = (e x).1 • e.symm (1, 0) + (e x).2 • e.symm (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact (e.symm_apply_eq.2 (by ext <;> simp)).symm
  have h1 := congrArg Prod.snd hx
  rw [hx', map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
    key _ (Or.inr rfl), key _ (Or.inl rfl)] at h1
  simp at h1

/-- An immersed smooth curve is near each of its points an axis of smooth coordinates. -/
theorem exists_isCoordinateSystem {γ : ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) {s : ℝ}
    (hs : deriv γ s ≠ 0) : ∃ φ, IsCoordinateSystem φ (γ s) ∧ (∀ᶠ t in 𝓝 s, (φ (γ t)).2 = 0) ∧
      ∀ᶠ x in 𝓝 (γ s), (φ x).2 = 0 → x ∈ Set.range γ := by
  set v := deriv γ s with hv
  let w : Plane := !₂[-v 1, v 0]
  let L : ℝ × ℝ →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun y hy => ?_
    have h0 : y.1 * v 0 + y.2 * -v 1 = 0 := congrArg (fun x : Plane => x 0) hy
    have h1 : y.1 * v 1 + y.2 * v 0 = 0 := congrArg (fun x : Plane => x 1) hy
    have h2 : v 0 * v 0 + v 1 * v 1 ≠ 0 := fun h => hs (by
      ext i
      fin_cases i <;> simp <;> nlinarith)
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h2) ((mul_eq_zero.1 ?_).resolve_right h2)
    · linear_combination v 0 * h0 + v 1 * h1
    · linear_combination v 0 * h1 - v 1 * h0
  let e : (ℝ × ℝ) ≃L[ℝ] Plane :=
    (LinearMap.linearEquivOfInjective L.toLinearMap hL (by simp)).toContinuousLinearEquiv
  have hΦ : ContDiff ℝ ∞ fun y : ℝ × ℝ => γ y.1 + y.2 • w :=
    (hγ.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hΦ' : HasFDerivAt (fun y : ℝ × ℝ => γ y.1 + y.2 • w) (e : ℝ × ℝ →L[ℝ] Plane) (s, 0) := by
    have h := ((hγ.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, (0 : ℝ))
      hasFDerivAt_fst).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).smul_const w)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hΦs := hΦ.contDiffAt.hasStrictFDerivAt' hΦ' (by simp)
  have hp : γ s + (0 : ℝ) • w = γ s := by rw [zero_smul, add_zero]
  have hg : ContDiffAt ℝ ∞ (hΦs.localInverse _ e (s, 0)) (γ s + (0 : ℝ) • w) :=
    hΦ.contDiffAt.to_localInverse hΦ' (by simp)
  have h0 : hΦs.localInverse _ e (s, 0) (γ s + (0 : ℝ) • w) = (s, 0) := hΦs.localInverse_apply_image
  have hf := hΦs.to_localInverse.hasFDerivAt.sub_const (s, (0 : ℝ))
  have hl := (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually hΦs.eventually_left_inverse
  have hr := hΦs.eventually_right_inverse
  simp only [hp] at hg h0 hf hl hr
  refine ⟨_, ⟨hg.sub (contDiffAt_const (c := (s, (0 : ℝ)))), by rw [h0, sub_self], ?_⟩,
    hl.mono fun t ht => ?_, hr.mono fun x hx h => ?_⟩
  · rw [hf.fderiv]
    exact e.symm.bijective
  · rw [zero_smul, add_zero] at ht
    rw [ht]
    exact sub_self _
  · rw [Prod.snd_sub, sub_zero] at h
    rw [h, zero_smul, add_zero] at hx
    exact ⟨_, hx⟩

variable {n : ℕ}

/-- A property of the points of the curve near the parameters over `p` holds for all points of the
curve near `p`. -/
theorem eventually_of_branches (D : PlaneDiagram n) (P : Plane → Prop) {p : Plane}
    (h : ∀ i t, D i t = p → ∀ᶠ u in 𝓝 t, P (D i u)) :
    ∀ᶠ x in 𝓝 p, x ∈ ⋃ i, Set.range (D i) → P x := by
  have key : ∀ i, ∀ᶠ x in 𝓝 p, ∀ t ∈ Set.Icc 0 (2 * Real.pi), D i t = x → P x := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases ht : D i t = p
    · exact ((continuous_snd.tendsto (p, t)).eventually (h i t ht)).mono fun z hz e => e ▸ hz
    · have hU := (isOpen_ne_fun ((D.contDiff i).continuous.comp continuous_snd)
        continuous_fst).mem_nhds (x := (p, t)) ht
      exact Filter.mem_of_superset hU fun z hz e => (hz e).elim
  filter_upwards [Filter.eventually_all.2 key] with x hx hS
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hS
  obtain ⟨u, hu, e⟩ := (D.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
  exact hx i u (Set.Ico_subset_Icc_self hu) e.symm

/-- A property of the points near one parameter holds near every parameter of the same point of the
circles. -/
theorem eventually_of_sameParam (D : PlaneDiagram n) (P : Plane → Prop) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) (hP : ∀ᶠ u in 𝓝 s, P (D i u)) : ∀ᶠ u in 𝓝 t, P (D j u) := by
  obtain ⟨rfl, m, hm⟩ := h
  refine (((continuous_add_const (m * (2 * Real.pi))).tendsto' t s (by linarith)).eventually
    hP).mono fun u hu => ?_
  rwa [(D.periodic i).int_mul m u] at hu

/-- The curve of a diagram is smooth at a point that is not a crossing. -/
theorem isSmoothCurveAt_of_notMem_crossings (D : PlaneDiagram n) {p : Plane}
    (hp : p ∈ ⋃ i, Set.range (D i)) (h : p ∉ D.crossings) :
    IsSmoothCurveAt (⋃ i, Set.range (D i)) p := by
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hp
  obtain ⟨φ, hφ, hγ, hr⟩ := exists_isCoordinateSystem (D.contDiff i) (D.deriv_ne_zero i s)
  refine ⟨φ, hφ, ?_⟩
  have hb := eventually_of_branches D (fun x => (φ x).2 = 0) fun j t ht =>
    eventually_of_sameParam D (fun x => (φ x).2 = 0)
      (by_contra fun hne => h ⟨i, j, s, t, rfl, ht, hne⟩) hγ
  filter_upwards [hr, hb] with x h1 h2
  exact ⟨h2, fun h => Set.mem_iUnion.2 ⟨i, h1 h⟩⟩

/-- Two linearly independent vectors span the plane. -/
theorem exists_eq_smul_add_smul {u v : Plane} (h : LinearIndependent ℝ ![u, v]) (x : Plane) :
    ∃ a b : ℝ, a • u + b • v = x := by
  have hx : x ∈ Submodule.span ℝ (Set.range ![u, v]) :=
    h.span_eq_top_of_card_eq_finrank (by simp) ▸ Submodule.mem_top
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hx

/-- The curve of a diagram has a transversal double point at each crossing. -/
theorem isTransversalDoublePoint_of_mem_crossings (D : PlaneDiagram n) {p : Plane}
    (h : p ∈ D.crossings) : IsTransversalDoublePoint (⋃ i, Set.range (D i)) p := by
  obtain ⟨i, j, s, t, rfl, ht, hne⟩ := h
  obtain ⟨φ, hφ, hγ, hr⟩ := exists_isCoordinateSystem (D.contDiff i) (D.deriv_ne_zero i s)
  obtain ⟨ψ, hψ, hδ, hq⟩ := exists_isCoordinateSystem (D.contDiff j) (D.deriv_ne_zero j t)
  have hu := snd_fderiv_eq_zero hφ.1 ((D.contDiff i).differentiable (by simp) s).hasDerivAt hγ
  have hv := snd_fderiv_eq_zero hψ.1 ((D.contDiff j).differentiable (by simp) t).hasDerivAt hδ
  rw [ht] at hψ hq hv
  have hd := (hφ.1.differentiableAt (by simp)).hasFDerivAt.snd.prodMk
    (hψ.1.differentiableAt (by simp)).hasFDerivAt.snd
  have hspan := exists_eq_smul_add_smul (D.transversal ht.symm hne)
  refine ⟨fun x => ((φ x).2, (ψ x).2), ⟨(contDiff_snd.contDiffAt.comp _ hφ.1).prodMk
    (contDiff_snd.contDiffAt.comp _ hψ.1), by simp [hφ.2.1, hψ.2.1], ?_⟩, ?_⟩
  · have hinj : Function.Injective (fderiv ℝ (fun x => ((φ x).2, (ψ x).2)) (D i s)) := by
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨a, b, rfl⟩ := hspan x
      have h1 : (fderiv ℝ φ (D i s) (a • deriv (D i) s + b • deriv (D j) t)).2 = 0 :=
        congrArg Prod.fst hx
      have h2 : (fderiv ℝ ψ (D i s) (a • deriv (D i) s + b • deriv (D j) t)).2 = 0 :=
        congrArg Prod.snd hx
      rw [map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd] at h1 h2
      rw [hu, smul_zero, zero_add, smul_eq_mul, mul_eq_zero] at h1
      rw [hv, smul_zero, add_zero, smul_eq_mul, mul_eq_zero] at h2
      obtain rfl := h1.resolve_right fun h => by
        obtain ⟨y, hy⟩ := hφ.2.2.2 (0, 1)
        obtain ⟨c, d, rfl⟩ := hspan y
        simpa [hu, h] using congrArg Prod.snd hy
      obtain rfl := h2.resolve_right fun h => by
        obtain ⟨y, hy⟩ := hψ.2.2.2 (0, 1)
        obtain ⟨c, d, rfl⟩ := hspan y
        simpa [hv, h] using congrArg Prod.snd hy
      rw [zero_smul, zero_smul, add_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun x => ((φ x).2, (ψ x).2)) (D i s)).toLinearMap) (by simp)).1 hinj⟩
  · have hb := eventually_of_branches D (fun x => (φ x).2 = 0 ∨ (ψ x).2 = 0) (p := D i s)
      fun k u hu => by
        rcases D.no_triple ht.symm (ht.trans hu.symm) with h | h | h
        · exact (hne h).elim
        · exact eventually_of_sameParam D (fun x => (φ x).2 = 0 ∨ (ψ x).2 = 0) h
            (hδ.mono fun _ => Or.inr)
        · exact eventually_of_sameParam D (fun x => (φ x).2 = 0 ∨ (ψ x).2 = 0) h
            (hγ.mono fun _ => Or.inl)
    filter_upwards [hr, hq, hb] with x h1 h2 h3
    exact ⟨h3, fun h => Set.mem_iUnion.2 (h.elim (fun h => ⟨i, h1 h⟩) fun h => ⟨j, h2 h⟩)⟩

/-- **The crossings of a diagram are the transversal double points of its curve.** -/
theorem crossings_eq (D : PlaneDiagram n) :
    D.crossings = {p | IsTransversalDoublePoint (⋃ i, Set.range (D i)) p} := by
  refine Set.ext fun p => ⟨isTransversalDoublePoint_of_mem_crossings D, fun h => ?_⟩
  obtain ⟨φ, hφ, hS⟩ := id h
  exact by_contra fun hp => h.not_isSmoothCurveAt (isSmoothCurveAt_of_notMem_crossings D
    (hS.self_of_nhds.2 (by simp [hφ.2.1])) hp)

/-- **The crossings of a diagram are the singular points of its curve.** -/
theorem mem_crossings_iff (D : PlaneDiagram n) {p : Plane} (hp : p ∈ ⋃ i, Set.range (D i)) :
    p ∈ D.crossings ↔ ¬ IsSmoothCurveAt (⋃ i, Set.range (D i)) p :=
  ⟨fun h => (isTransversalDoublePoint_of_mem_crossings D h).not_isSmoothCurveAt,
    fun h => by_contra fun h' => h (isSmoothCurveAt_of_notMem_crossings D hp h')⟩

end Checks.PlaneDiagramCrossings
