/-
The cone of maps to the circle that turn forward along one field.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The cone of maps that turn forward along one field

Turning forward along a field is a pointwise condition that is convex in the vector, so a field
tangent to the boundary exists as soon as every point has one forward vector.  On a compact
manifold the condition is open: a map multiplied by a high power of a forward map is forward.  It
also passes to roots.

## Main results

* `Circle.exists_field_pos_on_family`, `Circle.exists_field_pos_on`,
  `Circle.exists_field_angularSpeed_pos`: a field from one vector at each point.
* `Circle.eventually_angularSpeed_pow_mul_pos`: openness.
* `Circle.contMDiff_of_pow`, `Circle.angularSpeed_pos_of_pow`: roots.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Circle

section Field

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

omit [T2Space W] [SigmaCompactSpace W] in
/-- A vector with vanishing coordinate `0` in the chart at `x₀` has vanishing coordinate `0` in
the chart at a boundary point `z` of that chart. -/
theorem tangentCoordChange_symm_apply_zero {x₀ z : W} (hz : z ∈ (extChartAt (𝓡∂ n) x₀).source)
    (hzb : (𝓡∂ n).IsBoundaryPoint z) {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    (tangentCoordChange (𝓡∂ n) x₀ z z v) 0 = 0 := by
  set L := tangentCoordChange (𝓡∂ n) z x₀ z with hL
  set R := tangentCoordChange (𝓡∂ n) x₀ z z with hR
  have hz' := mem_extChartAt_source (I := 𝓡∂ n) z
  have hRL : ∀ u, R (L u) = u := fun u => by
    rw [hR, hL, tangentCoordChange_comp ⟨⟨hz', hz⟩, hz'⟩, tangentCoordChange_self hz']
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
  have hK : ∀ u, u ∈ K ↔ u 0 = 0 := fun u => Iff.rfl
  have hLK : ∀ u ∈ K, L.toLinearMap u ∈ K := fun u hu =>
    (hK _).2 (Manifold.tangentCoordChange_apply_zero hz hzb ((hK u).1 hu))
  have hinj : Function.Injective (L.toLinearMap.restrict hLK) := fun a b hab => by
    have h := congrArg (fun u : K => R u.1) hab
    simp only [LinearMap.restrict_apply, ContinuousLinearMap.coe_coe, hRL] at h
    exact Subtype.ext h
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨v, (hK v).2 hv⟩
  have hu' : L u.1 = v := congrArg Subtype.val hu
  rw [← hu', hRL]
  exact (hK _).1 u.2

omit [T2Space W] [SigmaCompactSpace W] in
/-- The angular speed along a smooth local field is continuous. -/
theorem continuousOn_angularSpeed {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {U : Set W} (hU : IsOpen U)
    {σ : (y : W) → TangentSpace (𝓡∂ n) y}
    (hσ : ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ n) W)) U) :
    ContinuousOn (fun y => angularSpeed (𝓡∂ n) g y (σ y)) U := by
  intro y hy
  have hv := (hσ y hy).contMDiffAt (hU.mem_nhds hy)
  exact (((contMDiff_re hg).continuous.continuousAt.mul
    (Manifold.contMDiffAt_mfderiv_apply (contMDiff_im hg y) hv).continuousAt).sub
    ((contMDiff_im hg).continuous.continuousAt.mul
      (Manifold.contMDiffAt_mfderiv_apply (contMDiff_re hg y) hv).continuousAt)).continuousWithinAt

/-- **A positive field from positive vectors.**  If at every point some one vector, tangent to the
boundary at boundary points, makes positive those of finitely many continuous families of
functionals whose closed sets contain the point, then some smooth field tangent to the boundary
makes each family positive on its set. -/
theorem exists_field_pos_on_family {ι : Type*} [Finite ι]
    {ℓ : ι → W → EuclideanSpace ℝ (Fin n) → ℝ} (hlin : ∀ i x, IsLinearMap ℝ (ℓ i x))
    (hcts : ∀ (i : ι) (U : Set W) (σ : (y : W) → TangentSpace (𝓡∂ n) y), IsOpen U →
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ n) W)) U →
        ContinuousOn (fun y => ℓ i y (σ y)) U)
    {A : ι → Set W} (hA : ∀ i, IsClosed (A i))
    (h : ∀ x, ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ ∀ i, x ∈ A i → 0 < ℓ i x X) :
    ∃ v : (x : W) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) ∧
      ∀ i, ∀ x ∈ A i, 0 < ℓ i x (v x) := by
  let t : (x : W) → Set (TangentSpace (𝓡∂ n) x) := fun x =>
    {u | ((𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) u 0 = 0) ∧
      ∀ i, x ∈ A i → 0 < ℓ i x u}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x a ha b hb p q hp hq hpq
    refine ⟨fun hx => ?_, fun i hxA => ?_⟩
    · have key : ∀ u w : EuclideanSpace ℝ (Fin n), u 0 = 0 → w 0 = 0 → (p • u + q • w) 0 = 0 :=
        fun u w hu hw => by simp [hu, hw]
      exact key a b (ha.1 hx) (hb.1 hx)
    · have h1 : ℓ i x (p • (show EuclideanSpace ℝ (Fin n) from a) +
          q • (show EuclideanSpace ℝ (Fin n) from b)) = p * ℓ i x a + q * ℓ i x b := by
        rw [(hlin i x).map_add, (hlin i x).map_smul, (hlin i x).map_smul]; rfl
      show 0 < ℓ i x _
      erw [h1]
      rcases hp.lt_or_eq with hp' | hp'
      · exact add_pos_of_pos_of_nonneg (mul_pos hp' (ha.2 i hxA)) (mul_nonneg hq (hb.2 i hxA).le)
      · rw [← hp', zero_mul, zero_add]
        exact mul_pos (by linarith) (hb.2 i hxA)
  suffices hloc : ∀ x₀ : W, ∃ U ∈ 𝓝 x₀, ∃ σ : (y : W) → TangentSpace (𝓡∂ n) y,
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ n) W)) U ∧
        ∀ y ∈ U, σ y ∈ t y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ n)
      (TangentSpace (𝓡∂ n)) (n := ⊤) t ht hloc
    exact ⟨fun x => s x, s.contMDiff, fun x => (hs x).1, fun i x => (hs x).2 i⟩
  intro x₀
  obtain ⟨X, hX0, hX⟩ := h x₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x₀ with he
  set σ : (y : W) → TangentSpace (𝓡∂ n) y := fun y => e.symm y X with hσ
  have hσs : ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞
      (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ n) W)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := X)).congr fun y hy => ?_
    simp [hσ, hy]
  have hσc : ∀ y ∈ (extChartAt (𝓡∂ n) x₀).source,
      σ y = tangentCoordChange (𝓡∂ n) x₀ y y X := fun y hy => by
    rw [extChartAt_source] at hy
    rw [hσ, tangentCoordChange, ← TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ n) hy]
    exact (e.symmL_apply (R := ℝ) 
      (by rw [he, TangentBundle.trivializationAt_baseSet]; exact hy) X).symm
  have hx₀ := mem_extChartAt_source (I := 𝓡∂ n) x₀
  have hbase : e.baseSet = (extChartAt (𝓡∂ n) x₀).source := by
    rw [he, TangentBundle.trivializationAt_baseSet, extChartAt_source]
  let P : Set W := ⋂ i, (e.baseSet ∩ (fun y => ℓ i y (σ y)) ⁻¹' Ioi 0) ∪ (A i)ᶜ
  have hopen : IsOpen (e.baseSet ∩ P) := e.open_baseSet.inter <| isOpen_iInter_of_finite fun i =>
    ((hcts i _ σ e.open_baseSet hσs).isOpen_inter_preimage e.open_baseSet isOpen_Ioi).union
      (hA i).isOpen_compl
  have hpos : x₀ ∈ P := mem_iInter.2 fun i => by
    by_cases hi : x₀ ∈ A i
    · refine .inl ⟨hbase ▸ hx₀, ?_⟩
      show 0 < ℓ i x₀ (σ x₀)
      rw [hσc x₀ hx₀]
      erw [tangentCoordChange_self hx₀]
      exact hX i hi
    · exact .inr hi
  have hP : ∀ y ∈ P, ∀ i, y ∈ A i → 0 < ℓ i y (σ y) := fun y hy i hi =>
    ((mem_iInter.1 hy i).resolve_right (not_not.2 hi)).2
  by_cases hb : (𝓡∂ n).IsBoundaryPoint x₀
  · refine ⟨_, hopen.mem_nhds ⟨hbase ▸ hx₀, hpos⟩, σ, hσs.mono inter_subset_left,
      fun y hy => ⟨fun hyb => ?_, hP y hy.2⟩⟩
    have hy' : y ∈ (extChartAt (𝓡∂ n) x₀).source := hbase ▸ hy.1
    rw [hσc y hy']
    exact tangentCoordChange_symm_apply_zero hy' hyb (hX0 hb)
  · have hi : IsOpen ((𝓡∂ n).interior W) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
    refine ⟨_, (hopen.inter hi).mem_nhds ⟨⟨hbase ▸ hx₀, hpos⟩,
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb⟩, σ,
      hσs.mono fun y hy => hy.1.1, fun y hy => ⟨fun hyb => ?_, hP y hy.1.2⟩⟩
    exact absurd hyb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy.2)

/-- The case of one family: a field positive on a closed set. -/
theorem exists_field_pos_on {ℓ : W → EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : ∀ x, IsLinearMap ℝ (ℓ x))
    (hcts : ∀ (U : Set W) (σ : (y : W) → TangentSpace (𝓡∂ n) y), IsOpen U →
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ n) W)) U →
        ContinuousOn (fun y => ℓ y (σ y)) U)
    {A : Set W} (hA : IsClosed A)
    (h : ∀ x ∈ A, ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ 0 < ℓ x X) :
    ∃ v : (x : W) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) ∧
      ∀ x ∈ A, 0 < ℓ x (v x) := by
  have hvec : ∀ x, ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ ∀ _ : Unit, x ∈ A → 0 < ℓ x X := fun x => by
    by_cases hx : x ∈ A
    · exact (h x hx).imp fun X hX => ⟨hX.1, fun _ _ => hX.2⟩
    · exact ⟨0, fun _ => rfl, fun _ hx' => absurd hx' hx⟩
  obtain ⟨v, hv, htan, hpos⟩ := exists_field_pos_on_family (ι := Unit) (ℓ := fun _ => ℓ)
    (fun _ => hlin) (fun _ => hcts) (A := fun _ => A) (fun _ => hA) hvec
  exact ⟨v, hv, htan, hpos ()⟩

/-- **A forward field from forward vectors.**  If every point of a closed set has a vector along
which a smooth map to the circle turns forward, tangent to the boundary at boundary points, then
some smooth field tangent to the boundary turns it forward on that set. -/
theorem exists_field_angularSpeed_pos_on {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {A : Set W} (hA : IsClosed A)
    (h : ∀ x ∈ A, ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ 0 < angularSpeed (𝓡∂ n) g x X) :
    ∃ v : (x : W) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) ∧
      ∀ x ∈ A, 0 < angularSpeed (𝓡∂ n) g x (v x) :=
  exists_field_pos_on (fun x => ⟨fun X Y => by simp only [angularSpeed, map_add]; ring,
      fun c X => by simp only [angularSpeed, map_smul, smul_eq_mul]; ring⟩)
    (fun _ _ hU hσ => continuousOn_angularSpeed hg hU hσ) hA h

/-- If every point has a forward vector tangent to the boundary there, one smooth field tangent to
the boundary turns the map forward everywhere. -/
theorem exists_field_angularSpeed_pos {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (h : ∀ x, ∃ X : EuclideanSpace ℝ (Fin n),
      ((𝓡∂ n).IsBoundaryPoint x → X 0 = 0) ∧ 0 < angularSpeed (𝓡∂ n) g x X) :
    ∃ v : (x : W) → TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) ∧
      ∀ x, 0 < angularSpeed (𝓡∂ n) g x (v x) := by
  obtain ⟨v, hv, htan, hpos⟩ := exists_field_angularSpeed_pos_on hg isClosed_univ fun x _ => h x
  exact ⟨v, hv, htan, fun x => hpos x (mem_univ x)⟩

end Field

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Forward maps form an open cone.**  On a compact manifold, any smooth map times a high power
of a forward map is forward along the same field. -/
theorem eventually_angularSpeed_pow_mul_pos [IsManifold I ∞ M] [CompactSpace M] {g h : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    (hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (h y : ℂ)) {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (hpos : ∀ x, 0 < angularSpeed I g x (v x)) :
    ∀ᶠ m : ℕ in atTop, ∀ x, 0 < angularSpeed I (fun y => g y ^ m * h y) x (v x) := by
  obtain ⟨ε, hε, hεg⟩ : ∃ ε > 0, ∀ x, ε ≤ angularSpeed I g x (v x) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨1, one_pos, fun x => hM.elim x⟩
    · obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (contMDiff_angularSpeed hg hv).continuous.continuousOn
      exact ⟨_, hpos x₁, fun x => hx₁ (mem_univ x)⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_angularSpeed hh hv).continuous.continuousOn
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C / ε)
  refine eventually_atTop.2 ⟨m₀, fun m hm x => ?_⟩
  have h1 : angularSpeed I (fun y => g y ^ m * h y) x (v x) =
      m * angularSpeed I g x (v x) + angularSpeed I h x (v x) := by
    exact (angularSpeed_mul (contMDiff_pow (hg.of_le (by simp)) m) (hh.of_le (by simp)) _).trans
      (congrArg (· + angularSpeed I h x (v x)) (angularSpeed_pow (hg.of_le (by simp)) _ m))
  have h2 := hC x (mem_univ x)
  rw [Real.norm_eq_abs, abs_le] at h2
  have h3 : C < (m : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hm₀
    have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left (hεg x) (Nat.cast_nonneg m)
  rw [h1]
  linarith

/-- A continuous root of a smooth map to the circle is smooth. -/
theorem contMDiff_of_pow {g : M → Circle} {k : ℕ} (hk : k ≠ 0) {n : WithTop ℕ∞} (hgc : Continuous g)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => ((g y ^ k : Circle) : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ) := by
  intro x
  set c : ℂ := (g x : ℂ) with hc
  have hc0 : c ≠ 0 := coe_ne_zero _
  set q : ℂ → ℂ := fun u => c * Complex.exp (Complex.log (u / c ^ k) / k) with hq
  have hqs : ContDiffAt ℝ n q (c ^ k) := by
    have h1 : AnalyticAt ℂ q (c ^ k) := by
      refine analyticAt_const.mul (analyticAt_cexp.comp ?_)
      refine AnalyticAt.fun_div ((analyticAt_clog ?_).comp (analyticAt_id.fun_div analyticAt_const
        (pow_ne_zero _ hc0))) analyticAt_const (Nat.cast_ne_zero.2 hk)
      simp [div_self (pow_ne_zero k hc0)]
    exact h1.contDiffAt.restrict_scalars ℝ
  have hev : ∀ᶠ y in 𝓝 x, (g y : ℂ) = q (((g y ^ k : Circle) : ℂ)) := by
    have hcont : ContinuousAt (fun y => (g y : ℂ) / c) x :=
      ((continuous_subtype_val.comp hgc).div_const c).continuousAt
    have hone : (g x : ℂ) / c = 1 := div_self hc0
    have harg : ContinuousAt (fun y => Complex.arg ((g y : ℂ) / c)) x :=
      (Complex.continuousAt_arg (by rw [hone]; exact Complex.one_mem_slitPlane)).comp hcont
    have hmem : ∀ᶠ y in 𝓝 x,
        Complex.arg ((g y : ℂ) / c) ∈ Ioo (-(Real.pi / k)) (Real.pi / k) := by
      refine harg.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;>
      · have : 0 < Real.pi / k := div_pos Real.pi_pos (by positivity)
        simp only [hone, Complex.arg_one]
        linarith
    filter_upwards [hmem] with y hy
    have hw : (g y : ℂ) / c ≠ 0 := div_ne_zero (coe_ne_zero _) hc0
    have h1 := Complex.pow_cpow_nat_inv hk hy.1 hy.2.le
    rw [Complex.cpow_def_of_ne_zero (pow_ne_zero _ hw)] at h1
    rw [hq, coe_pow]
    dsimp only
    rw [← div_pow, div_eq_mul_inv (Complex.log _) (k : ℂ), h1, mul_div_cancel₀ _ hc0]
  exact (ContDiffAt.comp_contMDiffAt (g := q) (by simpa [hc, coe_pow] using hqs) 
      (hg x)).congr_of_eventuallyEq hev

/-- A root of a forward map is forward. -/
theorem angularSpeed_pos_of_pow {g : M → Circle} {k : ℕ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) {x : M} {X : E}
    (hpos : 0 < angularSpeed I (fun y => g y ^ k) x X) : 0 < angularSpeed I g x X := by
  rw [angularSpeed_pow hg X k] at hpos
  exact pos_of_mul_pos_right hpos (Nat.cast_nonneg k)

end Calculus

end Circle
