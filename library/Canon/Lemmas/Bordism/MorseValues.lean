/-
Separating the critical values of a Morse function on a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Separating critical values

An adapted Morse function on a two-dimensional bordism can be changed into one with the same
critical points, all on different levels.

The critical values are moved one at a time.  Let `p` be a critical point of `f`.  Take a bump
function `ρ` which is one near `p` and whose support misses the other critical points and the
parts of the two collars near the ends, and put `f' = f + c ρ`.  Near `p` the new function is
`f + c` and off the support of `ρ` it is `f`, so critical points and their non-degeneracy are
unchanged there.  The transition region, the support of `ρ` minus the open set where `ρ` is one,
is compact and contains no critical point of `f`; hence for small `c` it contains no critical
point of `f + c ρ` either.

## Main results

* `Manifold.exists_pos_forall_not_isCriticalPoint_add_mul`: on a manifold, with or without
  boundary, having no critical point on a compact set is stable under small perturbations.
* `Manifold.isCriticalPoint_congr_add_const`,
  `Manifold.isNondegenerateCriticalPoint_congr_add_const`: critical points and non-degenerate
  critical points depend only on the germ of the function up to an additive constant.
* `BordismB.IsMorseOn.exists_add_criticalValue`: one critical value of an adapted Morse function
  can be moved by any small amount.
* `BordismB.IsMorseOn.exists_injOn`: an adapted Morse function on a two-dimensional bordism can be
  changed into one with the same critical points and pairwise distinct critical values.
* `BordismB.IsMorseOn.exists_injOn_morseIndex`: the same, with the same indices at the critical
  points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Adding a constant to a function near a point does not change whether the point is critical. -/
theorem isCriticalPoint_congr_add_const {f f' : M → ℝ} {x : M} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f' y = f y + c) : IsCriticalPoint I f' x ↔ IsCriticalPoint I f x := by
  have h1 : f' =ᶠ[𝓝 x] f + fun _ => c := h
  have key : ∀ {g g' : M → ℝ} {d : ℝ}, (g' =ᶠ[𝓝 x] g + fun _ => d) →
      IsCriticalPoint I g x → IsCriticalPoint I g' x := by
    intro g g' d hg ⟨hmd, h0⟩
    have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (g + fun _ => d) x :=
      hmd.add mdifferentiableAt_const
    refine ⟨hd.congr_of_eventuallyEq hg, ?_⟩
    rw [hg.mfderiv_eq, mfderiv_add hmd mdifferentiableAt_const, h0, mfderiv_const]
    exact add_zero _
  refine ⟨fun hc => key (d := -c) ?_ hc, fun hc => key h1 hc⟩
  filter_upwards [h] with y hy
  simp [hy]

/-- The differential of a continuously differentiable real function on a manifold is a continuous
real function on the tangent bundle. -/
theorem continuous_mfderiv_apply [IsManifold I 1 M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    Continuous fun ξ : TangentBundle I M => (mfderiv I 𝓘(ℝ, ℝ) f ξ.1 ξ.2 : ℝ) := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, ℝ) f) := hf.continuous_tangentMap le_rfl
  have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ => (q.2 : ℝ) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous
  exact h2.comp h1

/-- Having no critical point on a compact set is stable under small perturbations: if `f` and `g`
are continuously differentiable and `f` has no critical point on the compact set `K`, then for
all small `c` the function `f + c g` has no critical point on `K`. -/
theorem exists_pos_forall_not_isCriticalPoint_add_mul [IsManifold I 1 M] {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 1 g) {K : Set M}
    (hK : IsCompact K) (h : ∀ x ∈ K, ¬ IsCriticalPoint I f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ → ∀ x ∈ K,
      ¬ IsCriticalPoint I (fun y => f y + c * g y) x := by
  have hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x := fun x => (hf x).mdifferentiableAt one_ne_zero
  have hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) g x := fun x => (hg x).mdifferentiableAt one_ne_zero
  -- the differential as a real function on the tangent bundle
  let D : (M → ℝ) → TangentBundle I M → ℝ := fun φ ξ => mfderiv I 𝓘(ℝ, ℝ) φ ξ.1 ξ.2
  have hder : ∀ (c : ℝ) (ξ : TangentBundle I M),
      D (fun y => f y + c * g y) ξ = D f ξ + c * D g ξ := by
    intro c ξ
    have e : (fun y => f y + c * g y) = f + c • g := by
      ext y
      simp
    have h1 := mfderiv_add (hfd ξ.1) ((hgd ξ.1).const_smul c)
    have h2 := const_smul_mfderiv (hgd ξ.1) c
    simp only [D]
    rw [e, h1, h2]
    rfl
  refine hK.induction_on (p := fun S => ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ → ∀ x ∈ S,
      ¬ IsCriticalPoint I (fun y => f y + c * g y) x)
    ⟨1, one_pos, fun _ _ _ hx => absurd hx (by simp)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨δ, hδ, hT⟩
    exact ⟨δ, hδ, fun c hc x hx => hT c hc x (hST hx)⟩
  · rintro S T ⟨δ, hδ, hS⟩ ⟨δ', hδ', hT⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun c hc x hx => ?_⟩
    rcases hx with hx | hx
    · exact hS c (hc.trans_le (min_le_left _ _)) x hx
    · exact hT c (hc.trans_le (min_le_right _ _)) x hx
  · intro x₀ hx₀
    have hne : mfderiv I 𝓘(ℝ, ℝ) f x₀ ≠ 0 := fun h0 => h x₀ hx₀ ⟨hfd x₀, h0⟩
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, D f ⟨x₀, v⟩ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (ContinuousLinearMap.ext hcon)
    let G : ℝ × TangentBundle I M → ℝ := fun q => D f q.2 + q.1 * D g q.2
    have hG : Continuous G :=
      ((continuous_mfderiv_apply hf).comp continuous_snd).add
        (continuous_fst.mul ((continuous_mfderiv_apply hg).comp continuous_snd))
    have hopen : IsOpen {q | G q ≠ 0} := isOpen_ne_fun hG continuous_const
    have hmem : ((0 : ℝ), (⟨x₀, v⟩ : TangentBundle I M)) ∈ {q | G q ≠ 0} := by
      simpa [G] using hv
    obtain ⟨U, N, hU, hN, h0U, hξN, hUN⟩ := isOpen_prod_iff.1 hopen _ _ hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
    have hproj : IsOpen (Bundle.TotalSpace.proj '' N) :=
      (FiberBundle.isOpenMap_proj E (TangentSpace I (M := M))) N hN
    refine ⟨Bundle.TotalSpace.proj '' N,
      mem_nhdsWithin_of_mem_nhds (hproj.mem_nhds ⟨⟨x₀, v⟩, hξN, rfl⟩), δ, hδ, ?_⟩
    rintro c hc _ ⟨ξ, hξ, rfl⟩ ⟨-, hcrit⟩
    have hGne : G (c, ξ) ≠ 0 := hUN (mk_mem_prod (hball (by simpa using hc)) hξ)
    apply hGne
    have h3 : D (fun y => f y + c * g y) ξ = 0 := by
      simp only [D]
      rw [hcrit]
      rfl
    rw [← h3, hder]

/-- At an interior point, adding a constant to a function near the point does not change whether
the point is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint_congr_add_const [FiniteDimensional ℝ E] [IsManifold I 2 M] {f f' : M → ℝ} {x : M} {c : ℝ}
    (hx : I.IsInteriorPoint x) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (h : ∀ᶠ y in 𝓝 x, f' y = f y + c) :
    IsNondegenerateCriticalPointB I f' x ↔ IsNondegenerateCriticalPointB I f x := by
  have hF : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    have h1 : ContDiffWithinAt ℝ 2 (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (range I)
        (extChartAt I x x) := (contMDiffAt_iff.1 hf).2
    rw [writtenInExtChartAt_real] at h1
    exact h1.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  have hF' : ContDiffAt ℝ 2 (fun y => (f ∘ (extChartAt I x).symm) y + c) (extChartAt I x x) :=
    hF.add contDiffAt_const
  have h' : f' ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      fun y => (f ∘ (extChartAt I x).symm) y + c := by
    refine eventuallyEq_of_eventually_eq_comp ?_
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    rw [hy, Function.comp_apply, (extChartAt I x).left_inv hy']
  have e : fderiv ℝ (fun y => (f ∘ (extChartAt I x).symm) y + c) =
      fderiv ℝ (f ∘ (extChartAt I x).symm) := by
    ext1 y
    exact fderiv_add_const c
  rw [isNondegenerateCriticalPoint_iff_of_eventuallyEq hx hF' h',
    isNondegenerateCriticalPoint_iff_of_eventuallyEq hx hF EventuallyEq.rfl, e]

/-- Adding a constant to a function near a point does not change its Hessian in the preferred
chart at the point. -/
theorem chartHessian_congr_add_const {f f' : M → ℝ} {x : M} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f' y = f y + c) : chartHessianB I f' x = chartHessianB I f x := by
  have h' : f' ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      fun y => (f ∘ (extChartAt I x).symm) y + c := by
    refine eventuallyEq_of_eventually_eq_comp ?_
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x] with y hy hy'
    rw [hy, Function.comp_apply, (extChartAt I x).left_inv hy']
  have e : fderivWithin ℝ (fun y => (f ∘ (extChartAt I x).symm) y + c) (range I) =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) := by
    ext1 y
    exact fderivWithin_add_const c
  rw [chartHessianB, chartHessianB, ← e]
  exact h'.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)

/-- Adding a constant to a function near a point does not change its index at the point. -/
theorem morseIndex_congr_add_const {f f' : M → ℝ} {x : M} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f' y = f y + c) : morseIndexB I f' x = morseIndexB I f x := by
  rw [morseIndexB, morseIndexB, chartHessian_congr_add_const h]

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The part of a collar parameter space over the points of the half line with coordinate at most
`r` is compact. -/
theorem isCompact_setOf_coord_le (X : Type*) [TopologicalSpace X] [CompactSpace X] (r : ℝ) :
    IsCompact {q : EuclideanHalfSpace 1 × X | q.1.1 0 ≤ r} := by
  have h1 : {q : EuclideanHalfSpace 1 × X | q.1.1 0 ≤ r} =
      (Manifold.halfLineMk '' Icc 0 r) ×ˢ univ := by
    ext q
    simp only [mem_ofPred_eq, mem_prod, mem_image, mem_Icc, mem_univ, and_true]
    constructor
    · intro hq
      exact ⟨q.1.1 0, ⟨q.1.2, hq⟩, Manifold.halfLineMk_coord q.1⟩
    · rintro ⟨s, ⟨hs0, hsr⟩, hs⟩
      rw [← hs]
      exact (Manifold.halfLineCoord_mk_of_nonneg hs0).le.trans hsr
  rw [h1]
  exact (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ

/-- A point of a bordism off the boundary stays away from the part of the in-collar near the
incoming end. -/
theorem exists_pos_notMem_image_inCollar (W : BordismB M N) {p : W.carrier}
    (hp : p ∉ (𝓡∂ 2).boundary W.carrier) :
    ∃ r : ℝ, 0 < r ∧ p ∉ W.inCollar '' {q | q.1.1 0 ≤ r} := by
  by_cases hpr : p ∈ range W.inCollar
  · obtain ⟨q₀, rfl⟩ := hpr
    have h0 : q₀.1.1 0 ≠ 0 := fun h0 => hp (by
      rw [W.boundary_eq]
      exact Or.inl ⟨q₀, h0, rfl⟩)
    have hpos : 0 < q₀.1.1 0 := lt_of_le_of_ne q₀.1.2 (Ne.symm h0)
    refine ⟨q₀.1.1 0 / 2, half_pos hpos, ?_⟩
    rintro ⟨q, hq, hqq⟩
    rw [W.injective_inCollar hqq] at hq
    have : q₀.1.1 0 ≤ q₀.1.1 0 / 2 := hq
    linarith
  · exact ⟨1, one_pos, fun ⟨q, _, hq⟩ => hpr ⟨q, hq⟩⟩

/-- A point of a bordism off the boundary stays away from the part of the out-collar near the
outgoing end. -/
theorem exists_pos_notMem_image_outCollar (W : BordismB M N) {p : W.carrier}
    (hp : p ∉ (𝓡∂ 2).boundary W.carrier) :
    ∃ r : ℝ, 0 < r ∧ p ∉ W.outCollar '' {q | q.1.1 0 ≤ r} := by
  by_cases hpr : p ∈ range W.outCollar
  · obtain ⟨q₀, rfl⟩ := hpr
    have h0 : q₀.1.1 0 ≠ 0 := fun h0 => hp (by
      rw [W.boundary_eq]
      exact Or.inr ⟨q₀, h0, rfl⟩)
    have hpos : 0 < q₀.1.1 0 := lt_of_le_of_ne q₀.1.2 (Ne.symm h0)
    refine ⟨q₀.1.1 0 / 2, half_pos hpos, ?_⟩
    rintro ⟨q, hq, hqq⟩
    rw [W.injective_outCollar hqq] at hq
    have : q₀.1.1 0 ≤ q₀.1.1 0 / 2 := hq
    linarith
  · exact ⟨1, one_pos, fun ⟨q, _, hq⟩ => hpr ⟨q, hq⟩⟩

/-- Moving one critical value.  Let `f` be an adapted Morse function on a bordism with finitely
many critical points, none of them on the boundary.  For a critical point `p` of `f` and every
small real number `c` there is an adapted Morse function with the same critical points which takes
the value `f p + c` at `p`, agrees with `f` at the other critical points and differs from `f` by
a constant near every critical point: add to `f` the multiple by `c` of a bump function equal to
one near `p`, supported off the parts of the collars near the ends and off the other critical
points. -/
theorem IsMorseOn.exists_add_criticalValue {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) (hfinite : (criticalSet W f).Finite)
    (hint : ∀ x ∈ criticalSet W f, x ∉ (𝓡∂ 2).boundary W.carrier) {p : W.carrier}
    (hp : p ∈ criticalSet W f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, |c| < δ → ∃ f' : W.carrier → ℝ, IsMorseOn W f' a b ∧
      criticalSet W f' = criticalSet W f ∧ f' p = f p + c ∧
      (∀ q ∈ criticalSet W f, q ≠ p → f' q = f q) ∧
      ∀ q ∈ criticalSet W f, ∃ d : ℝ, ∀ᶠ y in 𝓝 q, f' y = f y + d := by
  have hpb : p ∉ (𝓡∂ 2).boundary W.carrier := hint p hp
  obtain ⟨εi, hεi, hin⟩ := h.inCollar
  obtain ⟨εo, hεo, hout⟩ := h.outCollar
  obtain ⟨ri, hri, hpi⟩ := W.exists_pos_notMem_image_inCollar hpb
  obtain ⟨ro, hro, hpo⟩ := W.exists_pos_notMem_image_outCollar hpb
  -- the collar strips
  set r : ℝ := min (min ri ro) (min εi εo) with hr
  have hr0 : 0 < r := lt_min (lt_min hri hro) (lt_min hεi hεo)
  have hrri : r ≤ ri := (min_le_left _ _).trans (min_le_left _ _)
  have hrro : r ≤ ro := (min_le_left _ _).trans (min_le_right _ _)
  have hrεi : r ≤ εi := (min_le_right _ _).trans (min_le_left _ _)
  have hrεo : r ≤ εo := (min_le_right _ _).trans (min_le_right _ _)
  set Kc : Set W.carrier :=
    W.inCollar '' {q | q.1.1 0 ≤ r} ∪ W.outCollar '' {q | q.1.1 0 ≤ r} with hKc
  have hKc_closed : IsClosed Kc :=
    (((isCompact_setOf_coord_le M.carrier r).image W.continuous_inCollar).union
      ((isCompact_setOf_coord_le N.carrier r).image W.continuous_outCollar)).isClosed
  have hpKc : p ∉ Kc := by
    rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hpi ⟨q, le_trans hq hrri, rfl⟩
    · exact hpo ⟨q, le_trans hq hrro, rfl⟩
  have hbd : (𝓡∂ 2).boundary W.carrier ⊆ Kc := by
    rw [W.boundary_eq]
    rintro x (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨q, (le_of_eq hq).trans hr0.le, rfl⟩
    · exact Or.inr ⟨q, (le_of_eq hq).trans hr0.le, rfl⟩
  -- the other critical points
  have hfin : (criticalSet W f \ {p}).Finite := hfinite.subset sdiff_subset
  set U₀ : Set W.carrier := Kcᶜ ∩ (criticalSet W f \ {p})ᶜ with hU₀
  have hU₀_open : IsOpen U₀ := hKc_closed.isOpen_compl.inter hfin.isClosed.isOpen_compl
  have hpU₀ : p ∈ U₀ := ⟨hpKc, fun hq => hq.2 rfl⟩
  -- the bump function
  obtain ⟨ρ, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := 𝓡∂ 2) (hU₀_open.mem_nhds hpU₀)).ex_mem
  have hρ0 : ∀ x, x ∉ U₀ → ρ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hx' => hx (hρ hx')
  set V : Set W.carrier := interior (ρ ⁻¹' {1}) with hV
  have hpV : p ∈ V := mem_interior_iff_mem_nhds.2 ρ.eventuallyEq_one
  have hV1 : ∀ x ∈ V, ρ x = 1 := by
    intro x hx
    have h1 : x ∈ ρ ⁻¹' {1} := interior_subset hx
    exact h1
  set K : Set W.carrier := tsupport ρ \ V with hK
  have hKcomp : IsCompact K := ((isClosed_tsupport ρ).sdiff isOpen_interior).isCompact
  have hKcrit : ∀ x ∈ K, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f x := by
    rintro x ⟨hxT, hxV⟩ hx
    by_cases hxp : x = p
    · exact hxV (hxp ▸ hpV)
    · exact (hρ hxT).2 ⟨hx, hxp⟩
  obtain ⟨δS, hδS, hS⟩ := Manifold.exists_pos_forall_not_isCriticalPoint_add_mul
    (h.contMDiff.of_le (by simp)) (ρ.contMDiff.of_le (by simp)) hKcomp hKcrit
  -- the margin
  have hT : IsCompact (tsupport ρ) := (isClosed_tsupport ρ).isCompact
  have hTne : (tsupport ρ).Nonempty := ⟨p, subset_tsupport _ (by simp)⟩
  obtain ⟨xm, hxm, hmin⟩ := hT.exists_isMinOn hTne h.contMDiff.continuous.continuousOn
  obtain ⟨xM, hxM, hmax⟩ := hT.exists_isMaxOn hTne h.contMDiff.continuous.continuousOn
  have hTint : ∀ x ∈ tsupport ρ, x ∉ (𝓡∂ 2).boundary W.carrier := fun x hx hxb =>
    (hρ hx).1 (hbd hxb)
  have hma : a < f xm := (h.mem_Ioo xm (hTint xm hxm)).1
  have hMb : f xM < b := (h.mem_Ioo xM (hTint xM hxM)).2
  set η : ℝ := min (f xm - a) (b - f xM) with hη'
  have hη : 0 < η := lt_min (sub_pos.2 hma) (sub_pos.2 hMb)
  refine ⟨min δS η, lt_min hδS hη, fun c hc => ?_⟩
  have hcS : |c| < δS := hc.trans_le (min_le_left _ _)
  have hcη : |c| < η := hc.trans_le (min_le_right _ _)
  set f' : W.carrier → ℝ := fun y => f y + c * ρ y with hf'
  -- near a point off the transition region the new function is the old one plus a constant
  have hgerm : ∀ x, x ∉ K → ∃ d : ℝ, ∀ᶠ y in 𝓝 x, f' y = f y + d := by
    intro x hx
    by_cases hxV : x ∈ V
    · refine ⟨c, ?_⟩
      filter_upwards [isOpen_interior.mem_nhds hxV] with y hy
      simp [hf', hV1 y hy]
    · have hxT : x ∉ tsupport ρ := fun hxT => hx ⟨hxT, hxV⟩
      refine ⟨0, ?_⟩
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hxT] with y hy
      simp [hf', image_eq_zero_of_notMem_tsupport hy]
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f' x ↔
      Manifold.IsCriticalPoint (𝓡∂ 2) f x := by
    intro x
    by_cases hx : x ∈ K
    · exact iff_of_false (hS c hcS x hx) (hKcrit x hx)
    · obtain ⟨d, hd⟩ := hgerm x hx
      exact Manifold.isCriticalPoint_congr_add_const hd
  refine ⟨f', ⟨?_, h.lt, ⟨r, hr0, ?_⟩, ⟨r, hr0, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_,
    fun q hq => hgerm q fun hqK => hKcrit q hqK hq⟩
  · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun y : W.carrier => c • ρ y :=
      (contMDiff_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (c := c)).smul ρ.contMDiff
    exact h.contMDiff.add h1
  · intro q hq
    have : ρ (W.inCollar q) = 0 := hρ0 _ fun hx => hx.1 (Or.inl ⟨q, hq.le, rfl⟩)
    simp only [hf', this, mul_zero, add_zero]
    exact hin q (hq.trans_le hrεi)
  · intro q hq
    have : ρ (W.outCollar q) = 0 := hρ0 _ fun hx => hx.1 (Or.inr ⟨q, hq.le, rfl⟩)
    simp only [hf', this, mul_zero, add_zero]
    exact hout q (hq.trans_le hrεo)
  · intro x hx
    by_cases hxT : x ∈ tsupport ρ
    · have h1 : f xm ≤ f x := hmin hxT
      have h2 : f x ≤ f xM := hmax hxT
      have h3 : |c * ρ x| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg ρ.nonneg]
        exact mul_le_of_le_one_right (abs_nonneg c) ρ.le_one
      have h4 := abs_le.1 h3
      have h5 : η ≤ f xm - a := min_le_left _ _
      have h6 : η ≤ b - f xM := min_le_right _ _
      constructor
      · show a < f x + c * ρ x
        linarith
      · show f x + c * ρ x < b
        linarith
    · have : ρ x = 0 := image_eq_zero_of_notMem_tsupport hxT
      simp only [hf', this, mul_zero, add_zero]
      exact h.mem_Ioo x hx
  · intro x hx
    have hxf : Manifold.IsCriticalPoint (𝓡∂ 2) f x := (hcrit x).1 hx
    have hxK : x ∉ K := fun hxK => hS c hcS x hxK hx
    obtain ⟨d, hd⟩ := hgerm x hxK
    have hxi : (𝓡∂ 2).IsInteriorPoint x :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 (hint x hxf)
    exact (Manifold.isNondegenerateCriticalPoint_congr_add_const hxi
      ((h.contMDiff x).of_le (by decide)) hd).2 (h.nondegenerate x hxf)
  · ext x
    exact hcrit x
  · show f p + c * ρ p = f p + c
    rw [ρ.eq_one, mul_one]
  · intro q hq hqp
    have : ρ q = 0 := hρ0 q fun hx => hx.2 ⟨hq, hqp⟩
    show f q + c * ρ q = f q
    rw [this, mul_zero, add_zero]

/-- An adapted Morse function on a two-dimensional bordism with finitely many critical points,
none of them on the boundary, can be changed, without changing its critical points, into an
adapted Morse function whose critical points lie on pairwise distinct levels and which differs
from the given one by a constant near every critical point: move the critical values one at a
time by small amounts. -/
theorem IsMorseOn.exists_injOn_of_finite {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) (hfinite : (criticalSet W f).Finite)
    (hint : ∀ x ∈ criticalSet W f, x ∉ (𝓡∂ 2).boundary W.carrier) :
    ∃ f' : W.carrier → ℝ, IsMorseOn W f' a b ∧ criticalSet W f' = criticalSet W f ∧
      Set.InjOn f' (criticalSet W f') ∧
      ∀ q ∈ criticalSet W f, ∃ d : ℝ, ∀ᶠ y in 𝓝 q, f' y = f y + d := by
  classical
  have key : ∀ S : Finset W.carrier, (S : Set W.carrier) ⊆ criticalSet W f →
      ∃ f' : W.carrier → ℝ, IsMorseOn W f' a b ∧ criticalSet W f' = criticalSet W f ∧
        Set.InjOn f' (S : Set W.carrier) ∧
        ∀ q ∈ criticalSet W f, ∃ d : ℝ, ∀ᶠ y in 𝓝 q, f' y = f y + d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨f, h, rfl, by simp, fun q _ => ⟨0, Eventually.of_forall fun y => by simp⟩⟩
    | insert p S hpS ih =>
      intro hS
      have hSsub : (S : Set W.carrier) ⊆ criticalSet W f := fun x hx =>
        hS (by simp [Finset.mem_coe.1 hx])
      have hpC : p ∈ criticalSet W f := hS (by simp)
      obtain ⟨f₁, h₁, hC₁, hinj₁, hg₁⟩ := ih hSsub
      obtain ⟨δ, hδ, hA⟩ := h₁.exists_add_criticalValue (hC₁ ▸ hfinite) (hC₁ ▸ hint)
        (hC₁ ▸ hpC)
      have hfinB : ((fun q => f₁ q - f₁ p) '' (S : Set W.carrier)).Finite :=
        S.finite_toSet.image _
      obtain ⟨c, hcI, hcB⟩ := ((Ioo_infinite (neg_lt_self hδ)).sdiff hfinB).nonempty
      obtain ⟨f₂, h₂, hC₂, hp₂, hq₂, hg₂⟩ := hA c (abs_lt.2 hcI)
      refine ⟨f₂, h₂, hC₂.trans hC₁, ?_, fun q hq => ?_⟩
      swap
      · obtain ⟨d₁, hd₁⟩ := hg₁ q hq
        obtain ⟨d₂, hd₂⟩ := hg₂ q (hC₁ ▸ hq)
        refine ⟨d₁ + d₂, ?_⟩
        filter_upwards [hd₁, hd₂] with y hy₁ hy₂
        rw [hy₂, hy₁, add_assoc]
      have hS₂ : ∀ q ∈ S, f₂ q = f₁ q := fun q hq =>
        hq₂ q (hC₁ ▸ hSsub hq) fun hqp => hpS (hqp ▸ hq)
      have hne : ∀ q ∈ S, f₂ p ≠ f₂ q := by
        intro q hq heq
        rw [hp₂, hS₂ q hq] at heq
        exact hcB ⟨q, hq, by linarith⟩
      rw [Finset.coe_insert]
      intro x hx y hy hxy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy (hne y hy)
      · exact absurd hxy.symm (hne x hx)
      · exact hinj₁ hx hy (by rw [← hS₂ x hx, ← hS₂ y hy]; exact hxy)
  obtain ⟨f', h', hC, hinj, hg⟩ := key hfinite.toFinset (by simp)
  refine ⟨f', h', hC, ?_, hg⟩
  rw [hC]
  simpa using hinj

/-- **Separating critical values.**  An adapted Morse function on a two-dimensional bordism can be
changed, without changing its critical points, into an adapted Morse function whose critical
points lie on pairwise distinct levels. -/
theorem IsMorseOn.exists_injOn {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) :
    ∃ f' : W.carrier → ℝ, IsMorseOn W f' a b ∧ criticalSet W f' = criticalSet W f ∧
      Set.InjOn f' (criticalSet W f') := by
  obtain ⟨f', h', hC, hinj, -⟩ := h.exists_injOn_of_finite h.finite_criticalSet fun _ hx =>
    h.not_mem_boundary_of_mem_criticalSet hx
  exact ⟨f', h', hC, hinj⟩

/-- **Separating critical values, keeping the indices.**  An adapted Morse function on a
two-dimensional bordism can be changed, without changing its critical points or their indices,
into an adapted Morse function whose critical points lie on pairwise distinct levels. -/
theorem IsMorseOn.exists_injOn_morseIndex {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) :
    ∃ f' : W.carrier → ℝ, IsMorseOn W f' a b ∧ criticalSet W f' = criticalSet W f ∧
      Set.InjOn f' (criticalSet W f') ∧ ∀ q ∈ criticalSet W f,
        Manifold.morseIndexB (𝓡∂ 2) f' q = Manifold.morseIndexB (𝓡∂ 2) f q := by
  obtain ⟨f', h', hC, hinj, hg⟩ := h.exists_injOn_of_finite h.finite_criticalSet fun _ hx =>
    h.not_mem_boundary_of_mem_criticalSet hx
  refine ⟨f', h', hC, hinj, fun q hq => ?_⟩
  obtain ⟨d, hd⟩ := hg q hq
  exact Manifold.morseIndex_congr_add_const hd

end BordismB
