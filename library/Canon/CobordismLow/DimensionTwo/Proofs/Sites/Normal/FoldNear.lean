import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.Fold
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Folds near a fold

A family of pairs of times which at one parameter is `(X, m X + ε Y ^ 2)` near a compact set is,
at the nearby parameters and near that set, again a fold `(X, μ X + ε Y ^ 2)` in coordinates
smooth along the fibres.  The change of the times is cut off to all of the plane, so that the fold
is a function on all of the line; a derivative of the critical values with a sign keeps it.

## Main results

* `CobordismLow.DimensionTwo.exists_times_cutoff`: times cut off to all of the plane.
* `CobordismLow.DimensionTwo.exists_straightening`: the first time as a coordinate.
* `CobordismLow.DimensionTwo.exists_isFoldFamily_plane`: fold families on all of the plane.
* `CobordismLow.DimensionTwo.exists_values_near`: critical values on all of the parameters.
* `CobordismLow.DimensionTwo.exists_straightened_foldChart`: fold coordinates after straightening.
* `CobordismLow.DimensionTwo.exists_fold_near`
-/

open Canon.Bordism Set Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type}

/-- A positive function which changes with the parameter only over a compact set stays positive
at the parameters nearby. -/
theorem eventually_forall_pos {X : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {f : X × P → ℝ} {L : Set X} (hL : IsCompact L) {O : Set P} (hO : IsOpen O) {x : P}
    (hxO : x ∈ O) (hf : ContinuousOn f (univ ×ˢ O)) (hx : ∀ e, 0 < f (e, x))
    (hout : ∀ s ∈ O, ∀ e ∉ L, f (e, s) = f (e, x)) : ∀ᶠ s in 𝓝 x, ∀ e, 0 < f (e, s) := by
  have hev : ∀ᶠ s in 𝓝 x, ∀ e ∈ L, 0 < f (e, s) := by
    refine hL.eventually_forall_of_forall_eventually fun e _ ↦ ?_
    have hc := (hf.continuousAt (x := (e, x))
      ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hxO⟩)).eventually_const_lt (hx e)
    exact (continuous_swap.continuousAt (x := (x, e))).eventually hc
  filter_upwards [hev, hO.mem_nhds hxO] with s hs hsO e
  by_cases he : e ∈ L
  · exact hs e he
  · rw [hout s hsO e he]
    exact hx e

omit P in
/-- A smooth function with compact support in an open set of the plane which is one near a compact
part of it. -/
theorem exists_cutoff_near {C U : Set (ℝ × ℝ)} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (χ : ℝ × ℝ → ℝ) (L B : Set (ℝ × ℝ)), ContDiff ℝ ∞ χ ∧ IsCompact L ∧ L ⊆ U ∧ IsOpen B ∧
      C ⊆ B ∧ B ⊆ L ∧ (∀ e ∉ L, χ e = 0) ∧ ∀ e ∈ B, χ e = 1 := by
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC hU hCU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := (⊤ : ℕ∞)) hC.isClosed hCL
  obtain ⟨B, hB, hCB, hB1⟩ := mem_nhdsSet_iff_exists.1 h1
  exact ⟨χ, L, B ∩ interior L, χ.contMDiff.contDiff, hL, hLU, hB.inter isOpen_interior,
    subset_inter hCB hCL, inter_subset_right.trans interior_subset, h0, fun e he ↦ hB1 he.1⟩

/-- Derivatives along a fibre only see the function on that fibre. -/
theorem dirDeriv_congr_slice {f g : (ℝ × ℝ) × P → ℝ} {s : P}
    (h : ∀ e, f (e, s) = g (e, s)) (v e : ℝ × ℝ) :
    dirDeriv f v (e, s) = dirDeriv g v (e, s) := by
  show fderiv ℝ (fun e ↦ f (e, s)) e v = fderiv ℝ (fun e ↦ g (e, s)) e v
  rw [funext h]

/-- Derivatives along the fibres only see the function near the point. -/
theorem dirDeriv_congr [TopologicalSpace P] {f g : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)}
    (hU : IsOpen U) (h : EqOn f g U) (v : ℝ × ℝ) : EqOn (dirDeriv f v) (dirDeriv g v) U :=
  fun _ hq ↦ DFunLike.congr_fun (eventuallyEq_slice_of_eqOn hU h hq).fderiv_eq v

omit P in
/-- A continuous function of the line which outside an interval is a positive multiple of the
identity takes every value. -/
theorem surjective_of_eq_mul_outside {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) {R : ℝ}
    (hout : ∀ a, R < |a| → f a = c * a) : Function.Surjective f :=
  hf.surjective
    ((tendsto_id.const_mul_atTop hc).congr' ((eventually_gt_atTop R).mono fun a ha ↦
      (hout a (ha.trans_le (le_abs_self a))).symm))
    ((tendsto_id.const_mul_atBot hc).congr' ((eventually_lt_atBot (-R)).mono fun a ha ↦
      (hout a ((lt_neg.1 ha).trans_le (neg_le_abs a))).symm))

variable [MetricSpace P]

/-- Pairs of times which at one parameter are a given map near a compact set agree near that set
with times on all of the plane which are that map at the parameter and outside a compact set. -/
theorem exists_times_cutoff {x : P} {T : (ℝ × ℝ) × P → ℝ × ℝ} {U : Set ((ℝ × ℝ) × P)}
    (hU : IsOpen U) (hT : IsSmoothAlongFibres T U) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : ∀ e ∈ C, (e, x) ∈ U) {base : ℝ × ℝ → ℝ × ℝ} (hbase : ContDiff ℝ ∞ base)
    (hTx : ∀ e, (e, x) ∈ U → T (e, x) = base e) :
    ∃ (T' : (ℝ × ℝ) × P → ℝ × ℝ) (L B : Set (ℝ × ℝ)) (O : Set P),
      IsCompact L ∧ IsOpen B ∧ C ⊆ B ∧ B ⊆ L ∧ IsOpen O ∧ x ∈ O ∧
      (∀ s ∈ O, ∀ e ∈ L, (e, s) ∈ U) ∧ IsSmoothAlongFibres T' (univ ×ˢ O) ∧
      (∀ e, T' (e, x) = base e) ∧ (∀ q : (ℝ × ℝ) × P, q.1 ∉ L → T' q = base q.1) ∧
      ∀ q : (ℝ × ℝ) × P, q.1 ∈ B → T' q = T q := by
  obtain ⟨χ, L, B, hχ, hL, hLU, hB, hCB, hBL, hχ0, hχ1⟩ :=
    exists_cutoff_near hC (hU.preimage (Continuous.prodMk_left x)) hCU
  obtain ⟨O₁, hLO₁, hO₁, hxO₁⟩ := _root_.eventually_nhds_iff.1
    (hL.eventually_forall_of_forall_eventually (P := fun s e ↦ (e, s) ∈ U)
      fun e he ↦ (continuous_swap.continuousAt (x := (x, e))).eventually
        (hU.mem_nhds (hLU he :)))
  let T' : (ℝ × ℝ) × P → ℝ × ℝ := fun q ↦ base q.1 + χ q.1 • (T q - base q.1)
  have hT'x : ∀ e, T' (e, x) = base e := fun e ↦ by
    by_cases he : e ∈ L
    · simp [T', show T (e, x) = base e from hTx e (hLU he)]
    · simp [T', hχ0 e he]
  have hT'out : ∀ q : (ℝ × ℝ) × P, q.1 ∉ L → T' q = base q.1 := fun q hq ↦ by
    simp [T', hχ0 q.1 hq]
  have hT'B : ∀ q : (ℝ × ℝ) × P, q.1 ∈ B → T' q = T q := fun q hq ↦ by simp [T', hχ1 q.1 hq]
  have hT' : IsSmoothAlongFibres T' (univ ×ˢ O₁) := by
    refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
    by_cases he : q.1 ∈ L
    · refine ⟨U, hU, hLO₁ q.2 hq.2 q.1 he, ?_⟩
      exact IsSmoothAlongFibres.comp_contDiff
        (g := fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ base z.1 + χ z.1 • (z.2 - base z.1))
        ((hbase.comp contDiff_fst).add ((hχ.comp contDiff_fst).smul
          (contDiff_snd.sub (hbase.comp contDiff_fst))))
        ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk hT) hU
    · exact ⟨Lᶜ ×ˢ univ, hL.isClosed.isOpen_compl.prod isOpen_univ, ⟨he, trivial⟩,
        (IsSmoothAlongFibres.of_contDiff hbase).congr (hL.isClosed.isOpen_compl.prod isOpen_univ)
          fun q hq ↦ hT'out q hq.1⟩
  exact ⟨T', L, B, O₁, hL, hB, hCB, hBL, hO₁, hxO₁, hLO₁, hT', hT'x, hT'out, hT'B⟩

/-- A function which at one parameter and outside a compact set is the first coordinate increases
in it at the parameters nearby. -/
theorem eventually_forall_dirDeriv_pos {x : P} {T₀ : (ℝ × ℝ) × P → ℝ} {O : Set P} (hO : IsOpen O)
    (hxO : x ∈ O) (hT₀ : IsSmoothAlongFibres T₀ (univ ×ˢ O)) {L : Set (ℝ × ℝ)} (hL : IsCompact L)
    (hT₀x : ∀ e, T₀ (e, x) = e.1) (hT₀out : ∀ q : (ℝ × ℝ) × P, q.1 ∉ L → T₀ q = q.1.1) :
    ∀ᶠ s in 𝓝 x, ∀ e, 0 < dirDeriv T₀ (1, 0) (e, s) := by
  have hfst : ∀ q : (ℝ × ℝ) × P, dirDeriv (fun q ↦ q.1.1) (1, 0) q = 1 := fun q ↦ by
    show fderiv ℝ (fun e : ℝ × ℝ ↦ e.1) q.1 (1, 0) = 1
    rw [fderiv_fst]
    rfl
  have hxe : ∀ e, dirDeriv T₀ (1, 0) (e, x) = 1 := fun e ↦
    (dirDeriv_congr_slice (g := fun q ↦ q.1.1) hT₀x _ e).trans (hfst _)
  refine eventually_forall_pos hL hO hxO
    (isSmoothAlongFibres_dirDeriv (isOpen_univ.prod hO) hT₀ (1, 0)).continuousOn
    (fun e ↦ by simp [hxe]) fun s hs e he ↦ ?_
  rw [hxe]
  exact (dirDeriv_congr (hL.isClosed.isOpen_compl.prod hO) (g := fun q ↦ q.1.1)
    (fun q hq ↦ hT₀out q hq.1) _ (x := (e, s)) ⟨he, hs⟩).trans (hfst _)

/-- A function which at one parameter and outside a compact set is the first coordinate is, at
the parameters nearby, the first coordinate of coordinates on all of the plane. -/
theorem exists_straightening {x : P} {T₀ : (ℝ × ℝ) × P → ℝ} {O₁ : Set P} (hO₁ : IsOpen O₁)
    (hxO₁ : x ∈ O₁) (hT₀ : IsSmoothAlongFibres T₀ (univ ×ˢ O₁)) {L : Set (ℝ × ℝ)}
    (hL : IsCompact L) (hT₀x : ∀ e, T₀ (e, x) = e.1)
    (hT₀out : ∀ q : (ℝ × ℝ) × P, q.1 ∉ L → T₀ q = q.1.1) :
    ∃ (O₂ : Set P) (G : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)),
      IsOpen O₂ ∧ x ∈ O₂ ∧ O₂ ⊆ O₁ ∧ G.source = univ ×ˢ O₂ ∧
      (∀ q, G q = ((T₀ q, q.1.2), q.2)) ∧
      IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, q.1.2)) (univ ×ˢ O₂) ∧
      IsSmoothAlongFibres (fun y ↦ (G.symm y).1) (univ ×ˢ O₂) ∧
      (∀ e, G.symm (e, x) = (e, x)) ∧ ∀ y ∈ Lᶜ ×ˢ O₂, G.symm y = y := by
  have hpos₀ := eventually_forall_dirDeriv_pos hO₁ hxO₁ hT₀ hL hT₀x hT₀out
  obtain ⟨O₂, hO₂pos, hO₂, hxO₂⟩ :=
    _root_.eventually_nhds_iff.1 (hpos₀.and (hO₁.eventually_mem hxO₁))
  have hO₂₁ : O₂ ⊆ O₁ := fun s hs ↦ (hO₂pos s hs).2
  have hU₂ : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ O₂) := isOpen_univ.prod hO₂
  have hh : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, q.1.2)) (univ ×ˢ O₂) :=
    (hT₀.mono (prod_mono le_rfl hO₂₁)).prodMk
      (IsSmoothAlongFibres.of_contDiff (g := Prod.snd) contDiff_snd)
  have hline : ∀ {y : ℝ} {s : P}, s ∈ O₂ → ∀ a, HasDerivAt (fun a ↦ T₀ ((a, y), s))
      (dirDeriv T₀ (1, 0) ((a, y), s)) a := fun {y s} hs a ↦
    HasFDerivAt.comp_hasDerivAt (l := fun e ↦ T₀ (e, s)) a
      (hT₀.hasFDerivAt (q := ((a, y), s)) ⟨trivial, hO₂₁ hs⟩)
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a y))
  have hmono : ∀ {y : ℝ} {s : P}, s ∈ O₂ → StrictMono fun a ↦ T₀ ((a, y), s) :=
    fun {y s} hs ↦ strictMono_of_deriv_pos fun a ↦ by
      rw [(hline hs a).deriv]
      exact (hO₂pos s hs).1 _
  have hx₀ : Nonempty ((ℝ × ℝ) × P) := ⟨(0, x)⟩
  obtain ⟨G, hGs, hG, hGinv⟩ := hh.exists_openPartialHomeomorph_of_injOn hU₂ (fun q hq ↦ by
    have hd : HasFDerivAt (fun e : ℝ × ℝ ↦ (T₀ (e, q.2), e.2))
        ((fibreDeriv T₀ q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q.1 :=
      (hT₀.hasFDerivAt ⟨trivial, hO₂₁ hq.2⟩).prodMk hasFDerivAt_snd
    have hinj : Function.Injective
        ((fibreDeriv T₀ q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hv ↦ ?_
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hv
      change b = 0 at hb
      change fibreDeriv T₀ q (a, b) = 0 at ha
      rw [fibreDeriv_eq_dirDeriv, hb, zero_mul, add_zero, mul_eq_zero] at ha
      simp [hb, ha.resolve_right ((hO₂pos q.2 hq.2).1 q.1).ne']
    exact ⟨(LinearMap.linearEquivOfInjective
      ((fibreDeriv T₀ q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap hinj
      rfl).toContinuousLinearEquiv, hd.fderiv.symm⟩) (by
    rintro ⟨⟨a, y⟩, s⟩ hq ⟨⟨a', y'⟩, s'⟩ - e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨e, rfl⟩, rfl⟩ := e
    rw [(hmono hq.2).injective e])
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  have hGt : G.target = univ ×ˢ O₂ := by
    refine Subset.antisymm (fun y hy ↦ ⟨trivial, ?_⟩) fun ⟨⟨X, y⟩, s⟩ hq ↦ ?_
    · have h₂ := (hG (G.symm y)).symm.trans (G.right_inv hy)
      have hm := G.map_target hy
      rw [hGs] at hm
      rw [← congrArg Prod.snd h₂]
      exact hm.2
    · obtain ⟨a, ha⟩ := surjective_of_eq_mul_outside
        (f := fun a ↦ T₀ ((a, y), s)) (R := R) (continuous_iff_continuousAt.2 fun a ↦
          (hline hq.2 a).continuousAt) one_pos (fun a ha ↦ by
          rw [one_mul]
          exact hT₀out ((a, y), s) fun hL' ↦ ha.not_ge ((norm_fst_le (a, y)).trans
            (mem_closedBall_zero_iff.1 (hR hL')))) X
      have e : G ((a, y), s) = ((X, y), s) := by
        rw [hG]; exact Prod.ext (Prod.ext ha rfl) rfl
      exact e ▸ G.map_source (hGs ▸ ⟨trivial, hq.2⟩)
  have hξ : ∀ y : (ℝ × ℝ) × P, y.2 ∈ O₂ → T₀ y = y.1.1 → G.symm y = y := fun y hy hy₀ ↦ by
    have e : G y = y := by rw [hG, hy₀]
    conv_lhs => rw [← e]
    exact G.left_inv (hGs ▸ ⟨trivial, hy⟩)
  rw [hGt] at hGinv
  exact ⟨O₂, G, hO₂, hxO₂, hO₂₁, hGs, hG, hh, hGinv, fun e ↦ hξ _ hxO₂ (hT₀x e),
    fun y hy ↦ hξ y hy.2 (hT₀out y hy.1)⟩

omit [MetricSpace P] in
/-- The derivative of a standard fold across it. -/
theorem dirDeriv_standardFold {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) (ε : ℝ) (q : (ℝ × ℝ) × P) :
    dirDeriv (fun q : (ℝ × ℝ) × P ↦ m₀ q.1.1 + ε * q.1.2 ^ 2) (0, 1) q = 2 * ε * q.1.2 := by
  have hd : HasFDerivAt (fun e : ℝ × ℝ ↦ m₀ e.1 + ε * e.2 ^ 2) _ q.1 :=
    ((hm₀.differentiable (by simp) q.1.1).hasFDerivAt.comp q.1
      (hasFDerivAt_fst (p := q.1))).add ((hasFDerivAt_snd (p := q.1)).pow 2 |>.const_mul ε)
  show fderiv ℝ (fun e : ℝ × ℝ ↦ m₀ e.1 + ε * e.2 ^ 2) q.1 (0, 1) = _
  rw [hd.fderiv]
  simp
  ring

omit [MetricSpace P] in
/-- The second derivative of a standard fold across it. -/
theorem dirDeriv_dirDeriv_standardFold {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) (ε : ℝ)
    (q : (ℝ × ℝ) × P) :
    dirDeriv (dirDeriv (fun q : (ℝ × ℝ) × P ↦ m₀ q.1.1 + ε * q.1.2 ^ 2) (0, 1)) (0, 1) q =
      2 * ε := by
  show fderiv ℝ (fun e : ℝ × ℝ ↦
    dirDeriv (fun q : (ℝ × ℝ) × P ↦ m₀ q.1.1 + ε * q.1.2 ^ 2) (0, 1) (e, q.2)) q.1 (0, 1) = _
  simp_rw [dirDeriv_standardFold hm₀ ε]
  rw [((hasFDerivAt_snd (p := q.1)).const_mul (2 * ε)).fderiv]
  simp

/-- At a parameter at which a fold family is the standard fold, the fold coordinate is the second
coordinate. -/
theorem foldCoord_eq_of_standardFold {G₁ : (ℝ × ℝ) × P → ℝ} {O : Set P} {ε : ℝ}
    (hfold : IsFoldFamily G₁ (univ ×ˢ O) ε) {x : P} (hxO : x ∈ O) {m₀ : ℝ → ℝ}
    (hm₀ : ContDiff ℝ ∞ m₀) (hG₁x : ∀ e : ℝ × ℝ, G₁ (e, x) = m₀ e.1 + ε * e.2 ^ 2) (e : ℝ × ℝ) :
    IsFoldFamily.foldCoord G₁ (univ ×ˢ O) ε (e, x) = e.2 := by
  let b₁ : (ℝ × ℝ) × P → ℝ := fun q ↦ m₀ q.1.1 + ε * q.1.2 ^ 2
  have hyx : ∀ e, dirDeriv G₁ (0, 1) (e, x) = dirDeriv b₁ (0, 1) (e, x) :=
    dirDeriv_congr_slice hG₁x _
  have hη : IsFoldFamily.foldPoint G₁ ((univ : Set (ℝ × ℝ)) ×ˢ O) (e.1, x) = 0 :=
    (hfold.eq_foldPoint (X := e.1) (y := 0) (p := x) ⟨trivial, hxO⟩
      (by rw [hyx, dirDeriv_standardFold hm₀, mul_zero])).symm
  have hw : IsFoldFamily.foldWeight G₁ ((univ : Set (ℝ × ℝ)) ×ˢ O) ε (e, x) = 1 := by
    have hval : ∀ u : ℝ, (1 - u) * (ε * dirDeriv (dirDeriv G₁ (0, 1)) (0, 1)
        ((e.1, (1 - u) * (0 : ℝ) + u * e.2), x)) = (1 - u) * 2 := fun u ↦ by
      rw [dirDeriv_congr_slice (g := dirDeriv b₁ (0, 1)) hyx _ _,
        dirDeriv_dirDeriv_standardFold hm₀]
      linear_combination 2 * (1 - u) * hfold.sign_mul_self
    simp only [IsFoldFamily.foldWeight, hη, hval, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), integral_id]
    norm_num
  rw [IsFoldFamily.foldCoord, hη, hw, Real.sqrt_one, mul_one, sub_zero]

/-- A family of functions of the plane which at one parameter and outside a compact set is
`m X + ε Y ^ 2` is, at the parameters nearby, a fold family on all of the plane, with these
critical values there and at that parameter with these coordinates. -/
theorem exists_isFoldFamily_plane {x : P} {G₁ : (ℝ × ℝ) × P → ℝ} {O₂ : Set P} (hO₂ : IsOpen O₂)
    (hxO₂ : x ∈ O₂) (hG₁ : IsSmoothAlongFibres G₁ (univ ×ˢ O₂)) {L : Set (ℝ × ℝ)}
    (hL : IsCompact L) {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hG₁x : ∀ e : ℝ × ℝ, G₁ (e, x) = m₀ e.1 + ε * e.2 ^ 2)
    (hG₁out : EqOn G₁ (fun q ↦ m₀ q.1.1 + ε * q.1.2 ^ 2) (Lᶜ ×ˢ O₂)) :
    ∃ O₃ : Set P, IsOpen O₃ ∧ x ∈ O₃ ∧ O₃ ⊆ O₂ ∧ IsFoldFamily G₁ (univ ×ˢ O₃) ε ∧
      (∀ X : ℝ, ∀ s ∈ O₃, (s = x ∨ ((X, (0 : ℝ)) : ℝ × ℝ) ∉ L) →
        IsFoldFamily.foldValue G₁ ((univ : Set (ℝ × ℝ)) ×ˢ O₃) (X, s) = m₀ X) ∧
      ∀ e : ℝ × ℝ, IsFoldFamily.foldCoord G₁ (univ ×ˢ O₃) ε (e, x) = e.2 := by
  have hεε : ε * ε = 1 := by rcases hε with e | e <;> norm_num [e]
  have hU₂ : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ O₂) := isOpen_univ.prod hO₂
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  let b₁ : (ℝ × ℝ) × P → ℝ := fun q ↦ m₀ q.1.1 + ε * q.1.2 ^ 2
  have hout₂ : IsOpen (Lᶜ ×ˢ O₂) := hL.isClosed.isOpen_compl.prod hO₂
  have hb₁ : ∀ q, dirDeriv b₁ (0, 1) q = 2 * ε * q.1.2 := dirDeriv_standardFold hm₀ ε
  have hb₂ : ∀ q, dirDeriv (dirDeriv b₁ (0, 1)) (0, 1) q = 2 * ε :=
    dirDeriv_dirDeriv_standardFold hm₀ ε
  have hyx : ∀ e, dirDeriv G₁ (0, 1) (e, x) = 2 * ε * e.2 := fun e ↦
    (dirDeriv_congr_slice hG₁x _ e).trans (hb₁ _)
  have hyout : EqOn (dirDeriv G₁ (0, 1)) (dirDeriv b₁ (0, 1)) (Lᶜ ×ˢ O₂) :=
    dirDeriv_congr hout₂ hG₁out _
  have hpos₁ : ∀ᶠ s in 𝓝 x, ∀ e, 0 < ε * dirDeriv (dirDeriv G₁ (0, 1)) (0, 1) (e, s) := by
    have hxe : ∀ e, ε * dirDeriv (dirDeriv G₁ (0, 1)) (0, 1) (e, x) = 2 := fun e ↦ by
      rw [dirDeriv_congr_slice (g := dirDeriv b₁ (0, 1))
        (fun e ↦ dirDeriv_congr_slice hG₁x _ e) _ e, hb₂]
      linear_combination 2 * hεε
    refine eventually_forall_pos hL hO₂ hxO₂
      (f := fun q ↦ ε * dirDeriv (dirDeriv G₁ (0, 1)) (0, 1) q)
      (continuousOn_const.mul (isSmoothAlongFibres_dirDeriv hU₂
        (isSmoothAlongFibres_dirDeriv hU₂ hG₁ (0, 1)) (0, 1)).continuousOn)
      (fun e ↦ by simp [hxe]) fun s hs e he ↦ ?_
    rw [hxe, dirDeriv_congr hout₂ hyout _ (x := (e, s)) ⟨he, hs⟩, hb₂]
    linear_combination 2 * hεε
  obtain ⟨O₃, hO₃pos, hO₃, hxO₃⟩ :=
    _root_.eventually_nhds_iff.1 (hpos₁.and (hO₂.eventually_mem hxO₂))
  have hO₃₂ : O₃ ⊆ O₂ := fun s hs ↦ (hO₃pos s hs).2
  have hfold : IsFoldFamily G₁ (univ ×ˢ O₃) ε := by
    refine ⟨isOpen_univ.prod hO₃, fun X s ↦ ⟨fun a ha _ _ _ _ ↦ ⟨trivial, ha.2⟩⟩,
      hG₁.mono (prod_mono le_rfl hO₃₂), hε, fun q hq ↦ (hO₃pos q.2 hq.2).1 q.1, ?_⟩
    rintro ⟨⟨X, y⟩, s⟩ ⟨-, hs⟩
    obtain ⟨a, ha⟩ := surjective_of_eq_mul_outside
      (f := fun a ↦ ε * dirDeriv G₁ (0, 1) ((X, a), s)) (R := R) (continuous_const.mul
        (continuousOn_univ.1 ((isSmoothAlongFibres_dirDeriv hU₂ hG₁ (0, 1)).continuousOn.comp
          (by fun_prop) fun a _ ↦ ⟨trivial, hO₃₂ hs⟩))) two_pos (fun a ha ↦ by
        have hL' : ((X, a) : ℝ × ℝ) ∉ L := fun h ↦
          ha.not_ge ((norm_snd_le (X, a)).trans (mem_closedBall_zero_iff.1 (hR h)))
        rw [hyout (x := ((X, a), s)) ⟨hL', hO₃₂ hs⟩, hb₁]
        linear_combination 2 * a * hεε) 0
    refine ⟨a, ⟨trivial, hs⟩, ?_⟩
    simpa [(hε.elim (fun e ↦ by simp [e]) fun e ↦ by simp [e] : ε ≠ 0)] using ha
  have hμ₀val : ∀ X : ℝ, ∀ s ∈ O₃, (s = x ∨ ((X, (0 : ℝ)) : ℝ × ℝ) ∉ L) →
      IsFoldFamily.foldValue G₁ ((univ : Set (ℝ × ℝ)) ×ˢ O₃) (X, s) = m₀ X := fun X s hs hcase ↦ by
    have hy₀ : dirDeriv G₁ (0, 1) ((X, 0), s) = 0 := by
      rcases hcase with rfl | h
      · simp [hyx]
      · rw [hyout (x := ((X, 0), s)) ⟨h, hO₃₂ hs⟩, hb₁, mul_zero]
    show G₁ ((X, IsFoldFamily.foldPoint _ _ (X, s)), s) = _
    rw [← hfold.eq_foldPoint (X := X) (y := 0) (p := s) ⟨trivial, hs⟩ hy₀]
    rcases hcase with rfl | h
    · simp [hG₁x]
    · simp [hG₁out (x := ((X, 0), s)) ⟨h, hO₃₂ hs⟩]
  exact ⟨O₃, hO₃, hxO₃, hO₃₂, hfold, hμ₀val, foldCoord_eq_of_standardFold hfold hxO₃ hm₀ hG₁x⟩

/-- Values which at one parameter and outside a compact set are a given function with a sign of
one derivative agree near that parameter with values at all parameters with that sign. -/
theorem exists_values_near {x : P} {μ₀ : ℝ × P → ℝ} {O₃ : Set P} (hO₃ : IsOpen O₃)
    (hxO₃ : x ∈ O₃) (hμ₀ : IsSmoothAlongFibres μ₀ (univ ×ˢ O₃)) {m₀ : ℝ → ℝ}
    (hm₀ : ContDiff ℝ ∞ m₀) (hμ₀x : ∀ X, μ₀ (X, x) = m₀ X) {L : Set ℝ} (hL : IsCompact L)
    (hμ₀out : ∀ s ∈ O₃, ∀ X ∉ L, μ₀ (X, s) = m₀ X) {r : ℕ} {κ : ℝ}
    (hm₀r : ∀ X, 0 < κ * iteratedDeriv r m₀ X) :
    ∃ (μ : ℝ × P → ℝ) (δ : ℝ), 0 < δ ∧ ball x δ ⊆ O₃ ∧ IsSmoothAlongFibres μ univ ∧
      (∀ s X, 0 < κ * iteratedDeriv r (fun X ↦ μ (X, s)) X) ∧ (∀ X, μ (X, x) = m₀ X) ∧
      ∀ s ∈ ball x δ, ∀ X, μ (X, s) = μ₀ (X, s) := by
  have hpos₂ : ∀ᶠ s in 𝓝 x, ∀ X, 0 < κ * iteratedDeriv r (fun X ↦ μ₀ (X, s)) X := by
    have hcont : ContinuousOn (fun z : ℝ × P ↦ κ * iteratedDeriv r (fun X ↦ μ₀ (X, z.2)) z.1)
        (univ ×ˢ O₃) := by
      refine continuousOn_const.mul ?_
      simp_rw [iteratedDeriv_eq_iteratedFDeriv]
      exact (continuous_eval_const _).comp_continuousOn (hμ₀.2 r)
    have hxm : (fun X ↦ μ₀ (X, x)) = m₀ := funext hμ₀x
    refine eventually_forall_pos hL hO₃ hxO₃ hcont (fun X ↦ by simpa [hxm] using hm₀r X)
      fun s hs X hX ↦ ?_
    have hev : (fun X ↦ μ₀ (X, s)) =ᶠ[𝓝 X] fun X ↦ μ₀ (X, x) :=
      eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hX) fun X' hX' ↦ by
        show μ₀ (X', s) = μ₀ (X', x)
        rw [hμ₀out s hs X' hX', hμ₀x]
    simp [hev.iteratedDeriv_eq r]
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 (hpos₂.and (hO₃.eventually_mem hxO₃))
  let θ : P → ℝ := fun s ↦ max 0 (min 1 (2 - 3 * dist s x / δ))
  have hθ : Continuous θ := continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_const.mul
      (continuous_id.dist continuous_const)).div_const _)))
  have hθ01 : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθ0 : ∀ s, 2 * δ / 3 ≤ dist s x → θ s = 0 := fun s hs ↦ by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, le_div_iff₀ hδ]
    linarith
  have hθ1 : ∀ s, dist s x ≤ δ / 3 → θ s = 1 := fun s hs ↦ by
    have h1 : 1 ≤ 2 - 3 * dist s x / δ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hδ]
      linarith
    simp only [θ, min_eq_left h1, max_eq_right zero_le_one]
  let μ : ℝ × P → ℝ := fun z ↦ m₀ z.1 + θ z.2 * (μ₀ z - m₀ z.1)
  have hμ : IsSmoothAlongFibres μ univ := by
    refine IsSmoothAlongFibres.of_local fun z _ ↦ ?_
    by_cases hz : z.2 ∈ ball x δ
    · refine ⟨univ ×ˢ ball x δ, isOpen_univ.prod isOpen_ball, ⟨trivial, hz⟩, ?_⟩
      exact IsSmoothAlongFibres.comp_contDiff
        (g := fun w : ℝ × ℝ × ℝ ↦ m₀ w.2.1 + w.1 * (w.2.2 - m₀ w.2.1))
        ((hm₀.comp (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.mul
          ((contDiff_snd.comp contDiff_snd).sub (hm₀.comp (contDiff_fst.comp contDiff_snd)))))
        ((IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ w.2) contDiff_snd hθ
          _).prodMk ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
            (hμ₀.mono (prod_mono le_rfl fun s hs ↦ (hδO hs).2))))
        (isOpen_univ.prod isOpen_ball)
    · have hout : IsOpen {z : ℝ × P | 2 * δ / 3 < dist z.2 x} :=
        isOpen_lt continuous_const (continuous_snd.dist continuous_const)
      have hmem : 2 * δ / 3 < dist z.2 x := by
        rw [mem_ball, not_lt] at hz
        linarith
      exact ⟨_, hout, hmem,
        (IsSmoothAlongFibres.of_contDiff hm₀).congr hout fun w hw ↦ by
          simp [μ, hθ0 w.2 (le_of_lt hw)]⟩
  have hμr : ∀ s X, 0 < κ * iteratedDeriv r (fun X ↦ μ (X, s)) X := fun s X ↦ by
    by_cases hs : s ∈ ball x δ
    · have hsum : (fun X ↦ μ (X, s)) = fun X ↦ (1 - θ s) * m₀ X + θ s * μ₀ (X, s) :=
        funext fun X ↦ by simp only [μ]; ring
      have h₁ : ContDiffAt ℝ r (fun X ↦ μ₀ (X, s)) X :=
        (hμ₀.1 (X, s) ⟨trivial, (hδO hs).2⟩).of_le (mod_cast le_top)
      have h₂ : ContDiffAt ℝ r m₀ X := hm₀.contDiffAt.of_le (mod_cast le_top)
      rw [hsum, iteratedDeriv_fun_add (contDiffAt_const.mul h₂) (contDiffAt_const.mul h₁),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      rcases (hθ01 s).1.eq_or_lt with h | h
      · simpa [← h] using hm₀r X
      · have h₃ := mul_nonneg (sub_nonneg.2 (hθ01 s).2) (hm₀r X).le
        have h₄ := mul_pos h ((hδO hs).1 X)
        linarith
    · have : (fun X ↦ μ (X, s)) = m₀ := funext fun X ↦ by
        simp [μ, hθ0 s (by rw [mem_ball] at hs; linarith)]
      rw [this]
      exact hm₀r X
  exact ⟨μ, δ / 3, by positivity, fun s hs ↦ (hδO (ball_subset_ball (by linarith) hs)).2, hμ,
    hμr, fun X ↦ by simp [μ, hμ₀x], fun s hs X ↦ by simp [μ, hθ1 s (mem_ball.1 hs).le]⟩

/-- Coordinates over the parameters that are smooth along the fibres both ways have injective
derivatives of their inverse along the fibres. -/
theorem injective_fibreDeriv_symm {H : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)}
    (hfwd : IsSmoothAlongFibres (fun q ↦ (H q).1) H.source)
    (hinv : IsSmoothAlongFibres (fun y ↦ (H.symm y).1) H.target)
    (hsymm : ∀ y ∈ H.target, H.symm y = ((H.symm y).1, y.2)) {y : (ℝ × ℝ) × P}
    (hy : y ∈ H.target) :
    Function.Injective (fibreDeriv (fun y ↦ (H.symm y).1) y) := by
  have hy' : ((H.symm y).1, y.2) ∈ H.source := hsymm y hy ▸ H.map_target hy
  have hcomp := (hfwd.hasFDerivAt hy').comp y.1 (hinv.hasFDerivAt hy)
  have hid : HasFDerivAt (fun e ↦ (H ((H.symm (e, y.2)).1, y.2)).1)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y.1 := by
    refine (hasFDerivAt_id y.1).congr_of_eventuallyEq (eventually_of_mem
      ((H.open_target.preimage (Continuous.prodMk_left y.2)).mem_nhds hy) fun e he ↦ ?_)
    show (H ((H.symm (e, y.2)).1, y.2)).1 = e
    rw [← hsymm _ he, H.right_inv he]
  exact fun u v huv ↦ (DFunLike.congr_fun (hcomp.unique hid) u).symm.trans
    ((congrArg (fibreDeriv (fun q ↦ (H q).1) ((H.symm y).1, y.2)) huv).trans
      (DFunLike.congr_fun (hcomp.unique hid) v))

/-- A fold chart read along coordinates which make the first time a coordinate, restricted to an
open set: coordinates in which the second time is the fold. -/
theorem exists_straightened_foldChart [Nonempty ((ℝ × ℝ) × P)] {T₀ T₁ G₁ : (ℝ × ℝ) × P → ℝ}
    {O : Set P} {ε : ℝ} (hfold : IsFoldFamily G₁ (univ ×ˢ O) ε)
    {G : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)}
    (hG : ∀ q, G q = ((T₀ q, q.1.2), q.2)) (hGs : univ ×ˢ O ⊆ G.source)
    {V : Set ((ℝ × ℝ) × P)}
    (hh : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, q.1.2)) V) (hV : IsOpen V)
    (hGinv : IsSmoothAlongFibres (fun y ↦ (G.symm y).1) V) (hOV : univ ×ˢ O ⊆ V)
    (hG₁ : ∀ y, G₁ y = T₁ ((G.symm y).1, y.2)) {D : Set ((ℝ × ℝ) × P)} (hD : IsOpen D)
    (hDO : D ⊆ univ ×ˢ O) :
    ∃ H : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P), H.source = D ∧
      (∀ q, H q =
        ((T₀ q, IsFoldFamily.foldCoord G₁ (univ ×ˢ O) ε ((T₀ q, q.1.2), q.2)), q.2)) ∧
      IsSmoothAlongFibres (fun y ↦ (H.symm y).1) H.target ∧
      (∀ y ∈ H.target, Function.Injective (fibreDeriv (fun y ↦ (H.symm y).1) y)) ∧
      ∀ q ∈ D, T₁ q =
        IsFoldFamily.foldValue G₁ (univ ×ˢ O) (T₀ q, q.2) + ε * (H q).1.2 ^ 2 := by
  obtain ⟨Φ, hΦs, hΦ, hΦinv, -⟩ := hfold.exists_foldChart
  let H := (G.trans Φ).restrOpen _ hD
  have hHs : H.source = D := Set.ext fun q ↦ by
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    refine (OpenPartialHomeomorph.trans_source G Φ).symm ▸ ⟨hGs (hDO h), ?_⟩
    rw [mem_preimage, hΦs, hG]
    exact ⟨trivial, (hDO h).2⟩
  have hHq : ∀ q, H q =
      ((T₀ q, IsFoldFamily.foldCoord G₁ (univ ×ˢ O) ε ((T₀ q, q.1.2), q.2)), q.2) := fun q ↦ by
    show Φ (G q) = _
    rw [hΦ, hG]
  have hHinv : IsSmoothAlongFibres (fun y ↦ (H.symm y).1) H.target :=
    isSmoothAlongFibres_symm_comp (Φ := Φ) hV hGinv hΦinv (fun q ↦ by rw [hΦ]) H.open_target
      (fun y hy ↦ hy.1.1) fun y hy ↦ hOV (hΦs ▸ Φ.map_target hy.1.1)
  have hfwd : IsSmoothAlongFibres (fun q ↦ (H q).1) H.source :=
    (hfold.isSmoothAlongFibres_foldChart_comp H.open_source
      (hh.mono fun q hq ↦ hOV (hDO (hHs.subset hq)))
      fun q hq ↦ ⟨trivial, (hDO (hHs.subset hq)).2⟩).congr H.open_source fun q _ ↦ by rw [hHq]
  refine ⟨H, hHs, hHq, hHinv, fun y ↦ injective_fibreDeriv_symm hfwd hHinv (fun y hy ↦
    Prod.ext rfl ?_), fun q hq ↦ ?_⟩
  · have e := congrArg Prod.snd (H.right_inv hy)
    rw [hHq] at e
    exact e
  · have hG₁q : G₁ ((T₀ q, q.1.2), q.2) = T₁ q := by
      rw [hG₁]
      show T₁ ((G.symm ((T₀ q, q.1.2), q.2)).1, q.2) = T₁ q
      rw [← hG q, G.left_inv (hGs (hDO hq))]
    have hnormal := hfold.eq_foldValue_add (q := ((T₀ q, q.1.2), q.2)) ⟨trivial, (hDO hq).2⟩
    rw [hG₁q] at hnormal
    rw [hnormal, hHq]

/-- A family of pairs of functions near a fold over a compact set is a fold there at the nearby
parameters, with critical values on all of the line whose derivative keeps its sign; at the
parameter itself nothing changes. -/
theorem exists_fold_near {x : P} {T : (ℝ × ℝ) × P → ℝ × ℝ} {U : Set ((ℝ × ℝ) × P)}
    (hU : IsOpen U) (hT : IsSmoothAlongFibres T U) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCU : ∀ e ∈ C, (e, x) ∈ U) {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hTx : ∀ e, (e, x) ∈ U → T (e, x) = (e.1, m₀ e.1 + ε * e.2 ^ 2))
    {r : ℕ} {κ : ℝ} (hm₀r : ∀ X, 0 < κ * iteratedDeriv r m₀ X) :
    ∃ (H : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)) (μ : ℝ × P → ℝ),
      H.source ⊆ U ∧ (∀ e ∈ C, (e, x) ∈ H.source) ∧ (∀ q ∈ H.source, (H q).2 = q.2) ∧
      IsSmoothAlongFibres (fun y ↦ (H.symm y).1) H.target ∧
      (∀ y ∈ H.target, Function.Injective (fibreDeriv (fun y ↦ (H.symm y).1) y)) ∧
      IsSmoothAlongFibres μ univ ∧
      (∀ s X, 0 < κ * iteratedDeriv r (fun X ↦ μ (X, s)) X) ∧
      (∀ X, μ (X, x) = m₀ X) ∧ (∀ e, (e, x) ∈ H.source → H (e, x) = (e, x)) ∧
      ∀ y ∈ H.target, T (H.symm y) = (y.1.1, μ (y.1.1, y.2) + ε * y.1.2 ^ 2) := by
  let base : ℝ × ℝ → ℝ × ℝ := fun e ↦ (e.1, m₀ e.1 + ε * e.2 ^ 2)
  obtain ⟨T', L, B, O₁, hL, hB, hCB, hBL, hO₁, hxO₁, hLO₁, hT', hT'x, hT'out, hT'B⟩ :=
    exists_times_cutoff hU hT hC hCU (base := base) (contDiff_fst.prodMk
      ((hm₀.comp contDiff_fst).add (contDiff_const.mul (contDiff_snd.pow 2)))) hTx
  let T₀ : (ℝ × ℝ) × P → ℝ := fun q ↦ (T' q).1
  let T₁ : (ℝ × ℝ) × P → ℝ := fun q ↦ (T' q).2
  have hT₀ : IsSmoothAlongFibres T₀ (univ ×ˢ O₁) :=
    hT'.comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hT₁ : IsSmoothAlongFibres T₁ (univ ×ˢ O₁) :=
    hT'.comp_left (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨O₂, G, hO₂, hxO₂, hO₂₁, hGs, hG, hh, hGinv, hξx, hξout⟩ :=
    exists_straightening hO₁ hxO₁ hT₀ hL (fun e ↦ (congrArg Prod.fst (hT'x e) :))
      fun q hq ↦ (congrArg Prod.fst (hT'out q hq) :)
  have hx₀ : Nonempty ((ℝ × ℝ) × P) := ⟨(0, x)⟩
  have hU₂ : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ O₂) := isOpen_univ.prod hO₂
  let G₁ : (ℝ × ℝ) × P → ℝ := fun y ↦ T₁ ((G.symm y).1, y.2)
  obtain ⟨O₃, hO₃, hxO₃, hO₃₂, hfold, hμ₀val, hcoord⟩ :=
    exists_isFoldFamily_plane (G₁ := G₁) hO₂ hxO₂
      (hT₁.comp hGinv hU₂ (isOpen_univ.prod hO₁) fun y hy ↦ ⟨trivial, hO₂₁ hy.2⟩) hL hm₀ hε
      (fun e ↦ by
        show T₁ ((G.symm (e, x)).1, x) = _
        rw [hξx]
        exact congrArg Prod.snd (hT'x e))
      fun y hy ↦ by
        show T₁ ((G.symm y).1, y.2) = _
        rw [hξout y hy]
        exact congrArg Prod.snd (hT'out y hy.1)
  -- the critical values, on all of the parameters
  obtain ⟨μ, δ, hδ, hball, hμ, hμr, hμx, hμeq⟩ :=
    exists_values_near hO₃ hxO₃
      (hfold.isSmoothAlongFibres_foldValue.mono fun z hz ↦ ⟨((z.1, 0), z.2), ⟨trivial, hz.2⟩, rfl⟩)
      hm₀ (fun X ↦ hμ₀val X x hxO₃ (Or.inl rfl)) (hL.image continuous_fst)
      (fun s hs X hX ↦ hμ₀val X s hs (Or.inr fun h ↦ hX ⟨_, h, rfl⟩)) hm₀r
  -- the coordinates
  have hDO : B ×ˢ ball x δ ⊆ (univ : Set (ℝ × ℝ)) ×ˢ O₃ := fun q hq ↦ ⟨trivial, hball hq.2⟩
  obtain ⟨H, hHs, hHq, hHinv, himm, hHeq⟩ := exists_straightened_foldChart (T₁ := T₁) hfold hG
    (hGs ▸ prod_mono le_rfl hO₃₂) hh hU₂ hGinv (prod_mono le_rfl hO₃₂) (fun _ ↦ rfl)
    (hB.prod isOpen_ball) hDO
  refine ⟨H, μ, fun q hq ↦ ?_, fun e he ↦ hHs.symm ▸ ⟨hCB he, mem_ball_self hδ⟩,
    fun q _ ↦ by rw [hHq], hHinv, himm, hμ, hμr, hμx, fun e _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hHs] at hq
    exact hLO₁ q.2 (hO₂₁ (hO₃₂ (hball hq.2))) q.1 (hBL hq.1)
  · rw [hHq, show T₀ (e, x) = e.1 from (congrArg Prod.fst (hT'x e) :)]
    exact Prod.ext (Prod.ext rfl (hcoord e)) rfl
  · have hq := H.map_target hy
    rw [hHs] at hq
    have hy' := H.right_inv hy
    rw [hHq] at hy'
    rw [← hT'B _ hq.1]
    refine Prod.ext (congrArg (·.1.1) hy' :) ?_
    show T₁ _ = _
    rw [hHeq _ hq, H.right_inv hy, ← hμeq _ hq.2, show T₀ _ = y.1.1 from (congrArg (·.1.1) hy' :),
      show (H.symm y).2 = y.2 from (congrArg Prod.snd hy' :)]

end CobordismLow.DimensionTwo
