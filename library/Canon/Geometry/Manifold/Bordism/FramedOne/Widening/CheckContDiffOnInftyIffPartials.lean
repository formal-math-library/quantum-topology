import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Topology
open scoped ContDiff

namespace SmoothPartials

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous linear map out of `Fin n → ℝ` is the sum over the coordinates of the
coordinate projection times the value of the map on the matching standard basis vector. -/
theorem clm_eq_sum_single {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] F) :
    L = ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
      (L (Pi.single i 1)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- Moving a point of the last `n` coordinates along a standard basis vector is moving the
prefixed point along the shifted basis vector. -/
theorem cons_add_smul_single {n : ℕ} (t : ℝ) (y : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    (Fin.cons t (y + s • Pi.single i 1) : Fin (n + 1) → ℝ) =
      Fin.cons t y + s • Pi.single i.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · by_cases h : j = i <;> simp [h]

/-- Moving a prefixed point along the first standard basis vector moves its first coordinate. -/
theorem cons_add_smul_single_zero {n : ℕ} (t : ℝ) (y : Fin n → ℝ) (s : ℝ) :
    (Fin.cons t y : Fin (n + 1) → ℝ) + s • Pi.single 0 1 = Fin.cons (t + s) y := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

/-- The partial derivative of a slice `y ↦ f (t, y)` along the `i`-th coordinate is the
partial derivative of `f` along the `(i + 1)`-st coordinate. -/
theorem lineDeriv_cons {n : ℕ} (f : (Fin (n + 1) → ℝ) → F) (t : ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    lineDeriv ℝ (fun y => f (Fin.cons t y)) y (Pi.single i 1) =
      lineDeriv ℝ f (Fin.cons t y) (Pi.single i.succ 1) := by
  simp only [lineDeriv, cons_add_smul_single]

/-- A slice `y ↦ f (t, y)` has a partial derivative along the `i`-th coordinate exactly when
`f` has one along the `(i + 1)`-st coordinate. -/
theorem lineDifferentiableAt_cons {n : ℕ} (f : (Fin (n + 1) → ℝ) → F) (t : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    LineDifferentiableAt ℝ (fun y => f (Fin.cons t y)) y (Pi.single i 1) ↔
      LineDifferentiableAt ℝ f (Fin.cons t y) (Pi.single i.succ 1) := by
  simp only [LineDifferentiableAt, cons_add_smul_single]

/-- Continuous partial derivatives give differentiability: if on an open set `U` of
`Fin n → ℝ` a function has every partial derivative at every point and these partial
derivatives are continuous on `U`, then the function is differentiable at every point of `U`. -/
theorem differentiableAt_of_partials {n : ℕ} :
    ∀ {U : Set (Fin n → ℝ)}, IsOpen U → ∀ {f : (Fin n → ℝ) → F},
      (∀ i, ∀ x ∈ U, LineDifferentiableAt ℝ f x (Pi.single i 1)) →
      (∀ i, ContinuousOn (fun x => lineDeriv ℝ f x (Pi.single i 1)) U) →
      ∀ x ∈ U, DifferentiableAt ℝ f x := by
  induction n with
  | zero =>
    intro U _ f _ _ x _
    exact (hasFDerivAt_of_subsingleton f x).differentiableAt
  | succ n ih =>
    intro U hU f hd hc x hx
    have hcons : Continuous (fun v : ℝ × (Fin n → ℝ) => (Fin.cons v.1 v.2 : Fin (n + 1) → ℝ)) :=
      Continuous.finCons (A := fun _ => ℝ) continuous_fst continuous_snd
    have hV : IsOpen {v : ℝ × (Fin n → ℝ) | (Fin.cons v.1 v.2 : Fin (n + 1) → ℝ) ∈ U} :=
      hU.preimage hcons
    have hxu : (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℝ) = x := Fin.cons_self_tail x
    have hu : (x 0, Fin.tail x) ∈
        {v : ℝ × (Fin n → ℝ) | (Fin.cons v.1 v.2 : Fin (n + 1) → ℝ) ∈ U} := by
      simpa [hxu] using hx
    have df₁ : ∀ᶠ v in 𝓝 (x 0, Fin.tail x),
        HasFDerivAt (fun t => f (Fin.cons t v.2))
          ((1 : ℝ →L[ℝ] ℝ).smulRight (lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single 0 1))) v.1 := by
      filter_upwards [hV.mem_nhds hu] with v hv
      have h1 : HasDerivAt (fun s => f (Fin.cons (v.1 + s) v.2))
          (lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single 0 1)) 0 := by
        have := (hd 0 _ hv).hasLineDerivAt
        simpa only [HasLineDerivAt, cons_add_smul_single_zero] using this
      have h3 : HasDerivAt (fun s : ℝ => s - v.1) 1 v.1 := (hasDerivAt_id v.1).sub_const v.1
      have h4 := HasDerivAt.scomp (g₁ := fun s => f (Fin.cons (v.1 + s) v.2)) v.1
        (by simpa using h1) h3
      refine HasDerivAt.hasFDerivAt ?_
      convert h4 using 1
      · funext s
        simp
      · simp
    have df₂ : ∀ᶠ v in 𝓝 (x 0, Fin.tail x),
        HasFDerivAt (fun y => f (Fin.cons v.1 y))
          (∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
            (lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single i.succ 1))) v.2 := by
      filter_upwards [hV.mem_nhds hu] with v hv
      have hU' : IsOpen {y : Fin n → ℝ | (Fin.cons v.1 y : Fin (n + 1) → ℝ) ∈ U} :=
        hU.preimage (Continuous.finCons (A := fun _ => ℝ) continuous_const continuous_id)
      have hd' : ∀ i, ∀ y ∈ {y : Fin n → ℝ | (Fin.cons v.1 y : Fin (n + 1) → ℝ) ∈ U},
          LineDifferentiableAt ℝ (fun y => f (Fin.cons v.1 y)) y (Pi.single i 1) :=
        fun i y hy => (lineDifferentiableAt_cons f v.1 y i).2 (hd i.succ _ hy)
      have hc' : ∀ i, ContinuousOn
          (fun y => lineDeriv ℝ (fun y => f (Fin.cons v.1 y)) y (Pi.single i 1))
          {y : Fin n → ℝ | (Fin.cons v.1 y : Fin (n + 1) → ℝ) ∈ U} := by
        intro i
        simp only [lineDeriv_cons]
        exact (hc i.succ).comp
          (Continuous.finCons (A := fun _ => ℝ) continuous_const continuous_id).continuousOn
          (fun y hy => hy)
      have hg := ih hU' hd' hc' v.2 hv
      refine hg.hasFDerivAt.congr_fderiv ?_
      rw [clm_eq_sum_single (fderiv ℝ (fun y => f (Fin.cons v.1 y)) v.2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hg.lineDeriv_eq_fderiv, lineDeriv_cons]
    have hx0 : (Fin.cons (x 0, Fin.tail x).1 (x 0, Fin.tail x).2 : Fin (n + 1) → ℝ) ∈ U := hu
    have hpart : ∀ j : Fin (n + 1), ContinuousAt
        (fun v : ℝ × (Fin n → ℝ) => lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single j 1))
        (x 0, Fin.tail x) :=
      fun j => ContinuousAt.comp (g := fun w => lineDeriv ℝ f w (Pi.single j 1))
        (f := fun v : ℝ × (Fin n → ℝ) => (Fin.cons v.1 v.2 : Fin (n + 1) → ℝ))
        (x := (x 0, Fin.tail x)) ((hc j).continuousAt (hU.mem_nhds hx0)) hcons.continuousAt
    have cf₁ : ContinuousAt (fun v : ℝ × (Fin n → ℝ) => (1 : ℝ →L[ℝ] ℝ).smulRight
        (lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single 0 1))) (x 0, Fin.tail x) := by
      have h := ContinuousAt.comp (x := (x 0, Fin.tail x))
        (ContinuousLinearMap.smulRightL ℝ ℝ F 1).continuous.continuousAt (hpart 0)
      exact h
    have cf₂ : ContinuousAt (fun v : ℝ × (Fin n → ℝ) =>
        ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
          (lineDeriv ℝ f (Fin.cons v.1 v.2) (Pi.single i.succ 1))) (x 0, Fin.tail x) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h := ContinuousAt.comp (x := (x 0, Fin.tail x))
        (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) F
          (ContinuousLinearMap.proj i)).continuous.continuousAt (hpart i.succ)
      exact h
    have hstrict := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x 0, Fin.tail x))
      (f := fun t y => f (Fin.cons t y))
      (f₁ := fun t y => (1 : ℝ →L[ℝ] ℝ).smulRight
        (lineDeriv ℝ f (Fin.cons t y) (Pi.single 0 1)))
      (f₂ := fun t y => ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
        (lineDeriv ℝ f (Fin.cons t y) (Pi.single i.succ 1))) df₁ df₂ cf₁ cf₂
    have hsplit : DifferentiableAt ℝ (fun z : Fin (n + 1) → ℝ => (z 0, Fin.tail z)) x :=
      (differentiableAt_apply 0 x).prodMk
        (differentiableAt_pi.2 fun i => differentiableAt_apply i.succ x)
    have hcomp := hstrict.differentiableAt.comp x hsplit
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    show f z = f (Fin.cons (z 0) (Fin.tail z))
    rw [Fin.cons_self_tail]

/-- The general form, for values in any real normed space: on an open set `U` of
`Fin n → ℝ`, a function is `C^∞` exactly when each of its iterated partial derivatives
is continuous on `U` and has every first partial derivative at every point of `U`. -/
theorem contDiffOn_infty_iff_partials_core {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (f : (Fin n → ℝ) → F) :
    ContDiffOn ℝ ∞ f U ↔ ∀ l : List (Fin n),
      ContinuousOn (l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f) U ∧
        ∀ i, ∀ x ∈ U, LineDifferentiableAt ℝ
          (l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f) x (Pi.single i 1) := by
  constructor
  · intro hf
    have key : ∀ l : List (Fin n),
        ContDiffOn ℝ ∞ (l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f) U := by
      intro l
      induction l with
      | nil => simpa using hf
      | cons i l ih =>
        rw [List.foldr_cons]
        have h2 := (contDiffOn_infty_iff_fderiv_of_isOpen hU).1 ih
        refine (h2.2.clm_apply (contDiffOn_const (c := Pi.single i (1 : ℝ)))).congr
          fun x hx => ?_
        exact (h2.1.differentiableAt (hU.mem_nhds hx)).lineDeriv_eq_fderiv
    intro l
    have hl := key l
    refine ⟨hl.continuousOn, fun i x hx => ?_⟩
    exact ((hl.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).lineDifferentiableAt
  · intro H
    suffices h : ∀ m : ℕ, ∀ l : List (Fin n),
        ContDiffOn ℝ m (l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f) U from
      contDiffOn_infty.2 fun m => h m []
    intro m
    induction m with
    | zero =>
      intro l
      simpa using (contDiffOn_zero (𝕜 := ℝ)).2 (H l).1
    | succ m ih =>
      intro l
      have hdiff : DifferentiableOn ℝ
          (l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f) U := fun x hx =>
        (differentiableAt_of_partials hU (H l).2 (fun i => (H (i :: l)).1) x hx
          ).differentiableWithinAt
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
      have hsum : ContDiffOn ℝ m (fun x => ∑ i : Fin n,
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
            ((i :: l).foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f x)) U :=
        ContDiffOn.sum fun i _ => (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) F
          (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn (ih (i :: l))
      refine hsum.congr fun x hx => ?_
      have hx' := hdiff.differentiableAt (hU.mem_nhds hx)
      rw [clm_eq_sum_single (fderiv ℝ _ x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.foldr_cons, hx'.lineDeriv_eq_fderiv]

/-- On an open set `U` of `Fin n → ℝ`, a map `f` into `Fin k → ℝ` is `C^∞` in Mathlib's
Fréchet sense exactly when, for every finite list `l` of coordinates, the iterated partial
derivative `g` of `f` taken along `l` is continuous on `U` and has, at every point of `U`,
a partial derivative along every coordinate. Partial derivatives are read as line
derivatives along the standard basis vectors. -/
theorem contDiffOn_infty_iff_partials {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (f : (Fin n → ℝ) → Fin k → ℝ) :
    ContDiffOn ℝ ∞ f U ↔ ∀ l : List (Fin n),
      let g := l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) f
      ContinuousOn g U ∧ ∀ i, ∀ x ∈ U, LineDifferentiableAt ℝ g x (Pi.single i 1) :=
  contDiffOn_infty_iff_partials_core hU f

/-- The componentwise form: on an open set `U` of `Fin n → ℝ`, a map `f` into `Fin k → ℝ`
is `C^∞` exactly when, for every component `j` and every finite list `l` of coordinates,
the iterated partial derivative of the real function `x ↦ f x j` along `l` is continuous on
`U` and has, at every point of `U`, a partial derivative along every coordinate. -/
theorem contDiffOn_infty_iff_partials_apply {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (f : (Fin n → ℝ) → Fin k → ℝ) :
    ContDiffOn ℝ ∞ f U ↔ ∀ (j : Fin k) (l : List (Fin n)),
      let g := l.foldr (fun i h x => lineDeriv ℝ h x (Pi.single i 1)) (fun x => f x j)
      ContinuousOn g U ∧ ∀ i, ∀ x ∈ U, LineDifferentiableAt ℝ g x (Pi.single i 1) := by
  rw [contDiffOn_pi]
  exact forall_congr' fun j => contDiffOn_infty_iff_partials_core hU (fun x => f x j)

end SmoothPartials
