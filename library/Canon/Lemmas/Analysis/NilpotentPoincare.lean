/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean
  Copyright (c) 2025 Yury Kudryashov. Authors: Yury Kudryashov
-/
/-
Primitives of flat nilpotent connections on convex sets, in word coefficients.
-/
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The Poincaré lemma for nilpotent flat connections

A connection form with values in the completed free algebra on a set `X`, without constant term,
is a family `θ w : E → E →L[ℝ] 𝕜` of `1`-forms indexed by the words `w : List X`, with
`θ [] = 0`.  The product of the algebra is the concatenation product of word coefficients, so the
equation `dg = g θ` for a function `g` with values in the algebra reads, in the coefficient of `w`,

`d (g w) = ∑ i ∈ range (w.length + 1), g (w.take i) • θ (w.drop i)`,

and the flatness `dθ + θ ∧ θ = 0` reads

`dθ w u v - dθ w v u + ∑ i ∈ range (w.length + 1),
  (θ (w.take i) u * θ (w.drop i) v - θ (w.take i) v * θ (w.drop i) u) = 0`.

Since `θ [] = 0`, the coefficient of `w` of `g θ` only involves the coefficients of `g` at shorter
words: the equation is solved word by word, by integrating closed `1`-forms.

## Main results

* `Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivAt_interior`: the Poincaré lemma
  for a `1`-form that is continuous on a convex set and closed in its interior; the primitive has
  the form as derivative within the set also at the boundary points that belong to the set.
* `NilpotentConnection.IsPrimitiveOn θ g s`: the equation `dg = g θ` on `s`, in word coefficients.
* `NilpotentConnection.isPrimitiveOn_primitive`: on a convex set with nonempty interior, a
  continuous connection form that is flat in the interior has the primitive
  `NilpotentConnection.primitive θ x₀`, which is `1` at `x₀`.
* `NilpotentConnection.IsPrimitiveOn.eqOn`: two primitives on a convex set that agree at one point
  agree everywhere.
* `NilpotentConnection.IsPrimitiveOn.leftMul`: the product of a constant and a primitive, in this
  order, is a primitive.
-/

namespace Convex

open Set Filter Topology AffineMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {s : Set E} {ω : E → E →L[ℝ] F} {dω : E → E →L[ℝ] E →L[ℝ] F} {a b c p : E}

/-- The integral of a continuous form over a segment in a convex set is the limit of its
integrals over the segments obtained by moving both end points towards a point of the set. -/
theorem tendsto_curveIntegral_segment_lineMap (hs : Convex ℝ s) (hω : ContinuousOn ω s)
    (ha : a ∈ s) (hb : b ∈ s) (hp : p ∈ s) :
    Tendsto (fun ε : ℝ => ∫ᶜ x in Path.segment (lineMap a p ε) (lineMap b p ε), ω x) (𝓝[>] 0)
      (𝓝 (∫ᶜ x in Path.segment a b, ω x)) := by
  let cl : ℝ → ℝ := fun r => projIcc (0 : ℝ) 1 zero_le_one r
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl01 : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r => (projIcc (0 : ℝ) 1 zero_le_one r).2
  have hcl_id : ∀ r ∈ Icc (0 : ℝ) 1, cl r = r := fun r hr => by
    simp only [cl, projIcc_of_mem zero_le_one hr]
  let f : ℝ → ℝ → F := fun ε t =>
    ω (lineMap (lineMap a p (cl ε)) (lineMap b p (cl ε)) (cl t))
      (lineMap b p (cl ε) - lineMap a p (cl ε))
  have hmem : ∀ q : ℝ × ℝ,
      lineMap (lineMap a p (cl q.1)) (lineMap b p (cl q.1)) (cl q.2) ∈ s := fun q =>
    hs.lineMap_mem (hs.lineMap_mem ha hp (hcl01 _)) (hs.lineMap_mem hb hp (hcl01 _)) (hcl01 _)
  have hf : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun q : ℝ × ℝ =>
        lineMap (lineMap a p (cl q.1)) (lineMap b p (cl q.1)) (cl q.2) := by
      simp only [lineMap_apply_module]
      fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => lineMap b p (cl q.1) - lineMap a p (cl q.1) := by
      simp only [lineMap_apply_module]
      fun_prop
    exact (hω.comp_continuous h1 hmem).clm_apply h2
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 1
  have h0 : (∫ t in (0 : ℝ)..1, f 0 t) = ∫ᶜ x in Path.segment a b, ω x := by
    rw [curveIntegral_segment]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [f, hcl_id 0 (by simp), hcl_id t ht, lineMap_apply_zero]
  have hev : (fun ε : ℝ => ∫ t in (0 : ℝ)..1, f ε t) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => ∫ᶜ x in Path.segment (lineMap a p ε) (lineMap b p ε), ω x := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [curveIntegral_segment]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [f, hcl_id ε (Ioc_subset_Icc_self hε), hcl_id t ht]
  rw [← h0]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' hev

/-- The integrals of a form over the sides of a triangle in a convex set add up, if the form is
continuous on the set and closed in its interior, which is assumed nonempty. -/
theorem curveIntegral_segment_add_eq_of_hasFDerivAt_interior (hs : Convex ℝ s)
    (hωc : ContinuousOn ω s) (hω : ∀ x ∈ interior s, HasFDerivAt ω (dω x) x)
    (hdω : ∀ x ∈ interior s, ∀ u v, dω x u v = dω x v u) (hne : (interior s).Nonempty)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    (∫ᶜ x in .segment a b, ω x) + ∫ᶜ x in .segment b c, ω x = ∫ᶜ x in .segment a c, ω x := by
  obtain ⟨p, hp⟩ := hne
  have hps : p ∈ s := interior_subset hp
  have hint : ∀ {x : E}, x ∈ s → ∀ ε ∈ Ioc (0 : ℝ) 1, lineMap x p ε ∈ interior s := by
    intro x hx ε hε
    rw [lineMap_apply_module', add_comm]
    exact hs.add_smul_sub_mem_interior hx hp hε
  have hev : (fun ε : ℝ => (∫ᶜ x in Path.segment (lineMap a p ε) (lineMap b p ε), ω x) +
      ∫ᶜ x in Path.segment (lineMap b p ε) (lineMap c p ε), ω x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => ∫ᶜ x in Path.segment (lineMap a p ε) (lineMap c p ε), ω x := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact hs.interior.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      (fun x hx => (hω x hx).hasFDerivWithinAt) (fun x hx u _ v _ => hdω x hx u v)
      (hint ha ε hε) (hint hb ε hε) (hint hc ε hε)
  exact tendsto_nhds_unique
    (((hs.tendsto_curveIntegral_segment_lineMap hωc ha hb hps).add
      (hs.tendsto_curveIntegral_segment_lineMap hωc hb hc hps)).congr' hev)
    (hs.tendsto_curveIntegral_segment_lineMap hωc ha hc hps)

/-- The Poincaré lemma up to the boundary: on a convex set with nonempty interior, a form that is
continuous on the set and closed in its interior is the derivative, within the set, of its
integral over the segments from a fixed point, also at the points of the boundary that belong to
the set. -/
theorem hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivAt_interior [CompleteSpace F]
    (hs : Convex ℝ s) (hωc : ContinuousOn ω s) (hω : ∀ x ∈ interior s, HasFDerivAt ω (dω x) x)
    (hdω : ∀ x ∈ interior s, ∀ u v, dω x u v = dω x v u) (hne : (interior s).Nonempty)
    (ha : a ∈ s) (hb : b ∈ s) :
    HasFDerivWithinAt (∫ᶜ x in .segment a ·, ω x) (ω b) s b := by
  suffices HasFDerivWithinAt (∫ᶜ x in .segment a b, ω x + ∫ᶜ x in .segment b ·, ω x) (ω b) s b from
    this.congr' (fun _ h =>
      (hs.curveIntegral_segment_add_eq_of_hasFDerivAt_interior hωc hω hdω hne ha hb h).symm) hb
  exact .const_add _ (HasFDerivWithinAt.curveIntegral_segment_source hs hωc hb)

end Convex

namespace NilpotentConnection

open Finset

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The equation `dg = g θ` on the set `s`, in word coefficients: the coefficient of the word `w`
of `g` has, within `s`, the derivative `∑ i, g (w.take i) • θ (w.drop i)`, the sum over all the
ways of cutting `w` in two. -/
def IsPrimitiveOn (θ : List X → E → E →L[ℝ] 𝕜) (g : List X → E → 𝕜) (s : Set E) : Prop :=
  ∀ w, ∀ x ∈ s, HasFDerivWithinAt (g w)
    (∑ i ∈ range (w.length + 1), g (w.take i) x • θ (w.drop i) x) s x

/-- The part of the coefficient of `w` of `g θ` that comes from the proper beginnings of `w`;
it is all of it when `θ [] = 0`. -/
noncomputable def wordForm (θ : List X → E → E →L[ℝ] 𝕜) (g : List X → E → 𝕜) (w : List X)
    (x : E) : E →L[ℝ] 𝕜 :=
  ∑ i ∈ range w.length, g (w.take i) x • θ (w.drop i) x

/-- The primitive of the connection form `θ` with value `1` at `x₀`, word by word: the
coefficient of a nonempty word is the integral, over the segment from `x₀`, of the form
`∑ i < w.length, g (w.take i) • θ (w.drop i)` built from the coefficients `g` of the shorter
words. -/
noncomputable def primitive (θ : List X → E → E →L[ℝ] 𝕜) (x₀ : E) : List X → E → 𝕜
  | [] => fun _ => 1
  | a :: l => fun x => ∫ᶜ y in Path.segment x₀ x,
      ∑ i : Fin (a :: l).length, primitive θ x₀ ((a :: l).take i) y • θ ((a :: l).drop i) y
termination_by w => w.length
decreasing_by
  have := i.2
  simp only [List.length_cons, List.length_take] at this ⊢
  omega

variable {θ : List X → E → E →L[ℝ] 𝕜} {dθ : List X → E → E →L[ℝ] E →L[ℝ] 𝕜} {x₀ : E}
  {s : Set E} {g g' : List X → E → 𝕜}

/-- The coefficient of the empty word of the primitive is `1`. -/
@[simp]
theorem primitive_nil (x : E) : primitive θ x₀ [] x = 1 := by
  rw [primitive]

/-- The coefficient of a nonempty word of the primitive is an integral over the segment from the
base point. -/
theorem primitive_eq_curveIntegral {w : List X} (hw : w ≠ []) (x : E) :
    primitive θ x₀ w x = ∫ᶜ y in Path.segment x₀ x, wordForm θ (primitive θ x₀) w y := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a l =>
    rw [primitive]
    simp only [wordForm]
    congr 1
    funext y
    exact Fin.sum_univ_eq_sum_range
      (fun i => primitive θ x₀ ((a :: l).take i) y • θ ((a :: l).drop i) y) _

/-- At the base point the primitive is `1`: its coefficients at nonempty words vanish. -/
theorem primitive_self {w : List X} (hw : w ≠ []) : primitive θ x₀ w x₀ = 0 := by
  rw [primitive_eq_curveIntegral hw, Path.segment_same, curveIntegral_refl]

/-- Where `θ [] = 0`, the coefficient of `w` of `g θ` is `wordForm θ g w`. -/
theorem sum_smul_eq_wordForm {x : E} (h0 : θ [] x = 0) (g : List X → E → 𝕜) (w : List X) :
    ∑ i ∈ range (w.length + 1), g (w.take i) x • θ (w.drop i) x = wordForm θ g w x := by
  have hz : g w x • (0 : E →L[ℝ] 𝕜) = 0 := by
    ext v
    simp
  simp [wordForm, sum_range_succ, h0, hz]

/-- The derivative of `wordForm θ g w` when `g` solves the equation at the shorter words. -/
noncomputable def wordFormDeriv (θ : List X → E → E →L[ℝ] 𝕜)
    (dθ : List X → E → E →L[ℝ] E →L[ℝ] 𝕜) (g : List X → E → 𝕜) (w : List X) (x : E) :
    E →L[ℝ] E →L[ℝ] 𝕜 :=
  ∑ i ∈ range w.length, (g (w.take i) x • dθ (w.drop i) x +
    (wordForm θ g (w.take i) x).smulRight (θ (w.drop i) x))

/-- Leibniz rule for `wordForm θ g w`, when `g` solves the equation at the proper beginnings of
`w`. -/
theorem hasFDerivWithinAt_wordForm {w : List X} {x : E}
    (hg : ∀ i < w.length, HasFDerivWithinAt (g (w.take i)) (wordForm θ g (w.take i) x) s x)
    (hθ : ∀ v, HasFDerivWithinAt (θ v) (dθ v x) s x) :
    HasFDerivWithinAt (wordForm θ g w) (wordFormDeriv θ dθ g w x) s x := by
  unfold wordForm wordFormDeriv
  refine HasFDerivWithinAt.fun_sum fun i hi => ?_
  exact (hg i (mem_range.1 hi)).smul (hθ _)

/-- If `θ` is flat at `x`, the form `wordForm θ g w` is closed at `x`: its derivative is
symmetric.  This is the associativity of the concatenation product. -/
theorem wordFormDeriv_symm {w : List X} {x u v : E} (hθ0 : θ [] x = 0)
    (hflat : ∀ w' : List X, dθ w' x u v - dθ w' x v u + ∑ i ∈ range (w'.length + 1),
      (θ (w'.take i) x u * θ (w'.drop i) x v - θ (w'.take i) x v * θ (w'.drop i) x u) = 0) :
    wordFormDeriv θ dθ g w x u v = wordFormDeriv θ dθ g w x v u := by
  set n := w.length with hn
  let P : ℕ → ℕ → 𝕜 := fun a b =>
    θ ((w.take b).drop a) x u * θ (w.drop b) x v - θ ((w.take b).drop a) x v * θ (w.drop b) x u
  have h1 : ∀ i ∈ range n, g (w.take i) x * (dθ (w.drop i) x u v - dθ (w.drop i) x v u) =
      -∑ b ∈ Ico (i + 1) n, g (w.take i) x * P i b := by
    intro i hi
    have hi' := mem_range.1 hi
    have hf := hflat (w.drop i)
    rw [List.length_drop] at hf
    have e : ∑ k ∈ range (n - i + 1), (θ ((w.drop i).take k) x u * θ ((w.drop i).drop k) x v -
        θ ((w.drop i).take k) x v * θ ((w.drop i).drop k) x u) = ∑ b ∈ Ico i (n + 1), P i b := by
      rw [Finset.sum_Ico_eq_sum_range]
      have : n + 1 - i = n - i + 1 := by omega
      rw [this]
      refine sum_congr rfl fun k _ => ?_
      simp only [P]
      rw [List.take_drop, List.drop_drop]
    have e2 : ∑ b ∈ Ico (i + 1) n, P i b = ∑ b ∈ Ico i (n + 1), P i b := by
      refine sum_subset ?_ ?_
      · intro b hb
        simp only [mem_Ico] at hb ⊢
        omega
      · intro b hb hb'
        simp only [mem_Ico] at hb hb'
        have : b = i ∨ b = n := by omega
        rcases this with rfl | rfl
        · have : (w.take b).drop b = [] := by
            rw [List.drop_eq_nil_iff, List.length_take]
            omega
          simp only [P, this, hθ0]
          simp
        · have : w.drop n = [] := by
            rw [List.drop_eq_nil_iff]
          simp only [P, this, hθ0]
          simp
    rw [← mul_sum, e2, ← e]
    linear_combination (g (w.take i) x) * hf
  have h2 : ∀ b ∈ range n, wordForm θ g (w.take b) x u * θ (w.drop b) x v -
      wordForm θ g (w.take b) x v * θ (w.drop b) x u = ∑ a ∈ range b, g (w.take a) x * P a b := by
    intro b hb
    have hb' := mem_range.1 hb
    simp only [wordForm, _root_.sum_apply, smul_apply,
      smul_eq_mul, List.length_take, sum_mul, ← sum_sub_distrib]
    rw [min_eq_left hb'.le]
    refine sum_congr rfl fun a ha => ?_
    rw [List.take_take, min_eq_left (mem_range.1 ha).le]
    simp only [P]
    ring
  have h3 : ∑ i ∈ range n, ∑ b ∈ Ico (i + 1) n, g (w.take i) x * P i b =
      ∑ b ∈ range n, ∑ a ∈ range b, g (w.take a) x * P a b := by
    refine sum_comm' fun a b => ?_
    simp only [mem_range, mem_Ico]
    omega
  have h4 : wordFormDeriv θ dθ g w x u v - wordFormDeriv θ dθ g w x v u =
      ∑ i ∈ range n, (g (w.take i) x * (dθ (w.drop i) x u v - dθ (w.drop i) x v u)) +
      ∑ b ∈ range n, (wordForm θ g (w.take b) x u * θ (w.drop b) x v -
        wordForm θ g (w.take b) x v * θ (w.drop b) x u) := by
    simp only [wordFormDeriv, _root_.sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [← sub_eq_zero, h4, sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib, h3]
  exact neg_add_cancel _

/-- The coefficients of `primitive θ x₀` solve the equation word by word. -/
theorem hasFDerivWithinAt_primitive (hs : Convex ℝ s) (hne : (interior s).Nonempty)
    (hx₀ : x₀ ∈ s) (hθ0 : ∀ x ∈ s, θ [] x = 0) (hθc : ∀ w, ContinuousOn (θ w) s)
    (hθ : ∀ w, ∀ x ∈ interior s, HasFDerivAt (θ w) (dθ w x) x)
    (hflat : ∀ w, ∀ x ∈ interior s, ∀ u v, dθ w x u v - dθ w x v u +
      ∑ i ∈ range (w.length + 1),
        (θ (w.take i) x u * θ (w.drop i) x v - θ (w.take i) x v * θ (w.drop i) x u) = 0)
    (w : List X) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (primitive θ x₀ w) (wordForm θ (primitive θ x₀) w x) s x := by
  induction hn : w.length using Nat.strong_induction_on generalizing w x with
  | _ n ih =>
    rcases eq_or_ne w [] with rfl | hw
    · have : primitive θ x₀ [] = fun _ => 1 := funext fun y => primitive_nil y
      rw [this]
      simpa [wordForm] using hasFDerivWithinAt_const (1 : 𝕜) x s
    · have ih' : ∀ i < w.length, ∀ y ∈ s, HasFDerivWithinAt (primitive θ x₀ (w.take i))
          (wordForm θ (primitive θ x₀) (w.take i) y) s y := fun i hi y hy =>
        ih (w.take i).length (by rw [List.length_take]; omega) (w.take i) hy rfl
      have h1 : primitive θ x₀ w =
          fun b => ∫ᶜ y in Path.segment x₀ b, wordForm θ (primitive θ x₀) w y :=
        funext fun b => primitive_eq_curveIntegral hw b
      rw [h1]
      refine hs.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivAt_interior
        (dω := wordFormDeriv θ dθ (primitive θ x₀) w) ?_ (fun y hy => ?_) (fun y hy u v => ?_)
        hne hx₀ hx
      · unfold wordForm
        refine continuousOn_finsetSum _ fun i hi => ?_
        have hc : ContinuousOn (primitive θ x₀ (w.take i)) s := fun y hy =>
          (ih' i (mem_range.1 hi) y hy).continuousWithinAt
        exact hc.smul (hθc _)
      · have hys : y ∈ s := interior_subset hy
        refine (hasFDerivWithinAt_wordForm (fun i hi => ih' i hi y hys) fun v =>
          (hθ v y hy).hasFDerivWithinAt).hasFDerivAt (mem_interior_iff_mem_nhds.1 hy)
      · exact wordFormDeriv_symm (hθ0 y (interior_subset hy)) fun w' => hflat w' y hy u v

/-- **Poincaré lemma for nilpotent flat connections.**  On a convex set `s` with nonempty
interior, let the connection form `θ`, without constant term, be continuous on `s`, and
differentiable and flat in the interior of `s`.  Then `primitive θ x₀` solves `dg = g θ` on `s`,
the derivatives being taken within `s`. -/
theorem isPrimitiveOn_primitive (hs : Convex ℝ s) (hne : (interior s).Nonempty)
    (hx₀ : x₀ ∈ s) (hθ0 : ∀ x ∈ s, θ [] x = 0) (hθc : ∀ w, ContinuousOn (θ w) s)
    (hθ : ∀ w, ∀ x ∈ interior s, HasFDerivAt (θ w) (dθ w x) x)
    (hflat : ∀ w, ∀ x ∈ interior s, ∀ u v, dθ w x u v - dθ w x v u +
      ∑ i ∈ range (w.length + 1),
        (θ (w.take i) x u * θ (w.drop i) x v - θ (w.take i) x v * θ (w.drop i) x u) = 0) :
    IsPrimitiveOn θ (primitive θ x₀) s := fun w x hx => by
  rw [sum_smul_eq_wordForm (hθ0 x hx)]
  exact hasFDerivWithinAt_primitive hs hne hx₀ hθ0 hθc hθ hflat w hx

/-- Existence of primitives of nilpotent flat connections: the statement of
`isPrimitiveOn_primitive` without the name of the solution. -/
theorem exists_isPrimitiveOn (hs : Convex ℝ s) (hne : (interior s).Nonempty)
    (hx₀ : x₀ ∈ s) (hθ0 : ∀ x ∈ s, θ [] x = 0) (hθc : ∀ w, ContinuousOn (θ w) s)
    (hθ : ∀ w, ∀ x ∈ interior s, HasFDerivAt (θ w) (dθ w x) x)
    (hflat : ∀ w, ∀ x ∈ interior s, ∀ u v, dθ w x u v - dθ w x v u +
      ∑ i ∈ range (w.length + 1),
        (θ (w.take i) x u * θ (w.drop i) x v - θ (w.take i) x v * θ (w.drop i) x u) = 0) :
    ∃ g : List X → E → 𝕜, IsPrimitiveOn θ g s ∧ (∀ x, g [] x = 1) ∧ ∀ w, w ≠ [] → g w x₀ = 0 :=
  ⟨primitive θ x₀, isPrimitiveOn_primitive hs hne hx₀ hθ0 hθc hθ hflat, primitive_nil,
    fun _ hw => primitive_self hw⟩

namespace IsPrimitiveOn

/-- A primitive on a set is a primitive on every subset. -/
theorem mono {t : Set E} (hg : IsPrimitiveOn θ g s) (hts : t ⊆ s) : IsPrimitiveOn θ g t :=
  fun w x hx => (hg w x (hts hx)).mono hts

/-- The equation only depends on the values of the form and of the function on the set. -/
theorem congr {θ' : List X → E → E →L[ℝ] 𝕜} (hg : IsPrimitiveOn θ g s)
    (hθ : ∀ w, ∀ x ∈ s, θ' w x = θ w x) (hgg : ∀ w, ∀ x ∈ s, g' w x = g w x) :
    IsPrimitiveOn θ' g' s := by
  intro w x hx
  refine ((hg w x hx).congr (fun y hy => hgg w y hy) (hgg w x hx)).congr_fderiv ?_
  refine sum_congr rfl fun i _ => ?_
  rw [hθ _ x hx, hgg _ x hx]

/-- The coefficients of a primitive are continuous. -/
theorem continuousOn (hg : IsPrimitiveOn θ g s) (w : List X) : ContinuousOn (g w) s :=
  fun x hx => (hg w x hx).continuousWithinAt

/-- At the points of which `s` is a neighbourhood the derivatives are derivatives in the
ordinary sense. -/
theorem hasFDerivAt (hg : IsPrimitiveOn θ g s) (w : List X) {x : E} (hx : s ∈ nhds x) :
    HasFDerivAt (g w) (∑ i ∈ range (w.length + 1), g (w.take i) x • θ (w.drop i) x) x :=
  (hg w x (mem_of_mem_nhds hx)).hasFDerivAt hx

/-- Two primitives of a connection form without constant term on a convex set agree as soon as
they agree at one point. -/
theorem eqOn (hg : IsPrimitiveOn θ g s) (hg' : IsPrimitiveOn θ g' s) (hs : Convex ℝ s)
    (hθ0 : ∀ x ∈ s, θ [] x = 0) (hx₀ : x₀ ∈ s) (h0 : ∀ w, g w x₀ = g' w x₀) (w : List X) :
    Set.EqOn (g w) (g' w) s := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro x hx
    have hd : ∀ y ∈ s, HasFDerivWithinAt (fun z => g w z - g' w z) (0 : E →L[ℝ] 𝕜) s y := by
      intro y hy
      have h := (hg w y hy).sub (hg' w y hy)
      rw [sum_smul_eq_wordForm (hθ0 y hy), sum_smul_eq_wordForm (hθ0 y hy)] at h
      have e : wordForm θ g w y - wordForm θ g' w y = 0 := by
        rw [sub_eq_zero]
        unfold wordForm
        refine sum_congr rfl fun i hi => ?_
        rw [ih (w.take i).length (by rw [List.length_take]; have := mem_range.1 hi; omega)
          (w.take i) rfl hy]
      rw [e] at h
      exact h
    have hc := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (C := 0) hd
      (fun y _ => by simp) hx₀ hx
    rw [zero_mul, norm_le_zero_iff, h0 w, sub_self, sub_zero, sub_eq_zero] at hc
    exact hc

/-- Two primitives of a connection form without constant term on a convex set agree as soon as
they agree at one point of the closure of the set at which their coefficients are continuous. -/
theorem eqOn_of_mem_closure (hg : IsPrimitiveOn θ g s) (hg' : IsPrimitiveOn θ g' s)
    (hs : Convex ℝ s) (hθ0 : ∀ x ∈ s, θ [] x = 0) (hx₀ : x₀ ∈ closure s)
    (hc : ∀ w, ContinuousWithinAt (g w) s x₀) (hc' : ∀ w, ContinuousWithinAt (g' w) s x₀)
    (h0 : ∀ w, g w x₀ = g' w x₀) (w : List X) : Set.EqOn (g w) (g' w) s := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro x hx
    have hd : ∀ y ∈ s, HasFDerivWithinAt (fun z => g w z - g' w z) (0 : E →L[ℝ] 𝕜) s y := by
      intro y hy
      have h := (hg w y hy).sub (hg' w y hy)
      rw [sum_smul_eq_wordForm (hθ0 y hy), sum_smul_eq_wordForm (hθ0 y hy)] at h
      have e : wordForm θ g w y - wordForm θ g' w y = 0 := by
        rw [sub_eq_zero]
        unfold wordForm
        refine sum_congr rfl fun i hi => ?_
        rw [ih (w.take i).length (by rw [List.length_take]; have := mem_range.1 hi; omega)
          (w.take i) rfl hy]
      rw [e] at h
      exact h
    have hconst : ∀ y ∈ s, g w y - g' w y = g w x - g' w x := by
      intro y hy
      have hc := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (C := 0) hd
        (fun y _ => by simp) hx hy
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc
      exact hc
    have hne : (nhdsWithin x₀ s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx₀
    have h1 : Filter.Tendsto (fun y => g w y - g' w y) (nhdsWithin x₀ s)
        (nhds (g w x₀ - g' w x₀)) := (hc w).sub (hc' w)
    have h2 : Filter.Tendsto (fun y => g w y - g' w y) (nhdsWithin x₀ s)
        (nhds (g w x - g' w x)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
        (hconst y hy).symm)
    have h3 := tendsto_nhds_unique h1 h2
    rw [h0 w, sub_self] at h3
    exact sub_eq_zero.1 h3.symm

/-- The product of a constant and a primitive, in this order, is a primitive. -/
theorem leftMul (hg : IsPrimitiveOn θ g s) (c : List X → 𝕜) :
    IsPrimitiveOn θ (fun w x => ∑ i ∈ range (w.length + 1), c (w.take i) * g (w.drop i) x) s := by
  intro w x hx
  set n := w.length with hn
  have h1 : HasFDerivWithinAt (fun y => ∑ i ∈ range (n + 1), c (w.take i) * g (w.drop i) y)
      (∑ i ∈ range (n + 1), c (w.take i) • ∑ j ∈ range ((w.drop i).length + 1),
        g ((w.drop i).take j) x • θ ((w.drop i).drop j) x) s x :=
    HasFDerivWithinAt.fun_sum fun i _ => (hg (w.drop i) x hx).const_mul (c (w.take i))
  refine h1.congr_fderiv ?_
  let T : ℕ → ℕ → E →L[ℝ] 𝕜 := fun i k =>
    (c (w.take i) * g ((w.take k).drop i) x) • θ (w.drop k) x
  have e1 : ∀ i ∈ range (n + 1), c (w.take i) • ∑ j ∈ range ((w.drop i).length + 1),
      g ((w.drop i).take j) x • θ ((w.drop i).drop j) x = ∑ k ∈ Ico i (n + 1), T i k := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [Finset.sum_Ico_eq_sum_range, List.length_drop, smul_sum]
    have : n + 1 - i = n - i + 1 := by omega
    rw [this]
    refine sum_congr rfl fun j _ => ?_
    simp only [T]
    rw [List.take_drop, List.drop_drop, smul_smul]
  have e2 : ∀ k ∈ range (n + 1), (∑ i ∈ range ((w.take k).length + 1),
      c ((w.take k).take i) * g ((w.take k).drop i) x) • θ (w.drop k) x =
      ∑ i ∈ range (k + 1), T i k := by
    intro k hk
    have hk' := mem_range.1 hk
    rw [List.length_take, min_eq_left (by omega)]
    ext v
    simp only [T, smul_apply, _root_.sum_apply, smul_eq_mul, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [List.take_take, min_eq_left (by have := mem_range.1 hi; omega)]
  rw [sum_congr rfl e1, sum_congr rfl e2]
  refine sum_comm' fun i k => ?_
  simp only [mem_range, mem_Ico]
  omega

end IsPrimitiveOn

end NilpotentConnection
