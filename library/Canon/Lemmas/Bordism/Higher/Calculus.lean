import Canon.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tools for writing down embedded bordisms

Three kinds of tools, none of which mentions the spaces of bordisms themselves.

* Derivatives along lines: the derivative of a differentiable map in a direction is the
  derivative at `0` of its restriction to the line in that direction, coordinate by coordinate
  for maps into `ℝ^c`; the derivative of an affine map; the equation of the unit circle; the
  equation `y - x |x|`, which is once but not twice differentiable; the first two derivatives
  at the origin of a smooth map of the plane that vanishes on a parabolic arc.
* Properness: a subset of a product `V × B` that is bounded in the direction of `V` and closed
  relative to the part over a subset `S` of `B` is proper over `S`, and conversely a subset that
  is proper over an open subset `S` of a locally compact space is relatively closed.
* Coordinates: the coordinate functionals of `ℝ^r × ℝ^d × ℝ^(l+1)`, its dimension, the image in
  it of a subset of `ℝ^r × ℝ^d × |Δ^l|_e` given by conditions on the coordinates, and constant
  families of one or two intervals.
-/

open scoped ContDiff Topology

namespace HigherBord

/-! ### Derivatives along lines -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative of a differentiable map in a direction `e` is the derivative at `0` of its
restriction to the line through the point in that direction. -/
theorem fderiv_apply_eq_of_hasDerivAt_line {F : E → G} {x e : E} {y : G}
    (hF : DifferentiableAt ℝ F x) (h : HasDerivAt (fun s : ℝ => F (x + s • e)) y 0) :
    fderiv ℝ F x e = y :=
  HasDerivAt.unique (hF.hasFDerivAt.hasLineDerivAt e) h

/-- The derivative of a differentiable map into `ℝ^c` in a direction `e`, computed coordinate
by coordinate along the line through the point in that direction. -/
theorem fderiv_apply_eq_of_forall_hasDerivAt_line {c : ℕ} {F : E → Fin c → ℝ} {x e : E}
    {y : Fin c → ℝ} (hF : DifferentiableAt ℝ F x)
    (h : ∀ i, HasDerivAt (fun s : ℝ => F (x + s • e) i) (y i) 0) : fderiv ℝ F x e = y :=
  fderiv_apply_eq_of_hasDerivAt_line hF (hasDerivAt_pi.2 h)

/-- The derivative of an affine map is its linear part. -/
theorem fderiv_clm_sub_const (L : E →L[ℝ] G) (b : G) (x : E) :
    fderiv ℝ (fun e => L e - b) x = L := by
  rw [fderiv_sub_const]
  exact L.fderiv

/-- The equation `x_0^2 + x_1^2 - 1` of the unit circle in the plane. -/
def circleEquation (x : Fin 2 → ℝ) : Fin 1 → ℝ := fun _ => x 0 ^ 2 + x 1 ^ 2 - 1

/-- The equation of the unit circle is smooth. -/
theorem contDiff_circleEquation : ContDiff ℝ ∞ circleEquation := by
  unfold circleEquation
  fun_prop

/-- The derivative of the equation of the unit circle. -/
theorem fderiv_circleEquation (x e : Fin 2 → ℝ) :
    fderiv ℝ circleEquation x e = fun _ => 2 * x 0 * e 0 + 2 * x 1 * e 1 := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_circleEquation.differentiable (by simp) x) fun _ => ?_
  have h0 : HasDerivAt (fun s : ℝ => x 0 + s * e 0) (e 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e 0)).const_add (x 0)
  have h1 : HasDerivAt (fun s : ℝ => x 1 + s * e 1) (e 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e 1)).const_add (x 1)
  have h : HasDerivAt (fun s : ℝ => (x 0 + s * e 0) ^ 2 + (x 1 + s * e 1) ^ 2 - 1)
      (2 * x 0 * e 0 + 2 * x 1 * e 1) 0 := by
    exact (((h0.pow 2).add (h1.pow 2)).sub_const 1).congr_deriv (by norm_num)
  simpa [circleEquation] using h

/-- The zero set of the equation of the unit circle is the unit circle. -/
theorem circleEquation_eq_zero_iff (x : Fin 2 → ℝ) :
    circleEquation x = 0 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  constructor
  · intro h
    have := congrFun h 0
    simp only [circleEquation, Pi.zero_apply] at this
    linarith
  · intro h
    funext i
    simp [circleEquation, h]

/-- At a point of the unit circle, the derivative of its equation is onto. -/
theorem surjective_fderiv_circleEquation {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    Function.Surjective (fderiv ℝ circleEquation x) := by
  intro y
  refine ⟨(y 0 / 2) • x, ?_⟩
  rw [fderiv_circleEquation]
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination y 0 * hx

/-- A line through a point: the curve `s ↦ x + s • v` has velocity `v`. -/
theorem hasDerivAt_line (x v : E) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

/-- The function `x ↦ x |x|` has derivative `2 |x|` at every point. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : HasDerivAt (fun y : ℝ => -(y ^ 2)) (2 * |x|) x := by
      refine (hasDerivAt_pow 2 x).neg.congr_deriv ?_
      simp [abs_of_neg hx]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [abs_of_neg hy]
    ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have h : Filter.Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (2 * |(0 : ℝ)|)) := by
      have h' : Filter.Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 (2 * |(0 : ℝ)|)) := by
        simpa using continuous_abs.tendsto (0 : ℝ)
      exact h'.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [slope, vsub_eq_sub, sub_zero, abs_zero, mul_zero, smul_eq_mul]
    field_simp
  · have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * |x|) x := by
      refine (hasDerivAt_pow 2 x).congr_deriv ?_
      simp [abs_of_pos hx]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [abs_of_pos hy]
    ring

/-- The function `x ↦ x |x|` is continuously differentiable. -/
theorem contDiff_one_mul_abs : ContDiff ℝ 1 fun y : ℝ => y * |y| := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_mul_abs x).differentiableAt, ?_⟩
  have h : deriv (fun y : ℝ => y * |y|) = fun x => 2 * |x| :=
    funext fun x => (hasDerivAt_mul_abs x).deriv
  rw [h]
  fun_prop

/-- The equation `y - x |x|` of the graph of `x ↦ x |x|` in the plane. -/
def mulAbsEquation (p : ℝ × ℝ) : Fin 1 → ℝ := fun _ => p.2 - p.1 * |p.1|

/-- The equation of the graph of `x ↦ x |x|` is continuously differentiable. -/
theorem contDiff_one_mulAbsEquation : ContDiff ℝ 1 mulAbsEquation :=
  contDiff_pi.mpr fun _ => contDiff_snd.sub (contDiff_one_mul_abs.comp contDiff_fst)

/-- The zero set of the equation `y - x |x|` is the graph of `x ↦ x |x|`. -/
theorem mulAbsEquation_eq_zero_iff (p : ℝ × ℝ) : mulAbsEquation p = 0 ↔ p.2 = p.1 * |p.1| := by
  constructor
  · intro h
    have := congrFun h 0
    simp only [mulAbsEquation, Pi.zero_apply] at this
    linarith
  · intro h
    funext i
    simp [mulAbsEquation, h]

/-- The derivative of the equation `y - x |x|` is onto at every point: in the direction of the
second coordinate it is the identity. -/
theorem surjective_fderiv_mulAbsEquation (p : ℝ × ℝ) :
    Function.Surjective (fderiv ℝ mulAbsEquation p) := by
  intro y
  refine ⟨(0, y 0), ?_⟩
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_one_mulAbsEquation.differentiable (by simp) p) fun i => ?_
  rw [Fin.fin_one_eq_zero i]
  have h : HasDerivAt (fun s : ℝ => p.2 + s * y 0 - p.1 * |p.1|) (y 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (y 0)).const_add p.2).sub_const (p.1 * |p.1|)
  simpa [mulAbsEquation] using h

/-- A function on the line that is differentiable at `0` and vanishes on `[0, ε)` has derivative
zero at `0`. -/
theorem eq_zero_of_hasDerivAt_of_eqOn_Ico {h : ℝ → G} {h' : G} {ε : ℝ} (hε : 0 < ε)
    (hd : HasDerivAt h h' 0) (h0 : ∀ t, 0 ≤ t → t < ε → h t = 0) : h' = 0 := by
  have h1 : HasDerivWithinAt h h' (Set.Ici 0) 0 := hd.hasDerivWithinAt
  have h2 : HasDerivWithinAt h 0 (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : G)).congr_of_eventuallyEq ?_
      (h0 0 le_rfl hε)
    filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hε)] with t ht
    exact h0 t ht.1 ht.2
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2

/-- If a smooth map of the plane vanishes on the arc `t ↦ (a t, b t²)`, `0 ≤ t < ε`, then at the
origin its derivative kills `(a, 0)`, and its second derivative on the pair `(a, 0)`, `(a, 0)`
plus its derivative on `(0, 2 b)` is zero: the first two derivatives at `0` of the map along the
arc vanish. -/
theorem fderiv_eq_zero_of_vanish_on_arc {F : ℝ × ℝ → G} (hF : ContDiff ℝ ∞ F) (a b : ℝ) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ t, 0 ≤ t → t < ε → F (a * t, b * t ^ 2) = 0) :
    fderiv ℝ F 0 (a, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ F) 0 (a, 0) (a, 0) + fderiv ℝ F 0 (0, 2 * b) = 0 := by
  set γ : ℝ → ℝ × ℝ := fun t => (a * t, b * t ^ 2) with hγdef
  have hγ : ∀ t, HasDerivAt γ (a, 2 * b * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a * t) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun t : ℝ => b * t ^ 2) (2 * b * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul b).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    exact h1.prodMk h2
  have hγ0 : γ 0 = 0 := by simp [hγdef]
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF' : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by simp)
  set φ' : ℝ → G := fun t => fderiv ℝ F (γ t) (a, 2 * b * t) with hφ'def
  have hφ : ∀ t, HasDerivAt (fun t => F (γ t)) (φ' t) t := fun t =>
    (hFd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hL : HasDerivAt (fun t => fderiv ℝ F (γ t))
      (fderiv ℝ (fderiv ℝ F) (γ 0) (a, 2 * b * 0)) 0 :=
    (hF' (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0)
  have hv : HasDerivAt (fun t : ℝ => ((a, 2 * b * t) : ℝ × ℝ)) (0, 2 * b) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const 0 a
    have h2 : HasDerivAt (fun t : ℝ => 2 * b * t) (2 * b) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * b)
    exact h1.prodMk h2
  have hφ'' := hL.clm_apply hv
  have hφ0 : ∀ t, 0 ≤ t → t < ε → φ' t = 0 := by
    intro t ht0 htε
    rcases ht0.eq_or_lt with rfl | ht0
    · exact eq_zero_of_hasDerivAt_of_eqOn_Ico hε (hφ 0) h0
    · refine (hφ t).unique ((hasDerivAt_const t (0 : G)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds ht0 htε] with s hs
      exact h0 s hs.1.le hs.2
  have e1 := hφ0 0 le_rfl hε
  have e2 := eq_zero_of_hasDerivAt_of_eqOn_Ico hε hφ'' hφ0
  simp only [hφ'def, hγ0, mul_zero] at e1 e2
  exact ⟨e1, e2⟩

end Calculus

/-! ### Properness -/

section Proper

variable {V B : Type*} [TopologicalSpace B]

/-- The part over a compact set `K ⊆ S` of a subset of `V × B` that is closed relative to
`V × S` and bounded in the direction of `V` is compact. -/
theorem isCompact_inter_preimage_of_isBounded [PseudoMetricSpace V] [ProperSpace V] [T2Space B]
    {M : Set (V × B)} {S K : Set B} (hbdd : Bornology.IsBounded (Prod.fst '' M))
    (hclosed : ∀ x ∈ closure M, x.2 ∈ S → x ∈ M) (hKS : K ⊆ S) (hK : IsCompact K) :
    IsCompact (M ∩ Prod.snd ⁻¹' K) := by
  have hKc : IsClosed (Prod.snd ⁻¹' K : Set (V × B)) := hK.isClosed.preimage continuous_snd
  have hcl : IsClosed (M ∩ Prod.snd ⁻¹' K) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hx1 : x ∈ closure M := closure_mono Set.inter_subset_left hx
    have hx2 : x ∈ Prod.snd ⁻¹' K := hKc.closure_subset_iff.2 Set.inter_subset_right hx
    exact ⟨hclosed x hx1 (hKS hx2), hx2⟩
  refine (hbdd.isCompact_closure.prod hK).of_isClosed_subset hcl ?_
  rintro x ⟨hxM, hxK⟩
  exact ⟨subset_closure ⟨x, hxM, rfl⟩, hxK⟩

/-- A subset of `V × S`, with `S` open in a locally compact space, whose part over each compact
subset of `S` is compact, is closed relative to `V × S`. -/
theorem mem_of_mem_closure_of_isCompact_inter_preimage [TopologicalSpace V] [T2Space V]
    [T2Space B] [LocallyCompactSpace B] {M : Set (V × B)} {S : Set B} (hS : IsOpen S)
    (hproper : ∀ K : Set B, K ⊆ S → IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K))
    {x : V × B} (hx : x ∈ closure M) (hxS : x.2 ∈ S) : x ∈ M := by
  obtain ⟨K, hK, hxK, hKS⟩ := exists_compact_subset hS hxS
  have hcl : IsClosed (M ∩ Prod.snd ⁻¹' K) := (hproper K hKS hK).isClosed
  have hnhds : Prod.snd ⁻¹' interior K ∈ nhds x :=
    (isOpen_interior.preimage continuous_snd).mem_nhds hxK
  have hx' : x ∈ closure (M ∩ Prod.snd ⁻¹' K) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro t ht
    obtain ⟨y, ⟨hyt, hyK⟩, hyM⟩ := hx _ (Filter.inter_mem ht hnhds)
    exact ⟨y, hyt, hyM, (interior_subset hyK : y.2 ∈ K)⟩
  exact (hcl.closure_subset hx').1

end Proper

/-! ### Coordinates -/

section Coordinates

variable {r d l : ℕ}

/-- The coordinate `e ↦ e.1 i` of the factor `ℝ^r`. -/
def coordV (r d l : ℕ) (i : Fin r) :
    ((Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The coordinate `e ↦ e.2.1 i` of the factor `ℝ^d`. -/
def coordT (r d l : ℕ) (i : Fin d) :
    ((Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The coordinate `e ↦ e.2.2 i` of the factor `ℝ^(l+1)`. -/
def coordS (r d l : ℕ) (i : Fin (l + 1)) :
    ((Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp]
theorem coordV_apply (i : Fin r) (e : (Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) :
    coordV r d l i e = e.1 i :=
  rfl

@[simp]
theorem coordT_apply (i : Fin d) (e : (Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) :
    coordT r d l i e = e.2.1 i :=
  rfl

@[simp]
theorem coordS_apply (i : Fin (l + 1)) (e : (Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) :
    coordS r d l i e = e.2.2 i :=
  rfl

/-- The dimension of `ℝ^r × ℝ^d × ℝ^(l+1)`. -/
theorem finrank_coords (r d l : ℕ) :
    Module.finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) = r + d + (l + 1) := by
  simp [Module.finrank_prod, add_assoc]

/-- The image in `ℝ^r × ℝ^d × ℝ^(l+1)` of the subset of `ℝ^r × ℝ^d × |Δ^l|_e` given by a
condition on the coordinates: the points that satisfy the condition and whose last component
has coordinate sum one. -/
theorem image_coords_setOf (P : (Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Prop) :
    (fun x : (Fin r → ℝ) × (Fin d → ℝ) × ExtSimplex l => (x.1, x.2.1, x.2.2.1)) ''
      {x | P (x.1, x.2.1, x.2.2.1)} = {e | P e ∧ ∑ i, e.2.2 i = 1} := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.2.2.2⟩
  · rintro ⟨hP, hs⟩
    exact ⟨(e.1, e.2.1, ⟨e.2.2, hs⟩), hP, rfl⟩

/-- The constant family of `k + 1` copies of the interval `[a, b]`. -/
def IntSimplex.const (k l : ℕ) (a b : ℝ) (h : a < b) : IntSimplex k l where
  a _ _ := a
  b _ _ := b
  smooth_a _ := ExtSimplex.isSmooth_const a
  smooth_b _ := ExtSimplex.isSmooth_const b
  lt _ _ := h
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

@[simp]
theorem IntSimplex.const_a (k l : ℕ) (a b : ℝ) (h : a < b) (j : Fin (k + 1))
    (s : ExtSimplex l) : (IntSimplex.const k l a b h).a j s = a :=
  rfl

@[simp]
theorem IntSimplex.const_b (k l : ℕ) (a b : ℝ) (h : a < b) (j : Fin (k + 1))
    (s : ExtSimplex l) : (IntSimplex.const k l a b h).b j s = b :=
  rfl

/-- The constant family of the two intervals `[a₀, b₀] ≤ [a₁, b₁]`. -/
def IntSimplex.constPair (l : ℕ) (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) : IntSimplex 1 l where
  a j _ := ![a₀, a₁] j
  b j _ := ![b₀, b₁] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by
    fin_cases j
    · exact h₀
    · exact h₁
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact ha
    · exact absurd hij (by decide)
    · exact le_rfl
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hb
    · exact absurd hij (by decide)
    · exact le_rfl

@[simp]
theorem IntSimplex.constPair_a (l : ℕ) (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (j : Fin 2) (s : ExtSimplex l) :
    (IntSimplex.constPair l a₀ b₀ a₁ b₁ h₀ h₁ ha hb).a j s = ![a₀, a₁] j :=
  rfl

@[simp]
theorem IntSimplex.constPair_b (l : ℕ) (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (j : Fin 2) (s : ExtSimplex l) :
    (IntSimplex.constPair l a₀ b₀ a₁ b₁ h₀ h₁ ha hb).b j s = ![b₀, b₁] j :=
  rfl

/-- The extended `0`-simplex has only one point. -/
instance ExtSimplex.instSubsingletonZero : Subsingleton (ExtSimplex 0) :=
  ⟨fun s t => Subtype.ext (funext fun i => by
    have hs := s.2
    have ht := t.2
    rw [Fin.sum_univ_one] at hs ht
    rw [Fin.fin_one_eq_zero i, hs, ht])⟩

end Coordinates

end HigherBord
