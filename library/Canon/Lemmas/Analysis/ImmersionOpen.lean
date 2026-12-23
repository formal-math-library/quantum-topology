/-
Injective immersions of a compact set: an open condition on the parameter of a family.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Openness of the injective immersions of a compact set

Let `K p : E → F` be a family of maps of a finite-dimensional real normed space `E`, depending on
a parameter `p` in a real normed space, and jointly continuously differentiable near
`{p₀} × S` for a compact set `S`.  If `K p₀` is injective on `S` and its derivative is injective
at every point of `S`, then the same holds for all parameters near `p₀`.

The derivatives stay injective because the injective linear maps form an open set and the
derivative in the second variable is jointly continuous.  Injectivity on `S` is the usual
argument with two cases: two different points of `S` have different images under `K p₀`, hence
under `K p` nearby; near a point of the diagonal the strict differentiability of the family and
the lower bound of the injective derivative separate the images.  Compactness of `S` and of
`S × S` makes both conditions uniform.

## Main statements

* `ImmersionOpen.eventually_injective_fderiv`: the derivatives stay injective on `S`.
* `ImmersionOpen.eventually_injOn`: the maps stay injective on `S`.
* `ImmersionOpen.exists_forall_dist_lt`: both, for the parameters in a ball about `p₀`.
* `ImmersionOpen.exists_forall_mem_thickening`: both, for the parameters near a compact set of
  parameters at each of which the map is an injective immersion of `S`.
* `ImmersionOpen.eventually_disjoint_image`, `ImmersionOpen.eventually_disjoint_image_image`:
  the companions for continuous families: the image of a compact set stays disjoint from a
  closed set, and from the image of a second compact set under a second family.
-/

open Set Filter Topology Function

namespace ImmersionOpen

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a member of a family is the derivative of the family on the vectors with
no component along the parameter. -/
theorem fderiv_eq_comp_inr {K : P → E → F} {p : P} {q : E}
    (h : DifferentiableAt ℝ (uncurry K) (p, q)) :
    fderiv ℝ (K p) q = (fderiv ℝ (uncurry K) (p, q)).comp (ContinuousLinearMap.inr ℝ P E) :=
  (h.hasFDerivAt.comp q (hasFDerivAt_prodMk_right p q)).fderiv

/-- The derivative of a family in its second variable is jointly continuous at the points where
the family is continuously differentiable. -/
theorem continuousAt_fderiv {K : P → E → F} {p : P} {q : E}
    (h : ContDiffAt ℝ 1 (uncurry K) (p, q)) :
    ContinuousAt (fun z : P × E => fderiv ℝ (K z.1) z.2) (p, q) := by
  have h₁ : ContDiffAt ℝ 1 (uncurry fun (z : P × E) (y : E) => K z.1 y) ((p, q), q) :=
    ContDiffAt.comp (g := uncurry K) (f := fun w : (P × E) × E => (w.1.1, w.2)) ((p, q), q) h
      (by fun_prop)
  exact (ContDiffAt.fderiv (m := 0) (f := fun (z : P × E) (y : E) => K z.1 y) h₁ contDiffAt_snd
    (by simp)).continuousAt

/-- The derivatives of the members of a family stay injective at the points of a compact set. -/
theorem eventually_injective_fderiv [FiniteDimensional ℝ E] {K : P → E → F} {S : Set E}
    (hS : IsCompact S) {p₀ : P} (hK : ∀ q ∈ S, ContDiffAt ℝ 1 (uncurry K) (p₀, q))
    (hd : ∀ q ∈ S, Injective (fderiv ℝ (K p₀) q)) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ S, Injective (fderiv ℝ (K p) q) :=
  hS.eventually_forall_of_forall_eventually fun q hq =>
    (continuousAt_fderiv (hK q hq)).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds (hd q hq))

/-- Near a point of the diagonal where the derivative of the member `K p₀` is injective, two
points with the same image under one member of the family are equal. -/
theorem eventually_eq_of_injective_fderiv [FiniteDimensional ℝ E] {K : P → E → F} {p₀ : P}
    {q : E} (hK : ContDiffAt ℝ 1 (uncurry K) (p₀, q)) (hd : Injective (fderiv ℝ (K p₀) q)) :
    ∀ᶠ w : P × E × E in 𝓝 (p₀, q, q), K w.1 w.2.1 = K w.1 w.2.2 → w.2.1 = w.2.2 := by
  obtain ⟨c, hc, hanti⟩ := (fderiv ℝ (K p₀) q).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hd)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hbound := (hK.hasStrictFDerivAt one_ne_zero).isLittleO.def
    (c := (2 * (c : ℝ))⁻¹) (by positivity)
  have hcont : ContinuousAt (fun w : P × E × E => ((w.1, w.2.1), (w.1, w.2.2))) (p₀, q, q) := by
    fun_prop
  filter_upwards [hcont.eventually hbound] with w hw hKw
  have h₁ : ‖fderiv ℝ (K p₀) q (w.2.1 - w.2.2)‖ ≤ (2 * (c : ℝ))⁻¹ * ‖w.2.1 - w.2.2‖ := by
    have h₂ : uncurry K (w.1, w.2.1) - uncurry K (w.1, w.2.2) = 0 := by
      simp only [uncurry_apply_pair, hKw, sub_self]
    have h₃ : ((w.1, w.2.1) : P × E) - (w.1, w.2.2) = (0, w.2.1 - w.2.2) := by
      simp only [Prod.mk_sub_mk, sub_self]
    have h₄ : fderiv ℝ (uncurry K) (p₀, q) (0, w.2.1 - w.2.2)
        = fderiv ℝ (K p₀) q (w.2.1 - w.2.2) := by
      rw [fderiv_eq_comp_inr (hK.differentiableAt one_ne_zero)]
      simp
    have h₅ : ‖((0 : P), w.2.1 - w.2.2)‖ = ‖w.2.1 - w.2.2‖ := by
      simp [Prod.norm_def]
    simpa only [h₂, h₃, h₄, h₅, zero_sub, norm_neg] using hw
  have h₆ : ‖w.2.1 - w.2.2‖ ≤ c * ‖fderiv ℝ (K p₀) q (w.2.1 - w.2.2)‖ :=
    ZeroHomClass.bound_of_antilipschitz (fderiv ℝ (K p₀) q).toLinearMap hanti _
  have h₇ : (c : ℝ) * ((2 * (c : ℝ))⁻¹ * ‖w.2.1 - w.2.2‖) = ‖w.2.1 - w.2.2‖ / 2 := by
    field_simp
  have h₈ : ‖w.2.1 - w.2.2‖ ≤ ‖w.2.1 - w.2.2‖ / 2 :=
    h₆.trans ((mul_le_mul_of_nonneg_left h₁ hc'.le).trans_eq h₇)
  have h₉ : ‖w.2.1 - w.2.2‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h₉)

/-- The members of a family stay injective on a compact set on which one of them is an
injective immersion. -/
theorem eventually_injOn [FiniteDimensional ℝ E] {K : P → E → F} {S : Set E}
    (hS : IsCompact S) {p₀ : P} (hK : ∀ q ∈ S, ContDiffAt ℝ 1 (uncurry K) (p₀, q))
    (hinj : InjOn (K p₀) S) (hd : ∀ q ∈ S, Injective (fderiv ℝ (K p₀) q)) :
    ∀ᶠ p in 𝓝 p₀, InjOn (K p) S := by
  have key : ∀ z ∈ S ×ˢ S, ∀ᶠ w : P × E × E in 𝓝 (p₀, z),
      K w.1 w.2.1 = K w.1 w.2.2 → w.2.1 = w.2.2 := by
    rintro ⟨q, q'⟩ ⟨hq, hq'⟩
    by_cases hqq : q = q'
    · subst hqq
      exact eventually_eq_of_injective_fderiv (hK q hq) (hd q hq)
    · have hne : K p₀ q - K p₀ q' ≠ 0 := fun h => hqq (hinj hq hq' (sub_eq_zero.1 h))
      have h₁ : ContinuousAt (fun w : P × E × E => K w.1 w.2.1) (p₀, q, q') :=
        ContinuousAt.comp (g := uncurry K) (f := fun w : P × E × E => (w.1, w.2.1))
          (x := (p₀, q, q')) (hK q hq).continuousAt (by fun_prop)
      have h₂ : ContinuousAt (fun w : P × E × E => K w.1 w.2.2) (p₀, q, q') :=
        ContinuousAt.comp (g := uncurry K) (f := fun w : P × E × E => (w.1, w.2.2))
          (x := (p₀, q, q')) (hK q' hq').continuousAt (by fun_prop)
      exact ((h₁.sub h₂).eventually_ne hne).mono fun w hw h => absurd (sub_eq_zero.2 h) hw
  have h : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ S ×ˢ S, K p z.1 = K p z.2 → z.1 = z.2 :=
    (hS.prod hS).eventually_forall_of_forall_eventually key
  filter_upwards [h] with p hp a ha b hb hab
  exact hp (a, b) ⟨ha, hb⟩ hab

/-- **Openness of injective immersions of a compact set.**  If the member `K p₀` of a family that
is continuously differentiable near `{p₀} × S` is injective on the compact set `S`, with
injective derivative at every point of `S`, then so are the members `K p` for `p` near `p₀`. -/
theorem eventually_injOn_and_injective_fderiv [FiniteDimensional ℝ E] {K : P → E → F}
    {S : Set E} (hS : IsCompact S) {p₀ : P}
    (hK : ∀ q ∈ S, ContDiffAt ℝ 1 (uncurry K) (p₀, q)) (hinj : InjOn (K p₀) S)
    (hd : ∀ q ∈ S, Injective (fderiv ℝ (K p₀) q)) :
    ∀ᶠ p in 𝓝 p₀, InjOn (K p) S ∧ ∀ q ∈ S, Injective (fderiv ℝ (K p) q) :=
  (eventually_injOn hS hK hinj hd).and (eventually_injective_fderiv hS hK hd)

/-- **Openness of injective immersions of a compact set**, with a ball of parameters: if the
member `K p₀` of a jointly continuously differentiable family is injective on the compact set
`S`, with injective derivative at every point of `S`, then so are the members `K p` for the
parameters `p` at distance less than some `ε > 0` from `p₀`. -/
theorem exists_forall_dist_lt [FiniteDimensional ℝ E] {K : P → E → F}
    (hK : ContDiff ℝ 1 (fun x : P × E => K x.1 x.2)) {S : Set E} (hS : IsCompact S) {p₀ : P}
    (hinj : InjOn (K p₀) S) (hd : ∀ q ∈ S, Injective (fderiv ℝ (K p₀) q)) :
    ∃ ε > 0, ∀ p, dist p p₀ < ε → InjOn (K p) S ∧ ∀ q ∈ S, Injective (fderiv ℝ (K p) q) :=
  Metric.eventually_nhds_iff.1 (eventually_injOn_and_injective_fderiv hS
    (fun _ _ => hK.contDiffAt) hinj hd)

/-- Openness of injective immersions of a compact set, uniformly near a compact set of
parameters: if every member `K p` with `p` in the compact set `Q` of a jointly continuously
differentiable family is injective on the compact set `S`, with injective derivative at every
point of `S`, then so are the members `K p` for the parameters `p` in the open `ε`-thickening
of `Q`, for some `ε > 0`. -/
theorem exists_forall_mem_thickening [FiniteDimensional ℝ E] {K : P → E → F}
    (hK : ContDiff ℝ 1 (fun x : P × E => K x.1 x.2)) {S : Set E} (hS : IsCompact S) {Q : Set P}
    (hQ : IsCompact Q) (hinj : ∀ p ∈ Q, InjOn (K p) S)
    (hd : ∀ p ∈ Q, ∀ q ∈ S, Injective (fderiv ℝ (K p) q)) :
    ∃ ε > 0, ∀ p ∈ Metric.thickening ε Q,
      InjOn (K p) S ∧ ∀ q ∈ S, Injective (fderiv ℝ (K p) q) := by
  have hQG : Q ⊆ interior {p | InjOn (K p) S ∧ ∀ q ∈ S, Injective (fderiv ℝ (K p) q)} :=
    fun p hp => mem_interior_iff_mem_nhds.2 (eventually_injOn_and_injective_fderiv hS
      (fun _ _ => hK.contDiffAt) (hinj p hp) (hd p hp))
  obtain ⟨ε, hε, hsub⟩ := hQ.exists_thickening_subset_open isOpen_interior hQG
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hp' : p ∈ {p | InjOn (K p) S ∧ ∀ q ∈ S, Injective (fderiv ℝ (K p) q)} :=
    interior_subset (hsub hp)
  exact hp'

section Disjoint

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The images of a compact set under the members of a jointly continuous family stay disjoint
from a closed set. -/
theorem eventually_disjoint_image {K : X → Y → Z} {S : Set Y} (hS : IsCompact S) {T : Set Z}
    (hT : IsClosed T) {x₀ : X} (hK : ∀ y ∈ S, ContinuousAt (uncurry K) (x₀, y))
    (h : Disjoint (K x₀ '' S) T) : ∀ᶠ x in 𝓝 x₀, Disjoint (K x '' S) T := by
  have h₁ : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ S, K x y ∈ Tᶜ :=
    hS.eventually_forall_of_forall_eventually fun y hy =>
      (hK y hy).eventually (hT.isOpen_compl.mem_nhds
        (disjoint_left.1 h (mem_image_of_mem (K x₀) hy)))
  filter_upwards [h₁] with x hx
  exact disjoint_left.2 fun z ⟨y, hy, hyz⟩ hz => hx y hy (hyz ▸ hz)

/-- The images of two compact sets under the members of two jointly continuous families stay
disjoint. -/
theorem eventually_disjoint_image_image [T2Space Z] {W : Type*} [TopologicalSpace W]
    {K : X → Y → Z} {L : X → W → Z} {S : Set Y} (hS : IsCompact S) {T : Set W}
    (hT : IsCompact T) {x₀ : X} (hK : ∀ y ∈ S, ContinuousAt (uncurry K) (x₀, y))
    (hL : ∀ w ∈ T, ContinuousAt (uncurry L) (x₀, w)) (h : Disjoint (K x₀ '' S) (L x₀ '' T)) :
    ∀ᶠ x in 𝓝 x₀, Disjoint (K x '' S) (L x '' T) := by
  have h₁ : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ S ×ˢ T, K x z.1 ≠ L x z.2 := by
    refine (hS.prod hT).eventually_forall_of_forall_eventually ?_
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    have hne : K x₀ y ≠ L x₀ w := fun heq =>
      disjoint_left.1 h (mem_image_of_mem (K x₀) hy) (heq ▸ mem_image_of_mem (L x₀) hw)
    have h₂ : ContinuousAt (fun z : X × Y × W => K z.1 z.2.1) (x₀, y, w) :=
      ContinuousAt.comp (g := uncurry K) (f := fun z : X × Y × W => (z.1, z.2.1))
        (x := (x₀, y, w)) (hK y hy) (by fun_prop)
    have h₃ : ContinuousAt (fun z : X × Y × W => L z.1 z.2.2) (x₀, y, w) :=
      ContinuousAt.comp (g := uncurry L) (f := fun z : X × Y × W => (z.1, z.2.2))
        (x := (x₀, y, w)) (hL w hw) (by fun_prop)
    exact (h₂.prodMk h₃).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  filter_upwards [h₁] with x hx
  exact disjoint_left.2 fun z ⟨y, hy, hyz⟩ ⟨w, hw, hwz⟩ => hx (y, w) ⟨hy, hw⟩ (hyz.trans hwz.symm)

end Disjoint

end ImmersionOpen
