/-
Extending an attaching map to a diffeomorphism of closed one-dimensional manifolds.
-/
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.CircleExp

/-!
# Extending an attaching map to a diffeomorphism

Let `M` and `M₀` be closed oriented manifolds of dimension one, identified by an
orientation-preserving diffeomorphism `ψ₀`.  A map `θ` into `M₀`, defined on an open subset
`A₁ ∪ A₂` of `M` with `A₁` and `A₂` connected, which is smooth, injective and
orientation-preserving there and which sends every point `y` into the component of `ψ₀ y`,
agrees on any compact subset of `A₁ ∪ A₂` with an orientation-preserving diffeomorphism from
`M` onto `M₀`.  This is the statement used to extend the attaching map of a handle, which is
given on the two feet only, to the whole boundary.

The proof has three parts.

* On the real line: a function which is smooth with positive derivative on one or two intervals
  inside a period, with values in the right cyclic order, agrees there with a smooth function
  with positive derivative on the line which commutes with the translation by the period.
* On the circle: the domain `A₁ ∪ A₂` is lifted through `t ↦ exp (i t)` to one or two intervals
  inside a period, the map `θ` is lifted through a branch of the argument, the lift is extended
  on the line and the extension descends to a diffeomorphism of the circle.
* In general: `M` is a disjoint union of circles, and each of `A₁`, `A₂` lies in one of them.

## Main results

* `MorseModel.exists_equivariant_extension_of_ordConnected`: the extension on the real line.
* `Circle.exists_diffeomorph_of_lift`: the descent of a diffeomorphism of the line commuting
  with the translation by `2π` to an orientation-preserving diffeomorphism of the circle.
* `Circle.exists_diffeomorph_eqOn`: the extension on the circle.
* `BordismB.ClosedOrientedManifold.IsAttachingDatum`: the hypotheses, for a self-map of `M`.
* `BordismB.ClosedOrientedManifold.exists_diffeomorph_eqOn`: the extension in general.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter

noncomputable section

namespace MorseModel

/-! ### Equivariant extension on the real line -/

/-- Being smooth with positive derivative near a point depends only on the germ. -/
theorem eventually_contDiffAt_deriv_pos_congr {G g : ℝ → ℝ} {x : ℝ} (h : G =ᶠ[𝓝 x] g)
    (hg : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ g u ∧ 0 < deriv g u) :
    ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ G u ∧ 0 < deriv G u := by
  filter_upwards [h.eventuallyEq_nhds, hg] with u hu hgu
  exact ⟨hgu.1.congr_of_eventuallyEq hu, by rw [hu.deriv_eq]; exact hgu.2⟩

/-- Translating the variable and the value keeps a function smooth with positive derivative. -/
theorem contDiffAt_deriv_pos_shift {F : ℝ → ℝ} {x c d : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x - c) ∧ 0 < deriv F (x - c)) :
    ContDiffAt ℝ ∞ (fun y => F (y - c) + d) x ∧ 0 < deriv (fun y => F (y - c) + d) x := by
  refine ⟨?_, ?_⟩
  · exact (ContDiffAt.comp x hF.1 (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  · rw [deriv_add_const, deriv_comp_sub_const]
    exact hF.2

/-- A function on a period interval `[a, a + T]`, smooth with positive derivative there, which
commutes with the translation by `T` near `a`, extends from the interval to a smooth function
with positive derivative on the line which commutes with the translation by `T`. -/
theorem exists_equivariant_of_eventually {F : ℝ → ℝ} {a T : ℝ} (hT : 0 < T)
    (hF : ∀ x ∈ Icc a (a + T), ContDiffAt ℝ ∞ F x ∧ 0 < deriv F x)
    (hper : ∀ᶠ x in 𝓝 a, F (x + T) = F x + T) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ x, 0 < deriv D x) ∧ (∀ x, D (x + T) = D x + T) ∧
      ∀ x ∈ Icc a (a + T), D x = F x := by
  let fl : ℝ → ℤ := fun x => ⌊(x - a) / T⌋
  let D : ℝ → ℝ := fun x => F (x - fl x * T) + fl x * T
  have hfl_le : ∀ x, a + fl x * T ≤ x := fun x => by
    have := Int.floor_le ((x - a) / T)
    rw [le_div_iff₀ hT] at this
    linarith
  have hfl_lt : ∀ x, x < a + (fl x + 1) * T := fun x => by
    have := Int.lt_floor_add_one ((x - a) / T)
    rw [div_lt_iff₀ hT] at this
    linarith
  have hfl_eq : ∀ (x : ℝ) (k : ℤ), a + k * T ≤ x → x < a + (k + 1) * T → fl x = k := by
    intro x k h1 h2
    show ⌊(x - a) / T⌋ = k
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hT]
      linarith
    · rw [div_lt_iff₀ hT]
      linarith
  have hloc : ∀ x, D =ᶠ[𝓝 x] fun y => F (y - fl x * T) + fl x * T := by
    intro x
    have hcont : Tendsto (fun y : ℝ => y - fl x * T) (𝓝 x) (𝓝 (x - fl x * T)) :=
      (continuous_id.sub continuous_const).tendsto x
    rcases (hfl_le x).lt_or_eq with h | h
    · filter_upwards [Ioo_mem_nhds h (hfl_lt x)] with y hy
      show F (y - fl y * T) + fl y * T = _
      rw [hfl_eq y (fl x) hy.1.le hy.2]
    · have hxa : x - fl x * T = a := by linarith
      rw [hxa] at hcont
      have hI : Ioo (a + (fl x - 1) * T) (a + (fl x + 1) * T) ∈ 𝓝 x :=
        Ioo_mem_nhds (by nlinarith) (hfl_lt x)
      filter_upwards [hI, hcont.eventually hper] with y hy hyper
      show F (y - fl y * T) + fl y * T = _
      rcases le_or_gt x y with hxy | hxy
      · rw [hfl_eq y (fl x) (by linarith) hy.2]
      · have e : fl y = fl x - 1 :=
          hfl_eq y (fl x - 1) (by push_cast; linarith [hy.1]) (by push_cast; linarith)
        rw [e]
        push_cast
        have e2 : y - (fl x - 1) * T = y - fl x * T + T := by ring
        rw [e2, hyper]
        ring
  have hgood : ∀ x, ContDiffAt ℝ ∞ D x ∧ 0 < deriv D x := by
    intro x
    have hx : x - fl x * T ∈ Icc a (a + T) :=
      ⟨by linarith [hfl_le x], by linarith [hfl_lt x]⟩
    have h2 := contDiffAt_deriv_pos_shift (d := fl x * T) (hF _ hx)
    exact ⟨h2.1.congr_of_eventuallyEq (hloc x), by rw [(hloc x).deriv_eq]; exact h2.2⟩
  refine ⟨D, contDiff_iff_contDiffAt.2 fun x => (hgood x).1, fun x => (hgood x).2, ?_, ?_⟩
  · intro x
    have e : fl (x + T) = fl x + 1 :=
      hfl_eq (x + T) (fl x + 1) (by push_cast; linarith [hfl_le x])
        (by push_cast; linarith [hfl_lt x])
    show F (x + T - fl (x + T) * T) + fl (x + T) * T = F (x - fl x * T) + fl x * T + T
    rw [e]
    push_cast
    have e2 : x + T - (fl x + 1) * T = x - fl x * T := by ring
    rw [e2]
    ring
  · intro x hx
    rcases hx.2.lt_or_eq with h | h
    · have e : fl x = 0 := hfl_eq x 0 (by simpa using hx.1) (by simpa using h)
      show F (x - fl x * T) + fl x * T = F x
      rw [e]
      simp
    · have e : fl x = 1 := hfl_eq x 1 (by simp [h]) (by push_cast; linarith)
      show F (x - fl x * T) + fl x * T = F x
      rw [e, h]
      push_cast
      have := hper.self_of_nhds
      rw [this]
      ring_nf

/-- Equivariant extension from one arc: a function which is smooth with positive derivative
near an interval `[a, b]` shorter than `T`, whose values on it span less than `T`, agrees on
the interval with a smooth function with positive derivative on the line which commutes with
the translation by `T`. -/
theorem exists_equivariant_extension_one {T a b : ℝ} (hab : a ≤ b) (hb : b < a + T)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc a b, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u ∧ 0 < deriv f u)
    (hv : f b < f a + T) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ x, 0 < deriv D x) ∧ (∀ x, D (x + T) = D x + T) ∧
      ∀ x ∈ Icc a b, D x = f x := by
  have hT : 0 < T := by linarith
  have hga : ∀ᶠ u in 𝓝 (a + T), ContDiffAt ℝ ∞ (fun y => f (y - T) + T) u ∧
      0 < deriv (fun y => f (y - T) + T) u := by
    have hcont : Tendsto (fun y : ℝ => y - T) (𝓝 (a + T)) (𝓝 a) := by
      have h : Tendsto (fun y : ℝ => y - T) (𝓝 (a + T)) (𝓝 (a + T - T)) :=
        (continuous_id.sub continuous_const).tendsto (a + T)
      rwa [add_sub_cancel_right] at h
    filter_upwards [hcont.eventually (hf a ⟨le_rfl, hab⟩)] with u hu
    exact contDiffAt_deriv_pos_shift hu
  obtain ⟨κ, hκ, hκd, hκb, hκa⟩ := exists_contDiff_deriv_pos_eventuallyEq hb
    (hf b ⟨hab, le_rfl⟩) hga (by simpa using hv)
  let F : ℝ → ℝ := fun x => if x ≤ b then f x else κ x
  have hFf : ∀ x ≤ b, F =ᶠ[𝓝 x] f := by
    intro x hx
    rcases hx.lt_or_eq with h | rfl
    · filter_upwards [Iio_mem_nhds h] with y hy
      exact if_pos (le_of_lt hy)
    · filter_upwards [hκb] with y hy
      show (if y ≤ x then f y else κ y) = f y
      split_ifs
      · rfl
      · exact hy
  have hFκ : ∀ x, b < x → F =ᶠ[𝓝 x] κ := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (not_le.2 hy)
  have hF : ∀ x ∈ Icc a (a + T), ContDiffAt ℝ ∞ F x ∧ 0 < deriv F x := by
    intro x hx
    rcases le_or_gt x b with h | h
    · exact (eventually_contDiffAt_deriv_pos_congr (hFf x h) (hf x ⟨hx.1, h⟩)).self_of_nhds
    · exact ⟨hκ.contDiffAt.congr_of_eventuallyEq (hFκ x h), by
        rw [(hFκ x h).deriv_eq]
        exact hκd x⟩
  have hper : ∀ᶠ x in 𝓝 a, F (x + T) = F x + T := by
    have hcont : Tendsto (fun y : ℝ => y + T) (𝓝 a) (𝓝 (a + T)) :=
      (continuous_id.add continuous_const).tendsto a
    filter_upwards [hFf a hab, hcont.eventually hκa, hcont.eventually (hFκ (a + T) hb)]
      with x h1 h2 h3
    rw [h1, h3, h2]
    simp
  obtain ⟨D, hD, hDd, hDT, hDF⟩ := exists_equivariant_of_eventually hT hF hper
  refine ⟨D, hD, hDd, hDT, fun x hx => ?_⟩
  rw [hDF x ⟨hx.1, by linarith [hx.2]⟩]
  exact if_pos hx.2

/-- Equivariant extension from two arcs: two functions which are smooth with positive
derivative near two intervals `[a₁, b₁]` and `[a₂, b₂]` inside one period, in this order, whose
values are in the same cyclic order, agree on the intervals with one smooth function with
positive derivative on the line which commutes with the translation by `T`. -/
theorem exists_equivariant_extension_two {T a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₁₂ : b₁ < a₂)
    (h₂ : a₂ ≤ b₂) (h₂₁ : b₂ < a₁ + T) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x ∈ Icc a₁ b₁, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f₁ u ∧ 0 < deriv f₁ u)
    (hf₂ : ∀ x ∈ Icc a₂ b₂, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f₂ u ∧ 0 < deriv f₂ u)
    (hv : f₁ b₁ < f₂ a₂) (hv' : f₂ b₂ < f₁ a₁ + T) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ x, 0 < deriv D x) ∧ (∀ x, D (x + T) = D x + T) ∧
      (∀ x ∈ Icc a₁ b₁, D x = f₁ x) ∧ ∀ x ∈ Icc a₂ b₂, D x = f₂ x := by
  obtain ⟨κ, hκ, hκd, hκ₁, hκ₂⟩ := exists_contDiff_deriv_pos_eventuallyEq h₁₂
    (hf₁ b₁ ⟨h₁, le_rfl⟩) (hf₂ a₂ ⟨le_rfl, h₂⟩) hv
  have hκg : ∀ x, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ κ u ∧ 0 < deriv κ u := fun x =>
    Eventually.of_forall fun u => ⟨hκ.contDiffAt, hκd u⟩
  let f : ℝ → ℝ := fun x => if x ≤ b₁ then f₁ x else if x < a₂ then κ x else f₂ x
  have hff₁ : ∀ x ≤ b₁, f =ᶠ[𝓝 x] f₁ := by
    intro x hx
    rcases hx.lt_or_eq with h | rfl
    · filter_upwards [Iio_mem_nhds h] with y hy
      exact if_pos (le_of_lt hy)
    · filter_upwards [hκ₁, Iio_mem_nhds h₁₂] with y hy hy2
      show (if y ≤ x then f₁ y else if y < a₂ then κ y else f₂ y) = f₁ y
      rw [if_pos (show y < a₂ from hy2)]
      split_ifs
      · rfl
      · exact hy
  have hff₂ : ∀ x, a₂ ≤ x → f =ᶠ[𝓝 x] f₂ := by
    intro x hx
    rcases hx.lt_or_eq with h | rfl
    · filter_upwards [Ioi_mem_nhds h] with y hy
      have hy' : a₂ < y := hy
      show (if y ≤ b₁ then f₁ y else if y < a₂ then κ y else f₂ y) = f₂ y
      rw [if_neg (by linarith), if_neg (by linarith)]
    · filter_upwards [hκ₂, Ioi_mem_nhds h₁₂] with y hy hy2
      have hy' : b₁ < y := hy2
      show (if y ≤ b₁ then f₁ y else if y < a₂ then κ y else f₂ y) = f₂ y
      rw [if_neg (not_le.2 hy')]
      split_ifs
      · exact hy
      · rfl
  have hfκ : ∀ x, b₁ < x → x < a₂ → f =ᶠ[𝓝 x] κ := by
    intro x hx hx'
    filter_upwards [Ioo_mem_nhds hx hx'] with y hy
    show (if y ≤ b₁ then f₁ y else if y < a₂ then κ y else f₂ y) = κ y
    rw [if_neg (not_le.2 hy.1), if_pos hy.2]
  have hf : ∀ x ∈ Icc a₁ b₂, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u ∧ 0 < deriv f u := by
    intro x hx
    rcases le_or_gt x b₁ with h | h
    · exact eventually_contDiffAt_deriv_pos_congr (hff₁ x h) (hf₁ x ⟨hx.1, h⟩)
    · rcases lt_or_ge x a₂ with h' | h'
      · exact eventually_contDiffAt_deriv_pos_congr (hfκ x h h') (hκg x)
      · exact eventually_contDiffAt_deriv_pos_congr (hff₂ x h') (hf₂ x ⟨h', hx.2⟩)
  have hfa : f a₁ = f₁ a₁ := if_pos h₁
  have hfb : f b₂ = f₂ b₂ := by
    show (if b₂ ≤ b₁ then f₁ b₂ else if b₂ < a₂ then κ b₂ else f₂ b₂) = f₂ b₂
    rw [if_neg (by linarith), if_neg (by linarith)]
  obtain ⟨D, hD, hDd, hDT, hDf⟩ := exists_equivariant_extension_one (T := T) (by linarith) h₂₁
    hf (by rw [hfa, hfb]; exact hv')
  refine ⟨D, hD, hDd, hDT, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hDf x ⟨hx.1, by linarith [hx.2]⟩]
    exact if_pos hx.2
  · rw [hDf x ⟨by linarith [hx.1], hx.2⟩]
    show (if x ≤ b₁ then f₁ x else if x < a₂ then κ x else f₂ x) = f₂ x
    rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1])]

/-- Pigeonhole for two order-connected sets: of three points `a ≤ b < c` of their union, two
lie in the same set; if a point between `b` and `c` is missing from the union, these are `a`
and `b`, and the whole interval `[a, b]` lies in the union. -/
theorem Icc_subset_union_of_lt_of_lt {U₁ U₂ : Set ℝ} (h₁ : U₁.OrdConnected)
    (h₂ : U₂.OrdConnected) {a b c g : ℝ} (ha : a ∈ U₁ ∪ U₂) (hb : b ∈ U₁ ∪ U₂)
    (hc : c ∈ U₁ ∪ U₂) (hab : a ≤ b) (hbg : b < g) (hgc : g < c) (hg : g ∉ U₁ ∪ U₂) :
    Icc a b ⊆ U₁ ∪ U₂ := by
  have hbc : g ∈ Icc b c := ⟨hbg.le, hgc.le⟩
  have hac : g ∈ Icc a c := ⟨by linarith, hgc.le⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact (h₁.out ha hb).trans subset_union_left
  · exact (h₁.out ha hb).trans subset_union_left
  · exact absurd (Or.inl (h₁.out ha hc hac)) hg
  · exact absurd (Or.inr (h₂.out hb hc hbc)) hg
  · exact absurd (Or.inl (h₁.out hb hc hbc)) hg
  · exact absurd (Or.inr (h₂.out ha hc hac)) hg
  · exact (h₂.out ha hb).trans subset_union_right
  · exact (h₂.out ha hb).trans subset_union_right

/-- Pigeonhole for two order-connected sets, on the other side: for three points `a < b ≤ c` of
their union such that a point between `a` and `b` is missing from the union, the whole interval
`[b, c]` lies in the union. -/
theorem Icc_subset_union_of_lt_of_lt' {U₁ U₂ : Set ℝ} (h₁ : U₁.OrdConnected)
    (h₂ : U₂.OrdConnected) {a b c g : ℝ} (ha : a ∈ U₁ ∪ U₂) (hb : b ∈ U₁ ∪ U₂)
    (hc : c ∈ U₁ ∪ U₂) (hag : a < g) (hgb : g < b) (hbc : b ≤ c) (hg : g ∉ U₁ ∪ U₂) :
    Icc b c ⊆ U₁ ∪ U₂ := by
  have hab : g ∈ Icc a b := ⟨hag.le, hgb.le⟩
  have hac : g ∈ Icc a c := ⟨hag.le, by linarith⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact (h₁.out hb hc).trans subset_union_left
  · exact absurd (Or.inl (h₁.out ha hb hab)) hg
  · exact absurd (Or.inl (h₁.out ha hc hac)) hg
  · exact (h₂.out hb hc).trans subset_union_right
  · exact (h₁.out hb hc).trans subset_union_left
  · exact absurd (Or.inr (h₂.out ha hc hac)) hg
  · exact absurd (Or.inr (h₂.out ha hb hab)) hg
  · exact (h₂.out hb hc).trans subset_union_right

/-- Equivariant extension from a compact subset of one or two intervals: let `f` be smooth with
positive derivative and injective on an open set `U₁ ∪ U₂`, the union of two order-connected
sets, such that both the set and the values of `f` on it span less than `T`.  Then, on any
compact subset of `U₁ ∪ U₂`, `f` agrees up to multiples of `T` with a smooth function with
positive derivative on the line which commutes with the translation by `T`. -/
theorem exists_equivariant_extension_of_ordConnected {T : ℝ} {U₁ U₂ K : Set ℝ}
    (hU : IsOpen (U₁ ∪ U₂)) (h₁ : U₁.OrdConnected) (h₂ : U₂.OrdConnected)
    (hUT : ∀ x ∈ U₁ ∪ U₂, ∀ y ∈ U₁ ∪ U₂, y < x + T) {f : ℝ → ℝ}
    (hf : ∀ x ∈ U₁ ∪ U₂, ContDiffAt ℝ ∞ f x ∧ 0 < deriv f x) (hinj : Set.InjOn f (U₁ ∪ U₂))
    (hfT : ∀ x ∈ U₁ ∪ U₂, ∀ y ∈ U₁ ∪ U₂, f y < f x + T) (hK : IsCompact K)
    (hKU : K ⊆ U₁ ∪ U₂) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ (∀ x, 0 < deriv D x) ∧ (∀ x, D (x + T) = D x + T) ∧
      ∀ x ∈ K, ∃ k : ℤ, D x = f x + k * T := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, contDiff_id, fun x => by simp, fun x => rfl, fun x hx => absurd hx (by simp)⟩
  have hgerm : ∀ x ∈ U₁ ∪ U₂, ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u ∧ 0 < deriv f u :=
    fun x hx => by
      filter_upwards [hU.mem_nhds hx] with u hu using hf u hu
  obtain ⟨m, hmK, hm⟩ := hK.exists_isLeast hne
  obtain ⟨M, hMK, hM⟩ := hK.exists_isGreatest hne
  have hmM : m ≤ M := hm hMK
  have hmU := hKU hmK
  have hMU := hKU hMK
  by_cases hsub : Icc m M ⊆ U₁ ∪ U₂
  · obtain ⟨D, hD, hDd, hDT, hDf⟩ := exists_equivariant_extension_one (T := T) hmM
      (hUT m hmU M hMU) (fun x hx => hgerm x (hsub hx)) (hfT m hmU M hMU)
    exact ⟨D, hD, hDd, hDT, fun x hx => ⟨0, by rw [hDf x ⟨hm hx, hM hx⟩]; simp⟩⟩
  obtain ⟨g, hg, hgU⟩ := not_subset.1 hsub
  obtain ⟨ML, hMLK, hML⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest ⟨m, hmK, hg.1⟩
  obtain ⟨mR, hmRK, hmR⟩ := (hK.inter_right isClosed_Ici).exists_isLeast ⟨M, hMK, hg.2⟩
  have hMLU := hKU hMLK.1
  have hmRU := hKU hmRK.1
  have hMLg : ML < g := lt_of_le_of_ne hMLK.2 fun h => hgU (h ▸ hMLU)
  have hgmR : g < mR := lt_of_le_of_ne hmRK.2 fun h => hgU (h ▸ hmRU)
  have hmML : m ≤ ML := hML ⟨hmK, hg.1⟩
  have hmRM : mR ≤ M := hmR ⟨hMK, hg.2⟩
  have hsubL : Icc m ML ⊆ U₁ ∪ U₂ :=
    Icc_subset_union_of_lt_of_lt h₁ h₂ hmU hMLU hMU hmML hMLg (lt_of_lt_of_le hgmR hmRM) hgU
  have hsubR : Icc mR M ⊆ U₁ ∪ U₂ :=
    Icc_subset_union_of_lt_of_lt' h₁ h₂ hmU hmRU hMU (lt_of_le_of_lt hmML hMLg) hgmR hmRM hgU
  have hcont : ∀ {a b : ℝ}, Icc a b ⊆ U₁ ∪ U₂ → ContinuousOn f (Icc a b) := fun h x hx =>
    (hf x (h hx)).1.continuousAt.continuousWithinAt
  have hmonoL : f m ≤ f ML :=
    (strictMonoOn_of_deriv_pos (convex_Icc m ML) (hcont hsubL) fun x hx =>
      (hf x (hsubL (interior_subset hx))).2).monotoneOn (left_mem_Icc.2 hmML)
        (right_mem_Icc.2 hmML) hmML
  have hmonoR : f mR ≤ f M :=
    (strictMonoOn_of_deriv_pos (convex_Icc mR M) (hcont hsubR) fun x hx =>
      (hf x (hsubR (interior_subset hx))).2).monotoneOn (left_mem_Icc.2 hmRM)
        (right_mem_Icc.2 hmRM) hmRM
  have hne' : f ML ≠ f mR := fun h => (ne_of_lt (hMLg.trans hgmR)) (hinj hMLU hmRU h)
  have hKcases : ∀ x ∈ K, x ∈ Icc m ML ∨ x ∈ Icc mR M := fun x hx => by
    rcases le_total x g with h | h
    · exact Or.inl ⟨hm hx, hML ⟨hx, h⟩⟩
    · exact Or.inr ⟨hmR ⟨hx, h⟩, hM hx⟩
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · obtain ⟨D, hD, hDd, hDT, hD₁, hD₂⟩ := exists_equivariant_extension_two (T := T) hmML
      (hMLg.trans hgmR) hmRM (hUT m hmU M hMU) (fun x hx => hgerm x (hsubL hx))
      (fun x hx => hgerm x (hsubR hx)) hlt (hfT m hmU M hMU)
    refine ⟨D, hD, hDd, hDT, fun x hx => ⟨0, ?_⟩⟩
    rcases hKcases x hx with h | h
    · rw [hD₁ x h]
      simp
    · rw [hD₂ x h]
      simp
  · have hMm : f M < f m := by
      by_contra hcon
      have hcon' : f m ≤ f M := not_lt.1 hcon
      have hv₁ : max (f m) (f mR) ∈ Icc (f m) (f ML) := ⟨le_max_left _ _, max_le hmonoL hgt.le⟩
      have hv₂ : max (f m) (f mR) ∈ Icc (f mR) (f M) := ⟨le_max_right _ _, max_le hcon' hmonoR⟩
      obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc hmML (hcont hsubL) hv₁
      obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hmRM (hcont hsubR) hv₂
      have hxy : x = y := hinj (hsubL hx) (hsubR hy) (hxv.trans hyv.symm)
      linarith [hx.2, hy.1]
    obtain ⟨D, hD, hDd, hDT, hD₁, hD₂⟩ := exists_equivariant_extension_two (T := T)
      (f₂ := fun x => f x + T) hmML (hMLg.trans hgmR) hmRM (hUT m hmU M hMU)
      (fun x hx => hgerm x (hsubL hx))
      (fun x hx => by
        filter_upwards [hgerm x (hsubR hx)] with u hu
        exact ⟨hu.1.add contDiffAt_const, by rw [deriv_add_const]; exact hu.2⟩)
      (hfT mR hmRU ML hMLU) (by linarith)
    refine ⟨D, hD, hDd, hDT, fun x hx => ?_⟩
    rcases hKcases x hx with h | h
    · exact ⟨0, by rw [hD₁ x h]; simp⟩
    · exact ⟨1, by rw [hD₂ x h]; simp⟩

end MorseModel

namespace Circle

/-! ### Extension on the circle -/

/-- A self-map of the real line which commutes with the translation by `2π` commutes with the
translations by the multiples of `2π`. -/
theorem add_int_mul_of_add_two_pi {D : ℝ → ℝ} (hper : ∀ x, D (x + 2 * Real.pi) = D x + 2 * Real.pi)
    (t : ℝ) (k : ℤ) : D (t + k * (2 * Real.pi)) = D t + k * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := hper (t + n * (2 * Real.pi))
    push_cast at ih ⊢
    rw [show t + (n + 1) * (2 * Real.pi) = t + n * (2 * Real.pi) + 2 * Real.pi by ring, h, ih]
    ring
  | pred n ih =>
    have h := hper (t + (-(n : ℝ) - 1) * (2 * Real.pi))
    push_cast at ih ⊢
    rw [show t + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + -(n : ℝ) * (2 * Real.pi)
      by ring, ih] at h
    linarith

/-- **Descent of an equivariant diffeomorphism of the line.**  A smooth map `D` of the real line
with positive derivative and `D (x + 2π) = D x + 2π` covers, through `t ↦ exp (i t)`, an
orientation-preserving diffeomorphism of the circle. -/
theorem exists_diffeomorph_of_lift {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D)
    (hpos : ∀ x, 0 < deriv D x) (hper : ∀ x, D (x + 2 * Real.pi) = D x + 2 * Real.pi) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧
        ∀ x, φ (Circle.exp x) = Circle.exp (D x) := by
  have hperZ := add_int_mul_of_add_two_pi hper
  have hmono : StrictMono D := strictMono_of_deriv_pos hpos
  set γ : ℝ → Circle := fun t => Circle.exp (D t) with hγ
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := contMDiff_circleExp.comp hD.contMDiff
  have hγper : Periodic γ (2 * Real.pi) := by
    intro t
    simp only [hγ]
    rw [hper, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hγinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    refine ⟨k, ?_⟩
    have h1 : D s = D (t + k * (2 * Real.pi)) := by
      rw [hperZ]
      linarith
    have h2 := hmono.injective h1
    linarith
  set d : Circle → Circle := Manifold.circleDescent γ with hd
  have hdsm : ContMDiff (𝓡 1) (𝓡 1) ∞ d := Manifold.contMDiff_circleDescent hγsm hγper
  have hdexp : ∀ t, d (Circle.exp t) = Circle.exp (D t) := Manifold.circleDescent_exp hγper
  have hdinj : Injective d := Manifold.injective_circleDescent hγinj
  have hdsurj : Surjective d := by
    intro z
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.surjective_of_add_int_mul hD.continuous hperZ u
    exact ⟨Circle.exp t, hdexp t⟩
  have hdpres : Surface.circleOrientation.Preserves Surface.circleOrientation d := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact Surface.preservesAt_circleOrientation_of_lift_pos hdexp (hpos t)
      ((hdsm _).mdifferentiableAt (by simp))
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hdsm
    ⟨hdinj, hdsurj⟩ fun z => (hdpres z).bijective_mfderiv
  refine ⟨Φ, ?_, fun x => ?_⟩
  · rw [hΦ]
    exact hdpres
  · rw [hΦ]
    exact hdexp x

/-- Let `θ` be a self-map of the circle with `θ (exp (i t)) = exp (i g(t))` for all `t`, where
`g` is differentiable at `s`.  If `θ` preserves the orientation of the circle at `exp (i s)`,
then `g'(s) > 0`. -/
theorem deriv_pos_of_preservesAt_of_lift {θ : Circle → Circle} {g : ℝ → ℝ} {s : ℝ}
    (hθg : ∀ t, θ (Circle.exp t) = Circle.exp (g t)) (hg : DifferentiableAt ℝ g s)
    (hθ : MDifferentiableAt (𝓡 1) (𝓡 1) θ (Circle.exp s))
    (hpres : Surface.circleOrientation.PreservesAt Surface.circleOrientation θ (Circle.exp s)) :
    0 < deriv g s := by
  rcases lt_trichotomy (deriv g s) 0 with hlt | heq | hgt
  · exact absurd (Surface.preservesAt_neg_circleOrientation_of_lift_neg hθg hlt hθ) hpres.not_neg
  · exfalso
    have h1 := hpres.comp (Surface.preserves_circleExp s) hθ
      (Manifold.mdifferentiableAt_circleExp s)
    have h2 := h1.congr_of_eventuallyEq (g := Circle.exp ∘ g) (Filter.Eventually.of_forall hθg)
    have h3 := h2.bijective_mfderiv.1
    have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) s =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s) :=
      mfderiv_comp s (Manifold.mdifferentiableAt_circleExp (g s)) hg.mdifferentiableAt
    have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s = 0 := by
      rw [mfderiv_eq_fderiv]
      ext
      exact heq
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ g) s = 0 := by
      rw [hc, hz]
      exact ContinuousLinearMap.comp_zero _
    have h6 : (1 : ℝ) = 0 := h3 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h4]; rfl)
    exact one_ne_zero h6
  · exact hgt

open Real in
/-- Away from the point `exp (i (c + π))` of the circle, the quotient `z / exp (i c)` is not a
negative real number. -/
theorem coe_mul_inv_mem_slitPlane {c : ℝ} {z : Circle} (hz : z ≠ Circle.exp (c + π)) :
    (z : ℂ) * (Circle.exp c : ℂ)⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hz ?_, mul_ne_zero z.coe_ne_zero (inv_ne_zero (Circle.exp c).coe_ne_zero)⟩
  have h1 := Manifold.circleExp_arg_mul_inv_add c z
  rw [h, add_comm] at h1
  exact h1.symm

open Real in
/-- The branch `z ↦ arg (z / exp (i c)) + c` of the argument takes its values in the open
interval `(c - π, c + π)` away from the point `exp (i (c + π))`. -/
theorem arg_mul_inv_add_mem_Ioo {c : ℝ} {z : Circle} (hz : z ≠ Circle.exp (c + π)) :
    Complex.arg ((z : ℂ) * (Circle.exp c : ℂ)⁻¹) + c ∈ Ioo (c - π) (c + π) := by
  have h := Complex.mem_slitPlane_iff_arg.1 (coe_mul_inv_mem_slitPlane hz)
  constructor
  · linarith [Complex.neg_pi_lt_arg ((z : ℂ) * (Circle.exp c : ℂ)⁻¹)]
  · have := lt_of_le_of_ne (Complex.arg_le_pi ((z : ℂ) * (Circle.exp c : ℂ)⁻¹)) h.1
    linarith

open Real in
/-- The branch `z ↦ arg (z / exp (i c)) + c` of the argument is smooth away from the point
`exp (i (c + π))`. -/
theorem contMDiffAt_arg_mul_inv_add {c : ℝ} {z : Circle} (hz : z ≠ Circle.exp (c + π)) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle => Complex.arg ((z : ℂ) * (Circle.exp c : ℂ)⁻¹) + c) z :=
  (Manifold.contMDiffOn_arg_mul_inv_add c).contMDiffAt
    ((Manifold.circleExpPartialDiffeomorph ∞ c).open_target.mem_nhds
      (coe_mul_inv_mem_slitPlane hz))

open Real in
/-- **Extension of an attaching map on the circle.**  Let `θ` be a map of the circle which is
smooth, injective and orientation-preserving on an open set `A₁ ∪ A₂`, the union of two
connected sets.  Then every compact subset `K` of `A₁ ∪ A₂` has an orientation-preserving
diffeomorphism of the circle which agrees with `θ` on `K`. -/
theorem exists_diffeomorph_eqOn {A₁ A₂ : Set Circle} (hA : IsOpen (A₁ ∪ A₂))
    (hc₁ : IsPreconnected A₁) (hc₂ : IsPreconnected A₂) {θ : Circle → Circle}
    (hθ : ContMDiffOn (𝓡 1) (𝓡 1) ∞ θ (A₁ ∪ A₂)) (hinj : InjOn θ (A₁ ∪ A₂))
    (hpres : ∀ y ∈ A₁ ∪ A₂,
      Surface.circleOrientation.PreservesAt Surface.circleOrientation θ y)
    {K : Set Circle} (hK : IsCompact K) (hKA : K ⊆ A₁ ∪ A₂) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧ ∀ y ∈ K, φ y = θ y := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨Diffeomorph.refl (𝓡 1) Circle ∞, Surface.circleOrientation.preserves_diffeomorph_refl,
      by simp [hK0]⟩
  by_cases huniv : A₁ ∪ A₂ = univ
  · -- the map is defined on the whole circle: it is a diffeomorphism
    have hsm : ContMDiff (𝓡 1) (𝓡 1) ∞ θ := by
      rw [← contMDiffOn_univ, ← huniv]
      exact hθ
    have hinj' : Injective θ := injOn_univ.1 (huniv ▸ hinj)
    have hpres' : Surface.circleOrientation.Preserves Surface.circleOrientation θ :=
      fun y => hpres y (huniv ▸ mem_univ y)
    have hbij : ∀ y, Bijective (mfderiv (𝓡 1) (𝓡 1) θ y) := fun y =>
      (hpres' y).bijective_mfderiv
    have hopen : IsOpenMap θ :=
      Manifold.isOpenMap_of_bijective_mfderiv (hsm.of_le (by simp)) hbij
    have hsurj : Surjective θ := by
      have hclopen : IsClopen (range θ) :=
        ⟨(isCompact_range hsm.continuous).isClosed, hopen.isOpen_range⟩
      exact range_eq_univ.1 (hclopen.eq_univ (range_nonempty θ))
    obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hsm
      ⟨hinj', hsurj⟩ hbij
    exact ⟨Φ, by rw [hΦ]; exact hpres', fun y _ => by rw [hΦ]⟩
  -- a point outside the domain, and the branch of the argument cut at this point
  obtain ⟨zs, hzs⟩ : ∃ z, z ∉ A₁ ∪ A₂ := by
    by_contra h
    exact huniv (eq_univ_of_forall fun z => by_contra fun hz => h ⟨z, hz⟩)
  set c : ℝ := Complex.arg (zs : ℂ) + π with hc
  have hcut : Circle.exp (c + π) = zs := by
    rw [hc, add_assoc, ← two_mul, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
  set sec : Circle → ℝ := fun z => Complex.arg ((z : ℂ) * (Circle.exp c : ℂ)⁻¹) + c with hsec
  have hsec_exp : ∀ z, Circle.exp (sec z) = z := Manifold.circleExp_arg_mul_inv_add c
  have hne : ∀ z ∈ A₁ ∪ A₂, z ≠ Circle.exp (c + π) := by
    rintro z hz rfl
    exact hzs (hcut ▸ hz)
  set I : Set ℝ := Ioo (c - π) (c + π) with hI
  have hsec_mem : ∀ z ∈ A₁ ∪ A₂, sec z ∈ I := fun z hz => arg_mul_inv_add_mem_Ioo (hne z hz)
  have hsec_left : ∀ t ∈ I, sec (Circle.exp t) = t := fun t ht =>
    Manifold.arg_circleExp_mul_inv_add ht
  have hsec_cont : ContinuousOn sec (A₁ ∪ A₂) := fun z hz =>
    (contMDiffAt_arg_mul_inv_add (hne z hz)).continuousAt.continuousWithinAt
  -- the lifts of the subsets of the domain
  have himg : ∀ S ⊆ A₁ ∪ A₂, sec '' S = I ∩ Circle.exp ⁻¹' S := by
    intro S hS
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hsec_mem z (hS hz), by rw [mem_preimage, hsec_exp]; exact hz⟩
    · rintro ⟨ht, hz⟩
      exact ⟨Circle.exp t, hz, hsec_left t ht⟩
  have hord : ∀ S ⊆ A₁ ∪ A₂, IsPreconnected S → (I ∩ Circle.exp ⁻¹' S).OrdConnected := by
    intro S hS hSc
    rw [← himg S hS]
    exact (hSc.image sec (hsec_cont.mono hS)).ordConnected
  set Kt : Set ℝ := I ∩ Circle.exp ⁻¹' K with hKt
  have hKtc : IsCompact Kt := by
    rw [hKt, ← himg K hKA]
    exact hK.image_of_continuousOn (hsec_cont.mono hKA)
  have hKtne : Kt.Nonempty := by
    obtain ⟨z, hz⟩ := hKne
    exact ⟨sec z, by rw [hKt, ← himg K hKA]; exact mem_image_of_mem sec hz⟩
  set Ut : Set ℝ := I ∩ Circle.exp ⁻¹' (A₁ ∪ A₂) with hUt
  have hUto : IsOpen Ut := isOpen_Ioo.inter (hA.preimage Circle.exp.continuous)
  have hKU : Kt ⊆ Ut := inter_subset_inter_right _ (preimage_mono hKA)
  -- a point of the lifted domain to the left of the lifted compact set
  have hm : sInf Kt ∈ Kt := hKtc.sInf_mem hKtne
  obtain ⟨m', hm'U, hm'm⟩ : ∃ m' ∈ Ut, m' < sInf Kt := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUto _ (hKU hm)
    refine ⟨sInf Kt - ε / 2, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hm'K : ∀ x ∈ Kt, m' < x := fun x hx => hm'm.trans_le (csInf_le hKtc.bddBelow hx)
  -- the branch of the argument on the target, cut at the image of this point
  set ws : Circle := θ (Circle.exp m') with hws
  set c' : ℝ := Complex.arg (ws : ℂ) + π with hc'
  have hcut' : Circle.exp (c' + π) = ws := by
    rw [hc', add_assoc, ← two_mul, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
  set f : ℝ → ℝ :=
    fun t => Complex.arg ((θ (Circle.exp t) : ℂ) * (Circle.exp c' : ℂ)⁻¹) + c' with hf
  have hf_exp : ∀ t, θ (Circle.exp t) = Circle.exp (f t) := fun t =>
    (Manifold.circleExp_arg_mul_inv_add c' _).symm
  set U₁ : Set ℝ := I ∩ Circle.exp ⁻¹' A₁ ∩ Ioi m' with hU₁
  set U₂ : Set ℝ := I ∩ Circle.exp ⁻¹' A₂ ∩ Ioi m' with hU₂
  have hU12 : U₁ ∪ U₂ = Ut ∩ Ioi m' := by
    rw [hU₁, hU₂, hUt, preimage_union, inter_union_distrib_left, union_inter_distrib_right]
  have hUne : ∀ x ∈ U₁ ∪ U₂, θ (Circle.exp x) ≠ Circle.exp (c' + π) := by
    intro x hx h
    rw [hU12] at hx
    rw [hcut'] at h
    have h1 : Circle.exp x = Circle.exp m' := hinj hx.1.2 hm'U.2 h
    have h2 : x = m' := by rw [← hsec_left x hx.1.1, ← hsec_left m' hm'U.1, h1]
    exact (ne_of_gt hx.2) h2
  have hfmem : ∀ x ∈ U₁ ∪ U₂, f x ∈ Ioo (c' - π) (c' + π) := fun x hx =>
    arg_mul_inv_add_mem_Ioo (hUne x hx)
  have hUo : IsOpen (U₁ ∪ U₂) := by
    rw [hU12]
    exact hUto.inter isOpen_Ioi
  have hUT : ∀ x ∈ U₁ ∪ U₂, ∀ y ∈ U₁ ∪ U₂, y < x + 2 * π := by
    intro x hx y hy
    rw [hU12] at hx hy
    have h1 := hx.1.1.1
    have h2 := hy.1.1.2
    linarith
  have hfd : ∀ x ∈ U₁ ∪ U₂, ContDiffAt ℝ ∞ f x ∧ 0 < deriv f x := by
    intro x hx
    have hxA : Circle.exp x ∈ A₁ ∪ A₂ := by
      rw [hU12] at hx
      exact hx.1.2
    have hθat : ContMDiffAt (𝓡 1) (𝓡 1) ∞ θ (Circle.exp x) := hθ.contMDiffAt (hA.mem_nhds hxA)
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f x :=
      (contMDiffAt_arg_mul_inv_add (hUne x hx)).comp x (hθat.comp x (contMDiff_circleExp x))
    have hcd : ContDiffAt ℝ ∞ f x := contMDiffAt_iff_contDiffAt.1 hsm
    exact ⟨hcd, deriv_pos_of_preservesAt_of_lift hf_exp (hcd.differentiableAt (by simp))
      (hθat.mdifferentiableAt (by simp)) (hpres _ hxA)⟩
  have hfinj : InjOn f (U₁ ∪ U₂) := by
    intro x hx y hy hxy
    have h1 : θ (Circle.exp x) = θ (Circle.exp y) := by rw [hf_exp, hf_exp, hxy]
    rw [hU12] at hx hy
    have h2 : Circle.exp x = Circle.exp y := hinj hx.1.2 hy.1.2 h1
    rw [← hsec_left x hx.1.1, ← hsec_left y hy.1.1, h2]
  have hfT : ∀ x ∈ U₁ ∪ U₂, ∀ y ∈ U₁ ∪ U₂, f y < f x + 2 * π := by
    intro x hx y hy
    have h1 := (hfmem x hx).1
    have h2 := (hfmem y hy).2
    linarith
  have hKU' : Kt ⊆ U₁ ∪ U₂ := by
    intro x hx
    rw [hU12]
    exact ⟨hKU hx, hm'K x hx⟩
  obtain ⟨D, hDs, hDpos, hDper, hDK⟩ := MorseModel.exists_equivariant_extension_of_ordConnected hUo
    ((hord A₁ subset_union_left hc₁).inter ordConnected_Ioi)
    ((hord A₂ subset_union_right hc₂).inter ordConnected_Ioi) hUT hfd hfinj hfT hKtc hKU'
  obtain ⟨φ, hφ, hφexp⟩ := exists_diffeomorph_of_lift hDs hDpos hDper
  refine ⟨φ, hφ, fun y hy => ?_⟩
  have hx : sec y ∈ Kt := by
    rw [hKt, ← himg K hKA]
    exact mem_image_of_mem sec hy
  obtain ⟨k, hk⟩ := hDK _ hx
  rw [← hsec_exp y, hφexp, hf_exp]
  exact Circle.exp_eq_exp.2 ⟨k, hk⟩

end Circle

namespace BordismB

/-! ### Extension on closed manifolds of dimension one -/

namespace ClosedOrientedManifold

/-- An attaching datum on a closed oriented manifold `M` of dimension one: a self-map `θ` of
`M` which is smooth, injective and orientation-preserving on an open set `A₁ ∪ A₂`, the union
of two connected sets, and which sends every point of that set into its own connected component
of `M`; together with a compact subset `K` of `A₁ ∪ A₂`. -/
structure IsAttachingDatum (M : ClosedOrientedManifold 1) (A₁ A₂ : Set M.carrier)
    (θ : M.carrier → M.carrier) (K : Set M.carrier) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen (A₁ ∪ A₂)
  /-- The first piece of the domain is connected. -/
  isPreconnected_left : IsPreconnected A₁
  /-- The second piece of the domain is connected. -/
  isPreconnected_right : IsPreconnected A₂
  /-- The map is smooth on the domain. -/
  contMDiffOn : ContMDiffOn (𝓡 1) (𝓡 1) ∞ θ (A₁ ∪ A₂)
  /-- The map is injective on the domain. -/
  injOn : InjOn θ (A₁ ∪ A₂)
  /-- The map preserves orientation at every point of the domain. -/
  preservesAt : ∀ y ∈ A₁ ∪ A₂, M.orientation.PreservesAt M.orientation θ y
  /-- The map sends every point of the domain into its own connected component. -/
  mem_connectedComponent : ∀ y ∈ A₁ ∪ A₂, θ y ∈ connectedComponent y
  /-- The set on which the map is to be kept is compact. -/
  isCompact : IsCompact K
  /-- The set on which the map is to be kept lies in the domain. -/
  subset : K ⊆ A₁ ∪ A₂

variable {M N : ClosedOrientedManifold 1}

/-- An attaching datum is transported along an orientation-preserving diffeomorphism. -/
theorem IsAttachingDatum.comp_diffeomorph {A₁ A₂ : Set N.carrier} {θ : N.carrier → N.carrier}
    {K : Set N.carrier} (h : N.IsAttachingDatum A₁ A₂ θ K)
    (χ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hχ : M.orientation.Preserves N.orientation χ) :
    M.IsAttachingDatum (χ ⁻¹' A₁) (χ ⁻¹' A₂) (χ.symm ∘ θ ∘ χ) (χ ⁻¹' K) where
  isOpen := h.isOpen.preimage χ.continuous
  isPreconnected_left := χ.toHomeomorph.isPreconnected_preimage.2 h.isPreconnected_left
  isPreconnected_right := χ.toHomeomorph.isPreconnected_preimage.2 h.isPreconnected_right
  contMDiffOn := χ.symm.contMDiff.comp_contMDiffOn
    (h.contMDiffOn.comp χ.contMDiff.contMDiffOn fun _ hx => hx)
  injOn := fun x hx y hy hxy => χ.injective (h.injOn hx hy (χ.symm.injective hxy))
  preservesAt := fun y hy => by
    have hθd : MDifferentiableAt (𝓡 1) (𝓡 1) θ (χ y) :=
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    have hχd : MDifferentiableAt (𝓡 1) (𝓡 1) χ y := χ.mdifferentiable (by simp) y
    have h2 : M.orientation.PreservesAt N.orientation (θ ∘ χ) y :=
      (h.preservesAt (χ y) hy).comp (hχ y) hθd hχd
    exact Manifold.Orientation.PreservesAt.comp (f := θ ∘ χ) (x := y)
      (hχ.diffeomorph_symm (θ (χ y))) h2 (χ.symm.mdifferentiable (by simp) _) (hθd.comp y hχd)
  mem_connectedComponent := fun y hy => by
    have h2 := χ.symm.continuous.image_connectedComponent_subset (χ y)
      (mem_image_of_mem _ (h.mem_connectedComponent (χ y) hy))
    rwa [χ.symm_apply_apply] at h2
  isCompact := χ.toHomeomorph.isCompact_preimage.2 h.isCompact
  subset := preimage_mono h.subset

/-- An attaching datum on a disjoint union restricts to the left summand: the restricted map
sends `x` to the point `z` with `θ (inl x) = inl z`. -/
theorem IsAttachingDatum.restrict_inl {A₁ A₂ : Set (M.carrier ⊕ N.carrier)}
    {θ : M.carrier ⊕ N.carrier → M.carrier ⊕ N.carrier} {K : Set (M.carrier ⊕ N.carrier)}
    (h : (M.sum N).IsAttachingDatum A₁ A₂ θ K) :
    M.IsAttachingDatum (Sum.inl ⁻¹' A₁) (Sum.inl ⁻¹' A₂)
        (fun x => Sum.elim id (fun _ => x) (θ (Sum.inl x))) (Sum.inl ⁻¹' K) ∧
      ∀ x, Sum.inl x ∈ A₁ ∪ A₂ →
        θ (Sum.inl x) = Sum.inl (Sum.elim id (fun _ => x) (θ (Sum.inl x))) := by
  have hθ : ∀ x, Sum.inl x ∈ A₁ ∪ A₂ → ∀ x₀ : M.carrier,
      θ (Sum.inl x) = Sum.inl (Sum.elim id (fun _ => x₀) (θ (Sum.inl x))) := by
    intro x hx x₀
    have h1 : θ (Sum.inl x) ∈ range (Sum.inl : M.carrier → M.carrier ⊕ N.carrier) :=
      isPreconnected_connectedComponent.subset_isClopen isClopen_range_inl
        ⟨Sum.inl x, _root_.mem_connectedComponent, mem_range_self x⟩ (h.mem_connectedComponent _ hx)
    obtain ⟨z, hz⟩ := h1
    rw [← hz]
    rfl
  have hpre : ∀ S : Set (M.carrier ⊕ N.carrier), IsPreconnected S →
      IsPreconnected (Sum.inl ⁻¹' S : Set M.carrier) := by
    intro S hS
    by_cases hne : (S ∩ range (Sum.inl : M.carrier → M.carrier ⊕ N.carrier)).Nonempty
    · exact hS.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl
        (hS.subset_isClopen isClopen_range_inl hne)
    · have h0 : (Sum.inl ⁻¹' S : Set M.carrier) = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hx => hne ⟨_, hx, mem_range_self x⟩
      rw [h0]
      exact isPreconnected_empty
  have hopen : IsOpen (Sum.inl ⁻¹' (A₁ ∪ A₂) : Set M.carrier) := h.isOpen.preimage continuous_inl
  refine ⟨?_, fun x hx => hθ x hx x⟩
  refine ⟨hopen, hpre A₁ h.isPreconnected_left, hpre A₂ h.isPreconnected_right, ?_, ?_, ?_, ?_,
    Topology.IsClosedEmbedding.inl.isCompact_preimage h.isCompact, preimage_mono h.subset⟩
  · intro x₀ hx₀
    have h1 : ContMDiffWithinAt (𝓡 1) (𝓡 1) ∞
        ((Sum.elim id fun _ => x₀) ∘ θ ∘ (Sum.inl : M.carrier → M.carrier ⊕ N.carrier))
        (Sum.inl ⁻¹' (A₁ ∪ A₂)) x₀ :=
      (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffAt.comp_contMDiffWithinAt x₀
        ((h.contMDiffOn.comp ContMDiff.inl.contMDiffOn fun _ hx => hx) x₀ hx₀)
    refine h1.congr (fun x hx => ?_) ?_
    · exact Sum.inl_injective ((hθ x hx x).symm.trans (hθ x hx x₀))
    · exact Sum.inl_injective ((hθ x₀ hx₀ x₀).symm.trans (hθ x₀ hx₀ x₀))
  · intro x hx y hy hxy
    have h1 : θ (Sum.inl x) = θ (Sum.inl y) := by
      rw [hθ x hx x, hθ y hy y]
      exact congrArg Sum.inl hxy
    exact Sum.inl_injective (h.injOn hx hy h1)
  · intro x hx
    have h1 : M.orientation.PreservesAt (M.orientation.sum N.orientation) (θ ∘ Sum.inl) x :=
      (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ θ x).2 (h.preservesAt _ hx)
    have h2 : θ ∘ Sum.inl =ᶠ[𝓝 x]
        Sum.inl ∘ fun x => Sum.elim id (fun _ => x) (θ (Sum.inl x)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy using hθ y hy y
    exact (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ x).1
      (h1.congr_of_eventuallyEq h2)
  · intro x hx
    have hρ : Continuous (Sum.elim id fun _ => x : M.carrier ⊕ N.carrier → M.carrier) :=
      continuous_id.sumElim continuous_const
    exact hρ.image_connectedComponent_subset (Sum.inl x)
      (mem_image_of_mem _ (h.mem_connectedComponent _ hx))

/-- The extension property passes to disjoint unions: if every attaching datum on `M` and on
`N` is realised on its compact set by an orientation-preserving diffeomorphism, then so is every
attaching datum on `M ⊔ N`. -/
theorem exists_diffeomorph_eqOn_sum
    (hM : ∀ (A₁ A₂ : Set M.carrier) (θ : M.carrier → M.carrier) (K : Set M.carrier),
      M.IsAttachingDatum A₁ A₂ θ K → ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
        M.orientation.Preserves M.orientation φ ∧ ∀ y ∈ K, φ y = θ y)
    (hN : ∀ (A₁ A₂ : Set N.carrier) (θ : N.carrier → N.carrier) (K : Set N.carrier),
      N.IsAttachingDatum A₁ A₂ θ K → ∃ φ : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier,
        N.orientation.Preserves N.orientation φ ∧ ∀ y ∈ K, φ y = θ y)
    {A₁ A₂ : Set (M.carrier ⊕ N.carrier)} {θ : M.carrier ⊕ N.carrier → M.carrier ⊕ N.carrier}
    {K : Set (M.carrier ⊕ N.carrier)} (h : (M.sum N).IsAttachingDatum A₁ A₂ θ K) :
    ∃ φ : (M.sum N).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M.sum N).carrier,
      (M.sum N).orientation.Preserves (M.sum N).orientation φ ∧ ∀ y ∈ K, φ y = θ y := by
  obtain ⟨hdM, hθM⟩ := h.restrict_inl
  obtain ⟨φM, hφM, hφMK⟩ := hM _ _ _ _ hdM
  have h' := h.comp_diffeomorph (M := N.sum M) (sumComm N M)
    (Manifold.Orientation.preserves_sumSwap N.orientation M.orientation)
  obtain ⟨hdN, hθN⟩ := h'.restrict_inl
  obtain ⟨φN, hφN, hφNK⟩ := hN _ _ _ _ hdN
  refine ⟨sumCongr φM φN, Manifold.Orientation.Preserves.sumMap hφM hφN, ?_⟩
  rintro (x | x) hy
  · have h1 : φM x = _ := hφMK x hy
    have h2 := hθM x (h.subset hy)
    rw [← h1] at h2
    exact h2.symm
  · have h1 : φN x = _ := hφNK x hy
    have h2 := hθN x (h.subset hy)
    rw [← h1] at h2
    exact (congrArg Sum.swap h2).symm.trans (Sum.swap_swap _)

/-- **Extension of an attaching datum.**  Every attaching datum `(A₁ ∪ A₂, θ, K)` on a closed
oriented manifold of dimension one is realised on `K` by an orientation-preserving
diffeomorphism: by induction over the circles which make up the manifold. -/
theorem IsAttachingDatum.exists_diffeomorph_eqOn {A₁ A₂ : Set M.carrier}
    {θ : M.carrier → M.carrier} {K : Set M.carrier} (h : M.IsAttachingDatum A₁ A₂ θ K) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      M.orientation.Preserves M.orientation φ ∧ ∀ y ∈ K, φ y = θ y := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine induction_on_circles (P := fun M : ClosedOrientedManifold 1 =>
    ∀ (A₁ A₂ : Set M.carrier) (θ : M.carrier → M.carrier) (K : Set M.carrier),
      M.IsAttachingDatum A₁ A₂ θ K → ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
        M.orientation.Preserves M.orientation φ ∧ ∀ y ∈ K, φ y = θ y) circle ?_ ?_ ?_ M
    A₁ A₂ θ K h
  · intro M N χ hχ hM A₁ A₂ θ K h
    obtain ⟨φ, hφ, hφK⟩ := hM _ _ _ _ (h.comp_diffeomorph χ hχ)
    refine ⟨χ.symm.trans (φ.trans χ),
      hχ.diffeomorph_symm.diffeomorph_trans (hφ.diffeomorph_trans hχ), fun y hy => ?_⟩
    have h1 := hφK (χ.symm y) (by rw [mem_preimage, χ.apply_symm_apply]; exact hy)
    simp [h1]
  · intro A₁ A₂ θ K _
    exact ⟨Diffeomorph.refl _ _ _, (empty 1).orientation.preserves_diffeomorph_refl,
      fun y => isEmptyElim y⟩
  · intro N hN A₁ A₂ θ K h
    exact exists_diffeomorph_eqOn_sum (fun A₁ A₂ θ K h => Circle.exists_diffeomorph_eqOn
      h.isOpen h.isPreconnected_left h.isPreconnected_right h.contMDiffOn h.injOn h.preservesAt
      h.isCompact h.subset) hN h

end ClosedOrientedManifold

variable {M M₀ : ClosedOrientedManifold 1}

/-- **Extending an attaching map to a diffeomorphism.**  Let `ψ₀` be an orientation-preserving
diffeomorphism between closed oriented manifolds `M` and `M₀` of dimension one, and let `θ` be
a map into `M₀` which, on an open subset `A₁ ∪ A₂` of `M` with `A₁` and `A₂` connected, is
smooth, injective, a local diffeomorphism and orientation-preserving, and sends every point `y`
into the connected component of `ψ₀ y`.  Then every compact subset `K` of `A₁ ∪ A₂` has an
orientation-preserving diffeomorphism from `M` onto `M₀` which agrees with `θ` on `K`. -/
theorem ClosedOrientedManifold.exists_diffeomorph_eqOn
    (ψ₀ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₀.carrier) (hψ₀ : M.orientation.Preserves M₀.orientation ψ₀)
    {A₁ A₂ : Set M.carrier} (hA : IsOpen (A₁ ∪ A₂)) (hc₁ : IsPreconnected A₁)
    (hc₂ : IsPreconnected A₂) {θ : M.carrier → M₀.carrier}
    (hθ : ContMDiffOn (𝓡 1) (𝓡 1) ∞ θ (A₁ ∪ A₂)) (hinj : InjOn θ (A₁ ∪ A₂))
    (hloc : ∀ y ∈ A₁ ∪ A₂, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ θ y ∧
      M.orientation.PreservesAt M₀.orientation θ y)
    (hcomp : ∀ y ∈ A₁ ∪ A₂, θ y ∈ connectedComponent (ψ₀ y)) {K : Set M.carrier}
    (hK : IsCompact K) (hKA : K ⊆ A₁ ∪ A₂) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₀.carrier,
      M.orientation.Preserves M₀.orientation φ ∧ ∀ y ∈ K, φ y = θ y := by
  have hd : M.IsAttachingDatum A₁ A₂ (ψ₀.symm ∘ θ) K :=
    { isOpen := hA
      isPreconnected_left := hc₁
      isPreconnected_right := hc₂
      contMDiffOn := ψ₀.symm.contMDiff.comp_contMDiffOn hθ
      injOn := fun x hx y hy hxy => hinj hx hy (ψ₀.symm.injective hxy)
      preservesAt := fun y hy =>
        (hψ₀.diffeomorph_symm (θ y)).comp (hloc y hy).2 (ψ₀.symm.mdifferentiable (by simp) _)
          ((hθ.contMDiffAt (hA.mem_nhds hy)).mdifferentiableAt (by simp))
      mem_connectedComponent := fun y hy => by
        have h2 := ψ₀.symm.continuous.image_connectedComponent_subset (ψ₀ y)
          (mem_image_of_mem _ (hcomp y hy))
        rwa [ψ₀.symm_apply_apply] at h2
      isCompact := hK
      subset := hKA }
  obtain ⟨φ, hφ, hφK⟩ := hd.exists_diffeomorph_eqOn
  exact ⟨φ.trans ψ₀, hφ.diffeomorph_trans hψ₀, fun y hy => by simp [hφK y hy]⟩

end BordismB
