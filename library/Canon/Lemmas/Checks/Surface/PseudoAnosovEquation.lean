/-
The equation of a pseudo-Anosov homeomorphism.
-/
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# The equation of a pseudo-Anosov homeomorphism

Belk, Margalit and Winarski call a homeomorphism `f` of a marked surface pseudo-Anosov if there
are a transverse pair `(F⁺, F⁻)` of measured foliations and a number `c > 1` such that
`f⁻¹ (F⁺, F⁻) = (c F⁺, c⁻¹ F⁻)`.  The library's definition reads this in natural coordinates.
Here the equation is stated for the foliations themselves, and the two agree.

A measured foliation is given by its *heights* at each point: the functions which near the point
are constant on the leaves and whose increments are the measures of arcs across them.  A singular
point has none.

## Main results

* `Checks.PseudoAnosov.isStretchedBy_iff`: the equation for a given pair of foliations.
* `Checks.PseudoAnosov.isPseudoAnosovMap_iff`: pseudo-Anosov homeomorphisms by the equation.
-/

open Complex Filter Surface
open scoped Pointwise Topology

namespace Checks.PseudoAnosov

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The functions which near `x` are `± v + a` for a constant `a`. -/
def signed (v : S → ℝ) (x : S) : Set (S → ℝ) :=
  {u | ∃ (σ : ℤˣ) (a : ℝ), ∀ᶠ w in 𝓝 x, u w = (σ : ℤ) * v w + a}

/-- The measured foliation whose leaves are the level lines of `p` in the natural coordinates of
the pair `F`: its heights at a point. -/
def foliation (F : TransverseMeasuredFoliations ι) (p : ℂ →ₗ[ℝ] ℝ) (x : S) : Set (S → ℝ) :=
  {u | ∃ e ∈ F.charts, x ∈ e.source ∧ u ∈ signed (p ∘ e) x}

/-- The first foliation of a pair: its leaves are vertical in natural coordinates. -/
def first (F : TransverseMeasuredFoliations ι) : S → Set (S → ℝ) := foliation F reLm

/-- The second foliation of a pair: its leaves are horizontal in natural coordinates. -/
def second (F : TransverseMeasuredFoliations ι) : S → Set (S → ℝ) := foliation F imLm

/-- The preimage of a measured foliation under a homeomorphism. -/
def preimage (φ : S ≃ₜ S) (μ : S → Set (S → ℝ)) (x : S) : Set (S → ℝ) :=
  (· ∘ φ) '' μ (φ x)

/-- If near `x` the function `u` is `± v + a`, and `v` is `± v' + b`, then `u` is `± v'` plus a
constant. -/
theorem mem_signed_trans {u v v' : S → ℝ} {x : S} (h : u ∈ signed v x) (h' : v ∈ signed v' x) :
    u ∈ signed v' x := by
  obtain ⟨σ, a, h⟩ := h
  obtain ⟨τ, b, h'⟩ := h'
  refine ⟨σ * τ, (σ : ℤ) * b + a, (h.and h').mono fun w hw => ?_⟩
  rw [hw.1, hw.2]
  push_cast
  ring

/-- The relation of two functions to be equal near `x` up to a sign and a constant is symmetric. -/
theorem mem_signed_symm {v v' : S → ℝ} {x : S} (h : v ∈ signed v' x) : v' ∈ signed v x := by
  obtain ⟨σ, a, h⟩ := h
  refine ⟨σ, -((σ : ℤ) * a), h.mono fun w hw => ?_⟩
  rw [hw]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- Two functions have the same class near `x` exactly when one of them lies in the class of the
other. -/
theorem signed_eq_iff {v v' : S → ℝ} {x : S} : signed v x = signed v' x ↔ v ∈ signed v' x := by
  refine ⟨fun h => h ▸ ⟨1, 0, by simp⟩, fun h => Set.ext fun u => ?_⟩
  exact ⟨fun hu => mem_signed_trans hu h, fun hu => mem_signed_trans hu (mem_signed_symm h)⟩

/-- A nonzero multiple of the class of `v` is the class of the multiple of `v`. -/
theorem smul_signed {c : ℝ} (hc : c ≠ 0) (v : S → ℝ) (x : S) :
    c • signed v x = signed (c • v) x := by
  ext u
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  constructor
  · rintro ⟨σ, a, h⟩
    refine ⟨σ, c * a, h.mono fun w hw => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hc] at hw
    rw [hw]
    ring
  · rintro ⟨σ, a, h⟩
    refine ⟨σ, c⁻¹ * a, h.mono fun w hw => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢
    rw [hw]
    field_simp

/-- Composed with a homeomorphism `φ`, the functions in the class of `v` at `φ x` are those in the
class of `v ∘ φ` at `x`. -/
theorem preimage_signed (φ : S ≃ₜ S) (v : S → ℝ) (x : S) :
    (· ∘ φ) '' signed v (φ x) = signed (v ∘ φ) x := by
  ext u
  constructor
  · rintro ⟨u, ⟨σ, a, h⟩, rfl⟩
    exact ⟨σ, a, φ.continuous.continuousAt.eventually h⟩
  · rintro ⟨σ, a, h⟩
    refine ⟨u ∘ φ.symm, ⟨σ, a, ?_⟩, by ext; simp⟩
    rw [← φ.map_nhds_eq, eventually_map]
    simpa using h

variable {F : TransverseMeasuredFoliations ι} {p : ℂ →ₗ[ℝ] ℝ} {x : S}

/-- The heights of a foliation at a point are given by any natural coordinate around this point. -/
theorem foliation_eq {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) (hx : x ∈ e.source) :
    foliation F p x = signed (p ∘ e) x := by
  ext u
  refine ⟨?_, fun hu => ⟨e, he, hx, hu⟩⟩
  rintro ⟨e', he', hx', hu⟩
  obtain ⟨σ, c, h⟩ := F.compatible e he e' he' x ⟨hx, hx'⟩
  refine mem_signed_trans hu ⟨σ, p c, h.mono fun w hw => ?_⟩
  rw [Function.comp_apply, hw, map_add, ← Complex.ofReal_intCast, ← Complex.real_smul, map_smul]
  rfl

/-- A foliation has no heights exactly at the singular points. -/
theorem foliation_eq_empty_iff : foliation F p x = ∅ ↔ x ∈ F.singular := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
    rw [foliation_eq he hxe] at h
    exact (h ▸ ⟨1, 0, by simp⟩ : p ∘ e ∈ (∅ : Set (S → ℝ)))
  · refine fun hx => Set.eq_empty_of_forall_notMem ?_
    rintro u ⟨e, he, hxe, -⟩
    exact Set.disjoint_left.1 (F.disjoint_singular e he) hxe hx

/-- The preimage of a foliation is its multiple by `c` exactly if `φ` preserves the singular points
and multiplies the height by `± c` in natural coordinates. -/
theorem preimage_foliation_eq_iff {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0) :
    preimage φ (foliation F p) = c • foliation F p ↔ φ '' F.singular = F.singular ∧
      ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
        ∃ (σ : ℤˣ) (a : ℝ), ∀ᶠ w in 𝓝 x, p (e' (φ w)) = (σ : ℤ) * c * p (e w) + a := by
  have key : ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
      (preimage φ (foliation F p) x = (c • foliation F p) x ↔
        ∃ (σ : ℤˣ) (a : ℝ), ∀ᶠ w in 𝓝 x, p (e' (φ w)) = (σ : ℤ) * c * p (e w) + a) := by
    intro e he e' he' x hx hx'
    rw [preimage, Pi.smul_apply, foliation_eq he hx, foliation_eq he' hx', preimage_signed,
      smul_signed hc, signed_eq_iff]
    simp [signed, mul_assoc]
  constructor
  · intro h
    have hs (x : S) : φ x ∈ F.singular ↔ x ∈ F.singular := by
      have h := congrArg (· = ∅) (congrFun h x)
      rwa [preimage, Set.image_eq_empty, Pi.smul_apply, Set.smul_set_eq_empty,
        foliation_eq_empty_iff, foliation_eq_empty_iff, eq_iff_iff] at h
    refine ⟨?_, fun e he e' he' x hx hx' => (key e he e' he' x hx hx').1 (congrFun h x)⟩
    ext x
    rw [← φ.apply_symm_apply x, φ.injective.mem_set_image, hs]
  · rintro ⟨hs, h⟩
    ext1 x
    by_cases hx : x ∈ F.singular
    · rw [preimage, Pi.smul_apply, foliation_eq_empty_iff.2 hx,
        foliation_eq_empty_iff.2 (hs ▸ Set.mem_image_of_mem φ hx)]
      simp
    · obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
      obtain ⟨e', he', hxe'⟩ := F.exists_chart (φ x) (by rwa [← hs, φ.injective.mem_set_image])
      exact (key e he e' he' x hxe hxe').2 (h e he e' he' x hxe hxe')

/-- **The equation of a pseudo-Anosov homeomorphism**: in natural coordinates `φ` is
`(x, y) ↦ (± c x + a, ± c⁻¹ y + b)`, singular points going to singular points, exactly if
`φ⁻¹ (F⁺, F⁻) = (c F⁺, c⁻¹ F⁻)`. -/
theorem isStretchedBy_iff {φ : S ≃ₜ S} {c : ℝ} (hc : c ≠ 0) :
    F.IsStretchedBy φ c ↔
      preimage φ (first F) = c • first F ∧ preimage φ (second F) = c⁻¹ • second F := by
  rw [first, second, preimage_foliation_eq_iff hc, preimage_foliation_eq_iff (inv_ne_zero hc)]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨hs, fun e he e' he' x hx hx' => ?_⟩, hs, fun e he e' he' x hx hx' => ?_⟩ <;>
      obtain ⟨σ, τ, a, b, h⟩ := h e he e' he' x hx hx'
    exacts [⟨σ, a, h.mono fun w hw => hw.1⟩, ⟨τ, b, h.mono fun w hw => hw.2⟩]
  · rintro ⟨⟨hs, h⟩, -, h'⟩
    refine ⟨hs, fun e he e' he' x hx hx' => ?_⟩
    obtain ⟨σ, a, h⟩ := h e he e' he' x hx hx'
    obtain ⟨τ, b, h'⟩ := h' e he e' he' x hx hx'
    exact ⟨σ, τ, a, b, h.and h'⟩

/-- A homeomorphism of a closed surface with marked points is pseudo-Anosov exactly if there are a
transverse pair `(F⁺, F⁻)` of measured foliations and a number `c > 1` with
`φ⁻¹ (F⁺, F⁻) = (c F⁺, c⁻¹ F⁻)`. -/
theorem isPseudoAnosovMap_iff {φ : S ≃ₜ S} {g n : ℕ} (hS : IsPuncturedSurface ι g n) :
    IsPseudoAnosovMap ι φ ↔ ∃ (c : ℝ) (F : TransverseMeasuredFoliations ι), 1 < c ∧
      preimage φ (first F) = c • first F ∧ preimage φ (second F) = c⁻¹ • second F := by
  rw [IsPseudoAnosovMap, and_iff_right ⟨g, n, hS⟩]
  refine exists₂_congr fun c F => and_congr_right fun hc => ?_
  exact isStretchedBy_iff (zero_lt_one.trans hc).ne'

end Checks.PseudoAnosov
