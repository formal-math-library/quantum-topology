import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Order.Defs.Unbundled
import Mathlib.Tactic.Group

/-!
# Strict total orders on a group that are invariant on both sides

Elementary facts on a relation `lt` on a group that is a strict total order and is invariant
under multiplication on the left and on the right. Everything is stated for a bare relation, so
that the lemmas apply to any packaging of bi-orderable groups.

## Main results

* `BiInvariantOrder.eq_one_of_conj_eq_inv`: for such an order, an element that is conjugate to
  its inverse is trivial.
* `BiInvariantOrder.false_of_braid_rel_of_ne`: a group with two distinct elements `a`, `b` such
  that `a * b * a = b * a * b` has no such order.
* `BiInvariantOrder.exists_of_injective_hom_int`: a group that embeds in the integers has one.
-/

namespace BiInvariantOrder

variable {G : Type*} [Group G]

/-- For a relation on a group that is invariant under multiplication on both sides, the
conjugates of an element above `1` are above `1`. -/
theorem one_lt_conj {lt : G → G → Prop}
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h))
    (hr : ∀ f g h : G, lt g h → lt (g * f) (h * f)) {x : G} (g : G) (hx : lt 1 x) :
    lt 1 (g * x * g⁻¹) := by
  have h1 : lt (g * 1) (g * x) := hl g _ _ hx
  have h2 : lt (g * 1 * g⁻¹) (g * x * g⁻¹) := hr g⁻¹ _ _ h1
  simpa using h2

/-- For a left-invariant relation on a group, the inverse of an element above `1` is
below `1`. -/
theorem inv_lt_one_of_one_lt {lt : G → G → Prop}
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {x : G} (hx : lt 1 x) :
    lt x⁻¹ 1 := by
  simpa using hl x⁻¹ _ _ hx

/-- For a left-invariant relation on a group, the inverse of an element below `1` is
above `1`. -/
theorem one_lt_inv_of_lt_one {lt : G → G → Prop}
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {x : G} (hx : lt x 1) :
    lt 1 x⁻¹ := by
  simpa using hl x⁻¹ _ _ hx

/-- In a group with a strict total order that is invariant under multiplication on both sides,
an element that is conjugate to its inverse is trivial. -/
theorem eq_one_of_conj_eq_inv {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h))
    (hr : ∀ f g h : G, lt g h → lt (g * f) (h * f)) {g x : G}
    (h : g * x * g⁻¹ = x⁻¹) : x = 1 := by
  rcases trichotomous_of lt 1 x with hx | hx | hx
  · -- `1 < x` gives `1 < g x g⁻¹ = x⁻¹ < 1`
    have h1 : lt 1 x⁻¹ := h ▸ one_lt_conj hl hr g hx
    have h2 : lt x⁻¹ 1 := inv_lt_one_of_one_lt hl hx
    exact absurd (IsTrans.trans _ _ _ h1 h2) (Std.Irrefl.irrefl (r := lt) 1)
  · exact hx.symm
  · -- `x < 1` gives `1 < x⁻¹`, whose conjugate by `g` is `x < 1`
    have h1 : lt 1 x⁻¹ := one_lt_inv_of_lt_one hl hx
    have h2 : lt 1 (g * x⁻¹ * g⁻¹) := one_lt_conj hl hr g h1
    have h3 : g * x⁻¹ * g⁻¹ = x := by
      have h4 : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [h4, h, inv_inv]
    rw [h3] at h2
    exact absurd (IsTrans.trans _ _ _ h2 hx) (Std.Irrefl.irrefl (r := lt) 1)

/-- If `a * b * a = b * a * b` in a group, then `a * b * a` conjugates `a * b⁻¹` to its
inverse `b * a⁻¹`. -/
theorem braid_conj_eq_inv {a b : G} (h : a * b * a = b * a * b) :
    (a * b * a) * (a * b⁻¹) * (a * b * a)⁻¹ = (a * b⁻¹)⁻¹ := by
  have h1 : (a * b * a) * a = b * (a * b * a) := by
    calc (a * b * a) * a = (b * a * b) * a := by rw [h]
      _ = b * (a * b * a) := by group
  have h2 : (a * b * a) * b = a * (a * b * a) := by
    calc (a * b * a) * b = a * (b * a * b) := by group
      _ = a * (a * b * a) := by rw [h]
  have h3 : (a * b * a) * b⁻¹ = a⁻¹ * (a * b * a) := by
    calc (a * b * a) * b⁻¹ = a⁻¹ * (a * (a * b * a)) * b⁻¹ := by group
      _ = a⁻¹ * ((a * b * a) * b) * b⁻¹ := by rw [h2]
      _ = a⁻¹ * (a * b * a) := by group
  calc (a * b * a) * (a * b⁻¹) * (a * b * a)⁻¹
      = ((a * b * a) * a) * b⁻¹ * (a * b * a)⁻¹ := by group
    _ = b * ((a * b * a) * b⁻¹) * (a * b * a)⁻¹ := by rw [h1]; group
    _ = b * (a⁻¹ * (a * b * a)) * (a * b * a)⁻¹ := by rw [h3]
    _ = (a * b⁻¹)⁻¹ := by group

/-- A group that contains two distinct elements `a`, `b` with `a * b * a = b * a * b` has no
strict total order that is invariant under multiplication on both sides. -/
theorem false_of_braid_rel_of_ne {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h))
    (hr : ∀ f g h : G, lt g h → lt (g * f) (h * f)) {a b : G}
    (h : a * b * a = b * a * b) (hab : a ≠ b) : False :=
  hab (mul_inv_eq_one.mp (eq_one_of_conj_eq_inv hl hr (braid_conj_eq_inv h)))

/-- The pull-back of a strict total order along an injective map is a strict total order. -/
theorem isStrictTotalOrder_comap {α β : Type*} (lt : β → β → Prop) [IsStrictTotalOrder β lt]
    (f : α → β) (hf : Function.Injective f) :
    IsStrictTotalOrder α (fun a b => lt (f a) (f b)) where
  trichotomous _ _ h1 h2 := hf (Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2)
  irrefl a := Std.Irrefl.irrefl (r := lt) (f a)
  trans _ _ _ h1 h2 := IsTrans.trans (r := lt) _ _ _ h1 h2

/-- A group that embeds, by a homomorphism, in a group with a strict total order invariant under
multiplication on both sides carries such an order itself, namely the pulled-back one. -/
theorem exists_of_injective_hom {H : Type*} [Group H] (ltH : H → H → Prop)
    [IsStrictTotalOrder H ltH]
    (hl : ∀ f g h : H, ltH g h → ltH (f * g) (f * h))
    (hr : ∀ f g h : H, ltH g h → ltH (g * f) (h * f))
    (φ : G →* H) (hφ : Function.Injective φ) :
    ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h : G, lt g h → lt (g * f) (h * f) := by
  refine ⟨fun a b => ltH (φ a) (φ b), isStrictTotalOrder_comap ltH φ hφ,
    fun f g h hgh => ?_, fun f g h hgh => ?_⟩
  · simpa only [map_mul] using hl (φ f) _ _ hgh
  · simpa only [map_mul] using hr (φ f) _ _ hgh

/-- A group that embeds in the integers, written multiplicatively, has a strict total order
that is invariant under multiplication on both sides. -/
theorem exists_of_injective_hom_int (φ : G →* Multiplicative ℤ) (hφ : Function.Injective φ) :
    ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ f g h : G, lt g h → lt (g * f) (h * f) :=
  exists_of_injective_hom (· < ·) (fun f _ _ h => mul_lt_mul_right h f)
    (fun f _ _ h => mul_lt_mul_left h f) φ hφ

/-- A homomorphism to the integers from a group generated by one element `s` is injective as
soon as it sends `s` to `1`. -/
theorem injective_of_closure_singleton {s : G} (hs : Subgroup.closure {s} = ⊤)
    (φ : G →* Multiplicative ℤ) (hφ : φ s = Multiplicative.ofAdd 1) : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmem : g ∈ Subgroup.zpowers s := by
    rw [Subgroup.zpowers_eq_closure, hs]
    trivial
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [map_zpow, hφ, ← ofAdd_zsmul, smul_eq_mul, mul_one] at hg
  have hk : k = 0 := by simpa using hg
  rw [hk, zpow_zero]

end BiInvariantOrder
