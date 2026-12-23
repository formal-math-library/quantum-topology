/-
Invertible objects of tensor categories in the presentable setting.
-/
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Invertible objects

An object `u` of a monoidal category is invertible when its class in the monoid of isomorphism
classes is a unit.

* `BraidedDualizability.exists_small_family_invertible`: the invertible objects of a tensor
  category in the presentable setting form an essentially small family.
* `BraidedDualizability.isUnit_of_conjugation`: an element `x₀` of a monoid is invertible when
  a multiplicative map `φ` followed by right multiplication by `x₀` is injective, `φ c₁ * x₀ = 1`,
  and `φ` is one conjugation on `x₀`, `c₁` and the conjugating unit itself.
* `BraidedDualizability.exists_inverse_of_small_conjugation`: the same for isomorphism classes
  of objects, with conjugations given on small families only.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

section Monoid

variable {M : Type*} [Monoid M]

/-- Let `φ` be multiplicative, let `c ↦ φ c * x₀` be injective and `φ c₁ * x₀ = 1`. If one unit
`g` conjugates `x₀`, `c₁` and `g` to their images, then `x₀` is a unit. -/
theorem isUnit_of_conjugation (φ : M →* M) {x₀ c₁ : M} (g : Mˣ)
    (hinj : Function.Injective fun c => φ c * x₀) (hc₁ : φ c₁ * x₀ = 1)
    (hx : φ x₀ * g = g * x₀) (hg : φ g = g) : IsUnit x₀ := by
  have hg' : φ ↑g⁻¹ = ↑g⁻¹ := by
    have h : φ ↑g⁻¹ * g = 1 := by rw [← hg, ← map_mul, Units.inv_mul, map_one]
    rw [← Units.mul_left_inj g, h, Units.inv_mul]
  have hx' : φ x₀ = g * x₀ * ↑g⁻¹ := by
    rw [← hx, mul_assoc, Units.mul_inv, mul_one]
  have hy : ↑g⁻¹ * x₀ * g * c₁ = 1 := by
    refine hinj ?_
    simp only [map_mul, map_one, one_mul, hg, hg', hx']
    simp only [mul_assoc, Units.inv_mul_cancel_left, hc₁, mul_one]
  refine ⟨⟨x₀, φ c₁, ?_, hc₁⟩, rfl⟩
  have h := congrArg φ hy
  simp only [map_mul, map_one, hg, hg', hx'] at h
  simp only [mul_assoc, Units.inv_mul_cancel_left] at h
  exact h

end Monoid

variable {k : Type u} [Field k] (C : TensCat k)

/-- An invertible object is presentable in any degree in which the unit is presentable. -/
theorem isCardinalPresentable_of_inverse (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [IsCardinalPresentable (𝟙_ C.carrier) κ] {u v : C.carrier}
    (huv : u ⊗ v ≅ 𝟙_ C.carrier) (hvu : v ⊗ u ≅ 𝟙_ C.carrier) :
    IsCardinalPresentable u κ :=
  let e : C.carrier ≌ C.carrier :=
    CategoryTheory.Equivalence.mk (tensorLeft u) (tensorLeft v)
      (((curriedTensor C.carrier).mapIso hvu ≪≫ leftUnitorNatIso C.carrier).symm ≪≫
        tensorLeftTensor v u)
      ((tensorLeftTensor u v).symm ≪≫ (curriedTensor C.carrier).mapIso huv ≪≫
        leftUnitorNatIso C.carrier)
  have : IsCardinalPresentable (u ⊗ 𝟙_ C.carrier) κ :=
    isCardinalPresentable_of_equivalence (𝟙_ C.carrier) κ e
  isCardinalPresentable_of_iso (ρ_ u) κ

/-- The invertible objects of a tensor category in the presentable setting form an essentially
small family. -/
theorem exists_small_family_invertible :
    ∃ (S : Type u) (s : S → C.carrier),
      ∀ u : C.carrier, IsUnit (toSkeleton u) → ∃ i, Nonempty (u ≅ s i) := by
  have := C.isPrTensor.locallyPresentable
  obtain ⟨κ₀, hκ₀, _⟩ := IsLocallyPresentable.exists_cardinal.{u} C.carrier
  obtain ⟨κ₁, hκ₁, _⟩ :=
    (inferInstance : IsPresentable.{u} (𝟙_ C.carrier)).exists_cardinal
  have : IsCardinalPresentable (𝟙_ C.carrier) κ₁ := ⟨fun J _ _ =>
    Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ₁ J⟩
  obtain ⟨κ, hκ, h₀, h₁⟩ : ∃ κ : Cardinal.{u}, Fact κ.IsRegular ∧ κ₀ ≤ κ ∧ κ₁ ≤ κ := by
    rcases le_total κ₀ κ₁ with h | h
    · exact ⟨κ₁, hκ₁, h, le_rfl⟩
    · exact ⟨κ₀, hκ₀, le_rfl, h⟩
  have := IsCardinalLocallyPresentable.of_le C.carrier h₀
  have := isCardinalPresentable_of_le (𝟙_ C.carrier) h₁
  obtain ⟨Q, _, _, hQ⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{u} (isCardinalPresentable C.carrier κ)
  refine ⟨Shrink.{u} (Subtype Q), fun i => ((equivShrink (Subtype Q)).symm i).1, fun u hu => ?_⟩
  obtain ⟨w, hw⟩ := hu
  let v : C.carrier := (fromSkeleton C.carrier).obj ↑w⁻¹
  have hv : toSkeleton v = ↑w⁻¹ := toSkeleton_fromSkeleton_obj _
  have huv : toSkeleton (u ⊗ v) = toSkeleton (𝟙_ C.carrier) := by
    rw [Skeleton.toSkeleton_tensorObj, hv, ← hw, Units.mul_inv]; rfl
  have hvu : toSkeleton (v ⊗ u) = toSkeleton (𝟙_ C.carrier) := by
    rw [Skeleton.toSkeleton_tensorObj, hv, ← hw, Units.inv_mul]; rfl
  have hp := isCardinalPresentable_of_inverse C κ (Skeleton.isoOfEq huv) (Skeleton.isoOfEq hvu)
  obtain ⟨q, hq, ⟨e⟩⟩ := hQ u (by rw [isCardinalPresentable_iff]; exact hp)
  refine ⟨equivShrink (Subtype Q) ⟨q, hq⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨e⟩

/-- Let `φ` be a map on objects that is multiplicative up to isomorphism, let
`c ↦ φ c ⊗ x₀` be injective on isomorphism classes and `φ c₁ ⊗ x₀ ≅ 𝟙`. If on each small family
of objects `φ` is the conjugation by some invertible object, then `x₀` has an inverse. -/
theorem exists_inverse_of_small_conjugation (φ : C.carrier → C.carrier)
    (hiso : ∀ a b, Nonempty (a ≅ b) → Nonempty (φ a ≅ φ b))
    (hone : Nonempty (φ (𝟙_ C.carrier) ≅ 𝟙_ C.carrier))
    (hmul : ∀ a b, Nonempty (φ (a ⊗ b) ≅ φ a ⊗ φ b)) (x₀ c₁ : C.carrier)
    (hinj : ∀ a b, Nonempty (φ a ⊗ x₀ ≅ φ b ⊗ x₀) → Nonempty (a ≅ b))
    (hc₁ : Nonempty (φ c₁ ⊗ x₀ ≅ 𝟙_ C.carrier))
    (hconj : ∀ (S : Type u) (s : S → C.carrier), ∃ g : C.carrier, IsUnit (toSkeleton g) ∧
      ∀ i, Nonempty (φ (s i) ⊗ g ≅ g ⊗ s i)) :
    ∃ y : C.carrier, Nonempty (x₀ ⊗ y ≅ 𝟙_ C.carrier) ∧ Nonempty (y ⊗ x₀ ≅ 𝟙_ C.carrier) := by
  let r : Skeleton C.carrier → C.carrier := fun a => (fromSkeleton C.carrier).obj a
  have hr : ∀ a, toSkeleton (r a) = a := toSkeleton_fromSkeleton_obj
  have hcongr : ∀ {a b : C.carrier}, toSkeleton a = toSkeleton b →
      toSkeleton (φ a) = toSkeleton (φ b) := fun {a b} h =>
    toSkeleton_eq_toSkeleton_iff.2 (hiso a b (toSkeleton_eq_toSkeleton_iff.1 h))
  let φ' : Skeleton C.carrier →* Skeleton C.carrier :=
    { toFun := fun a => toSkeleton (φ (r a))
      map_one' := (hcongr (hr 1)).trans (toSkeleton_eq_toSkeleton_iff.2 hone)
      map_mul' := fun a b => by
        rw [hcongr (b := r a ⊗ r b) (by rw [hr, Skeleton.toSkeleton_tensorObj, hr, hr]),
          toSkeleton_eq_toSkeleton_iff.2 (hmul _ _), Skeleton.toSkeleton_tensorObj] }
  have hφ' : ∀ a, φ' (toSkeleton a) = toSkeleton (φ a) := fun a => hcongr (hr _)
  obtain ⟨T, t, ht⟩ := exists_small_family_invertible C
  obtain ⟨g, hgu, hg⟩ := hconj (Option T) (fun i => i.elim x₀ t)
  have hmul_eq : ∀ i : Option T,
      φ' (toSkeleton (i.elim x₀ t)) * toSkeleton g = toSkeleton g * toSkeleton (i.elim x₀ t) :=
    fun i => by
      rw [hφ', ← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
      exact toSkeleton_eq_toSkeleton_iff.2 (hg i)
  obtain ⟨j, hj⟩ := ht g hgu
  obtain ⟨γ, hγ⟩ := hgu
  have hfix : φ' γ = γ := by
    have h := hmul_eq (some j)
    simp only [Option.elim_some, ← toSkeleton_eq_toSkeleton_iff.2 hj, ← hγ] at h
    exact γ.mul_left_inj.1 h
  have hx : φ' (toSkeleton x₀) * γ = γ * toSkeleton x₀ := by
    simpa only [Option.elim_none, hγ] using hmul_eq none
  have hinj' : Function.Injective fun c => φ' c * toSkeleton x₀ := fun a b h => by
    obtain ⟨a, rfl⟩ : ∃ a' : C.carrier, toSkeleton a' = a := ⟨r a, hr a⟩
    obtain ⟨b, rfl⟩ : ∃ b' : C.carrier, toSkeleton b' = b := ⟨r b, hr b⟩
    simp only [hφ', ← Skeleton.toSkeleton_tensorObj] at h
    exact toSkeleton_eq_toSkeleton_iff.2 (hinj _ _ (toSkeleton_eq_toSkeleton_iff.1 h))
  have hc : φ' (toSkeleton c₁) * toSkeleton x₀ = 1 := by
    rw [hφ', ← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.2 hc₁
  obtain ⟨w, hw⟩ := isUnit_of_conjugation φ' γ hinj' hc hx hfix
  refine ⟨r ↑w⁻¹, toSkeleton_eq_toSkeleton_iff.1 ?_, toSkeleton_eq_toSkeleton_iff.1 ?_⟩
  · rw [Skeleton.toSkeleton_tensorObj, hr, ← hw, Units.mul_inv]
    rfl
  · rw [Skeleton.toSkeleton_tensorObj, hr, ← hw, Units.inv_mul]
    rfl

end BraidedDualizability
