/-
The Reshetikhin–Turaev invariant: there is only one suitable normalisation.
-/
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Dichromatic.CrossingValues
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.TensorCat.GaussSum

/-!
# The normalisation of the Reshetikhin–Turaev sum

Colour the components of a framed link by the simple objects of a modular category in all ways,
weight the invariant of the coloured link by the dimensions of the colours and add up. This sum is
multiplied by a number for every surgery that presents the same manifold by another link, so one
divides by a power of one number for the components and by a power of another for the signature.

The definition `ReshetikhinTuraev.IsInvariant` takes one such choice. No other is possible: if any
powers and any constant make the sum depend on the 3-sphere alone, for the links that present the
3-sphere, then for every link the result is the library's value times a constant. The constant is
fixed by the value of the 3-sphere, and the only further freedom is the sign of the square root `D`
of the dimension.

* `Checks.ReshetikhinTuraev.normalisedSum`: the sum with any powers and any constant.
* `Checks.ReshetikhinTuraev.IsSuitable`: all links that present the 3-sphere get the same value.
* `Checks.ReshetikhinTuraev.exists_eq_braidClosureValue`: the normalisation is forced.
* `Checks.ReshetikhinTuraev.exists_isInvariant`: so it computes `IsInvariant`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open ReshetikhinTuraev.braidClosureValue
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- The sum over the colourings of the closure of `w` by simple objects, times `c`, times the power
of `a` given by the signature of the linking matrix and the power of `b` given by the number of
components. -/
def normalisedSum (θ : 𝟭 C ≅ 𝟭 C) (a b c : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) : k :=
  c * a ^ signature w * b ^ Fintype.card (Component w) *
    kirbySum k θ (fun a : SimpleClass C => a.out) w

/-- The numbers `a`, `b` and `c` give all links that present the 3-sphere the same value. -/
def IsSuitable (θ : 𝟭 C ≅ 𝟭 C) (a b c : k) : Prop :=
  ∀ {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (m - 1) × Bool)),
    Braid.IsClosureSurgery w (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) →
    Braid.IsClosureSurgery w' (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) → normalisedSum θ a b c w = normalisedSum θ a b c w'

variable {θ : 𝟭 C ≅ 𝟭 C}

/-- The empty link has the sum `1`. -/
theorem kirbySum_empty (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    kirbySum k θ (fun a : SimpleClass C => a.out) ([] : List (Fin (0 - 1) × Bool)) = 1 := by
  have h := braidClosureValue_nil_zero k θ 1 hθ h1
  rw [braidClosureValue, ofFamily, signature, signature_linkingMatrix_nil_zero,
    card_component_nil_zero] at h
  simpa using h

variable [IsAlgClosed k]

/-- The unknots of framing `1` and `-1` have the two Gauss sums of the category as their sums. -/
theorem kirbySum_kinks (h : IsModular k θ) :
    kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), true)] =
        gaussSum k θ 1 ∧
      kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), false)] =
        gaussSum k θ (-1) := by
  have hF := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hE : ∀ a : SimpleClass C, Function.Bijective (algebraMap k (End a.out)) :=
    fun a => IsLocallyFinite.bijective_algebraMap_end k a.out
  rw [h.1.gaussSum_eq_sum k, h.1.gaussSum_eq_sum k]
  constructor
  · let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
      { default := Component.mk _ 0, uniq := by decide }
    refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => ?_
    rw [Fintype.prod_unique, Dichromatic.colouredTrace_posKink θ _ h.1.2.1,
      ← twistScalar_smul_id k θ (hE _), ribbonTrace_smul, endScalar_smul hF.unit_end]
    change ribbonScalarDim k θ _ * (_ * ribbonScalarDim k θ _) = _
    simp only [Units.val_one, zpow_one]
    exact (mul_left_comm _ _ _).trans (by rw [pow_two]; rfl)
  · let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
      { default := Component.mk _ 0, uniq := by decide }
    refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => ?_
    have hinv : ∀ a : SimpleClass C, θ.inv.app a.out = (twistScalar k θ a.out)⁻¹ • 𝟙 a.out := by
      intro a
      have h2 := congrArg (· ≫ θ.inv.app a.out) (twistScalar_smul_id k θ (hE a))
      simp only [Linear.smul_comp, Category.id_comp, Iso.hom_inv_id_app, Functor.id_obj] at h2
      rw [← h2, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ (hE a)), one_smul]
    rw [Fintype.prod_unique, Dichromatic.colouredTrace_negKink θ _ h.1.2, hinv, ribbonTrace_smul,
      endScalar_smul hF.unit_end]
    change ribbonScalarDim k θ _ * (_ * ribbonScalarDim k θ _) = _
    simp only [Units.val_neg, Units.val_one, zpow_neg_one]
    exact (mul_left_comm _ _ _).trans (by rw [pow_two]; rfl)

/-- **The normalisation is forced.** If the numbers `a`, `b` and `c ≠ 0` are suitable, then for some
square root `D` of the dimension and for every link the value is `c * D` times the library's. -/
theorem exists_eq_braidClosureValue (hθ : IsModular k θ) {a b c : k} (hc : c ≠ 0)
    (hN : IsSuitable θ a b c) :
    ∃ D : k, D ^ 2 = premodularDim k θ ∧ ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      normalisedSum θ a b c w = c * D * braidClosureValue k θ D w := by
  have h0 := kirbySum_empty (k := k) hθ.1.2.1 (id_ne_zero_of_bijective_algebraMap hθ.1.1.unit_end)
  obtain ⟨h1, h2⟩ := kirbySum_kinks hθ
  have e1 := hN _ _ Braid.isClosureSurgery_pos_kink_sphere Braid.isClosureSurgery_nil_sphere
  have e2 := hN _ _ Braid.isClosureSurgery_neg_kink_sphere Braid.isClosureSurgery_nil_sphere
  rw [normalisedSum, normalisedSum, signature, signature, signature_linkingMatrix_pos_kink,
    signature_linkingMatrix_nil_zero, card_component_pos_kink, card_component_nil_zero, h0,
    h1] at e1
  rw [normalisedSum, normalisedSum, signature, signature, signature_linkingMatrix_neg_kink,
    signature_linkingMatrix_nil_zero, card_component_neg_kink, card_component_nil_zero, h0,
    h2] at e2
  simp only [zpow_one, zpow_zero, pow_one, pow_zero, mul_one, zpow_neg_one, mul_assoc] at e1 e2
  replace e1 := mul_left_cancel₀ hc (e1.trans (mul_one c).symm)
  replace e2 := mul_left_cancel₀ hc (e2.trans (mul_one c).symm)
  have ha : a ≠ 0 := fun h => by simp [h] at e1
  have hb : b ≠ 0 := fun h => by simp [h] at e1
  have ha' : a = b * gaussSum k θ (-1) := by
    rw [← mul_one a, ← e2, mul_inv_cancel_left₀ ha]
  refine ⟨b⁻¹, ?_, fun w => ?_⟩
  · rw [← hθ.gaussSum_mul_gaussSum k, inv_pow, inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [ha'] at e1
    linear_combination e1
  · have hΔ : gaussSumInv k θ (fun a : SimpleClass C => a.out) = gaussSum k θ (-1) := by
      rw [hθ.1.gaussSum_eq_sum k]
      simp [gaussSumInv]
    rw [normalisedSum, braidClosureValue, ofFamily, hΔ, ha', mul_zpow, inv_zpow',
      show ∀ x y : ℤ, -(-x - y - 1) = x + y + 1 from fun x y => by ring, zpow_add₀ hb,
      zpow_add₀ hb, zpow_one, zpow_natCast]
    field_simp

/-- Every suitable normalisation computes the invariant of the definition: the value `c` of the
3-sphere goes to `D⁻¹`, and all other values are divided by the same number `c * D`. -/
theorem exists_isInvariant (hθ : IsModular k θ) {a b c : k} (hc : c ≠ 0)
    (hN : IsSuitable θ a b c) :
    ∃ D : k, D ^ 2 = premodularDim k θ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M] (o : Manifold.Orientation I M)
      {n : ℕ} (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o →
        IsInvariant k θ D M o (normalisedSum θ a b c w / (c * D)) := by
  obtain ⟨D, hD, h⟩ := exists_eq_braidClosureValue hθ hc hN
  have hD0 : D ≠ 0 := fun h0 => by
    have h1 := h ([] : List (Fin (0 - 1) × Bool))
    rw [normalisedSum, kirbySum_empty hθ.1.2.1 (id_ne_zero_of_bijective_algebraMap hθ.1.1.unit_end),
      signature, signature_linkingMatrix_nil_zero, card_component_nil_zero, h0] at h1
    exact hc (by simpa using h1)
  refine ⟨D, hD, fun o n w hw => IsInvariant.of_isSurgeryValue hθ ?_ hD
    ⟨n, w, hw, inferInstance, inferInstance, ?_⟩⟩
  · intro X hX
    have := hθ.1.1
    have := IsLocallyFinite.hasKernels (k := k) (C := C)
    have := IsLocallyFinite.finite_hom (k := k) X X
    exact bijective_algebraMap_end_of_simple k X
  · rw [h, mul_div_cancel_left₀ _ (mul_ne_zero hc hD0)]

end Checks.ReshetikhinTuraev
