/-
The algebra of the forms on a surface read at two sites.
-/
import Canon.DGGPR.Proofs.StateSpace.ClosingCoupon

/-!
# Forms read at two sites

A form on a surface gives, at each of two sites and each colour, a morphism to the bundle of a
pair of points of that colour, and forgetting either of two pairs gives one morphism.  Then all of
them come from one morphism to the unit.  A space with no more dimensions than there are coupons,
on which the closings see a coupon through the trace, is the space of the coupons.

## Main results

* `FieldTheoryResults.DGGPR.exists_common_form`: one morphism to the unit gives all of them.
* `FieldTheoryResults.DGGPR.exists_readEquiv`: the space of the coupons, from a bound and the closings.
-/

open CategoryTheory Limits MonoidalCategory TensorCat DGGPR

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C))

omit [BraidedCategory C] in
include hC h1 in
/-- **The equaliser at two sites.** Two morphisms to a projective `P` that become one when `η` is
put on the right of the first and on the left of the second are both one morphism followed by
`η`. -/
theorem exists_comp_unit_eq {P X : C} (hP : Projective P) {η : 𝟙_ C ⟶ P} (hη : η ≠ 0)
    {b b' : X ⟶ P} (h : b ≫ (ρ_ P).inv ≫ P ◁ η = b' ≫ (λ_ P).inv ≫ η ▷ P) :
    ∃ x : X ⟶ 𝟙_ C, x ≫ η = b ∧ x ≫ η = b' := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : Mono η := mono_of_nonzero_from_simple hη
  have : Injective P := CategoryTheory.IsFiniteTensorCategory.injective_of_projective k P
  have : Mono (η ▷ P) :=
    (CategoryTheory.IsFiniteTensorCategory.mono_epi_whiskerRight k η P).1 inferInstance
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 P) ((λ_ P).inv ≫ η ▷ P)
  have key : b ▷ P = (b' ▷ P ≫ r ≫ (λ_ P).inv) ≫ η ▷ P := by
    calc b ▷ P = b ▷ P ≫ P ◁ (((λ_ P).inv ≫ η ▷ P) ≫ r) := by
          rw [hr, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = (b ≫ (ρ_ P).inv ≫ P ◁ η) ▷ P ≫ (α_ P P P).hom ≫ P ◁ r := by monoidal
      _ = (b' ≫ (λ_ P).inv ≫ η ▷ P) ▷ P ≫ (α_ P P P).hom ≫ P ◁ r := by rw [h]
      _ = b' ▷ P ≫ (λ_ (P ⊗ P)).inv ≫ (η ▷ (P ⊗ P) ≫ P ◁ r) := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have hq : b ≫ cokernel.π η = 0 := by
    refine eq_zero_of_whiskerRight_eq_zero (D := P)
      (fun h => hη (h.eq_of_tgt η 0)) _ ?_
    rw [comp_whiskerRight, key, Category.assoc, ← comp_whiskerRight, cokernel.condition,
      MonoidalPreadditive.zero_whiskerRight, comp_zero]
  refine ⟨Abelian.monoLift η b hq, Abelian.monoLift_comp η b hq, ?_⟩
  rw [← cancel_mono ((λ_ P).inv ≫ η ▷ P), comp_doubleUnit_eq, Abelian.monoLift_comp η b hq]
  exact h

omit [BraidedCategory C] in
include hC h1 in
/-- A non-zero morphism from the unit to a projective object stays a monomorphism beside any
object. -/
theorem mono_whisker_unit {P : C} {η : 𝟙_ C ⟶ P} (hη : η ≠ 0) (Y : C) :
    Mono ((ρ_ Y).inv ≫ Y ◁ η) ∧ Mono ((λ_ Y).inv ≫ η ▷ Y) := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : Mono η := mono_of_nonzero_from_simple hη
  have := (CategoryTheory.IsFiniteTensorCategory.mono_epi_whiskerRight k η Y).1 inferInstance
  have := (CategoryTheory.IsFiniteTensorCategory.mono_epi_whiskerLeft k Y η).1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

omit [BraidedCategory C] in
include hC h1 in
/-- **One form for all colours at two sites.** -/
theorem exists_common_form {ι : Type*} {X : C} (P : ι → C) (hP : ∀ a, Projective (P a))
    (η : ∀ a, 𝟙_ C ⟶ P a) {a₀ : ι} (hη : η a₀ ≠ 0) (b b' : ∀ a, X ⟶ P a)
    (h : ∀ a a', b a ≫ (ρ_ (P a)).inv ≫ P a ◁ η a' = b' a' ≫ (λ_ (P a')).inv ≫ η a ▷ P a') :
    ∃ x : X ⟶ 𝟙_ C, ∀ a, b a = x ≫ η a ∧ b' a = x ≫ η a := by
  obtain ⟨x, hx, hx'⟩ := exists_comp_unit_eq hC h1 (hP a₀) hη (h a₀ a₀)
  have e : ∀ a a', η a ≫ (ρ_ (P a)).inv ≫ P a ◁ η a' =
      η a' ≫ (λ_ (P a')).inv ≫ η a ▷ P a' := fun a a' => by
    rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange,
      unitors_inv_equal]
  refine ⟨x, fun a => ⟨?_, ?_⟩⟩
  · have := (mono_whisker_unit hC h1 hη (P a)).1
    rw [← cancel_mono ((ρ_ (P a)).inv ≫ P a ◁ η a₀), h a a₀, ← hx', Category.assoc,
      Category.assoc, e]
  · have := (mono_whisker_unit hC h1 hη (P a)).2
    rw [← cancel_mono ((λ_ (P a)).inv ≫ η a₀ ▷ P a), ← h a₀ a, ← hx, Category.assoc,
      Category.assoc, ← e]

variable {θ : 𝟭 C ≅ 𝟭 C} (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)

include hC h1 hu ht ht0 in
/-- **The space of the coupons.** A space with at most as many dimensions as the morphisms
`P ⟶ X`, in which vectors are given for coupons that read as all these morphisms and on which
closings see them through the trace against all morphisms `X ⟶ P`, is that space of morphisms. -/
theorem exists_readEquiv {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (P : (isProjective C).FullSubcategory) (X : C)
    (hdim : Module.finrank k V ≤ Module.finrank k (P.obj ⟶ X)) {ι : Type*} (vec : ι → V)
    (rd : ι → (P.obj ⟶ X)) (hrd : Function.Surjective rd) {κ : Type*}
    (form : κ → (X ⟶ P.obj)) (hform : Function.Surjective form) (ev : κ → Module.Dual k V)
    {c : k} (hc : c ≠ 0) (h : ∀ i j, ev j (vec i) = c * t P (rd i ≫ form j)) :
    ∃ e : (P.obj ⟶ X) ≃ₗ[k] V, (∀ i, e (rd i) = vec i) ∧
      ∀ f j, ev j (e f) = c * t P (f ≫ form j) := by
  let N : (P.obj ⟶ X) →ₗ[k] κ → k :=
    { toFun := fun f j => c * t P (f ≫ form j)
      map_add' := fun f f' => funext fun j => by simp [mul_add]
      map_smul' := fun a f => funext fun j => by simp; ring }
  have hN : Function.Injective N := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun f hf => ?_)
    refine (trace_comp_nondegenerate hC h1 hu ht ht0 P X).2 f fun b => ?_
    obtain ⟨j, rfl⟩ := hform b
    exact (mul_eq_zero.1 (congrFun hf j)).resolve_left hc
  let T : V →ₗ[k] κ → k := LinearMap.pi ev
  have hTN : ∀ i, T (vec i) = N (rd i) := fun i => funext fun j => h i j
  have hle : LinearMap.range N ≤ LinearMap.range T := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨i, rfl⟩ := hrd f
    exact ⟨vec i, hTN i⟩
  have : FiniteDimensional k (LinearMap.range T) := inferInstance
  have hr : Module.finrank k (P.obj ⟶ X) ≤ Module.finrank k (LinearMap.range T) := by
    rw [← LinearMap.finrank_range_of_inj hN]
    exact Submodule.finrank_mono hle
  have hsum := T.finrank_range_add_finrank_ker
  have hT : Function.Injective T :=
    LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
  have heq : LinearMap.range N = LinearMap.range T :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [LinearMap.finrank_range_of_inj hN]; omega)
  let e : (P.obj ⟶ X) ≃ₗ[k] V := (LinearEquiv.ofInjective N hN).trans
    ((LinearEquiv.ofEq _ _ heq).trans (LinearEquiv.ofInjective T hT).symm)
  have he : ∀ f, T (e f) = N f := fun f =>
    congrArg Subtype.val ((LinearEquiv.ofInjective T hT).apply_symm_apply
      (LinearEquiv.ofEq _ _ heq (LinearEquiv.ofInjective N hN f)))
  exact ⟨e, fun i => hT ((he _).trans (hTN i).symm), fun f j => congrFun (he f) j⟩

end FieldTheoryResults.DGGPR

end
