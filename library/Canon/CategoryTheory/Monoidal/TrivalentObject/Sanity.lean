/-
Tests of trivalent objects.
-/
import Canon.CategoryTheory.Monoidal.TrivalentObject
import Canon.Lemmas.ComplementaryLemmas.TrivalentObject.VectorObject
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of trivalent objects

The vector representation of `SO(3)` is one (`ComplementaryLemmas.vectorTrivalent`); vector spaces have
none, and neither the unit nor a direct sum is one.
-/

noncomputable section

namespace CategoryTheory.TrivalentObject

open MonoidalCategory

attribute [local instance] simple pairing

universe u

section Monoidal

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] (T : TrivalentObject k C)

/-- The unit is not trivalent. -/
theorem isEmpty_iso_unit : IsEmpty (𝟙_ C ≅ T.X) :=
  ⟨fun e => id_nonzero T.X (by rw [← e.inv_hom_id, T.unit_hom e.hom, Limits.comp_zero])⟩

/-- The lollipop `𝟙 ⟶ X ⊗ X ⟶ X` is zero. -/
theorem coev_mul : T.coev ≫ T.mul = 0 := T.unit_hom _

/-- A trivalent object is not the sum of two nonzero objects: a subobject is zero or everything. -/
theorem eq_zero_or_isIso {Y : C} (i : Y ⟶ T.X) [Mono i] : i = 0 ∨ IsIso i :=
  or_iff_not_imp_left.2 isIso_of_mono_of_nonzero

/-- Tensor products and composites of the four morphisms belong to `C₀`. -/
theorem isHom_mul_mul : T.IsHom ((T.mul ⊗ₘ 𝟙 T.X) ≫ T.mul) :=
  .comp (.tensor .mul (.id .self)) .mul

/-- Linear combinations belong to `C₀`. -/
theorem isHom_coev_ev_add (c : k) : T.IsHom (T.coev ≫ T.ev + c • 𝟙 (𝟙_ C)) :=
  .add (.comp .coev .ev) (.smul c (.id .unit))

/-- The morphisms of `C₀` start at objects of `C₀`. -/
theorem isObj_of_isHom {Y Z : C} {f : Y ⟶ Z} (h : T.IsHom f) : T.IsObj Y := by
  induction h with
  | coev => exact .unit
  | ev => exact .tensor .self .self
  | comul => exact .self
  | mul => exact .tensor .self .self
  | id hY => exact hY
  | assoc hY hZ hW => exact .tensor (.tensor hY hZ) hW
  | assocInv hY hZ hW => exact .tensor hY (.tensor hZ hW)
  | leftUnitor hY => exact .tensor .unit hY
  | leftUnitorInv hY => exact hY
  | rightUnitor hY => exact .tensor hY .unit
  | rightUnitorInv hY => exact hY
  | comp _ _ ih _ => exact ih
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | zero hY _ => exact hY
  | add _ _ ih _ => exact ih
  | smul _ _ ih => exact ih

variable [MonoidalPreadditive C]

/-- The morphism `𝟙 ⟶ X ⊗ X` is not zero. -/
theorem coev_ne_zero : T.coev ≠ 0 := fun h => id_nonzero T.X (by
  have h1 := ExactPairing.evaluation_coevaluation T.X T.X
  rw [show η_ T.X T.X = 0 from h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h1
  rw [← (λ_ T.X).inv_hom_id, ← Category.comp_id (λ_ T.X).hom, ← (ρ_ T.X).inv_hom_id,
    ← Category.assoc (λ_ T.X).hom, ← h1, Limits.zero_comp, Limits.comp_zero])

/-- The morphism `X ⊗ X ⟶ 𝟙` is not zero. -/
theorem ev_ne_zero : T.ev ≠ 0 := fun h => id_nonzero T.X (by
  have h1 := ExactPairing.evaluation_coevaluation T.X T.X
  rw [show ε_ T.X T.X = 0 from h, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
    Limits.comp_zero] at h1
  rw [← (λ_ T.X).inv_hom_id, ← Category.comp_id (λ_ T.X).hom, ← (ρ_ T.X).inv_hom_id,
    ← Category.assoc (λ_ T.X).hom, ← h1, Limits.zero_comp, Limits.comp_zero])

/-- The morphism `X ⟶ X ⊗ X` is unique up to a scalar as well, so `C₀` does not depend on the
choice of the four morphisms. -/
theorem exists_smul_comul [MonoidalLinear k C] (f : T.X ⟶ T.X ⊗ T.X) :
    ∃ a : k, f = a • T.comul := by
  let e := tensorLeftHomEquiv T.X T.X T.X T.X
  have he (a : k) (g : T.X ⊗ T.X ⟶ T.X) : e (a • g) = a • e g := by
    simp [e, tensorLeftHomEquiv]
  obtain ⟨b, hb⟩ := T.exists_smul_mul (e.symm T.comul)
  obtain ⟨a, ha⟩ := T.exists_smul_mul (e.symm f)
  rw [Equiv.symm_apply_eq, he] at ha hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact T.comul_ne (hb.trans (zero_smul _ _))
  exact ⟨a * b⁻¹, by rw [ha, hb, smul_smul, inv_mul_cancel_right₀ hb0]⟩

end Monoidal

/-- There are no trivalent objects among vector spaces: the simple ones are isomorphic to the
unit. -/
theorem isEmpty_moduleCat (k : Type u) [Field k] : IsEmpty (TrivalentObject k (ModuleCat.{u} k)) :=
  ⟨fun T => by
    have h : Subsingleton T.X := ⟨fun x y => by
      have hz (x : T.X) : x = 0 := by
        have := congrArg (fun f => f.hom (1 : k))
          (T.unit_hom (ModuleCat.ofHom (LinearMap.toSpanSingleton k T.X x)))
        exact (one_smul k x).symm.trans this
      rw [hz x, hz y]⟩
    exact id_nonzero T.X ((ModuleCat.isZero_of_subsingleton T.X).eq_of_src _ _)⟩

/-- There are no trivalent objects among the rational vector spaces. -/
theorem isEmpty_rational : IsEmpty (TrivalentObject ℚ (ModuleCat.{0} ℚ)) := isEmpty_moduleCat ℚ

section Vector

open ComplementaryLemmas VectorRep

variable (k : Type u) [Field k] [NeZero (2 : k)]

/-- The loop of the vector representation is its dimension. -/
theorem vectorTrivalent_coev_ev :
    (vectorTrivalent k).coev ≫ (vectorTrivalent k).ev = (3 : k) • 𝟙 (𝟙_ _) :=
  coev_ev

/-- The bigon of the vector representation. -/
theorem vectorTrivalent_comul_mul : (vectorTrivalent k).comul ≫ (vectorTrivalent k).mul =
    (-2 : k) • 𝟙 (vectorTrivalent k).X :=
  cocross_cross

variable {k}

/-- The objects that the vector representation generates have dimension a power of three. -/
theorem finrank_of_isObj {Y : Rep.{u} k (Matrix.specialOrthogonalGroup (Fin 3) k)}
    (h : (vectorTrivalent k).IsObj Y) : ∃ n, Module.finrank k Y = 3 ^ n := by
  induction h with
  | unit => exact ⟨0, Module.finrank_self k⟩
  | self => exact ⟨1, by rw [pow_one]; exact Module.finrank_fin_fun k⟩
  | tensor _ _ ih ih' =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := ih'
    exact ⟨m + n, by
      rw [pow_add, ← hm, ← hn]
      exact Module.finrank_tensorProduct⟩

/-- The identity of a trivial representation of dimension two is not a morphism of `C₀`. -/
theorem not_isHom_id :
    ¬ (vectorTrivalent k).IsHom (𝟙 (Rep.trivial k (Matrix.specialOrthogonalGroup (Fin 3) k)
      (Fin 2 → k))) := fun h => by
  obtain ⟨n, hn⟩ := finrank_of_isObj (isObj_of_isHom _ h)
  have h2 : 2 = 3 ^ n := (Module.finrank_fin_fun k).symm.trans hn
  have h3 : Odd (3 ^ n) := Odd.pow (by decide)
  rw [← h2] at h3
  exact absurd h3 (by decide)

end Vector

end CategoryTheory.TrivalentObject

end
