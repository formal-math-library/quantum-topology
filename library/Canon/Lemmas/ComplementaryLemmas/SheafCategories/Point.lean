import Canon.AlgebraicGeometry.IndCoh.Hochschild
import Canon.Lemmas.ComplementaryLemmas.SheafCategories.Constant
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Vect
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Operators.TensorComm

/-!
# Sheaves on a point with their tensor product

Let `R` be a semifree commutative algebra over a ring that contains the rational numbers, for
instance a field of characteristic zero.  Its modules are the quasi-coherent and the ind-coherent
sheaves on `Spec R`, seen as the base over which all categories are linear.  With their tensor
product they are an example of sheaves with operations: the direct and the inverse image along the
identity are identities.  The pentagon and triangle rules for the tensor product of modules are a
hypothesis, as in the definition of `moduleMonoidalData`.

## Main definitions and results

* `ComplementaryLemmas.SheafCategories.isBilinear_moduleTensor`: the tensor product of modules is bilinear.
* `ComplementaryLemmas.SheafCategories.point`, `ComplementaryLemmas.SheafCategories.pointOperations`: the sheaves
  on a point and their operations.
-/

universe v u₁ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open InfinityCat InfinityCat.Operators DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.SheafCategories

/-- A commutative tensor product is balanced: `(v ⊗ x) ⊗ y` is naturally equivalent to
`x ⊗ (v ⊗ y)`. -/
theorem exists_balanced {V : SSet.{u}} [Quasicategory V] (μ : SSet.MonoidalData V)
    (h : AreNaturallyEquivalent μ.tensor (lift (snd V V) (fst V V) ≫ μ.tensor)) :
    ∃ H : SSet.Homotopy ((α_ V V V).inv ≫ μ.tensor ▷ V ≫ μ.tensor)
      (lift (snd V (V ⊗ V) ≫ fst V V)
        (lift (fst V (V ⊗ V)) (snd V (V ⊗ V) ≫ snd V V) ≫ μ.tensor) ≫ μ.tensor),
      H.ComponentwiseInvertible := by
  let v := fst V (V ⊗ V)
  let x := snd V (V ⊗ V) ≫ fst V V
  let y := snd V (V ⊗ V) ≫ snd V V
  have h₁ : AreNaturallyEquivalent (lift (lift v x ≫ μ.tensor) y ≫ μ.tensor)
      (lift (lift x v ≫ μ.tensor) y ≫ μ.tensor) := by
    have h' := h.comp_left (lift v x)
    rw [comp_lift_assoc, lift_snd, lift_fst] at h'
    exact (areNaturallyEquivalent_lift h' (areNaturallyEquivalent_refl y)).comp_right μ.tensor
  have h₂ : AreNaturallyEquivalent (lift (lift x v ≫ μ.tensor) y ≫ μ.tensor)
      (lift x (lift v y ≫ μ.tensor) ≫ μ.tensor) := by
    have h := AreNaturallyEquivalent.comp_left ⟨μ.associator.h, μ.associator.h₀, μ.associator.h₁,
      (CoherentMonoidal.componentwiseInvertible_iff _).1 μ.invertible.1⟩ (lift x (lift v y))
    rwa [lift_lift_associator_inv_assoc, lift_whiskerRight_assoc, lift_whiskerLeft_assoc] at h
  obtain ⟨h, h₀, h₁, hh⟩ := h₁.trans h₂
  exact ⟨CoherentMonoidal.toHomotopy h h₀ h₁,
    (CoherentMonoidal.componentwiseInvertible_iff _).2 hh⟩

/-- The hypothesis `p` of a construction that depends on a proof of `p`. -/
abbrev HypothesisOf {p : Prop} {β : Sort*} (_ : p → β) : Prop :=
  p

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The pentagon and triangle rules for the tensor product of modules, in the form in which
`moduleMonoidalData` asks for them. -/
abbrev ModuleCoherence : Prop := by
  first
  | exact HypothesisOf (@moduleMonoidalData _ _ _ R)
  | exact HypothesisOf (@moduleMonoidalData _ _ R)

variable [ModuleCoherence R]

/-- The tensor product of modules is commutative. -/
theorem areNaturallyEquivalent_moduleTensor :
    AreNaturallyEquivalent (moduleMonoidalData R).tensor
      (lift (snd (moduleCategory R) (moduleCategory R))
        (fst (moduleCategory R) (moduleCategory R)) ≫ (moduleMonoidalData R).tensor) := by
  have h := areNaturallyEquivalent_tensor_comm (isTensorProduct_moduleTensor R)
    (fst (moduleCategory R) (moduleCategory R)) (snd (moduleCategory R) (moduleCategory R))
  rw [lift_fst_snd, Category.id_comp] at h
  exact h

/-- **The tensor product of modules is bilinear.** -/
theorem isBilinear_moduleTensor :
    (moduleDGCat R).IsBilinear (moduleDGCat R) (moduleMonoidalData R).tensor := by
  have := quasicategory_moduleCategory R
  exact ⟨(moduleDGCat R).cocontinuous_left, (moduleDGCat R).cocontinuous_right,
    exists_balanced (moduleMonoidalData R) (areNaturallyEquivalent_moduleTensor R)⟩

variable (C : Type u₁) [Category.{v} C]

/-- **Sheaves on a point**: modules over `R`, on every object of `C`. -/
def point :
    AlgebraicGeometry.SheafCategories.{u} C (moduleCategory R) (moduleMonoidalData R) :=
  constant C (moduleDGCat R) (isCompactlyGenerated_moduleCategory (R := R))

/-- **The operations on sheaves on a point**: the tensor product of modules, and the identity as
direct image. -/
def pointOperations : SheafOperations (point R C) where
  monoidal _ := moduleMonoidalData R
  bilinear _ := isBilinear_moduleTensor R
  pullback_tensor _ := by
    have := quasicategory_moduleCategory R
    exact areNaturallyEquivalent_refl _
  pullback_unit _ := ⟨.id _, isInvertibleEdge_id _⟩
  push _ := 𝟙 _
  adj _ := Bicategory.Adjunction.id _

end ComplementaryLemmas.SheafCategories
