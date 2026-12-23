/-
Tests for the modular category of a field theory with values in Cauchy complete linear categories.
-/
import Canon.Bordism.SignatureCircle
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Sanity
import Canon.HandleCalculus.CompletedTensor.Sanity
import Canon.Lemmas.Bicategory.RibbonNotModular
import Canon.Lemmas.BordismPresentation.Signature.Algebra.RootedCategory
import Canon.Lemmas.BordismPresentation.Signature.AnomalySphere
import Canon.Lemmas.FurtherTheorems.CauchyTarget.AnomalyAction
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Comparison
import Canon.Lemmas.FurtherTheorems.CauchyTarget.DeloopData
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ImageCategory
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Invariance
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ModularCells
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ScaledRelation
import Canon.Lemmas.FurtherTheorems.CauchyTarget.SemionCells
import Canon.Lemmas.FurtherTheorems.CauchyTarget.SuperVectorCells
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ValueExample
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.ModularCat
import Canon.Lemmas.TensorCat.UnitFactor.Invariance
import Canon.FurtherTheorems.CauchyTarget
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for the modular category of a field theory with values in `2Vect_k`

The tests hold for every symmetric monoidal structure `V` by completed tensor products on the Cauchy
complete linear categories.

For `IsModularObjectOn`:

* Examples: the balanced pseudomonoid of a finite semisimple rigid braided category with a twist is
  part of a modular object exactly when the category is modular (`exists_isModularObjectOn_iff`),
  one for each choice of square roots of the anomalies of the factors (`exists_isModularObjectOn`);
  a modular object in a double delooping (`isModularObjectOn_deloopData`).
* Non-examples: data which violate one of the relations (`not_isModularObjectOn_of_twist`,
  `not_isModularObjectOn_of_modularityLaw` and the two after it), and a modular object on another
  pseudomonoid (`not_isModularObjectOn_deloopData`).
* Properties: a modular object is one on a unique pseudomonoid (`isModular_iff_existsUnique`), whose
  multiplication and unit have adjoints on both sides (`exists_adjunctions_of_isModularObjectOn`).

For `cylinderAnomaly`:

* Values: on each factor of the modular category of a modular object it is `p⁺ / p`, where `p ^ 2`
  is the global dimension (`exists_isMultimodular_of_isModular`); in a double delooping it is a sum
  (`val_cylinderAnomaly_deloopData`).
* Properties: it is central (`outLoop_mul_cylinderAnomaly`), and its inverse is made with the
  inverse twist (`cylinderAnomaly_comp_bubble_twistInv`).  It gives the anomaly on the sphere
  (`anomaly_eq`), and one is the identity exactly when the other is (`anomaly_eq_id_iff`).

For `IsBraidedEquivalenceOf`:

* Data in `2Vect_k` make a balanced braided monoidal category exactly if they satisfy the relations
  of the balanced presentation (`isBalanced_iff`).  Every such category is made of some balanced
  pseudomonoid (`exists_isBraidedEquivalenceOf_of_isTwist`), and two that are made of the same data
  are braided equivalent (`nonempty_braided_of_isCategoryOf`).
* The semion and super vector spaces are made of cells (`semion_exists_isBraidedEquivalenceOf`,
  `sVec_exists_isBraidedEquivalenceOf`).  Super vector spaces are not made of these cells with one
  of them negated (`not_isBraidedEquivalenceOf_neg_braiding` and the three after it), and the
  representations of `ℤ/2` are not made of them (`not_isBraidedEquivalenceOf_repZ2`).
* On finite semisimple categories it is the relation for the Deligne product
  (`isBraidedEquivalenceOf_restriction`).

For `value`: on the circle it is the modular category of the theory
(`exists_value_equivalence_of_isModularCategoryOf`), and every modular category is such a value
(`exists_value_equivalence_modularCat`); the value of the unit object is the category of
finite-dimensional vector spaces (`exists_value_unit_equivalence`), that of a tensor product is the
completed tensor product (`exists_isKaroubiDeligneProduct_value`), and it is invariant under
equivalences.

For `IsModularCategoryOf`:

* Examples: every modular category with roots is associated to a homomorphism
  (`exists_isModularCategoryOf`), and every modular object of finite semisimple categories has one
  (`exists_forall_isModularCategoryOf`).  For the semion the images of the twist and of the anomaly
  on the cylinder are computed (`exists_isModularCategoryOf_semion`).
* Non-example: the semion with the other root is not associated to the same homomorphism
  (`not_isModularCategoryOf_semion_neg`).
* Invariance and uniqueness: the modular categories with roots associated to a homomorphism are one
  equivalence class (`isModularCategoryOf_of_isEquivalent`, `isEquivalent_of_isModularCategoryOf`).
* Comparison: where the values are finite semisimple, the modular category with its twist is the
  balanced category of the image of the circle in the theory with the Deligne product
  (`isBalancedCategoryOfImage_of_isModularCategoryOf`).
-/

noncomputable section

namespace FurtherTheorems.CauchyTarget.Sanity

universe u v v₁ u₁ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory TensorCat HandleCalculus.CompletedTensor

section ModularObject

open DeloopFour BordismPresentation Signature Planar

variable {M : SymMonBicat.{w₃, v₃, u₃}} {P : BalancedPseudomonoid M} {D : ModularObjectData M}

/-- The data which satisfy the relations are a modular object on exactly one balanced
pseudomonoid. -/
theorem isModular_iff_existsUnique : D.IsModular ↔ ∃! P, IsModularObjectOn P D :=
  ⟨fun h => ⟨balancedPart h.1, ⟨h, rfl⟩, fun _ ⟨_, e⟩ => e.symm⟩, fun ⟨_, ⟨h, _⟩, _⟩ => h⟩

/-- The multiplication and the unit of a pseudomonoid with a modular object on it have adjoints,
each on both sides. -/
theorem exists_adjunctions_of_isModularObjectOn (h : IsModularObjectOn P D) :
    (∃ d, Nonempty (Bicategory.Adjunction P.mul d) ∧ Nonempty (Bicategory.Adjunction d P.mul)) ∧
      ∃ d, Nonempty (Bicategory.Adjunction P.one d) ∧ Nonempty (Bicategory.Adjunction d P.one) := by
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, ⟨hm, hu, hm', hu'⟩, -⟩, -⟩, rfl⟩ := h
  exact ⟨⟨D.comul, ⟨⟨D.eta, D.epsilon, hm.1, hm.2⟩⟩,
    ⟨⟨D.epsilonDagger, D.etaDagger, hm'.1, hm'.2⟩⟩⟩, D.counit, ⟨⟨D.nu, D.mu, hu.1, hu.2⟩⟩,
    ⟨⟨D.muDagger, D.nuDagger, hu'.1, hu'.2⟩⟩⟩

/-- On a circle of the bordism bicategory the object is the circle. -/
theorem manifold_eq_circle_of_isModularObjectOn
    {B : Bordism.ComponentwiseSignatureBordismBicategory} {P : BalancedPseudomonoid B.toSymMonBicat}
    (hP : B.IsCirclePseudomonoid P) {D : ModularObjectData B.toSymMonBicat}
    (h : IsModularObjectOn P D) :
    (B.obj D.obj).manifold = BordismB.circle := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨C, ⟨_, _, _, ⟨hC, -⟩, -⟩, hP, -⟩ := hP.1
  exact hP.trans hC

/-- Example: in the double delooping of `ℤ/4` there is a modular object on the pseudomonoid all of
whose 2-cells have the value `0`. -/
theorem isModularObjectOn_deloopData : IsModularObjectOn (balanced 0 0 0 0) (deloopData 0 0 2 2) :=
  ⟨isModular_deloopData, rfl⟩

/-- Non-example: it is not a modular object on the pseudomonoid with other unitors. -/
theorem not_isModularObjectOn_deloopData :
    ¬ IsModularObjectOn (balanced 0 0 0 1) (deloopData 0 0 2 2) := fun ⟨_, e⟩ =>
  have h := congrArg (fun P : BalancedPseudomonoid (symMonBicat 0 0 0) => val P.leftUnit.hom) e
  absurd (show (0 : ZMod 4) = 1 from h) (by decide)

/-- Non-example: data whose twist is not the identity on the unit are a modular object on no
pseudomonoid. -/
theorem not_isModularObjectOn_of_twist (P : BalancedPseudomonoid (symMonBicat 0 0 0)) :
    ¬ IsModularObjectOn P (deloopData 0 1 0 0) := fun ⟨h, _⟩ =>
  absurd (congrArg val h.1.2.2.2.2.2.1) (by decide)

/-- Non-example: data which satisfy the relations of the ribbon presentation, but not Modularity,
are a modular object on no pseudomonoid: the bubble with the twist and its inverse has the value
`1`, and `μ† ≫ μ` has the value `3`. -/
theorem not_isModularObjectOn_of_modularityLaw :
    (deloopData 0 0 1 3).IsRibbon ∧ ∀ P, ¬ IsModularObjectOn P (deloopData 0 0 1 3) :=
  ⟨isRibbon_deloopData, fun _ ⟨h, _⟩ => absurd (congrArg val h.2.1) (by decide)⟩

/-- Non-example: data for which the bubble with `μ† ≫ μ` has the value `2` violate Pivotality. -/
theorem not_isModularObjectOn_of_pivotalityLaw (P : BalancedPseudomonoid (symMonBicat 0 0 0)) :
    ¬ IsModularObjectOn P (deloopData 0 0 1 1) := fun ⟨h, _⟩ =>
  absurd (congrArg val (pivotalityLaw_of_isRibbon h.1).1) (by decide)

/-- Non-example: data for which `μ†` and `ν†` are not the unit and the counit of an adjunction. -/
theorem not_isModularObjectOn_of_biadjointLaw (P : BalancedPseudomonoid (symMonBicat 0 0 0)) :
    ¬ IsModularObjectOn P { deloopData 0 0 2 2 with nuDagger := (1 : ZMod 4) } := fun ⟨h, _⟩ =>
  absurd (congrArg val (biadjointLaw_of_isRibbon h.1).2.2.2.1) (by decide)

/-- In the double delooping the anomaly on the cylinder is the sum of the values of `ε†`, of the
twist and of `ε`. -/
theorem val_cylinderAnomaly_deloopData :
    val (cylinderAnomaly (deloopData 0 0 2 2)) = 2 ∧
      val (cylinderAnomaly (deloopData 0 1 0 0)) = 1 :=
  ⟨rfl, rfl⟩

/-- The anomaly on the sphere is the one on the cylinder, between the unit and the counit. -/
theorem anomaly_eq (D : ModularObjectData M) :
    D.anomaly = 𝟙 _ ⊗≫ D.unit ◁ cylinderAnomaly D ▷ D.counit ⊗≫ 𝟙 _ := rfl

/-- The anomaly on the sphere is the identity exactly when the one on the cylinder is. -/
theorem anomaly_eq_id_iff (hD : D.IsModular) : D.anomaly = 𝟙 _ ↔ cylinderAnomaly D = 𝟙 _ := by
  refine ⟨fun h => bubble_twist_eq_id D ⟨hD, h⟩, fun h => ?_⟩
  rw [anomaly_eq, h]
  bicategory

/-- The anomaly on the cylinder is invertible: its inverse is made with the inverse twist. -/
theorem cylinderAnomaly_comp_bubble_twistInv (hD : D.IsModular) :
    cylinderAnomaly D ≫ D.bubble D.twist.inv (𝟙 _) = 𝟙 _ ∧
      D.bubble D.twist.inv (𝟙 _) ≫ cylinderAnomaly D = 𝟙 _ :=
  (Signature.bubble_twistInv_comp_bubble_twist hD).symm

/-- The anomaly on the cylinder is invertible. -/
theorem isIso_cylinderAnomaly (hD : D.IsModular) : IsIso (cylinderAnomaly D) :=
  ⟨_, cylinderAnomaly_comp_bubble_twistInv hD⟩

open Planar in
/-- The anomaly on the cylinder is central: after the multiplication it is the same as before it, on
the first or on the second factor. -/
theorem outLoop_mul_cylinderAnomaly (hD : D.IsModular) :
    outLoop D.mul (cylinderAnomaly D) =
        inLoop (pairLoop M.monoidal.toTensorAssociator (cylinderAnomaly D) (𝟙 _)) D.mul ∧
      outLoop D.mul (cylinderAnomaly D) =
        inLoop (pairLoop M.monoidal.toTensorAssociator (𝟙 _) (cylinderAnomaly D)) D.mul :=
  ⟨Signature.outLoop_mul_bubble_twist hD.1, Signature.outLoop_mul_bubble_twist' hD.1⟩

section FiniteSemisimple

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type u} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{u, u, u₁} k}

/-- The category of a modular object of finite semisimple categories is modular, and the anomaly on
the cylinder acts on each factor by `p⁺ / p`, where `p` is the scalar of `μ† ≫ μ`, a square root of
the global dimension `p⁺ p⁻` of the factor. -/
theorem exists_isMultimodular_of_isModular {D : ModularObjectData V.toSymMonBicat}
    (hD : D.IsModular) :
    let A : FinSemisimpleLinCat.{u, u, u₁} k := D.obj
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier)
      (_ : RightRigidCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier),
      IsMultimodular k θ ∧ twistCell θ = D.twist ∧
        V.IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
          (CategoryTheory.Equivalence.refl (C := A.carrier)) ∧
        ∀ s : UnitFactor A.carrier, ∃ p : k, p ≠ 0 ∧
          p ^ 2 = s.gaussSum k θ 1 * s.gaussSum k θ (-1) ∧
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from D.muDagger ≫ D.mu) (s.subobject : A.carrier) :
            (s.subobject : A.carrier) ⟶ s.subobject) = p • 𝟙 (s.subobject : A.carrier) ∧
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from cylinderAnomaly D) (s.subobject : A.carrier) :
            (s.subobject : A.carrier) ⟶ s.subobject) =
              (s.gaussSum k θ 1 / p) • 𝟙 (s.subobject : A.carrier) := by
  intro A
  obtain ⟨(i : MonoidalCategory A.carrier), (j : BraidedCategory A.carrier),
    (r : RightRigidCategory A.carrier), (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier), hθ, hθD, hE, -, hroot⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D hD hD.1.2.2.2.1
  refine ⟨i, j, r, θ, hθ, hθD, hE, fun s => ?_⟩
  obtain ⟨a, ha, hsq, hμ, -⟩ := hroot s
  have := hθ.1
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have hp : s.gaussSum k θ 1 * s.gaussSum k θ (-1) ≠ 0 :=
    (FactorScalars.gauss_mul_gauss k θ s hθ.2.1 (hθ.2.2 s).2).trans_ne
      (FactorScalars.globalDim_ne_zero k θ s hθ.2.1 (hθ.2.2 s).2)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
  rw [UnitFactor.anomaly] at hsq
  have h0 : a ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hsq
    exact div_ne_zero h1 h2 hsq.symm
  refine ⟨s.gaussSum k θ 1 / a, div_ne_zero h1 h0, ?_, hμ, ha.trans ?_⟩
  · rw [div_pow, hsq]
    field_simp
  · rw [div_div_cancel₀ h1]

/-- Examples: the balanced pseudomonoid of a modular category is part of a modular object, one for
each choice of square roots of the anomalies of the factors, and the anomaly on the cylinder acts on
the factors by these roots. -/
theorem exists_isModularObjectOn {A : FinSemisimpleLinCat.{u, u, u₁} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [RightRigidCategory A.carrier]
    (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : IsMultimodular k θ) {a : UnitFactor A.carrier → k} (ha : ∀ s, a s ^ 2 = s.anomaly k θ) :
    ∃ (Δ : A ⟶ V.monoidal.tensorObj A A) (e : A ⟶ V.monoidal.tensorUnit.unit)
      (η : 𝟙 _ ⟶ K.m ≫ Δ) (ε : Δ ≫ K.m ⟶ 𝟙 A) (η' : K.m ≫ Δ ⟶ 𝟙 _) (ε' : 𝟙 A ⟶ Δ ≫ K.m)
      (ν : 𝟙 _ ⟶ K.e ≫ e) (μ : e ≫ K.e ⟶ 𝟙 A) (ν' : K.e ≫ e ⟶ 𝟙 _) (μ' : 𝟙 A ⟶ e ≫ K.e),
      let D : ModularObjectData V.toSymMonBicat :=
        ⟨A, K.m, Δ, K.e, e, K.α, K.l, K.r, K.c, twistCell θ, η, ε, η', ε', ν, μ, ν', μ'⟩
      IsModularObjectOn (K.balancedPseudomonoid h.2.1.1) D ∧ ∀ s : UnitFactor A.carrier,
        (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from cylinderAnomaly D) (s.subobject : A.carrier) :
          (s.subobject : A.carrier) ⟶ s.subobject) = a s • 𝟙 (s.subobject : A.carrier) := by
  obtain ⟨Δ, e, _, _, _, _, _, hD, -, ha⟩ := Signature.exists_isModular_data_of_root K h a ha
  exact ⟨Δ, e, _, _, _, _, _, _, _, _, ⟨hD, rfl⟩, ha⟩

/-- The balanced pseudomonoid of a rigid braided category with a twist is part of a modular object
exactly when the category is modular. -/
theorem exists_isModularObjectOn_iff {A : FinSemisimpleLinCat.{u, u, u₁} k}
    [i₀ : MonoidalCategory A.carrier] [j₀ : BraidedCategory A.carrier]
    [r₀ : RightRigidCategory A.carrier] (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hθ : IsTwist θ) :
    (∃ D, IsModularObjectOn (K.balancedPseudomonoid hθ) D) ↔ IsMultimodular k θ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ P : BalancedPseudomonoid V.toSymMonBicat, (∃ D, IsModularObjectOn P D) →
        let A : FinSemisimpleLinCat.{u, u, u₁} k := P.carrier
        ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier)
          (_ : RightRigidCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier),
          IsMultimodular k θ ∧ twistCell θ = P.twist ∧
            V.IsBraidedEquivalenceOf P.mul P.one P.assoc P.leftUnit P.rightUnit P.braid
              (CategoryTheory.Equivalence.refl (C := A.carrier)) := by
      rintro P ⟨D, hD, rfl⟩
      obtain ⟨i, j, r, θ, h1, h2, h3, -⟩ := exists_isMultimodular_of_isModular hD
      exact ⟨i, j, r, θ, h1, h2, h3⟩
    have h₀ := K.isBraidedEquivalenceOf_refl
    obtain ⟨(i : MonoidalCategory A.carrier), (j : BraidedCategory A.carrier),
      (r : RightRigidCategory A.carrier), (θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier), h1,
      (h2 : twistCell θ' = twistCell θ), h3⟩ := key _ h
    obtain rfl : θ' = θ := Iso.ext <| NatTrans.ext <| funext fun x =>
      congrArg (fun t : 𝟙 A ≅ 𝟙 A => (FinSemisimpleLinCat.appIso t x).hom) h2
    obtain ⟨hB⟩ := @Classification.nonempty_braided_functor k _ V A i j _ _ _ _ _ _ A.carrier _ _ _
      i₀ j₀ _ h3 h₀
    exact (@isMultimodular_iff_of_preservesTwist k _ A.carrier _ _ _ i₀ j₀ r₀ A.carrier _ _ _ i j r
      (𝟭 A.carrier) hB inferInstance inferInstance inferInstance θ' θ' fun _ => rfl).2 h1
  · choose a ha using fun s : UnitFactor A.carrier =>
      IsAlgClosed.exists_pow_nat_eq (s.anomaly k θ) two_pos
    obtain ⟨Δ, e, _, _, _, _, _, _, _, _, hD, -⟩ := exists_isModularObjectOn K h ha
    exact ⟨_, hD⟩

end FiniteSemisimple

end ModularObject

section FiniteSemisimple

open FinSemisimpleLinCat DeligneSymMonBicat

/-- Example. A modular category `Q` with roots of the anomaly is made of a modular object on a
balanced pseudomonoid. -/
theorem exists_isModularObjectOn_of_rootedCat {k : Type} [Field k] [IsAlgClosed k]
    (V : DeligneSymMonBicat.{0, 0, u} k) (Q : AnomalyRootedModularCat.{0, 0, u} k) :
    ∃ (P : BalancedPseudomonoid V.toSymMonBicat) (D : ModularObjectData V.toSymMonBicat),
      IsModularObjectOn P D ∧ BordismPresentation.Signature.IsRootedCategoryOfData V D Q :=
  let ⟨D, hD, _, h⟩ := BordismPresentation.Signature.exists_data_of_rootedCat V Q
  ⟨balancedPart hD.1, D, ⟨hD, rfl⟩, h⟩

/-- Conversely, each modular object of finite semisimple categories makes its category a modular
category with roots. -/
theorem exists_isRootedCategoryOfData {k : Type} [Field k] [IsAlgClosed k]
    {V : DeligneSymMonBicat.{0, 0, u} k} {P : BalancedPseudomonoid V.toSymMonBicat}
    {D : ModularObjectData V.toSymMonBicat} (h : IsModularObjectOn P D) :
    ∃ Q : AnomalyRootedModularCat.{0, 0, u} k,
      BordismPresentation.Signature.IsRootedCategoryOfData V D Q :=
  BordismPresentation.Signature.exists_rootedCat_of_data V D h.1 h.1.1.2.2.2.1

/-- The 2-cell `t` on the identity of a finite semisimple category acts on the object `x` by the
scalar `a`. -/
def ActsBy {k : Type u} [Field k] {A : FinSemisimpleLinCat.{u, v, u₁} k} (t : 𝟙 A ⟶ 𝟙 A)
    (x : A.carrier) (a : k) : Prop :=
  (NatTrans.app t x : x ⟶ x) = a • 𝟙 x

/-- Example. Let `Q` be a modular category and `p` a square root of the global dimension `p⁺ p⁻` in
each factor.  Then `Q` is, with its twist, a modular object of the finite semisimple categories on
which the anomaly on the cylinder acts by `p⁺ / p`. -/
theorem exists_cylinderAnomaly_actsBy {k : Type u} [Field k] [IsAlgClosed k]
    (V : DeligneSymMonBicat.{u, u, u₁} k) (Q : ModularCat.{u, u, u₁} k)
    (p : UnitFactor Q.carrier → k)
    (hp : ∀ s, p s ^ 2 = s.gaussSum k Q.twist 1 * s.gaussSum k Q.twist (-1)) :
    ∃ D : ModularObjectData V.toSymMonBicat, D.IsModular ∧
      let A : FinSemisimpleLinCat.{u, u, u₁} k := D.obj
      ∃ E : Q.carrier ≌ A.carrier, ∀ s : UnitFactor Q.carrier,
        ActsBy (cylinderAnomaly D) (E.functor.obj s.subobject) (s.gaussSum k Q.twist 1 / p s) := by
  let A := BordismPresentation.ModularObjectOfCategory.ofModularCat Q
  let _ : MonoidalCategory A.carrier := Q.monoidalCategory
  let _ : BraidedCategory A.carrier := Q.braidedCategory
  let _ : RightRigidCategory A.carrier := Q.rightRigidCategory
  have hmf : IsMultifusion k A.carrier := Q.isMultimodular.1
  have : MonoidalPreadditive A.carrier := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k A.carrier := IsMultitensor.monoidalLinear (k := k)
  obtain ⟨K⟩ := DeligneSymMonBicat.nonempty_braidedCells V A
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, -, happ, -⟩ :=
    BordismPresentation.ModularObjectOfCategory.exists_isModular_data K Q.isMultimodular p hp
  exact ⟨_, hD, CategoryTheory.Equivalence.refl, happ⟩

/-- If the unit object of the modular category is simple, the anomaly on the cylinder acts on every
object by the root of the anomaly `p⁺ / p⁻`. -/
theorem cylinderAnomaly_actsBy {k : Type} [Field k] [IsAlgClosed k]
    {V : DeligneSymMonBicat.{0, 0, u} k} {D : ModularObjectData V.toSymMonBicat}
    (hD : D.IsModular) {Q : AnomalyRootedModularCat.{0, 0, u} k}
    (hQ : BordismPresentation.Signature.IsRootedCategoryOfData V D Q)
    (hs : Simple (MonoidalCategoryStruct.tensorUnit Q.carrier)) {a : k} (ha : ∀ s, Q.root s = a) :
    let A : FinSemisimpleLinCat.{0, 0, u} k := D.obj
    ∀ y : A.carrier, ActsBy (cylinderAnomaly D) y a :=
  app_bubble_twist_of_simple hD.1 hQ hs ha

end FiniteSemisimple

open MonoidalCategory
open groupCohomology (mulAbelianCocycles₃)

variable {k : Type u} [Field k]

section Balanced

variable {V : CompletedSymMonBicat k} {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {C' : Type u₂} [Category.{v₂} C'] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [BraidedCategory C']

/-- The equivalence `E` is a braided monoidal equivalence from `C` to the category which the cells
of the data `D` make. -/
def IsCategoryOf (D : ModularObjectData V.toSymMonBicat) (E : C ≌ Ob (k := k) D.obj) : Prop :=
  IsBraidedEquivalenceOf V D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid E

/-- The equivalence `E` carries the twist `θ` to the components of the twist of `D`. -/
def IsTwistOf (D : ModularObjectData V.toSymMonBicat) (E : C ≌ Ob (k := k) D.obj)
    (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ X, E.functor.map (θ.hom.app X) =
    (appIso (k := k) (C := D.obj) (D := D.obj) D.twist (E.functor.obj X)).hom

/-- The data `D` satisfy the relations of the balanced presentation. -/
def IsBalanced {M : SymMonBicat.{w₃, v₃, u₃}} (D : ModularObjectData M) : Prop :=
  Pseudomonoid.PentagonLaw M.monoidal.pentagonator D.mul D.assoc ∧
    Pseudomonoid.TriangleLaw M.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit D.rightUnit ∧
    BalancedPseudomonoid.HexagonLaw M.symmetric.hexagonators D.mul D.assoc D.braid ∧
    BalancedPseudomonoid.HexagonLaw' M.symmetric.hexagonators D.mul D.assoc D.braid ∧
    BalancedPseudomonoid.BalanceLaw M.symmetric.syllepsis D.mul D.braid D.twist ∧
    BalancedPseudomonoid.TwistUnitLaw D.unit D.twist

/-- A representation of the balanced presentation is a balanced braided monoidal category: data make
one exactly if they satisfy the relations. -/
theorem isBalanced_iff (D : ModularObjectData V.toSymMonBicat) :
    IsBalanced D ↔ ∃ (_ : MonoidalCategory (Ob (k := k) D.obj))
      (_ : BraidedCategory (Ob (k := k) D.obj)) (θ : 𝟭 (Ob (k := k) D.obj) ≅ 𝟭 _),
      IsTwist θ ∧ IsTwistOf D CategoryTheory.Equivalence.refl θ ∧
        IsCategoryOf D CategoryTheory.Equivalence.refl := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -⟩
    obtain ⟨i, j, hθ, h⟩ := exists_isBraidedEquivalenceOf_refl V h1 h2 h3 h4
    exact ⟨i, j, NatIso.ofComponents
      (fun x => appIso (k := k) (C := D.obj) (D := D.obj) D.twist x)
      fun f => cellApp_naturality (k := k) (C := D.obj) (D := D.obj) D.twist.hom f,
      fun X Y => hθ D.twist h5 X Y, fun _ => rfl, h⟩
  · rintro ⟨i, j, θ, hθ, ht, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := laws_of_isBraidedEquivalenceOf V h
    exact ⟨h1, h2, h3, h4, twistLaws_of_isBraidedEquivalenceOf V h hθ (t := D.twist) ht⟩

/-- Every balanced braided monoidal linear structure on a Cauchy complete category is made of a
balanced pseudomonoid. -/
theorem exists_isBraidedEquivalenceOf_of_isTwist (V : CompletedSymMonBicat k)
    (A : TwoVect.{u, u, u + 1} k) [MonoidalCategory (Ob A)] [BraidedCategory (Ob A)]
    [MonoidalPreadditive (Ob A)] [MonoidalLinear k (Ob A)] {θ : 𝟭 (Ob A) ≅ 𝟭 (Ob A)}
    (hθ : IsTwist θ) :
    ∃ (P : BalancedPseudomonoid V.toSymMonBicat) (E : Ob A ≌ Ob (k := k) P.carrier),
      IsBraidedEquivalenceOf V P.mul P.one P.assoc P.leftUnit P.rightUnit P.braid E ∧
        ∀ X, E.functor.map (θ.hom.app X) =
          (appIso (k := k) (C := P.carrier) (D := P.carrier) P.twist (E.functor.obj X)).hom :=
  exists_balancedPseudomonoid V A hθ

/-- Uniqueness: two braided monoidal categories made of the same data are braided monoidally
equivalent. -/
theorem nonempty_braided_of_isCategoryOf {D : ModularObjectData V.toSymMonBicat}
    {E : C ≌ Ob (k := k) D.obj} {E' : C' ≌ Ob (k := k) D.obj} (h : IsCategoryOf D E)
    (h' : IsCategoryOf D E') : Nonempty (E'.trans E.symm).functor.Braided :=
  nonempty_braided_trans_symm V h h'

/-- Comparison: for finite semisimple categories the relation is the one for the Deligne product. -/
theorem isBraidedEquivalenceOf_restriction [IsAlgClosed k] {V : CompletedSymMonBicat k}
    (D : ModularObjectData (restriction V).toSymMonBicat) (C : Type (u + 1)) [Category.{u} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    let A : SemisimpleLinCat k := D.obj
    ∀ E : C ≌ A.carrier,
      IsBraidedEquivalenceOf V (A := incl A) (inclHom D.mul) (inclHom D.unit) (inclIso D.assoc)
        (inclIso D.leftUnit) (inclIso D.rightUnit) (inclIso D.braid) E ↔
      (restriction V).IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
        E :=
  fun _ => Iff.rfl

end Balanced

section Semion

attribute [local instance] monoidalOfModularCat braidedOfModularCat

/-- Example: the semion category is the braided category of cells in `2Vect_ℂ`. -/
theorem semion_exists_isBraidedEquivalenceOf (V : CompletedSymMonBicat ℂ) {a : ℂ}
    (ha : a ^ 2 = Complex.I) :
    ∃ K : ModularCells (semionRooted ha).toModularCat V,
      IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r K.c
        (CategoryTheory.Equivalence.refl (C := (semionRooted ha).carrier)) :=
  (nonempty_modularCells _ V).elim fun K => ⟨K, K.isBraidedEquivalenceOf_refl⟩

end Semion

section SuperVectorSpaces

open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

attribute [local instance] monoidalSVec braidedSVec

/-- Example: super vector spaces are the braided category of cells in `2Vect_ℂ`. -/
theorem sVec_exists_isBraidedEquivalenceOf (V : CompletedSymMonBicat ℂ) :
    ∃ K : SuperCells V,
      IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r K.c
        (CategoryTheory.Equivalence.refl (C := SVecFD)) :=
  (nonempty_superCells V).elim fun K => ⟨K, K.isBraidedEquivalenceOf_refl⟩

/-- Non-example: the cells of super vector spaces with the negated braiding 2-cell, the same
product, unit, associator and unitors, are not those of super vector spaces: no equivalence is
braided for them.  The double braiding of the two is the same. -/
theorem not_isBraidedEquivalenceOf_neg_braiding (V : CompletedSymMonBicat ℂ)
    (K : SuperCells V) (E : SVecFD ≌ Ob sVec) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r (scaleCell (-1) K.c) E :=
  not_isBraidedEquivalenceOf_scaled_braiding (A := sVec) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- Non-example: the cells of super vector spaces with the negated associator 2-cell are not those
of super vector spaces: no equivalence is monoidal for them. -/
theorem not_isBraidedEquivalenceOf_neg_associator (V : CompletedSymMonBicat ℂ)
    (K : SuperCells V) (E : SVecFD ≌ Ob sVec) :
    ¬ IsBraidedEquivalenceOf V K.m K.e (scaleCell (-1) K.α) K.l K.r K.c E :=
  not_isBraidedEquivalenceOf_scaled_associator (A := sVec) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- Non-example: the cells of super vector spaces with the negated left unit 2-cell are not those of
super vector spaces: the left unitor is read from that cell. -/
theorem not_isBraidedEquivalenceOf_neg_leftUnitor (V : CompletedSymMonBicat ℂ)
    (K : SuperCells V) (E : SVecFD ≌ Ob sVec) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α (scaleCell (-1) K.l) K.r K.c E :=
  not_isBraidedEquivalenceOf_scaled_leftUnitor (A := sVec) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- Non-example: the cells of super vector spaces with the negated right unit 2-cell are not those
of super vector spaces: the right unitor is read from that cell. -/
theorem not_isBraidedEquivalenceOf_neg_rightUnitor (V : CompletedSymMonBicat ℂ)
    (K : SuperCells V) (E : SVecFD ≌ Ob sVec) :
    ¬ IsBraidedEquivalenceOf V K.m K.e K.α K.l (scaleCell (-1) K.r) K.c E :=
  not_isBraidedEquivalenceOf_scaled_rightUnitor (A := sVec) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- Non-example: the representations of `ℤ/2`, monoidally equivalent to super vector spaces, are not
braided monoidally equivalent to the category which the cells of super vector spaces give. -/
theorem not_isBraidedEquivalenceOf_repZ2 (V : CompletedSymMonBicat ℂ) (K : SuperCells V)
    (E : RepZ2FD ≌ Ob sVec) : ¬ IsBraidedEquivalenceOf V K.m K.e K.α K.l K.r K.c E := fun h => by
  obtain ⟨_, _, τ, u₀, _, _, _, _, hbraid⟩ := h
  let x : SVecFD := E.functor.obj RepZ2FD.odd
  have hb : (β_ x x).hom = 𝟙 _ := by
    refine (braidObj_self_eq_id_iff K x).1 ?_
    rw [← cancel_epi (τ RepZ2FD.odd RepZ2FD.odd).hom, Category.comp_id, ← hbraid,
      RepZ2FD.braiding_odd, E.functor.map_id, Category.id_comp]
  have hx : Simple x := by
    have hi : Simple (E.inverse.obj x) :=
      have : Simple ((𝟭 RepZ2FD).obj RepZ2FD.odd) :=
        GMat.simple_simpleObj (σ := trivialSign) _
      Simple.of_iso (E.unitIso.app RepZ2FD.odd).symm
    exact E.inverse.simple_of_simple_obj _
  obtain ⟨g, ⟨i⟩⟩ := GMat.exists_iso_simpleObj x
  have hg : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  rcases hg g with rfl | rfl
  · let j : E.functor.obj RepZ2FD.odd ≅ E.functor.obj (𝟙_ RepZ2FD) := i ≪≫ K.ν ≪≫ u₀.symm
    have hd := GMat.deg_eq_of_iso (E.functor.preimageIso j) PUnit.unit PUnit.unit
    exact absurd hd (by decide : (1 : ZMod 2) ≠ 0)
  · exact SVecFD.braiding_odd_ne_id (braiding_self_of_iso (A := sVec) i.symm hb)

end SuperVectorSpaces

section Value

/-- Two 1-cells of `2Vect_k` which are inverse up to isomorphism are a linear equivalence of
categories. -/
theorem exists_linear_equivalence {C D : TwoVect.{u, u, u + 1} k} {F : C ⟶ D} {G : D ⟶ C}
    (i : 𝟙 C ≅ F ≫ G) (j : G ≫ F ≅ 𝟙 D) :
    ∃ E : Ob C ≌ Ob D, E.functor.Additive ∧ E.functor.Linear k :=
  ⟨CategoryTheory.Equivalence.mk (linFunctor F) (linFunctor G)
      (NatIso.ofComponents (appIso i) fun f => i.hom.hom.toNatTrans.naturality f)
      (NatIso.ofComponents (appIso j) fun f => j.hom.hom.toNatTrans.naturality f),
    inferInstanceAs (linFunctor F).Additive, inferInstanceAs ((linFunctor F).Linear k)⟩

/-- A completed tensor product followed by a linear equivalence is a completed tensor product. -/
theorem isKaroubiDeligneProduct_comp {C D E E' : TwoVect.{u, u, u + 1} k}
    {T : Ob C × Ob D ⥤ Ob E} (h : IsKaroubiDeligneProduct k T) (e : Bicategory.Equivalence E E') :
    IsKaroubiDeligneProduct k (T ⋙ linFunctor e.hom) := by
  let F := equivalenceOfCell e
  have : (linFunctor e.hom).IsEquivalence := F.isEquivalence_functor
  refine ⟨(toLinCat E').isCauchyComplete.toHasFiniteBiproducts,
    (toLinCat E').isCauchyComplete.toIsIdempotentComplete, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨t, ht⟩ := h.exists_homEquiv X X' Y Y'
    refine ⟨t.trans (LinearEquiv.ofBijective ((linFunctor e.hom).mapLinearMap k)
      ⟨(linFunctor e.hom).map_injective, (linFunctor e.hom).map_surjective⟩), fun f g => ?_⟩
    exact congrArg (linFunctor e.hom).map (ht f g)
  · obtain ⟨n, X, Y, into, back, hs⟩ := h.exists_retract ((linFunctor e.hom).objPreimage Z)
    let i := (linFunctor e.hom).objObjPreimageIso Z
    refine ⟨n, X, Y, fun j => i.inv ≫ (linFunctor e.hom).map (into j),
      fun j => (linFunctor e.hom).map (back j) ≫ i.hom, ?_⟩
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Functor.map_comp_assoc]
    rw [← Preadditive.sum_comp, ← Functor.map_sum, hs, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]

variable {V : CompletedSymMonBicat k} {M : SymMonBicat.{w₃, v₃, u₃}}

/-- The value of a tensor product, the disjoint union for a field theory, is the completed tensor
product of the values. -/
theorem exists_isKaroubiDeligneProduct_value
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (a b : M.carrier) :
    ∃ T : (value V Z a).carrier × (value V Z b).carrier ⥤
        (value V Z (M.monoidal.tensorObj a b)).carrier,
      IsKaroubiDeligneProduct k T :=
  ⟨_, isKaroubiDeligneProduct_comp (V.box.isCompletedProduct (Z.obj a) (Z.obj b))
    (Z.χ.appEquivalence (a, b))⟩

/-- The functor from the unit category to finite-dimensional vector spaces which sends `z` to the
space of morphisms from the generator to `z`. -/
def unitCatFunctor (V : CompletedSymMonBicat k) :
    Ob V.monoidal.tensorUnit.unit ⥤ FGModuleCat.{u} k :=
  ObjectProperty.lift _ ((linearCoyoneda k _).obj (.op V.unitObj)) fun z =>
    (V.finite_hom_unitObj z).1

instance : (unitCatFunctor V).Additive := ⟨fun {_ _ f g} => by
  ext v
  exact Preadditive.comp_add _ _ _ v f g⟩

instance : (unitCatFunctor V).Linear k := ⟨fun {_ _} f a => by
  ext v
  exact Linear.comp_smul _ _ _ v a f⟩

instance : (unitCatFunctor V).IsEquivalence where
  faithful := ⟨fun {z z'} f g h => (V.bijective_rightComp_unitObj z z').1 <|
    LinearMap.ext fun v => congrArg (fun φ : (unitCatFunctor V).obj z ⟶ _ => φ.hom.hom v) h⟩
  full := ⟨fun {z z'} φ => by
    obtain ⟨f, hf⟩ := (V.bijective_rightComp_unitObj z z').2 φ.hom.hom
    exact ⟨f, ObjectProperty.hom_ext _ (ModuleCat.hom_ext hf)⟩⟩
  essSurj := ⟨fun M => by
    obtain ⟨z, hz⟩ := V.exists_finrank_unitObj_hom (Module.finrank k M)
    have := (V.finite_hom_unitObj z).1
    exact ⟨z, ⟨(LinearEquiv.ofFinrankEq (V.unitObj ⟶ z) M hz).toFGModuleCatIso⟩⟩⟩

/-- Equivalent field theories have equivalent values. -/
theorem exists_value_equivalence
    {Z Z' : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
    (h : Z.IsEquivalentTo Z') (a : M.carrier) :
    ∃ E : (value V Z a).carrier ≌ (value V Z' a).carrier,
      E.functor.Additive ∧ E.functor.Linear k :=
  (h.nonempty_equivalence a).elim fun e => exists_linear_equivalence e.unit e.counit

/-- Equivalent objects, for instance diffeomorphic closed 1-manifolds, have equivalent values. -/
theorem exists_value_equivalence_of_equivalence
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    {a b : M.carrier} (e : Bicategory.Equivalence a b) :
    ∃ E : (value V Z a).carrier ≌ (value V Z b).carrier,
      E.functor.Additive ∧ E.functor.Linear k := by
  let i : 𝟙 (Z.obj a) ≅ Z.map e.hom ≫ Z.map e.inv :=
    (Z.mapId a).symm ≪≫ Z.map₂Iso e.unit ≪≫ Z.mapComp e.hom e.inv
  let j : Z.map e.inv ≫ Z.map e.hom ≅ 𝟙 (Z.obj b) :=
    (Z.mapComp e.inv e.hom).symm ≪≫ Z.map₂Iso e.counit ≪≫ Z.mapId b
  exact exists_linear_equivalence i j

/-- A linear category equivalent to the unit category is that of finite-dimensional vector
spaces. -/
theorem exists_equivalence_fgModuleCat {C : TwoVect.{u, u, u + 1} k}
    (e : Bicategory.Equivalence V.monoidal.tensorUnit.unit C) :
    ∃ E : Ob C ≌ FGModuleCat.{u} k, E.functor.Additive ∧ E.functor.Linear k :=
  ⟨(equivalenceOfCell e).symm.trans (unitCatFunctor V).asEquivalence,
    inferInstanceAs (linFunctor e.inv ⋙ unitCatFunctor V).Additive,
    inferInstanceAs ((linFunctor e.inv ⋙ unitCatFunctor V).Linear k)⟩

/-- The value of the unit object, the empty 1-manifold for a field theory, is the category of
finite-dimensional vector spaces. -/
theorem exists_value_unit_equivalence
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) :
    ∃ E : (value V Z M.monoidal.tensorUnit.unit).carrier ≌ FGModuleCat.{u} k,
      E.functor.Additive ∧ E.functor.Linear k :=
  exists_equivalence_fgModuleCat Z.ι

/-- The value at the object of a balanced pseudomonoid, for a field theory the circle, is a balanced
braided monoidal category for the images of the cells, with the components of the image of the twist
as twist. -/
theorem exists_isTwist_value (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (P : BalancedPseudomonoid M) :
    ∃ (_ : MonoidalCategory (value V Z P.carrier).carrier)
      (_ : BraidedCategory (value V Z P.carrier).carrier)
      (θ : 𝟭 (value V Z P.carrier).carrier ≅ 𝟭 _),
      IsTwist θ ∧ (∀ x, θ.app x = appIso (Z.mapTwist P.twist) x) ∧
        IsBraidedEquivalenceOfImage V Z P
          (CategoryTheory.Equivalence.refl (C := (value V Z P.carrier).carrier)) :=
  exists_isTwist_isBraidedEquivalenceOfImage_refl V Z P

end Value

section ModularCategoryOf

open FinSemisimpleLinCat DeligneSymMonBicat BordismPresentation.Signature

section

variable [IsAlgClosed k] {V : CompletedSymMonBicat k} {M : SymMonBicat.{w₃, v₃, u₃}}
  {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat} {D : ModularObjectData M}

/-- Invariance: with the modular category `Q` with roots every equivalent one is associated to the
homomorphism. -/
theorem isModularCategoryOf_of_isEquivalent {Q : AnomalyRootedModularCat.{u, v₁, u₁} k}
    {Q' : AnomalyRootedModularCat.{u, v₂, u₂} k} (hQ : Q'.IsEquivalent Q)
    (h : IsModularCategoryOf V Z D Q) : IsModularCategoryOf V Z D Q' :=
  let ⟨hD, _, x, hE, hx, h⟩ := h
  let ⟨E', hE', h'⟩ := exists_carriesTwistAndRoots_of_isEquivalent hQ hE h
  ⟨hD, E', x, hE', hx, h'⟩

/-- Uniqueness: two modular categories with roots associated to one homomorphism are equivalent, by
a braided equivalence which preserves the twists and the roots. -/
theorem isEquivalent_of_isModularCategoryOf {Q : AnomalyRootedModularCat.{u, v₁, u₁} k}
    {Q' : AnomalyRootedModularCat.{u, v₂, u₂} k} (h : IsModularCategoryOf V Z D Q)
    (h' : IsModularCategoryOf V Z D Q') : Q'.IsEquivalent Q := by
  obtain ⟨_, E, x, hE, hx, h⟩ := h
  obtain ⟨_, E', x', hE', hx', h'⟩ := h'
  obtain rfl : x = x' := Iso.ext (hx.trans hx'.symm)
  exact isEquivalent_of_carriesTwistAndRoots hE h hE' h'

/-- Comparison: for a homomorphism `Z` whose values are finite semisimple, the modular category with
its twist is the balanced category of the image of the circle under the homomorphism `Z₀` to the
finite semisimple categories with the same values. -/
theorem isBalancedCategoryOfImage_of_isModularCategoryOf
    (hZ : ∀ a, IsFiniteSemisimpleCategory (value V Z a).carrier k)
    {Q : AnomalyRootedModularCat.{u, u, u + 1} k} (h : IsModularCategoryOf V Z D Q) :
    ∃ (Z₀ : SymmetricMonoidalHomomorphism M (restriction V).toSymMonBicat) (hD : D.IsModular),
      (sameCells V).Homomorphism Z₀ Z ∧
        (restriction V).IsBalancedCategoryOfImage Z₀ (balancedPart hD.1) Q.carrier Q.twist := by
  obtain ⟨Z₀, hZ₀⟩ := exists_restriction V Z hZ
  obtain ⟨hD, -⟩ := id h
  obtain ⟨x, E, -, hE, hθ, -⟩ := (isModularCategoryOf_iff V Q hZ₀ hD).1 h
  obtain ⟨hadd, hlin, -⟩ := id hE
  exact ⟨Z₀, hD, hZ₀, Q.isMultimodular.2.1.1, E, hadd, hlin, hE, hθ⟩

end

/-- Non-example: where the semion with the root `a` is associated to a homomorphism, the one with
the root `-a` is not. -/
theorem not_isModularCategoryOf_semion_neg {V : CompletedSymMonBicat ℂ}
    {M : SymMonBicat.{w₃, v₃, u₃}} {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
    {D : ModularObjectData M} {a b : ℂ} (ha : a ^ 2 = Complex.I) (hb : b ^ 2 = Complex.I)
    (hab : b = -a) (h : IsModularCategoryOf V Z D (semionRooted ha)) :
    ¬ IsModularCategoryOf V Z D (semionRooted hb) := fun h' => by
  have := VecG.isModular_semion.1.1
  have hu := IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  have hsa : Simple (𝟙_ (semionRooted ha).carrier) := hu
  have hsb : Simple (𝟙_ (semionRooted hb).carrier) := hu
  have e := isEquivalent_of_isModularCategoryOf h h'
  rw [AnomalyRootedModularCat.isEquivalent_iff_of_simple_unit] at e
  have hb₀ : b = a := e.2
  have h₀ : a = 0 := by linear_combination (1 / 2 : ℂ) * (hab - hb₀)
  rw [h₀] at ha
  simpa using congrArg Complex.im ha

variable {k : Type} [Field k]

/-- Examples: to the inclusion of the finite semisimple categories into `2Vect_k` every modular
object associates a modular category with roots, and every modular category with roots is associated
to it by a modular object. -/
theorem exists_forall_isModularCategoryOf [IsAlgClosed k] (V : CompletedSymMonBicat k) :
    ∃ Z : SymmetricMonoidalHomomorphism (restriction V).toSymMonBicat V.toSymMonBicat,
      (∀ D, D.IsModular → ∃ Q : AnomalyRootedModularCat.{0, 0, 1} k, IsModularCategoryOf V Z D Q) ∧
        ∀ Q : AnomalyRootedModularCat.{0, 0, 1} k, ∃ D, IsModularCategoryOf V Z D Q := by
  obtain ⟨Z, hZ⟩ := exists_extension V (SymMonBicat.idHom (restriction V).toSymMonBicat)
  refine ⟨Z, fun D hD => ?_, fun Q => ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_rootedCat_of_data (restriction V) D hD hD.1.2.2.2.1
    exact ⟨Q, isModularCategoryOf_of_data hZ hD hQ⟩
  · obtain ⟨D, hD, -, hQ⟩ := exists_data_of_rootedCat (restriction V) Q
    exact ⟨D, isModularCategoryOf_of_data hZ hD hQ⟩

/-- Example: every modular category with roots is associated to a homomorphism. -/
theorem exists_isModularCategoryOf [IsAlgClosed k] (V : CompletedSymMonBicat k)
    (Q : AnomalyRootedModularCat.{0, 0, 1} k) :
    ∃ (Z : SymmetricMonoidalHomomorphism (restriction V).toSymMonBicat V.toSymMonBicat)
      (D : ModularObjectData (restriction V).toSymMonBicat), IsModularCategoryOf V Z D Q :=
  let ⟨Z, _, h⟩ := exists_forall_isModularCategoryOf V
  ⟨Z, h Q⟩

/-- Example: the semion with the root `a` of its anomaly `i` is associated to a homomorphism.  In its
value the image of the twist is `i` on a simple object, and the image of the anomaly on the cylinder
is `a` on every object. -/
theorem exists_isModularCategoryOf_semion (V : CompletedSymMonBicat ℂ) {a : ℂ}
    (ha : a ^ 2 = Complex.I) :
    ∃ (M : SymMonBicat.{1, 1, 2}) (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
      (D : ModularObjectData M), IsModularCategoryOf V Z D (semionRooted ha) ∧
        (∃ x : (value V Z D.obj).carrier, Simple x ∧
          (appIso (Z.mapTwist D.twist) x).hom = Complex.I • 𝟙 x) ∧
        ∃ w : 𝟙 D.obj ≅ 𝟙 D.obj, w.hom = cylinderAnomaly D ∧
          ∀ x : (value V Z D.obj).carrier, (appIso (Z.mapTwist w) x).hom = a • 𝟙 x := by
  have := VecG.isModular_semion.1.1
  have hs : Simple (𝟙_ (semionRooted ha).carrier) :=
    IsFusion.simple_unit ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))
  obtain ⟨M, Z, D, E, w, h, hadd, hlin, hθ, hw, hx⟩ := exists_value_of_simple V hs fun _ => rfl
  obtain ⟨X, hX, ht⟩ := exists_semionTwist_eq_I ha
  refine ⟨M, Z, D, h, ⟨E.functor.obj X, simple_obj E.functor X, (hθ X).symm.trans ?_⟩, w, hw, hx⟩
  rw [ht]
  exact (hlin.map_smul _ _).trans (congrArg (Complex.I • ·) (E.functor.map_id X))

/-- The value on the circle, or on another modular object, is the modular category associated to the
homomorphism. -/
theorem exists_value_equivalence_of_isModularCategoryOf [IsAlgClosed k]
    {V : CompletedSymMonBicat k} {M : SymMonBicat.{w₃, v₃, u₃}}
    {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat} {D : ModularObjectData M}
    {Q : AnomalyRootedModularCat.{0, v₁, u₁} k} (h : IsModularCategoryOf V Z D Q) :
    ∃ E : Q.carrier ≌ (value V Z D.obj).carrier, E.functor.Additive ∧ E.functor.Linear k :=
  let ⟨_, E, _, ⟨hadd, hlin, _⟩, _⟩ := h
  ⟨E, hadd, hlin⟩

/-- Examples: every modular category is the value of a homomorphism on a modular object. -/
theorem exists_value_equivalence_modularCat [IsAlgClosed k] (V : CompletedSymMonBicat k)
    (Q : AnomalyRootedModularCat.{0, 0, 1} k) :
    ∃ (Z : SymmetricMonoidalHomomorphism (restriction V).toSymMonBicat V.toSymMonBicat)
      (D : ModularObjectData (restriction V).toSymMonBicat), D.IsModular ∧
        ∃ E : Q.carrier ≌ (value V Z D.obj).carrier, E.functor.Additive ∧ E.functor.Linear k :=
  let ⟨Z, D, hQ⟩ := exists_isModularCategoryOf V Q
  ⟨Z, D, hQ.1, exists_value_equivalence_of_isModularCategoryOf hQ⟩

end ModularCategoryOf

end FurtherTheorems.CauchyTarget.Sanity

end
