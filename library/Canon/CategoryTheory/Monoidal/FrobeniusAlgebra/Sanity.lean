import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Models.HalfTracePair
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.FrobeniusAlgebraIn

open MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj TensorProduct

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit object `𝟙` is a Frobenius algebra, with `v = v′ = id`, `w′ = λ` and `w = λ⁻¹`. -/
def tensorUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] : FrobeniusAlgebraIn C where
  Q := 𝟙_ C
  v := 𝟙 _
  v' := 𝟙 _
  w := (λ_ (𝟙_ C)).inv
  w' := (λ_ (𝟙_ C)).hom
  frobenius := ⟨by monoidal_coherence, by monoidal_coherence⟩
  counit := ⟨by monoidal_coherence, by monoidal_coherence⟩
  unit := ⟨by monoidal_coherence, by monoidal_coherence⟩
  coassoc := by monoidal_coherence
  assoc := by monoidal_coherence

/-- The Frobenius object of the library with the data of a Frobenius algebra: `μ = w′`, `η = v`,
`Δ = w`, `ε = v′`. -/
def toFrob (A : FrobeniusAlgebraIn C) : Frob.Obj C :=
  letI : FrobeniusObj A.Q :=
    { one := A.v
      mul := A.w'
      one_mul := A.unit.1
      mul_one := A.unit.2
      mul_assoc := A.assoc
      counit := A.v'
      comul := A.w
      counit_comul := A.counit.1
      comul_counit := A.counit.2
      comul_assoc := A.coassoc.symm
      mul_comul := A.frobenius.2
      mul_comul' := A.frobenius.1.symm }
  ⟨A.Q⟩

/-- The Frobenius algebra `(X, η, ε, Δ, μ)` of a Frobenius object of the library. -/
def ofFrob (X : Frob.Obj C) : FrobeniusAlgebraIn C where
  Q := X.X
  v := η[X.X]
  v' := ε[X.X]
  w := Δ[X.X]
  w' := μ[X.X]
  frobenius := ⟨(FrobeniusObj.mul_comul' X.X).symm, FrobeniusObj.mul_comul X.X⟩
  counit := ⟨ComonObj.counit_comul X.X, ComonObj.comul_counit X.X⟩
  unit := ⟨MonObj.one_mul X.X, MonObj.mul_one X.X⟩
  coassoc := (ComonObj.comul_assoc X.X).symm
  assoc := MonObj.mul_assoc X.X

/-- Frobenius algebras are the Frobenius objects of the library: passing to the Frobenius object
and back gives the same quintuple. -/
theorem ofFrob_toFrob (A : FrobeniusAlgebraIn C) : ofFrob (toFrob A) = A :=
  rfl

/-- Frobenius algebras are the Frobenius objects of the library: passing to the quintuple and
back gives the same Frobenius object. -/
theorem toFrob_ofFrob (X : Frob.Obj C) : toFrob (ofFrob X) = X :=
  rfl

/-- The comultiplication is multiplication with the element `w ∘ v` of `Q ⊗ Q`:
`w = (w′ ⊗ id) ∘ (id ⊗ (w ∘ v))`. -/
theorem w_eq (A : FrobeniusAlgebraIn C) :
    A.w = (ρ_ A.Q).inv ≫ A.Q ◁ (A.v ≫ A.w) ≫ (α_ A.Q A.Q A.Q).inv ≫ A.w' ▷ A.Q := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, A.frobenius.1, ← Category.assoc,
    ← Category.assoc, Category.assoc _ _ A.w', A.unit.2, Iso.inv_hom_id, Category.id_comp]

/-- In the cartesian monoidal category of types only a one-point type carries a Frobenius
algebra. -/
theorem subsingleton_of_type (A : FrobeniusAlgebraIn (Type u)) : Subsingleton A.Q := by
  have h1 : ∀ a : A.Q, (A.w a).2 = a := fun a ↦ by
    have h := congrArg (fun p : PUnit × A.Q ↦ p.2) (ConcreteCategory.congr_hom A.counit.1 a)
    exact h
  have h2 : ∀ a : A.Q, (A.w a).1 = a := fun a ↦ by
    have h := congrArg (fun p : A.Q × PUnit ↦ p.1) (ConcreteCategory.congr_hom A.counit.2 a)
    exact h
  refine ⟨fun a b ↦ ?_⟩
  have h3 := congrArg (fun p : A.Q × A.Q ↦ p.2)
    (ConcreteCategory.congr_hom A.frobenius.1 ((a, b) : A.Q × A.Q))
  have h4 := congrArg (fun p : A.Q × A.Q ↦ p.1)
    (ConcreteCategory.congr_hom A.frobenius.2 ((a, b) : A.Q × A.Q))
  have h5 : (A.w b).2 = (A.w (A.w' (a, b))).2 := h3
  have h6 : (A.w (A.w' (a, b))).1 = (A.w a).1 := h4
  rw [h1, h1] at h5
  rw [h2, h2] at h6
  exact h6.symm.trans h5.symm

/-- A Frobenius algebra is its own dual, on both sides: `w ∘ v : 𝟙 ⟶ Q ⊗ Q` and
`v′ ∘ w′ : Q ⊗ Q ⟶ 𝟙` satisfy the two zigzag identities. -/
@[instance_reducible]
def exactPairing (A : FrobeniusAlgebraIn C) : ExactPairing A.Q A.Q where
  coevaluation' := A.v ≫ A.w
  evaluation' := A.w' ≫ A.v'
  coevaluation_evaluation' :=
    calc A.Q ◁ (A.v ≫ A.w) ≫ (α_ A.Q A.Q A.Q).inv ≫ (A.w' ≫ A.v') ▷ A.Q
        = A.Q ◁ A.v ≫ (A.Q ◁ A.w ≫ (α_ A.Q A.Q A.Q).inv ≫ A.w' ▷ A.Q) ≫ A.v' ▷ A.Q := by
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (A.Q ◁ A.v ≫ A.w') ≫ A.w ≫ A.v' ▷ A.Q := by
          rw [A.frobenius.1, Category.assoc, Category.assoc]
      _ = (ρ_ A.Q).hom ≫ (λ_ A.Q).inv := by rw [A.unit.2, A.counit.1]
  evaluation_coevaluation' :=
    calc (A.v ≫ A.w) ▷ A.Q ≫ (α_ A.Q A.Q A.Q).hom ≫ A.Q ◁ (A.w' ≫ A.v')
        = A.v ▷ A.Q ≫ (A.w ▷ A.Q ≫ (α_ A.Q A.Q A.Q).hom ≫ A.Q ◁ A.w') ≫ A.Q ◁ A.v' := by
          simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (A.v ▷ A.Q ≫ A.w') ≫ A.w ≫ A.Q ◁ A.v' := by
          rw [← A.frobenius.2, Category.assoc, Category.assoc]
      _ = (λ_ A.Q).hom ≫ (ρ_ A.Q).inv := by rw [A.unit.1, A.counit.2]

/-- The pairing of the self-duality of a Frobenius algebra is `v′ ∘ w′`. -/
theorem exactPairing_evaluation (A : FrobeniusAlgebraIn C) :
    (exactPairing A).evaluation' = A.w' ≫ A.v' :=
  rfl

/-- No Frobenius algebra in the category of types has the underlying object `Bool`; so
`(Bool, ∧, true)` with the diagonal, a monoid and a comonoid, is not one. -/
theorem not_exists_bool : ¬ ∃ A : FrobeniusAlgebraIn Type, A.Q = Bool := by
  rintro ⟨A, h⟩
  have hs := subsingleton_of_type A
  rw [h] at hs
  exact absurd (hs.elim true false) (by decide)

section Strict

attribute [local instance] endofunctorMonoidalCategory

variable {D : Type u} [Category.{v} D]

/-- The source's setting, a strict monoidal category: in the category of endofunctors of a
category `D`, with composition as tensor product, a Frobenius algebra satisfies the five
conditions as the source prints them, with no associator or unitor. -/
theorem endofunctor_conditions (A : FrobeniusAlgebraIn (D ⥤ D)) :
    ((A.w ≫ A.w ▷ A.Q : A.Q ⟶ A.Q ⋙ A.Q ⋙ A.Q) = A.w ≫ A.Q ◁ A.w) ∧
    ((A.w' ▷ A.Q ≫ A.w' : A.Q ⋙ A.Q ⋙ A.Q ⟶ A.Q) = A.Q ◁ A.w' ≫ A.w') ∧
    ((A.w ≫ A.v' ▷ A.Q : A.Q ⟶ A.Q) = 𝟙 A.Q) ∧ ((A.w ≫ A.Q ◁ A.v' : A.Q ⟶ A.Q) = 𝟙 A.Q) ∧
    ((A.v ▷ A.Q ≫ A.w' : A.Q ⟶ A.Q) = 𝟙 A.Q) ∧ ((A.Q ◁ A.v ≫ A.w' : A.Q ⟶ A.Q) = 𝟙 A.Q) ∧
    ((A.Q ◁ A.w ≫ A.w' ▷ A.Q : A.Q ⋙ A.Q ⟶ A.Q ⋙ A.Q) = A.w' ≫ A.w) ∧
    ((A.w' ≫ A.w : A.Q ⋙ A.Q ⟶ A.Q ⋙ A.Q) = A.w ▷ A.Q ≫ A.Q ◁ A.w') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext X
    simpa using congrArg (fun t => t.app X) A.coassoc
  · ext X
    simpa using congrArg (fun t => t.app X) A.assoc
  · ext X
    simpa using congrArg (fun t => t.app X) A.counit.1
  · ext X
    simpa using congrArg (fun t => t.app X) A.counit.2
  · ext X
    simpa using congrArg (fun t => t.app X) A.unit.1
  · ext X
    simpa using congrArg (fun t => t.app X) A.unit.2
  · ext X
    simpa using congrArg (fun t => t.app X) A.frobenius.1
  · ext X
    simpa using congrArg (fun t => t.app X) A.frobenius.2

/-- Conversely, in the strict monoidal category of endofunctors a quintuple satisfying the five
conditions as the source prints them is a Frobenius algebra. -/
def ofEndofunctor (Q : D ⥤ D) (v : 𝟙_ (D ⥤ D) ⟶ Q) (v' : Q ⟶ 𝟙_ (D ⥤ D)) (w : Q ⟶ Q ⊗ Q)
    (w' : Q ⊗ Q ⟶ Q)
    (coassoc : (w ≫ w ▷ Q : Q ⟶ Q ⋙ Q ⋙ Q) = w ≫ Q ◁ w)
    (assoc : (w' ▷ Q ≫ w' : Q ⋙ Q ⋙ Q ⟶ Q) = Q ◁ w' ≫ w')
    (counit : (w ≫ v' ▷ Q : Q ⟶ Q) = 𝟙 Q ∧ (w ≫ Q ◁ v' : Q ⟶ Q) = 𝟙 Q)
    (unit : (v ▷ Q ≫ w' : Q ⟶ Q) = 𝟙 Q ∧ (Q ◁ v ≫ w' : Q ⟶ Q) = 𝟙 Q)
    (frobenius : (Q ◁ w ≫ w' ▷ Q : Q ⋙ Q ⟶ Q ⋙ Q) = w' ≫ w ∧
      (w' ≫ w : Q ⋙ Q ⟶ Q ⋙ Q) = w ▷ Q ≫ Q ◁ w') :
    FrobeniusAlgebraIn (D ⥤ D) where
  Q := Q
  v := v
  v' := v'
  w := w
  w' := w'
  frobenius := by
    constructor
    · ext X
      simpa using congrArg (fun t => t.app X) frobenius.1
    · ext X
      simpa using congrArg (fun t => t.app X) frobenius.2
  counit := by
    constructor
    · ext X
      simpa using congrArg (fun t => t.app X) counit.1
    · ext X
      simpa using congrArg (fun t => t.app X) counit.2
  unit := by
    constructor
    · ext X
      simpa using congrArg (fun t => t.app X) unit.1
    · ext X
      simpa using congrArg (fun t => t.app X) unit.2
  coassoc := by
    ext X
    simpa using congrArg (fun t => t.app X) coassoc
  assoc := by
    ext X
    simpa using congrArg (fun t => t.app X) assoc

/-- The source's example of a 1-morphism with a two-sided dual, in the 2-category of categories:
a functor `F : D ⥤ E` with a functor `G : E ⥤ D` that is both its right adjoint and its left
adjoint. The composite `F ⋙ G` is a Frobenius algebra in the endofunctors of `D`: `v` is the
unit of `F ⊣ G`, `w′` is induced by its counit, `v′` is the counit of `G ⊣ F` and `w` is induced
by its unit. With the two adjunctions exchanged the same construction gives the Frobenius algebra
`G ⋙ F` in the endofunctors of `E`. -/
def ofAdjunctions {E : Type u} [Category.{v} E] {F : D ⥤ E} {G : E ⥤ D} (adj₁ : F ⊣ G)
    (adj₂ : G ⊣ F) : FrobeniusAlgebraIn (D ⥤ D) :=
  ofEndofunctor (F ⋙ G) adj₁.unit adj₂.counit
    { app := fun X => G.map (adj₂.unit.app (F.obj X))
      naturality := fun X Y f => by
        change G.map (F.map f) ≫ G.map _ = G.map _ ≫ G.map (F.map (G.map (F.map f)))
        rw [← G.map_comp, ← G.map_comp]
        exact congrArg G.map (adj₂.unit.naturality (F.map f)) }
    { app := fun X => G.map (adj₁.counit.app (F.obj X))
      naturality := fun X Y f => by
        change G.map (F.map (G.map (F.map f))) ≫ G.map _ = G.map _ ≫ G.map (F.map f)
        rw [← G.map_comp, ← G.map_comp]
        exact congrArg G.map (adj₁.counit.naturality (F.map f)) }
    (by
      ext X
      change G.map _ ≫ G.map (F.map (G.map _)) = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (adj₂.unit.naturality (adj₂.unit.app (F.obj X))).symm)
    (by
      ext X
      change G.map (F.map (G.map _)) ≫ G.map _ = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (adj₁.counit.naturality (adj₁.counit.app (F.obj X))))
    ⟨by
      ext X
      change G.map _ ≫ G.map (F.map _) = 𝟙 _
      exact (G.map_comp _ _).symm.trans
        ((congrArg G.map (adj₂.right_triangle_components X)).trans (G.map_id _)), by
      ext X
      change G.map _ ≫ adj₂.counit.app (G.obj (F.obj X)) = 𝟙 _
      exact adj₂.left_triangle_components (F.obj X)⟩
    ⟨by
      ext X
      change G.map (F.map _) ≫ G.map _ = 𝟙 _
      exact (G.map_comp _ _).symm.trans
        ((congrArg G.map (adj₁.left_triangle_components X)).trans (G.map_id _)), by
      ext X
      change adj₁.unit.app (G.obj (F.obj X)) ≫ G.map _ = 𝟙 _
      exact adj₁.right_triangle_components (F.obj X)⟩
    ⟨by
      ext X
      change G.map _ ≫ G.map (F.map (G.map _)) = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (adj₂.unit.naturality (adj₁.counit.app (F.obj X))).symm, by
      ext X
      change G.map _ ≫ G.map _ = G.map (F.map (G.map _)) ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (adj₁.counit.naturality (adj₂.unit.app (F.obj X))).symm⟩

/-- In the Frobenius algebra `F ⋙ G` of a functor with a two-sided adjoint, the composite
`w ≫ w′` of the comultiplication and the multiplication is `G` applied to the unit of `G ⊣ F`
followed by the counit of `F ⊣ G`, an endomorphism of `F`. -/
theorem ofAdjunctions_w_comp_w' {E : Type u} [Category.{v} E] {F : D ⥤ E} {G : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : G ⊣ F) (X : D) :
    ((ofAdjunctions adj₁ adj₂).w ≫ (ofAdjunctions adj₁ adj₂).w').app X =
      G.map (adj₂.unit.app (F.obj X) ≫ adj₁.counit.app (F.obj X)) :=
  (G.map_comp _ _).symm

end Strict

section Linear

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- In a linear monoidal category the unit object is a Frobenius algebra for every nonzero scalar
`a`: `v = id`, `w′ = λ`, `v′ = a • id` and `w = a⁻¹ • λ⁻¹`. -/
def scaledUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (a : k) (ha : a ≠ 0) : FrobeniusAlgebraIn C where
  Q := 𝟙_ C
  v := 𝟙 _
  v' := a • 𝟙 _
  w := a⁻¹ • (λ_ (𝟙_ C)).inv
  w' := (λ_ (𝟙_ C)).hom
  frobenius := by
    constructor
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      congr 1
      monoidal_coherence
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      congr 1
      monoidal_coherence
  counit := by
    constructor
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ ha, one_smul]
      monoidal_coherence
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ ha, one_smul]
      monoidal_coherence
  unit := ⟨by monoidal_coherence, by monoidal_coherence⟩
  coassoc := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    congr 2
    monoidal_coherence
  assoc := by monoidal_coherence

/-- For the scaled unit object, `w′ ∘ w = a⁻¹ • id`. -/
theorem scaledUnit_w_w' (a : k) (ha : a ≠ 0) :
    (scaledUnit C a ha).w ≫ (scaledUnit C a ha).w' = a⁻¹ • 𝟙 (𝟙_ C) := by
  simp [scaledUnit]

/-- For the scaled unit object, `v′ ∘ v = a • id`. -/
theorem scaledUnit_v_v' (a : k) (ha : a ≠ 0) :
    (scaledUnit C a ha).v ≫ (scaledUnit C a ha).v' = a • 𝟙 (𝟙_ C) := by
  simp [scaledUnit]

end Linear

/-- Nothing ties `w` to `w′` beyond the Frobenius condition: in the category of rational vector
spaces there is a Frobenius algebra with `w′ ∘ w ≠ id` (the unit object with the counit scaled
by `2`, where `w′ ∘ w = 1/2`). -/
theorem exists_w_w'_ne_id : ∃ A : FrobeniusAlgebraIn (ModuleCat.{0} ℚ), A.w ≫ A.w' ≠ 𝟙 A.Q := by
  refine ⟨scaledUnit (k := ℚ) (ModuleCat.{0} ℚ) 2 two_ne_zero, fun h ↦ ?_⟩
  rw [scaledUnit_w_w'] at h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦ f.hom (1 : ℚ)) h
  have h2 : ((2 : ℚ)⁻¹ • (1 : ℚ)) = 1 := h1
  norm_num at h2

section Pair

open HalfTracePair

/-- The classical Frobenius algebra `ℚ × ℚ` with the Frobenius form `(a, b) ↦ (a + b) / 2`, a
Frobenius algebra in the category of rational vector spaces. -/
noncomputable def halfTracePair : FrobeniusAlgebraIn (ModuleCat.{0} ℚ) :=
  ofFrob ⟨pair⟩

/-- In `ℚ × ℚ` the counit sends the unit `(1, 1)` to `(1 + 1) / 2 = 1`. -/
theorem halfTracePair_v_v' : (halfTracePair.v ≫ halfTracePair.v').hom (1 : ℚ) = 1 := by
  show epsLin (etaLin 1) = 1
  norm_num

/-- In `ℚ × ℚ` the comultiplication sends the idempotent `e₁ = (1, 0)` to `2 e₁ ⊗ e₁`. -/
theorem halfTracePair_w_e₁ : halfTracePair.w.hom e₁ = (2 : ℚ) • e₁ ⊗ₜ[ℚ] e₁ := by
  show deltaLin e₁ = _
  rw [deltaLin_apply, zero_smul, add_zero, one_smul, TensorProduct.smul_tmul']
  congr 1
  ext <;> simp [e₁]

end Pair

end CategoryTheory.FrobeniusAlgebraIn
