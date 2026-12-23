import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Diagram.Module
import Canon.Lemmas.DiagramSpectra.IsometryCategory
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Category.TopCat.Monoidal

universe v u

open CategoryTheory MonoidalCategory Limits Opposite MonObj

namespace DiagramModuleSanity

section Ihom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] [HasEqualizers C] {R : Mon C}

/-- A map `f : Y ⟶ Z` gives a global element of `F_R(Y, Z)` (its transpose factors through the
equalizer) if and only if `f` is `R`-linear. -/
theorem rightModIhom_factors_iff (Y Z : Bimod (Mon.trivial C) R) (f : Y.X ⟶ Z.X) :
    (∃ g : 𝟙_ C ⟶ Bimod.rightModIhom Y Z,
      g ≫ equalizer.ι _ _ = MonoidalClosed.curry ((ρ_ Y.X).hom ≫ f)) ↔
      Y.actRight ≫ f = f ▷ R.X ≫ Z.actRight := by
  have hω : (Y.X ⊗ R.X) ◁ MonoidalClosed.curry ((ρ_ Y.X).hom ≫ f) ≫ (α_ Y.X R.X _).hom ≫
      Y.X ◁ (β_ R.X (Y.X ⟶[C] Z.X)).hom ≫ (α_ Y.X _ R.X).inv ≫
      (ihom.ev Y.X).app Z.X ▷ R.X ≫ Z.actRight = (ρ_ _).hom ≫ f ▷ R.X ≫ Z.actRight := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, braiding_tensorUnit_right]
    monoidal
  have key : MonoidalClosed.curry ((ρ_ Y.X).hom ≫ f) ≫ (MonoidalClosed.pre Y.actRight).app Z.X =
      MonoidalClosed.curry ((ρ_ Y.X).hom ≫ f) ≫ MonoidalClosed.curry ((α_ Y.X R.X _).hom ≫
        Y.X ◁ (β_ R.X (Y.X ⟶[C] Z.X)).hom ≫ (α_ Y.X _ R.X).inv ≫
        (ihom.ev Y.X).app Z.X ▷ R.X ≫ Z.actRight) ↔
      Y.actRight ≫ f = f ▷ R.X ≫ Z.actRight := by
    rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left, hω,
      MonoidalClosed.curry_injective.eq_iff, rightUnitor_naturality_assoc, cancel_epi]
  rw [← key]
  constructor
  · rintro ⟨g, hg⟩
    rw [← hg]
    exact (Category.assoc _ _ _).trans
      ((g ≫= equalizer.condition _ _).trans (Category.assoc _ _ _).symm)
  · intro h
    exact ⟨equalizer.lift _ h, equalizer.lift_ι _ _⟩

/-- The identity of a right `R`-module `Y` is a global element of `F_R(Y, Y)`. -/
theorem id_factors_rightModIhom (Y : Bimod (Mon.trivial C) R) :
    ∃ g : 𝟙_ C ⟶ Bimod.rightModIhom Y Y,
      g ≫ equalizer.ι _ _ = MonoidalClosed.curry ((ρ_ Y.X).hom ≫ 𝟙 Y.X) :=
  (rightModIhom_factors_iff Y Y (𝟙 _)).2 (by simp)

end Ihom

section DR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  (y : Dᵒᵖ ⥤ C) (R : Mon C)

/-- `D_R(d, e)` is the set of right `R`-linear maps `e* ∧ R ⟶ d* ∧ R` of the free modules. -/
theorem freeModOpCategory_hom_equiv (d e : D) :
    Nonempty (((FreeModOpCategory.δ y R).obj d ⟶ (FreeModOpCategory.δ y R).obj e) ≃
      {f : y.obj (op e) ⊗ R.X ⟶ y.obj (op d) ⊗ R.X //
        ((α_ (y.obj (op e)) R.X R.X).hom ≫ y.obj (op e) ◁ μ[R.X]) ≫ f =
          f ▷ R.X ≫ (α_ (y.obj (op d)) R.X R.X).hom ≫ y.obj (op d) ◁ μ[R.X]}) :=
  ⟨{ toFun φ := ⟨φ.hom.unop.hom, φ.hom.unop.right_act_hom⟩
     invFun f := InducedCategory.homMk (Quiver.Hom.op
       { hom := f.1
         left_act_hom := (leftUnitor_naturality f.1).symm
         right_act_hom := f.2 })
     left_inv _ := rfl
     right_inv _ := rfl }⟩

/-- `δ` sends `f : d ⟶ e` to `y(f) ∧ R : e* ∧ R ⟶ d* ∧ R`. -/
theorem δ_map_hom {d e : D} (f : d ⟶ e) :
    ((FreeModOpCategory.δ y R).map f).hom.unop.hom = y.map f.op ▷ R.X :=
  rfl

/-- Over the unit monoid every map `e* ⊗ 𝟙 ⟶ d* ⊗ 𝟙` is a morphism `d ⟶ e` of `D_R`. -/
theorem freeModOpCategory_trivial_surj (d e : D)
    (f : y.obj (op e) ⊗ 𝟙_ C ⟶ y.obj (op d) ⊗ 𝟙_ C) :
    ∃ φ : (FreeModOpCategory.δ y (Mon.trivial C)).obj d ⟶
      (FreeModOpCategory.δ y (Mon.trivial C)).obj e, φ.hom.unop.hom = f :=
  ⟨InducedCategory.homMk (Quiver.Hom.op
    { hom := f
      left_act_hom := (leftUnitor_naturality f).symm
      right_act_hom := by
        change ((α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙_ C)).hom) ≫ f =
          f ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙_ C)).hom
        simp [unitors_equal] }), rfl⟩

end DR

section Alg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Over the unit monoid `𝟙_ C`, every monoid `A` is an algebra with unit `η`. -/
theorem exists_algObj_tensorUnit (A : C) [MonObj A] :
    ∃ h : AlgObj (𝟙_ C) A, h.unit = η[A] :=
  ⟨{ unit := η[A]
     isMonHom :=
      ⟨by change 𝟙 _ ≫ _ = _; simp,
       by change (λ_ (𝟙_ C)).hom ≫ _ = _; simp [tensorHom_def, unitors_equal]⟩
     central := by rw [MonObj.one_mul, MonObj.mul_one, braiding_rightUnitor] }, rfl⟩

/-- A commutative monoid `R` is an `R`-algebra with unit the identity. -/
theorem exists_algObj_self (R : C) [MonObj R] [IsCommMonObj R] :
    ∃ h : AlgObj R R, h.unit = 𝟙 R :=
  ⟨{ unit := 𝟙 R
     isMonHom := inferInstance
     central := by simp [IsCommMonObj.mul_comm] }, rfl⟩

/-- `ℕ` under multiplication, as a commutative monoid object of `Type`. -/
noncomputable abbrev natMon : CommMon (Type) :=
  CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of ℕ)

/-- The monoid `End(Fin 2)` of self-maps of `Fin 2` under composition, as a monoid in `Type`. -/
noncomputable abbrev endMon : Mon (Type) :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Function.End (Fin 2)))

/-- `0 ↦ c` and `n ↦ id` for `n ≠ 0`, `c` the constant self-map `0` of `Fin 2`: a map of monoids
`(ℕ, ·) ⟶ End(Fin 2)` (`ab = 0` iff `a = 0` or `b = 0`, and `c ∘ c = c`). -/
noncomputable def constMap : natMon.X ⟶ endMon.X :=
  ↾fun n : ℕ => if n = 0 then (show Function.End (Fin 2) from fun _ => 0) else 1

/-- In `Type`, the map of monoids `(ℕ, ·) ⟶ End(Fin 2)` sending `0` to the constant map `c` is not
the unit of an algebra: its image is not central (`c ∘ swap ≠ swap ∘ c`). -/
theorem algObj_unit_ne_constMap (h : AlgObj natMon.X endMon.X) : h.unit ≠ constMap := by
  intro hu
  have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X) h.central
    ((0 : ℕ), (⇑(Equiv.swap (0 : Fin 2) 1) : Function.End (Fin 2)))
  rw [hu] at h1
  have h2 := congrArg (fun g : Function.End (Fin 2) => g 0) h1
  revert h2
  decide

end Alg

section FSP

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- A lax braided `R` with `η = id` and `μ = φ`, as a `D`-FSP over itself. -/
def selfFSP (R : D ⥤ V) [R.LaxBraided] : FunctorWithSmashProduct R where
  X := R
  unit := 𝟙 R
  mul := Functor.LaxMonoidal.μ R
  mul_naturality_left := by
    intro d d' f e
    exact Functor.LaxMonoidal.μ_natural_left R f e
  mul_naturality_right := by
    intro d e e' g
    exact Functor.LaxMonoidal.μ_natural_right R d g
  mul_one := by
    intro d
    simp only [NatTrans.id_app, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (Functor.LaxMonoidal.right_unitality R d).symm
  unit_tensor := by
    intro d e
    simp
  mul_assoc := by
    intro d e f
    exact Functor.LaxMonoidal.associativity R d e f
  unit_central := by
    intro d e
    simp only [NatTrans.id_app, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Functor.LaxBraided.braided, SymmetricCategory.symmetry_assoc]

/-- A lax braided functor `R` is a commutative `D`-FSP over itself. -/
theorem exists_commutative_self (R : D ⥤ V) [R.LaxBraided] :
    ∃ A : FunctorWithSmashProduct R, A.X = R ∧ A.IsCommutative :=
  ⟨selfFSP R, rfl, fun d e => (Functor.LaxBraided.braided (F := R) d e).symm⟩

/-- Every `D`-FSP satisfies the left unit law `μ ∘ (η ⊗ id) ∘ (λ ⊗ id) = id` on `X(d)`, a
consequence of the right unit law and the centrality of the unit. -/
theorem left_unit {R : D ⥤ V} [R.LaxMonoidal] (A : FunctorWithSmashProduct R) (d : D) :
    Functor.LaxMonoidal.ε R ▷ A.X.obj d ≫ A.unit.app (𝟙_ D) ▷ A.X.obj d ≫ A.mul (𝟙_ D) d ≫
      A.X.map (λ_ d).hom = (λ_ (A.X.obj d)).hom := by
  rw [reassoc_of% (A.unit_central (𝟙_ D) d), ← Functor.map_comp, braiding_leftUnitor,
    BraidedCategory.braiding_naturality_left_assoc, A.mul_one d, braiding_rightUnitor]

/-- Proposition 22.6, external form: a `D`-FSP `A` over `R` makes `A.X` a lax monoidal functor with
`μ = A.mul` and `ε = η_u ∘ λ`, under which the unit `η : R ⟶ A.X` is a monoidal transformation. -/
theorem fsp_laxMonoidal {R : D ⥤ V} [R.LaxMonoidal] (A : FunctorWithSmashProduct R) :
    ∃ _ : A.X.LaxMonoidal,
      (∀ d e, Functor.LaxMonoidal.μ A.X d e = A.mul d e) ∧
      Functor.LaxMonoidal.ε A.X = Functor.LaxMonoidal.ε R ≫ A.unit.app (𝟙_ D) ∧
      NatTrans.IsMonoidal A.unit := by
  let h : A.X.LaxMonoidal :=
    ⟨Functor.LaxMonoidal.ε R ≫ A.unit.app (𝟙_ D), A.mul, A.mul_naturality_left,
      fun {_ _} d g => A.mul_naturality_right d g, A.mul_assoc,
      fun d => by rw [comp_whiskerRight, Category.assoc, left_unit],
      fun d => by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, A.mul_one]⟩
  exact ⟨h, fun _ _ => rfl, rfl, { unit := rfl, tensor := A.unit_tensor }⟩

/-- The unit `η : R ⟶ X` of a `D`-FSP commutes with the structure maps: it is a map from `R`
over itself to the underlying `D`-spectrum, `η ∘ φ = σ ∘ (η ⊗ id)`. -/
theorem unit_comm_σ {R : D ⥤ V} [R.LaxMonoidal] (A : FunctorWithSmashProduct R) (d e : D) :
    Functor.LaxMonoidal.μ R d e ≫ A.unit.app (d ⊗ e) =
      A.unit.app d ▷ R.obj e ≫ A.toDiagramSpectrum.σ d e := by
  show _ = _ ≫ (A.X.obj d ◁ A.unit.app e ≫ A.mul d e)
  rw [A.unit_tensor, tensorHom_def, Category.assoc]

/-- The underlying `D`-spectrum of `R` as a `D`-FSP over itself is `R` over itself: `σ = φ`. -/
theorem selfFSP_σ (R : D ⥤ V) [R.LaxBraided] (d e : D) :
    (selfFSP R).toDiagramSpectrum.σ d e = Functor.LaxMonoidal.μ R d e := by
  simp [FunctorWithSmashProduct.toDiagramSpectrum, selfFSP]

end FSP

end DiagramModuleSanity

namespace DiagramModuleSanity

namespace Prep

/-- The monoid `(M₂(ℤ), ·)` of `2 × 2` integer matrices, as a monoid in `Type`. -/
noncomputable abbrev matrixMon : Mon (Type) :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of (Matrix (Fin 2) (Fin 2) ℤ))

/-- Scalar matrices multiply as their scalars. -/
theorem scalarMatrix_mul (m n : ℕ) : (((m * n : ℕ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) =
    ((m : ℤ) • 1) * ((n : ℤ) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Nat.cast_mul, mul_comm]

/-- Scalar matrices are central. -/
theorem scalarMatrix_comm (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ((n : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * A = A * ((n : ℤ) • 1) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- The `D`-space `d ↦ M × d` of `Type`, `M` a monoid. -/
def monoidRingSpace (M : Type) [Monoid M] : Type ⥤ Type where
  obj d := M × d
  map f := ↾(Prod.map id f)

end Prep

/-- The scalar matrices `n ↦ n • 1 : (ℕ, ·) ⟶ (M₂(ℤ), ·)`. -/
noncomputable def scalarMatrixMap : natMon.X ⟶ Prep.matrixMon.X :=
  ↾fun n : ℕ => show Matrix (Fin 2) (Fin 2) ℤ from (n : ℤ) • 1

/-- The `2 × 2` integer matrices as an algebra over the commutative monoid `(ℕ, ·)` in `(Type, ×)`,
with unit the scalar matrices `n ↦ n • 1` (central, and a map of monoids); the algebra is not
commutative. Catalogue: ht-def-algebra-over-a-commutative-ring-spectrum. -/
noncomputable def matrixAlgObj_prepWitness : AlgObj natMon.X Prep.matrixMon.X where
  unit := scalarMatrixMap
  isMonHom :=
    ⟨by ext ⟨⟩; change ((1 : ℕ) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1; simp,
     by
      ext ⟨m, n⟩
      exact Prep.scalarMatrix_mul m n⟩
  central := by
    ext ⟨n, A⟩
    exact Prep.scalarMatrix_comm n A

/-- The unit of the matrix algebra sends `2` to the scalar matrix `2 • 1`, not the identity: the
algebra is not the one over the unit monoid with `η` as unit. -/
theorem matrixAlgObj_prepWitness_unit_two :
    matrixAlgObj_prepWitness.unit (2 : ℕ) = ((2 : ℤ) • 1 : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

/-- The monoid ring `S[M]` of a monoid `M` as a `D`-FSP over the identity functor of `(Type, ×)`:
`X(d) = M × d`, unit `x ↦ (1, x)`, product `((m, x), (n, y)) ↦ (m n, (x, y))`. -/
def monoidRingFSP (M : Type) [Monoid M] : FunctorWithSmashProduct (𝟭 (Type)) where
  X := Prep.monoidRingSpace M
  unit := { app d := ↾fun x : d => ((1 : M), x) }
  mul d e := ↾fun p : (M × d) × (M × e) => (p.1.1 * p.2.1, (p.1.2, p.2.2))
  mul_naturality_left := by
    intro d d' f e
    ext ⟨⟨m, x⟩, n, y⟩
    rfl
  mul_naturality_right := by
    intro d e e' g
    ext ⟨⟨m, x⟩, n, y⟩
    rfl
  mul_one := by
    intro d
    ext ⟨⟨m, x⟩, ⟨⟩⟩
    exact Prod.ext (_root_.mul_one m) rfl
  unit_tensor := by
    intro d e
    ext ⟨x, y⟩
    exact Prod.ext ((_root_.mul_one (1 : M)).symm) rfl
  mul_assoc := by
    intro d e f
    ext ⟨⟨⟨m, x⟩, n, y⟩, k, z⟩
    exact Prod.ext (_root_.mul_assoc m n k) rfl
  unit_central := by
    intro d e
    ext ⟨x, m, y⟩
    exact Prod.ext ((_root_.one_mul m).trans (_root_.mul_one m).symm) rfl

/-- The monoid ring `S[M₂(ℤ)]`: the `D`-FSP `d ↦ M₂(ℤ) × d` over the identity functor of
`(Type, ×)`, a non-commutative `D`-FSP.
Catalogue: ht-def-functor-with-smash-product-fsp-3. -/
def matrixRingFSP_prepWitness : FunctorWithSmashProduct (𝟭 (Type)) :=
  monoidRingFSP (Matrix (Fin 2) (Fin 2) ℤ)

/-- `S[M₂(ℤ)]` is not commutative. -/
theorem matrixRingFSP_prepWitness_not_commutative :
    ¬ matrixRingFSP_prepWitness.IsCommutative := by
  intro h
  have h1 := congrArg Prod.fst (ConcreteCategory.congr_hom (CC := fun X ↦ X) (h PUnit PUnit)
    ((!![0, 1; 0, 0], PUnit.unit), (!![0, 0; 1, 0], PUnit.unit)))
  have h2 := congrFun (congrFun h1 0) 0
  revert h2
  decide

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C] {R : Mon C}

/-- MMSS (22.2): for a right `R`-module `X` and a left `R`-module `Y`, Mathlib's
`Bimod.TensorBimod.X X Y` is the coequalizer of `μ ∧ id` and `id ∧ μ'` (after the associator)
`(X ∧ R) ∧ Y ⇉ X ∧ Y`.
Catalogue: ht-con-relative-smash-product-of-modules-over-a-monoid-of-d-spaces. -/
theorem tensorBimod_X_agreement (X : Bimod (Mon.trivial C) R) (Y : Bimod R (Mon.trivial C)) :
    Bimod.TensorBimod.X X Y =
      coequalizer (X.actRight ▷ Y.X) ((α_ X.X R.X Y.X).hom ≫ X.X ◁ Y.actLeft) :=
  rfl

/-- Universal property of `X ∧_R Y = Bimod.TensorBimod.X X Y`: maps `X ∧_R Y ⟶ Z` are, by
precomposition with the quotient map, the maps `f : X ∧ Y ⟶ Z` equalizing `μ ∧ id` and `id ∧ μ'`.
Catalogue: ht-con-relative-smash-product-of-modules-over-a-monoid-of-d-spaces. -/
theorem tensorBimod_X_hom_equiv (X : Bimod (Mon.trivial C) R) (Y : Bimod R (Mon.trivial C))
    (Z : C) :
    ∃ e : (Bimod.TensorBimod.X X Y ⟶ Z) ≃ {f : X.X ⊗ Y.X ⟶ Z //
        X.actRight ▷ Y.X ≫ f = ((α_ X.X R.X Y.X).hom ≫ X.X ◁ Y.actLeft) ≫ f},
      ∀ φ, (e φ).1 = coequalizer.π _ _ ≫ φ :=
  ⟨Cofork.IsColimit.homIso (coequalizerIsCoequalizer _ _) Z, fun _ => rfl⟩

end Tensor

section Continuous

open DiagramSpectra

attribute [local instance] mapTopology

/-- The constant functor at a point on the category `I` of inner product spaces. -/
abbrev pointSpace : LinearIsometryEquivCat.{0} ⥤ TopCat.{0} :=
  (Functor.const _).obj (𝟙_ TopCat.{0})

/-- It is lax monoidal. -/
noncomputable instance : pointSpace.LaxMonoidal :=
  ⟨𝟙 _, fun _ _ => (λ_ _).hom, fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _,
    fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _,
    fun _ _ _ => CartesianMonoidalCategory.toUnit_unique _ _,
    fun _ => CartesianMonoidalCategory.toUnit_unique _ _,
    fun _ => CartesianMonoidalCategory.toUnit_unique _ _⟩

/-- The functor `V ↦ V` on `I`. -/
def vectorSpace : LinearIsometryEquivCat.{0} ⥤ TopCat.{0} where
  obj V := TopCat.of V.carrier
  map g := TopCat.ofHom ⟨isometry g, (isometry g).continuous⟩

/-- **An FSP over the category `I`**: `V ↦ V` with the product `(v, w) ↦ v ⊕ w`. -/
noncomputable def vectorFSP : ContinuousFunctorWithSmashProduct pointSpace where
  X := vectorSpace
  unit :=
    { app V := TopCat.ofHom ⟨fun _ => (0 : V.carrier), continuous_const⟩
      naturality V W g := by
        ext x
        exact (isometry g).map_zero.symm }
  mul V W := TopCat.ofHom ⟨fun p : V.carrier × W.carrier =>
    (WithLp.toLp 2 p : WithLp 2 (V.carrier × W.carrier)), WithLp.prod_continuous_toLp 2 _ _⟩
  mul_naturality_left _ _ := by ext p; rfl
  mul_naturality_right _ _ _ _ := by ext p; rfl
  mul_one _ := by ext p; rfl
  unit_tensor _ _ := by ext p; rfl
  mul_assoc _ _ _ := by ext p; rfl
  unit_central _ _ := by ext p; rfl
  continuousOnHoms V W := continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_isometry_apply)

/-- The functor `V ↦ V` on `I`, with the discrete topology on every `V`. -/
def discreteVectorSpace : LinearIsometryEquivCat.{0} ⥤ TopCat.{0} :=
  LinearIsometryEquivCat.forget ⋙ TopCat.discrete

instance (V : LinearIsometryEquivCat.{0}) : DiscreteTopology (discreteVectorSpace.obj V) := ⟨rfl⟩

/-- A continuous map, with its source and target given as objects. -/
def ofContinuous {A B : TopCat.{0}} (f : A → B) (hf : Continuous f) : A ⟶ B :=
  TopCat.ofHom ⟨f, hf⟩

/-- With the discrete topology on every `V` this is an FSP too if no functor has to be
continuous. -/
noncomputable def discreteVectorFSP : FunctorWithSmashProduct pointSpace where
  X := discreteVectorSpace
  unit :=
    { app V := ofContinuous (B := discreteVectorSpace.obj V) (fun _ => (0 : V.carrier))
        continuous_const
      naturality V W g := by
        ext x
        exact (isometry g).map_zero.symm }
  mul V W := ofContinuous (A := discreteVectorSpace.obj V ⊗ discreteVectorSpace.obj W)
    (B := discreteVectorSpace.obj (V ⊗ W))
    (fun p : V.carrier × W.carrier => (WithLp.toLp 2 p : WithLp 2 (V.carrier × W.carrier)))
    (continuous_of_discreteTopology (α := discreteVectorSpace.obj V × discreteVectorSpace.obj W))
  mul_naturality_left _ _ := by ext p; rfl
  mul_naturality_right _ _ _ _ := by ext p; rfl
  mul_one _ := by ext p; rfl
  unit_tensor _ _ := by ext p; rfl
  mul_assoc _ _ _ := by ext p; rfl
  unit_central _ _ := by ext p; rfl

/-- **Continuity is a condition**: the functor of the last example is not continuous, so it is none
of an FSP over the topological category `I`. -/
theorem not_exists_discreteVectorSpace :
    ¬ ∃ A : ContinuousFunctorWithSmashProduct pointSpace, A.X = discreteVectorSpace := by
  rintro ⟨A, hA⟩
  have h : discreteVectorSpace.ContinuousOnHoms := hA ▸ A.continuousOnHoms
  have hc : Continuous fun t : ℝ => (discreteVectorSpace.map (turn t)).hom (1 : ℂ) :=
    (continuous_eval_const (F := C(discreteVectorSpace.obj ⟨ℂ⟩, discreteVectorSpace.obj ⟨ℂ⟩))
      (1 : ℂ)).comp (continuous_induced_dom.comp ((h ⟨ℂ⟩ ⟨ℂ⟩).comp continuous_turn))
  have h₁ : (Circle.exp (Real.pi / 2) : ℂ) * 1 = (Circle.exp 0 : ℂ) * 1 :=
    (rotation_apply _ _).symm.trans
      ((PreconnectedSpace.constant inferInstance hc).trans (rotation_apply _ _))
  have h₂ := congrArg Complex.im h₁
  rw [_root_.mul_one, _root_.mul_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h₂
  simp at h₂

end Continuous

end DiagramModuleSanity

