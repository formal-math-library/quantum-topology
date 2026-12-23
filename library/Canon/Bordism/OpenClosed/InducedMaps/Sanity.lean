/-
Tests for the maps which an open-closed TQFT induces.
-/
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra.Sanity
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.GeneratorValues
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.OpenClosedTFT.ZigZag
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the induced maps

The maps are those of the generators on pure tensors and on the one of the ground ring, they are
natural in the theory, a closed surface made of two generators has the value that they predict,
and for the theory with all values one they are the multiplication, the one and the identity.
Over a field they make the states two Frobenius algebras, one commutative and one symmetric,
joined by a central map of algebras which satisfies the Cardy condition, and they take every value
which such data prescribe: scalars with forms `s ^ 2` and `s`, where a closed window and the
operator of genus one are computed, and square matrices with a multiple of the trace.
-/

noncomputable section

namespace OpenClosedTQFT.InducedMapsSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal OpenClosedWord
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k]

def unitTheory (k : Type u) [CommRing k] : OpenClosedTQFT (ModuleCat.{u} k) where
  toFunctor := 𝟙_ (OpenClosedWord ⥤ ModuleCat.{u} k)

theorem unitTheory_closedMul (a b : k) : (unitTheory k).closedMul a b = (a * b : k) := rfl

theorem unitTheory_openMul (a b : k) : (unitTheory k).openMul a b = (a * b : k) := rfl

theorem unitTheory_closedUnit : (unitTheory k).closedUnit = (1 : k) := rfl

theorem unitTheory_openUnit : (unitTheory k).openUnit = (1 : k) := rfl

theorem unitTheory_closedCounit (a : k) : (unitTheory k).closedCounit a = a := rfl

theorem unitTheory_openCounit (a : k) : (unitTheory k).openCounit a = a := rfl

theorem unitTheory_closedToOpen (a : k) : (unitTheory k).closedToOpen a = a := rfl

theorem unitTheory_int_closedMul : (unitTheory ℤ).closedMul (2 : ℤ) (3 : ℤ) = (6 : ℤ) := rfl

theorem unitTheory_int_openMul : (unitTheory ℤ).openMul (2 : ℤ) (3 : ℤ) = (6 : ℤ) := rfl

theorem unitTheory_int_closedUnit : (unitTheory ℤ).closedUnit = (1 : ℤ) := rfl

theorem unitTheory_int_openUnit : (unitTheory ℤ).openUnit = (1 : ℤ) := rfl

theorem unitTheory_int_closedCounit : (unitTheory ℤ).closedCounit (2 : ℤ) = (2 : ℤ) := rfl

theorem unitTheory_int_openCounit : (unitTheory ℤ).openCounit (2 : ℤ) = (2 : ℤ) := rfl

theorem unitTheory_int_closedToOpen : (unitTheory ℤ).closedToOpen (2 : ℤ) = (2 : ℤ) := rfl

variable (Z : OpenClosedTQFT (ModuleCat.{u} k))

theorem closedMul_tmul (a b : Z.obj circle) :
    Z.closedMul a b = (Z.map pantsHom).hom ((μ Z.toFunctor circle circle).hom (a ⊗ₜ[k] b)) :=
  rfl

theorem openMul_tmul (a b : Z.obj interval) :
    Z.openMul a b = (Z.map mergeHom).hom ((μ Z.toFunctor interval interval).hom (a ⊗ₜ[k] b)) :=
  rfl

theorem closedCounit_closedUnit :
    Z.closedCounit Z.closedUnit =
      (ε Z.toFunctor ≫ Z.map (discHom ≫ capHom) ≫ η Z.toFunctor).hom (1 : k) := by
  rw [Z.toFunctor.map_comp]
  rfl

theorem openCounit_openUnit :
    Z.openCounit Z.openUnit =
      (ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ halfDiscCapHom) ≫ η Z.toFunctor).hom (1 : k) := by
  rw [Z.toFunctor.map_comp]
  rfl

theorem closedToOpen_closedUnit :
    Z.closedToOpen Z.closedUnit = (ε Z.toFunctor ≫ Z.map (discHom ≫ zipperHom)).hom (1 : k) := by
  rw [Z.toFunctor.map_comp]
  rfl

theorem openCounit_closedToOpen (a : Z.obj circle) :
    Z.openCounit (Z.closedToOpen a) =
      (Z.map (zipperHom ≫ halfDiscCapHom) ≫ η Z.toFunctor).hom a := by
  rw [Z.toFunctor.map_comp]
  rfl

variable {Z} {Z' : OpenClosedTQFT (ModuleCat.{u} k)} (θ : Z ⟶ Z')

theorem closedMul_natural (a b : Z.obj circle) :
    (θ.hom.app circle).hom (Z.closedMul a b) =
      Z'.closedMul ((θ.hom.app circle).hom a) ((θ.hom.app circle).hom b) := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) circle circle
  have := congrArg (fun f => f.hom (a ⊗ₜ[k] b)) (congrArg (· ≫ Z'.map pantsHom) h)
  simp only [Category.assoc, ← θ.hom.naturality] at this
  exact this

theorem closedToOpen_natural (a : Z.obj circle) :
    (θ.hom.app interval).hom (Z.closedToOpen a) =
      Z'.closedToOpen ((θ.hom.app circle).hom a) :=
  congrArg (fun f => f.hom a) (θ.hom.naturality zipperHom)

theorem closedUnit_natural : (θ.hom.app circle).hom Z.closedUnit = Z'.closedUnit := by
  have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
  have := congrArg (fun f => f.hom (1 : k)) (congrArg (· ≫ Z'.map discHom) h)
  simp only [Category.assoc, ← θ.hom.naturality] at this
  exact this


section Field

variable {k : Type u} [Field k] (Z : OpenClosedTQFT (ModuleCat.{u} k))

theorem closedMul_closedUnit (c : Z.obj circle) : Z.closedMul Z.closedUnit c = c := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact φ.injective (by rw [h.closedMul, h.closedUnit, one_mul])

theorem closedMul_closedUnit_right (c : Z.obj circle) : Z.closedMul c Z.closedUnit = c := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact φ.injective (by rw [h.closedMul, h.closedUnit, mul_one])

theorem closedMul_comm (c c' : Z.obj circle) : Z.closedMul c c' = Z.closedMul c' c := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact h.closedMul_comm c c'

theorem closedMul_assoc (c c' c'' : Z.obj circle) :
    Z.closedMul (Z.closedMul c c') c'' = Z.closedMul c (Z.closedMul c' c'') := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact φ.injective (by rw [h.closedMul, h.closedMul, h.closedMul, h.closedMul, mul_assoc])

theorem closed_nondegenerate (c : Z.obj circle)
    (hc : ∀ c', Z.closedCounit (Z.closedMul c c') = 0) : c = 0 := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact h.closed_nondegenerate c hc

theorem openMul_openUnit (a : Z.obj interval) : Z.openMul Z.openUnit a = a := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.openMul, h.openUnit, one_mul])

theorem openMul_openUnit_right (a : Z.obj interval) : Z.openMul a Z.openUnit = a := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.openMul, h.openUnit, mul_one])

theorem openMul_assoc (a b c : Z.obj interval) :
    Z.openMul (Z.openMul a b) c = Z.openMul a (Z.openMul b c) := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.openMul, h.openMul, h.openMul, h.openMul, mul_assoc])

theorem openCounit_openMul_comm (a b : Z.obj interval) :
    Z.openCounit (Z.openMul a b) = Z.openCounit (Z.openMul b a) := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact h.openCounit_comm a b

theorem open_nondegenerate (a : Z.obj interval)
    (ha : ∀ a', Z.openCounit (Z.openMul a a') = 0) : a = 0 := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact h.open_nondegenerate a ha

theorem closedToOpen_closedUnit_eq : Z.closedToOpen Z.closedUnit = Z.openUnit := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.closedToOpen, h.closedUnit, map_one, h.openUnit])

theorem closedToOpen_closedMul (c c' : Z.obj circle) :
    Z.closedToOpen (Z.closedMul c c') = Z.openMul (Z.closedToOpen c) (Z.closedToOpen c') := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.closedToOpen, h.closedMul, map_mul, h.openMul, h.closedToOpen,
    h.closedToOpen])

theorem closedToOpen_central (c : Z.obj circle) (a : Z.obj interval) :
    Z.openMul (Z.closedToOpen c) a = Z.openMul a (Z.closedToOpen c) := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  exact ψ.injective (by rw [h.openMul, h.openMul, h.closedToOpen]; exact (ModuleCat.knowledgeableAlgebra _).central _ _)

theorem cozipper_adjoint (a : Z.obj interval) (c : Z.obj circle) :
    Z.closedCounit (Z.closedMul ((Z.map cozipperHom).hom a) c) =
      Z.openCounit (Z.openMul a (Z.closedToOpen c)) := by
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj
    (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl) Z
  let K := ModuleCat.knowledgeableAlgebra (planarGenerators.knowledgeable.imageObj Z.toFunctor)
  exact (K.adjoint_spec a c :)

/-- In `2Cob^ext` the copairing of the circle and the cap after the pants cancel on either side. -/
theorem closedCopairing_zigzag :
    (discHom ≫ copantsHom) ▷ circle ≫ (α_ circle circle circle).hom ≫
        circle ◁ (pantsHom ≫ capHom) = (λ_ circle).hom ≫ (ρ_ circle).inv ∧
      circle ◁ (discHom ≫ copantsHom) ≫ (α_ circle circle circle).inv ≫
        (pantsHom ≫ capHom) ▷ circle = (ρ_ circle).hom ≫ (λ_ circle).inv :=
  ⟨zigzag_circle_left, zigzag_circle_right⟩

/-- In `2Cob^ext` the copairing of the interval and the half-disc cap after the merging strip
cancel on either side. -/
theorem openCopairing_zigzag :
    (halfDiscHom ≫ splitHom) ▷ interval ≫ (α_ interval interval interval).hom ≫
        interval ◁ (mergeHom ≫ halfDiscCapHom) = (λ_ interval).hom ≫ (ρ_ interval).inv ∧
      interval ◁ (halfDiscHom ≫ splitHom) ≫ (α_ interval interval interval).inv ≫
        (mergeHom ≫ halfDiscCapHom) ▷ interval = (ρ_ interval).hom ≫ (λ_ interval).inv :=
  ⟨zigzag_interval_left, zigzag_interval_right⟩

/-- The open copairing, the half disc followed by the split strip, and the form of the open states
undo each other on either side. -/
theorem open_zigzag (a : Z.obj interval) :
    TensorProduct.lid k (Z.obj interval) (TensorProduct.map (Z.openCounit ∘ₗ Z.openMul a)
      LinearMap.id
      ((ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ splitHom) ≫ δ Z.toFunctor interval interval).hom
        (1 : k))) = a ∧
    TensorProduct.rid k (Z.obj interval) (TensorProduct.map LinearMap.id
      (Z.openCounit ∘ₗ Z.openMul.flip a)
      ((ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ splitHom) ≫ δ Z.toFunctor interval interval).hom
        (1 : k))) = a :=
  ⟨open_zigzag_left Z a, open_zigzag_right Z a⟩

/-- The closed copairing, the disc followed by the pair of pants read backwards, and the form of
the closed states undo each other on either side. -/
theorem closed_zigzag (x : Z.obj circle) :
    TensorProduct.lid k (Z.obj circle) (TensorProduct.map (Z.closedCounit ∘ₗ Z.closedMul x)
      LinearMap.id
      ((ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ δ Z.toFunctor circle circle).hom
        (1 : k))) = x ∧
    TensorProduct.rid k (Z.obj circle) (TensorProduct.map LinearMap.id
      (Z.closedCounit ∘ₗ Z.closedMul.flip x)
      ((ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ δ Z.toFunctor circle circle).hom
        (1 : k))) = x :=
  ⟨closed_zigzag_left Z x, closed_zigzag_right Z x⟩

/-- The Cardy condition (3.44): after the cozipper the closed-to-open map is the split strip, the
exchange and the merging strip. -/
theorem closedToOpen_cozipper (a : Z.obj interval) :
    Z.closedToOpen ((Z.map cozipperHom).hom a) =
      (Z.map (splitHom ≫ (β_ interval interval).hom ≫ mergeHom)).hom a := by
  rw [show splitHom ≫ (β_ interval interval).hom ≫ mergeHom = cozipperHom ≫ zipperHom from
    planarGenerators.cardy, Z.toFunctor.map_comp]
  rfl

/-- The Cardy condition (3.44) in dual bases: the cozipper and then the closed-to-open map take
`a` to the sum of the `e j * a * e' j`. -/
theorem closedToOpen_cozipper_sum (n : ℕ) (e : Module.Basis (Fin n) k (Z.obj interval)) :
    ∃ e' : Module.Basis (Fin n) k (Z.obj interval),
      (∀ i j, Z.openCounit (Z.openMul (e' i) (e j)) = if i = j then 1 else 0) ∧
        ∀ a, Z.closedToOpen ((Z.map cozipperHom).hom a) =
          ∑ j, Z.openMul (Z.openMul (e j) a) (e' j) :=
  ((planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl).cardy Z).2.2
    (Z.map cozipperHom).hom (cozipper_adjoint Z) n e

/-- The values prescribed by a knowledgeable Frobenius algebra. -/
theorem exists_values (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ (Z : OpenClosedTQFT (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] K.closedAlgebra)
      (ψ : Z.obj interval ≃ₗ[k] K.openAlgebra),
      (∀ x y, φ (Z.closedMul x y) = φ x * φ y) ∧ φ Z.closedUnit = 1 ∧
      (∀ x, Z.closedCounit x = K.closedAlgebra.form (φ x)) ∧
      (∀ a b, ψ (Z.openMul a b) = ψ a * ψ b) ∧ ψ Z.openUnit = 1 ∧
      (∀ a, Z.openCounit a = K.openCounit (ψ a)) ∧
      ∀ x, ψ (Z.closedToOpen x) = K.toOpen (φ x) := by
  obtain ⟨Z, φ, ψ, h⟩ := exists_generatorValues K
  exact ⟨Z, φ, ψ, h.pants, h.disc, h.cap, h.merge, h.halfDisc, h.halfDiscCap, h.zipper⟩

end Field

/-- Scalars with open form `s` have closed form `s ^ 2`. -/
theorem exists_scalar_values (s : ℂ) (hs : s ≠ 0) :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
      Z.closedCounit Z.closedUnit = s * s ∧ Z.openCounit Z.openUnit = s := by
  obtain ⟨Z, φ, ψ, -, h1, hC, -, h2, hA, -⟩ :=
    exists_values (scalarData s hs)
  exact ⟨Z, by rw [hC, h1]; exact mul_one (s * s), by rw [hA, h2]; exact mul_one s⟩


/-- In every theory on scalars with open form `2` the sphere has the value `4`. -/
theorem sphere_value_two {Z : OpenClosedTQFT (ModuleCat.{0} ℂ)}
    {φ : Z.obj circle ≃ₗ[ℂ] (scalarData 2 two_ne_zero).closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[ℂ] (scalarData 2 two_ne_zero).openAlgebra}
    (h : HasGeneratorValues Z (scalarData 2 two_ne_zero) φ ψ) :
    Z.closedCounit Z.closedUnit = 4 := by
  simp only [closedCounit, closedUnit]
  erw [h.cap, h.disc]
  change (2 : ℂ) * 2 * 1 = 4
  norm_num

/-- In every theory on scalars with open form `2` the disc with free boundary has the value `2`. -/
theorem disc_value_two {Z : OpenClosedTQFT (ModuleCat.{0} ℂ)}
    {φ : Z.obj circle ≃ₗ[ℂ] (scalarData 2 two_ne_zero).closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[ℂ] (scalarData 2 two_ne_zero).openAlgebra}
    (h : HasGeneratorValues Z (scalarData 2 two_ne_zero) φ ψ) :
    Z.openCounit Z.openUnit = 2 := by
  simp only [openCounit, openUnit]
  erw [h.halfDiscCap, h.halfDisc]
  change (2 : ℂ) * 1 = 2
  norm_num

/-- The states of the interval can be the square matrices, which do not commute. -/
theorem exists_openMul_not_comm :
    ∃ (Z : OpenClosedTQFT (ModuleCat.{0} ℂ)) (a b : Z.obj interval),
      Z.openMul a b ≠ Z.openMul b a := by
  obtain ⟨Z, φ, ψ, -, -, -, hm, -⟩ :=
    exists_values (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero)
  let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  refine ⟨Z, ψ.symm x, ψ.symm y, fun h => ?_⟩
  have h' := congrArg ψ h
  rw [hm, hm] at h'
  erw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h'
  have h2 : (x * y) 0 0 = (y * x) 0 0 := congrFun₂ h' 0 0
  simp [x, y, Matrix.mul_apply] at h2

/-- The left interval of the merging strip is the first factor: in the theory of the two by two
matrices, in which the strip multiplies in the order of the tensor factors, the product of the
open states `E₀₁` and `E₁₀` is `E₀₀` and not `E₁₁`. -/
theorem exists_openMul_order :
    ∃ (Z : OpenClosedTQFT (ModuleCat.{0} ℂ))
      (ψ : Z.obj interval ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a b, ψ ((μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom (a ⊗ₜ[ℂ] b))
        = ψ a * ψ b) ∧
      ψ (Z.openMul (ψ.symm (Matrix.single 0 1 1)) (ψ.symm (Matrix.single 1 0 1))) =
        Matrix.single 0 0 1 := by
  obtain ⟨Z, φ, ψ, h⟩ :=
    exists_generatorValues (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero)
  refine ⟨Z, ψ, h.merge, ?_⟩
  simp only [openMul]
  erw [h.merge, ψ.apply_symm_apply, ψ.apply_symm_apply]
  exact ((Matrix.single_mul_single_same (1 : ℂ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : ℂ)).trans
    (by rw [one_mul]) :)

/-- In the theory on scalars with open form `2` a closed window, the closed-to-open map and then
the cozipper, multiplies by `1 / 2`. -/
theorem closedWindow_value_two {Z : OpenClosedTQFT (ModuleCat.{0} ℂ)}
    {φ : Z.obj circle ≃ₗ[ℂ] (scalarData 2 two_ne_zero).closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[ℂ] (scalarData 2 two_ne_zero).openAlgebra}
    (h : HasGeneratorValues Z (scalarData 2 two_ne_zero) φ ψ) (x : Z.obj circle) :
    φ ((Z.map cozipperHom).hom (Z.closedToOpen x)) = (2 : ℂ)⁻¹ • φ x := by
  simp only [closedToOpen]
  erw [h.cozipper, h.zipper]
  rfl

/-- In the theory on scalars with open form `2` the operator of genus one, the pair of pants read
backwards and then the product, takes the unit to `1 / 4`: the torus has the value `1`, the
dimension of the closed states. -/
theorem handle_value_two {Z : OpenClosedTQFT (ModuleCat.{0} ℂ)}
    {φ : Z.obj circle ≃ₗ[ℂ] (scalarData 2 two_ne_zero).closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[ℂ] (scalarData 2 two_ne_zero).openAlgebra}
    (h : HasGeneratorValues Z (scalarData 2 two_ne_zero) φ ψ) :
    φ (TensorProduct.lift Z.closedMul
      ((ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ δ Z.toFunctor circle circle).hom (1 : ℂ))) =
        (4 : ℂ)⁻¹ • (1 : (scalarData 2 two_ne_zero).closedAlgebra) ∧
    Z.closedCounit (TensorProduct.lift Z.closedMul
      ((ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ δ Z.toFunctor circle circle).hom (1 : ℂ))) =
        1 := by
  let u := Z.closedUnit
  have hu : φ u = (1 : (scalarData 2 two_ne_zero).closedAlgebra) := h.disc
  have span : ∀ x : Z.obj circle, ∃ t : ℂ, x = t • u := fun x => by
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t • (1 : (scalarData 2 two_ne_zero).closedAlgebra) = φ x :=
      ⟨(show ℂ from φ x), mul_one (M := ℂ) _⟩
    exact ⟨t, φ.injective (by rw [map_smul, hu, ht])⟩
  have span2 : ∀ c : TensorProduct ℂ (Z.obj circle) (Z.obj circle),
      ∃ t : ℂ, c = t • (u ⊗ₜ[ℂ] u) := fun c => by
    induction c using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [zero_smul]⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := span x
      obtain ⟨b, rfl⟩ := span y
      exact ⟨a * b, by rw [TensorProduct.smul_tmul_smul]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [add_smul]⟩
  obtain ⟨t, ht⟩ := span2
    ((ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ δ Z.toFunctor circle circle).hom (1 : ℂ))
  have hz := (closed_zigzag Z u).1
  have hs : Z.closedCounit u = 4 := sphere_value_two h
  erw [ht] at hz
  rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
    closedMul_closedUnit, LinearMap.id_apply, hs, smul_smul] at hz
  have e := congrArg φ hz
  rw [map_smul, hu] at e
  change t * 4 * (1 : ℂ) = 1 at e
  have ht4 : t = 4⁻¹ := by
    field_simp
    linear_combination e
  erw [ht]
  rw [map_smul, TensorProduct.lift.tmul, closedMul_closedUnit, map_smul, hu, map_smul, hs, ht4]
  exact ⟨rfl, by norm_num⟩

/-- The operator of genus one, the pair of pants read backwards followed by the pair of pants,
takes the unit to `1 / 4` in the theory on scalars with open form `2`. -/
theorem genusOneOperator_value_two {Z : OpenClosedTQFT (ModuleCat.{0} ℂ)}
    {φ : Z.obj circle ≃ₗ[ℂ] (scalarData 2 two_ne_zero).closedAlgebra}
    {ψ : Z.obj interval ≃ₗ[ℂ] (scalarData 2 two_ne_zero).openAlgebra}
    (h : HasGeneratorValues Z (scalarData 2 two_ne_zero) φ ψ) :
    φ ((Z.map (copantsHom ≫ pantsHom)).hom Z.closedUnit) =
      (4 : ℂ)⁻¹ • (1 : (scalarData 2 two_ne_zero).closedAlgebra) := by
  refine Eq.trans (congrArg φ ?_) (handle_value_two h).1
  rw [closedMul, closedUnit,
    show TensorProduct.lift
        (TensorProduct.curry (μ Z.toFunctor circle circle ≫ Z.map pantsHom).hom) =
      (μ Z.toFunctor circle circle ≫ Z.map pantsHom).hom from TensorProduct.ext' fun _ _ => rfl]
  have := Functor.Monoidal.δ_μ_assoc Z.toFunctor circle circle (Z.map pantsHom)
  have e : Z.map (copantsHom ≫ pantsHom) =
      Z.map copantsHom ≫ δ Z.toFunctor circle circle ≫ μ Z.toFunctor circle circle ≫
        Z.map pantsHom := by
    erw [this]
    exact Z.toFunctor.map_comp _ _
  rw [e, Z.toFunctor.map_comp]
  rfl

/-- The theory of the two by two matrices tells the circle from the interval: the states have
dimensions one and four, the sphere has the value `1` and the disc `2`, and the zipper is not
onto. -/
theorem exists_matrix_values :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
      Module.finrank ℂ (Z.obj circle) = 1 ∧ Module.finrank ℂ (Z.obj interval) = 4 ∧
      Z.closedCounit Z.closedUnit = 1 ∧ Z.openCounit Z.openUnit = 2 ∧
      ¬ Function.Surjective Z.closedToOpen := by
  obtain ⟨Z, φ, ψ, -, h1, hC, -, h2, hA, -⟩ :=
    exists_values (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero)
  have hc : Module.finrank ℂ (Z.obj circle) = 1 :=
    φ.finrank_eq.trans (Module.finrank_self ℂ)
  have ho : Module.finrank ℂ (Z.obj interval) = 4 :=
    ψ.finrank_eq.trans (OpenClosed.KnowledgeableAlgebraSanity.finrank_matrices 2 1 one_ne_zero)
  refine ⟨Z, hc, ho, ?_, ?_, fun hs => ?_⟩
  · rw [hC, h1]
    change ((1 : ℂ) * 1) * 1 = 1
    norm_num
  · rw [hA, h2]
    change (1 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2
    simp
  · have : FiniteDimensional ℂ (Z.obj circle) := Module.finite_of_finrank_eq_succ hc
    have := Z.closedToOpen.finrank_range_le
    rw [LinearMap.range_eq_top.2 hs, finrank_top, ho, hc] at this
    omega

end OpenClosedTQFT.InducedMapsSanity

end
