/-
Tests for open-closed TQFTs.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra.Sanity
import Canon.Lemmas.CategoryTheory.JoinTensor
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.GeneratorValues
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for open-closed TQFTs

The unit theory is one, a theory sends the empty sequence to the unit object, respects
concatenation and the symmetry, and a functor with zero value on the empty sequence is none. With
values in the two-element join category, where a lax functor could be constantly true, there is
exactly one theory.

On cobordisms: the pair of pants gives a commutative product with the disc as unit, the states of
the circle and the interval are finite dimensional over a field, the theory of the two by two
matrices gives the sphere the value `1` and the disc the value `2` and has a non-commutative merging
strip, and a morphism of theories cannot change the value of a closed cobordism.  Every
knowledgeable Frobenius algebra is the algebra of states of a theory. The source is `2Cob^ext`:
theories satisfy the Cardy condition, can tell a cylinder with a window from the cylinder, form a
category equivalent to that of knowledgeable Frobenius objects, and are the restrictions of the
theories on all compact oriented one-manifolds.
-/

noncomputable section

namespace OpenClosedTQFT.TQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal OpenClosedWord
open scoped TensorProduct

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

theorem unit_theory_obj (w : OpenClosedWord) : (𝟙_ (OpenClosedTQFT V)).obj w = 𝟙_ V :=
  rfl

theorem exists_unit_iso (Z : OpenClosedTQFT V) :
    Nonempty (Z.obj ⟨[]⟩ ≅ 𝟙_ V) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm⟩

theorem exists_tensor_iso (Z : OpenClosedTQFT V) (v w : OpenClosedWord) :
    Nonempty (Z.obj ⟨v.seq ++ w.seq⟩ ≅ Z.obj v ⊗ Z.obj w) :=
  ⟨(Functor.Monoidal.μIso Z.toFunctor v w).symm⟩

theorem map_braiding (Z : OpenClosedTQFT V) (v w : OpenClosedWord) :
    μ Z.toFunctor v w ≫ Z.map (β_ v w).hom = (β_ (Z.obj v) (Z.obj w)).hom ≫ μ Z.toFunctor w v :=
  Functor.LaxBraided.braided v w

theorem hom_isMonoidal {Z Z' : OpenClosedTQFT V} (α : Z ⟶ Z') :
    ε Z.toFunctor ≫ α.hom.app (𝟙_ OpenClosedWord) = ε Z'.toFunctor :=
  NatTrans.IsMonoidal.unit

theorem constant_zero_not_theory (Z : OpenClosedTQFT (ModuleCat.{0} ℚ)) :
    Z.toFunctor ≠ (Functor.const OpenClosedWord).obj (ModuleCat.of ℚ PUnit) := fun h => by
  obtain ⟨e⟩ := exists_unit_iso Z
  have h0 : Z.obj ⟨[]⟩ = ModuleCat.of ℚ PUnit := by
    show Z.toFunctor.obj ⟨[]⟩ = _
    rw [h]; rfl
  have s : Subsingleton (Z.obj ⟨[]⟩) := by
    rw [h0]; exact inferInstanceAs (Subsingleton PUnit)
  exact absurd (e.toLinearEquiv.symm.injective (s.elim (e.toLinearEquiv.symm (0 : ℚ))
    (e.toLinearEquiv.symm (1 : ℚ)))) (by norm_num)

theorem obj_val_eq_false (Z : OpenClosedTQFT JoinTensor) :
    ∀ l : List (Fin 2), (Z.obj ⟨l⟩).val = false := by
  have hε : (Z.obj ⟨[]⟩).val = false := by
    have h := leOfHom (Functor.Monoidal.εIso Z.toFunctor).inv
    revert h
    show (Z.obj ⟨[]⟩).val ≤ false → _
    cases (Z.obj ⟨[]⟩).val <;> decide
  have hle : ∀ {w : OpenClosedWord}, (w ⟶ 𝟙_ OpenClosedWord) → (Z.obj w).val = false :=
    fun {w} f => by
      have h : (Z.obj w).val ≤ (Z.obj ⟨[]⟩).val := leOfHom (Z.map f)
      rw [hε] at h
      revert h
      cases (Z.obj w).val <;> decide
  intro l
  induction l with
  | nil => exact hε
  | cons a l ih =>
    have ha : (Z.obj ⟨[a]⟩).val = false := by
      fin_cases a
      · exact hle OpenClosedWord.capHom
      · exact hle OpenClosedWord.halfDiscCapHom
    have h : (Z.obj ⟨[a] ++ l⟩).val ≤ ((Z.obj ⟨[a]⟩).val || (Z.obj ⟨l⟩).val) :=
      leOfHom (Functor.Monoidal.μIso Z.toFunctor (⟨[a]⟩ : OpenClosedWord) ⟨l⟩).inv
    rw [ha, ih] at h
    revert h
    show (Z.obj ⟨a :: l⟩).val ≤ _ → _
    cases (Z.obj ⟨a :: l⟩).val <;> decide

theorem subsingleton_lax (F : OpenClosedWord ⥤ JoinTensor) : Subsingleton F.LaxMonoidal :=
  ⟨fun a b => by cases a; cases b; congr 1 <;> exact Subsingleton.elim _ _⟩

theorem subsingleton_oplax (F : OpenClosedWord ⥤ JoinTensor) : Subsingleton F.OplaxMonoidal :=
  ⟨fun a b => by cases a; cases b; congr 1 <;> exact Subsingleton.elim _ _⟩

theorem subsingleton_braided (F : OpenClosedWord ⥤ JoinTensor) : Subsingleton F.Braided := by
  have := subsingleton_lax F
  have := subsingleton_oplax F
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  congr 1
  rename_i a _ b _
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  congr 1 <;> exact Subsingleton.elim _ _

theorem subsingleton_join : Subsingleton (OpenClosedTQFT JoinTensor) := by
  refine ⟨fun Z Z' => ?_⟩
  have hobj : ∀ w, Z.toFunctor.obj w = Z'.toFunctor.obj w := by
    intro w
    apply JoinTensor.ext
    exact (obj_val_eq_false Z w.seq).trans (obj_val_eq_false Z' w.seq).symm
  have h : Z.toFunctor = Z'.toFunctor :=
    CategoryTheory.Functor.ext hobj (fun _ _ _ => JoinTensor.hom_ext _ _)
  obtain ⟨F, hF⟩ := Z
  obtain ⟨G, hG⟩ := Z'
  obtain rfl : F = G := h
  obtain rfl : hF = hG := (subsingleton_braided F).elim _ _
  rfl

section Cobordisms

theorem map_pantsHom_comm (Z : OpenClosedTQFT V) :
    (β_ (Z.obj circle) (Z.obj circle)).hom ≫ μ Z.toFunctor circle circle ≫ Z.map pantsHom =
      μ Z.toFunctor circle circle ≫ Z.map pantsHom := by
  rw [← Category.assoc, ← map_braiding, Category.assoc, ← Z.toFunctor.map_comp]
  exact congrArg (fun f => μ Z.toFunctor circle circle ≫ Z.map f) planarGenerators.mul_commC

theorem map_discHom_pantsHom (Z : OpenClosedTQFT V) :
    (ε Z.toFunctor ≫ Z.map discHom) ▷ Z.obj circle ≫ μ Z.toFunctor circle circle ≫
      Z.map pantsHom = (λ_ (Z.obj circle)).hom := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← Z.toFunctor.map_comp, Functor.LaxMonoidal.left_unitality]
  exact congrArg (fun f => ε Z.toFunctor ▷ Z.obj circle ≫ μ Z.toFunctor _ circle ≫ Z.map f)
    planarGenerators.one_mulC

theorem closed_value_natural {Z Z' : OpenClosedTQFT V} (α : Z ⟶ Z')
    (f : 𝟙_ OpenClosedWord ⟶ 𝟙_ OpenClosedWord) :
    ε Z.toFunctor ≫ Z.map f ≫ η Z.toFunctor = ε Z'.toFunctor ≫ Z'.map f ≫ η Z'.toFunctor := by
  have h : α.hom.app (𝟙_ OpenClosedWord) ≫ η Z'.toFunctor = η Z.toFunctor := by
    rw [← cancel_epi (ε Z.toFunctor), ← Category.assoc, NatTrans.IsMonoidal.unit,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  rw [← h, ← NatTrans.IsMonoidal.unit (τ := α.hom), Category.assoc, ← α.hom.naturality_assoc]

theorem finiteDimensional_states {k : Type u} [Field k]
    (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    FiniteDimensional k (Z.obj circle) ∧ FiniteDimensional k (Z.obj interval) :=
  ⟨((planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl).cardy Z).1.1,
    ((planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl).cardy Z).1.2.1⟩

theorem polynomial_not_states (Z : OpenClosedTQFT (ModuleCat.{0} ℚ)) :
    IsEmpty (Z.obj circle ≃ₗ[ℚ] Polynomial ℚ) := ⟨fun e => by
  have := (finiteDimensional_states Z).1
  exact Polynomial.not_finite (Module.Finite.equiv e)⟩

theorem exists_matrix_theory :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
      Module.finrank ℂ (Z.obj circle) = 1 ∧ Module.finrank ℂ (Z.obj interval) = 4 ∧
      (ε Z.toFunctor ≫ Z.map (discHom ≫ capHom) ≫ η Z.toFunctor).hom (1 : ℂ) = (1 : ℂ) ∧
      (ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ halfDiscCapHom) ≫ η Z.toFunctor).hom (1 : ℂ) =
        (2 : ℂ) ∧
      ∃ a b : Z.obj interval,
        (μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom (a ⊗ₜ[ℂ] b) ≠
          (μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom (b ⊗ₜ[ℂ] a) := by
  obtain ⟨Z, φ, ψ, h⟩ := exists_generatorValues
    (OpenClosed.KnowledgeableAlgebraSanity.matrices 2 1 one_ne_zero)
  refine ⟨Z, φ.finrank_eq.trans (Module.finrank_self ℂ), ψ.finrank_eq.trans
    (OpenClosed.KnowledgeableAlgebraSanity.finrank_matrices 2 1 one_ne_zero), ?_, ?_, ?_⟩
  · rw [Z.toFunctor.map_comp]
    show (Z.map capHom ≫ η Z.toFunctor).hom ((ε Z.toFunctor ≫ Z.map discHom).hom (1 : ℂ)) = _
    rw [h.cap, h.disc]
    change ((1 : ℂ) * 1) * 1 = 1
    norm_num
  · rw [Z.toFunctor.map_comp]
    show (Z.map halfDiscCapHom ≫ η Z.toFunctor).hom
      ((ε Z.toFunctor ≫ Z.map halfDiscHom).hom (1 : ℂ)) = _
    rw [h.halfDiscCap, h.halfDisc]
    change (1 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2
    simp
  · let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    refine ⟨ψ.symm x, ψ.symm y, fun e => ?_⟩
    have e' := congrArg ψ e
    rw [h.merge, h.merge] at e'
    erw [ψ.apply_symm_apply, ψ.apply_symm_apply] at e'
    have e2 : (x * y) 0 0 = (y * x) 0 0 := congrFun₂ e' 0 0
    simp [x, y, Matrix.mul_apply] at e2

theorem exists_isEmpty_hom :
    ∃ Z Z' : OpenClosedTQFT (ModuleCat.{0} ℂ), IsEmpty (Z ⟶ Z') := by
  obtain ⟨Z, -, -, hs, -⟩ := exists_matrix_theory
  obtain ⟨Z', φ, ψ, h⟩ := exists_generatorValues (scalarData 2 two_ne_zero)
  refine ⟨Z, Z', ⟨fun α => ?_⟩⟩
  have hv : (ε Z'.toFunctor ≫ Z'.map (discHom ≫ capHom) ≫ η Z'.toFunctor).hom (1 : ℂ) =
      (4 : ℂ) := by
    rw [Z'.toFunctor.map_comp]
    show (Z'.map capHom ≫ η Z'.toFunctor).hom ((ε Z'.toFunctor ≫ Z'.map discHom).hom (1 : ℂ)) = _
    rw [h.cap, h.disc]
    change ((2 : ℂ) * 2) * 1 = 4
    norm_num
  rw [← closed_value_natural α, hs] at hv
  norm_num at hv

/-- Theories tell the sphere from the disc. -/
theorem sphere_ne_disc : discHom ≫ capHom ≠ halfDiscHom ≫ halfDiscCapHom := fun h => by
  obtain ⟨Z, -, -, hs, hd, -⟩ := exists_matrix_theory
  rw [h] at hs
  have e : (2 : ℂ) = 1 := hd.symm.trans hs
  norm_num at e

/-- Not every theory is isomorphic to the unit one. -/
theorem exists_not_iso_unit :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ), IsEmpty (Z ≅ 𝟙_ (OpenClosedTQFT _)) := by
  obtain ⟨Z, -, ho, -⟩ := exists_matrix_theory
  refine ⟨Z, ⟨fun e => ?_⟩⟩
  let i : Z.obj interval ≅ ModuleCat.of ℂ ℂ :=
    ⟨e.hom.hom.app interval, e.inv.hom.app interval,
      congrArg (fun α => α.hom.app interval) e.hom_inv_id,
      congrArg (fun α => α.hom.app interval) e.inv_hom_id⟩
  have h1 := i.toLinearEquiv.finrank_eq
  erw [ho] at h1
  erw [Module.finrank_self ℂ] at h1
  norm_num at h1

/-- Every knowledgeable Frobenius algebra is realised: some theory has its closed algebra as the
states of the circle and its open algebra as those of the interval, with the products, the forms
and the map between them as the values of pants, strip, caps and zipper. -/
theorem exists_theory_of_algebra {k : Type u} [Field k]
    (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ (Z : OpenClosedTQFT (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] K.closedAlgebra)
      (ψ : Z.obj interval ≃ₗ[k] K.openAlgebra),
      (∀ x y : Z.obj circle, φ ((μ Z.toFunctor circle circle ≫ Z.map pantsHom).hom
        (x ⊗ₜ[k] y)) = φ x * φ y) ∧
      (∀ a b : Z.obj interval, ψ ((μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom
        (a ⊗ₜ[k] b)) = ψ a * ψ b) ∧
      (∀ x : Z.obj circle, (Z.map capHom ≫ η Z.toFunctor).hom x = K.closedAlgebra.form (φ x)) ∧
      (∀ a : Z.obj interval,
        (Z.map halfDiscCapHom ≫ η Z.toFunctor).hom a = K.openCounit (ψ a)) ∧
      ∀ x : Z.obj circle, ψ ((Z.map zipperHom).hom x) = K.toOpen (φ x) := by
  obtain ⟨Z, φ, ψ, h⟩ := exists_generatorValues K
  exact ⟨Z, φ, ψ, h.pants, h.merge, h.cap, h.halfDiscCap, h.zipper⟩

/-- The order of the intervals entering the merging strip matters. -/
theorem exists_merge_not_symm :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
      μ Z.toFunctor interval interval ≫ Z.map mergeHom ≠
        (β_ (Z.obj interval) (Z.obj interval)).hom ≫ μ Z.toFunctor interval interval ≫
          Z.map mergeHom := by
  obtain ⟨Z, -, -, -, -, a, b, hab⟩ := exists_matrix_theory
  exact ⟨Z, fun h => hab (congrArg (fun f => f.hom (a ⊗ₜ[ℂ] b)) h)⟩

/-- Every theory satisfies the Cardy condition (3.44). -/
theorem map_cardy (Z : OpenClosedTQFT V) :
    Z.map cozipperHom ≫ Z.map zipperHom =
      Z.map splitHom ≫ Z.map (β_ interval interval).hom ≫ Z.map mergeHom :=
  ((Z.toFunctor.map_comp _ _).symm.trans
    (congrArg (fun f => Z.toFunctor.map f) planarGenerators.cardy.symm)).trans
    ((Z.toFunctor.map_comp _ _).trans
      (congrArg (fun g => Z.toFunctor.map splitHom ≫ g) (Z.toFunctor.map_comp _ _)))

/-- A theory can tell a cylinder with a window from the cylinder. -/
theorem exists_window_theory :
    ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
      Z.map zipperHom ≫ Z.map cozipperHom ≠ 𝟙 (Z.obj circle) := by
  obtain ⟨Z, φ, ψ, h⟩ := exists_generatorValues (scalarData 2 two_ne_zero)
  refine ⟨Z, fun e => ?_⟩
  have e' := congrArg (fun f => φ (f.hom ((ε Z.toFunctor ≫ Z.map discHom).hom (1 : ℂ)))) e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
  erw [h.cozipper, h.zipper, h.disc] at e'
  change (2 : ℂ)⁻¹ * 1 = 1 at e'
  norm_num at e'

/-- In any symmetric monoidal category the theories, with their morphisms, form a category
equivalent to that of knowledgeable Frobenius objects. -/
theorem nonempty_equivalence_knowledgeable :
    Nonempty (OpenClosedTQFT V ≌ KnowledgeableFrobenius V) :=
  planarGenerators.nonempty_equivalence V

/-- Restriction along the sequences identifies the theories on all compact oriented one-manifolds
with the theories on sequences. -/
theorem isEquivalence_restriction :
    (BraidedFunctor.precomp V forget).IsEquivalence :=
  isEquivalence_precomp_forget V

end Cobordisms

end OpenClosedTQFT.TQFTSanity

end
