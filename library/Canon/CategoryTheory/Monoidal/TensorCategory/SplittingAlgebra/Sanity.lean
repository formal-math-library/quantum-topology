import Canon.CategoryTheory.Monoidal.TensorCategory.SplittingAlgebra
import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric.Sanity
import Canon.CategoryTheory.Monoidal.TensorCategory.Tannakian.Sanity
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe v u

open CategoryTheory MonoidalCategory Opposite Module
open scoped TensorProduct

namespace CategoryTheory

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `A` is an `A`-algebra through the identity. -/
abbrev CommIndAlgebra.Algebra.self (A : CommIndAlgebra C) : A.Algebra where
  toCommIndAlgebra := A
  algebraMap := 𝟙 A.obj
  isMonoidal := NatTrans.IsMonoidal.id

/-- For an `A`-algebra `B`, `b · a = b 1(a)` is associative: `(b · a) · a' = b · (a a')`. -/
theorem CommIndAlgebra.Algebra.act_assoc {A : CommIndAlgebra C} (B : A.Algebra)
    (X Y Z : Cᵒᵖ) :
    (B.obj.obj X ◁ B.algebraMap.app Y ≫ Functor.LaxMonoidal.μ B.obj X Y) ▷ A.obj.obj Z ≫
        (B.obj.obj (X ⊗ Y) ◁ B.algebraMap.app Z ≫ Functor.LaxMonoidal.μ B.obj (X ⊗ Y) Z) ≫
          B.obj.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ B.obj.obj X ◁ Functor.LaxMonoidal.μ A.obj Y Z ≫
        (B.obj.obj X ◁ B.algebraMap.app (Y ⊗ Z) ≫ Functor.LaxMonoidal.μ B.obj X (Y ⊗ Z)) := by
  ext ⟨⟨b, a⟩, c⟩
  have h1 := congrArg (fun f : A.obj.obj Y ⊗ A.obj.obj Z ⟶ B.obj.obj (Y ⊗ Z) => f (a, c))
    (NatTrans.IsMonoidal.tensor (τ := B.algebraMap) Y Z)
  have h2 := congrArg (fun f : (B.obj.obj X ⊗ B.obj.obj Y) ⊗ B.obj.obj Z ⟶
      B.obj.obj (X ⊗ (Y ⊗ Z)) => f ((b, B.algebraMap.app Y a), B.algebraMap.app Z c))
    (Functor.LaxMonoidal.associativity B.obj X Y Z)
  exact h2.trans (congrArg (fun x => Functor.LaxMonoidal.μ B.obj X (Y ⊗ Z) (b, x)) h1.symm)

/-- For an `A`-algebra `B`, the unit of `A` acts trivially on `B`: `b · 1_A = b`. -/
theorem CommIndAlgebra.Algebra.act_unit {A : CommIndAlgebra C} (B : A.Algebra) (X : Cᵒᵖ) :
    (ρ_ (B.obj.obj X)).hom = B.obj.obj X ◁ Functor.LaxMonoidal.ε A.obj ≫
      (B.obj.obj X ◁ B.algebraMap.app (𝟙_ Cᵒᵖ) ≫ Functor.LaxMonoidal.μ B.obj X (𝟙_ Cᵒᵖ)) ≫
        B.obj.map (ρ_ X).hom := by
  rw [Category.assoc, ← whiskerLeft_comp_assoc, NatTrans.IsMonoidal.unit (τ := B.algebraMap)]
  exact Functor.LaxMonoidal.right_unitality B.obj X

/-- The source's first form: an `A`-algebra `B` is an `A`-module through its unit homomorphism.
There are an `A`-module `M` and an isomorphism of ind-objects `e : M ≅ B` carrying the action of
`A` on `M` to `b · a = b 1(a)`, that is, `e(m · a) = e(m) 1(a)`.
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.exists_mod_restrictScalars {A : CommIndAlgebra C}
    (B : A.Algebra) :
    ∃ (M : A.Mod) (e : M.obj ≅ B.obj), ∀ X Y : Cᵒᵖ,
      M.act X Y ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ B.algebraMap.app Y) ≫ Functor.LaxMonoidal.μ B.obj X Y :=
  ⟨CommIndAlgebra.modOfHom A B.toCommIndAlgebra B.algebraMap, Iso.refl _, fun X Y => by
    change (_ ◁ _ ≫ _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ _) ≫ _
    rw [Category.comp_id, id_tensorHom]⟩

/-- Degenerate case: an `A`-algebra is never the zero ind-object (§9.10 convention).
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.not_forall_subsingleton {A : CommIndAlgebra C} (B : A.Algebra) :
    ¬ ∀ X : C, Subsingleton (B.obj.obj (op X)) :=
  B.toCommIndAlgebra.not_forall_subsingleton

/-- Degenerate case: `A` itself, with the identity, is an `A`-algebra.
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.nonempty (A : CommIndAlgebra C) : Nonempty A.Algebra :=
  ⟨{ toCommIndAlgebra := A
     algebraMap := 𝟙 A.obj
     isMonoidal := NatTrans.IsMonoidal.id }⟩

/-- `A` is an `A`-algebra with invertible unit homomorphism (the identity of `A`).
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.exists_isIso_algebraMap (A : CommIndAlgebra C) :
    ∃ B : A.Algebra, IsIso B.algebraMap :=
  ⟨CommIndAlgebra.Algebra.self A, inferInstanceAs (IsIso (𝟙 A.obj))⟩

end Algebra

noncomputable section SymmetricAlgebraTest

open ModuleCat.MonModuleEquivalenceAlgebra

variable (V : ModuleCat.{0} ℚ)

/-- The unit `ℚ → S•(V)` is a morphism of monoid objects from the unit algebra `ℚ`. -/
instance isMonHomSymmetricAlgebraOne :
    IsMonHom (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ symmetricAlgebraObj V) where
  one_hom := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
  mul_hom := by
    change (λ_ _).hom ≫ _ = _
    rw [← leftUnitor_naturality, tensorHom_def', Category.assoc, MonObj.one_mul]

/-- Test (EGNO Example 9.10.6), Vec case `C = Vec_ℚ`, `A = ℚ`: the symmetric algebra `S•(V)`,
with its unit `ℚ → S•(V)`, is an `A`-algebra. There is an `A`-algebra `B` and an isomorphism
`e : B ≅ Hom(-, S•(V))` of ind-objects that carries the unit homomorphism of `B` to
postcomposition with the unit `ℚ → S•(V)` and is monoidal for the multiplication of `S•(V)`
(`(f, g) ↦ (f ⊗ g) ≫ μ`, unit `η`), as the witness module's `algebraOfMonHom` builds it.
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.exists_symmetricAlgebra_rat :
    ∃ B : ratUnitAlgebra.Algebra, ∃ e : B.obj ≅ yoneda.obj (symmetricAlgebraObj V),
      B.algebraMap ≫ e.hom =
          yoneda.map (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ symmetricAlgebraObj V) ∧
        letI := yonedaMonLaxMonoidal (symmetricAlgebraObj V)
        NatTrans.IsMonoidal e.hom :=
  ⟨{ toCommIndAlgebra := commIndAlgebraOfCommMonObj (symmetricAlgebraObj V)
        (exists_nontrivial_hom_of_ne_zero _ (1 : SymmetricAlgebra ℚ V) one_ne_zero)
     algebraMap := yoneda.map MonObj.one
     isMonoidal :=
       { unit := by
           ext ⟨⟩
           exact IsMonHom.one_hom _
         tensor := fun X Y => by
           ext ⟨a, b⟩
           change unop X ⟶ 𝟙_ (ModuleCat.{0} ℚ) at a
           change unop Y ⟶ 𝟙_ (ModuleCat.{0} ℚ) at b
           change ((a ⊗ₘ b) ≫ MonObj.mul) ≫ MonObj.one =
             ((a ≫ MonObj.one) ⊗ₘ (b ≫ MonObj.one)) ≫ (MonObj.mul : _ ⟶ symmetricAlgebraObj V)
           rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc] } },
    Iso.refl _, Category.comp_id _, NatTrans.IsMonoidal.id⟩

end SymmetricAlgebraTest

section Extension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Extension of scalars along the identity `A`-algebra is the identity: `M_A = M`, with
`M → M_A` the identity. -/
theorem CommIndAlgebra.ExtensionOfScalars.exists_self (A : CommIndAlgebra C) (M : A.Mod) :
    ∃ E : CommIndAlgebra.ExtensionOfScalars (CommIndAlgebra.Algebra.self A) M,
      E.obj.obj = M.obj :=
  ⟨{ obj := M
     unit := 𝟙 M.obj
     isLinear := fun X Y => by
       simp only [NatTrans.id_app, Category.comp_id, tensorHom_id, id_whiskerRight,
         Category.id_comp]
     universal := fun N g hg => by
       refine ⟨⟨g, fun X Y => by simpa only [NatTrans.id_app, tensorHom_id] using hg X Y⟩,
         Category.id_comp g, fun h hh => ?_⟩
       exact CommIndAlgebra.Mod.Hom.ext (by simpa only [Category.id_comp] using hh) }, rfl⟩

/-- Any two extensions of scalars `M_B` of `M` along `B` are isomorphic `B`-modules. -/
theorem CommIndAlgebra.ExtensionOfScalars.nonempty_iso {A : CommIndAlgebra C} {B : A.Algebra}
    {M : A.Mod} (E₁ E₂ : CommIndAlgebra.ExtensionOfScalars B M) :
    Nonempty (E₁.obj ≅ E₂.obj) := by
  obtain ⟨f, hf, -⟩ := E₁.universal E₂.obj E₂.unit E₂.isLinear
  obtain ⟨g, hg, -⟩ := E₂.universal E₁.obj E₁.unit E₁.isLinear
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact (E₁.universal E₁.obj E₁.unit E₁.isLinear).unique
      (y₁ := (f ≫ g : E₁.obj ⟶ E₁.obj)) (y₂ := 𝟙 E₁.obj)
      (by change E₁.unit ≫ f.hom ≫ g.hom = E₁.unit; rw [← Category.assoc, hf, hg])
      (Category.comp_id E₁.unit)
  · exact (E₂.universal E₂.obj E₂.unit E₂.isLinear).unique
      (y₁ := (g ≫ f : E₂.obj ⟶ E₂.obj)) (y₂ := 𝟙 E₂.obj)
      (by change E₂.unit ≫ g.hom ≫ f.hom = E₂.unit; rw [← Category.assoc, hg, hf])
      (Category.comp_id E₂.unit)

end Extension

section Dimension

/-- Degenerate case: the dimension of the unit object is `1`.
Catalogue: qt-def-dimension-of-a-rigid-a-module. -/
theorem canonicalDim_tensorUnit (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] : SymmetricCategory.canonicalDim (𝟙_ D) = 𝟙 (𝟙_ D) := by
  simp only [SymmetricCategory.canonicalDim, braiding_tensorUnit_left]
  change (ρ_ (𝟙_ D)).inv ≫ ((λ_ (𝟙_ D)).hom ≫ (ρ_ (𝟙_ D)).inv) ≫ (ρ_ (𝟙_ D)).hom = _
  simp only [unitors_equal, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- In `Vec_ℚ` (`C = Vec_ℚ`, `A = ℚ`), `dim ℚ² = 2`.
Catalogue: qt-def-dimension-of-a-rigid-a-module. -/
theorem canonicalDim_fgModuleCat_fin_two :
    SymmetricCategory.canonicalDim (FGModuleCat.of ℚ (Fin 2 → ℚ)) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [SymmetricTensorSanity.canonicalDim_fgModuleCat]
  congr 1
  change ((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) = 2
  simp only [Module.finrank_fin_fun, Nat.cast_ofNat]

end Dimension

namespace SplittingAlgebraPrep

noncomputable section

section Yoneda

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism `f : A → B` of commutative monoid objects of `C` makes the algebra
`Hom(-, B)` an `Hom(-, A)`-algebra, with unit homomorphism postcomposition with `f`. -/
def algebraOfMonHom (A B : C) [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (hA : ∃ X : C, Nontrivial (X ⟶ A)) (hB : ∃ X : C, Nontrivial (X ⟶ B)) (f : A ⟶ B)
    [IsMonHom f] : (commIndAlgebraOfCommMonObj A hA).Algebra where
  toCommIndAlgebra := commIndAlgebraOfCommMonObj B hB
  algebraMap := yoneda.map f
  isMonoidal := isMonoidal_yoneda_map_of_isMonHom A B hA hB f

end Yoneda

section Extension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : CommIndAlgebra C} (B : A.Algebra)

/-- The morphism of ind-objects `B → N`, `b ↦ n₀ · b`, of a `B`-module `N` and an element
`n₀ ∈ N(𝟙)`. -/
def actOn (N : B.toCommIndAlgebra.Mod) (n₀ : N.obj.obj (𝟙_ Cᵒᵖ)) : B.obj ⟶ N.obj where
  app Y := ↾fun b => N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b))
  naturality Y Y' f := by
    ext b
    have h := types_congr_hom (N.act_natural_right (𝟙_ Cᵒᵖ) f) (n₀, b)
    change N.obj.map (λ_ Y').hom (N.act (𝟙_ Cᵒᵖ) Y' (n₀, B.obj.map f b)) =
      N.obj.map f (N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b)))
    change N.act (𝟙_ Cᵒᵖ) Y' (n₀, B.obj.map f b) =
      N.obj.map (𝟙_ Cᵒᵖ ◁ f) (N.act (𝟙_ Cᵒᵖ) Y (n₀, b)) at h
    rw [h, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      leftUnitor_naturality]

/-- `b ↦ n₀ · b` is a morphism of `B`-modules from the regular module. -/
def actOnHom (N : B.toCommIndAlgebra.Mod) (n₀ : N.obj.obj (𝟙_ Cᵒᵖ)) :
    CommIndAlgebra.Mod.Hom (CommIndAlgebra.regularMod B.toCommIndAlgebra) N where
  hom := actOn B N n₀
  comm X Y := by
    ext ⟨b, b'⟩
    have h := types_congr_hom (N.act_assoc (𝟙_ Cᵒᵖ) X Y) ((n₀, b), b')
    have h' := types_congr_hom (N.act_natural_left (λ_ X).hom Y) (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b')
    change N.obj.map (α_ (𝟙_ Cᵒᵖ) X Y).hom (N.act (𝟙_ Cᵒᵖ ⊗ X) Y (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b'))
      = N.act (𝟙_ Cᵒᵖ) (X ⊗ Y) (n₀, Functor.LaxMonoidal.μ B.obj X Y (b, b')) at h
    change N.act X Y (N.obj.map (λ_ X).hom (N.act (𝟙_ Cᵒᵖ) X (n₀, b)), b') =
      N.obj.map ((λ_ X).hom ▷ Y) (N.act (𝟙_ Cᵒᵖ ⊗ X) Y (N.act (𝟙_ Cᵒᵖ) X (n₀, b), b')) at h'
    change N.obj.map (λ_ (X ⊗ Y)).hom
        (N.act (𝟙_ Cᵒᵖ) (X ⊗ Y) (n₀, Functor.LaxMonoidal.μ B.obj X Y (b, b'))) =
      N.act X Y (N.obj.map (λ_ X).hom (N.act (𝟙_ Cᵒᵖ) X (n₀, b)), b')
    rw [h', ← h, ← Functor.map_comp_apply, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/-- For every `A`-algebra `B`, the regular `B`-module is the extension of scalars of the
regular `A`-module along `B`, `A ⊗_A B = B`, with unit the unit homomorphism `A → B`. -/
def extensionOfRegular :
    CommIndAlgebra.ExtensionOfScalars B (CommIndAlgebra.regularMod A) where
  obj := CommIndAlgebra.regularMod B.toCommIndAlgebra
  unit := B.algebraMap
  isLinear X Y := NatTrans.IsMonoidal.tensor (τ := B.algebraMap) X Y
  universal N g hg := by
    let n₀ : N.obj.obj (𝟙_ Cᵒᵖ) := g.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε A.obj PUnit.unit)
    refine ⟨actOnHom B N n₀, ?_, fun h hh => ?_⟩
    · ext Y a
      have h1 := types_congr_hom (hg (𝟙_ Cᵒᵖ) Y) (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)
      have h2 := types_congr_hom (Functor.LaxMonoidal.left_unitality A.obj Y) (PUnit.unit, a)
      change g.app (𝟙_ Cᵒᵖ ⊗ Y)
          (Functor.LaxMonoidal.μ A.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)) =
        N.act (𝟙_ Cᵒᵖ) Y (n₀, B.algebraMap.app Y a) at h1
      change a = A.obj.map (λ_ Y).hom
        (Functor.LaxMonoidal.μ A.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε A.obj PUnit.unit, a)) at h2
      change N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, B.algebraMap.app Y a)) = g.app Y a
      rw [← h1]
      exact (NatTrans.naturality_apply g (λ_ Y).hom _).symm.trans (congrArg _ h2.symm)
    · apply CommIndAlgebra.Mod.Hom.ext
      ext Y b
      have h1 := types_congr_hom (h.comm (𝟙_ Cᵒᵖ) Y) (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)
      have h2 := types_congr_hom (Functor.LaxMonoidal.left_unitality B.obj Y) (PUnit.unit, b)
      have h3 := types_congr_hom (NatTrans.congr_app hh (𝟙_ Cᵒᵖ))
        (Functor.LaxMonoidal.ε A.obj PUnit.unit)
      have h4 := types_congr_hom (NatTrans.IsMonoidal.unit (τ := B.algebraMap)) PUnit.unit
      change h.hom.app (𝟙_ Cᵒᵖ ⊗ Y)
          (Functor.LaxMonoidal.μ B.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)) =
        N.act (𝟙_ Cᵒᵖ) Y (h.hom.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε B.obj PUnit.unit), b) at h1
      change b = B.obj.map (λ_ Y).hom
        (Functor.LaxMonoidal.μ B.obj (𝟙_ Cᵒᵖ) Y (Functor.LaxMonoidal.ε B.obj PUnit.unit, b)) at h2
      change h.hom.app (𝟙_ Cᵒᵖ) (B.algebraMap.app (𝟙_ Cᵒᵖ)
        (Functor.LaxMonoidal.ε A.obj PUnit.unit)) = n₀ at h3
      change B.algebraMap.app (𝟙_ Cᵒᵖ) (Functor.LaxMonoidal.ε A.obj PUnit.unit) =
        Functor.LaxMonoidal.ε B.obj PUnit.unit at h4
      change h.hom.app Y b = N.obj.map (λ_ Y).hom (N.act (𝟙_ Cᵒᵖ) Y (n₀, b))
      rw [← h3, h4, ← h1]
      exact (congrArg _ h2).trans (NatTrans.naturality_apply h.hom (λ_ Y).hom _)

end Extension

section Rat

open ModuleCat.MonModuleEquivalenceAlgebra

/-- The unit homomorphism `ℚ → ℚ × ℚ`, `a ↦ (a, a)`, the unit of the monoid object
`ℚ × ℚ`, is a morphism of monoid objects from the unit algebra `ℚ`. -/
instance isMonHomRatSplitOne : IsMonHom (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) where
  one_hom := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
  mul_hom := by
    change (λ_ _).hom ≫ _ = _
    rw [← leftUnitor_naturality, tensorHom_def', Category.assoc, MonObj.one_mul]

end Rat

end

end SplittingAlgebraPrep

noncomputable section PrepWitness

open SplittingAlgebraPrep ModuleCat.MonModuleEquivalenceAlgebra

/-- EGNO §9.10, `A`-algebra (for `C = Vec_ℚ`, `A = ℚ`, where `A`-algebras are commutative
`ℚ`-algebras): the split algebra `B = ℚ × ℚ = Fun({0, 1}, ℚ)` with its unit homomorphism
`1 : ℚ → ℚ × ℚ`, `a ↦ (a, a)`, an `A`-algebra that is not `A` itself
(`ratSplitOverRat_prepWitness_algebraMap_not_surjective`).
Catalogue: qt-def-a-algebra. -/
def ratSplitOverRat_prepWitness : CommIndAlgebra.Algebra ratUnitAlgebra :=
  algebraOfMonHom (𝟙_ (ModuleCat.{0} ℚ)) ratSplitObj
    (exists_nontrivial_hom_of_ne_zero _ (1 : ℚ) (one_ne_zero : (1 : ℚ) ≠ 0))
    (exists_nontrivial_hom_of_ne_zero ratSplitObj ((1, 1) : ℚ × ℚ)
      fun h => one_ne_zero (congrArg _root_.Prod.fst h))
    MonObj.one

/-- EGNO §9.10, extension of scalars (for `C = Vec_ℚ`, `A = ℚ`, `B = ℚ × ℚ`): the free module
`M = ℚ ∈ C_A` has `M_B = ℚ ⊗_ℚ (ℚ × ℚ) = ℚ × ℚ`, the regular `B`-module, with
`m ↦ m ⊗ 1 = (m, m)`.
Catalogue: qt-def-extension-of-scalars. -/
def ratExtensionToSplit_prepWitness :
    CommIndAlgebra.ExtensionOfScalars ratSplitOverRat_prepWitness
      (CommIndAlgebra.regularMod ratUnitAlgebra) :=
  extensionOfRegular ratSplitOverRat_prepWitness

/-- The `A`-algebra `ℚ × ℚ` is not `A`: its unit homomorphism `ℚ → ℚ × ℚ` is not onto (the
idempotent `(1, 0)` is not in its image).
Catalogue: qt-def-a-algebra. -/
theorem ratSplitOverRat_prepWitness_algebraMap_not_surjective :
    ¬ Function.Surjective
      (ratSplitOverRat_prepWitness.algebraMap.app (op (𝟙_ (ModuleCat.{0} ℚ)))) := by
  intro hs
  obtain ⟨a, ha⟩ := hs (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, 0)))
  change a ≫ (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) = _ at ha
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj => f.hom (1 : ℚ)) ha
  simp only [inverseObj_one, ModuleCat.hom_ofHom] at h
  change algebraMap ℚ (ℚ × ℚ) (a.hom 1) = (1 : ℚ) • ((1, 0) : ℚ × ℚ) at h
  rw [one_smul] at h
  obtain ⟨x, hx⟩ : ∃ x : ℚ, algebraMap ℚ (ℚ × ℚ) x = ((1, 0) : ℚ × ℚ) := ⟨_, h⟩
  have h1 : (algebraMap ℚ (ℚ × ℚ) x).1 = 1 := congrArg _root_.Prod.fst hx
  have h2 : (algebraMap ℚ (ℚ × ℚ) x).2 = 0 := congrArg _root_.Prod.snd hx
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  rw [h1] at h2
  exact one_ne_zero h2

/-- An `A`-algebra need not be `A`: in `Vec_ℚ` there are an algebra `A` (the unit algebra `ℚ`)
and an `A`-algebra (the split algebra `ℚ × ℚ`) whose unit homomorphism is not invertible.
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.exists_not_isIso_algebraMap_rat :
    ∃ (A : CommIndAlgebra (ModuleCat.{0} ℚ)) (B : A.Algebra), ¬ IsIso B.algebraMap :=
  ⟨ratUnitAlgebra, ratSplitOverRat_prepWitness, fun _ =>
    ratSplitOverRat_prepWitness_algebraMap_not_surjective
      ((isIso_iff_bijective
        (ratSplitOverRat_prepWitness.algebraMap.app (op (𝟙_ (ModuleCat.{0} ℚ))))).mp
          inferInstance).2⟩

/-- Non-example: the inclusion `ℚ → ℚ × ℚ`, `a ↦ (a, 0)`, which does not preserve the unit, is the
unit homomorphism of no `A`-algebra structure on the split algebra `ℚ × ℚ` (`A = ℚ`): no
`A`-algebra `B` has an isomorphism `B ≅ Hom(-, ℚ × ℚ)`, compatible with the multiplications and
units, that carries the unit homomorphism of `B` to postcomposition with `a ↦ (a, 0)`.
Catalogue: qt-def-a-algebra. -/
theorem CommIndAlgebra.Algebra.not_exists_algebraMap_eq_inl_rat :
    ¬ ∃ (B : ratUnitAlgebra.Algebra) (e : B.obj ≅ yoneda.obj ratSplitObj),
      B.algebraMap ≫ e.hom = yoneda.map
          (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) ∧
        letI := yonedaMonLaxMonoidal ratSplitObj
        NatTrans.IsMonoidal e.hom := by
  let _ := yonedaMonLaxMonoidal ratSplitObj
  rintro ⟨B, e, h, he⟩
  have hu := types_congr_hom (NatTrans.IsMonoidal.unit (τ := B.algebraMap ≫ e.hom)) PUnit.unit
  rw [h] at hu
  change (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ)) ≫
    (ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) =
      (MonObj.one : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj) at hu
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ratSplitObj => (f.hom (1 : ℚ)).2) hu
  simp only [inverseObj_one, ModuleCat.hom_ofHom] at h1
  change (0 : ℚ) = (_root_.Algebra.algebraMap ℚ (ℚ × ℚ) 1).2 at h1
  rw [map_one] at h1
  exact zero_ne_one h1

end PrepWitness

/-- Agreement for `Vect_k` (Mathlib's `ModuleCat k` with `ModuleCat.monoidalCategory` and
`ModuleCat.MonoidalCategory.symmetricCategory`): morphisms `U ⟶ V` are the `k`-linear maps, the
unit object is `k`, the tensor product of objects is `U ⊗[k] V`, linear maps tensor by
`u ⊗ v ↦ f u ⊗ g v`, the associator is `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`, the symmetry is
`u ⊗ v ↦ v ⊗ u`, and `β_{V,U} ∘ β_{U,V} = id`.
Catalogue: qt-def-category-of-modules-over-a-ring. -/
theorem moduleCat_vect_agreement (k : Type u) [Field k] :
    (∀ U V : ModuleCat.{u} k, Nonempty ((U ⟶ V) ≃ (U →ₗ[k] V))) ∧
      ((𝟙_ (ModuleCat.{u} k) : Type u) = k) ∧
      (∀ U V : ModuleCat.{u} k, ((U ⊗ V : ModuleCat.{u} k) : Type u) = (U ⊗[k] V)) ∧
      (∀ (U U' V V' : ModuleCat.{u} k) (f : U ⟶ U') (g : V ⟶ V') (u : U) (v : V),
        (f ⊗ₘ g).hom (u ⊗ₜ[k] v) = f.hom u ⊗ₜ[k] g.hom v) ∧
      (∀ (U V W : ModuleCat.{u} k) (u : U) (v : V) (w : W),
        (α_ U V W).hom.hom ((u ⊗ₜ[k] v) ⊗ₜ[k] w) = u ⊗ₜ[k] (v ⊗ₜ[k] w)) ∧
      (∀ (U V : ModuleCat.{u} k) (u : U) (v : V), (β_ U V).hom.hom (u ⊗ₜ[k] v) = v ⊗ₜ[k] u) ∧
      (∀ U V : ModuleCat.{u} k, (β_ U V).hom ≫ (β_ V U).hom = 𝟙 (U ⊗ V)) :=
  ⟨fun _ _ => ⟨ModuleCat.homEquiv⟩, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun U V => SymmetricCategory.symmetry U V⟩

/-- Agreement for the dimension of a rigid object (the realising declaration is
`SymmetricCategory.canonicalDim` of `Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric`):
`dim X` is the source's composite `𝟙 → X ⊗ Xᘁ ≅ Xᘁ ⊗ X → 𝟙`, coevaluation, then the symmetry,
then evaluation; the category being symmetric, the symmetry may be read either way round
(`β_{X,Xᘁ} = β_{Xᘁ,X}⁻¹`), so the source's unnamed convention does not matter.
Catalogue: qt-def-dimension-of-a-rigid-a-module. -/
theorem canonicalDim_eq_coev_symmetry_ev {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X : D) [HasRightDual X] :
    SymmetricCategory.canonicalDim X = η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ ∧
      SymmetricCategory.canonicalDim X = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ ε_ X Xᘁ :=
  ⟨rfl, congrArg (fun f => η_ X Xᘁ ≫ f ≫ ε_ X Xᘁ)
    (SymmetricCategory.braiding_swap_eq_inv_braiding Xᘁ X)⟩

/-- In `Vect_ℚ`, `dim (ℚ³ ⊗ ℚ²) = 3 · 2 = 6`: the monoidal product of `ModuleCat ℚ` is the
tensor product of vector spaces, not the direct sum (whose dimension would be `3 + 2 = 5`).
Catalogue: qt-def-category-of-modules-over-a-ring. -/
theorem moduleCat_finrank_tensor_fin_three_fin_two :
    Module.finrank ℚ
      ((ModuleCat.of ℚ (Fin 3 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) : ModuleCat.{0} ℚ) : Type) =
      6 := by
  change Module.finrank ℚ ((Fin 3 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) = 6
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- In `Vect_ℚ`, the symmetry `β : ℚ² ⊗ ℚ² → ℚ² ⊗ ℚ²` is not the identity: it sends
`e₀ ⊗ e₁` to `e₁ ⊗ e₀`, and the functional `x ⊗ y ↦ x₀ y₁` takes the value `1` on the first
and `0` on the second.
Catalogue: qt-def-category-of-modules-over-a-ring. -/
theorem moduleCat_braiding_ne_id_fin_two :
    (β_ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 2 → ℚ))).hom ≠
      𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ)) := by
  intro h
  have h1 := congrArg (fun f : ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) ⟶
      ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ) =>
    f.hom ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))) h
  change (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) =
    (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) at h1
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0)
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1))) h1
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
    LinearMap.mul_apply', Pi.single_apply] at h2
  norm_num at h2

end CategoryTheory
