import Canon.CategoryTheory.Monoidal.TensorOver
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for `CategoryTheory.MonoidalCategory.TensorOver`

* `ofIsColimit`, `nonempty_isColimit`: a tensor product over `A` is the same as a colimit cofork,
  in Mathlib's sense, on the two morphisms; `tensorBimod_X_eq`: Mathlib's tensor product of
  bimodules is one.
* `existsUnique_iso`, `epi_π`: it is unique up to a unique isomorphism, and the canonical
  morphism is an epimorphism; `nonempty_of_abelian`: it exists in an abelian category.
* `nonempty_isColimit_cokernelCofork`, `ofCokernel`: in a preadditive category it is the
  cokernel of the difference of the two morphisms.
* `ofRegularRight`, `ofRegularLeft`, `ofUnit`: `M ⊗_A A = M`, `A ⊗_A N = N` and
  `M ⊗_𝟙 N = M ⊗ N`.
* The polynomial algebra `ℚ[X]` acting on itself, in the abelian monoidal category of
  `ℚ`-vector spaces: the tensor product is `ℚ[X]`, with `X ⊗ 1` and `1 ⊗ X` identified and not
  zero.
* The monoid of truth values acting on itself, in the category of types: the canonical morphism
  is surjective, identifies `(true, false)` with `(false, true)` but not with `(true, true)`,
  and is not an isomorphism.
-/

namespace CategoryTheory.MonoidalCategory.TensorOverSanity

open Limits MonObj

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C} {p : M ⊗ A ⟶ M}
  {q : A ⊗ N ⟶ N}

/-- A colimit cofork on the two morphisms, in Mathlib's sense, is a tensor product over `A`. -/
def ofIsColimit (c : Cofork (p ▷ N) ((α_ M A N).hom ≫ M ◁ q)) (hc : IsColimit c) :
    TensorOver p q where
  pt := c.pt
  π := c.π
  condition := by simpa using c.condition
  existsUnique_desc f hf := Cofork.IsColimit.existsUnique hc f (by simpa using hf)

/-- Conversely the canonical morphism of a tensor product over `A` is a coequalizer, in
Mathlib's sense, of the two morphisms. -/
theorem nonempty_isColimit (T : TensorOver p q) :
    ∃ w : p ▷ N ≫ T.π = ((α_ M A N).hom ≫ M ◁ q) ≫ T.π,
      Nonempty (IsColimit (Cofork.ofπ T.π w)) := by
  have w : p ▷ N ≫ T.π = ((α_ M A N).hom ≫ M ◁ q) ≫ T.π := by simpa using T.condition
  exact ⟨w, ⟨Cofork.IsColimit.ofExistsUnique fun s =>
    T.existsUnique_desc s.π (by simpa using s.condition)⟩⟩

/-- The canonical morphism is an epimorphism. -/
theorem epi_π (T : TensorOver p q) : Epi T.π :=
  ⟨fun g h hgh => (T.existsUnique_desc (T.π ≫ g) (by
    rw [← Category.assoc, T.condition]; simp)).unique rfl hgh.symm⟩

/-- Two tensor products over `A` are isomorphic, by exactly one isomorphism that carries one
canonical morphism to the other. -/
theorem existsUnique_iso (T T' : TensorOver p q) :
    ∃! e : T.pt ≅ T'.pt, T.π ≫ e.hom = T'.π := by
  obtain ⟨a, ha, -⟩ := T.existsUnique_desc T'.π T'.condition
  obtain ⟨b, hb, -⟩ := T'.existsUnique_desc T.π T.condition
  have := epi_π T
  have := epi_π T'
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun e he => Iso.ext ?_⟩
  · rw [← cancel_epi T.π, reassoc_of% ha, hb, Category.comp_id]
  · rw [← cancel_epi T'.π, reassoc_of% hb, ha, Category.comp_id]
  · rw [← cancel_epi T.π, he, ha]

/-- A tensor product over `A` exists as soon as the two morphisms have a coequalizer. -/
theorem nonempty_of_hasCoequalizer [HasCoequalizer (p ▷ N) ((α_ M A N).hom ≫ M ◁ q)] :
    Nonempty (TensorOver p q) :=
  ⟨ofIsColimit _ (colimit.isColimit _)⟩

/-- If the canonical morphism is an isomorphism, the two morphisms `p ⊗ id` and `id ⊗ q` are
equal: `M ⊗ N` itself is a tensor product over `A` only then. -/
theorem eq_of_isIso_π (T : TensorOver p q) [IsIso T.π] :
    p ▷ N = (α_ M A N).hom ≫ M ◁ q := by
  rw [← cancel_mono T.π, T.condition, Category.assoc]

/-- In an abelian monoidal category, the setting of the source, a tensor product over `A`
exists. -/
theorem nonempty_of_abelian {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
    {A M N : C} (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N) : Nonempty (TensorOver p q) :=
  nonempty_of_hasCoequalizer

/-- The tensor product over `A` formed with the chosen coequalizer. -/
noncomputable def ofCoequalizer (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N)
    [HasCoequalizer (p ▷ N) ((α_ M A N).hom ≫ M ◁ q)] : TensorOver p q :=
  ofIsColimit _ (colimit.isColimit _)

/-- Mathlib's tensor product of bimodules over a monoid object, `Bimod.TensorBimod.X`, is the
object of the tensor product formed with the chosen coequalizer. -/
theorem tensorBimod_X_eq [HasCoequalizers C] {R S T : Mon C} (P : Bimod R S) (Q : Bimod S T) :
    Bimod.TensorBimod.X P Q = (ofCoequalizer P.actRight Q.actLeft).pt :=
  rfl

/-- The canonical morphism of the tensor product formed with the chosen coequalizer is the
coequalizer projection. -/
theorem ofCoequalizer_π (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N)
    [HasCoequalizer (p ▷ N) ((α_ M A N).hom ≫ M ◁ q)] :
    (ofCoequalizer p q).π = coequalizer.π (p ▷ N) ((α_ M A N).hom ≫ M ◁ q) :=
  rfl

/-- In a preadditive monoidal category the canonical morphism of a tensor product over `A` is a
cokernel of the difference `p ⊗ id - id ⊗ q`. -/
theorem nonempty_isColimit_cokernelCofork [Preadditive C] (T : TensorOver p q) :
    ∃ w : (p ▷ N - (α_ M A N).hom ≫ M ◁ q) ≫ T.π = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ T.π w)) := by
  obtain ⟨w, ⟨h⟩⟩ := nonempty_isColimit T
  exact ⟨by rw [Preadditive.sub_comp, w, sub_self],
    ⟨(Preadditive.isColimitCokernelCoforkOfCofork h).ofIsoColimit
      (Cofork.ext (Iso.refl _) (by simp))⟩⟩

/-- Conversely a cokernel of the difference `p ⊗ id - id ⊗ q` is a tensor product over `A`. -/
noncomputable def ofCokernel [Preadditive C] (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N)
    [HasCokernel (p ▷ N - (α_ M A N).hom ≫ M ◁ q)] : TensorOver p q :=
  ofIsColimit _ (Preadditive.isColimitCoforkOfCokernelCofork (colimit.isColimit _))

/-- The tensor product formed with the cokernel of the difference has the cokernel projection as
canonical morphism. -/
theorem ofCokernel_π [Preadditive C] (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N)
    [HasCokernel (p ▷ N - (α_ M A N).hom ≫ M ◁ q)] :
    (ofCokernel p q).π = cokernel.π (p ▷ N - (α_ M A N).hom ≫ M ◁ q) :=
  rfl

/-- Over the unit object, acting by the unit isomorphisms, the tensor product is `M ⊗ N` with
the identity as canonical morphism. -/
def ofUnit (M N : C) : TensorOver (ρ_ M).hom (λ_ N).hom where
  pt := M ⊗ N
  π := 𝟙 _
  condition := by simp
  existsUnique_desc f _ := ⟨f, Category.id_comp f, fun g hg => by simpa using hg⟩

/-- `M ⊗_A A = M`: for a right module `M` over an algebra `A`, with action `p` obeying the unit
and associativity laws, `M` with the action as canonical morphism is a tensor product of `M` and
the regular left module `A`. -/
def ofRegularRight [MonObj A] (p : M ⊗ A ⟶ M) (h₁ : M ◁ η[A] ≫ p = (ρ_ M).hom)
    (h₂ : M ◁ μ[A] ≫ p = (α_ M A A).inv ≫ p ▷ A ≫ p) : TensorOver p μ[A] where
  pt := M
  π := p
  condition := by rw [h₂, Iso.hom_inv_id_assoc]
  existsUnique_desc f hf := by
    refine ⟨(ρ_ M).inv ≫ M ◁ η[A] ≫ f, ?_, fun g hg => ?_⟩
    · calc p ≫ (ρ_ M).inv ≫ M ◁ η[A] ≫ f
          = (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ η[A] ≫ p ▷ A ≫ f := by
            rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
        _ = (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ η[A] ≫ (α_ M A A).hom ≫ M ◁ μ[A] ≫ f := by rw [hf]
        _ = (ρ_ (M ⊗ A)).inv ≫ (α_ M A (𝟙_ C)).hom ≫ M ◁ (A ◁ η[A] ≫ μ[A]) ≫ f := by
            rw [associator_naturality_right_assoc, whiskerLeft_comp_assoc]
        _ = f := by
            rw [MonObj.mul_one]
            monoidal
    · rw [← hg, ← Category.assoc (M ◁ η[A]), h₁, Iso.inv_hom_id_assoc]

/-- `A ⊗_A N = N`: for a left module `N` over an algebra `A`, with action `q` obeying the unit
and associativity laws, `N` with the action as canonical morphism is a tensor product of the
regular right module `A` and `N`. -/
def ofRegularLeft [MonObj A] (q : A ⊗ N ⟶ N) (h₁ : η[A] ▷ N ≫ q = (λ_ N).hom)
    (h₂ : μ[A] ▷ N ≫ q = (α_ A A N).hom ≫ A ◁ q ≫ q) : TensorOver μ[A] q where
  pt := N
  π := q
  condition := h₂
  existsUnique_desc f hf := by
    have hf' : A ◁ q ≫ f = (α_ A A N).inv ≫ μ[A] ▷ N ≫ f := by
      rw [hf, Iso.inv_hom_id_assoc]
    refine ⟨(λ_ N).inv ≫ η[A] ▷ N ≫ f, ?_, fun g hg => ?_⟩
    · calc q ≫ (λ_ N).inv ≫ η[A] ▷ N ≫ f
          = (λ_ (A ⊗ N)).inv ≫ η[A] ▷ (A ⊗ N) ≫ A ◁ q ≫ f := by
            rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        _ = (λ_ (A ⊗ N)).inv ≫ η[A] ▷ (A ⊗ N) ≫ (α_ A A N).inv ≫ μ[A] ▷ N ≫ f := by rw [hf']
        _ = (λ_ (A ⊗ N)).inv ≫ (α_ (𝟙_ C) A N).inv ≫ (η[A] ▷ A ≫ μ[A]) ▷ N ≫ f := by
            rw [associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
        _ = f := by
            rw [MonObj.one_mul]
            monoidal
    · rw [← hg, ← Category.assoc (η[A] ▷ N), h₁, Iso.inv_hom_id_assoc]

end General

section Bool

/-- Conjunction of truth values, as a morphism of the cartesian monoidal category of types: the
monoid of truth values acting on itself. -/
def band : (Bool : Type) ⊗ Bool ⟶ Bool :=
  ↾fun x => x.1 && x.2

/-- The truth values, with conjunction as canonical morphism, are a tensor product of the monoid
of truth values with itself over itself. -/
def boolSelf : TensorOver band band where
  pt := Bool
  π := band
  condition := by
    ext ⟨⟨a, b⟩, c⟩
    exact Bool.and_assoc a b c
  existsUnique_desc f hf := by
    refine ⟨↾fun b => f (b, true), ?_, fun g hg => ?_⟩
    · ext ⟨a, b⟩
      have h : f (a && b, true) = f (a, b && true) :=
        ConcreteCategory.congr_hom (CC := fun X ↦ X) hf ((a, b), true)
      rw [Bool.and_true] at h
      exact h
    · ext b
      have h : g (b && true) = f (b, true) :=
        ConcreteCategory.congr_hom (CC := fun X ↦ X) hg (b, true)
      rw [Bool.and_true] at h
      exact h

/-- The monoid of truth values has a tensor product with itself over itself. -/
theorem nonempty_tensorOver_band : Nonempty (TensorOver band band) :=
  ⟨boolSelf⟩

/-- The canonical morphism identifies `(true, false)` with `(false, true)`: the truth value
`false` may be moved across the tensor sign. -/
theorem π_true_false (T : TensorOver band band) : T.π (true, false) = T.π (false, true) :=
  (ConcreteCategory.congr_hom (CC := fun X ↦ X) T.condition ((true, false), true)).symm

/-- The canonical morphism does not identify `(true, true)` with `(false, true)`. -/
theorem π_true_true_ne (T : TensorOver band band) : T.π (true, true) ≠ T.π (false, true) := by
  obtain ⟨g, hg, -⟩ := T.existsUnique_desc band boolSelf.condition
  intro h
  have h₁ : g (T.π (true, true)) = true :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) hg (true, true)
  have h₂ : g (T.π (false, true)) = false :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) hg (false, true)
  rw [h, h₂] at h₁
  exact absurd h₁ (by decide)

/-- The canonical morphism is surjective. -/
theorem surjective_π (T : TensorOver band band) : Function.Surjective T.π :=
  (epi_iff_surjective T.π).1 (epi_π T)

/-- The canonical morphism is not an isomorphism: the product of the truth values with
themselves, with the identity, is not their tensor product over themselves. -/
theorem not_isIso_π (T : TensorOver band band) : ¬ IsIso T.π := by
  intro _
  have h : ((false, true) : Bool × Bool) = (true, false) :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) (eq_of_isIso_π T) ((true, false), true)
  exact absurd h (by decide)

end Bool

section Polynomial

open Polynomial TensorProduct

/-- Multiplication of polynomials over `ℚ`, as a morphism of the monoidal category of
`ℚ`-vector spaces: the algebra `ℚ[X]` acting on itself. -/
noncomputable def polyMul : ModuleCat.of ℚ ℚ[X] ⊗ ModuleCat.of ℚ ℚ[X] ⟶ ModuleCat.of ℚ ℚ[X] :=
  ModuleCat.ofHom (LinearMap.mul' ℚ ℚ[X])

/-- Multiplication of polynomials has the same composite with the two morphisms. -/
theorem polyMul_condition : polyMul ▷ ModuleCat.of ℚ ℚ[X] ≫ polyMul =
    (α_ _ _ _).hom ≫ ModuleCat.of ℚ ℚ[X] ◁ polyMul ≫ polyMul := by
  ext : 1
  refine TensorProduct.ext_threefold fun a b c => ?_
  exact mul_assoc a b c

/-- In the abelian monoidal category of `ℚ`-vector spaces, the polynomial algebra with
multiplication as canonical morphism is a tensor product of `ℚ[X]` with itself over `ℚ[X]`. -/
noncomputable def polySelf : TensorOver polyMul polyMul :=
  letI : MonObj (ModuleCat.of ℚ ℚ[X]) :=
    ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ ℚ[X])
  ofRegularRight (A := ModuleCat.of ℚ ℚ[X]) polyMul (MonObj.mul_one _) (MonObj.mul_assoc_flip _)

/-- Its canonical morphism is the multiplication. -/
theorem polySelf_π : polySelf.π = polyMul :=
  rfl

/-- Every tensor product of `ℚ[X]` with itself over `ℚ[X]` identifies `X ⊗ 1` with `1 ⊗ X`: the
scalar `X` may be moved across the tensor sign. -/
theorem π_X_tmul_one (T : TensorOver polyMul polyMul) :
    T.π.hom ((X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) = T.π.hom ((1 : ℚ[X]) ⊗ₜ[ℚ] (X : ℚ[X])) := by
  have h : T.π.hom ((1 * X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) =
      T.π.hom ((1 : ℚ[X]) ⊗ₜ[ℚ] (X * 1 : ℚ[X])) :=
    congrArg (fun f => f.hom (((1 : ℚ[X]) ⊗ₜ[ℚ] (X : ℚ[X])) ⊗ₜ[ℚ] (1 : ℚ[X]))) T.condition
  simpa using h

/-- The image of `X ⊗ 1` is not zero. -/
theorem π_X_tmul_one_ne_zero (T : TensorOver polyMul polyMul) :
    T.π.hom ((X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X])) ≠ 0 := by
  obtain ⟨g, hg, -⟩ := T.existsUnique_desc polyMul polyMul_condition
  intro h
  have h₁ : g.hom (T.π.hom ((X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]))) = (X * 1 : ℚ[X]) :=
    congrArg (fun f => f.hom ((X : ℚ[X]) ⊗ₜ[ℚ] (1 : ℚ[X]))) hg
  rw [h, map_zero, _root_.mul_one] at h₁
  exact X_ne_zero h₁.symm

end Polynomial

end CategoryTheory.MonoidalCategory.TensorOverSanity
