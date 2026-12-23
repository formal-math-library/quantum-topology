/-
Tests of symmetric monoidal functors out of symmetric monoidal Segal spaces.
-/
import Canon.Lemmas.HigherCat.HoCatLine
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Braided
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Cocycle
import Canon.FurtherNotions.HoTensorStructure
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of symmetric monoidal functors out of symmetric monoidal Segal spaces

* Mathlib's notion: for the symmetric monoidal structure of the homotopy category that the Segal
  space induces, the tensor structures of a functor are its structures of a braided functor
  (`bijective_ofBraided`); the identity has one (`nonempty_id`).
* Values: on the elements of a commutative monoid the dimension is multiplicative (`finrank_add`)
  and the unit goes to a line (`finrank_zero`), so that the constant functor at a plane has no
  tensor structure (`isEmpty_plane`).
* All structures: the tensor structures of the functor that sends every element of a commutative
  monoid to the unit are the symmetric cocycles (`exists_tensorIso_iff`), and the tensor products
  determine the unit (`eq_of_tensorIso_eq`).
* Signs: the identity of the even and odd lines has no tensor structure when the target exchanges
  two odd lines with a sign (`isEmpty_lines`).
-/

namespace FurtherNotions.HoTensorStructureSanity

universe w v u

open CategoryTheory MonoidalCategory HigherCat HoTensorStructure

section Braided

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (I : InducedComparisons A)

/-- A tensor structure is the structure of a braided functor. -/
theorem bijective_ofBraided {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]
    (V : hoCat (A.obj (1 : ℕ)) ⥤ C) : Function.Bijective fun _ : V.Braided => ofBraided I V :=
  HoTensorStructure.bijective_ofBraided I fun m =>
    I.isSymmetricMonoidal.isEquivalence_hoSegalFunctor m

include I in
/-- The identity is symmetric monoidal. -/
theorem nonempty_id : Nonempty (HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ))))) :=
  ⟨ofBraided I _⟩

end Braided

section Dimension

variable {M : Type u} [AddCommMonoid M] {k : Type v} [Field k]
  {V : hoCat ((gammaOne M).obj (1 : ℕ)) ⥤ ModuleCat.{v} k}

/-- The value at an element of a commutative monoid. -/
abbrev value (V : hoCat ((gammaOne M).obj (1 : ℕ)) ⥤ ModuleCat.{v} k) (x : M) : ModuleCat.{v} k :=
  V.obj (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) fun _ => x)

/-- The dimension at a sum is the product of the dimensions. -/
theorem finrank_add (S : HoTensorStructure (gammaOne M) V) (x y : M) :
    Module.finrank k (value V (x + y)) =
      Module.finrank k (value V x) * Module.finrank k (value V y) := by
  obtain ⟨h₁, h₂, h₃⟩ := gammaPush_pair M ![x, y]
  have h := (S.tensorIso.app (hoCat.mk (X := (gammaOne M).obj (2 : ℕ))
    ![x, y])).toLinearEquiv.finrank_eq
  change Module.finrank k (TensorProduct k (V.obj (hoCat.mk (gammaPush _ ![x, y])))
      (V.obj (hoCat.mk (gammaPush _ ![x, y])))) =
    Module.finrank k (V.obj (hoCat.mk (gammaPush (Fin.cases 0 ![1, 1]) ![x, y]))) at h
  rw [h₁, h₂, h₃, Module.finrank_tensorProduct] at h
  exact h.symm

/-- The unit goes to a line. -/
theorem finrank_zero (S : HoTensorStructure (gammaOne M) V) : Module.finrank k (value V 0) = 1 := by
  have h := (S.unitIso.app (hoCat.mk (X := (gammaOne M).obj (0 : ℕ))
    Fin.elim0)).toLinearEquiv.finrank_eq
  change Module.finrank k k = Module.finrank k (V.obj (hoCat.mk (gammaPush (M := M)
    (SegalGamma.unitHom (1 : ℕ)).hom.toFun Fin.elim0))) at h
  rw [Module.finrank_self] at h
  refine Eq.trans (congrArg (fun t => Module.finrank k (V.obj (hoCat.mk t))) (funext fun j => ?_))
    h.symm
  simp [gammaPush]

/-- The constant functor at a plane is not symmetric monoidal. -/
theorem isEmpty_plane : IsEmpty (HoTensorStructure (gammaOne M)
    ((Functor.const _).obj (ModuleCat.of k (Fin 2 → k)) :
      hoCat ((gammaOne M).obj (1 : ℕ)) ⥤ ModuleCat.{v} k)) := by
  refine ⟨fun S => ?_⟩
  have h := finrank_zero S
  change Module.finrank k (Fin 2 → k) = 1 at h
  simp at h

end Dimension

section Cocycle

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The tensor structures of the functor that sends every element of a commutative monoid to the
unit are the symmetric cocycles with values in the automorphisms of the unit. -/
theorem exists_tensorIso_iff {M : Type u} [AddCommMonoid M] (b : M → M → (𝟙_ C ≅ 𝟙_ C)) :
    (∃ S : HoTensorStructure (gammaOne M) (unitFunctor M C), ∀ x y : M,
      S.tensorIso.hom.app (hoCat.mk (X := (gammaOne M).obj (2 : ℕ)) ![x, y]) =
        (λ_ (𝟙_ C)).hom ≫ (b x y).hom) ↔
      (∀ x y z, (b y z).hom ≫ (b x (y + z)).hom = (b x y).hom ≫ (b (x + y) z).hom) ∧
        ∀ x y, b x y = b y x :=
  HoTensorStructure.exists_tensorIso_iff b

/-- The tensor products determine the unit. -/
theorem eq_of_tensorIso_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {V : hoCat (A.obj (1 : ℕ)) ⥤ C} {S S' : HoTensorStructure A V}
    (h : S.tensorIso = S'.tensorIso) : S = S' :=
  HoTensorStructure.eq_of_tensorIso_eq h

end Cocycle

section Koszul

attribute [local instance] lineMonoidal lineSuperSymmetric

/-- The pair of two odd lines, an object over `⟨2⟩`. -/
def oddPair : hoCat (lineGamma.obj (2 : ℕ)) :=
  lineObj ![(1, 0), (1, 0)]

/-- The exchange fixes the pair of two odd lines. -/
theorem exchange_oddPair :
    (hoCat.map (lineGamma.map (SegalGamma.ofFun ![2, 1]))).obj oddPair = oddPair :=
  congrArg lineObj (funext fun j => by fin_cases j <;> rfl)

/-- The identity of the lines is not symmetric monoidal for the signs of the Koszul rule. -/
theorem isEmpty_lines :
    IsEmpty (HoTensorStructure lineGamma (𝟭 (hoCat (lineGamma.obj (1 : ℕ))))) := by
  refine ⟨fun S => ?_⟩
  have hS : ∀ T, T = oddPair →
      lineSgn 0 (S.tensorIso.hom.app T) = lineSgn 0 (S.tensorIso.hom.app oddPair) := by
    rintro _ rfl
    rfl
  have h := congrArg (lineSgn 0) (S.braiding oddPair)
  obtain ⟨h₁, h₂, -⟩ := gammaPush_pair (ZMod 2 × signCocycles 0) ![(1, 0), (1, 0)]
  have d₁ : lineDeg ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 0))).obj oddPair) = 1 :=
    congrArg (fun t : Fin 1 → ZMod 2 × signCocycles 0 => (t 0).1) h₁
  have d₂ : lineDeg ((hoCat.map (lineGamma.map (SegalGamma.segalMorphism 2 1))).obj oddPair) = 1 :=
    congrArg (fun t : Fin 1 → ZMod 2 × signCocycles 0 => (t 0).1) h₂
  simp only [HoTensorStructure.tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom,
    Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.id_map, Functor.id_obj, eqToIso.hom,
    eqToIso.inv, lineSgn_comp, lineSgn_tensorHom, lineSgn_eqToHom, lineSgn_superBraiding_hom,
    hS _ exchange_oddPair, d₁, d₂, add_zero, zero_add] at h
  exact absurd (add_eq_right.1 h) (by decide)

end Koszul

end FurtherNotions.HoTensorStructureSanity
