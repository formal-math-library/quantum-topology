import Canon.Lemmas.ComplementaryLemmas.EquivariantForms.Derivative
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Endomorphism

/-!
# The complex of forms of a Lie algebra with a group action

The forms on a Lie algebra `L` with values in an `L`-module `V`, as a complex of vector spaces, with
the action of a group `K` that acts on `L` and `V` and with the contractions by the elements of `L`.
-/

noncomputable section

open CategoryTheory HopfAlgebra

universe u v w

namespace ComplementaryLemmas.EquivariantForms

variable (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] (V : Type w)
  [AddCommGroup V] [Module k V]

/-- The vector space of forms of degree `n`, which is zero for negative `n`. -/
def degree : ℤ → ModuleCat.{max v w} k
  | Int.ofNat p => ModuleCat.of k (L [⋀^Fin p]→ₗ[k] V)
  | Int.negSucc _ => ModuleCat.of k PUnit

variable [LieRingModule L V] [LieModule k L V]

/-- The differential on forms of degree `n`. -/
def degreeDifferential : ∀ n : ℤ, degree k L V n ⟶ degree k L V (n + 1)
  | Int.ofNat p => ModuleCat.ofHom (differential k L V p)
  | Int.negSucc _ => 0

/-- The complex of forms on `L` with values in `V`. -/
def complex : CochainComplex (ModuleCat.{max v w} k) ℤ :=
  CochainComplex.of (degree k L V) (degreeDifferential k L V) fun n => by
    rcases n with p | p
    · exact ModuleCat.hom_ext (LinearMap.ext (differential_differential p))
    · exact Limits.zero_comp

/-- The differential of the complex of forms. -/
theorem complex_d (n : ℤ) : (complex k L V).d n (n + 1) = degreeDifferential k L V n :=
  CochainComplex.of_d _ _ _

/-- The contraction of the complex of forms with an element of `L`. -/
def complexContraction : ∀ n : ℤ, L →ₗ[k] ((complex k L V).X (n + 1) ⟶ (complex k L V).X n)
  | Int.ofNat p => (ModuleCat.homLinearEquiv (S := k) (M := degree k L V (p + 1))
      (N := degree k L V p)).symm.toLinearMap ∘ₗ contraction k V p
  | Int.negSucc _ => 0

variable {L} in
/-- The Lie derivative on the complex of forms. -/
def complexLieDerivative (x : L) : ∀ n : ℤ, (complex k L V).X n ⟶ (complex k L V).X n
  | Int.ofNat p => ModuleCat.ofHom (lieDerivative V p x)
  | Int.negSucc _ => 0

/-- There are no forms of negative degree. -/
theorem subsingleton_negSucc (p : ℕ) : Subsingleton ((complex k L V).X (Int.negSucc p)) :=
  inferInstanceAs (Subsingleton PUnit)

variable {k L V}

/-- Cartan's formula on the complex of forms. -/
theorem complexContraction_comp_d (n : ℤ) (x : L) :
    complexContraction k L V n x ≫ (complex k L V).d n (n + 1) +
      (complex k L V).d (n + 1) (n + 1 + 1) ≫ complexContraction k L V (n + 1) x =
        complexLieDerivative k V x (n + 1) := by
  rw [complex_d, complex_d]
  rcases n with p | p | p
  · refine ModuleCat.hom_ext (LinearMap.ext fun θ => ?_)
    exact (add_comm _ _).trans (contraction_differential p x θ)
  · refine ModuleCat.hom_ext (LinearMap.ext fun θ => ?_)
    exact (zero_add _).trans (contraction_differential_zero x θ)
  · refine ModuleCat.hom_ext (LinearMap.ext fun θ => ?_)
    exact (subsingleton_negSucc k L V p).elim _ _

/-- Two contractions of the complex of forms anticommute. -/
theorem complexContraction_comp_complexContraction (n : ℤ) (x y : L) :
    complexContraction k L V (n + 1) x ≫ complexContraction k L V n y +
      complexContraction k L V (n + 1) y ≫ complexContraction k L V n x = 0 := by
  rcases n with p | p
  · exact ModuleCat.hom_ext (LinearMap.ext (contraction_contraction p y x))
  · refine ModuleCat.hom_ext (LinearMap.ext fun θ => ?_)
    exact (subsingleton_negSucc k L V p).elim _ _

/-- The commutator of a Lie derivative and a contraction on the complex of forms. -/
theorem complexContraction_comp_complexLieDerivative (n : ℤ) (x y : L) :
    complexContraction k L V n y ≫ complexLieDerivative k V x n -
      complexLieDerivative k V x (n + 1) ≫ complexContraction k L V n y =
        complexContraction k L V n ⁅x, y⁆ := by
  rcases n with p | p
  · exact ModuleCat.hom_ext (LinearMap.ext (lieDerivative_contraction p x y))
  · refine ModuleCat.hom_ext (LinearMap.ext fun θ => ?_)
    exact (subsingleton_negSucc k L V p).elim _ _

section Group

variable {K : Type*} [Group K] (α : Representation k K L) (ρ : Representation k K V)

/-- The translation of forms of degree `n` by an element of the group. -/
def degreeTranslation (x : K) : ∀ n : ℤ, (complex k L V).X n ⟶ (complex k L V).X n
  | Int.ofNat p => ModuleCat.ofHom (forms α ρ p x)
  | Int.negSucc _ => 𝟙 _

variable {α ρ} (hα : ∀ x y z, α x ⁅y, z⁆ = ⁅α x y, α x z⁆)
  (hρ : ∀ x (y : L) (v : V), ρ x ⁅y, v⁆ = ⁅α x y, ρ x v⁆)

/-- The translations of the complex of forms by the elements of the group. -/
def complexTranslation : K →* Aut (complex k L V) :=
  (Aut.unitsEndEquivAut (complex k L V)).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun x => CochainComplex.ofHom (degreeTranslation α ρ x) fun n => by
        rw [complex_d]
        rcases n with p | p
        · exact ModuleCat.hom_ext (LinearMap.ext fun θ => (forms_differential hα hρ p x θ).symm)
        · exact ((Category.id_comp _).trans Limits.zero_comp.symm)
      map_one' := by
        refine HomologicalComplex.hom_ext _ _ fun n => ?_
        rcases n with p | p
        · exact ModuleCat.hom_ext (forms α ρ p).map_one
        · rfl
      map_mul' := fun x y => by
        refine HomologicalComplex.hom_ext _ _ fun n => ?_
        rcases n with p | p
        · exact ModuleCat.hom_ext ((forms α ρ p).map_mul x y)
        · exact (Category.id_comp _).symm }

/-- The translation of the complex of forms in degree `n`. -/
theorem complexTranslation_hom_f (x : K) (n : ℤ) :
    (complexTranslation hα hρ x).hom.f n = degreeTranslation α ρ x n :=
  rfl

/-- Translations move the contractions by the action on the Lie algebra. -/
theorem complexTranslation_comp_complexContraction (x : K) (n : ℤ) (y : L) :
    (complexTranslation hα hρ x).hom.f (n + 1) ≫ complexContraction k L V n (α x y) =
      complexContraction k L V n y ≫ (complexTranslation hα hρ x).hom.f n := by
  rcases n with p | p
  · exact ModuleCat.hom_ext (LinearMap.ext fun θ => (forms_contraction α ρ p x y θ).symm)
  · exact Limits.comp_zero.trans Limits.zero_comp.symm

variable {S : RegularFunctions k K} [FiniteDimensional k L] {δ : PointDerivation k S.Ring → L}

/-- The group acts algebraically on the complex of forms, and the derivative of its action is the
Lie derivative. -/
theorem isAlgebraic_complexTranslation (h : S.IsAlgebraic α fun ξ => LieAlgebra.ad k L (δ ξ))
    (h' : S.IsAlgebraic ρ fun ξ => LieModule.toEnd k L V (δ ξ)) (n : ℤ) :
    ∃ σ : Representation k K ((complex k L V).X n),
      (∀ x, σ x = ((complexTranslation hα hρ x).hom.f n).hom) ∧
        S.IsAlgebraic σ fun ξ => (complexLieDerivative k V (δ ξ) n).hom := by
  rcases n with p | p
  · exact ⟨forms α ρ p, fun _ => rfl, isAlgebraic_forms h h' p⟩
  · exact ⟨Representation.trivial k K PUnit, fun _ => rfl, RegularFunctions.isAlgebraic_trivial⟩

end Group

end ComplementaryLemmas.EquivariantForms
