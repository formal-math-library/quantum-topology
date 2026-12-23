/-
Basic properties of gradings of bicategories.
-/
import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.ShiftBicat
import Canon.Lemmas.GradedModule.Internal
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Properties of graded bicategories

The inverse of an invertible 2-morphism of degree zero has degree zero; in particular the
inverses of the associativity and unit constraints have degree zero. A 2-morphism that is
homogeneous of two different degrees is zero.

The second part gives examples: a graded commutative ring makes its one-object bicategory a
graded bicategory (`gradingOfGradedRing`), in particular the Laurent polynomials
(`laurentGrading`) and the polynomials (`polyGrading`) graded by the exponent; it also makes
the bicategory of its shifted copies a graded bicategory (`shiftGradingOfGradedRing`,
`laurentShiftGrading`), in which the translations are isomorphisms of nonzero degree.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- Membership in a homogeneous part only depends on the value of the degree. -/
theorem mem_of_eq {a b : B} {f g : a ⟶ b} {m n : ℤ} (h : m = n) {η : f ⟶ g}
    (hη : η ∈ deg f g m) : η ∈ deg f g n :=
  h ▸ hη

/-- Composition on the left with a 2-morphism of degree zero, as a map between homogeneous
parts of the same degree. -/
def compLeftHom {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (hη : η ∈ deg f g 0) (n : ℤ) :
    deg g h n →+ deg f h n where
  toFun θ := ⟨η ≫ θ.1, mem_of_eq (zero_add n) (comp_mem hη θ.2)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' θ θ' := Subtype.ext (by simp)

/-- The inverse of an invertible 2-morphism of degree zero has degree zero. -/
theorem inv_mem {a b : B} {f g : a ⟶ b} (e : f ≅ g) (h : e.hom ∈ deg f g 0) :
    e.inv ∈ deg g f 0 := by
  classical
  obtain ⟨x, hx⟩ := (isInternal g f).surjective e.inv
  have hcomp : (DirectSum.coeAddMonoidHom (deg f f)).comp (DirectSum.map (compLeftHom e.hom h)) =
      (Preadditive.leftComp f e.hom).comp (DirectSum.coeAddMonoidHom (deg g f)) := by
    refine DirectSum.addHom_ext fun n y => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    rfl
  have h1 : DirectSum.map (compLeftHom e.hom h) x =
      DirectSum.of (fun n => deg f f n) 0 ⟨𝟙 f, id_mem f⟩ := by
    apply (isInternal f f).injective
    have h0 : DirectSum.coeAddMonoidHom (deg f f) (DirectSum.map (compLeftHom e.hom h) x) =
        e.hom ≫ DirectSum.coeAddMonoidHom (deg g f) x :=
      DFunLike.congr_fun hcomp x
    rw [h0, hx, e.hom_inv_id, DirectSum.coeAddMonoidHom_of]
  have h2 : ∀ n : ℤ, n ≠ 0 → x n = 0 := by
    intro n hn
    have h3 := congrArg (fun y => ((y n : deg f f n) : f ⟶ f)) h1
    simp only [DirectSum.map_apply] at h3
    rw [DirectSum.of_eq_of_ne _ _ _ hn] at h3
    have h4 : e.hom ≫ (x n : g ⟶ f) = 0 := h3
    have h5 : (x n : g ⟶ f) = 0 := by
      rw [← Category.id_comp (x n : g ⟶ f), ← e.inv_hom_id, Category.assoc, h4, Limits.comp_zero]
    exact Subtype.ext h5
  have h6 : x = DirectSum.of (fun n => deg g f n) 0 (x 0) := by
    refine DFinsupp.ext fun n => ?_
    by_cases hn : n = 0
    · subst hn
      rw [DirectSum.of_eq_same]
    · rw [h2 n hn, DirectSum.of_eq_of_ne _ _ _ hn]
  rw [← hx, h6, DirectSum.coeAddMonoidHom_of]
  exact (x 0).2

/-- The inverse of the associativity constraint has degree zero. -/
theorem associator_inv_mem {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv ∈ deg (f ≫ g ≫ h) ((f ≫ g) ≫ h) 0 :=
  inv_mem _ (associator_hom_mem f g h)

/-- The inverse of the left unit constraint has degree zero. -/
theorem leftUnitor_inv_mem {a b : B} (f : a ⟶ b) : (λ_ f).inv ∈ deg f (𝟙 a ≫ f) 0 :=
  inv_mem _ (leftUnitor_hom_mem f)

/-- The inverse of the right unit constraint has degree zero. -/
theorem rightUnitor_inv_mem {a b : B} (f : a ⟶ b) : (ρ_ f).inv ∈ deg f (f ≫ 𝟙 b) 0 :=
  inv_mem _ (rightUnitor_hom_mem f)

/-- A 2-morphism that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem {a b : B} {f g : a ⟶ b} {m n : ℤ} (h : m ≠ n) {η : f ⟶ g}
    (hm : η ∈ deg f g m) (hn : η ∈ deg f g n) : η = 0 := by
  have h0 : η ∈ deg f g m ⊓ deg f g n := ⟨hm, hn⟩
  rw [(((GradedModule.isInternal_addSubgroup_iff _).1 (isInternal f g)).1.pairwiseDisjoint
    h).eq_bot] at h0
  exact h0

end Grading

section Examples

variable {R : Type u} [CommRing R]

/-- A grading of a commutative ring `R` by the integers gives a grading of the one-object
bicategory of `R`: the 2-morphism `r` has degree `n` when `r` lies in the `n`-th piece. -/
@[instance_reducible]
def gradingOfGradedRing {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
    [GradedRing 𝒜] : Grading (RingBicat R) where
  deg _ _ n := AddSubgroup.ofClass (𝒜 n)
  isInternal _ _ :=
    GradedModule.isInternal_of_coe_eq (fun _ => rfl) (DirectSum.Decomposition.isInternal 𝒜)
  id_mem _ := SetLike.GradedOne.one_mem
  comp_mem hη hθ := SetLike.GradedMul.mul_mem hη hθ
  whiskerLeft_mem _ _ _ _ _ hη := hη
  whiskerRight_mem _ hη := hη
  associator_hom_mem _ _ _ := SetLike.GradedOne.one_mem
  leftUnitor_hom_mem _ := SetLike.GradedOne.one_mem
  rightUnitor_hom_mem _ := SetLike.GradedOne.one_mem

/-- The one-object bicategory of the ring of Laurent polynomials `ℤ[T, T⁻¹]`, graded by the
exponent of `T`. -/
@[instance_reducible]
noncomputable def laurentGrading : Grading (RingBicat (LaurentPolynomial ℤ)) :=
  gradingOfGradedRing (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (LaurentPolynomial ℤ))

/-- The one-object bicategory of the polynomial ring `ℤ[X]`, written as the monoid algebra of
`ℕ` over `ℤ`, graded by the degree: the monomial `X ^ n` has degree `n`, and there is nothing
in negative degrees. -/
@[instance_reducible]
noncomputable def polyGrading : Grading (RingBicat (AddMonoidAlgebra ℤ ℕ)) :=
  gradingOfGradedRing (AddMonoidAlgebra.gradeBy ℤ (Nat.castAddMonoidHom ℤ))

/-- In the one-object bicategory of the polynomial ring `ℤ[X]`, graded by the degree, a
2-morphism of negative degree is zero. -/
theorem RingBicat.eq_zero_of_mem_polyGrading_deg {n : ℤ} (hn : n < 0) (η : AddMonoidAlgebra ℤ ℕ)
    (hη : RingBicat.cell η ∈ polyGrading.deg (RingBicat.one _) (RingBicat.one _) n) : η = 0 := by
  have h : ((η : AddMonoidAlgebra ℤ ℕ).coeff.support : Set ℕ) ⊆
      (Nat.castAddMonoidHom ℤ) ⁻¹' {n} :=
    (AddMonoidAlgebra.mem_gradeBy_iff ℤ (Nat.castAddMonoidHom ℤ) n _).1 hη
  have h0 : (η : AddMonoidAlgebra ℤ ℕ).coeff = 0 := by
    ext m
    by_contra hm
    have h1 : (Nat.castAddMonoidHom ℤ) m = n := h (Finsupp.mem_support_iff.2 hm)
    simp only [Nat.coe_castAddMonoidHom] at h1
    omega
  exact AddMonoidAlgebra.coeff_eq_zero.1 h0

/-- A grading of a commutative ring `R` by the integers gives a grading of the bicategory
`ShiftBicat R 0` of the shifted copies of `R`: the 2-morphism `r` from the integer `m` to the
integer `n` has degree `k` when `r` lies in the piece of degree `k + m - n`.  So `1`, as a
2-morphism from `0` to `n`, has degree `n`. -/
@[instance_reducible]
def shiftGradingOfGradedRing {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
    [GradedRing 𝒜] : Grading (ShiftBicat R 0) where
  deg f g k := AddSubgroup.ofClass (𝒜 (k + f.n - g.n))
  isInternal f g :=
    GradedModule.isInternal_ofClass_comp_equiv 𝒜 ((Equiv.addRight f.n).trans (Equiv.subRight g.n))
  id_mem f := by
    have e : (0 : ℤ) = 0 + f.n - f.n := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)
  comp_mem {_ _ f g h m n η θ} hη hθ := by
    have e : m + f.n - g.n + (n + g.n - h.n) = m + n + f.n - h.n := by ring
    exact e ▸ (SetLike.GradedMul.mul_mem hη hθ : (η * θ : R) ∈ 𝒜 _)
  whiskerLeft_mem {_ _ _} f {g h n η} hη := by
    have e : n + g.n - h.n = n + (f.n + g.n + 0) - (f.n + h.n + 0) := by ring
    exact e ▸ (hη : (η : R) ∈ 𝒜 _)
  whiskerRight_mem {_ _ _ f g n η} h hη := by
    have e : n + f.n - g.n = n + (f.n + h.n + 0) - (g.n + h.n + 0) := by ring
    exact e ▸ (hη : (η : R) ∈ 𝒜 _)
  associator_hom_mem f g h := by
    have e : (0 : ℤ) = 0 + (f.n + g.n + 0 + h.n + 0) - (f.n + (g.n + h.n + 0) + 0) := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)
  leftUnitor_hom_mem f := by
    have e : (0 : ℤ) = 0 + (0 + f.n + 0) - f.n := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)
  rightUnitor_hom_mem f := by
    have e : (0 : ℤ) = 0 + (f.n + 0 + 0) - f.n := by ring
    exact e ▸ (SetLike.GradedOne.one_mem : (1 : R) ∈ 𝒜 0)

/-- The bicategory of the shifted copies of the ring of Laurent polynomials `ℤ[T, T⁻¹]`,
graded by the exponent of `T`. -/
@[instance_reducible]
noncomputable def laurentShiftGrading : Grading (ShiftBicat (LaurentPolynomial ℤ) 0) :=
  shiftGradingOfGradedRing (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (LaurentPolynomial ℤ))

end Examples

end CategoryTheory.Bicategory
