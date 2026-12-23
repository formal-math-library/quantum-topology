import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.UnitClass
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The cup product in a named degree

The cup product of classes of degrees `p` and `q` with coefficients in a commutative ring, as a
class of degree `N` for every `N` with `p + q = N`, so that the laws of a graded ring need no casts.

## Main definition

* `ComplementaryLemmas.SingularTheory.cup`: the cup product.
-/

universe u w

open CategoryTheory Simplicial AlgebraicTopology

namespace ComplementaryLemmas.SingularTheory

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X}

/-- The product of relative cocycles is a relative cocycle. -/
theorem cochainCupAux_mem_relativeCocycles {p q N : ℕ} (h : p + q = N)
    (φ : relativeCocycles R X R S p) (ψ : relativeCocycles R X R S q) :
    cochainCupAux (LinearMap.mul R R) p q N φ.1 ψ.1 ∈ relativeCocycles R X R S N := by
  subst h
  exact ⟨cochainCupAux_mem_relativeCochains_left _ φ.2.1 q (p + q) ψ.1,
    cochainCup_mem_singularCocycles _ φ.2.2 ψ.2.2⟩

/-- Equal cocycles have equal classes. -/
theorem mk_congr {n : ℕ} {φ ψ : relativeCocycles R X R S n} (h : φ.1 = ψ.1) :
    (Submodule.Quotient.mk φ : relativeCohomology R X R S n) = Submodule.Quotient.mk ψ :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

variable (R S) in
/-- The cup product of classes of degrees `p` and `q`, as a class of degree `N = p + q`. -/
noncomputable def cup {p q N : ℕ} (h : p + q = N) :
    relativeCohomology R X R S p →ₗ[R] relativeCohomology R X R S q →ₗ[R]
      relativeCohomology R X R S N :=
  LinearMap.liftQ₂ _ _
    (LinearMap.mk₂ R (fun φ ψ => Submodule.Quotient.mk
        ⟨_, cochainCupAux_mem_relativeCocycles h φ ψ⟩)
      (fun _ _ _ => mk_congr (by simp)) (fun _ _ _ => mk_congr (by simp))
      (fun _ _ _ => mk_congr (by simp)) (fun _ _ _ => mk_congr (by simp)))
    (fun _ hφ => LinearMap.ext fun ψ => (relativeCohomology.mk_eq_zero_iff _).2
      (cochainCupAux_mem_relativeCoboundaries_left _ hφ ψ.2 N h.symm))
    (fun _ hψ => LinearMap.ext fun φ => (relativeCohomology.mk_eq_zero_iff _).2
      (cochainCupAux_mem_relativeCoboundaries_right _ φ.2 hψ N h.symm))

/-- The cup product of the classes of two cocycles. -/
theorem cup_mk {p q N : ℕ} (h : p + q = N) (φ : relativeCocycles R X R S p)
    (ψ : relativeCocycles R X R S q) :
    cup R S h (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨_, cochainCupAux_mem_relativeCocycles h φ ψ⟩ :=
  rfl

/-- Pull-backs respect the cup product. -/
theorem map_cup {T : Set Y} {p q N : ℕ} (h : p + q = N) (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (x : relativeCohomology R Y R T p) (y : relativeCohomology R Y R T q) :
    relativeCohomology.map R R N f hf (cup R T h x y) =
      cup R S h (relativeCohomology.map R R p f hf x) (relativeCohomology.map R R q f hf y) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  subst h
  rw [cup_mk, relativeCohomology.map_mk, relativeCohomology.map_mk, relativeCohomology.map_mk,
    cup_mk]
  exact mk_congr (singularCochainMap_cochainCup f (LinearMap.mul R R) p q φ.1 ψ.1)

/-- The cup product is associative. -/
theorem cup_assoc {p q r pq qr N : ℕ} (h₁ : p + q = pq) (h₂ : pq + r = N) (h₃ : q + r = qr)
    (h₄ : p + qr = N) (x : relativeCohomology R X R S p) (y : relativeCohomology R X R S q)
    (z : relativeCohomology R X R S r) :
    cup R S h₂ (cup R S h₁ x y) z = cup R S h₄ x (cup R S h₃ y z) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  subst h₁ h₂ h₃
  rw [cup_mk, cup_mk, cup_mk, cup_mk]
  refine mk_congr (funext fun s => ?_)
  have h {N : ℕ} (hN : N = p + (q + r)) (θ : singularCochain X R (q + r))
      (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋N⦌) :
      cochainCupAux (LinearMap.mul R R) p (q + r) N φ.1 θ s =
        cochainCup (LinearMap.mul R R) p (q + r) φ.1 θ
          (cast (congrArg (fun k => (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) hN) s) := by
    subst hN
    rfl
  exact (cochainCup_assoc _ _ (LinearMap.mul R R) (LinearMap.mul R R) mul_assoc p q r φ.1 ψ.1 χ.1
    s).trans (h (Nat.add_assoc p q r) _ s).symm

/-- The unit class is neutral on the left. -/
theorem unitClass_cup (hS : S = ∅) {q : ℕ} (h : 0 + q = q) (y : relativeCohomology R X R S q) :
    cup R S h (relativeCohomology.unitClass R hS) y = y := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact mk_congr (funext fun s => (one_mul _).trans (congrArg ψ.1 (map_backFace_self _ q q rfl s)))

/-- The unit class is neutral on the right. -/
theorem cup_unitClass (hS : S = ∅) {p : ℕ} (h : p + 0 = p) (x : relativeCohomology R X R S p) :
    cup R S h x (relativeCohomology.unitClass R hS) = x := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact mk_congr (funext fun s =>
    (cochainCup_const_right (LinearMap.mul R R) p φ.1 1 s).trans (mul_one _))

/-- The cup product is commutative up to sign. -/
theorem cup_comm {p q N : ℕ} (h : p + q = N) (h' : q + p = N) (x : relativeCohomology R X R S p)
    (y : relativeCohomology R X R S q) :
    cup R S h x y = (-1 : ℤ) ^ (p * q) • cup R S h' y x := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  subst h
  have h := cochainCupAux_sub_mem_relativeCoboundaries (LinearMap.mul R R) φ.2 ψ.2
  rw [show (LinearMap.mul R R).flip = LinearMap.mul R R from
    LinearMap.ext₂ fun a b => mul_comm b a] at h
  exact (relativeCohomology.mk_eq_mk_iff (R := R) ⟨_, _⟩ ((-1 : ℤ) ^ (p * q) • ⟨_, _⟩)).2 h

end ComplementaryLemmas.SingularTheory
