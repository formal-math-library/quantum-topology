import Canon.Lemmas.DerivedGeometry.EtaleLift.ConnectedSummand
import Canon.Lemmas.DerivedGeometry.FiniteProjectivePoints
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Tests of zero modules and finitely generated projective modules

* A module is zero exactly when its space is contractible.  So a discrete module is zero exactly
  when it has one element, and the free module of rank zero is zero.  The module `ℚ` in degree one
  over `ℚ` is not, though it has only one component.
* A discrete module is finitely generated projective exactly when it is so in the ordinary sense.
  For example a factor of a product of two rings is, though it is not free, while a vector space of
  infinite dimension and `ℤ / 2` over `ℤ` are not.
* Over every animated algebra free modules of finite rank are finitely generated projective, and the
  components of a finitely generated projective module are so over the components of the algebra.
  That is not enough: such a module with one component is zero, so `ℚ` in degree one is none, and
  neither is its sum with `ℚ`.
* The ranks matter: over a non-trivial finite algebra a free module is a retract of a free module
  only of at least its rank.
-/

namespace DerivedGeometry.ProjectiveModuleSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open DerivedGeometry.animatedModules PolynomialModuleCat

universe u

variable {k : Type u} [CommRing k]

/-- A module is zero exactly when its space is contractible. -/
theorem isZero_iff_takesToPoint (X : (animatedModules k) _⦋0⦌) :
    IsZero X ↔ TakesToPoint (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) :=
  animatedModules.isZero_iff_takesToPoint X

/-- A discrete module is zero exactly when it has only its zero. -/
theorem isZero_ofModule_iff (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] : IsZero (ofModule (k := k) A M) ↔ Subsingleton M := by
  rw [isZero_iff_takesToPoint]
  change TakesToPoint (SSet.homOfVertex (SSet.diagramVertex _)) _ ↔ _
  rw [SSet.homOfVertex_diagramVertex_eq, modulePointsFunctor, takesToPoint_spacesOfFunctor_iff]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨fun x y => congrFun (congrArg Prod.snd (h.elim
      ((MvPolynomial.aeval Fin.elim0, fun _ => x) :
        (MvPolynomial (Fin 0) k →ₐ[k] A) × (Fin 1 → M))
      (MvPolynomial.aeval Fin.elim0, fun _ => y))) 0⟩
  · intro h
    exact ⟨⟨(MvPolynomial.aeval Fin.elim0, fun _ => 0)⟩,
      ⟨fun x y => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
        (funext fun i => h.elim (x.2 i) (y.2 i))⟩⟩

/-- A ring with two different elements is not zero as a module over itself. -/
theorem not_isZero_self (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A] :
    ¬ IsZero (ofModule (k := k) A A) := fun h =>
  not_subsingleton A ((isZero_ofModule_iff A A).1 h)

/-- The free module of rank zero is zero, over every animated algebra. -/
theorem isZero_free_zero (B : (animatedAlgebras k) _⦋0⦌) : IsZero (free 0 B) := by
  have h := B.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  rw [isZero_iff_takesToPoint]
  change TakesToPoint (SSet.homOfVertex
    (((MonoidalClosed.pre (opIndexMap (PolynomialModuleCat.coordinates k 0))).app _).app _ B.1)) _
  rw [SSet.homOfVertex_pre_app_vertex]
  exact takesToPoint_comp _ _ rfl h.1

/-- A module with one component need not be zero: the module `ℚ` in degree one over `ℚ` is not. -/
theorem exists_connected_not_isZero :
    ∃ X : (animatedModules ℚ) _⦋0⦌, Subsingleton (SSet.π₀ (spaceAt (SSet.homOfVertex X.1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat ℚ))) ∧ ¬ IsZero X :=
  animatedModules.exists_connected_not_isZero

/-- A vertex is a retract of each vertex equal to it. -/
theorem exists_retract_of_eq {S : SSet.{u + 1}} {x y : S _⦋0⦌} (e : x = y) :
    ∃ (i : SSet.Edge x y) (r : SSet.Edge y x),
      Nonempty (SSet.Edge.CompStruct i r (SSet.Edge.id x)) := by
  subst e
  exact ⟨_, _, ⟨SSet.Edge.CompStruct.idComp (SSet.Edge.id x)⟩⟩

/-- Free modules of finite rank are finitely generated projective. -/
theorem isFiniteProjective_free (m : ℕ) (B : (animatedAlgebras k) _⦋0⦌) :
    IsFiniteProjective (free m B) :=
  ⟨m, exists_retract_of_eq (Subtype.ext (congrArg (free m) (toAlgebra_free m B).symm))⟩

/-- A discrete module is finitely generated projective exactly when it is so in the ordinary
sense. -/
theorem isFiniteProjective_ofModule_iff (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] :
    IsFiniteProjective (ofModule (k := k) A M) ↔ Module.Finite A M ∧ Module.Projective A M :=
  animatedModules.isFiniteProjective_ofModule_iff k A M

/-- If the components of a finitely generated projective module and its animated algebra are the
points of a module `M` over an algebra `A`, then `M` is finitely generated projective. -/
theorem finite_and_projective_components {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] {X : (animatedModules k) _⦋0⦌} (e : animatedModules.components X ≅ points A M)
    (h : IsFiniteProjective X) : Module.Finite A M ∧ Module.Projective A M :=
  h.finite_and_projective e

/-- A finitely generated projective module with one component is zero. -/
theorem isZero_of_isFiniteProjective {X : (animatedModules k) _⦋0⦌} (h : IsFiniteProjective X)
    (h₀ : Subsingleton (SSet.π₀ (spaceAt (SSet.homOfVertex X.1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) : IsZero X :=
  h.isZero h₀

/-- So the module `ℚ` in degree one over `ℚ` is not finitely generated projective, though its
components are. -/
theorem exists_connected_not_isFiniteProjective :
    ∃ X : (animatedModules ℚ) _⦋0⦌, Subsingleton (SSet.π₀ (spaceAt (SSet.homOfVertex X.1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat ℚ))) ∧ ¬ IsFiniteProjective X :=
  let ⟨X, h₀, hX⟩ := exists_connected_not_isZero
  ⟨X, h₀, fun h => hX (isZero_of_isFiniteProjective h h₀)⟩

/-- Neither is the sum of `ℚ` in degree zero and `ℚ` in degree one, whose components are `ℚ`. -/
theorem exists_components_not_isFiniteProjective :
    ∃ X : (animatedModules ℚ) _⦋0⦌, Nonempty (animatedModules.components X ≅ points ℚ ℚ) ∧
      ¬ IsFiniteProjective X :=
  animatedModules.exists_components_not_isFiniteProjective

/-- A vector space of infinite dimension over the field with two elements is not finitely
generated projective. -/
theorem not_isFiniteProjective_finsupp :
    ¬ IsFiniteProjective (ofModule (k := ZMod 2) (ZMod 2) (ℕ →₀ ZMod 2)) := fun h => by
  have := ((isFiniteProjective_ofModule_iff _ _).1 h).1
  have := Module.finite_of_finite (ZMod 2) (M := ℕ →₀ ZMod 2)
  exact not_finite (ℕ →₀ ZMod 2)

/-- The finitely generated module `ℤ / 2` over `ℤ` is not finitely generated projective. -/
theorem not_isFiniteProjective_zmod_two :
    ¬ IsFiniteProjective (ofModule (k := ℤ) ℤ (ZMod 2)) := fun h => by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ((isFiniteProjective_ofModule_iff _ _).1 h).2
  have h₂ : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  have h₁ := hs 1
  rw [(smul_eq_zero.1 h₂).resolve_left two_ne_zero, map_zero] at h₁
  exact zero_ne_one h₁

/-- Over a finite algebra with two different elements a free module is a retract of a free
module only of at least its rank. -/
theorem le_of_free_retract (n m : ℕ) (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Finite A] [Nontrivial A]
    (i : SSet.Edge (freeOver n ((toAlgebra k).app _ (ofModule (k := k) A M)))
      (freeOver m ((toAlgebra k).app _ (ofModule (k := k) A M))))
    (r : SSet.Edge (freeOver m ((toAlgebra k).app _ (ofModule (k := k) A M)))
      (freeOver n ((toAlgebra k).app _ (ofModule (k := k) A M))))
    (c : SSet.Edge.CompStruct i r (SSet.Edge.id _)) : n ≤ m :=
  le_of_retract_free n m A M (exists_injective_of_compStruct (S := modulesOver _)
    (SSet.Subcomplex.ι _) c ⟨⟨0⟩, 1⟩)

section factors

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The first factor of `R × R`, as a module over it. -/
abbrev fstModule : Module (R × R) R :=
  Module.compHom R (RingHom.fst R R)

attribute [local instance] fstModule

/-- The first factor of `R × R` is finitely generated projective over it. -/
theorem isFiniteProjective_fst :
    IsFiniteProjective (ofModule (k := k) (R × R) R) := by
  let i : R →ₗ[R × R] R × R :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by simp
      map_smul' := fun a x => Prod.ext rfl (mul_zero a.2).symm }
  let r : R × R →ₗ[R × R] R :=
    { toFun := fun x => x.1
      map_add' := fun x y => rfl
      map_smul' := fun a x => rfl }
  exact (isFiniteProjective_ofModule_iff _ _).2
    ⟨.of_surjective r fun x => ⟨(x, 0), rfl⟩, .of_split i r (LinearMap.ext fun x => rfl)⟩

/-- For a finite non-trivial `R` this projective module is not free: it has as many components as
no free module has. -/
theorem isEmpty_fst_equiv_free [Finite R] [Nontrivial R] (m : ℕ) :
    IsEmpty (SSet.π₀ (spaceAt (SSet.homOfVertex (ofModule (k := k) (R × R) R).1) ⟨⟨0⟩, 1⟩) ≃
      SSet.π₀ (spaceAt (SSet.homOfVertex (free m ((toAlgebra k).app _
        (ofModule (k := k) (R × R) R))).1) ⟨⟨0⟩, 1⟩)) := ⟨fun e => by
  have E₁ := componentsOfModuleEquiv (k := k) (R × R) R ⟨⟨0⟩, 1⟩
  have E₂ := componentsFreeEquiv (k := k) m (R × R) R ⟨⟨0⟩, 1⟩
  let p : R ≃ (MvPolynomial (Fin 0) k →ₐ[k] R × R) × (Fin 1 → R) :=
    { toFun := fun x => (MvPolynomial.aeval Fin.elim0, fun _ => x)
      invFun := fun x => x.2 0
      left_inv := fun x => rfl
      right_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
        (funext fun i => congrArg x.2 (Subsingleton.elim _ _)) }
  let q : (MvPolynomial (Fin (0 + 1 * m)) k →ₐ[k] R × R) × (Fin 0 → R) ≃
      (Fin (0 + 1 * m) → R × R) :=
    { toFun := fun x i => x.1 (MvPolynomial.X i)
      invFun := fun x => (MvPolynomial.aeval x, Fin.elim0)
      left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun i => by simp)
        (funext fun i => i.elim0)
      right_inv := fun x => funext fun i => by simp }
  have h := Nat.card_congr ((p.trans E₁.symm).trans (e.trans (E₂.trans q)))
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, zero_add, one_mul] at h
  have h₂ : 1 < Nat.card R := Finite.one_lt_card
  rcases m with _ | m
  · rw [pow_zero] at h; omega
  · have : Nat.card R * Nat.card R ≤ (Nat.card R * Nat.card R) ^ (m + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero m) _
    nlinarith⟩

end factors

end DerivedGeometry.ProjectiveModuleSanity
