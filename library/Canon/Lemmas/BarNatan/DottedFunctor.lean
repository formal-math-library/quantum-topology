/-
Khovanov's topological field theory as a functor on the category of dotted cobordisms.
-/
import Canon.BarNatan.Cob3Dot
import Canon.Lemmas.BarNatan.DottedNeck
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Khovanov's topological field theory on dotted cobordisms

Over a commutative ring `R`, the matrices of `Canon.Lemmas.BarNatan.DottedMatrix` respect the
local relations (a)-(d) of Section 11.2 of Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, so they define an `R`-linear functor from `BarNatan.Cob3Dotl R 0` to the category
of `R`-modules.  A smoothing `O` without boundary points is sent to the free module on its
states, a state being the set of the loops that carry the vector `v₋`.

## Main definitions and results

* `BarNatan.dottedFunctor R : Cob3Dotl R 0 ⥤ ModuleCat R`, an additive and `R`-linear functor.
* `BarNatan.dottedFunctor_map_homMk`: a dotted cobordism acts by its matrix of
  `DottedCobordism.dottedEntry`.
* `BarNatan.dottedFunctor_map_homMk_ofCobordism`: a cobordism without dots acts by its matrix of
  `Cobordism.khovanovEntry`.
* `BarNatan.Cob3Dotl.zsmul_id_eq_zero_iff`, `BarNatan.Cob3Dotl.id_ne_zero`: the local relations
  do not collapse the category.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The matrix over `R` of Khovanov's topological field theory on a formal combination of dotted
cobordisms between two smoothings without boundary points. -/
noncomputable def Cob3Dot.dottedMatrix (O O' : Smoothing 0) :
    (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') →ₗ[R] Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  DottedCobordism.dottedMatrix R O O'

variable {R}

/-- The matrix of a dotted cobordism has the entries of `DottedCobordism.dottedEntry`. -/
theorem Cob3Dot.dottedMatrix_freeMk {O O' : Smoothing 0} (C : DottedCobordism O O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Cob3Dot.dottedMatrix R O O' (Cob3Dot.freeMk R C) S S' = ((C.dottedEntry S S' : ℤ) : R) :=
  (DottedCobordism.dottedMatrix_single_apply R C 1 S S').trans (one_mul _)

/-- The matrices are functorial. -/
theorem Cob3Dot.dottedMatrix_comp {O O' O'' : Smoothing 0}
    (f : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O')
    (g : Cob3Dot.freeOf R O' ⟶ Cob3Dot.freeOf R O'') :
    Cob3Dot.dottedMatrix R O O'' (f ≫ g) =
      Cob3Dot.dottedMatrix R O O' f * Cob3Dot.dottedMatrix R O' O'' g :=
  DottedCobordism.dottedMatrix_comp R f g

/-- The matrix of an identity is the identity matrix. -/
theorem Cob3Dot.dottedMatrix_id (O : Smoothing 0) :
    Cob3Dot.dottedMatrix R O O (𝟙 (Cob3Dot.freeOf R O)) = 1 :=
  DottedCobordism.dottedMatrix_single_id R O

/-- The matrices vanish on the combinations of dotted cobordisms listed in `dottedGen`. -/
theorem Cob3Dot.dottedMatrix_eq_zero_of_mem_dottedGen {O O' : Smoothing 0}
    {x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O'} (hx : x ∈ dottedGen R O O') :
    Cob3Dot.dottedMatrix R O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨C, hC | ⟨c, hc, hc2⟩, rfl⟩ | ⟨D, rfl⟩
  · ext S S'
    rw [Cob3Dot.dottedMatrix_freeMk, DottedCobordism.dottedEntry_eq_zero_of_mem_closed C hC]
    exact Int.cast_zero
  · ext S S'
    rw [map_sub, Matrix.sub_apply, Cob3Dot.dottedMatrix_freeMk, Cob3Dot.dottedMatrix_freeMk,
      DottedCobordism.dottedEntry_addClosed_zero_one, sub_self]
    rfl
  · obtain ⟨p, hp⟩ := hC
    ext S S'
    rw [Cob3Dot.dottedMatrix_freeMk, DottedCobordism.dottedEntry_eq_zero_of_two_le_dots C p hp]
    exact Int.cast_zero
  · ext S S'
    rw [Cob3Dot.dottedMatrix_freeMk,
      DottedCobordism.dottedEntry_eq_zero_of_two_le_closed C c hc hc2]
    exact Int.cast_zero
  · ext S S'
    rw [map_sub, map_sub, Matrix.sub_apply, Matrix.sub_apply, Cob3Dot.dottedMatrix_freeMk,
      Cob3Dot.dottedMatrix_freeMk, Cob3Dot.dottedMatrix_freeMk,
      DottedCobordism.dottedEntry_neck_comp, Int.cast_add, Matrix.zero_apply]
    ring

/-- Formal combinations of dotted cobordisms that are related by the local relations have the
same matrix. -/
theorem Cob3Dot.dottedMatrix_eq_of_dottedRel {O O' : Smoothing 0}
    (f g : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') (h : dottedRel R 0 f g) :
    Cob3Dot.dottedMatrix R O O' f = Cob3Dot.dottedMatrix R O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => Cob3Dot.dottedMatrix R O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h1 : Cob3Dot.dottedMatrix R O O' (a ≫ x ≫ b) =
        Cob3Dot.dottedMatrix R O P a *
          (Cob3Dot.dottedMatrix R P P' x * Cob3Dot.dottedMatrix R P' O' b) := by
      rw [Cob3Dot.dottedMatrix_comp, Cob3Dot.dottedMatrix_comp]
    rw [h1, Cob3Dot.dottedMatrix_eq_zero_of_mem_dottedGen hx, Matrix.zero_mul, Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

variable (R)

/-- Khovanov's topological field theory over `R` on the formal combinations of dotted
cobordisms between smoothings without boundary points: a smoothing is sent to the free module
on its states, and a combination of dotted cobordisms acts by its matrix. -/
noncomputable def dottedFree : Free R (Cob3Dot 0) ⥤ ModuleCat R where
  obj X := ModuleCat.of R (Finset (Cob3Dot.smoothing X).Loop → R)
  map {X Y} f := ModuleCat.ofHom
    (Matrix.vecMulLinear (Cob3Dot.dottedMatrix R (Cob3Dot.smoothing X) (Cob3Dot.smoothing Y) f))
  map_id X :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3Dot.dottedMatrix_id (R := R) (Cob3Dot.smoothing X))).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_one v))
  map_comp {X Y Z} f g :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3Dot.dottedMatrix_comp (O := Cob3Dot.smoothing X) (O' := Cob3Dot.smoothing Y)
        (O'' := Cob3Dot.smoothing Z) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => (Matrix.vecMul_vecMul v _ _).symm))

/-- **Khovanov's topological field theory on dotted cobordisms**, over a commutative ring `R`:
a smoothing without boundary points is sent to the free `R`-module on its states, a state being
the set of the loops that carry `v₋`, and a dotted cobordism acts by its matrix of
`DottedCobordism.dottedEntry`. -/
noncomputable def dottedFunctor : Cob3Dotl R 0 ⥤ ModuleCat R :=
  CategoryTheory.Quotient.lift (dottedRel R 0) (dottedFree R) fun X Y f g h =>
    congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3Dot.dottedMatrix_eq_of_dottedRel (O := Cob3Dot.smoothing X)
        (O' := Cob3Dot.smoothing Y) f g h)

/-- A dotted cobordism acts by its matrix of `DottedCobordism.dottedEntry`. -/
theorem dottedFunctor_map_homMk {O O' : Smoothing 0} (C : DottedCobordism O O')
    (v : Finset O.Loop → R) (S' : Finset O'.Loop) :
    ((dottedFunctor R).map (Cob3Dotl.homMk R C)).hom v S' =
      ∑ S, v S * ((C.dottedEntry S S' : ℤ) : R) := by
  change (Matrix.vecMulLinear (Cob3Dot.dottedMatrix R O O' (Cob3Dot.freeMk R C))) v S' = _
  rw [Matrix.vecMulLinear_apply]
  exact Finset.sum_congr rfl fun S _ => congrArg (v S * ·) (Cob3Dot.dottedMatrix_freeMk C S S')

/-- A cobordism without dots acts by its matrix of `Cobordism.khovanovEntry`. -/
theorem dottedFunctor_map_homMk_ofCobordism {O O' : Smoothing 0} (C : Cobordism O O')
    (v : Finset O.Loop → R) (S' : Finset O'.Loop) :
    ((dottedFunctor R).map (Cob3Dotl.homMk R (DottedCobordism.ofCobordism C))).hom v S' =
      ∑ S, v S * ((C.khovanovEntry S S' : ℤ) : R) := by
  rw [dottedFunctor_map_homMk]
  exact Finset.sum_congr rfl fun S _ => by rw [DottedCobordism.dottedEntry_ofCobordism]

/-- Khovanov's topological field theory is additive on formal combinations of dotted
cobordisms. -/
instance dottedFree_additive : (dottedFree R).Additive where
  map_add {X Y f g} :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (map_add (Cob3Dot.dottedMatrix R (Cob3Dot.smoothing X) (Cob3Dot.smoothing Y)) f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_add _ _ v))

/-- Khovanov's topological field theory on dotted cobordisms is an additive functor. -/
instance dottedFunctor_additive : (dottedFunctor R).Additive :=
  have : (CategoryTheory.Quotient.functor (dottedRel R 0) ⋙ dottedFunctor R).Additive :=
    { map_add := fun {_ _ f g} => (dottedFree R).map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (dottedRel R 0))
    (dottedFunctor R)

/-- Khovanov's topological field theory is `R`-linear on formal combinations of dotted
cobordisms. -/
instance dottedFree_linear : (dottedFree R).Linear R where
  map_smul {X Y} f r :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (map_smul (Cob3Dot.dottedMatrix R (Cob3Dot.smoothing X) (Cob3Dot.smoothing Y)) r f)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_smul v r _))

/-- Khovanov's topological field theory on dotted cobordisms is an `R`-linear functor. -/
instance dottedFunctor_linear : (dottedFunctor R).Linear R :=
  have : (CategoryTheory.Quotient.functor (dottedRel R 0) ⋙ dottedFunctor R).Linear R :=
    { map_smul := fun {_ _} f r => (dottedFree R).map_smul (R := R) r f }
  Functor.linear_of_full_essSurj_comp (CategoryTheory.Quotient.functor (dottedRel R 0))
    (dottedFunctor R)

/-- An integer multiple of the identity of a smoothing without boundary points vanishes among
the dotted cobordisms modulo the local relations exactly when the integer vanishes in `R`:
the local relations do not collapse the category. -/
theorem Cob3Dotl.zsmul_id_eq_zero_iff (O : Smoothing 0) (n : ℤ) :
    n • 𝟙 (Cob3Dotl.of R O) = 0 ↔ (n : R) = 0 := by
  constructor
  · intro h
    have h1 : ((dottedFunctor R).map (n • 𝟙 (Cob3Dotl.of R O))).hom
        (Pi.single (∅ : Finset O.Loop) (1 : R)) ∅ = 0 := by
      rw [h, Functor.map_zero]
      rfl
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id] at h1
    change n • (Pi.single (∅ : Finset O.Loop) (1 : R) : Finset O.Loop → R) ∅ = 0 at h1
    rwa [Pi.single_eq_same, zsmul_one] at h1
  · intro h
    rw [← Int.cast_smul_eq_zsmul R, h, zero_smul]

/-- Over a non-trivial ring the identity of a smoothing without boundary points is not zero
among the dotted cobordisms modulo the local relations. -/
theorem Cob3Dotl.id_ne_zero [Nontrivial R] (O : Smoothing 0) : 𝟙 (Cob3Dotl.of R O) ≠ 0 := by
  intro h
  have h1 := (Cob3Dotl.zsmul_id_eq_zero_iff R O 1).1 (by rw [one_zsmul, h])
  rw [Int.cast_one] at h1
  exact one_ne_zero h1

end BarNatan
