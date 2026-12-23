import Canon.Lemmas.AffineGroup.TorusTorsor.StronglyGraded
import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Family
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The lines of a torus torsor

The parts of a strongly graded algebra over its part of degree zero form a commutative
multiplicative family of modules: a braided monoidal functor out of the discrete category of
the characters, whose values are invertible modules. This is the passage from a torsor under a
split torus to its lines.

* `GradedAlgebra.lineFamily`: the family.
* `GradedAlgebra.isComm_lineFamily`: it is commutative.
* `GradedAlgebra.braiding_self_of_isStronglyGraded`: the self-braiding of a part is trivial.
-/

open TensorProduct CategoryTheory MonoidalCategory

universe u w

namespace GradedAlgebra

variable {Λ : Type w} {R A : Type u} [AddCommGroup Λ] [DecidableEq Λ] [CommRing R] [CommRing A]
  [Algebra R A] {𝒜 : Λ → Submodule R A} [GradedAlgebra 𝒜]

omit [AddCommGroup Λ] [DecidableEq Λ] [GradedAlgebra 𝒜] in
/-- Transport between equal parts does not change the underlying element. -/
theorem coe_eqToHom {l m : Λ} (h : l = m) (x : 𝒜 l) :
    (((eqToHom (congrArg (fun i => ModuleCat.of R (𝒜 i)) h)).hom x : 𝒜 m) : A) = x := by
  subst h; rfl

/-- The parts of a strongly graded algebra over its base, as a multiplicative family. -/
noncomputable def lineFamily (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) : MulFamily Λ (ModuleCat.{u} R) where
  obj l := ModuleCat.of R (𝒜 l)
  unitIso := (LinearEquiv.ofBijective
    ((Algebra.linearMap R A).codRestrict (𝒜 0) fun r => SetLike.algebraMap_mem_graded 𝒜 r)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),
      fun x => (exists_eq_algebraMap h0 x.2).imp fun _ hr => Subtype.ext hr⟩).toModuleIso
  mulIso l m := (LinearEquiv.ofBijective _
    (bijective_lift_mulPart hs h0 (rfl : l + m = l + m))).toModuleIso
  assoc a b c := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => Subtype.ext ?_
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    rw [coe_eqToHom (add_assoc a b c)]
    change ((x : A) * y) * z = x * (y * z)
    ring
  left_unit a := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (r : R) x => Subtype.ext ?_
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    rw [coe_eqToHom (zero_add a)]
    change ((r • x : 𝒜 a) : A) = algebraMap R A r * x
    simp [Algebra.smul_def]
  right_unit a := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x (r : R) => Subtype.ext ?_
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    rw [coe_eqToHom (add_zero a)]
    change ((r • x : 𝒜 a) : A) = x * algebraMap R A r
    simp [Algebra.smul_def, mul_comm]

/-- The family of parts is commutative. -/
theorem isComm_lineFamily (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) : (lineFamily hs h0 hinj).IsComm := by
  intro a b
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => Subtype.ext ?_
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  refine (coe_eqToHom (add_comm b a) _).trans ?_
  change (y : 𝒜 b).1 * (x : 𝒜 a).1 = (x : 𝒜 a).1 * (y : 𝒜 b).1
  ring

/-- The braiding of a part with itself is the identity. -/
theorem braiding_self_of_isStronglyGraded (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) (l : Λ) :
    (β_ (ModuleCat.of R (𝒜 l)) (ModuleCat.of R (𝒜 l))).hom = 𝟙 _ := by
  have h := isComm_lineFamily hs h0 hinj l l
  rw [eqToHom_refl, Category.comp_id] at h
  exact (cancel_mono ((lineFamily hs h0 hinj).mulIso l l).hom).1 (h.trans (Category.id_comp _).symm)

end GradedAlgebra
