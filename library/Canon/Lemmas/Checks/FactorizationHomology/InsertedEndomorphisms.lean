/-
Endomorphisms of an object inserted at a point that is not projective.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Inserted endomorphisms without projectivity

The endomorphisms of an object inserted at a point of a closed surface are a Hamiltonian reduction
of those of the object, if the object is projective over the coefficients.  Here is the sphere with
the graded vector spaces as coefficients and, at the point, the graded modules over the Laurent
polynomials in `t`, with monodromy `t ^ d` in degree `d`.  The object `N` inserted at the point is
`N / (t - 1) N`, and in degree zero the reduction is that of `End N` along `t = 1`.  For the object
`N = k ⊕ k[t, t⁻¹]`, which is not projective, the two have different dimensions.

## Main results

They lie in the namespace `Checks.InsertedEndomorphisms`.

* `nonempty_equiv_of_isInvariantAlgebra`: the reduction of an algebra over a commutative ring at a
  point is its fibre at the point.
* `finrank_end_inserted`: the inserted object has endomorphisms of dimension four.
* `finrank_of_isInvariantAlgebra`: the reduction has dimension three.
* `not_isInvariantAlgebra`: hence the first are not the second.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct LaurentPolynomial

universe w

noncomputable section

namespace Checks.InsertedEndomorphisms

section Fibre

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The quotient of a module by an ideal. -/
abbrev Fibre (M : Type*) [AddCommGroup M] [Module R M] : Type _ :=
  M ⧸ (I • ⊤ : Submodule R M)

variable (M N) in
/-- The quotient of a sum by an ideal is the sum of the quotients. -/
def fibreProd : Fibre I (M × N) ≃ₗ[R] Fibre I M × Fibre I N :=
  (TensorProduct.quotTensorEquivQuotSMul (M × N) I).symm.trans
    ((TensorProduct.prodRight R R (R ⧸ I) M N).trans
      ((TensorProduct.quotTensorEquivQuotSMul M I).prodCongr
        (TensorProduct.quotTensorEquivQuotSMul N I)))

/-- Isomorphic modules have isomorphic quotients by an ideal. -/
def fibreCongr (e : M ≃ₗ[R] N) : Fibre I M ≃ₗ[R] Fibre I N :=
  Submodule.Quotient.equiv _ _ e <| by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

end Fibre

section Reduction

attribute [local instance] MonoidBimodules.preservesColimits_tensorRight
attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

variable {k R C : Type w} [Field k] [CommRing R] [Algebra k R] [Ring C] [Algebra k C] [Algebra R C]
  [IsScalarTower k R C] (χ : R →ₐ[k] k)

/-- An algebra as an algebra in vector spaces. -/
abbrev algMon (k A : Type w) [Field k] [Ring A] [Algebra k A] : Mon (ModuleCat.{w} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)

/-- The value at a point, as a map to the trivial algebra. -/
def value : algMon k R ⟶ Mon.trivial (ModuleCat.{w} k) :=
  Mon.Hom.mk' (M := algMon k R) (ModuleCat.ofHom χ.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext fun x : k => χ.commutes x))
    (ModuleCat.MonoidalCategory.tensor_ext fun (x : R) (y : R) =>
      (congrArg χ LinearMap.mul'_apply).trans (map_mul χ x y))

variable (k R C) in
/-- The structure map of an algebra over a commutative ring. -/
def scalars : algMon k R ⟶ algMon k C :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom (IsScalarTower.toAlgHom k R C))

/-- The reduction of an algebra over a commutative ring at a point is its fibre at the point. -/
theorem nonempty_equiv_of_isInvariantAlgebra {A : Type*} [Semiring A] [Algebra k A]
    (h : Bimod.IsInvariantAlgebra k A (value χ) (scalars k R C)) :
    Nonempty (A ≃ₗ[k] Fibre (RingHom.ker χ) C) := by
  let P := Bimod.restrictRight (value χ)
  let Q := Bimod.restrictLeft (scalars k R C)
  let p : 𝟙_ (ModuleCat.{w} k) ⊗ (algMon k C).X ⟶ (P.tensorBimod Q).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  let cl : C →ₗ[k] (P.tensorBimod Q).X := ((λ_ (algMon k C).X).inv ≫ p).hom
  let π : C →ₗ[k] Fibre (RingHom.ker χ) C := (Submodule.mkQ _).restrictScalars k
  have hπ : ∀ (r : R) (c : C), π (r • c) = χ r • π c := fun r c => by
    rw [← π.map_smul, ← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [← algebraMap_smul R (χ r) c, ← sub_smul]
    exact Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_sub, χ.commutes]; exact sub_self _)
      trivial
  let d : (P.tensorBimod Q).X ⟶ ModuleCat.of k (Fibre (RingHom.ker χ) C) :=
    coequalizer.desc ((λ_ (algMon k C).X).hom ≫ ModuleCat.ofHom π) (by
      refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : k) (r : R) (c : C) => ?_
      change π ((a * χ r) • c) = π (a • LinearMap.mul' k C (algebraMap R C r ⊗ₜ[k] c))
      rw [LinearMap.mul'_apply, ← Algebra.smul_def, map_smul, map_smul, hπ, smul_smul])
  have hd : ∀ c, d.hom (cl c) = π c := fun c => by
    refine (congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⊗ (algMon k C).X ⟶ _ =>
      f.hom ((λ_ (algMon k C).X).inv.hom c)) (coequalizer.π_desc _ _)).trans ?_
    change π ((1 : k) • c) = π c
    rw [one_smul]
  have ht : ∀ (a : k) (c : C), a ⊗ₜ[k] c = a • ((1 : k) ⊗ₜ[k] c) := fun a c => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcl : ∀ (r : R) (c : C), cl (r • c) = χ r • cl c := fun r c => by
    have h := congrArg (fun f => f.hom (((1 : k) ⊗ₜ[k] r) ⊗ₜ[k] c))
      (coequalizer.condition (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))
    change p.hom ((1 * χ r) ⊗ₜ[k] c) =
      p.hom ((1 : k) ⊗ₜ[k] LinearMap.mul' k C (algebraMap R C r ⊗ₜ[k] c)) at h
    rw [LinearMap.mul'_apply, ← Algebra.smul_def, one_mul] at h
    exact h.symm.trans ((congrArg p.hom (ht _ _)).trans (p.hom.map_smul _ _))
  have hsur : Function.Surjective cl := fun x => by
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective p).1 coequalizer.π_epi x
    exact ⟨(λ_ (algMon k C).X).hom.hom t,
      congrArg p.hom (Iso.hom_inv_id_apply (λ_ (algMon k C).X) t)⟩
  have hle : ∀ c, π c = 0 → cl c = 0 := fun c hc => by
    refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).1 hc)
      (fun r hr c _ => ?_) fun c c' h h' => ?_
    · rw [hcl, RingHom.mem_ker.1 hr, zero_smul]
    · rw [map_add, h, h', add_zero]
  obtain ⟨e, -⟩ := h
  refine ⟨e.trans (((ModuleCat.homLinearEquiv (S := k)).trans
    (LinearMap.ringLmapEquivSelf k k (P.tensorBimod Q).X)).trans
      (LinearEquiv.ofBijective d.hom ⟨(injective_iff_map_eq_zero d.hom).2 fun x hx => ?_,
        fun x => ?_⟩))⟩
  · obtain ⟨c, rfl⟩ := hsur x
    exact hle c ((hd c).symm.trans hx)
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨cl c, hd c⟩

end Reduction

section Laurent

variable (k : Type w) [Field k]

/-- The value of a Laurent polynomial at one. -/
def atOne : k[T;T⁻¹] →ₐ[k] k :=
  { LaurentPolynomial.eval₂ (RingHom.id k) 1 with
    commutes' := LaurentPolynomial.eval₂_C (RingHom.id k) 1 }

/-- The field, on which `t` is the identity. -/
abbrev Point : Type _ := k[T;T⁻¹] ⧸ RingHom.ker (atOne k)

/-- The object `k ⊕ k[t, t⁻¹]`, where `t` is the identity on `k`. -/
abbrev Inserted : Type _ := Point k × k[T;T⁻¹]

/-- The field on which `t` is the identity is the field. -/
def pointEquiv : Point k ≃ₗ[k] k :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := atOne k)
    fun a => ⟨algebraMap k _ a, (atOne k).commutes a⟩).toLinearEquiv

/-- The fibre of the Laurent polynomials is the field. -/
def fibreRing : Fibre (RingHom.ker (atOne k)) k[T;T⁻¹] ≃ₗ[k] k :=
  ((Submodule.quotEquivOfEq _ _ (Ideal.mul_top _)).restrictScalars k).trans (pointEquiv k)

/-- The fibre of the field on which `t` is the identity is the field. -/
def fibrePoint : Fibre (RingHom.ker (atOne k)) (Point k) ≃ₗ[k] k :=
  ((Submodule.quotEquivOfEqBot _ (eq_bot_iff.2 (Submodule.smul_le.2 fun a ha x _ => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right y _ ha)))).restrictScalars k).trans
      (pointEquiv k)

/-- The object inserted at the point has endomorphisms of dimension four. -/
theorem finrank_end_inserted :
    Module.finrank k (Module.End k (Fibre (RingHom.ker (atOne k)) (Inserted k))) = 4 := by
  have e := ((fibreProd (RingHom.ker (atOne k)) (Point k) k[T;T⁻¹]).restrictScalars k).trans
    ((fibrePoint k).prodCongr (fibreRing k))
  rw [e.conj.finrank_eq, Module.finrank_linearMap, Module.finrank_prod,
    Module.finrank_self]

/-- There is no map from the field on which `t` is the identity to the Laurent polynomials. -/
theorem subsingleton_hom : Subsingleton (Point k →ₗ[k[T;T⁻¹]] k[T;T⁻¹]) := by
  refine subsingleton_of_forall_eq 0 fun f => LinearMap.ext fun x => ?_
  have ha : LaurentPolynomial.T 1 - 1 ∈ RingHom.ker (atOne k) := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact (LaurentPolynomial.eval₂_T (RingHom.id k) 1 1).trans (by simp)
  have hx : (LaurentPolynomial.T 1 - 1) * f x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← smul_eq_mul, ← f.map_smul]
    exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right y _ ha))).trans
      f.map_zero
  refine (mul_eq_zero.1 hx).resolve_left fun h => ?_
  have := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at this
  exact absurd this (by decide)

/-- An endomorphism of `k ⊕ k[t, t⁻¹]` is given by three maps. -/
def endEquiv : Module.End k[T;T⁻¹] (Inserted k) ≃ₗ[k[T;T⁻¹]] Point k × Point k × k[T;T⁻¹] :=
  have := subsingleton_hom k
  letI : Unique (Point k →ₗ[k[T;T⁻¹]] k[T;T⁻¹]) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  (LinearMap.coprodEquiv k[T;T⁻¹]).symm.trans
    (((LinearMap.prodEquiv k[T;T⁻¹]).symm.trans (LinearEquiv.prodUnique.trans
      ((LinearMap.extendScalarsOfSurjectiveEquiv Ideal.Quotient.mk_surjective).trans
        ((LinearMap.ringLmapEquivSelf (Point k) (Point k) _).restrictScalars _)))).prodCongr
          ((LinearMap.prodEquiv k[T;T⁻¹]).symm.trans ((LinearMap.ringLmapEquivSelf _ _ _).prodCongr
            (LinearMap.ringLmapEquivSelf _ _ _))))

attribute [local instance] MonoidBimodules.preservesColimits_tensorRight

/-- The reduction of the endomorphisms of `k ⊕ k[t, t⁻¹]` at `t = 1` has dimension three. -/
theorem finrank_of_isInvariantAlgebra {A : Type*} [Semiring A] [Algebra k A]
    (h : Bimod.IsInvariantAlgebra k A (value (atOne k))
      (scalars k k[T;T⁻¹] (Module.End k[T;T⁻¹] (Inserted k)))) : Module.finrank k A = 3 := by
  obtain ⟨e⟩ := nonempty_equiv_of_isInvariantAlgebra _ h
  have e' := ((fibreCongr (RingHom.ker (atOne k)) (endEquiv k)).restrictScalars k).trans
    (((fibreProd _ _ _).restrictScalars k).trans ((fibrePoint k).prodCongr
      (((fibreProd _ _ _).restrictScalars k).trans ((fibrePoint k).prodCongr (fibreRing k)))))
  rw [(e.trans e').finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

/-- **The endomorphisms of the inserted object are not the reduction** of those of the object
`k ⊕ k[t, t⁻¹]`. -/
theorem not_isInvariantAlgebra : ¬ Bimod.IsInvariantAlgebra k
    (Module.End k (Fibre (RingHom.ker (atOne k)) (Inserted k)))ᵐᵒᵖ (value (atOne k))
    (scalars k k[T;T⁻¹] (Module.End k[T;T⁻¹] (Inserted k))) := fun h => by
  have := finrank_of_isInvariantAlgebra k h
  rw [← (MulOpposite.opLinearEquiv k).finrank_eq, finrank_end_inserted] at this
  exact absurd this (by decide)

end Laurent

end Checks.InsertedEndomorphisms

end
