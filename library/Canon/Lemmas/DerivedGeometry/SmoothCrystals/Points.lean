import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transport
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Points of the de Rham prestack of a smooth affine scheme

For a smooth `k`-algebra `R` every point of `R` in the reduced quotient of an algebra lifts, and
two lifts of one point differ by an ideal with a vanishing power, so that they give a point of
some algebra of principal parts. Thus for a point `f : R → A` the algebras `A ⊗ P^n` form a
pro-coproduct of `f` and the universal point, and linear maps out of their duals compute base
change to them.

## Main results

* `exists_lift_reduced_point`: lifting.
* `exists_pow_span_sub_eq_bot`: two lifts are infinitesimally close.
* `PrincipalParts.liftPoint`, `PrincipalParts.point_ext`: the pro-coproduct.
* `homOperatorsEquiv`: maps out of the base change of the operators of order at most `n`.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]

/-- For an algebra of finite type, two maps with nilpotent differences differ by an ideal with a
vanishing power. -/
theorem exists_pow_span_sub_eq_bot [Algebra.FiniteType k R] (f g : R →ₐ[k] A)
    (h : ∀ r, g r - f r ∈ nilradical A) :
    ∃ n : ℕ, Ideal.span (Set.range fun r => g r - f r) ^ (n + 1) = ⊥ := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let J : Ideal A := Ideal.span ((fun r => g r - f r) '' (s : Set R))
  have hle : Ideal.span (Set.range fun r => g r - f r) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    have hr : r ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
    change g r - f r ∈ J
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact Ideal.subset_span ⟨r, hr, rfl⟩
    | algebraMap c => simp
    | add a b _ _ ha hb => simpa [add_sub_add_comm] using Ideal.add_mem _ ha hb
    | mul a b _ _ ha hb =>
      have e : g (a * b) - f (a * b) = g a * (g b - f b) + f b * (g a - f a) := by
        simp only [map_mul]
        ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ ha)
  classical
  have hfg : J.FG := ⟨s.image fun r => g r - f r, by simp [J]⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (I := J) (J := ⊥) (Ideal.span_le.2 (by rintro _ ⟨r, -, rfl⟩; exact h r)) hfg
  exact ⟨n, le_bot_iff.1 ((Ideal.pow_right_mono hle _).trans
    ((Ideal.pow_le_pow_right n.le_succ).trans hn))⟩

/-- Points of a smooth algebra in the reduced quotient of an algebra lift. -/
theorem exists_lift_reduced_point [Algebra.Smooth k R] (z : R →ₐ[k] A ⧸ nilradical A) :
    ∃ f : R →ₐ[k] A, (Ideal.Quotient.mkₐ k (nilradical A)).comp f = z := by
  obtain ⟨m, π, hπ, hker⟩ := Algebra.FinitePresentation.out (R := k) (A := R)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (I := nilradical A) (z (π (.X i)))
  let e : MvPolynomial (Fin m) k →ₐ[k] A := MvPolynomial.aeval a
  have he : (Ideal.Quotient.mkₐ k (nilradical A)).comp e = z.comp π :=
    MvPolynomial.algHom_ext fun i => by simp [e, ha]
  have hJ : (RingHom.ker π.toRingHom).map e ≤ nilradical A := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    refine (DFunLike.congr_fun he p).trans ?_
    rw [AlgHom.comp_apply, show π p = 0 from hp, map_zero]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := ⊥) hJ (hker.map e.toRingHom)
  let q : MvPolynomial (Fin m) k →ₐ[k] A ⧸ (RingHom.ker π.toRingHom).map e :=
    (Ideal.Quotient.mkₐ k _).comp e
  let g : R →ₐ[k] A ⧸ (RingHom.ker π.toRingHom).map e :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) q fun p hp =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem e hp)).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  refine ⟨Algebra.FormallySmooth.lift _ ⟨n, le_bot_iff.1 hn⟩ g, AlgHom.ext fun r => ?_⟩
  obtain ⟨p, rfl⟩ := hπ r
  have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) =
      Ideal.Quotient.mk (RingHom.ker π) p := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  have hg : g (π p) = Ideal.Quotient.mk _ (e p) := by
    exact (congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) q fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem e hp)) hsymm).trans rfl
  have hl := (Algebra.FormallySmooth.mk_lift _ ⟨n, le_bot_iff.1 hn⟩ g (π p)).trans hg
  rw [AlgHom.comp_apply, ← AlgHom.comp_apply z π p, ← he, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact hJ (Ideal.Quotient.eq.1 hl)

namespace PrincipalParts

variable {n : ℕ} [Algebra R A] [IsScalarTower k R A]
  {B : Type*} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Algebra A B] [IsScalarTower R A B]

variable (A n) in
/-- The second point of `R` in the base change of the principal parts. -/
def secondPoint : R →ₐ[k] A ⊗[R] PrincipalParts k R n :=
  ((Algebra.TensorProduct.includeRight :
    PrincipalParts k R n →ₐ[R] A ⊗[R] PrincipalParts k R n).restrictScalars k).comp (incl k R n)

/-- A point of an `A`-algebra close to the given one gives a map out of the base change of the
principal parts. -/
def liftPoint (g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - algebraMap R B r) ^ (n + 1) = ⊥) :
    A ⊗[R] PrincipalParts k R n →ₐ[A] B :=
  Algebra.TensorProduct.lift (Algebra.ofId A B) (liftAlgebra g h) fun _ _ => Commute.all _ _

/-- The map out of the base change carries the second point to the given one. -/
@[simp]
theorem liftPoint_secondPoint (g : R →ₐ[k] B)
    (h : Ideal.span (Set.range fun r => g r - algebraMap R B r) ^ (n + 1) = ⊥) (r : R) :
    liftPoint (A := A) g h (secondPoint A n r) = g r := by
  simp [liftPoint, secondPoint]

omit [Algebra k B] [IsScalarTower k R B] in
/-- Maps out of the base change agree when they agree on the second point. -/
theorem point_ext {u v : A ⊗[R] PrincipalParts k R n →ₐ[A] B}
    (h : ∀ r, u (secondPoint A n r) = v (secondPoint A n r)) : u = v := by
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (AlgHom.coe_ringHom_injective (ringHom_ext (fun r => ?_) fun r => ?_))
  · simp
  · exact h r

end PrincipalParts

section Hom

variable [Algebra R A] [IsScalarTower k R A] (N : Type*) [AddCommGroup N] [Module A N]
  [Module R N] [IsScalarTower R A N] (n : ℕ)
  [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

variable (k R) in
/-- The operators of order at most `n` are finitely generated when the principal parts are finite
projective. -/
instance finite_operatorsLE : Module.Finite R (operatorsLE k R R n) :=
  Module.Finite.equiv (operatorEquiv k R R n)

variable (k R) in
/-- The operators of order at most `n` are projective when the principal parts are finite
projective. -/
instance projective_operatorsLE : Module.Projective R (operatorsLE k R R n) :=
  Module.Projective.of_equiv (operatorEquiv k R R n)

/-- The linear maps out of the base change of the operators of order at most `n` are the base
change to the principal parts. -/
def homOperatorsEquiv :
    (A ⊗[R] operatorsLE k R R n →ₗ[A] N) ≃ₗ[R] PrincipalParts k R n ⊗[R] N :=
  ((LinearMap.liftBaseChangeEquiv A).restrictScalars R).symm ≪≫ₗ
    (operatorEquiv k R R n).symm.arrowCongr (LinearEquiv.refl R N) ≪≫ₗ
    (dualTensorHomEquiv R (Module.Dual R (PrincipalParts k R n)) N).symm ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv R (PrincipalParts k R n)).symm (LinearEquiv.refl R N)

omit [Algebra k A] [IsScalarTower k R A] in
/-- The inverse equivalence pairs an operator with the principal part. -/
theorem homOperatorsEquiv_symm_apply (p : PrincipalParts k R n) (c : N) (a : A)
    (φ : PrincipalParts k R n →ₗ[R] R) :
    (homOperatorsEquiv (k := k) (A := A) N n).symm (p ⊗ₜ[R] c)
      (a ⊗ₜ[R] operatorEquiv k R R n φ) = a • φ p • c := by
  simp [homOperatorsEquiv]

end Hom

end DerivedGeometry.SmoothCrystals
