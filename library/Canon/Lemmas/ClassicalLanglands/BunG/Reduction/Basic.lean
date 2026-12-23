/-
The algebra of reductions of a vector bundle to a subgroup of the general linear group.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Frame
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.FinitePresentation

/-!
# Reductions of a vector bundle

Let `c` be an `n × n` matrix of coefficients of `G = Spec H` and `Q` the algebra of invariant
functions on the frames `(a, b)`, `b a = 1`, of size `N`.  The matrix `u = a b` is an idempotent
over `Q`, and a vector bundle on `Spec R` is the range of an idempotent `e` over `R`.  The
equations `u = e` cut the scheme of reductions of this bundle out of `Spec (R ⊗ Q)`: it is the
quotient by `G` of the scheme of frames of the bundle.

* `HopfAlgebra.FrameRing.invariantProjection`: the universal idempotent `u`.
* `HopfAlgebra.FrameRing.ReductionAlgebra`: the algebra of reductions of the range of `e`.
* `Algebra.entryPointsEquiv`: its points.
* `HopfAlgebra.FrameRing.finitePresentation_reductionAlgebra`: it is of finite presentation.
-/

noncomputable section

open TensorProduct

universe u v

namespace HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H}

variable (k n) in
/-- The entry `(a b)_{rs}` of the projection of a frame. -/
def projection (r s : Fin N) : FrameRing k N n :=
  ∑ j, coord (false, r, j) * coord (true, s, j)

variable (hc : FDComod.IsComatrix (k := k) c)

/-- The projection of a frame is invariant under the group. -/
theorem projection_mem_invariants (r s : Fin N) :
    projection k n r s ∈ (coaction (N := N) hc).invariants := by
  rw [RightComodule.mem_invariants, projection, map_sum]
  simp only [(isAlgebraCoaction hc).coact_mul, coaction_coord, cond_true, cond_false,
    Algebra.TensorProduct.sum_tmul_mul_sum_tmul]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← tmul_sum, hc.sum_mul_antipode, tmul_ite, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- The projection as a function on the quotient of the frames. -/
def invariantProjection (r s : Fin N) : (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
  ⟨projection k n r s, projection_mem_invariants hc r s⟩

end HopfAlgebra.FrameRing

namespace Algebra

variable (k : Type u) {R B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B]
  [Algebra k B]
  {N : ℕ} (u : Fin N → Fin N → B) (e : Matrix (Fin N) (Fin N) R)

/-- The equations `u = e` in `R ⊗ B`. -/
def entryIdeal : Ideal (R ⊗[k] B) :=
  Ideal.span (Set.range fun p : Fin N × Fin N ↦ (1 : R) ⊗ₜ[k] u p.1 p.2 - e p.1 p.2 ⊗ₜ[k] 1)

/-- The closed subscheme of `Spec (R ⊗ B)` on which the matrix `u` over `B` equals the matrix `e`
over `R`. -/
def EntryAlgebra : Type u := (R ⊗[k] B) ⧸ entryIdeal k u e

instance : CommRing (EntryAlgebra k u e) := inferInstanceAs (CommRing (_ ⧸ entryIdeal k u e))

instance : Algebra R (EntryAlgebra k u e) := inferInstanceAs (Algebra R (_ ⧸ entryIdeal k u e))

instance : Algebra k (EntryAlgebra k u e) := inferInstanceAs (Algebra k (_ ⧸ entryIdeal k u e))

instance : IsScalarTower k R (EntryAlgebra k u e) :=
  inferInstanceAs (IsScalarTower k R (_ ⧸ entryIdeal k u e))

/-- The map of `R ⊗ B` onto the functions on the subscheme. -/
def EntryAlgebra.mk : R ⊗[k] B →ₐ[R] EntryAlgebra k u e := Ideal.Quotient.mkₐ R (entryIdeal k u e)

/-- The subscheme cut out by finitely many equations in a family of finite presentation is of
finite presentation. -/
theorem finitePresentation_entryAlgebra [Algebra.FinitePresentation k B] :
    Algebra.FinitePresentation R (EntryAlgebra k u e) :=
  (Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _)) :
    Algebra.FinitePresentation R ((R ⊗[k] B) ⧸ entryIdeal k u e))

/-- The points of the subscheme are the points of `B` at which `u` is `e`. -/
def entryPointsEquiv (S : Type v) [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] :
    (EntryAlgebra k u e →ₐ[R] S) ≃
      {φ : B →ₐ[k] S // ∀ r s, φ (u r s) = algebraMap R S (e r s)} where
  toFun f := ⟨((f.comp (EntryAlgebra.mk k u e)).restrictScalars k).comp
      Algebra.TensorProduct.includeRight, fun r s ↦ by
    have h : EntryAlgebra.mk k u e ((1 : R) ⊗ₜ[k] u r s - e r s ⊗ₜ[k] 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(r, s), rfl⟩)
    rw [map_sub, sub_eq_zero] at h
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, h]
    rw [show (e r s ⊗ₜ[k] 1 : R ⊗[k] B) = algebraMap R _ (e r s) from rfl, AlgHom.commutes,
      AlgHom.commutes]⟩
  invFun φ := Ideal.Quotient.liftₐ (entryIdeal k u e)
    (Algebra.TensorProduct.lift (Algebra.ofId R S) φ.1 fun _ _ ↦ Commute.all _ _) fun x hx ↦ by
      refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ hx
      rintro _ ⟨⟨r, s⟩, rfl⟩
      simp [φ.2]
  left_inv f := Ideal.Quotient.algHom_ext R (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (AlgHom.ext fun q ↦ by
      show Algebra.TensorProduct.lift (Algebra.ofId R S)
          (((f.comp (EntryAlgebra.mk k u e)).restrictScalars k).comp
            Algebra.TensorProduct.includeRight) (fun _ _ ↦ Commute.all _ _) ((1 : R) ⊗ₜ[k] q) =
        f (EntryAlgebra.mk k u e ((1 : R) ⊗ₜ[k] q))
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl))
  right_inv φ := Subtype.ext (AlgHom.ext fun q ↦ by
    show Algebra.TensorProduct.lift (Algebra.ofId R S) φ.1 (fun _ _ ↦ Commute.all _ _)
      ((1 : R) ⊗ₜ[k] q) = φ.1 q
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul])

/-- The point of a map out of the functions on the subscheme. -/
theorem entryPointsEquiv_apply {S : Type v} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] (f : EntryAlgebra k u e →ₐ[R] S) (q : B) :
    (entryPointsEquiv k u e S f).1 q = f (EntryAlgebra.mk k u e ((1 : R) ⊗ₜ[k] q)) :=
  rfl

/-- The point of a composite. -/
theorem entryPointsEquiv_comp {S S' : Type v} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [CommRing S'] [Algebra k S'] [Algebra R S'] [IsScalarTower k R S']
    (g : S →ₐ[R] S') (f : EntryAlgebra k u e →ₐ[R] S) :
    (entryPointsEquiv k u e S' (g.comp f)).1 =
      (g.restrictScalars k).comp (entryPointsEquiv k u e S f).1 :=
  rfl

end Algebra

namespace HopfAlgebra.FrameRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {R : Type u} [CommRing R] [Algebra k R] (e : Matrix (Fin N) (Fin N) R)

/-- The algebra of reductions of the range of `e` to the group. -/
abbrev ReductionAlgebra : Type u := Algebra.EntryAlgebra k (invariantProjection (N := N) hc) e

/-- The algebra of reductions is of finite presentation. -/
theorem finitePresentation_reductionAlgebra [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    Algebra.FinitePresentation R (ReductionAlgebra hc e) :=
  have : Algebra.FiniteType k (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
    (Subalgebra.fg_iff_finiteType _).1 (RightComodule.fg_invariantSubalgebra _ hμ)
  have : Algebra.FinitePresentation k (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
    Algebra.FinitePresentation.of_finiteType.1 this
  Algebra.finitePresentation_entryAlgebra k _ e

end HopfAlgebra.FrameRing
