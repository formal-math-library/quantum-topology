/-
Equations of the points of the algebras of reductions in terms of generators.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Basic

/-!
# Equations for values on generators

For an algebra cut out by the entries of a matrix, finitely presented and with chosen generators,
a tuple is the tuple of values of a point exactly when finitely many polynomials vanish on it.

* `Algebra.EntryAlgebra.exists_chartEquations`: the polynomials.
* `Algebra.EntryAlgebra.apply_mk_eq_lift`: the value of a point on a function.
* `Algebra.TensorProduct.map_eq_zero_iff_forall_coeff`: a base change of a tensor vanishes when its
  coefficients do.
-/

noncomputable section

open TensorProduct

universe u v

namespace Algebra.EntryAlgebra

variable {k R B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  {N : ℕ} {u : Fin N → Fin N → B} {e : Matrix (Fin N) (Fin N) R}

/-- The value of a point on a function is given by the point of `B`. -/
theorem apply_mk_eq_lift {T : Type v} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (f : EntryAlgebra k u e →ₐ[R] T) (w : R ⊗[k] B) :
    f (mk k u e w) = Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k R T)
      (entryPointsEquiv k u e T f).1 (fun _ _ ↦ Commute.all _ _) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r b =>
    have hrb : (r ⊗ₜ[k] b : R ⊗[k] B) = r • (1 ⊗ₜ[k] b) := by simp [smul_tmul']
    rw [Algebra.TensorProduct.lift_tmul, entryPointsEquiv_apply, hrb, map_smul, map_smul,
      Algebra.smul_def]
    rfl

/-- The values of points on generators are the zeros of finitely many polynomials. -/
theorem exists_chartEquations [Algebra.FinitePresentation R (EntryAlgebra k u e)] {r : ℕ}
    (x : Fin r → EntryAlgebra k u e) (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    ∃ (w : Fin r → R ⊗[k] B) (F : Finset (MvPolynomial (Fin r) R)),
      (∀ l, mk k u e (w l) = x l) ∧
      ∀ (T : Type u) [CommRing T] [Algebra R T] (z : Fin r → T),
        (∀ P ∈ F, MvPolynomial.aeval z P = 0) ↔
          ∃ f : EntryAlgebra k u e →ₐ[R] T, ∀ l, f (x l) = z l := by
  let π : MvPolynomial (Fin r) R →ₐ[R] EntryAlgebra k u e := MvPolynomial.aeval x
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, ← hx, Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨F, hF⟩ := Algebra.FinitePresentation.ker_fG_of_surjective π hπ
  have hker : ∀ P, P ∈ Ideal.span (F : Set (MvPolynomial (Fin r) R)) ↔ π P = 0 := fun P ↦ by
    rw [show Ideal.span (F : Set (MvPolynomial (Fin r) R)) = RingHom.ker π.toRingHom from hF]
    exact Iff.rfl
  choose w hw using fun l ↦ Ideal.Quotient.mk_surjective (I := entryIdeal k u e) (x l)
  refine ⟨w, F, hw, fun T _ _ z ↦ ⟨fun hz ↦ ?_, fun ⟨f, hf⟩ P hP ↦ ?_⟩⟩
  · have hle : RingHom.ker π ≤ RingHom.ker (MvPolynomial.aeval z : _ →ₐ[R] T) := fun P hP ↦
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval z : _ →ₐ[R] T))).2 hz
        ((hker P).2 hP)
    let g := (Ideal.Quotient.liftₐ (RingHom.ker π) (MvPolynomial.aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
    refine ⟨g, fun l ↦ ?_⟩
    have hl : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (x l) =
        Ideal.Quotient.mk _ (MvPolynomial.X l) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [π]
    simp only [g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hl]
    exact MvPolynomial.aeval_X z l
  · have hfπ : f.comp π = MvPolynomial.aeval z := MvPolynomial.algHom_ext fun l ↦ by simp [π, hf]
    rw [← hfπ, AlgHom.comp_apply, (hker P).1 (Ideal.subset_span hP), map_zero]

end Algebra.EntryAlgebra

namespace Algebra.TensorProduct

variable {k A R S : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- A base change of a tensor vanishes exactly when the images of its coefficients in a basis
do. -/
theorem map_eq_zero_iff_forall_coeff {ι : Type*} (b : Module.Basis ι k A) (g : R →ₐ[k] S)
    (w : R ⊗[k] A) :
    Algebra.TensorProduct.map g (AlgHom.id k A) w = 0 ↔
      ∀ i, g ((Algebra.TensorProduct.basis R b).repr w i) = 0 := by
  have h : ∀ i, (Algebra.TensorProduct.basis S b).repr
      (Algebra.TensorProduct.map g (AlgHom.id k A) w) i =
        g ((Algebra.TensorProduct.basis R b).repr w i) := fun i ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul r a => simp
  refine ⟨fun hw i ↦ ?_, fun hw ↦ (Algebra.TensorProduct.basis S b).repr.injective ?_⟩
  · rw [← h, hw, map_zero, Finsupp.zero_apply]
  · rw [map_zero]
    exact Finsupp.ext fun i ↦ (h i).trans (hw i)

end Algebra.TensorProduct
