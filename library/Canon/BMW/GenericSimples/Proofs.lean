import Canon.BMW.GenericSimples.Statements
import Canon.Lemmas.BMW.GenericSemisimple
import Canon.Lemmas.BMW.ShortPresentation
import Canon.Lemmas.TensorCat.SimpleClassModule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Simple modules of the Birman–Wenzl algebras at generic parameters: proof
-/

namespace BMWShortAlgebra

/-- Route: the source (Ohtsuki's problem list, §6.3) states the result without proof and refers to
J. Murakami and to Birman and Wenzl for the analysis of the algebra, citing no lemma; the argument
here is that of Birman and Wenzl and of Wenzl's later paper.  The short presentation is isomorphic
to the one with the long list of relations (`BMWShortAlgebra.equivBMWAlgebraB`, from
`BMWAlgebraB.liftCrossings`), which is finite over the scalars (`BMWAlgebraB.finite`) and, outside
the zeros of a nonzero polynomial, semisimple with simple modules indexed by the partitions of the
`n - 2 k` (`BMWAlgebraB.generic_semisimple_classification`).  Of Wenzl's argument, the induction on
the tower is `BMWAlgebraB.injective_of_tower`, the lemma on Jones's basic construction is
`SandwichIdeal.eq_zero_of_mem_span_mul_mul_of_map_eq_zero`, and the Hecke quotients, semisimple at
generic parameters by `HeckeAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center`, enter by
`BMW.exists_polynomial_finrank_center_hecke`.  Departure: Wenzl finds semisimplicity wherever `q` is
no root of unity and `r` is not, up to sign, a power of `q`, from the weights of the Markov trace
given by Kauffman's polynomial; here the trace is that of tensor representations
(`BMW.Datum.markovTrace`), the result is deformed from their parameters, so that the polynomial is
not explicit, and the simple modules are counted by the dimension of the centre.
`TensorCat.nonempty_equiv_simpleClass_moduleCat` turns the complete list of simple modules into the
bijection with the isomorphism classes. -/
theorem generic_finite_semisimple_simpleClass_proved.{v} (n : ℕ) (_hn : 1 ≤ n) :
    ∃ Z : Set (Fin 2 → ℂ), AffineVariety.IsAlgebraicSet Z ∧
      (∃ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z) ∧
      ∀ l m : ℂˣ, ![(l : ℂ), (m : ℂ)] ∉ Z →
        Module.Finite ℂ (BMWShortAlgebra ℂ l m n) ∧
        IsSemisimpleRing (BMWShortAlgebra ℂ l m n) ∧
        Nonempty ((Σ k : Fin (n / 2 + 1), Nat.Partition (n - 2 * k)) ≃
          TensorCat.SimpleClass (ModuleCat.{v} (BMWShortAlgebra ℂ l m n))) := by
  obtain ⟨f, hf, h⟩ := BMWAlgebraB.generic_semisimple_classification.{v} n
  refine ⟨{x | MvPolynomial.eval x f = 0}, ⟨{f}, by simp⟩, ?_, fun l m hlm => ?_⟩
  · have hne : f * MvPolynomial.X 0 * MvPolynomial.X 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hf (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1)
    obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (f * MvPolynomial.X 0 * MvPolynomial.X 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (MvPolynomial.funext fun x => by rw [hall x, map_zero])
    simp only [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hx
    have hxx : ![x 0, x 1] = x := by
      funext i
      fin_cases i <;> rfl
    refine ⟨Units.mk0 _ hx.1.2, Units.mk0 _ hx.2, fun h0 => hx.1.1 ?_⟩
    simp only [Units.val_mk0, hxx] at h0
    exact h0
  let φ : BMWShortAlgebra ℂ l m n ≃ₐ[ℂ] BMWAlgebraB ℂ l m n := equivBMWAlgebraB l m
  obtain ⟨hss, V, hsimple, hinj, hcomplete⟩ := h l m hlm
  have := BMWAlgebraB.finite l m n
  refine ⟨Module.Finite.equiv φ.symm.toLinearEquiv, φ.symm.toRingEquiv.isSemisimpleRing, ?_⟩
  let σ : BMWShortAlgebra ℂ l m n →+* BMWAlgebraB ℂ l m n := φ.toRingEquiv.toRingHom
  have : RingHomSurjective σ := ⟨φ.surjective⟩
  refine TensorCat.nonempty_equiv_simpleClass_moduleCat.{v}
    (fun i => (ModuleCat.restrictScalars σ).obj (V i)) (fun i => ?_) (fun i j ⟨e⟩ => ?_)
    fun M _ _ hM => ?_
  · let L : (ModuleCat.restrictScalars σ).obj (V i) →ₛₗ[σ] V i :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (L.isSimpleModule_iff_of_bijective Function.bijective_id).2 (hsimple i)
  · refine hinj i j ⟨{ e.toAddEquiv with map_smul' := fun b x => ?_ }⟩
    obtain ⟨a, rfl⟩ := φ.surjective b
    exact e.map_smul a x
  · let : Module (BMWAlgebraB ℂ l m n) M := Module.compHom M φ.symm.toRingEquiv.toRingHom
    let L : M →ₛₗ[σ] M :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => show a • x = φ.symm (φ a) • x by rw [AlgEquiv.symm_apply_apply] }
    obtain ⟨i, ⟨e⟩⟩ :=
      hcomplete M ((L.isSimpleModule_iff_of_bijective Function.bijective_id).1 hM)
    refine ⟨i, ⟨{ e.toAddEquiv with map_smul' := fun a x => ?_ }⟩⟩
    show e (a • x) = φ a • e x
    rw [← e.map_smul]
    exact congrArg e (L.map_smul' a x)

end BMWShortAlgebra
