import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Action
import Canon.RingTheory.NilHecke.SchubertBasis
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Free modules over the nil affine Hecke algebra have a rank

The nil affine Hecke algebra acts on polynomials, which are a free module of finite rank over the
symmetric polynomials. So it has a homomorphism to matrices over the coefficients, and it and its
subalgebras satisfy the rank condition.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke

namespace ComplementaryLemmas

/-- A ring with a homomorphism to a ring that satisfies the rank condition satisfies it, too. -/
theorem rankCondition_of_ringHom {R S : Type*} [Semiring R] [Semiring S] [RankCondition S]
    (f : R →+* S) : RankCondition R := by
  rw [rankCondition_iff_matrix]
  intro n m a b h
  exact rankCondition_iff_matrix.mp ‹_› n m (a.map f) (b.map f)
    (by rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)])

/-- The nil affine Hecke algebra has a homomorphism to matrices over the coefficients. -/
theorem exists_algHom_matrix (k : Type*) [CommRing k] (n : ℕ) :
    Nonempty (NilAffineHecke k (n + 1) →ₐ[k]
      Matrix (Perm (Fin (n + 1))) (Perm (Fin (n + 1))) k) := by
  let S := symmetricSubalgebra (Fin (n + 1)) ℤ
  let P := MvPolynomial (Fin (n + 1)) ℤ
  let x (a : Fin (n + 1)) : Module.End S P := LinearMap.mulLeft S (X a)
  let t (j : Fin (n + 1 - 1)) : Module.End S P := -divDiffSymmLinear ℤ (n := n) j
  have ht (j : Fin (n + 1 - 1)) (p : P) : t j p = SlTwoMultiplicity.dd (n + 1) j p := neg_neg _
  have h := SlTwoMultiplicity.isAction_dd (n + 1)
  have hxt : SlTwoMultiplicity.IsAction x t :=
    { comm := fun a b => LinearMap.ext fun p => mul_left_comm _ _ _
      sq := fun i => LinearMap.ext fun p => by
        rw [Module.End.mul_apply, ht, ht]
        exact LinearMap.congr_fun (h.sq i) p
      far := fun i j hij => LinearMap.ext fun p => by
        rw [Module.End.mul_apply, Module.End.mul_apply, ht, ht, ht, ht]
        exact LinearMap.congr_fun (h.far i j hij) p
      braid := fun i j hij => LinearMap.ext fun p => by
        simp only [Module.End.mul_apply, ht]
        exact LinearMap.congr_fun (h.braid i j hij) p
      mixed := fun i a => LinearMap.ext fun p => by
        have h' := LinearMap.congr_fun (h.mixed i a) p
        rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, ht, ht]
        refine h'.trans ?_
        rw [LinearMap.add_apply]
        congr 1
        split_ifs <;> rfl }
  -- the value of a symmetric polynomial at the origin
  let ε : S →+* k := (algebraMap ℤ k).comp ((eval 0).comp S.val.toRingHom)
  exact ⟨(hxt.map (ε.mapMatrix.comp
    (LinearMap.toMatrixAlgEquiv (schubertBasis' ℤ n)).toRingEquiv.toRingHom)).lift⟩

/-- The nil affine Hecke algebra and its subalgebras satisfy the rank condition. -/
instance rankCondition_subalgebra (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ)
    (H : Subalgebra k (NilAffineHecke k n)) : RankCondition H := by
  have : RankCondition (NilAffineHecke k n) := by
    cases n with
    | zero =>
      have h : SlTwoMultiplicity.IsAction (m := 0) (A := k) (fun a => a.elim0) fun j => j.elim0 :=
        ⟨fun a => a.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      exact rankCondition_of_ringHom (h.lift (k := k)).toRingHom
    | succ n =>
      obtain ⟨φ⟩ := exists_algHom_matrix k n
      exact rankCondition_of_ringHom φ.toRingHom
  exact rankCondition_of_ringHom H.val.toRingHom

end ComplementaryLemmas
