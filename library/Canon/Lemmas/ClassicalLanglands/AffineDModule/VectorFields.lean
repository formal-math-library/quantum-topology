/-
Integrable connections on affine spaces, given by all vector fields.
-/
import Canon.ClassicalLanglands.AffineDModule.Connection

/-!
# Integrable connections on affine spaces and vector fields

An integrable connection on a sheaf of modules over a smooth variety lets every vector field act,
linearly in the field, by the Leibniz rule and compatibly with brackets (Hotta, Takeuchi and
Tanisaki, Lemma 1.2.1). On an affine space with finitely many coordinates it is the same as the
derivatives along the coordinate fields, which `AffineDModule.Connection` records.

## Main results

* `AffineDModule.Connection.exists_equiv_vectorFields`.
-/

noncomputable section

open CategoryTheory

universe u

namespace AffineDModule.Connection

open MvPolynomial (pderiv X)

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ]

theorem sum_smul_pderiv_apply (a : σ → MvPolynomial σ k) (p : MvPolynomial σ k) :
    (∑ i, a i • pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) p =
      ∑ i, a i * pderiv i p := by
  refine (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := MvPolynomial σ k)
    (M := MvPolynomial σ k)) _ _) p).trans ?_
  rw [Finset.sum_apply]
  rfl

/-- A vector field on an affine space is the combination of the coordinate fields with its values
on the coordinates. -/
theorem eq_sum_smul_pderiv (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :
    D = ∑ i, D (X i) • pderiv i := by
  classical
  refine MvPolynomial.derivation_ext fun j => ?_
  simp [sum_smul_pderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]

variable {N : ModuleCat.{u} (MvPolynomial σ k)}

/-- The operator of a vector field. -/
def along (c : Connection N) :
    Derivation k (MvPolynomial σ k) (MvPolynomial σ k) →ₗ[MvPolynomial σ k] N →+ N where
  toFun D := ∑ i, D (X i) • c.del i
  map_add' D D' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' p D := by simp [mul_smul, Finset.smul_sum]

theorem along_apply (c : Connection N) (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (m : N) : c.along D m = ∑ i, D (X i) • c.del i m := by
  simp [along]

theorem along_pderiv (c : Connection N) (i : σ) : c.along (pderiv i) = c.del i := by
  classical
  ext m
  simp [along_apply, MvPolynomial.pderiv_X, Pi.single_apply]

theorem along_smul (c : Connection N) (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (p : MvPolynomial σ k) (m : N) : c.along D (p • m) = D p • m + p • c.along D m := by
  have h : D p = ∑ i, D (X i) * pderiv i p := by
    conv_lhs => rw [eq_sum_smul_pderiv D, sum_smul_pderiv_apply]
  simp only [along_apply, c.leibniz, smul_add, Finset.sum_add_distrib, h, Finset.sum_smul,
    Finset.smul_sum, mul_smul, smul_comm p]

theorem along_lie (c : Connection N) (D D' : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (m : N) : c.along ⁅D, D'⁆ m = c.along D (c.along D' m) - c.along D' (c.along D m) := by
  have key (A B : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :
      c.along A (c.along B m) =
        ∑ i, A (B (X i)) • c.del i m + ∑ i, ∑ j, (A (X i) * B (X j)) • c.del i (c.del j m) := by
    rw [along_apply c B, map_sum]
    simp only [along_smul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [along_apply, Finset.smul_sum, ← mul_smul, mul_comm]
  rw [key, key, Finset.sum_comm (f := fun i j => (D' (X i) * D (X j)) • c.del i (c.del j m))]
  simp only [c.comm, mul_comm (D' _)]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, along_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Derivation.commutator_apply, sub_smul]

variable (N)

/-- **Integrable connections are actions of all vector fields.** On an affine space the derivatives
along the coordinates determine, and are determined by, an additive operator `∇_D` for every vector
field `D` that is linear in `D`, satisfies the Leibniz rule and takes brackets to commutators. -/
theorem exists_equiv_vectorFields :
    ∃ e : {nabla : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) →ₗ[MvPolynomial σ k] N →+ N //
        (∀ D (p : MvPolynomial σ k) (m : N), nabla D (p • m) = D p • m + p • nabla D m) ∧
          ∀ D D' m, nabla ⁅D, D'⁆ m = nabla D (nabla D' m) - nabla D' (nabla D m)} ≃ Connection N,
      ∀ nabla i, (e nabla).del i = nabla.1 (pderiv i) := by
  refine ⟨{ toFun := fun nabla =>
              { del := fun i => nabla.1 (pderiv i)
                leibniz := fun i p m => nabla.2.1 _ p m
                comm := fun i j m => ?_ }
            invFun := fun c => ⟨c.along, c.along_smul, c.along_lie⟩
            left_inv := fun nabla => Subtype.ext (LinearMap.ext fun D => ?_)
            right_inv := fun c => ?_ }, fun _ _ => rfl⟩
  · have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) :=
      Derivation.ext fun p => by rw [Derivation.commutator_apply, pderiv_comm, sub_self]; rfl
    have := nabla.2.2 (pderiv i) (pderiv j) m
    rwa [h, map_zero, AddMonoidHom.zero_apply, eq_comm, sub_eq_zero] at this
  · conv_rhs => rw [eq_sum_smul_pderiv D, map_sum]
    simp only [map_smul]
    rfl
  · obtain ⟨del, leibniz, comm⟩ := c
    have h : (fun i => along ⟨del, leibniz, comm⟩ (pderiv i)) = del := funext (along_pderiv _)
    simp only [h]

end AffineDModule.Connection
