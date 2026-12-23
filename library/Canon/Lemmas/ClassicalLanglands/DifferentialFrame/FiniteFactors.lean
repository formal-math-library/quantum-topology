import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism

/-!
# Factors of products with the differential operators

Let the tensor product of a module with a differential frame and of the operators, on which
coordinate fields act by the Leibniz rule, be finite over the operators.  Then the module is finite
over the functions: it is the quotient of the product by the multiples of the coordinate fields.

## Main results

* `DifferentialFrame.finite_of_finite_product`
-/

noncomputable section

open TensorProduct

namespace DifferentialFrame

variable {R D N T : Type*} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  [AddCommGroup N] [Module D N] [AddCommGroup T] [Module D T]

/-- A subgroup that contains the multiples of an element by functions and the images of the
coordinate fields contains all multiples of the element. -/
theorem smul_mem_of_coeff_of_op {S : AddSubgroup T} {x : T} (hc : ∀ f, Φ.coeff f • x ∈ S)
    (ho : ∀ i y, Φ.op i • y ∈ S) (P : D) : P • x ∈ S := by
  obtain ⟨Q, rfl⟩ : ∃ Q, (Φ.transposeEquiv Q).unop = P :=
    ⟨_, Φ.transposeEquiv_unop_transposeEquiv P⟩
  obtain ⟨s, rfl⟩ := Φ.nf.surjective Q
  induction s using MvPolynomial.induction_on with
  | C r => simpa [transposeEquiv_coeff] using hc r
  | add p q hp hq =>
    rw [map_add, map_add, MulOpposite.unop_add, add_smul]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [nf_mul_X, map_mul, transposeEquiv_op, MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul,
      neg_smul]
    exact neg_mem (ho i _)

variable {Φ} [Module R N] [Module R D] (hN : ∀ (r : R) (m : N), r • m = Φ.coeff r • m)
  (hD : ∀ (r : R) (P : D), r • P = Φ.coeff r * P) {τ : N →+ D →+ T}
  (hτ : ∀ r m P, τ (r • m) P = Φ.coeff r • τ m P)
  (hop : ∀ i m P, Φ.op i • τ m P = τ (Φ.op i • m) P + τ m (Φ.op i * P))
  {e : N ⊗[R] D ≃+ T} (he : ∀ m P, e (m ⊗ₜ P) = τ m P)

include hN hD hτ hop he

/-- **A module whose product with the operators is finite** over the operators is finite over the
functions. -/
theorem finite_of_finite_product [Module.Finite D T] : Module.Finite R N := by
  -- the product, projected along the multiples of the coordinate fields
  let p : T →+ N := (TensorProduct.liftAddHom (AddMonoidHom.flip
    { toFun := fun P => (DistribSMul.toAddMonoidHom N (Φ.transposeEquiv P).unop)
      map_zero' := by ext; simp
      map_add' := fun P Q => by ext; simp [add_smul] } : N →+ D →+ N) (fun r m P => by
        simp [hN, hD, transposeEquiv_coeff, mul_smul])).comp e.symm.toAddMonoidHom
  have hp (m : N) (P : D) : p (τ m P) = (Φ.transposeEquiv P).unop • m := by
    rw [← he]
    simp [p]
  have hp₀ (i : Fin n) (x : T) : p (Φ.op i • x) = 0 := by
    obtain ⟨y, rfl⟩ := e.surjective x
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, smul_add, map_add, hy, hz, add_zero]
    | tmul m P =>
      rw [he, hop, map_add, hp, hp, map_mul, transposeEquiv_op]
      simp [mul_smul]
  have hgen : Submodule.span D (Set.range fun m : N => τ m 1) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    induction y with
    | zero => simp
    | add y z hy hz =>
      rw [map_add]
      exact add_mem (hy trivial) (hz trivial)
    | tmul m P =>
      let S : AddSubgroup D :=
        { carrier := {P | ∀ m, τ m P ∈ Submodule.span D (Set.range fun m : N => τ m 1)}
          zero_mem' := fun m => by simp
          add_mem' := fun hP hQ m => by
            rw [map_add]
            exact add_mem (hP m) (hQ m)
          neg_mem' := fun hP m => by
            rw [map_neg]
            exact neg_mem (hP m) }
      have h := Φ.smul_mem_of_forall (N := S) (fun r P hP m => by
        rw [smul_eq_mul, ← hD, ← he, ← smul_tmul, he]
        exact hP _) (fun i P hP m => by
          rw [smul_eq_mul, ← sub_eq_of_eq_add' (hop i m P)]
          exact sub_mem (Submodule.smul_mem _ _ (hP m)) (hP _)) P
            (m := 1) (fun m => Submodule.subset_span ⟨m, rfl⟩)
      rw [he]
      simpa using h m
  classical
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (hgen ▸ Module.Finite.fg_top : (Submodule.span D (Set.range fun m : N => τ m 1)).FG)
  rw [← Set.image_univ, Finset.subset_set_image_iff] at hs
  obtain ⟨t, -, rfl⟩ := hs
  have hp₁ (m : N) : p (τ m 1) = m := by simp [hp]
  have key : ∀ x ∈ Submodule.span D (t.image fun m : N => τ m 1 : Set T), ∀ P : D,
      p (P • x) ∈ Submodule.span R (t : Set N) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact Φ.smul_mem_of_coeff_of_op (S := (Submodule.span R (t : Set N)).toAddSubgroup.comap p)
        (fun r => by
          rw [AddSubgroup.mem_comap, ← hτ, hp₁]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hm))
        (fun i y => by
          rw [AddSubgroup.mem_comap, hp₀]
          exact zero_mem _)
    | zero => simp
    | add x y _ _ hx hy => exact fun P => by simpa using add_mem (hx P) (hy P)
    | smul Q x _ hx => exact fun P => by simpa [mul_smul] using hx (P * Q)
  refine ⟨t, eq_top_iff.2 fun m _ => ?_⟩
  simpa [hp₁] using key (τ m 1) (by rw [← hs', hgen]; trivial) 1

end DifferentialFrame

end
