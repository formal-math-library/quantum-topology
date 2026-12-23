import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap

/-!
# The value of a diagram in coloured strands among Stendhal diagrams

Cutting out the corner of triples and forgetting red dots gives a linear map from the KLR algebra of
the extended datum onto the algebra of Stendhal diagrams, before the violated ones are killed.

## Main definitions

* `FloerLinks.Webster.RedKLR.cornerValue`: the map.

## Main statements

* `FloerLinks.Webster.RedKLR.cornerValue_mul`: it is multiplicative through triples.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon Canon.Stendhal
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) {n : ℕ} (lam : Fin n → I → ℕ) (μ : I →₀ ℕ)

/-- The Stendhal diagram of a diagram in coloured strands. -/
def cornerValue : RedAlgebra P lam μ →ₗ[k] Canon.StendhalAlgebra P lam μ :=
  (redEquiv P lam μ).symm.toLinearMap ∘ₗ cornerProj P lam μ

variable {P lam μ}

/-- Modulo violated diagrams it is the map onto the tensor product algebra. -/
theorem ofStendhal_cornerValue (r : RedAlgebra P lam μ) :
    Canon.TensorProductAlgebra.ofStendhal P lam μ (cornerValue P lam μ r) =
      cornerMap P lam μ r := rfl

/-- It is multiplicative through the idempotent of triples. -/
theorem cornerValue_mul (r r' : RedAlgebra P lam μ) :
    cornerValue P lam μ (r * redUnit P lam μ * r') =
      cornerValue P lam μ r * cornerValue P lam μ r' := by
  show (redEquiv P lam μ).symm (cornerProj P lam μ _) = _
  rw [cornerProj_mul, map_mul]
  rfl

/-- It forgets the idempotent of triples on either side. -/
theorem cornerValue_redUnit_mul_mul (r : RedAlgebra P lam μ) :
    cornerValue P lam μ (redUnit P lam μ * r * redUnit P lam μ) = cornerValue P lam μ r := by
  show (redEquiv P lam μ).symm (cornerProj P lam μ _) = (redEquiv P lam μ).symm _
  congr 1
  refine IsIdempotentElem.Corner.val_injective ?_
  rw [val_cornerProj, val_cornerProj]
  congr 1
  simp only [← mul_assoc, (isIdempotentElem_redUnit P lam μ).eq]
  rw [mul_assoc (_ * r), (isIdempotentElem_redUnit P lam μ).eq]

/-- The diagram whose value in the corner is that of `r`. -/
theorem cornerValue_eq_of_val {t : Canon.StendhalAlgebra P lam μ} {r : RedAlgebra P lam μ}
    (h : (redEmbedding P lam μ t).val =
      redQuotientMap P lam μ (redUnit P lam μ * r * redUnit P lam μ)) :
    cornerValue P lam μ r = t := by
  show (redEquiv P lam μ).symm _ = t
  rw [AlgEquiv.symm_apply_eq]
  exact IsIdempotentElem.Corner.val_injective ((val_cornerProj r).trans h.symm)

/-- Red dots have the value zero. -/
theorem cornerValue_eq_zero_of_mem_redIdeal {r : RedAlgebra P lam μ}
    (hr : r ∈ redIdeal P lam μ) : cornerValue P lam μ r = 0 :=
  cornerValue_eq_of_val <| by
    rw [map_zero, IsIdempotentElem.Corner.val_zero, map_mul, map_mul,
      show redQuotientMap P lam μ r = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hr, mul_zero,
      zero_mul]

/-- What has the value zero is, between triples, a red dot. -/
theorem redUnit_mul_mul_mem_redIdeal {r : RedAlgebra P lam μ}
    (h : cornerValue P lam μ r = 0) :
    redUnit P lam μ * r * redUnit P lam μ ∈ redIdeal P lam μ := by
  have h' : cornerProj P lam μ r = 0 :=
    (redEquiv P lam μ).symm.injective (h.trans (map_zero _).symm)
  have h'' := congrArg IsIdempotentElem.Corner.val h'
  rw [val_cornerProj, IsIdempotentElem.Corner.val_zero] at h''
  exact Ideal.Quotient.eq_zero_iff_mem.1 h''

/-- It forgets the idempotent of triples on the left. -/
theorem cornerValue_redUnit_mul (r : RedAlgebra P lam μ) :
    cornerValue P lam μ (redUnit P lam μ * r) = cornerValue P lam μ r := by
  rw [← cornerValue_redUnit_mul_mul (redUnit P lam μ * r), ← mul_assoc (redUnit P lam μ),
    (isIdempotentElem_redUnit P lam μ).eq, cornerValue_redUnit_mul_mul]

/-- It is onto. -/
theorem cornerValue_surjective : Function.Surjective (cornerValue P lam μ) := fun t => by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ)
    (redEmbedding P lam μ t).val
  refine ⟨r, cornerValue_eq_of_val ?_⟩
  rw [map_mul, map_mul, hr, IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]

/-- The idempotent of a triple goes to that of the triple. -/
theorem cornerValue_e (w : Triple μ n) :
    cornerValue P lam μ (Canon.KLR.e (extParams P lam) w.toSeq) = StendhalAlgebra.e P lam w :=
  cornerValue_eq_of_val <| by
    rw [redEmbedding_e, val_redGen_e, redUnit_mul_toSeq, toSeq_mul_redUnit]

/-- The idempotent of triples goes to `1`. -/
theorem cornerValue_redUnit : cornerValue P lam μ (redUnit P lam μ) = 1 :=
  cornerValue_eq_of_val <| by
    rw [map_one, IsIdempotentElem.Corner.val_one, (isIdempotentElem_redUnit P lam μ).eq,
      (isIdempotentElem_redUnit P lam μ).eq]

/-- Dots go to dots. -/
theorem cornerValue_x (a : ℕ) :
    cornerValue P lam μ (Canon.KLR.x (extParams P lam) _ a) = StendhalAlgebra.x P lam μ a :=
  cornerValue_eq_of_val <| by
    rw [redEmbedding_x, map_mul, map_mul]
    rfl

/-- Crossings go to crossings. -/
theorem cornerValue_tau (a : ℕ) :
    cornerValue P lam μ (Canon.KLR.tau (extParams P lam) _ a) = StendhalAlgebra.tau P lam μ a :=
  cornerValue_eq_of_val <| by
    rw [redEmbedding_tau, map_mul, map_mul]
    rfl

end FloerLinks.Webster.RedKLR

end
