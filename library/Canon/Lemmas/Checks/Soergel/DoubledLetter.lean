import Canon.Lemmas.Soergel.Monoidal
import Canon.Soergel.CartanRouquier

/-!
# The square of Soergel's bimodule of a reflection

In the split Grothendieck ring of Soergel bimodules the class of `B_s` behaves like the element
`b_s` of the Hecke algebra, whose square is `(v + v⁻¹) b_s`.  For every realization over a field in
which `2` is invertible, `B_s ⊗ B_s` is the direct sum of `B_s(1)` and `B_s(-1)`; the same holds for
the Bott–Samelson bimodule of a word that begins with a doubled letter.  The maps come from the
decomposition of a polynomial into a fixed one and a multiple of the root by a fixed one.

## Main results

* `Checks.DoubledLetter.isDouble_reflectionBimodule`: the square of `B_s`.
* `Checks.DoubledLetter.isDouble_cartanBottSamelson`: words that begin with a doubled letter.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Checks.DoubledLetter

open Soergel BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B)

/-- The difference of a polynomial and its reflection is a multiple of the root. -/
theorem rootPoly_dvd (g : MvPolynomial (Fin n) k) :
    rootPoly k P s ∣ g - rootReflection k P s g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    have h : p * X j - rootReflection k P s (p * X j) = (p - rootReflection k P s p) * X j +
        rootReflection k P s p * (P.coroot s j • rootPoly k P s) := by
      rw [map_mul, show rootReflection k P s (X j) = X j - P.coroot s j • rootPoly k P s from
        aeval_X ..]
      ring
    rw [h]
    refine dvd_add (hp.mul_right _) (Dvd.dvd.mul_left ?_ _)
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_left _ _

/-- The reflection is an involution. -/
theorem rootReflection_rootReflection (g : MvPolynomial (Fin n) k) :
    rootReflection k P s (rootReflection k P s g) = g := by
  refine AlgHom.congr_fun (φ₁ := (rootReflection k P s).comp (rootReflection k P s))
    (φ₂ := AlgHom.id k _) (MvPolynomial.algHom_ext fun j => ?_) g
  rw [AlgHom.comp_apply, AlgHom.id_apply, show rootReflection k P s (X j) =
    X j - P.coroot s j • rootPoly k P s from aeval_X .., map_sub, map_smul,
    rootReflection_rootPoly, show rootReflection k P s (X j) =
    X j - P.coroot s j • rootPoly k P s from aeval_X ..]
  simp

variable [NeZero (2 : k)]

/-- The root is not zero. -/
theorem rootPoly_ne_zero : rootPoly k P s ≠ 0 := fun h => by
  have h1 : MvPolynomial.eval (P.coroot s) (rootPoly k P s) = 2 := by
    rw [← P.root_coroot s]
    conv_rhs => rw [pi_eq_sum_univ' (P.coroot s)]
    simp only [rootPoly, map_sum, map_smul, smul_eq_mul, smul_eval, eval_X, mul_comm]
  rw [h, map_zero] at h1
  exact two_ne_zero h1.symm

/-- Half of the divided difference: `g ↦ (g - s g) / (2 α)`. -/
def halfDifference (g : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  C 2⁻¹ * (rootPoly_dvd P s g).choose

/-- The defining property of half of the divided difference. -/
theorem halfDifference_spec (g : MvPolynomial (Fin n) k) :
    2 * (rootPoly k P s * halfDifference P s g) = g - rootReflection k P s g := by
  have h : (2 : MvPolynomial (Fin n) k) * C 2⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  rw [(rootPoly_dvd P s g).choose_spec, halfDifference]
  linear_combination (rootPoly k P s * (rootPoly_dvd P s g).choose) * h

/-- The value is determined by the defining property. -/
theorem halfDifference_eq {g v : MvPolynomial (Fin n) k}
    (h : 2 * (rootPoly k P s * v) = g - rootReflection k P s g) : halfDifference P s g = v := by
  rw [← halfDifference_spec] at h
  have h2 : (2 : MvPolynomial (Fin n) k) ≠ 0 := by
    rw [← map_ofNat C 2]
    exact (map_ne_zero_iff _ (C_injective _ _)).2 two_ne_zero
  exact (mul_left_cancel₀ (rootPoly_ne_zero P s) (mul_left_cancel₀ h2 h)).symm

/-- Half of the divided difference is a fixed polynomial. -/
theorem halfDifference_mem (g : MvPolynomial (Fin n) k) :
    halfDifference P s g ∈ fixedPoly (rootReflection k P s) := by
  refine (halfDifference_eq P s ?_).symm
  have h := congrArg (rootReflection k P s) (halfDifference_spec P s g)
  rw [map_mul, map_mul, map_ofNat, rootReflection_rootPoly, map_sub,
    rootReflection_rootReflection] at h
  linear_combination -h

/-- Half of the divided difference is linear over the fixed polynomials. -/
theorem halfDifference_mul {c : MvPolynomial (Fin n) k} (hc : c ∈ fixedPoly (rootReflection k P s))
    (g : MvPolynomial (Fin n) k) : halfDifference P s (c * g) = c * halfDifference P s g :=
  halfDifference_eq P s (by
    rw [map_mul, show rootReflection k P s c = c from hc, ← mul_sub, ← halfDifference_spec]
    ring)

/-- Half of the divided difference as a linear map. -/
def halfDifferenceₗ : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k where
  toFun := halfDifference P s
  map_add' g h := halfDifference_eq P s (by
    rw [mul_add, mul_add, halfDifference_spec, halfDifference_spec, map_add]
    ring)
  map_smul' c g := by
    rw [MvPolynomial.smul_eq_C_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul]
    exact halfDifference_mul P s ((rootReflection k P s).commutes c) g

omit [NeZero (2 : k)] in
/-- A factor of a homogeneous polynomial is homogeneous, if the other factor is and has degree
two. -/
theorem mem_of_mul_mem {α v : MvPolynomial (Fin n) k} {d : ℤ} (hα : α ∈ polyPiece k n 2)
    (h0 : α ≠ 0) (h : α * v ∈ polyPiece k n d) : v ∈ polyPiece k n (d - 2) := by
  have hT : Internal.proj (polyPiece k n) (isInternal_polyPiece k n) d ∘ₗ LinearMap.mulLeft k α =
      LinearMap.mulLeft k α ∘ₗ
        Internal.proj (polyPiece k n) (isInternal_polyPiece k n) (d - 2) := by
    refine Internal.ext_of_isInternal (polyPiece k n) (isInternal_polyPiece k n) fun e x hx => ?_
    have hm := mul_mem_polyPiece k n 2 e α x hα hx
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    by_cases he : e = d - 2
    · subst he
      rw [Internal.proj_of_mem _ _ hx, Internal.proj_of_mem]
      rwa [add_sub_cancel] at hm
    · rw [Internal.proj_of_mem_ne _ _ (Ne.symm he) hx,
        Internal.proj_of_mem_ne _ _ (fun h => he (by omega)) hm, mul_zero]
  have h1 := LinearMap.congr_fun hT v
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h1
  rw [Internal.proj_of_mem _ _ h] at h1
  rw [mul_left_cancel₀ h0 h1]
  exact Internal.proj_mem _ _ _ _

/-- Half of the divided difference lowers degrees by two. -/
theorem halfDifference_mem_polyPiece {d : ℤ} {g : MvPolynomial (Fin n) k}
    (hg : g ∈ polyPiece k n d) : halfDifference P s g ∈ polyPiece k n (d - 2) := by
  refine mem_of_mul_mem (α := (2 : k) • rootPoly k P s)
    (Submodule.smul_mem _ _ (rootPoly_mem_polyPiece k P s))
    (smul_ne_zero two_ne_zero (rootPoly_ne_zero P s)) ?_
  rw [smul_mul_assoc, ofNat_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat, halfDifference_spec]
  exact sub_mem hg (isDegreePreserving_rootReflection k P s d g hg)

section Pure

omit [NeZero (2 : k)]

/-- The pure tensors of the bimodule of the reflection, as a bilinear map. -/
def pure : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k]
    (reflectionBimodule k P s).carrier :=
  LinearMap.mk₂ k (fun f g => f ⊗ₜ[fixedPoly (rootReflection k P s)] g)
    (fun f f' g => TensorProduct.add_tmul f f' g) (fun c f g => TensorProduct.smul_tmul' c f g)
    (fun f g g' => TensorProduct.tmul_add f g g') (fun c f g => TensorProduct.tmul_smul c f g)

variable {P s} in
/-- Fixed polynomials move through the tensor sign. -/
theorem pure_mul {c : MvPolynomial (Fin n) k} (hc : c ∈ fixedPoly (rootReflection k P s))
    (f g : MvPolynomial (Fin n) k) : pure P s (c * f) g = pure P s f (c * g) :=
  TensorProduct.smul_tmul (⟨c, hc⟩ : fixedPoly (rootReflection k P s)) f g

/-- The left action of a variable on a pure tensor. -/
theorem xl_pure (j : Fin n) (f g : MvPolynomial (Fin n) k) :
    (reflectionBimodule k P s).xl j (pure P s f g) = pure P s (X j * f) g := by
  show ((X j : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)] (1 : MvPolynomial
    (Fin n) k)) * (f ⊗ₜ[fixedPoly (rootReflection k P s)] g) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- The right action of a variable on a pure tensor. -/
theorem xr_pure (j : Fin n) (f g : MvPolynomial (Fin n) k) :
    (reflectionBimodule k P s).xr j (pure P s f g) = pure P s f (X j * g) := by
  show ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)] (X j : MvPolynomial
    (Fin n) k)) * (f ⊗ₜ[fixedPoly (rootReflection k P s)] g) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- A property of pure tensors that is kept by sums holds on the whole bimodule. -/
theorem pure_induction {motive : (reflectionBimodule k P s).carrier → Prop}
    (pure : ∀ f g, motive (pure P s f g)) (add : ∀ x y, motive x → motive y → motive (x + y))
    (x : (reflectionBimodule k P s).carrier) : motive x := by
  induction x using TensorProduct.induction_on with
  | zero =>
    have h := pure 0 0
    rwa [map_zero] at h
  | tmul f g => exact pure f g
  | add x y hx hy => exact add x y hx hy

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- A balanced bilinear map gives a linear map out of the bimodule of the reflection. -/
def lift (β : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hβ : ∀ c ∈ fixedPoly (rootReflection k P s), ∀ f g, β (c * f) g = β f (c * g)) :
    (reflectionBimodule k P s).carrier →ₗ[k] V where
  toFun := TensorProduct.liftAddHom (R := fixedPoly (rootReflection k P s))
    (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) fun c f g => hβ c c.2 f g
  map_add' := map_add _
  map_smul' c t := by
    induction t using pure_induction with
    | pure f g => exact LinearMap.congr_fun (β.map_smul c f) g
    | add x y hx hy =>
      rw [smul_add]
      exact (map_add _ _ _).trans ((congrArg₂ _ hx hy).trans (by
        rw [← smul_add]
        exact congrArg _ (map_add _ _ _).symm))

/-- The value of the linear map on a pure tensor. -/
@[simp]
theorem lift_pure (β : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k →ₗ[k] V)
    (hβ : ∀ c ∈ fixedPoly (rootReflection k P s), ∀ f g, β (c * f) g = β f (c * g))
    (f g : MvPolynomial (Fin n) k) : lift P s β hβ (pure P s f g) = β f g := rfl

/-- Linear maps out of the bimodule that agree on pure tensors are equal. -/
theorem hom_ext {φ ψ : (reflectionBimodule k P s).carrier →ₗ[k] V}
    (h : ∀ f g, φ (pure P s f g) = ψ (pure P s f g)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  induction x using pure_induction with
  | pure f g => exact h f g
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A polynomial moves through the tensor product with another bimodule. -/
theorem tmul_pure_mul (N : BimoduleComplex k n) (f g p : MvPolynomial (Fin n) k) (y : N.carrier) :
    tmul (reflectionBimodule k P s) N (pure P s f (g * p)) y =
      tmul (reflectionBimodule k P s) N (pure P s f g) (lact N p y) := by
  induction p using MvPolynomial.induction_on generalizing y with
  | C a =>
    rw [lact_C, mul_comm, ← MvPolynomial.smul_eq_C_mul, map_smul, BimoduleComplex.smul_tmul,
      BimoduleComplex.tmul_smul]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, LinearMap.add_apply, BimoduleComplex.tmul_add, ← hp, ← hq,
      BimoduleComplex.add_tmul]
  | mul_X p j hp =>
    rw [lact_mul_X, ← hp, ← xr_tmul, xr_pure, show g * (p * X j) = X j * (g * p) by ring]

/-- The left action of a polynomial on a pure tensor. -/
theorem lact_pure (p f g : MvPolynomial (Fin n) k) :
    lact (reflectionBimodule k P s) p (pure P s f g) = pure P s (p * f) g := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a => rw [lact_C, ← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply]
  | add p q hp hq =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, hp, hq, LinearMap.add_apply]
  | mul_X p j hp => rw [lact_mul_X, xl_pure, hp, mul_assoc]

end Pure

/-- The map `B_s → B_s ⊗ B_s` with `f ⊗ g ↦ (f ⊗ e) ⊗ (1 ⊗ g)`. -/
def split (e : MvPolynomial (Fin n) k) : (reflectionBimodule k P s).carrier →ₗ[k]
    ((reflectionBimodule k P s).tensor (reflectionBimodule k P s)).carrier :=
  lift P s ((tmulₗ (reflectionBimodule k P s) (reflectionBimodule k P s)).compl₁₂
    ((pure P s).flip e) (pure P s 1)) fun c hc f g => by
      show tmul _ _ (pure P s (c * f) e) (pure P s 1 g) =
        tmul _ _ (pure P s f e) (pure P s 1 (c * g))
      rw [pure_mul hc, mul_comm c e, tmul_pure_mul, lact_pure, mul_one, ← pure_mul hc, mul_one]

/-- The map `g ⊗ h ↦ f ⊗ ∂(e g) h` of the bimodule of the reflection, for half of the divided
difference `∂`. -/
def joinAux (f e : MvPolynomial (Fin n) k) :
    (reflectionBimodule k P s).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
  lift P s ((LinearMap.mul k (MvPolynomial (Fin n) k) ∘ₗ halfDifferenceₗ P s ∘ₗ
    LinearMap.mulLeft k e).compr₂ (pure P s f)) fun c hc g h => by
      show pure P s f (halfDifference P s (e * (c * g)) * h) =
        pure P s f (halfDifference P s (e * g) * (c * h))
      rw [mul_left_comm, halfDifference_mul P s hc]
      congr 1
      ring

/-- The bilinear map `(f ⊗ e, g ⊗ h) ↦ f ⊗ ∂(a e g) h`, for half of the divided difference `∂`. -/
def joinBilinear (a : MvPolynomial (Fin n) k) : (reflectionBimodule k P s).carrier →ₗ[k]
    (reflectionBimodule k P s).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
  lift P s (LinearMap.mk₂ k (fun f e => joinAux P s f (a * e))
    (fun f f' e => hom_ext P s fun g h => by
      show pure P s (f + f') _ = pure P s f _ + pure P s f' _
      rw [map_add, LinearMap.add_apply])
    (fun c f e => hom_ext P s fun g h => by
      show pure P s (c • f) _ = c • pure P s f _
      rw [map_smul, LinearMap.smul_apply])
    (fun f e e' => hom_ext P s fun g h => by
      show pure P s f (halfDifferenceₗ P s (a * (e + e') * g) * h) =
        pure P s f (halfDifferenceₗ P s (a * e * g) * h) +
          pure P s f (halfDifferenceₗ P s (a * e' * g) * h)
      rw [mul_add, add_mul, map_add, add_mul, map_add])
    (fun c f e => hom_ext P s fun g h => by
      show pure P s f (halfDifferenceₗ P s (a * (c • e) * g) * h) =
        c • pure P s f (halfDifferenceₗ P s (a * e * g) * h)
      rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_mul_assoc, map_smul]))
    fun c hc f e => hom_ext P s fun g h => by
      show pure P s (c * f) (halfDifference P s (a * e * g) * h) =
        pure P s f (halfDifference P s (a * (c * e) * g) * h)
      rw [pure_mul hc, mul_left_comm a, mul_assoc c, halfDifference_mul P s hc, ← mul_assoc c]

/-- The value of the bilinear map on pure tensors. -/
theorem joinBilinear_pure (a f e g h : MvPolynomial (Fin n) k) :
    joinBilinear P s a (pure P s f e) (pure P s g h) =
      pure P s f (halfDifference P s (a * e * g) * h) := rfl

/-- The map `B_s ⊗ B_s → B_s` with `(f ⊗ e) ⊗ (g ⊗ h) ↦ f ⊗ ∂(a e g) h`, for half of the divided
difference `∂`. -/
def join (a : MvPolynomial (Fin n) k) :
    ((reflectionBimodule k P s).tensor (reflectionBimodule k P s)).carrier →ₗ[k]
      (reflectionBimodule k P s).carrier :=
  tensorLift _ _ (joinBilinear P s a) fun j x y => by
    induction x using pure_induction with
    | pure f e =>
      induction y using pure_induction with
      | pure g h =>
        rw [xr_pure, xl_pure, joinBilinear_pure, joinBilinear_pure,
          show a * (X j * e) * g = a * e * (X j * g) by ring]
      | add y y' h h' => rw [map_add, map_add, map_add, h, h']
    | add x x' h h' =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h']

/-- The value of `join` on pure tensors. -/
theorem join_pure (a f e g h : MvPolynomial (Fin n) k) :
    join P s a (tmul _ _ (pure P s f e) (pure P s g h)) =
      pure P s f (halfDifference P s (a * e * g) * h) := rfl

omit [NeZero (2 : k)] in
/-- The value of `split` on a pure tensor. -/
theorem split_pure (e f g : MvPolynomial (Fin n) k) :
    split P s e (pure P s f g) = tmul _ _ (pure P s f e) (pure P s 1 g) := rfl

/-- Half of the divided difference of a constant and of the root. -/
theorem halfDifference_one : halfDifference P s 1 = 0 :=
  halfDifference_eq P s (by rw [map_one, mul_zero, mul_zero, sub_self])

/-- Half of the divided difference of the root is one. -/
theorem halfDifference_rootPoly : halfDifference P s (rootPoly k P s) = 1 :=
  halfDifference_eq P s (by rw [rootReflection_rootPoly]; ring)

/-- Half of the divided difference of the square of the root is zero. -/
theorem halfDifference_rootPoly_sq :
    halfDifference P s (rootPoly k P s * rootPoly k P s) = 0 :=
  halfDifference_eq P s (by rw [map_mul, rootReflection_rootPoly]; ring)

/-- Every polynomial is the sum of a fixed one and a multiple of the root by a fixed one. -/
theorem halfDifference_decomposition (g : MvPolynomial (Fin n) k) :
    halfDifference P s (rootPoly k P s * g) + rootPoly k P s * halfDifference P s g = g := by
  have h : halfDifference P s (rootPoly k P s * g) = g - rootPoly k P s * halfDifference P s g :=
    halfDifference_eq P s (by
      have h1 := halfDifference_spec P s g
      rw [map_mul, rootReflection_rootPoly]
      linear_combination -(rootPoly k P s) * h1)
  rw [h, sub_add_cancel]

omit [NeZero (2 : k)] in
/-- A pure tensor of homogeneous polynomials is homogeneous. -/
theorem pure_mem {p q a : ℤ} {f g : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n p)
    (hg : g ∈ polyPiece k n q) (ha : p + q = a + 1) :
    pure P s f g ∈ (reflectionBimodule k P s).piece a 0 := by
  show _ ∈ (if (0 : ℤ) = 0 then fixedTensorPiece (rootReflection k P s) (a + 1) else ⊥)
  rw [if_pos rfl]
  exact Submodule.subset_span ⟨p, f, g, hf, by rwa [← ha, add_sub_cancel_left], rfl⟩

omit [NeZero (2 : k)] in
/-- A property of the homogeneous elements that holds for pure tensors of homogeneous polynomials
and is kept by linear combinations. -/
theorem piece_induction {a b : ℤ} {motive : (reflectionBimodule k P s).carrier → Prop}
    (pure : ∀ (p : ℤ) (f g : MvPolynomial (Fin n) k), b = 0 → f ∈ polyPiece k n p →
      g ∈ polyPiece k n (a + 1 - p) → motive (pure P s f g))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x)) (x : (reflectionBimodule k P s).carrier)
    (hx : x ∈ (reflectionBimodule k P s).piece a b) : motive x := by
  change x ∈ (if b = 0 then fixedTensorPiece (rootReflection k P s) (a + 1) else ⊥) at hx
  by_cases hb : b = 0
  · rw [if_pos hb] at hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := ht
      exact pure p f g hb hf hg
    | zero => exact zero
    | add x y _ _ hx hy => exact add x y hx hy
    | smul c x _ hx => exact smul c x hx
  · rw [if_neg hb] at hx
    rw [show x = 0 from (Submodule.mem_bot k).1 hx]
    exact zero

omit [NeZero (2 : k)] in
/-- The map `split` is a homomorphism of bimodules, of the degree of `e` lowered by one. -/
theorem isBimodHom_split {e : MvPolynomial (Fin n) k} {d : ℤ} (he : e ∈ polyPiece k n d) :
    IsBimodHom (reflectionBimodule k P s)
      ((reflectionBimodule k P s).tensor (reflectionBimodule k P s)) (d - 1) 0 (split P s e) where
  xl j x := by
    induction x using pure_induction with
    | pure f g => rw [xl_pure, split_pure, split_pure, tensor_xl_tmul, xl_pure]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  xr j x := by
    induction x using pure_induction with
    | pure f g => rw [xr_pure, split_pure, split_pure, tensor_xr_tmul, xr_pure]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  mem a b x hx := by
    refine piece_induction P s (motive := fun x => split P s e x ∈ _) (fun p f g hb hf hg => ?_) ?_
      (fun x y hx hy => ?_) (fun c x hx => ?_) x hx
    · subst hb
      rw [split_pure]
      have h := tmul_mem_piece _ _ (pure_mem P s hf he (a := p + d - 1) (by ring))
        (pure_mem P s (one_mem_polyPiece k n) hg (a := a - p) (by ring))
      rwa [show p + d - 1 + (a - p) = a + (d - 1) by ring] at h
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy
    · rw [map_smul]
      exact Submodule.smul_mem _ c hx

omit [NeZero (2 : k)] in
/-- Linear maps out of `B_s ⊗ B_s` that agree on pure tensors are equal. -/
theorem tensor_hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {φ ψ : ((reflectionBimodule k P s).tensor (reflectionBimodule k P s)).carrier →ₗ[k] V}
    (h : ∀ f e g h, φ (tmul _ _ (pure P s f e) (pure P s g h)) =
      ψ (tmul _ _ (pure P s f e) (pure P s g h))) : φ = ψ := by
  refine tensor_ext _ _ fun x y => ?_
  induction x using pure_induction with
  | pure f e =>
    induction y using pure_induction with
    | pure g g' => exact h f e g g'
    | add y y' hy hy' => rw [BimoduleComplex.tmul_add, map_add, map_add, hy, hy']
  | add x x' hx hx' => rw [BimoduleComplex.add_tmul, map_add, map_add, hx, hx']

/-- The map `join` is a homomorphism of bimodules, of the degree of `a` lowered by one. -/
theorem isBimodHom_join {a : MvPolynomial (Fin n) k} {d : ℤ} (ha : a ∈ polyPiece k n d) :
    IsBimodHom ((reflectionBimodule k P s).tensor (reflectionBimodule k P s))
      (reflectionBimodule k P s) (d - 1) 0 (join P s a) where
  xl j t := by
    refine LinearMap.congr_fun (f := join P s a ∘ₗ (tensor _ _).xl j)
      (g := (reflectionBimodule k P s).xl j ∘ₗ join P s a) (tensor_hom_ext P s fun f e g h => ?_) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_xl_tmul, xl_pure, join_pure, join_pure,
      xl_pure]
  xr j t := by
    refine LinearMap.congr_fun (f := join P s a ∘ₗ (tensor _ _).xr j)
      (g := (reflectionBimodule k P s).xr j ∘ₗ join P s a) (tensor_hom_ext P s fun f e g h => ?_) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_xr_tmul, xr_pure, join_pure, join_pure,
      xr_pure, mul_left_comm]
  mem c b t ht := by
    have hadd : ∀ x y, join P s a x ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) →
        join P s a y ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) →
        join P s a (x + y) ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) :=
      fun x y hx hy => by
        rw [map_add]
        exact add_mem hx hy
    have hsmul : ∀ (r : k) x,
        join P s a x ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) →
        join P s a (r • x) ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) :=
      fun r x hx => by
        rw [map_smul]
        exact Submodule.smul_mem _ r hx
    have hzero : join P s a 0 ∈ (reflectionBimodule k P s).piece (c + (d - 1)) (b + 0) := by
      rw [map_zero]
      exact zero_mem _
    refine tensor_piece_induction _ _ (fun p q x y hx hy => ?_) hzero hadd hsmul t ht
    refine piece_induction P s (motive := fun x => join P s a (tmul _ _ x y) ∈ _)
      (fun p₁ f e hq hf he => ?_) ?_ (fun x x' hx hx' => ?_) (fun r x hx => ?_) x hx
    · refine piece_induction P s (motive := fun y => join P s a (tmul _ _ (pure P s f e) y) ∈ _)
        (fun p₂ g h hb hg hh => ?_) ?_ (fun y y' hy hy' => ?_) (fun r y hy => ?_) y hy
      · rw [join_pure, show b + 0 = 0 by omega]
        refine pure_mem P s hf (mul_mem_polyPiece k n _ _ _ _ (halfDifference_mem_polyPiece P s
          (mul_mem_polyPiece k n _ _ _ _ (mul_mem_polyPiece k n _ _ _ _ ha he) hg)) hh) ?_
        ring
      · rw [BimoduleComplex.tmul_zero]
        exact hzero
      · rw [BimoduleComplex.tmul_add]
        exact hadd _ _ hy hy'
      · rw [BimoduleComplex.tmul_smul]
        exact hsmul _ _ hy
    · rw [BimoduleComplex.zero_tmul]
      exact hzero
    · rw [BimoduleComplex.add_tmul]
      exact hadd _ _ hx hx'
    · rw [BimoduleComplex.smul_tmul]
      exact hsmul _ _ hx

section Double

omit [NeZero (2 : k)]

variable {M N : BimoduleComplex k n}

/-- `M` is the direct sum of the shifts `N(1)` and `N(-1)` of `N`, by inclusions `i₁`, `i₂` and
projections `p₁`, `p₂`. -/
def IsDouble (M N : BimoduleComplex k n) : Prop :=
  ∃ (i₁ i₂ : N.carrier →ₗ[k] M.carrier) (p₁ p₂ : M.carrier →ₗ[k] N.carrier),
    ((N.shift (-1) 0).IsHom M 0 i₁ ∧ (N.shift 1 0).IsHom M 0 i₂ ∧
      M.IsHom (N.shift (-1) 0) 0 p₁ ∧ M.IsHom (N.shift 1 0) 0 p₂) ∧
    (p₁ ∘ₗ i₁ = LinearMap.id ∧ p₁ ∘ₗ i₂ = 0 ∧ p₂ ∘ₗ i₁ = 0 ∧ p₂ ∘ₗ i₂ = LinearMap.id) ∧
    i₁ ∘ₗ p₁ + i₂ ∘ₗ p₂ = LinearMap.id

/-- Homomorphisms out of and into a shift are homomorphisms that change the degree. -/
theorem IsDouble.of_isBimodHom {i₁ i₂ : N.carrier →ₗ[k] M.carrier}
    {p₁ p₂ : M.carrier →ₗ[k] N.carrier} (hi₁ : IsBimodHom N M (-1) 0 i₁)
    (hi₂ : IsBimodHom N M 1 0 i₂) (hp₁ : IsBimodHom M N 1 0 p₁) (hp₂ : IsBimodHom M N (-1) 0 p₂)
    (h : p₁ ∘ₗ i₁ = LinearMap.id ∧ p₁ ∘ₗ i₂ = 0 ∧ p₂ ∘ₗ i₁ = 0 ∧ p₂ ∘ₗ i₂ = LinearMap.id)
    (hs : i₁ ∘ₗ p₁ + i₂ ∘ₗ p₂ = LinearMap.id) : IsDouble M N := by
  have hl : ∀ {a : ℤ} {f : N.carrier →ₗ[k] M.carrier}, IsBimodHom N M a 0 f →
      (N.shift a 0).IsHom M 0 f := fun {a f} h =>
    ⟨fun i => LinearMap.ext (h.xl i), fun i => LinearMap.ext (h.xr i), fun p q m hm => by
      have h1 := h.mem _ _ m (show m ∈ N.piece (p - a) (q - 0) from hm)
      rwa [sub_add_cancel, sub_zero] at h1⟩
  have hr : ∀ {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}, IsBimodHom M N b 0 f → b = -a →
      M.IsHom (N.shift a 0) 0 f := fun {a b f} h hb =>
    ⟨fun i => LinearMap.ext (h.xl i), fun i => LinearMap.ext (h.xr i), fun p q m hm => by
      have h1 := h.mem _ _ m hm
      show f m ∈ N.piece (p - a) (q + 0 - 0)
      rwa [sub_zero, sub_eq_add_neg, ← hb]⟩
  exact ⟨i₁, i₂, p₁, p₂, ⟨hl hi₁, hl hi₂, hr hp₁ (by norm_num), hr hp₂ rfl⟩, h, hs⟩

/-- The same for the tensor products with a third bimodule, up to an isomorphism. -/
theorem IsDouble.tensor_of_isBimodHom {i₁ i₂ : N.carrier →ₗ[k] M.carrier}
    {p₁ p₂ : M.carrier →ₗ[k] N.carrier} (hi₁ : IsBimodHom N M (-1) 0 i₁)
    (hi₂ : IsBimodHom N M 1 0 i₂) (hp₁ : IsBimodHom M N 1 0 p₁) (hp₂ : IsBimodHom M N (-1) 0 p₂)
    (h : p₁ ∘ₗ i₁ = LinearMap.id ∧ p₁ ∘ₗ i₂ = 0 ∧ p₂ ∘ₗ i₁ = 0 ∧ p₂ ∘ₗ i₂ = LinearMap.id)
    (hs : i₁ ∘ₗ p₁ + i₂ ∘ₗ p₂ = LinearMap.id) (X L : BimoduleComplex k n)
    (e : (M.tensor X).carrier ≃ₗ[k] L.carrier) (he : IsBimodHom (M.tensor X) L 0 0 e.toLinearMap) :
    IsDouble L (N.tensor X) := by
  have hX := IsBimodHom.id X
  have hid : tensorMap i₁ LinearMap.id hi₁.xr hX.xl ∘ₗ tensorMap p₁ LinearMap.id hp₁.xr hX.xl +
      tensorMap i₂ LinearMap.id hi₂.xr hX.xl ∘ₗ tensorMap p₂ LinearMap.id hp₂.xr hX.xl =
        LinearMap.id := tensor_ext _ _ fun m x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_apply]
    rw [← BimoduleComplex.add_tmul]
    exact congrArg (fun m => tmul M X m x) (LinearMap.congr_fun hs m)
  refine IsDouble.of_isBimodHom (he.comp (hi₁.tensorMap hX)) (he.comp (hi₂.tensorMap hX))
    ((hp₁.tensorMap hX).comp (IsBimodHom.symm e he))
    ((hp₂.tensorMap hX).comp (IsBimodHom.symm e he))
    ⟨tensor_ext _ _ fun m x => ?_, tensor_ext _ _ fun m x => ?_, tensor_ext _ _ fun m x => ?_,
      tensor_ext _ _ fun m x => ?_⟩ (LinearMap.ext fun l => ?_)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, tensorMap_tmul,
      LinearMap.id_apply]
    rw [show p₁ (i₁ m) = m from LinearMap.congr_fun h.1 m]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, tensorMap_tmul,
      LinearMap.id_apply, LinearMap.zero_apply]
    rw [show p₁ (i₂ m) = 0 from LinearMap.congr_fun h.2.1 m, BimoduleComplex.zero_tmul]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, tensorMap_tmul,
      LinearMap.id_apply, LinearMap.zero_apply]
    rw [show p₂ (i₁ m) = 0 from LinearMap.congr_fun h.2.2.1 m, BimoduleComplex.zero_tmul]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, tensorMap_tmul,
      LinearMap.id_apply]
    rw [show p₂ (i₂ m) = m from LinearMap.congr_fun h.2.2.2 m]
  · have hl := congrArg e (LinearMap.congr_fun hid (e.symm l))
    rw [LinearMap.id_apply, e.apply_symm_apply, LinearMap.add_apply, map_add] at hl
    exact hl

end Double

/-- The composites of the projections and the inclusions. -/
theorem join_comp_split (a e : MvPolynomial (Fin n) k) (c : k)
    (h : halfDifference P s (a * e) = C c) : join P s a ∘ₗ split P s e = c • LinearMap.id := by
  refine hom_ext P s fun f g => ?_
  rw [LinearMap.comp_apply, split_pure, join_pure, mul_one, h, ← MvPolynomial.smul_eq_C_mul,
    map_smul, LinearMap.smul_apply, LinearMap.id_apply]

omit [NeZero (2 : k)] in
/-- A polynomial moves from the third factor to the second. -/
theorem tmul_pure_pure (f e g h : MvPolynomial (Fin n) k) :
    tmul (reflectionBimodule k P s) (reflectionBimodule k P s) (pure P s f e) (pure P s g h) =
      tmul _ _ (pure P s f (e * g)) (pure P s 1 h) := by
  rw [tmul_pure_mul, lact_pure, mul_one]

/-- The projections and the inclusions add up to the identity. -/
theorem split_comp_join : split P s 1 ∘ₗ join P s (rootPoly k P s) +
    split P s (rootPoly k P s) ∘ₗ join P s 1 = LinearMap.id := by
  refine tensor_hom_ext P s fun f e g h => ?_
  have key : ∀ a u, tmul (reflectionBimodule k P s) (reflectionBimodule k P s) (pure P s f a)
      (pure P s 1 (halfDifference P s u * h)) =
        tmul _ _ (pure P s f (a * halfDifference P s u)) (pure P s 1 h) := fun a u => by
    rw [← pure_mul (halfDifference_mem P s u), mul_one, tmul_pure_pure]
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, join_pure, join_pure,
    split_pure, split_pure, LinearMap.id_apply, key, key, ← BimoduleComplex.add_tmul, ← map_add,
    one_mul, one_mul, mul_assoc, halfDifference_decomposition, ← tmul_pure_pure]

/-- The composites of the inclusions and the projections of `B_s ⊗ B_s`. -/
theorem join_comp_split_eq :
    join P s (rootPoly k P s) ∘ₗ split P s 1 = LinearMap.id ∧
      join P s (rootPoly k P s) ∘ₗ split P s (rootPoly k P s) = 0 ∧
      join P s 1 ∘ₗ split P s 1 = 0 ∧
      join P s 1 ∘ₗ split P s (rootPoly k P s) = LinearMap.id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [join_comp_split P s _ _ 1 (by rw [mul_one, halfDifference_rootPoly, map_one]), one_smul]
  · rw [join_comp_split P s _ _ 0 (by rw [halfDifference_rootPoly_sq, map_zero]), zero_smul]
  · rw [join_comp_split P s _ _ 0 (by rw [mul_one, halfDifference_one, map_zero]), zero_smul]
  · rw [join_comp_split P s _ _ 1 (by rw [one_mul, halfDifference_rootPoly, map_one]), one_smul]

/-- **`B_s ⊗ B_s` is the direct sum of `B_s(1)` and `B_s(-1)`.** -/
theorem isDouble_reflectionBimodule :
    IsDouble ((reflectionBimodule k P s).tensor (reflectionBimodule k P s))
      (reflectionBimodule k P s) :=
  IsDouble.of_isBimodHom
    ((isBimodHom_split P s (one_mem_polyPiece k n)).congr_deg (zero_sub 1) rfl)
    ((isBimodHom_split P s (rootPoly_mem_polyPiece k P s)).congr_deg (by norm_num) rfl)
    ((isBimodHom_join P s (rootPoly_mem_polyPiece k P s)).congr_deg (by norm_num) rfl)
    ((isBimodHom_join P s (one_mem_polyPiece k n)).congr_deg (zero_sub 1) rfl)
    (join_comp_split_eq P s) (split_comp_join P s)

/-- **The Bott–Samelson bimodule of a word that begins with a doubled letter** `s` is the direct sum
of the shifts by `1` and by `-1` of the one with a single `s`. -/
theorem isDouble_cartanBottSamelson (w : List B) :
    IsDouble (cartanBottSamelson k P (s :: s :: w)) (cartanBottSamelson k P (s :: w)) :=
  IsDouble.tensor_of_isBimodHom
    ((isBimodHom_split P s (one_mem_polyPiece k n)).congr_deg (zero_sub 1) rfl)
    ((isBimodHom_split P s (rootPoly_mem_polyPiece k P s)).congr_deg (by norm_num) rfl)
    ((isBimodHom_join P s (rootPoly_mem_polyPiece k P s)).congr_deg (by norm_num) rfl)
    ((isBimodHom_join P s (one_mem_polyPiece k n)).congr_deg (zero_sub 1) rfl)
    (join_comp_split_eq P s) (split_comp_join P s) (cartanBottSamelson k P w) _
    (assocEquiv _ _ _) (assocEquiv_isBimodHom _ _ _)

end Checks.DoubledLetter
