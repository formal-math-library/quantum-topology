import Canon.FoamCategories.Webster.Proofs.RedOrder.OneOrigin

/-!
# Diagrams turned upside down

With one red strand, turning diagrams upside down is an antiautomorphism of `T^lam` of degree
zero that fixes the idempotents and the dots of the colours that occur once. So the graded
dimensions modulo these dots are symmetric in the two colour sequences.

## Main statements

* `FloerLinks.Webster.RedOrder.seqGdim_comm`: the graded dimensions are symmetric.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open MulOpposite
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

/-- The degree of a crossing does not change when it is turned upside down. -/
theorem crossingDegree_swap {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ} (w : Triple ν ℓ) {a : ℕ}
    (h : a + 1 < KLR.size ν + ℓ) :
    Stendhal.crossingDegree D lam (w.swap a).1 a = Stendhal.crossingDegree D lam w.1 a := by
  obtain ⟨l₁, l₂, p, q, hw, rfl⟩ := w.exists_split₂ h
  rw [Triple.swap_val_append hw rfl, hw]
  rcases p with _ | i <;> rcases q with _ | j <;>
    simp [Stendhal.crossingDegree, D.dot_comm]

variable (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ)

/-- Turning upside down, on the quotient of the KLR algebra. -/
def cyclotomicReflection :
    OriginCyclotomic P lam μ →ₐ[k] (OriginCyclotomic P lam μ)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k
    ⟨(AlgHom.op (toOriginCyclotomic P lam μ)).comp (KLR.reflection P μ), fun a b => by
      rintro ⟨rfl, s, c, l, hs, rfl⟩
      have hc : Commute (KLR.e P s) (KLR.x P μ 0 ^ lam 0 c) :=
        Commute.pow_right (KLR.x_mul_e P 0 s).symm _
      rw [map_zero, AlgHom.comp_apply, map_mul, map_pow, KLR.reflection_x, KLR.reflection_e,
        ← op_pow, ← op_mul, AlgHom.op_apply_apply, unop_op, hc.eq, toOriginCyclotomic_firstDot hs, op_zero]⟩

/-- Turning upside down, on `T^lam`. -/
def originReflection : TensorProductAlgebra P lam μ →ₗ[k] TensorProductAlgebra P lam μ :=
  (originEquiv P lam μ).toLinearMap ∘ₗ (opLinearEquiv k).symm.toLinearMap ∘ₗ
    (cyclotomicReflection P lam μ).toLinearMap ∘ₗ (originEquiv P lam μ).symm.toLinearMap

variable {P lam μ}

/-- It reverses products. -/
theorem originReflection_mul (a b : TensorProductAlgebra P lam μ) :
    originReflection P lam μ (a * b) =
      originReflection P lam μ b * originReflection P lam μ a := by
  simp [originReflection]

/-- It sends one to one. -/
theorem originReflection_one :
    originReflection P lam μ (1 : TensorProductAlgebra P lam μ) = 1 := by
  simp [originReflection]

/-- Its value on the image of a diagram of the KLR algebra. -/
theorem originReflection_fromKLR (r : KLR.KLRAlgebra P μ) :
    originReflection P lam μ (fromKLR P lam μ r) =
      fromKLR P lam μ (KLR.reflection P μ r).unop := by
  have h : (originEquiv P lam μ).symm (fromKLR P lam μ r) = toOriginCyclotomic P lam μ r := by
    rw [AlgEquiv.symm_apply_eq]
    exact (fromCyclotomicAlg_apply r).symm
  simp only [originReflection, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, LinearEquiv.coe_coe, h]
  show originEquiv P lam μ (unop (cyclotomicReflection P lam μ (toOriginCyclotomic P lam μ r))) = _
  have hr : cyclotomicReflection P lam μ (toOriginCyclotomic P lam μ r) =
      (AlgHom.op (toOriginCyclotomic P lam μ)).comp (KLR.reflection P μ) r :=
    RingQuot.liftAlgHom_mkAlgHom_apply k _ _ r
  rw [hr]
  exact fromCyclotomicAlg_apply _

/-- It fixes the idempotents of triples. -/
theorem originReflection_e (w : Triple μ 1) :
    originReflection P lam μ (TensorProductAlgebra.e P lam w) =
      TensorProductAlgebra.e P lam w := by
  rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
  · have h : fromKLR P lam μ (KLR.e P s) = TensorProductAlgebra.e P lam (originTriple s) := by
      rw [fromKLR, KLR.e, KLR.lift_mk]
      rfl
    rw [← h, originReflection_fromKLR, KLR.reflection_e, unop_op]
  · rw [TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, map_zero]

/-- It fixes the dots. -/
theorem originReflection_x (a : ℕ) :
    originReflection P lam μ (ofStendhal P lam μ (StendhalAlgebra.x P lam μ a)) =
      ofStendhal P lam μ (StendhalAlgebra.x P lam μ a) := by
  rcases a with _ | a
  · have h0 : ofStendhal P lam μ (StendhalAlgebra.x P lam μ 0) = 0 := by
      rw [← mul_one (StendhalAlgebra.x P lam μ 0), ← StendhalAlgebra.sum_e P lam,
        Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
      · rw [StendhalAlgebra.x_red P lam (w := originTriple s) (l₁ := []) (l₂ := s.1.map some)
          (a := 0) rfl rfl, map_zero]
      · rw [map_mul, show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = 0 from
          TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, mul_zero]
    rw [h0, map_zero]
  · have h : fromKLR P lam μ (KLR.x P μ a) =
        ofStendhal P lam μ (StendhalAlgebra.x P lam μ (a + 1)) := by
      rw [fromKLR, KLR.x, KLR.lift_mk]
      rfl
    rw [← h, originReflection_fromKLR, KLR.reflection_x, unop_op]

/-- It fixes the crossings. -/
theorem originReflection_tau (a : ℕ) :
    originReflection P lam μ (ofStendhal P lam μ (StendhalAlgebra.tau P lam μ a)) =
      ofStendhal P lam μ (StendhalAlgebra.tau P lam μ a) := by
  rcases a with _ | a
  · have h0 : ofStendhal P lam μ (StendhalAlgebra.tau P lam μ 0) = 0 := by
      rw [← mul_one (StendhalAlgebra.tau P lam μ 0), ← StendhalAlgebra.sum_e P lam,
        Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      rcases exists_originTriple_or_isViolated w with ⟨s, rfl⟩ | hv
      · rcases hs : s.1 with _ | ⟨c, l⟩
        · have : KLR.size μ = 0 := by rw [← s.length_eq, hs]; rfl
          rw [StendhalAlgebra.tau_out P lam (by omega), zero_mul, map_zero]
        · rw [StendhalAlgebra.tau_mul_e, map_mul,
            show ofStendhal P lam μ (StendhalAlgebra.e P lam ((originTriple s).swap 0)) = 0 from
              TensorProductAlgebra.e_eq_zero_of_isViolated P lam
                ⟨c, none :: l.map some, Triple.swap_val_append (l₁ := []) (l₂ := l.map some)
                  (by simp [hs]) rfl⟩,
            zero_mul]
      · rw [map_mul, show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = 0 from
          TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, mul_zero]
    rw [h0, map_zero]
  · have h : fromKLR P lam μ (KLR.tau P μ a) =
        ofStendhal P lam μ (StendhalAlgebra.tau P lam μ (a + 1)) := by
      rw [fromKLR, KLR.tau, KLR.lift_mk]
      rfl
    rw [← h, originReflection_fromKLR, KLR.reflection_tau, unop_op]

/-- It preserves degrees. -/
theorem originReflection_mem_degreePiece {n : ℤ} {a : TensorProductAlgebra P lam μ}
    (ha : a ∈ degreePiece P lam μ n) : originReflection P lam μ a ∈ degreePiece P lam μ n := by
  obtain ⟨r, hr, rfl⟩ := ha
  suffices H : ∀ {r : StendhalAlgebra P lam μ} {n : ℤ}, HasDegree μ P lam r n →
      originReflection P lam μ (ofStendhal P lam μ r) ∈ degreePiece P lam μ n by
    induction hr using Submodule.span_induction with
    | mem r hr => exact H hr
    | zero => simp
    | add r r' _ _ h h' => rw [map_add, map_add]; exact add_mem h h'
    | smul c r _ h => rw [map_smul, map_smul]; exact Submodule.smul_mem _ c h
  intro r n hr
  induction hr with
  | e w =>
    rw [show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = TensorProductAlgebra.e P lam w
      from rfl, originReflection_e]
    exact TensorProductAlgebra.e_mem_degreePiece P lam w
  | x a w =>
    rw [map_mul, originReflection_mul, originReflection_x,
      show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = TensorProductAlgebra.e P lam w from rfl,
      originReflection_e, TensorProductAlgebra.e, ← map_mul, ← StendhalAlgebra.x_mul_e]
    exact ⟨_, Submodule.subset_span (HasDegree.x a w), rfl⟩
  | tau a w =>
    rw [map_mul, originReflection_mul, originReflection_tau,
      show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = TensorProductAlgebra.e P lam w from rfl,
      originReflection_e, TensorProductAlgebra.e, ← map_mul]
    rcases lt_or_ge (a + 1) (KLR.size μ + 1) with h | h
    · have hinv : (w.swap a).swap a = w := Triple.ext (KLR.swapAt_swapAt w.1 a)
      rw [show StendhalAlgebra.e P lam w * StendhalAlgebra.tau P lam μ a =
          StendhalAlgebra.tau P lam μ a * StendhalAlgebra.e P lam (w.swap a) by
        rw [StendhalAlgebra.tau_mul_e, hinv], ← crossingDegree_swap lam w h]
      exact ⟨_, Submodule.subset_span (HasDegree.tau a (w.swap a)), rfl⟩
    · rw [StendhalAlgebra.tau_out P lam h, mul_zero, map_zero]
      exact zero_mem _
  | @mul r s m n _ _ ihr ihs =>
    rw [map_mul, originReflection_mul, add_comm]
    exact SetLike.GradedMul.mul_mem ihs ihr

/-- It is an involution. -/
theorem originReflection_involutive : Function.Involutive (originReflection P lam μ) := fun a => by
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam a
  induction r using StendhalAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, originReflection_one,
      originReflection_one]
  | e w =>
    rw [show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = TensorProductAlgebra.e P lam w
      from rfl, originReflection_e, originReflection_e]
  | x a => rw [originReflection_x, originReflection_x]
  | tau a => rw [originReflection_tau, originReflection_tau]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, originReflection_mul, originReflection_mul, ha, hb]

/-- It fixes the dots of colours that occur once. -/
theorem originReflection_singleDot (i : I) :
    originReflection P lam μ (ofStendhal P lam μ (singleDot P lam μ i)) =
      ofStendhal P lam μ (singleDot P lam μ i) := by
  rw [singleDot, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, originReflection_mul, originReflection_x,
    show ofStendhal P lam μ (StendhalAlgebra.e P lam w) = TensorProductAlgebra.e P lam w from rfl,
    originReflection_e, TensorProductAlgebra.e, ← map_mul, ← StendhalAlgebra.x_mul_e, map_mul]

/-- It preserves the space of the dots of colours that occur once. -/
theorem originReflection_mem_dotSpace {S : Set I} (hS : ∀ i ∈ S, μ i ≤ 1)
    {a : TensorProductAlgebra P lam μ} (ha : a ∈ dotSpace P lam μ S) :
    originReflection P lam μ a ∈ dotSpace P lam μ S := by
  induction ha using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [LinearMap.mulLeft_apply, originReflection_mul, originReflection_singleDot,
      ← (commute_ofStendhal_singleDot (hS i i.2) _).eq]
    exact singleDot_mul_mem_dotSpace i.2 _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- The graded dimensions modulo the dots of colours that occur once are symmetric. -/
theorem seqGdim_comm {S : Set I} (hS : ∀ i ∈ S, μ i ≤ 1) (s t : KLR.Seq μ) :
    seqGdim P lam S s t = seqGdim P lam S t s := by
  let R := originReflection P lam μ
  let Rbar := (dotSpace P lam μ S).mapQ (dotSpace P lam μ S) R
    fun _ ha => originReflection_mem_dotSpace hS ha
  have hcorner : ∀ (w z : Triple μ 1) n, (corner P lam w z n).map R = corner P lam z w n := by
    have hle : ∀ (w z : Triple μ 1) n a, a ∈ corner P lam w z n → R a ∈ corner P lam z w n :=
      fun w z n a ha => ⟨originReflection_mem_degreePiece ha.1,
        by conv_rhs => rw [← ha.2.2]
           rw [originReflection_mul, originReflection_e],
        by conv_rhs => rw [← ha.2.1]
           rw [originReflection_mul, originReflection_e]⟩
    intro w z n
    refine le_antisymm ?_ fun a ha => ⟨R a, hle z w n a ha, originReflection_involutive a⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hle w z n a ha
  refine LaurentPolynomial.ext fun n => ?_
  rw [seqGdim, seqGdim, coeff_modGdim, coeff_modGdim]
  congr 1
  have hinj : Function.Injective Rbar := by
    refine Function.Involutive.injective fun a => ?_
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ a
    simp [Rbar, R, Submodule.mapQ_apply, originReflection_involutive b]
  have himage : (modCorner P lam S (originTriple s) (originTriple t) n).map Rbar =
      modCorner P lam S (originTriple t) (originTriple s) n := by
    rw [modCorner, modCorner]
    conv_rhs => rw [← hcorner]
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [← himage]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

end FloerLinks.Webster.RedOrder

end
