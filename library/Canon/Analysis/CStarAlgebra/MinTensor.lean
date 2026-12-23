import Canon.Analysis.CStarAlgebra.CStarSeminorm
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The minimal tensor product of C*-algebras

For unital C*-algebras `A`, `B` the minimal, or spatial, norm of `x` in the algebraic tensor
product is the supremum of the operator norms of `(π ⊗ ρ) x` on `H ⊗ K`, over the representations
`π` of `A` on `H` and `ρ` of `B` on `K`.  The completion is the minimal C*-tensor product.

The tensor product of two Hilbert spaces is not completed: a bounded operator and its extension to
the completion have the same norm.

## Main definitions

* `CStarSeminorm.spatial A B`: the spatial C*-seminorm on the algebraic tensor product.
* `CStarMinTensor A B`: the minimal tensor product, with `tmul`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace

universe u v

/-- A pair of representations of two C*-algebras on Hilbert spaces, both of which preserve the unit.
Representations that do not preserve it would give the same spatial norm.

See more: standard textbooks -/
structure CStarRepPair (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] where
  /-- The space of the first representation. -/
  H : Type u
  /-- The space of the second representation. -/
  K : Type u
  [normedH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  [normedK : NormedAddCommGroup K]
  [innerK : InnerProductSpace ℂ K]
  [completeK : CompleteSpace K]
  /-- The representation of the first algebra. -/
  left : A →⋆ₐ[ℂ] (H →L[ℂ] H)
  /-- The representation of the second algebra. -/
  right : B →⋆ₐ[ℂ] (K →L[ℂ] K)

namespace CStarRepPair

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (P : CStarRepPair A B)

instance : NormedAddCommGroup P.H := P.normedH
instance : InnerProductSpace ℂ P.H := P.innerH
instance : CompleteSpace P.H := P.completeH
instance : NormedAddCommGroup P.K := P.normedK
instance : InnerProductSpace ℂ P.K := P.innerK
instance : CompleteSpace P.K := P.completeK

/-- The action `a ↦ π a ⊗ 1` on the tensor product of the spaces. -/
def leftHom : A →ₐ[ℂ] (P.H ⊗[ℂ] P.K →L[ℂ] P.H ⊗[ℂ] P.K) :=
  AlgHom.ofLinearMap
    { toFun := fun a => (P.left a).rTensor P.K
      map_add' := fun a b => by rw [map_add, ContinuousLinearMap.rTensor_add]
      map_smul' := fun c a => by rw [map_smul, ContinuousLinearMap.rTensor_smul]; rfl }
    (by simp) fun a b => by simp [ContinuousLinearMap.rTensor_mul]

/-- The action `b ↦ 1 ⊗ ρ b` on the tensor product of the spaces. -/
def rightHom : B →ₐ[ℂ] (P.H ⊗[ℂ] P.K →L[ℂ] P.H ⊗[ℂ] P.K) :=
  AlgHom.ofLinearMap
    { toFun := fun b => (P.right b).lTensor P.H
      map_add' := fun a b => by rw [map_add, ContinuousLinearMap.lTensor_add]
      map_smul' := fun c a => by rw [map_smul, ContinuousLinearMap.lTensor_smul]; rfl }
    (by simp) fun a b => by simp [ContinuousLinearMap.lTensor_mul]

/-- The representation `π ⊗ ρ` of the algebraic tensor product. -/
def tensorHom : A ⊗[ℂ] B →ₐ[ℂ] (P.H ⊗[ℂ] P.K →L[ℂ] P.H ⊗[ℂ] P.K) :=
  Algebra.TensorProduct.lift P.leftHom P.rightHom fun a b => by
    refine ContinuousLinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul h k => simp [leftHom, rightHom]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

theorem tensorHom_tmul_apply (a : A) (b : B) (h : P.H) (k : P.K) :
    P.tensorHom (a ⊗ₜ b) (h ⊗ₜ k) = P.left a h ⊗ₜ P.right b k := by
  simp [tensorHom, leftHom, rightHom]

theorem tensorHom_adjoint (x : A ⊗[ℂ] B) (v w : P.H ⊗[ℂ] P.K) :
    ⟪P.tensorHom (star x) v, w⟫_ℂ = ⟪v, P.tensorHom x w⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp [star_add, inner_add_left, inner_add_right, hy, hz]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, inner_add_left, inner_add_left, hy, hz]
    | tmul h k =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, inner_add_right, inner_add_right, hy, hz]
      | tmul h' k' =>
        rw [TensorProduct.star_tmul, tensorHom_tmul_apply, tensorHom_tmul_apply,
          TensorProduct.inner_tmul, TensorProduct.inner_tmul, map_star, map_star,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

theorem norm_sq_tensorHom_le (x : A ⊗[ℂ] B) :
    ‖P.tensorHom x‖ ^ 2 ≤ ‖P.tensorHom (star x * x)‖ := by
  rw [← Real.le_sqrt (norm_nonneg (P.tensorHom x)) (norm_nonneg (P.tensorHom (star x * x)))]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (norm_nonneg (P.tensorHom (star x * x)))]
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖P.tensorHom x v‖ ^ 2
      = RCLike.re ⟪P.tensorHom x v, P.tensorHom x v⟫_ℂ :=
        (inner_self_eq_norm_sq (P.tensorHom x v)).symm
    _ = RCLike.re ⟪P.tensorHom (star x * x) v, v⟫_ℂ := by
        rw [map_mul]
        exact congrArg RCLike.re (P.tensorHom_adjoint x (P.tensorHom x v) v).symm
    _ ≤ ‖P.tensorHom (star x * x)‖ * ‖v‖ ^ 2 := by
        refine (re_inner_le_norm (P.tensorHom (star x * x) v) v).trans ?_
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((P.tensorHom (star x * x)).le_opNorm v) (norm_nonneg v)

theorem norm_tensorHom_star (x : A ⊗[ℂ] B) : ‖P.tensorHom (star x)‖ = ‖P.tensorHom x‖ := by
  have key : ∀ y : A ⊗[ℂ] B, ‖P.tensorHom y‖ ≤ ‖P.tensorHom (star y)‖ := by
    intro y
    have h := (P.norm_sq_tensorHom_le y).trans
      ((congrArg norm (map_mul P.tensorHom _ _)).le.trans
        (norm_mul_le (P.tensorHom (star y)) (P.tensorHom y)))
    rw [sq] at h
    rcases (norm_nonneg (P.tensorHom y)).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg (P.tensorHom (star y))
    · exact le_of_mul_le_mul_right h h0
  exact le_antisymm (by simpa using key (star x)) (key x)

theorem norm_tensorHom_star_mul_self (x : A ⊗[ℂ] B) :
    ‖P.tensorHom (star x * x)‖ = ‖P.tensorHom x‖ ^ 2 := by
  refine le_antisymm ?_ (P.norm_sq_tensorHom_le x)
  rw [map_mul, sq]
  exact (norm_mul_le (P.tensorHom (star x)) (P.tensorHom x)).trans (by rw [norm_tensorHom_star])

theorem norm_tensorHom_tmul_le (a : A) (b : B) : ‖P.tensorHom (a ⊗ₜ b)‖ ≤ ‖a‖ * ‖b‖ := by
  refine le_of_eq_of_le (congrArg norm (Algebra.TensorProduct.lift_tmul _ _ _ a b)) ?_
  refine (norm_mul_le (P.leftHom a) (P.rightHom b)).trans
    (mul_le_mul ?_ ?_ (norm_nonneg (P.rightHom b)) (norm_nonneg a))
  · exact ((P.left a).norm_rTensor_le P.K).trans (NonUnitalStarAlgHom.norm_apply_le P.left a)
  · exact ((P.right b).norm_lTensor_le P.H).trans (NonUnitalStarAlgHom.norm_apply_le P.right b)

/-- The representations on the zero spaces. -/
def trivial (A B : Type u) [CStarAlgebra A] [CStarAlgebra B] : CStarRepPair A B where
  H := PUnit
  K := PUnit
  left := { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
            map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _,
            commutes' := fun _ => Subsingleton.elim _ _, map_star' := fun _ => Subsingleton.elim _ _ }
  right := { toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
             map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _,
             commutes' := fun _ => Subsingleton.elim _ _, map_star' := fun _ => Subsingleton.elim _ _ }

end CStarRepPair

variable (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]

instance : Nonempty (CStarRepPair A B) := ⟨CStarRepPair.trivial A B⟩

theorem CStarRepPair.bddAbove_norm_tensorHom (x : A ⊗[ℂ] B) :
    BddAbove (Set.range fun P : CStarRepPair A B => ‖P.tensorHom x‖) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Set.forall_mem_range.2 fun P =>
      ((congrArg norm (map_zero P.tensorHom)).trans ContinuousLinearMap.opNorm_zero).le⟩
  | tmul a b => exact ⟨_, Set.forall_mem_range.2 fun P => P.norm_tensorHom_tmul_le a b⟩
  | add y z hy hz =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨d, hd⟩ := hz
    exact ⟨c + d, Set.forall_mem_range.2 fun P => (congrArg norm (map_add P.tensorHom y z)).le.trans
      ((norm_add_le (P.tensorHom y) (P.tensorHom z)).trans
        (add_le_add (hc ⟨P, rfl⟩) (hd ⟨P, rfl⟩)))⟩

theorem CStarRepPair.norm_le_iSup {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (P : CStarRepPair A B) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom x‖ ≤ ⨆ Q : CStarRepPair A B, ‖Q.tensorHom x‖ :=
  le_ciSup (CStarRepPair.bddAbove_norm_tensorHom A B x) P

namespace CStarRepPair

variable {A B}

theorem norm_tensorHom_zero (P : CStarRepPair A B) : ‖P.tensorHom (0 : A ⊗[ℂ] B)‖ = 0 :=
  (congrArg norm (map_zero P.tensorHom)).trans ContinuousLinearMap.opNorm_zero

theorem norm_tensorHom_add_le (P : CStarRepPair A B) (x y : A ⊗[ℂ] B) :
    ‖P.tensorHom (x + y)‖ ≤ ‖P.tensorHom x‖ + ‖P.tensorHom y‖ :=
  (congrArg norm (map_add P.tensorHom x y)).le.trans (norm_add_le (P.tensorHom x) (P.tensorHom y))

theorem norm_tensorHom_mul_le (P : CStarRepPair A B) (x y : A ⊗[ℂ] B) :
    ‖P.tensorHom (x * y)‖ ≤ ‖P.tensorHom x‖ * ‖P.tensorHom y‖ :=
  (congrArg norm (map_mul P.tensorHom x y)).le.trans (norm_mul_le (P.tensorHom x) (P.tensorHom y))

theorem norm_tensorHom_neg (P : CStarRepPair A B) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom (-x)‖ = ‖P.tensorHom x‖ :=
  (congrArg norm (map_neg P.tensorHom x)).trans (norm_neg (P.tensorHom x))

theorem norm_tensorHom_smul (P : CStarRepPair A B) (c : ℂ) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom (c • x)‖ = ‖c‖ * ‖P.tensorHom x‖ := by
  refine (congrArg norm (map_smul P.tensorHom c x)).trans ?_
  refine le_antisymm (ContinuousLinearMap.opNorm_smul_le c (P.tensorHom x)) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul]; exact norm_nonneg ((0 : ℂ) • P.tensorHom x)
  · have h := ContinuousLinearMap.opNorm_smul_le c⁻¹ (c • P.tensorHom x)
    rw [inv_smul_smul₀ hc, norm_inv, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr hc),
      mul_comm] at h
    exact h

theorem iSup_norm_tensorHom_nonneg (x : A ⊗[ℂ] B) :
    0 ≤ ⨆ P : CStarRepPair A B, ‖P.tensorHom x‖ :=
  Real.iSup_nonneg fun P => norm_nonneg (P.tensorHom x)

theorem iSup_norm_tensorHom_star_mul_self (x : A ⊗[ℂ] B) :
    ⨆ P : CStarRepPair A B, ‖P.tensorHom (star x * x)‖ =
      (⨆ P : CStarRepPair A B, ‖P.tensorHom x‖) ^ 2 := by
  refine le_antisymm (ciSup_le fun P => (P.norm_tensorHom_star_mul_self x).le.trans
    (pow_le_pow_left₀ (norm_nonneg (P.tensorHom x)) (P.norm_le_iSup x) 2)) ?_
  refine (pow_le_pow_left₀ (iSup_norm_tensorHom_nonneg x) (ciSup_le fun P => ?_) 2).trans
    (Real.sq_sqrt (iSup_norm_tensorHom_nonneg (star x * x))).le
  rw [← Real.sqrt_sq (norm_nonneg (P.tensorHom x)), ← P.norm_tensorHom_star_mul_self x]
  exact Real.sqrt_le_sqrt (P.norm_le_iSup (star x * x))

end CStarRepPair

/-- The spatial C*-seminorm on the algebraic tensor product of two C*-algebras: the supremum of
the norms of `(π ⊗ ρ) x` over all pairs of representations on Hilbert spaces.

See more: standard textbooks -/
def CStarSeminorm.spatial : CStarSeminorm (A ⊗[ℂ] B) where
  toFun x := ⨆ P : CStarRepPair A B, ‖P.tensorHom x‖
  map_zero' := (iSup_congr fun P : CStarRepPair A B => P.norm_tensorHom_zero).trans ciSup_const
  add_le' x y := ciSup_le fun P => (P.norm_tensorHom_add_le x y).trans
    (add_le_add (P.norm_le_iSup x) (P.norm_le_iSup y))
  neg' x := iSup_congr fun P => P.norm_tensorHom_neg x
  smul' c x := (iSup_congr fun P : CStarRepPair A B => P.norm_tensorHom_smul c x).trans
    (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  map_mul_le' x y := ciSup_le fun P => (P.norm_tensorHom_mul_le x y).trans
    (mul_le_mul (P.norm_le_iSup x) (P.norm_le_iSup y) (norm_nonneg (P.tensorHom y))
      (CStarRepPair.iSup_norm_tensorHom_nonneg x))
  map_star_mul_self' x := CStarRepPair.iSup_norm_tensorHom_star_mul_self x

/-- The minimal (spatial) C*-tensor product of two unital C*-algebras: the completion of their
algebraic tensor product for the spatial seminorm.

See more: bdv-ergodic-coactions-with p.5
Convention: representations are taken on Hilbert spaces in the universe of the algebras, which suffices to compute the spatial norm. -/
def CStarMinTensor : Type u := (CStarSeminorm.spatial A B).Completion
  deriving CStarAlgebra

namespace CStarMinTensor

/-- The `*`-homomorphism from the algebraic tensor product, with dense range. -/
def ofAlgTensor : A ⊗[ℂ] B →⋆ₐ[ℂ] CStarMinTensor A B := (CStarSeminorm.spatial A B).toCompletion

variable {A B}

/-- The elementary tensor `a ⊗ b`. -/
def tmul (a : A) (b : B) : CStarMinTensor A B := ofAlgTensor A B (a ⊗ₜ b)

theorem tmul_mul_tmul (a a' : A) (b b' : B) :
    tmul a b * tmul a' b' = tmul (a * a') (b * b') := by
  simp only [tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem star_tmul (a : A) (b : B) : star (tmul a b) = tmul (star a) (star b) := by
  simp only [tmul, ← map_star, TensorProduct.star_tmul]

theorem neg_tmul (a : A) (b : B) : tmul (-a) b = -tmul a b := by
  simp only [tmul, TensorProduct.neg_tmul, map_neg]

theorem tmul_neg (a : A) (b : B) : tmul a (-b) = -tmul a b := by
  simp only [tmul, TensorProduct.tmul_neg, map_neg]

theorem smul_tmul (c : ℂ) (a : A) (b : B) : tmul (c • a) b = c • tmul a b := by
  simp only [tmul, ← map_smul, TensorProduct.smul_tmul']

theorem tmul_smul (c : ℂ) (a : A) (b : B) : tmul a (c • b) = c • tmul a b := by
  simp only [tmul, ← map_smul, TensorProduct.tmul_smul]

theorem tmul_one_one : tmul (1 : A) (1 : B) = 1 :=
  (congrArg (ofAlgTensor A B) Algebra.TensorProduct.one_def.symm).trans (map_one _)

theorem norm_ofAlgTensor (x : A ⊗[ℂ] B) : ‖ofAlgTensor A B x‖ = CStarSeminorm.spatial A B x :=
  (CStarSeminorm.spatial A B).norm_toCompletion x

theorem denseRange_ofAlgTensor : DenseRange (ofAlgTensor A B) :=
  (CStarSeminorm.spatial A B).denseRange_toCompletion

theorem norm_tensorHom_le (P : CStarRepPair A B) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom x‖ ≤ ‖ofAlgTensor A B x‖ :=
  (P.norm_le_iSup x).trans_eq (norm_ofAlgTensor x).symm

theorem norm_tmul_le (a : A) (b : B) : ‖tmul a b‖ ≤ ‖a‖ * ‖b‖ :=
  (norm_ofAlgTensor _).le.trans (ciSup_le fun P => P.norm_tensorHom_tmul_le a b)

variable (A B)

/-- The `*`-homomorphism `a ↦ a ⊗ 1`. -/
def inl : A →⋆ₐ[ℂ] CStarMinTensor A B where
  __ := (ofAlgTensor A B).toAlgHom.comp Algebra.TensorProduct.includeLeft
  map_star' a := by
    change tmul (star a) (1 : B) = star (tmul a 1)
    rw [star_tmul, star_one]

/-- The `*`-homomorphism `b ↦ 1 ⊗ b`. -/
def inr : B →⋆ₐ[ℂ] CStarMinTensor A B where
  __ := (ofAlgTensor A B).toAlgHom.comp Algebra.TensorProduct.includeRight
  map_star' b := by
    change tmul (1 : A) (star b) = star (tmul 1 b)
    rw [star_tmul, star_one]

theorem inl_apply (a : A) : inl A B a = tmul a 1 := rfl

theorem inr_apply (b : B) : inr A B b = tmul 1 b := rfl

theorem inl_mul_inr (a : A) (b : B) : inl A B a * inr A B b = tmul a b := by
  rw [inl_apply, inr_apply, tmul_mul_tmul, mul_one, one_mul]

theorem commute_inl_inr (a : A) (b : B) : Commute (inl A B a) (inr A B b) := by
  rw [commute_iff_eq, inl_mul_inr, inl_apply, inr_apply, tmul_mul_tmul, mul_one, one_mul]

end CStarMinTensor
