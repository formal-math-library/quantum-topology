import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.Lemmas.ComplementaryLemmas.DirectImage.Generation

/-!
# The direct image along the identity

If the two exchanges of left and right modules on `A` are conjugate by a unit, as those of two
volume forms are, then the direct image along the identity of `A` is isomorphic to the identity
(`nonempty_directImage_id_iso`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace ComplementaryLemmas.DirectImage

section balanced

variable {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T]

/-- The class of `t ⊗ m` in the tensor product of a bimodule and a module. -/
def balancedMk {M : ModuleCat.{u} D} (t : T) (m : M) :
    (ModuleCat.balancedTensor (D := D) (E := E) T).obj M :=
  Submodule.Quotient.mk (p := ModuleCat.balancedRel (D := D) (E := E) T M) (t ⊗ₜ[ℤ] m)

variable {M : ModuleCat.{u} D}

theorem balancedMk_smul (d : D) (t : T) (m : M) :
    balancedMk (E := E) t (d • m) = balancedMk (op d • t) m :=
  ((Submodule.Quotient.eq (ModuleCat.balancedRel (D := D) (E := E) T M)).2
    (Submodule.subset_span ⟨(d, t, m), rfl⟩)).symm

theorem balancedMk_add (t : T) (m n : M) :
    balancedMk (E := E) t (m + n) = balancedMk t m + balancedMk t n := by
  unfold balancedMk
  rw [tmul_add]
  rfl

theorem balancedMk_zero (t : T) : balancedMk (E := E) t (0 : M) = 0 := by
  unfold balancedMk
  rw [tmul_zero]
  rfl

theorem zero_balancedMk (m : M) : balancedMk (E := E) (0 : T) m = 0 := by
  unfold balancedMk
  rw [zero_tmul]
  rfl

theorem add_balancedMk (t s : T) (m : M) :
    balancedMk (E := E) (t + s) m = balancedMk t m + balancedMk s m := by
  unfold balancedMk
  rw [add_tmul]
  rfl

theorem smul_balancedMk (e : E) (t : T) (m : M) :
    e • balancedMk (E := E) t m = balancedMk (e • t) m := rfl

/-- The classes `t ⊗ m` generate. -/
theorem balanced_induction {motive : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M → Prop}
    (x : (ModuleCat.balancedTensor (D := D) (E := E) T).obj M) (zero : motive 0)
    (mk : ∀ t m, motive (balancedMk t m)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction x using TensorProduct.induction_on with
  | zero => exact zero
  | tmul t m => exact mk t m
  | add x y hx hy => exact add _ _ hx hy

/-- A balanced map out of the tensor product. -/
def balancedLift {N : Type u} [AddCommGroup N] [Module E N] (f : T →+ M →+ N)
    (hf : ∀ (e : E) t m, f (e • t) m = e • f t m)
    (hd : ∀ (d : D) t m, f (op d • t) m = f t (d • m)) :
    (ModuleCat.balancedTensor (D := D) (E := E) T).obj M →ₗ[E] N :=
  Submodule.liftQ (ModuleCat.balancedRel (D := D) (E := E) T M)
    (AlgebraTensorModule.lift
      { toFun := fun t => (f t).toIntLinearMap
        map_add' := fun t s => by rw [map_add]; rfl
        map_smul' := fun e t => LinearMap.ext fun m => hf e t m })
    (Submodule.span_le.2 (by
      rintro _ ⟨⟨d, t, m⟩, rfl⟩
      refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
      exact hd d t m))

theorem balancedLift_mk {N : Type u} [AddCommGroup N] [Module E N] (f : T →+ M →+ N) (hf) (hd)
    (t : T) (m : M) : balancedLift (E := E) f hf hd (balancedMk t m) = f t m := rfl

end balanced

section identity

variable {E : Type u} [Ring E] {T : Type u} [AddCommGroup T] [Module E T] [Module Eᵐᵒᵖ T]

/-- The tensor product with a bimodule isomorphic to the ring is isomorphic to the identity. -/
def balancedTensorIso (ι : T ≃+ E) (hι : ∀ (Q : E) (t : T), ι (Q • t) = Q * ι t)
    (hι' : ∀ (R : E) (t : T), ι (op R • t) = ι t * R) :
    ModuleCat.balancedTensor (D := E) (E := E) T ≅ 𝟭 (ModuleCat.{u} E) :=
  NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso <| LinearEquiv.ofLinearMap
      (balancedLift (M := M) (N := M)
        (AddMonoidHom.mk' (fun t => DistribSMul.toAddMonoidHom M (ι t))
          fun t s => AddMonoidHom.ext fun m => by
            change ι (t + s) • m = ι t • m + ι s • m
            rw [map_add, add_smul])
        (fun e t m => by
          change ι (e • t) • m = e • ι t • m
          rw [hι, mul_smul])
        fun d t m => by
          change ι (op d • t) • m = ι t • d • m
          rw [hι', mul_smul])
      { toFun := fun m => balancedMk (ι.symm 1) m
        map_add' := fun m n => balancedMk_add _ m n
        map_smul' := fun e m => by
          have h1 : op e • ι.symm 1 = e • ι.symm 1 := ι.injective (by
            rw [hι, hι', AddEquiv.apply_symm_apply, one_mul, mul_one])
          exact (balancedMk_smul e _ m).trans (congrArg (balancedMk · m) h1) }
      (LinearMap.ext fun m => by
        change ι (ι.symm 1) • m = m
        rw [AddEquiv.apply_symm_apply, one_smul])
      (LinearMap.ext fun x => by
        induction x using balanced_induction with
        | zero => exact map_zero _
        | mk t m =>
          change balancedMk (ι.symm 1) (ι t • m) = balancedMk t m
          rw [balancedMk_smul]
          congr 1
          refine ι.injective ?_
          rw [hι', AddEquiv.apply_symm_apply, one_mul]
        | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)))
    fun {M N} g => by
      ext x
      induction x using balanced_induction with
      | zero => rw [map_zero, map_zero]
      | mk t m => exact (g.hom.map_smul (ι t) m).symm
      | add x y hx hy => rw [map_add, hx, hy, map_add]

end identity

section sideChange

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

theorem funOp_mul (a b : A) : funOp k (a * b) = funOp k a * funOp k b :=
  Subtype.ext (map_mul (Algebra.lmul k A) a b)

theorem funOp_one : funOp k (1 : A) = 1 := Subtype.ext (map_one (Algebra.lmul k A))

/-- If the two exchanges of left and right modules on `A` are conjugate by a unit, the direct image
along the identity is isomorphic to the identity. -/
theorem nonempty_directImage_id_iso (s t : Algebra.SideChange k A) (u : Aˣ)
    (hu : ∀ P, funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A)) :
    Nonempty (Algebra.directImage s t (AlgHom.id k A) ≅
      𝟭 (ModuleCat.{u} (Algebra.diffOp k A))) := by
  have h1 : funOp k ((u⁻¹ : Aˣ) : A) * funOp k (u : A) = 1 := by
    rw [← funOp_mul, Units.inv_mul, funOp_one]
  have h2 : funOp k (u : A) * funOp k ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← funOp_mul, Units.mul_inv, funOp_one]
  let ι : Algebra.TransferLeft s t (AlgHom.id k A) ≃+ Algebra.diffOp k A :=
    { toFun := fun P => funOp k ((u⁻¹ : Aˣ) : A) * s.adjoint (op ⟨P.1, P.2⟩)
      invFun := fun Q => (s.adjoint.symm (funOp k (u : A) * Q)).unop
      left_inv := fun P => by
        change (s.adjoint.symm (funOp k (u : A) *
          (funOp k ((u⁻¹ : Aˣ) : A) * s.adjoint (op ⟨P.1, P.2⟩)))).unop = P
        rw [← mul_assoc, h2, one_mul, AlgEquiv.symm_apply_apply]
        rfl
      right_inv := fun Q => by
        change funOp k ((u⁻¹ : Aˣ) : A) *
          s.adjoint (op (s.adjoint.symm (funOp k (u : A) * Q)).unop) = Q
        rw [op_unop, AlgEquiv.apply_symm_apply, ← mul_assoc, h1, one_mul]
      map_add' := fun P Q => by
        rw [← mul_add, ← map_add]
        rfl }
  refine ⟨balancedTensorIso ι (fun Q P => ?_) fun R P => ?_⟩
  · change funOp k ((u⁻¹ : Aˣ) : A) *
      s.adjoint (op ((⟨P.1, P.2⟩ : Algebra.diffOp k A) * (t.adjoint.symm Q).unop)) =
        Q * (funOp k ((u⁻¹ : Aˣ) : A) * s.adjoint (op ⟨P.1, P.2⟩))
    have h3 := hu (t.adjoint.symm Q).unop
    rw [op_unop, AlgEquiv.apply_symm_apply] at h3
    have h4 : funOp k ((u⁻¹ : Aˣ) : A) * s.adjoint (t.adjoint.symm Q) =
        Q * funOp k ((u⁻¹ : Aˣ) : A) := by
      rw [← mul_one (s.adjoint _), ← h2, ← mul_assoc (s.adjoint _), ← h3, ← mul_assoc,
        ← mul_assoc, h1, one_mul]
    rw [op_mul, map_mul, op_unop, ← mul_assoc, h4, mul_assoc]
  · change funOp k ((u⁻¹ : Aˣ) : A) *
      s.adjoint (op (s.adjoint (op R) * (⟨P.1, P.2⟩ : Algebra.diffOp k A))) =
        funOp k ((u⁻¹ : Aˣ) : A) * s.adjoint (op ⟨P.1, P.2⟩) * R
    rw [op_mul, map_mul, s.adjoint_adjoint, mul_assoc]

end sideChange

end ComplementaryLemmas.DirectImage
