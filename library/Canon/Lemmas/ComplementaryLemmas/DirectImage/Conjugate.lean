import Canon.Lemmas.ComplementaryLemmas.DirectImage.Identity

/-!
# Conjugate exchanges of left and right modules

If the exchanges of left and right modules are replaced by conjugates by units, as when a volume
form is replaced by another one, then the direct image, its cohomology modules and the duality
functors stay the same up to isomorphism (`directImageConjugate`, `directImageCohomologyConjugate`,
`dualityCohomologyConjugate`).
-/

noncomputable section

open CategoryTheory MulOpposite

universe u

namespace ComplementaryLemmas.DirectImage

section balanced

variable {D E : Type u} [Ring D] [Ring E] {T T' : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [AddCommGroup T'] [Module E T'] [Module Dᵐᵒᵖ T']

/-- The map of tensor products induced by a map of bimodules. -/
def balancedMap (τ : T →+ T') (hτ : ∀ (Q : E) (t : T), τ (Q • t) = Q • τ t)
    (hτ' : ∀ (R : D) (t : T), τ (op R • t) = op R • τ t) :
    ModuleCat.balancedTensor (D := D) (E := E) T ⟶
      ModuleCat.balancedTensor (D := D) (E := E) T' where
  app M := ModuleCat.ofHom <| balancedLift (M := M)
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (balancedMk (E := E) (τ t)) (balancedMk_add (τ t)))
      fun t s => AddMonoidHom.ext fun m => by
        change balancedMk (τ (t + s)) m = balancedMk (τ t) m + balancedMk (τ s) m
        rw [map_add, add_balancedMk])
    (fun e t m => congrArg (balancedMk · m) (hτ e t)) fun d t m =>
      (congrArg (balancedMk · m) (hτ' d t)).trans (balancedMk_smul d (τ t) m).symm
  naturality {M N} g := by
    ext x
    induction x using balanced_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | mk t m => rfl
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- Isomorphic bimodules have isomorphic tensor products. -/
def balancedTensorCongr (τ : T ≃+ T') (hτ : ∀ (Q : E) (t : T), τ (Q • t) = Q • τ t)
    (hτ' : ∀ (R : D) (t : T), τ (op R • t) = op R • τ t) :
    ModuleCat.balancedTensor (D := D) (E := E) T ≅
      ModuleCat.balancedTensor (D := D) (E := E) T' where
  hom := balancedMap τ.toAddMonoidHom hτ hτ'
  inv := balancedMap τ.symm.toAddMonoidHom
    (fun Q t => τ.injective (by
      change τ (τ.symm (Q • t)) = τ (Q • τ.symm t)
      rw [hτ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]))
    fun R t => τ.injective (by
      change τ (τ.symm (op R • t)) = τ (op R • τ.symm t)
      rw [hτ', AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  hom_inv_id := by
    ext M x
    induction x using balanced_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | mk t m => exact congrArg (balancedMk · m) (τ.symm_apply_apply t)
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  inv_hom_id := by
    ext M x
    induction x using balanced_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | mk t m => exact congrArg (balancedMk · m) (τ.apply_symm_apply t)
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

end balanced

/-- Isomorphic functors have isomorphic left derived functors. -/
def leftDerivedCongr {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
    [HasProjectiveResolutions C] {F G : C ⥤ C'} [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) :
    F.leftDerived n ≅ G.leftDerived n where
  hom := NatTrans.leftDerived e.hom n
  inv := NatTrans.leftDerived e.inv n
  hom_inv_id := by rw [← NatTrans.leftDerived_comp, e.hom_inv_id, NatTrans.leftDerived_id]
  inv_hom_id := by rw [← NatTrans.leftDerived_comp, e.inv_hom_id, NatTrans.leftDerived_id]

section restrictScalars

variable {R S : Type u} [Ring R] [Ring S] {f g : R →+* S}

/-- An element which intertwines two ring homomorphisms acts from the module restricted along the
first one to the module restricted along the second one. -/
def intertwiner (c : S) (h : ∀ r, g r * c = c * f r) (M : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars.{u} f).obj M →ₗ[R] (ModuleCat.restrictScalars.{u} g).obj M where
  toFun m := c • (show M from m)
  map_add' m n := smul_add c (show M from m) (show M from n)
  map_smul' r m := by
    change c • f r • (show M from m) = g r • c • (show M from m)
    rw [smul_smul, smul_smul, h]

/-- Restriction of scalars along two ring homomorphisms which are conjugate by a unit. -/
def restrictScalarsConjugate (c : Sˣ) (h : ∀ r, g r * c = c * f r) :
    ModuleCat.restrictScalars.{u} f ≅ ModuleCat.restrictScalars.{u} g where
  hom :=
    { app := fun M => ModuleCat.ofHom (X := (ModuleCat.restrictScalars f).obj M)
        (Y := (ModuleCat.restrictScalars g).obj M) (intertwiner (c : S) h M)
      naturality := fun M N φ => by
        ext m
        exact (φ.hom.map_smul (c : S) (show M from m)).symm }
  inv :=
    { app := fun M => ModuleCat.ofHom (X := (ModuleCat.restrictScalars g).obj M)
        (Y := (ModuleCat.restrictScalars f).obj M) (intertwiner ((c⁻¹ : Sˣ) : S) (fun r => by
          rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, Units.mul_inv_cancel_right]) M)
      naturality := fun M N φ => by
        ext m
        exact (φ.hom.map_smul ((c⁻¹ : Sˣ) : S) (show M from m)).symm }
  hom_inv_id := by
    ext M m
    exact inv_smul_smul c (show M from m)
  inv_hom_id := by
    ext M m
    exact smul_inv_smul c (show M from m)

end restrictScalars

section sideChange

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Multiplication by a unit, as an invertible differential operator. -/
def funUnit (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A] (u : Aˣ) :
    (Algebra.diffOp k A)ˣ where
  val := funOp k u
  inv := funOp k ((u⁻¹ : Aˣ) : A)
  val_inv := Subtype.ext <| LinearMap.ext fun a => u.mul_inv_cancel_left a
  inv_val := Subtype.ext <| LinearMap.ext fun a => u.inv_mul_cancel_left a

/-- If `s` and `t` are conjugate by `u`, so are their inverses. -/
theorem unop_symm_mul_funOp {s t : Algebra.SideChange k A} {u : Aˣ}
    (hu : ∀ P, funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A))
    (Q : Algebra.diffOp k A) :
    (s.adjoint.symm Q).unop * funOp k (u : A) = funOp k (u : A) * (t.adjoint.symm Q).unop := by
  have h1 : s.adjoint (op (funOp k (u : A))) = funOp k (u : A) :=
    s.adjoint_of_mul u _ fun _ => rfl
  refine op_injective (s.adjoint.injective ?_)
  rw [op_mul, op_mul, map_mul, map_mul, h1, ← hu, op_unop, op_unop, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

variable {s t : Algebra.SideChange k A} {s' t' : Algebra.SideChange k B}

/-- The operator `u⁻¹ ∘ T ∘ w` for an operator `T` along `f`. -/
def conjugateOp (s t : Algebra.SideChange k A) (s' t' : Algebra.SideChange k B) (u : Aˣ) (w : Bˣ)
    (f : B →ₐ[k] A) : Algebra.TransferLeft s s' f ≃+ Algebra.TransferLeft t t' f where
  toFun T := (funUnit k u⁻¹).1 • op (funUnit k w).1 • (show Algebra.diffOpAlong f from T)
  invFun T := (funUnit k u).1 • op (funUnit k w⁻¹).1 • (show Algebra.diffOpAlong f from T)
  left_inv T := Subtype.ext <| LinearMap.ext fun b => by
    change (u : A) * ((u⁻¹ : Aˣ) * T.1 (w * ((w⁻¹ : Bˣ) * b))) = T.1 b
    rw [Units.mul_inv_cancel_left, Units.mul_inv_cancel_left]
  right_inv T := Subtype.ext <| LinearMap.ext fun b => by
    change ((u⁻¹ : Aˣ) : A) * (u * T.1 ((w⁻¹ : Bˣ) * (w * b))) = T.1 b
    rw [Units.inv_mul_cancel_left, Units.inv_mul_cancel_left]
  map_add' T T' := Subtype.ext <| LinearMap.ext fun b => mul_add _ (T.1 (w * b)) (T'.1 (w * b))

/-- The direct images with respect to conjugate exchanges of left and right modules are
isomorphic. -/
def directImageConjugate {u : Aˣ} {w : Bˣ}
    (hu : ∀ P, funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A))
    (hw : ∀ P, funOp k (w : B) * t'.adjoint (op P) = s'.adjoint (op P) * funOp k (w : B))
    (f : B →ₐ[k] A) : Algebra.directImage s s' f ≅ Algebra.directImage t t' f :=
  balancedTensorCongr (conjugateOp s t s' t' u w f)
    (fun Q T => Subtype.ext <| LinearMap.ext fun b => by
      change ((u⁻¹ : Aˣ) : A) * T.1 (((s'.adjoint.symm Q).unop * funOp k (w : B)).1 b) =
        ((u⁻¹ : Aˣ) : A) * T.1 ((funOp k (w : B) * (t'.adjoint.symm Q).unop).1 b)
      rw [unop_symm_mul_funOp hw])
    fun R T => Subtype.ext <| LinearMap.ext fun b => by
      have h1 := congrArg (fun P => P.1 (((u⁻¹ : Aˣ) : A) * T.1 (w * b))) (hu R)
      change (u : A) * (t.adjoint (op R)).1 (((u⁻¹ : Aˣ) : A) * T.1 (w * b)) =
        (s.adjoint (op R)).1 (u * (((u⁻¹ : Aˣ) : A) * T.1 (w * b))) at h1
      rw [Units.mul_inv_cancel_left] at h1
      change ((u⁻¹ : Aˣ) : A) * (s.adjoint (op R)).1 (T.1 (w * b)) =
        (t.adjoint (op R)).1 (((u⁻¹ : Aˣ) : A) * T.1 (w * b))
      rw [← h1, Units.inv_mul_cancel_left]

/-- The cohomology modules of the direct images with respect to conjugate exchanges of left and
right modules are isomorphic. -/
def directImageCohomologyConjugate {u : Aˣ} {w : Bˣ}
    (hu : ∀ P, funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A))
    (hw : ∀ P, funOp k (w : B) * t'.adjoint (op P) = s'.adjoint (op P) * funOp k (w : B))
    (f : B →ₐ[k] A) (i : ℕ) :
    Algebra.directImageCohomology s s' f i ≅ Algebra.directImageCohomology t t' f i :=
  leftDerivedCongr (directImageConjugate hu hw f) i

/-- The duality functors with respect to conjugate exchanges of left and right modules are
isomorphic. -/
def dualityCohomologyConjugate {u : Aˣ}
    (hu : ∀ P, funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A)) (j : ℕ) :
    Algebra.dualityCohomology s j ≅ Algebra.dualityCohomology t j :=
  Functor.isoWhiskerLeft _ <| restrictScalarsConjugate
    (Units.map ((ModuleCat.endRingEquiv (ModuleCat.of (Algebra.diffOp k A)
      (Algebra.diffOp k A))).symm.toRingHom.comp
        (RingEquiv.moduleEndSelf (Algebra.diffOp k A)).toRingHom).toMonoidHom
      (Units.opEquiv.symm (op (funUnit k u))))
    fun Q => by
      have h1 : t.adjoint.symm Q * op (funOp k (u : A)) = op (funOp k (u : A)) * s.adjoint.symm Q :=
        unop_injective (unop_symm_mul_funOp hu Q).symm
      have h2 := congrArg ((ModuleCat.endRingEquiv (ModuleCat.of (Algebra.diffOp k A)
        (Algebra.diffOp k A))).symm.toRingHom.comp
          (RingEquiv.moduleEndSelf (Algebra.diffOp k A)).toRingHom) h1
      rw [map_mul, map_mul] at h2
      exact h2

end sideChange

end ComplementaryLemmas.DirectImage
