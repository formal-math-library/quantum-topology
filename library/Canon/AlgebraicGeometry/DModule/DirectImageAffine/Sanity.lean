import Canon.AlgebraicGeometry.DModule.DirectImageAffine
import Canon.Lemmas.ComplementaryLemmas.DirectImage.FormalAdjoint

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

attribute [local instance 2000] AddCommGroup.toIntModule

namespace ModuleCat

variable {E : Type u} [Ring E] {T : Type u} [AddCommGroup T] [Module E T] [Module Eᵐᵒᵖ T]
  [SMulCommClass E Eᵐᵒᵖ T]

/-- The class of `t ⊗ m` in `T ⊗_E M` (auxiliary). -/
private abbrev mkAux {M : ModuleCat.{u} E} (t : T) (m : M) :
    (balancedTensor (D := E) (E := E) T).obj M :=
  Submodule.Quotient.mk (p := balancedRel (D := E) (E := E) T M) (t ⊗ₜ[ℤ] m)

omit [SMulCommClass E Eᵐᵒᵖ T] in
/-- In `T ⊗_E M`, `t·R ⊗ m = t ⊗ R·m` (auxiliary). -/
private theorem mkAux_balanced (M : ModuleCat.{u} E) (R : E) (t : T) (m : M) :
    (mkAux (op R • t) m : (balancedTensor (D := E) (E := E) T).obj M) = mkAux t (R • m) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨R, t, m⟩, rfl⟩)

variable (one : T) (ι : T →+ E) (hι : ∀ (Q : E) (t : T), ι (Q • t) = Q * ι t)
  (hιop : ∀ (R : E) (t : T), ι (op R • t) = ι t * R) (hone : ι one = 1)
  (hsurj : ∀ t : T, op (ι t) • one = t)

/-- `T ⊗_E M ≅ M`, `t ⊗ m ↦ ι(t) m`, inverse `m ↦ one ⊗ m`, for `T` the bimodule `E` through
`ι` (auxiliary). -/
private def isoOfUnitAux (M : ModuleCat.{u} E) :
    (balancedTensor (D := E) (E := E) T).obj M ≅ M :=
  let G : T ⊗[ℤ] M →ₗ[E] M := AlgebraTensorModule.lift
    { toFun := fun t =>
        { toFun := fun m => ι t • m
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun z m => by rw [RingHom.id_apply]; exact (smul_comm z _ m).symm }
      map_add' := fun t t' => LinearMap.ext fun m => by
        show ι (t + t') • m = ι t • m + ι t' • m
        rw [map_add, add_smul]
      map_smul' := fun Q t => LinearMap.ext fun m => by
        show ι (Q • t) • m = Q • ι t • m
        rw [hι, mul_smul] }
  have hG : balancedRel (D := E) (E := E) T M ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨d, t, m⟩, rfl⟩
    change G ((op d • t) ⊗ₜ[ℤ] m - t ⊗ₜ[ℤ] (d • m)) = 0
    rw [map_sub]
    change ι (op d • t) • m - ι t • (d • m) = 0
    rw [hιop, mul_smul, sub_self]
  have hcomm (Q : E) : op Q • one = Q • one := by
    have h := hsurj (Q • one)
    rwa [hι, hone, mul_one] at h
  let K : M →ₗ[E] (balancedTensor (D := E) (E := E) T).obj M :=
    { toFun := fun m => mkAux one m
      map_add' := fun m n => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [tmul_add, Submodule.Quotient.mk_add]
        exact rfl
      map_smul' := fun Q m => by
        rw [RingHom.id_apply]
        change mkAux one (Q • m) = Q • mkAux one m
        rw [← mkAux_balanced, hcomm]
        rfl }
  (LinearEquiv.ofLinearMap ((balancedRel (D := E) (E := E) T M).liftQ G hG) K
    (LinearMap.ext fun m => by
      change ι one • m = m
      rw [hone, one_smul])
    (Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun t m => by
      change mkAux one (ι t • m) = mkAux t m
      rw [← mkAux_balanced, hsurj]))).toModuleIso

/-- `T ⊗_E - ≅ 𝟭`, naturally, for `T` the bimodule `E` through `ι` (auxiliary). -/
private def natIsoOfUnitAux : balancedTensor (D := E) (E := E) T ≅ 𝟭 _ :=
  NatIso.ofComponents (isoOfUnitAux one ι hι hιop hone hsurj) fun {M N} g => by
    ext1
    refine Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun t m => ?_)
    change ι t • g.hom m = g.hom (ι t • m)
    exact (g.hom.map_smul _ _).symm

end ModuleCat

namespace ModuleCat

variable {E E' : Type u} [Ring E] [Ring E'] (T : Type u) [AddCommGroup T] [Module E' T]
  [Module Eᵐᵒᵖ T] [SMulCommClass E' Eᵐᵒᵖ T]

/-- `T ⊗_E E ≅ T` for an `(E', E)`-bimodule `T`, `t ⊗ R ↦ t·R`, inverse `t ↦ t ⊗ 1`
(auxiliary). -/
private def balancedTensorSelfIsoAux :
    (balancedTensor (D := E) (E := E') T).obj (ModuleCat.of E E) ≅ ModuleCat.of E' T :=
  let G : T ⊗[ℤ] E →ₗ[E'] T := AlgebraTensorModule.lift
    { toFun := fun t =>
        { toFun := fun R => op R • t
          map_add' := fun R R' => by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun z R => by
            rw [RingHom.id_apply, MulOpposite.op_smul, smul_assoc] }
      map_add' := fun t t' => LinearMap.ext fun R => smul_add _ _ _
      map_smul' := fun Q t => LinearMap.ext fun R => (smul_comm Q (op R) t).symm }
  have hG : balancedRel (D := E) (E := E') T (ModuleCat.of E E) ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨d, t, R⟩, rfl⟩
    change G ((op d • t) ⊗ₜ[ℤ] R - t ⊗ₜ[ℤ] (d • R)) = 0
    rw [map_sub]
    change op R • op d • t - op (d • R) • t = 0
    rw [smul_eq_mul, op_mul, mul_smul, sub_self]
  let K : T →ₗ[E'] (balancedTensor (D := E) (E := E') T).obj (ModuleCat.of E E) :=
    { toFun := fun t => Submodule.Quotient.mk (t ⊗ₜ[ℤ] (1 : E))
      map_add' := fun t t' => by
        rw [add_tmul, Submodule.Quotient.mk_add]
        exact rfl
      map_smul' := fun Q t => rfl }
  (LinearEquiv.ofLinearMap
    ((balancedRel (D := E) (E := E') T (ModuleCat.of E E)).liftQ G hG) K
    (LinearMap.ext fun t => by
      change op (1 : E) • t = t
      rw [op_one, one_smul])
    (Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun t R => by
      change (Submodule.Quotient.mk ((op R • t) ⊗ₜ[ℤ] (1 : E)) :
          T ⊗[ℤ] E ⧸ balancedRel (D := E) (E := E') T E) = Submodule.Quotient.mk (t ⊗ₜ[ℤ] R)
      rw [show t ⊗ₜ[ℤ] R = t ⊗ₜ[ℤ] (R • (1 : E)) by rw [smul_eq_mul, mul_one]]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨⟨R, t, 1⟩, rfl⟩)))).toModuleIso

end ModuleCat

namespace Algebra

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- For smooth affine varieties: for `φ = id_X`, `φ₊ N = N ⊗_{D_X} D_{X→X} ≅ N`
naturally on right `D_X`-modules (`n ⊗ P ↦ n·P`, inverse `n ↦ n ⊗ 1`).
Catalogue: rt-con-direct-image-functor-d-modules-smooth-affine-varieties. -/
theorem rightDirectImage_id_iso :
    Nonempty (rightDirectImage (AlgHom.id k A) ≅ 𝟭 (ModuleCat.{u} (diffOp k A)ᵐᵒᵖ)) :=
  ⟨ModuleCat.natIsoOfUnitAux
    (⟨(1 : diffOp k A).1, (1 : diffOp k A).2⟩ : diffOpAlong (AlgHom.id k A))
    { toFun := fun P => op (⟨P.1, P.2⟩ : diffOp k A), map_zero' := rfl,
      map_add' := fun _ _ => rfl }
    (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ => Subtype.ext (LinearMap.ext fun _ => rfl))⟩

/-- Degenerate case `X = Spec 0` (`A` subsingleton): `φ₊` sends every right `D_X`-module to zero.
Catalogue: rt-con-direct-image-functor-d-modules-smooth-affine-varieties. -/
theorem rightDirectImage_isZero_of_subsingleton {B : Type u} [CommRing B] [Algebra k B]
    [Subsingleton A] (φ : B →ₐ[k] A) (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) :
    Limits.IsZero ((rightDirectImage φ).obj N) := by
  have : Subsingleton (diffOp k A)ᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
  have : Subsingleton N := Module.subsingleton (diffOp k A)ᵐᵒᵖ N
  exact Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton N)

/-- An element of `D_{X←X}` as an operator on `X` (auxiliary). -/
private def toDiffOpAux {s : SideChange k A} (P : TransferLeft s s (AlgHom.id k A)) :
    diffOp k A :=
  ⟨(show diffOpAlong (AlgHom.id k A) from P).1, (show diffOpAlong (AlgHom.id k A) from P).2⟩

/-- `toDiffOpAux` is injective (auxiliary). -/
private theorem toDiffOpAux_injective {s : SideChange k A} :
    Function.Injective (toDiffOpAux (s := s)) := fun P Q h => by
  apply Subtype.ext
  exact congrArg Subtype.val h

/-- `P ↦ P^t`, `D_{X←X} → D_X` (auxiliary). -/
private def transposeAux (s : SideChange k A) : TransferLeft s s (AlgHom.id k A) →+ diffOp k A where
  toFun P := s.adjoint (op (toDiffOpAux P))
  map_zero' := by
    show s.adjoint (op 0) = 0
    rw [MulOpposite.op_zero, map_zero]
  map_add' P Q := by
    show s.adjoint (op (toDiffOpAux P + toDiffOpAux Q)) = _
    rw [MulOpposite.op_add, map_add]

/-- `id_+ ≅ 𝟭` on left `D_X`-modules, through `P ↦ P^t` (auxiliary). -/
private def directImageIdIso (s : SideChange k A) : directImage s s (AlgHom.id k A) ≅ 𝟭 _ :=
  ModuleCat.natIsoOfUnitAux
    ((⟨(1 : diffOp k A).1, (1 : diffOp k A).2⟩ : diffOpAlong (AlgHom.id k A)) :
      TransferLeft s s (AlgHom.id k A))
    (transposeAux s)
    (fun Q t => by
      show s.adjoint (op (toDiffOpAux t * (s.adjoint.symm Q).unop)) =
        Q * s.adjoint (op (toDiffOpAux t))
      rw [MulOpposite.op_mul, map_mul, MulOpposite.op_unop, AlgEquiv.apply_symm_apply])
    (fun R t => by
      show s.adjoint (op (s.adjoint (op R) * toDiffOpAux t)) = s.adjoint (op (toDiffOpAux t)) * R
      rw [MulOpposite.op_mul, map_mul, s.adjoint_adjoint])
    (by
      show s.adjoint (op 1) = 1
      rw [MulOpposite.op_one, map_one])
    (fun t => toDiffOpAux_injective (by
      show s.adjoint (op (s.adjoint (op (toDiffOpAux t)))) * 1 = toDiffOpAux t
      rw [s.adjoint_adjoint, mul_one]))

/-- For `φ = id` (up to equality) and one side change `s`, `P ↦ P^t` is a bimodule isomorphism
`D_{X←X} ≅ D_X`, with inverse `Q ↦ Q^t` (auxiliary). -/
private theorem transferLeft_bimoduleEquiv_of_eq_id (s : SideChange k A) (φ : A →ₐ[k] A)
    (hφ : φ = AlgHom.id k A) :
    ∃ e : TransferLeft s s φ ≃+ diffOp k A,
      (∀ (Q : diffOp k A) (P : TransferLeft s s φ), e (Q • P) = Q * e P) ∧
      (∀ (R : diffOp k A) (P : TransferLeft s s φ), e (op R • P) = e P * R) ∧
      ∀ P : TransferLeft s s φ, (s.adjoint (op (e P))).1 = (@_root_.id (diffOpAlong φ) P).1 := by
  subst hφ
  refine ⟨{ transposeAux s with
      invFun := fun Q => ((⟨(s.adjoint (op Q)).1, (s.adjoint (op Q)).2⟩ :
        diffOpAlong (AlgHom.id k A)) : TransferLeft s s (AlgHom.id k A))
      left_inv := fun P => toDiffOpAux_injective (s.adjoint_adjoint (toDiffOpAux P))
      right_inv := fun Q => s.adjoint_adjoint Q }, fun Q t => ?_, fun R t => ?_, fun P => ?_⟩
  · show s.adjoint (op (toDiffOpAux t * (s.adjoint.symm Q).unop)) =
      Q * s.adjoint (op (toDiffOpAux t))
    rw [MulOpposite.op_mul, map_mul, MulOpposite.op_unop, AlgEquiv.apply_symm_apply]
  · show s.adjoint (op (s.adjoint (op R) * toDiffOpAux t)) = s.adjoint (op (toDiffOpAux t)) * R
    rw [MulOpposite.op_mul, map_mul, s.adjoint_adjoint]
  · show (s.adjoint (op (s.adjoint (op (toDiffOpAux P))))).1 = (toDiffOpAux P).1
    rw [s.adjoint_adjoint]

end Algebra

namespace MvPolynomial

variable {k σ τ : Type u} [CommRing k]

/-- In `D_{Y←X}`, the right action of `∂_i ∈ D_X` is `P · ∂_i = -∂_i ∘ P`: the transpose of the
left action on `D_{X→Y}`, with the sign of the principal antiautomorphism.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem transferBimoduleLeft_op_pderiv_smul (tX : PrincipalAntiautomorphism k σ)
    (tY : PrincipalAntiautomorphism k τ) (F : τ → MvPolynomial σ k) (i : σ)
    (P : transferBimoduleLeft tX tY F) :
    @id (Algebra.diffOpAlong (aeval F)) (op (pderiv (R := k) i).toDiffOp • P) =
      -((pderiv (R := k) i).toDiffOp • @id (Algebra.diffOpAlong (aeval F)) P) := by
  change tX.adjoint (op (pderiv (R := k) i).toDiffOp) • @id (Algebra.diffOpAlong (aeval F)) P = _
  rw [tX.adjoint_pderiv]
  exact neg_smul ((pderiv (R := k) i).toDiffOp) (@id (Algebra.diffOpAlong (aeval F)) P)

/-- For the identity polynomial map `F = (x_i)`, `F_+` is the identity functor,
naturally (`P ⊗ m ↦ P^t m`).
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem dModuleDirectImage_X_iso (t : PrincipalAntiautomorphism k σ) :
    Nonempty (dModuleDirectImage t t (X : σ → MvPolynomial σ k) ≅ 𝟭 _) := by
  show Nonempty (Algebra.directImage t.toSideChange t.toSideChange
    (aeval (X : σ → MvPolynomial σ k)) ≅ 𝟭 _)
  rw [aeval_X_left]
  exact ⟨Algebra.directImageIdIso _⟩

/-- `F_+(D_X) ≅ D_{Y←X}` as left `D_Y`-modules (`P ⊗ R ↦ P · R = R^t ∘ P`, inverse
`P ↦ P ⊗ 1`): the value of `F_+` at the free module of rank one is the transfer bimodule.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem dModuleDirectImage_obj_diffOp_iso (tX : PrincipalAntiautomorphism k σ)
    (tY : PrincipalAntiautomorphism k τ) (F : τ → MvPolynomial σ k) :
    Nonempty ((dModuleDirectImage tX tY F).obj
        (ModuleCat.of (Algebra.diffOp k (MvPolynomial σ k)) (Algebra.diffOp k (MvPolynomial σ k))) ≅
      ModuleCat.of (Algebra.diffOp k (MvPolynomial τ k)) (transferBimoduleLeft tX tY F)) :=
  ⟨ModuleCat.balancedTensorSelfIsoAux _⟩

/-- The principal antiautomorphism sends the Euler operator `x_i ∂_i` to `-x_i ∂_i - 1`
(`(x_i ∂_i)^t = ∂_i^t x_i^t = -∂_i x_i`), for any operator `Xi` of multiplication by `x_i`.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem PrincipalAntiautomorphism.adjoint_X_mul_pderiv (t : PrincipalAntiautomorphism k σ)
    (i : σ) (Xi : Algebra.diffOp k (MvPolynomial σ k)) (hXi : ∀ p, Xi.1 p = X i * p) :
    t.adjoint (op (Xi * (pderiv (R := k) i).toDiffOp)) =
      -(Xi * (pderiv (R := k) i).toDiffOp) - 1 := by
  rw [op_mul, map_mul, t.adjoint_pderiv, t.adjoint_of_mul (X i) Xi hXi]
  refine Subtype.ext (LinearMap.ext fun p => ?_)
  change -(pderiv i) (Xi.1 p) = -(Xi.1 (pderiv i p)) - p
  rw [hXi, hXi, Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul]
  ring

/-- When `2 ≠ 0` in `k`, the principal antiautomorphism is not the identity on `∂_i`
(`∂_i^t = -∂_i ≠ ∂_i`, evaluated at `x_i`).
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem PrincipalAntiautomorphism.adjoint_pderiv_ne (t : PrincipalAntiautomorphism k σ)
    (h2 : (2 : k) ≠ 0) (i : σ) :
    t.adjoint (op (pderiv (R := k) i).toDiffOp) ≠ (pderiv (R := k) i).toDiffOp := by
  intro h
  rw [t.adjoint_pderiv] at h
  have h' := LinearMap.congr_fun (congrArg Subtype.val h) (X i)
  change -(pderiv i (X i)) = pderiv i (X i) at h'
  rw [pderiv_X_self, neg_eq_iff_add_eq_zero, one_add_one_eq_two, ← map_ofNat C 2] at h'
  exact h2 (C_eq_zero.1 h')

/-- In `D_{Y←X}`, the left action of `∂_j ∈ D_Y` is `∂_j · P = -(P ∘ ∂_j)`: the transpose of the
right action on `D_{X→Y}`, with the sign of the principal antiautomorphism of `D_Y`.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem transferBimoduleLeft_pderiv_smul (tX : PrincipalAntiautomorphism k σ)
    (tY : PrincipalAntiautomorphism k τ) (F : τ → MvPolynomial σ k) (j : τ)
    (P : transferBimoduleLeft tX tY F) :
    @id (Algebra.diffOpAlong (aeval F)) ((pderiv (R := k) j).toDiffOp • P) =
      -(op (pderiv (R := k) j).toDiffOp • @id (Algebra.diffOpAlong (aeval F)) P) := by
  have h : tY.adjoint.symm (pderiv (R := k) j).toDiffOp =
      op (-(pderiv (R := k) j).toDiffOp) := by
    rw [AlgEquiv.symm_apply_eq, MulOpposite.op_neg, map_neg tY.adjoint, tY.adjoint_pderiv]
    exact Subtype.ext (neg_neg _).symm
  change tY.adjoint.symm (pderiv (R := k) j).toDiffOp • @id (Algebra.diffOpAlong (aeval F)) P = _
  rw [h, MulOpposite.op_neg]
  exact Subtype.ext (LinearMap.ext fun x => map_neg (@id (Algebra.diffOpAlong (aeval F)) P).1 _)

/-- Degenerate case `k = 0`: `F_+` sends every left `D_X`-module to the zero module.
Catalogue: rt-def-direct-image-functor-f-d-modules-via-bimodule-d-y-x. -/
theorem dModuleDirectImage_isZero_of_subsingleton [Subsingleton k]
    (tX : PrincipalAntiautomorphism k σ) (tY : PrincipalAntiautomorphism k τ)
    (F : τ → MvPolynomial σ k) (M : ModuleCat.{u} (Algebra.diffOp k (MvPolynomial σ k))) :
    Limits.IsZero ((dModuleDirectImage tX tY F).obj M) := by
  have : Subsingleton ((dModuleDirectImage tX tY F).obj M) :=
    Module.subsingleton (Algebra.diffOp k (MvPolynomial τ k)) _
  exact ModuleCat.isZero_of_subsingleton _

end MvPolynomial

namespace ComplementaryLemmas.DirectImage

open MvPolynomial

/-- Affine space has a principal antiautomorphism, the formal adjoint for `dx_1 ∧ … ∧ dx_n`. -/
theorem nonempty_principalAntiautomorphism (k σ : Type u) [Field k] [CharZero k] [Finite σ] :
    Nonempty (PrincipalAntiautomorphism k σ) := by
  classical
  have := Fintype.ofFinite σ
  have hx (i j : σ) : pderiv i (X j : MvPolynomial σ k) = if i = j then 1 else 0 := by
    rw [pderiv_X, Pi.single_apply]
    simp only [eq_comm]
  have hdx (θ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (h : ∀ i, θ (X i) = 0) :
      θ = 0 := derivation_ext h
  have hd (i : σ) : coordTranspose hx hdx (op (derOp (pderiv i))) = -derOp (pderiv i) := by
    refine Subtype.ext ((coordTranspose_derEnd hx hdx (pderiv i)).trans ?_)
    have h : ∑ j, pderiv j (pderiv i (X j : MvPolynomial σ k)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hx]
        split_ifs <;> simp
    rw [h, map_zero, sub_zero]
    rfl
  exact ⟨{
    adjoint := coordTranspose hx hdx
    adjoint_of_mul := fun a P hP => by
      obtain rfl : P = funOp k a := Subtype.ext (LinearMap.ext hP)
      exact coordTranspose_lmul _ _ a
    adjoint_adjoint := coordTranspose_coordTranspose _ _
    isFormalAdjoint := isFormalAdjoint_of_coordinates hx hdx _ (coordTranspose_lmul _ _) hd
    adjoint_pderiv := hd }⟩

/-- The rational line has a principal antiautomorphism. -/
theorem ratLine_nonempty_principalAntiautomorphism : Nonempty (PrincipalAntiautomorphism ℚ Unit) :=
  nonempty_principalAntiautomorphism ℚ Unit

end ComplementaryLemmas.DirectImage
