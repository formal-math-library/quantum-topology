import Canon.AlgebraicGeometry.IndCoh.GroupDGScheme
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Polynomial.Ideal

universe u

open CategoryTheory MonoidalCategory TensorProduct WithConv

namespace AlgebraicGeometry

open ShiftedSymmetricAlgebra

/-- `Sym_R(M[-n]) → Λ_R(M)` for `n` odd. -/
private noncomputable def toExterior {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℤ} (hn : Odd n) : ShiftedSymmetricAlgebra R M n →ₐ[R] ExteriorAlgebra R M :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (ExteriorAlgebra.ι R), by
    rintro _ _ (⟨m, m'⟩ | ⟨m, -⟩)
    · rw [map_zsmul, map_mul, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
        Int.negOnePow_odd _ hn, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m m')
    · simp⟩

namespace PointSelfIntersection

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {v : A →ₐ[k] k}

/-- The coordinates of `G_{pt/V}` sit in odd degree `-1`: they square to zero. -/
theorem coord_mul_self (m : (RingHom.ker v).Cotangent) : coord k A v m * coord k A v m = 0 := by
  change RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m) *
    RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m) = 0
  rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.sq (R := k) (n := -1) m ⟨-1, by norm_num⟩), map_zero]

/-- `pt ×_{𝔸¹} pt` (at `0`) is not the classical fibre product `pt`: the coordinate `[X]`
of `G_{pt/𝔸¹}` is non-zero. -/
theorem coord_X_ne_zero :
    coord k (Polynomial k) (Polynomial.aeval 0)
      ((RingHom.ker (Polynomial.aeval (R := k) (0 : k))).toCotangent
        ⟨Polynomial.X, by simp [RingHom.mem_ker]⟩) ≠ 0 := by
  intro h
  have h1 := congrArg (toExterior (R := k) (n := -1) ⟨-1, by norm_num⟩) h
  rw [map_zero] at h1
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k _)) = 0 at h1
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply,
    ExteriorAlgebra.ι_eq_zero_iff, Ideal.toCotangent_eq_zero] at h1
  have hker : RingHom.ker (Polynomial.aeval (R := k) (0 : k)) = Ideal.span {Polynomial.X} := by
    have := Polynomial.ker_evalRingHom (R := k) 0
    simp only [map_zero, sub_zero] at this
    rw [← this]
    ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, Polynomial.coe_aeval_eq_eval,
      Polynomial.coe_evalRingHom]
  have h2 : (Polynomial.X : Polynomial k) ∈ RingHom.ker (Polynomial.aeval (R := k) (0 : k)) ^ 2 :=
    h1
  rw [hker, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  simpa using h2 1 (by norm_num)

/-- The unit object `(Δ_pt)_*(k)` is supported at the unit: the coordinates act on it by zero. -/
theorem coord_smul_unitObject (m : (RingHom.ker v).Cotangent) (x : unitObject k A v) :
    coord k A v m • x = 0 := by
  have h : diagonal k A v (coord k A v m) = 0 := by
    change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m)) = 0
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply, LinearMap.zero_apply]
  change diagonal k A v (coord k A v m) • (show k from x) = (0 : k)
  rw [h, zero_smul]

/-- Counit law of the group law: `(e, 1)^* ∘ mult^* = 1` (`(0, φ) ↦ φ` after `φ ↦ (φ, φ)`). -/
theorem map_snd_comp_mul :
    (ShiftedSymmetricAlgebra.map (-1) (LinearMap.snd k _ _)).comp (mul k A v) = AlgHom.id k _ := by
  refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun m => ?_))
  change ShiftedSymmetricAlgebra.map (-1) (LinearMap.snd k _ _)
    (mul k A v (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m))) =
      RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m)
  simp [mul, ShiftedSymmetricAlgebra.map, ShiftedSymmetricAlgebra.ι]

/-- When `𝔪_v = 0` (e.g. `V = pt`) every function on `G_{pt/V}` is a constant. -/
private theorem eq_algebraMap_diagonal (hv : ∀ a ∈ RingHom.ker v, a = 0)
    (p : PointSelfIntersection k A v) : p = algebraMap k _ (diagonal k A v p) := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k
    (ShiftedSymmetricAlgebra.Rel k (RingHom.ker v).Cotangent (-1)) p
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]
  | ι x =>
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ x
    obtain rfl : y = 0 := Subtype.ext (hv y y.2)
    rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ← ha, ← hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]

/-- Degenerate case `V = pt`: `G_{pt/pt} = pt`, i.e. the diagonal `Δ_pt` is an isomorphism. -/
theorem diagonal_bijective_pt :
    Function.Bijective (diagonal k k (AlgHom.id k k)) := by
  have hv : ∀ a ∈ RingHom.ker (AlgHom.id k k), a = 0 := fun a ha => ha
  refine ⟨fun p q h => by rw [eq_algebraMap_diagonal hv p, eq_algebraMap_diagonal hv q, h],
    fun c => ⟨algebraMap k _ c, AlgHom.commutes _ c⟩⟩

end PointSelfIntersection

namespace AffineGroupScheme

variable {k : Type u} [Field k]

/-- A left-invariant derivation is determined by its value at the unit:
`D = (1 ⊗ (ε ∘ D)) ∘ Δ` (`T^IndCoh(G/pt)` is the dual of `T^*(G)`, not all vector fields). -/
theorem indCohTangent.apply_eq {H : Type u} [CommRing H] [Bialgebra k H] {D : Derivation k H H}
    (hD : D ∈ indCohTangent k H) (x : H) :
    D x = TensorProduct.rid k H
      ((Coalgebra.counit (R := k) (A := H) ∘ₗ (D : H →ₗ[k] H)).lTensor H (Coalgebra.comul x)) := by
  have hD' : ∀ y, Coalgebra.comul (R := k) (D y) =
      (D : H →ₗ[k] H).lTensor H (Coalgebra.comul y) := hD
  have h := congrArg
    (fun y => TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H y))
    (hD' x)
  simp only [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h
  rw [h, LinearMap.lTensor_comp_apply]

open LaurentPolynomial in
/-- The Euler operator `T d/dT` on `k[T, T⁻¹]`, `T^n ↦ n T^n`, as a linear map. -/
private noncomputable def eulerLin : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.lsum k (fun n : ℤ => (Finsupp.lsingle n) ∘ₗ ((n : k) • LinearMap.id)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

open LaurentPolynomial in
private theorem eulerLin_single (n : ℤ) (a : k) :
    eulerLin (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n ((n : k) * a) := by
  simp [eulerLin, -single_eq_C_mul_T]

open LaurentPolynomial in
private theorem eulerLin_T (n : ℤ) : eulerLin (T n : k[T;T⁻¹]) = (n : k) • T n := by
  change eulerLin (AddMonoidAlgebra.single n 1) = (n : k) • AddMonoidAlgebra.single n 1
  rw [eulerLin_single, AddMonoidAlgebra.smul_single']

open LaurentPolynomial in
/-- The Euler derivation `T d/dT` of `𝒪(𝔾_m) = k[T, T⁻¹]`. -/
private noncomputable def euler : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' eulerLin fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' =>
      simp only [add_mul, map_add, ha, ha', add_smul, smul_add]
      abel
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' =>
        simp only [mul_add, map_add, hb, hb', smul_add, add_smul]
        abel
      | single n s =>
        simp only [AddMonoidAlgebra.single_mul_single, eulerLin_single, smul_eq_mul]
        rw [add_comm n m, ← AddMonoidAlgebra.single_add]
        congr 1
        push_cast
        ring

open LaurentPolynomial in
/-- For `G = 𝔾_m` the Euler derivation `T d/dT` lies in `T^IndCoh(𝔾_m/pt)`. -/
theorem euler_mem_indCohTangent : (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹]) ∈
    indCohTangent k k[T;T⁻¹] := by
  have h : Coalgebra.comul ∘ₗ (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹]).toLinearMap =
      LinearMap.lTensor _ (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹]).toLinearMap ∘ₗ
        Coalgebra.comul := by
    refine AddMonoidAlgebra.lhom_ext' fun n => LinearMap.ext_ring ?_
    change Coalgebra.comul (eulerLin (T n : k[T;T⁻¹])) =
      LinearMap.lTensor _ (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹]).toLinearMap
        (Coalgebra.comul (T n))
    simp [euler, eulerLin_T, comul_T, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  exact fun x => LinearMap.congr_fun h x

open LaurentPolynomial in
/-- Non-instance: `T² d/dT = T • (T d/dT)` is a derivation of `𝒪(𝔾_m)` that is not left invariant,
so not in `T^IndCoh(𝔾_m/pt)` (not every vector field is). -/
theorem T_smul_euler_not_mem :
    (T 1 : k[T;T⁻¹]) • (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹]) ∉ indCohTangent k k[T;T⁻¹] := by
  intro h
  have e1 : ((T 1 : k[T;T⁻¹]) • (euler : Derivation k k[T;T⁻¹] k[T;T⁻¹])) (T 1 : k[T;T⁻¹]) =
      T 2 := by
    change (T 1 : k[T;T⁻¹]) • eulerLin (T 1 : k[T;T⁻¹]) = T 2
    rw [eulerLin_T, smul_eq_mul, Int.cast_one, one_smul, ← T_add]
    norm_num
  have h1 : Coalgebra.comul (R := k) _ = _ := h (T 1 : k[T;T⁻¹])
  simp only [comul_T, LinearMap.lTensor_tmul, Derivation.coeFn_coe, e1] at h1
  have h2 := congrArg (LinearMap.mul' k k[T;T⁻¹]) h1
  simp only [LinearMap.mul'_apply, ← T_add] at h2
  have h3 := congrArg (fun p : k[T;T⁻¹] => p.coeff 4) h2
  norm_num [T, -single_eq_C_mul_T, Finsupp.single_apply] at h3

/-- `𝔾_m` acts trivially on itself by conjugation, `T^n ↦ 1 ⊗ T^n`. -/
theorem conjCoaction_T (n : ℤ) :
    conjCoaction k (LaurentPolynomial k) (LaurentPolynomial.T n) = 1 ⊗ₜ LaurentPolynomial.T n := by
  simp only [conjCoaction, LinearMap.coe_comp, Function.comp_apply, LaurentPolynomial.comul_T,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LaurentPolynomial.antipode_T, LinearMap.id_apply]
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- For `Ǧ = 𝔾_m` (abelian) every structure `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ` has the trivial coaction on the
coordinates of `ǧ[-1]` (the adjoint representation of a torus is trivial). -/
theorem AdjointSelfIntersection.coact_coord_torus
    (S : AdjointSelfIntersection k (LaurentPolynomial k))
    (x : RingHom.ker (Bialgebra.counitAlgHom k (LaurentPolynomial k))) :
    S.coact (PointSelfIntersection.coord k _ _ ((RingHom.ker _).toCotangent x)) =
      1 ⊗ₜ PointSelfIntersection.coord k _ _ ((RingHom.ker _).toCotangent x) := by
  have hconj : ∀ f : LaurentPolynomial k, conjCoaction k _ f = 1 ⊗ₜ f := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, TensorProduct.tmul_add]
    | C_mul_T n a =>
      rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, conjCoaction_T, TensorProduct.tmul_smul]
  rw [S.coact_coord x (1 ⊗ₜ x) (by simp [hconj]), LinearMap.lTensor_tmul]
  rfl

/-- `conjCoaction` is the convolution conjugate `i₁ * i₂ * i₁⁻¹` of the inclusions
`i₁, i₂ : H → H ⊗ H` (`ρ(f)(g, h) = f(g h g⁻¹)`). -/
private theorem conjCoaction_eq_conv {H : Type u} [CommRing H] [HopfAlgebra k H] :
    conjCoaction k H =
      (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
        toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) *
        (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))⁻¹).ofConv.toLinearMap := by
  have key : ∀ t : (H ⊗[k] H) ⊗[k] H,
      ((LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H H H).toLinearMap) t =
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)))
        ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).comp
          (HopfAlgebra.antipodeAlgHom k H)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  ext f
  change
    ((LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H H H).toLinearMap)
      ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul f)) = _
  rw [key]
  simp only [AlgHom.convMul_def, WithConv.ofConv_toConv, AlgHom.toLinearMap_apply,
    AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
  congr 1
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_comp,
      Function.comp_apply, Bialgebra.comulAlgHom_apply]
    rfl

/-- Separation from the trivial coaction: if the conjugation coaction of `G = Spec H` is
`f ↦ 1 ⊗ f`, then `H` is cocommutative (`G` is commutative). With `i₁, i₂ : H → H ⊗ H` the
inclusions, `conjCoaction = i₁ * i₂ * i₁⁻¹` in the convolution group, so `i₁ * i₂ = i₂ * i₁`,
i.e. `Δf = τ(Δf)`, when it is `i₂`. -/
theorem comm_comul_of_conjCoaction_eq {H : Type u} [CommRing H] [HopfAlgebra k H]
    (h : ∀ f : H, conjCoaction k H f = 1 ⊗ₜ f) (f : H) :
    TensorProduct.comm k H H (Coalgebra.comul f) = Coalgebra.comul f := by
  set i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  set i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have hc : toConv i₁ * toConv i₂ * (toConv i₁)⁻¹ = toConv i₂ := by
    apply WithConv.ofConv_injective
    apply AlgHom.toLinearMap_injective
    rw [← conjCoaction_eq_conv]
    exact LinearMap.ext h
  have hcomm : toConv i₂ * toConv i₁ = toConv i₁ * toConv i₂ := by
    conv_lhs => rw [← hc]
    exact inv_mul_cancel_right (G := WithConv (H →ₐ[k] H ⊗[k] H)) _ _
  have h₁₂ : ∀ t : H ⊗[k] H, Algebra.TensorProduct.lift i₁ i₂ (fun _ _ => .all _ _) t = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      change (a ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] b) = a ⊗ₜ b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h₂₁ : ∀ t : H ⊗[k] H,
      Algebra.TensorProduct.lift i₂ i₁ (fun _ _ => .all _ _) t = TensorProduct.comm k H H t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, TensorProduct.comm_tmul]
      change ((1 : H) ⊗ₜ[k] a) * (b ⊗ₜ[k] (1 : H)) = b ⊗ₜ a
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have e := congrArg (fun g : WithConv (H →ₐ[k] H ⊗[k] H) => g.ofConv f) hcomm
  simp only [AlgHom.convMul_apply, h₁₂, h₂₁] at e
  exact e

/-- For an algebra map `x` out of `H`, `x ∘ S` is a two-sided convolution inverse. -/
private theorem conv_antipodeAlgHom {H B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing B]
    [Algebra k B] (x : H →ₐ[k] B) :
    toConv (x.comp (HopfAlgebra.antipodeAlgHom k H)) * toConv x = 1 ∧
      toConv x * toConv (x.comp (HopfAlgebra.antipodeAlgHom k H)) = 1 := by
  have h1 := LinearMap.algHom_comp_convMul_distrib x (toConv (HopfAlgebra.antipode k))
    (toConv LinearMap.id)
  have h2 := LinearMap.algHom_comp_convMul_distrib x (toConv LinearMap.id)
    (toConv (HopfAlgebra.antipode k))
  rw [LinearMap.antipode_mul_id] at h1
  rw [LinearMap.id_mul_antipode] at h2
  simp only [LinearMap.comp_id] at h1 h2
  have h0 : x.toLinearMap ∘ₗ (1 : WithConv (H →ₗ[k] H)).ofConv =
      (1 : WithConv (H →ₗ[k] B)).ofConv := by
    ext f
    simp [LinearMap.convOne_def]
  constructor <;>
  · apply WithConv.ofConv_injective
    apply AlgHom.toLinearMap_injective
    apply WithConv.toConv_injective
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne, WithConv.ofConv_toConv,
      WithConv.ofConv_toConv, AlgHom.comp_toLinearMap, HopfAlgebra.toLinearMap_antipodeAlgHom]
    first
    | rw [← WithConv.toConv_ofConv (toConv (x.toLinearMap ∘ₗ HopfAlgebra.antipode k) *
        toConv x.toLinearMap), ← h1, h0, WithConv.toConv_ofConv]
    | rw [← WithConv.toConv_ofConv (toConv x.toLinearMap *
        toConv (x.toLinearMap ∘ₗ HopfAlgebra.antipode k)), ← h2, h0, WithConv.toConv_ofConv]

/-- `a b c (ab)⁻¹ = a (b c b⁻¹) a⁻¹` in a monoid, from one-sided inverses. -/
private theorem mul_conj_eq {M : Type*} [Monoid M] (a b c a' b' ab' : M) (ha : a * a' = 1)
    (hb : b * b' = 1) (hab : ab' * (a * b) = 1) : a * b * c * ab' = a * (b * c * b') * a' := by
  calc a * b * c * ab' = a * b * c * (ab' * (a * (b * b') * a')) := by
        rw [hb, mul_one, ha, mul_one]
    _ = a * b * c * ((ab' * (a * b)) * b' * a') := by simp only [mul_assoc]
    _ = a * (b * c * b') * a' := by rw [hab, one_mul]; simp only [mul_assoc]

/-- The conjugation coaction is a left coaction, `(Δ ⊗ 1) ∘ ρ = (1 ⊗ ρ) ∘ ρ`, for every
commutative Hopf algebra `H` (the law `AdjointSelfIntersection.coact_coassoc` imposes; false
for `Σ S(f₍₁₎) f₍₃₎ ⊗ f₍₂₎` once `Ad(Ǧ)` is non-abelian). In the convolution group of algebra
maps `H → H ⊗ H ⊗ H` both sides are `j₁ j₂ j₃ (j₁ j₂)⁻¹`, `j₁, j₂, j₃` the inclusions. -/
theorem conjCoaction_coassoc {H : Type u} [CommRing H] [HopfAlgebra k H] :
    (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
        (Coalgebra.comul (R := k) (A := H)).rTensor H ∘ₗ conjCoaction k H =
      (conjCoaction k H).lTensor H ∘ₗ conjCoaction k H := by
  set i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  set i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  set j₁ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.includeLeft
  set j₂ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.includeRight.comp i₁
  set j₃ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.includeRight.comp i₂
  set ρ := (toConv i₁ * toConv i₂ * (toConv i₁)⁻¹).ofConv with hρ
  set φL : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H))
  set φR : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.map (AlgHom.id k H) ρ
  have hL : (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
      (Coalgebra.comul (R := k) (A := H)).rTensor H = φL.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hR : ρ.toLinearMap.lTensor H = φR.toLinearMap := TensorProduct.ext' fun _ _ => rfl
  have hL₁ : φL.comp i₁ = (toConv j₁ * toConv j₂).ofConv := by
    have key : ∀ t : H ⊗[k] H, Algebra.TensorProduct.assoc k k k H H H (t ⊗ₜ (1 : H)) =
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map j₁ j₂ t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [j₁, j₂, i₁, Algebra.TensorProduct.tmul_mul_tmul]
    ext f
    exact key (Coalgebra.comul f)
  have hL₂ : φL.comp i₂ = j₃ := by
    ext f
    simp [φL, i₂, j₃, Algebra.TensorProduct.one_def]
  have hR₁ : φR.comp i₁ = j₁ := by
    ext f
    simp [φR, i₁, j₁]
  have hR₂ : φR.comp i₂ = Algebra.TensorProduct.includeRight.comp ρ := by
    ext f
    simp [φR, i₂]
  have e : φL.comp ρ = φR.comp ρ := by
    have inv : ∀ {B : Type u} [CommRing B] [Algebra k B] (φ : H ⊗[k] H →ₐ[k] B)
        (x : H →ₐ[k] H ⊗[k] H),
        φ.comp (toConv x)⁻¹.ofConv = (φ.comp x).comp (HopfAlgebra.antipodeAlgHom k H) :=
      fun _ _ => rfl
    rw [hρ]
    simp only [AlgHom.comp_convMul_distrib, inv, hL₁, hL₂, hR₁, hR₂]
    rw [hρ]
    simp only [AlgHom.comp_convMul_distrib, inv]
    set S := HopfAlgebra.antipodeAlgHom k H
    change (toConv j₁ * toConv j₂ * toConv j₃ *
        toConv ((toConv j₁ * toConv j₂).ofConv.comp S)).ofConv =
      (toConv j₁ * (toConv j₂ * toConv j₃ * toConv (j₂.comp S)) * toConv (j₁.comp S)).ofConv
    congr 1
    exact mul_conj_eq (M := WithConv (H →ₐ[k] H ⊗[k] (H ⊗[k] H))) _ _ _ _ _ _
      (conv_antipodeAlgHom j₁).2 (conv_antipodeAlgHom j₂).2 (conv_antipodeAlgHom _).1
  rw [conjCoaction_eq_conv, ← hρ, hR, ← LinearMap.comp_assoc, hL, ← AlgHom.comp_toLinearMap,
    ← AlgHom.comp_toLinearMap, e]

/-- The trivial group `Spec k` has `𝔪_e = 0`. -/
private theorem eq_zero_of_mem_ker_counit (a : k)
    (ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom k k)) : a = 0 := by
  simpa using ha

/-- Trivial-group case `Ǧ = 1` (`H = k`): `ǧ[-1] = pt` and every coaction on it is trivial,
`p ↦ 1 ⊗ p`. -/
theorem AdjointSelfIntersection.coact_trivial (S : AdjointSelfIntersection k k)
    (p : PointSelfIntersection k k (Bialgebra.counitAlgHom k k)) : S.coact p = 1 ⊗ₜ p := by
  rw [PointSelfIntersection.eq_algebraMap_diagonal eq_zero_of_mem_ker_counit p, AlgHom.commutes,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- Trivial-group case `Ǧ = 1`: the structure `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ` exists (the trivial coaction
on `𝒪(ǧ[-1]) = k`). -/
theorem AdjointSelfIntersection.nonempty_trivial : Nonempty (AdjointSelfIntersection k k) := by
  refine ⟨{
    coact := Algebra.TensorProduct.includeRight
    coact_counit := LinearMap.ext fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply, LinearMap.rTensor_tmul, Bialgebra.counit_one,
        LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
    coact_coassoc := LinearMap.ext fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply, LinearMap.rTensor_tmul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul]
    coact_coord := fun x y hy => ?_ }⟩
  obtain rfl : x = 0 := Subtype.ext (eq_zero_of_mem_ker_counit (x : k) x.2)
  have hinj : Function.Injective
      (((RingHom.ker (Bialgebra.counitAlgHom k k)).subtype.restrictScalars k).lTensor k) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  obtain rfl : y = 0 := hinj (by rw [hy, ZeroMemClass.coe_zero, map_zero, map_zero])
  rw [map_zero, map_zero, map_zero, map_zero]

end AffineGroupScheme

end AlgebraicGeometry
