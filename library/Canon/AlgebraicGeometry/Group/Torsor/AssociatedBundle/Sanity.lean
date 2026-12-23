import Canon.AlgebraicGeometry.Group.Torsor.AssociatedBundle
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry.PrincipalBundle

namespace AlgebraicGeometry.PrincipalBundle.Sanity

/-- `7` is prime, so `𝔽₇ = ZMod 7` is a field. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Translation `f ↦ f (· - g)` of functions on `ℤ/3`. -/
def shift (g : Multiplicative (ZMod 3)) : (ZMod 3 → ZMod 7) ≃ₐ[ZMod 7] (ZMod 3 → ZMod 7) where
  toFun f x := f (x - Multiplicative.toAdd g)
  invFun f x := f (x + Multiplicative.toAdd g)
  left_inv f := by funext x; simp only [add_sub_cancel_right]
  right_inv f := by funext x; simp only [sub_add_cancel]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The action of `ℤ/3` on `O(ℤ/3) = 𝔽₇^{ℤ/3}` by translation. -/
def σ3 : Multiplicative (ZMod 3) →* ((ZMod 3 → ZMod 7) ≃ₐ[ZMod 7] (ZMod 3 → ZMod 7)) where
  toFun := shift
  map_one' := by
    ext f x
    simp only [shift, toAdd_one, sub_zero, add_zero, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
      AlgEquiv.one_apply]
  map_mul' g h := by
    ext f x
    show f _ = f _
    congr 1
    rw [toAdd_mul]
    abel

/-- The character `g ↦ 2^g` of `ℤ/3` on `𝔽₇`. -/
def χ : Representation (ZMod 7) (Multiplicative (ZMod 3)) (ZMod 7) where
  toFun g := (2 ^ (Multiplicative.toAdd g).val : ZMod 7) • LinearMap.id
  map_one' := by
    ext
    simp only [toAdd_one, ZMod.val_zero, pow_zero, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' g h := by
    ext
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply, smul_eq_mul,
      mul_one, toAdd_mul]
    revert g h
    decide

/-- The function `x ↦ 2^x` on `ℤ/3`. -/
def f2 : ZMod 3 → ZMod 7 := fun x => 2 ^ x.val

/-- The function `x ↦ 4^x` on `ℤ/3`. -/
def f4 : ZMod 3 → ZMod 7 := fun x => 4 ^ x.val

/-- `x ↦ 2^x` is an equivariant map `ℤ/3 → χ`: `f (x - g) = 2^{-g} f (x)`. -/
theorem f2_mem_associatedModule : (f2 ⊗ₜ[ZMod 7] (1 : ZMod 7)) ∈ associatedModule σ3 χ := by
  rw [mem_associatedModule]
  intro g
  rw [AlgebraTensorModule.map_tmul]
  have h1 : χ g 1 = (2 ^ (Multiplicative.toAdd g).val : ZMod 7) • (1 : ZMod 7) := rfl
  rw [h1, ← TensorProduct.smul_tmul]
  congr 1
  funext x
  show (2 ^ (Multiplicative.toAdd g).val : ZMod 7) * f2 (x - Multiplicative.toAdd g) = f2 x
  unfold f2
  revert g x
  decide

/-- `x ↦ 4^x` is equivariant for the inverse character only, so it is not a section. -/
theorem f4_not_mem_associatedModule : (f4 ⊗ₜ[ZMod 7] (1 : ZMod 7)) ∉ associatedModule σ3 χ := by
  intro h
  rw [mem_associatedModule] at h
  have h' := h (Multiplicative.ofAdd 1)
  rw [AlgebraTensorModule.map_tmul] at h'
  have h1 : χ (Multiplicative.ofAdd 1) 1 =
      (2 ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val : ZMod 7) •
        (1 : ZMod 7) := rfl
  rw [h1, ← TensorProduct.smul_tmul] at h'
  have h2 := congrArg (fun z => TensorProduct.rid (ZMod 7) (ZMod 3 → ZMod 7) z 0) h'
  simp only [TensorProduct.rid_tmul, one_smul] at h2
  exact absurd h2 (by decide)

/-- The trivial action of `ℤ/3` on `O(pt) = 𝔽₇`. -/
def σ0 : Multiplicative (ZMod 3) →* ((ZMod 7) ≃ₐ[ZMod 7] (ZMod 7)) := 1

/-- Over a point with trivial action, `P ×^G χ = (χ)^G = 0` for the nontrivial character `χ`. -/
theorem associatedFunctor_obj_subsingleton :
    Subsingleton ((associatedFunctor (ZMod 7) σ0).obj (FDRep.of χ)) := by
  have key : ∀ z : (associatedFunctor (ZMod 7) σ0).obj (FDRep.of χ), z = 0 := by
    rintro ⟨x, hx⟩
    have h2 := (mem_associatedModule _ _ _).1 hx (Multiplicative.ofAdd 1)
    have hmap : ∀ y : ZMod 7 ⊗[ZMod 7] (FDRep.of χ),
        AlgebraTensorModule.map (σ0 (Multiplicative.ofAdd 1)).toLinearMap
          ((FDRep.of χ).ρ (Multiplicative.ofAdd 1)) y = y + y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [FGModuleCat.of_carrier, FDRep.of_ρ', map_zero, add_zero]
      | tmul b v =>
        rw [AlgebraTensorModule.map_tmul]
        show b ⊗ₜ ((2 : ZMod 7) • v) = _
        rw [two_smul, TensorProduct.tmul_add]
      | add y y' hy hy' => rw [map_add, hy, hy']; abel
    have h3 : x + x = x := (hmap x).symm.trans h2
    exact Subtype.ext (add_eq_right.1 h3)
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- The associated bundle of the trivial torsor and `χ` is nonzero: it contains `2^x ⊗ 1`. -/
theorem associatedFunctor_obj_nontrivial :
    Nontrivial ((associatedFunctor (ZMod 7) σ3).obj (FDRep.of χ)) := by
  refine ⟨⟨⟨f2 ⊗ₜ[ZMod 7] (1 : ZMod 7), f2_mem_associatedModule⟩, 0, fun h => ?_⟩⟩
  have h' : (f2 ⊗ₜ[ZMod 7] (1 : ZMod 7) : (ZMod 3 → ZMod 7) ⊗[ZMod 7] ZMod 7) = 0 :=
    congrArg Subtype.val h
  have h2 := congrArg (fun z => TensorProduct.rid (ZMod 7) (ZMod 3 → ZMod 7) z 0) h'
  simp only [TensorProduct.rid_tmul, one_smul, map_zero] at h2
  exact absurd h2 (by decide)

/-- On morphisms `f ↦ 1 ⊗ f`: the endomorphism `3` of `χ` sends the section `2^x ⊗ 1` to
`2^x ⊗ 3`. -/
theorem associatedFunctor_map_smul :
    Subtype.val (p := (· ∈ associatedModule σ3 χ))
      (((associatedFunctor (ZMod 7) σ3).map ((3 : ZMod 7) • 𝟙 (FDRep.of χ))).hom
        ⟨f2 ⊗ₜ[ZMod 7] (1 : ZMod 7), f2_mem_associatedModule⟩) = f2 ⊗ₜ[ZMod 7] (3 : ZMod 7) := by
  change f2 ⊗ₜ[ZMod 7] ((3 : ZMod 7) • (1 : ZMod 7)) = _
  rw [smul_eq_mul, mul_one]

/-- The section `2^x ⊗ 1` of `P ×^G χ` for the trivial `ℤ/3`-torsor. -/
def s2 : (associatedFunctor (ZMod 7) σ3).obj (FDRep.of χ) :=
  ⟨f2 ⊗ₜ[ZMod 7] (1 : ZMod 7), f2_mem_associatedModule⟩

/-- The tensor structure multiplies sections: `μ ((2^x ⊗ 1) ⊗ (2^x ⊗ 1)) = 2^x 2^x ⊗ (1 ⊗ 1)`,
a nonzero section of `P ×^G χ²` (its value at `x = 0` is `1`). -/
theorem associatedFunctor_μ_s2 :
    ((Functor.LaxMonoidal.μ (associatedFunctor (ZMod 7) σ3) (FDRep.of χ) (FDRep.of χ)).hom
        (s2 ⊗ₜ s2)).1 = (f2 * f2) ⊗ₜ[ZMod 7] ((1 : ZMod 7) ⊗ₜ[ZMod 7] (1 : ZMod 7)) ∧
      (Functor.LaxMonoidal.μ (associatedFunctor (ZMod 7) σ3) (FDRep.of χ) (FDRep.of χ)).hom
        (s2 ⊗ₜ s2) ≠ 0 := by
  have h : ((Functor.LaxMonoidal.μ (associatedFunctor (ZMod 7) σ3) (FDRep.of χ)
      (FDRep.of χ)).hom (s2 ⊗ₜ s2)).1 =
        (f2 * f2) ⊗ₜ[ZMod 7] ((1 : ZMod 7) ⊗ₜ[ZMod 7] (1 : ZMod 7)) :=
    baseChangeMul_tmul f2 f2 (1 : ZMod 7) (1 : ZMod 7)
  refine ⟨h, fun h0 => ?_⟩
  have h1 := (congrArg Subtype.val h0).symm.trans h
  have h2 := congrArg (fun z => TensorProduct.rid (ZMod 7) (ZMod 3 → ZMod 7)
    (TensorProduct.map LinearMap.id (TensorProduct.lid (ZMod 7) (ZMod 7)).toLinearMap z) 0) h1
  simp only [TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul] at h2
  exact absurd h2.symm (by decide)

/-- Over the field `𝔽₇` every `P ×^G V` of the trivial `ℤ/3`-torsor is a vector bundle (a
finite-dimensional `𝔽₇`-vector space, hence finitely generated and projective). -/
theorem isVectorBundle_σ3 (V : FDRep (ZMod 7) (Multiplicative (ZMod 3))) :
    isVectorBundle (ZMod 7) ((associatedFunctor (ZMod 7) σ3).obj V) :=
  ⟨inferInstanceAs (Module.Finite (ZMod 7) (associatedModule σ3 V.ρ)),
    inferInstanceAs (Module.Projective (ZMod 7) (associatedModule σ3 V.ρ))⟩

/-- The fibre at the point of `Spec 𝔽₇` of the bundle associated to the trivial torsor is
nonzero (it is `χ` itself). -/
theorem fiberFunctor_obj_nontrivial :
    Nontrivial ((fiberFunctor σ3 isVectorBundle_σ3 (AlgHom.id (ZMod 7) (ZMod 7))).obj
      (FDRep.of χ)) := by
  have : Nontrivial
      ((𝟭 (ModuleCat (ZMod 7))).obj ((associatedFunctor (ZMod 7) σ3).obj (FDRep.of χ))) :=
    associatedFunctor_obj_nontrivial
  exact ((ModuleCat.extendScalarsId (ZMod 7)).app
    ((associatedFunctor (ZMod 7) σ3).obj (FDRep.of χ))).toLinearEquiv.symm.injective.nontrivial

/-- `O(P) = 𝔽₇`, an algebra over `𝔽₇ × 𝔽₇` through the first point. -/
def B1 : Type := ZMod 7

/-- The ring structure of `B1`: that of `𝔽₇`. -/
instance : CommRing B1 := inferInstanceAs (CommRing (ZMod 7))

/-- `B1` is an `𝔽₇ × 𝔽₇`-algebra through the first projection (the first point). -/
instance : Algebra (ZMod 7 × ZMod 7) B1 :=
  (RingHom.fst (ZMod 7) (ZMod 7) : ZMod 7 × ZMod 7 →+* ZMod 7).toAlgebra

/-- `B1` is an `𝔽₇`-algebra as `𝔽₇` itself. -/
instance : Algebra (ZMod 7) B1 := inferInstanceAs (Algebra (ZMod 7) (ZMod 7))

/-- The two `𝔽₇`-structures on `B1`, directly and through `𝔽₇ × 𝔽₇`, agree. -/
instance : IsScalarTower (ZMod 7) (ZMod 7 × ZMod 7) B1 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `B1` is generated by `1` over `𝔽₇ × 𝔽₇`. -/
instance : Module.Finite (ZMod 7 × ZMod 7) B1 :=
  Module.Finite.of_surjective (Algebra.linearMap (ZMod 7 × ZMod 7) B1) fun b => ⟨(b, 0), rfl⟩

/-- The trivial action on `B1`. -/
def σ1 : Multiplicative (ZMod 3) →* (B1 ≃ₐ[ZMod 7 × ZMod 7] B1) := 1

/-- Over the semisimple ring `𝔽₇ × 𝔽₇` every `P ×^G V` for `P = Spec B1` is a vector bundle. -/
theorem isVectorBundle_σ1 (V : FDRep (ZMod 7) (Multiplicative (ZMod 3))) :
    isVectorBundle (ZMod 7 × ZMod 7) ((associatedFunctor (ZMod 7) σ1).obj V) :=
  haveI : Module.Finite (ZMod 7) B1 := inferInstanceAs (Module.Finite (ZMod 7) (ZMod 7))
  haveI : Module.Finite (ZMod 7 × ZMod 7) (B1 ⊗[ZMod 7] V) :=
    Module.Finite.of_restrictScalars_finite (ZMod 7) _ _
  haveI : _root_.IsNoetherian (ZMod 7 × ZMod 7) (B1 ⊗[ZMod 7] V) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  ⟨inferInstanceAs (Module.Finite (ZMod 7 × ZMod 7) (associatedModule σ1 V.ρ)),
    Module.projective_of_isSemisimpleRing _ _⟩

/-- The fibre of `P ×^G V` at the second point, over which `P` is empty, is zero (while its
global sections are not). -/
theorem fiberFunctor_obj_subsingleton :
    Subsingleton ((fiberFunctor σ1 isVectorBundle_σ1 (AlgHom.snd (ZMod 7) (ZMod 7) (ZMod 7))).obj
      (FDRep.of (1 : Representation (ZMod 7) (Multiplicative (ZMod 3)) (ZMod 7)))) := by
  have hB : ∀ x : B1 ⊗[ZMod 7] ZMod 7, ((0, 1) : ZMod 7 × ZMod 7) • x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | tmul b v =>
      rw [TensorProduct.smul_tmul']
      have hb : ((0, 1) : ZMod 7 × ZMod 7) • b = 0 := by
        rw [Algebra.smul_def]; exact zero_mul b
      rw [hb, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have key : ∀ z : (fiberFunctor σ1 isVectorBundle_σ1
      (AlgHom.snd (ZMod 7) (ZMod 7) (ZMod 7))).obj
      (FDRep.of (1 : Representation (ZMod 7) (Multiplicative (ZMod 3)) (ZMod 7))), z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul c m =>
      have hc : ((0, 1) : ZMod 7 × ZMod 7) • c = c := by
        rw [ModuleCat.restrictScalars.smul_def]; exact one_smul _ _
      have hm : ((0, 1) : ZMod 7 × ZMod 7) • m = 0 := Subtype.ext (hB m.1)
      rw [← hc, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]
      rfl
    | add z z' hz hz' => rw [hz, hz']; exact add_zero _
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- `O(F) = 𝔽₇⟦t⟧ × 𝔽₇⟦t⟧`, the trivial `ℤ/2`-torsor over the disc. -/
abbrev Bt : Type := PowerSeries (ZMod 7) × PowerSeries (ZMod 7)

/-- The swap of the two sheets. -/
def swapT : Bt ≃ₐ[PowerSeries (ZMod 7)] Bt where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The homomorphism `ℤˣ → M`, `-1 ↦ τ`, for an involution `τ`. -/
def involutionHom {M : Type*} [Monoid M] (τ : M) (hτ : τ * τ = 1) : ℤˣ →* M where
  toFun u := if u = 1 then 1 else τ
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [h, hτ, mul_one, mul_neg, neg_neg, one_mul, ↓reduceIte]

/-- The swap action of `ℤˣ = ℤ/2` on `O(F)`. -/
def σt : ℤˣ →* (Bt ≃ₐ[PowerSeries (ZMod 7)] Bt) :=
  involutionHom (M := Bt ≃ₐ[PowerSeries (ZMod 7)] Bt) swapT (AlgEquiv.ext fun _ => rfl)

/-- The sign representation of `ℤˣ` on `𝔽₇`. -/
def signRep : Representation (ZMod 7) ℤˣ (ZMod 7) where
  toFun u := ((u : ℤ) : ZMod 7) • LinearMap.id
  map_one' := by
    ext
    simp only [Units.val_one, Int.cast_one, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' u v := by
    ext
    simp only [Units.val_mul, Int.cast_mul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      smul_eq_mul, mul_one, Module.End.mul_apply]

/-- The generator `-1` of `ℤˣ` acts by the swap. -/
theorem σt_neg_one : σt (-1) = swapT := by
  show (if (-1 : ℤˣ) = 1 then 1 else swapT) = swapT
  exact if_neg (by decide)

/-- The ideal `t O(F)` of the fibre at `t = 0`. -/
abbrev I0 : Ideal Bt := Ideal.span {algebraMap (PowerSeries (ZMod 7)) Bt PowerSeries.X}

/-- Functions in `t O(F)` vanish at `t = 0` on the first sheet. -/
theorem constantCoeff_fst_of_mem {b : Bt} (hb : b ∈ I0) : PowerSeries.constantCoeff b.1 = 0 := by
  have hle : I0 ≤ RingHom.ker ((PowerSeries.constantCoeff (R := ZMod 7)).comp
      (RingHom.fst (PowerSeries (ZMod 7)) (PowerSeries (ZMod 7)))) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.2 PowerSeries.constantCoeff_X
  exact RingHom.mem_ker.1 (hle hb)

/-- The restricted bundle `P = F|_{t = 0}` carries the induced action: the swap. -/
theorem restrictZero_neg_one :
    restrictZero σt (-1) (Ideal.Quotient.mk I0 ((1, 0) : Bt)) =
      Ideal.Quotient.mk I0 ((0, 1) : Bt) := by
  show Ideal.Quotient.mk _ (σt (-1) (1, 0)) = _
  rw [σt_neg_one]
  rfl

/-- The induced action on `F_0` is not trivial: the swap moves `[(1, 0)]`. -/
theorem restrictZero_neg_one_ne :
    restrictZero σt (-1) (Ideal.Quotient.mk I0 ((1, 0) : Bt)) ≠
      Ideal.Quotient.mk I0 ((1, 0) : Bt) := by
  rw [restrictZero_neg_one, Ne, Ideal.Quotient.eq]
  intro h
  have h1 := constantCoeff_fst_of_mem h
  change PowerSeries.constantCoeff (0 - 1 : PowerSeries (ZMod 7)) = 0 at h1
  rw [map_sub, map_zero, map_one] at h1
  exact absurd h1 (by decide)

/-- The section `[(1, -1)] ⊗ 1` of `P ×_{ℤ/2} sign` on the base. -/
theorem restrictZeroAssociated_mem :
    (Ideal.Quotient.mk I0 ((1, -1) : Bt) ⊗ₜ[ZMod 7] (1 : ZMod 7)) ∈
      restrictZeroAssociated σt signRep := by
  rw [restrictZeroAssociated, mem_associatedModule]
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [map_one, AlgEquiv.one_toLinearMap, AlgebraTensorModule.map_one,
      Module.End.one_apply]
  · rw [AlgebraTensorModule.map_tmul]
    have h1 : signRep (-1) 1 = -1 := by
      simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one,
        Int.reduceNeg, Int.cast_neg, Int.cast_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        smul_eq_mul, mul_one]
    have h2 : (restrictZero σt (-1)).toLinearMap
        (Ideal.Quotient.mk I0 ((1, -1) : Bt)) =
        -Ideal.Quotient.mk I0 ((1, -1) : Bt) := by
      show Ideal.Quotient.mk _ (σt (-1) (1, -1)) = _
      rw [σt_neg_one, ← map_neg]
      exact congrArg _ (Prod.ext rfl (neg_neg 1).symm)
    rw [h1, h2, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- `[(1, 1)] ⊗ 1` is not a section of `P ×_{ℤ/2} sign`: it is swap-invariant, not
anti-invariant. -/
theorem restrictZeroAssociated_not_mem :
    (Ideal.Quotient.mk I0 ((1, 1) : Bt) ⊗ₜ[ZMod 7] (1 : ZMod 7)) ∉
      restrictZeroAssociated σt signRep := by
  intro h
  have h' := (mem_associatedModule _ _ _).1 h (-1)
  rw [AlgebraTensorModule.map_tmul] at h'
  have h1 : signRep (-1) 1 = -1 := by
    simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one,
      Int.reduceNeg, Int.cast_neg, Int.cast_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      smul_eq_mul, mul_one]
  have h2 : (restrictZero σt (-1)).toLinearMap (Ideal.Quotient.mk I0 ((1, 1) : Bt)) =
      Ideal.Quotient.mk I0 ((1, 1) : Bt) := by
    show Ideal.Quotient.mk _ (σt (-1) (1, 1)) = _
    rw [σt_neg_one]
    rfl
  rw [h1, h2, TensorProduct.tmul_neg, neg_eq_iff_add_eq_zero, ← TensorProduct.tmul_add] at h'
  have h3 := congrArg (TensorProduct.rid (ZMod 7) _) h'
  rw [TensorProduct.rid_tmul, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 7), ← map_smul,
    Ideal.Quotient.mkₐ_eq_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h3
  have h4 := constantCoeff_fst_of_mem h3
  change PowerSeries.constantCoeff ((1 + 1 : ZMod 7) • (1 : PowerSeries (ZMod 7))) = 0 at h4
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_one, mul_one] at h4
  exact absurd h4 (by decide)

/-- The transferred module `V_Z` for the sign representation is nonzero. -/
theorem transferAssociated_nontrivial :
    Nontrivial (transferAssociated (RingEquiv.refl (ZMod 7)) σt signRep) := by
  refine ⟨⟨⟨_, restrictZeroAssociated_mem⟩, 0, fun h => ?_⟩⟩
  have h' : (Ideal.Quotient.mk I0 ((1, -1) : Bt) ⊗ₜ[ZMod 7]
      (1 : ZMod 7)) = 0 := congrArg Subtype.val h
  have h2 := congrArg (TensorProduct.rid (ZMod 7) _) h'
  rw [TensorProduct.rid_tmul, one_smul, map_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
  have h3 := constantCoeff_fst_of_mem h2
  change PowerSeries.constantCoeff (1 : PowerSeries (ZMod 7)) = 0 at h3
  rw [map_one] at h3
  exact absurd h3 (by decide)

/-- `P_{G,Z}` carries the induced action: over `Z = 𝔽₇` (through `e = id`) the swap. -/
theorem transferTorsor_neg_one :
    transferTorsor (RingEquiv.refl (ZMod 7)) σt (-1)
        (show TransferFibre Bt (RingEquiv.refl (ZMod 7)) from Ideal.Quotient.mk I0 ((1, 0) : Bt)) =
      (show TransferFibre Bt (RingEquiv.refl (ZMod 7)) from Ideal.Quotient.mk I0 ((0, 1) : Bt)) :=
  restrictZero_neg_one

/-- The base `Fun(Op) = 𝔽₇ × 𝔽₇` (two points). -/
abbrev R2 : Type := ZMod 7 × ZMod 7

/-- The swap `e : Z = 𝔽₇ × 𝔽₇ ≃ 𝔽₇ × 𝔽₇`. -/
def eSwap : R2 ≃+* R2 := RingEquiv.prodComm

/-- The trivial action of `ℤˣ` on `O(F) = (𝔽₇ × 𝔽₇)⟦t⟧`. -/
def σc : ℤˣ →* (PowerSeries R2 ≃ₐ[PowerSeries R2] PowerSeries R2) := 1

/-- The section `[1] ⊗ 1` of the bundle associated to the trivial representation. -/
def sOp : restrictZeroAssociated σc (1 : Representation (ZMod 7) ℤˣ (ZMod 7)) :=
  ⟨Ideal.Quotient.mk _ 1 ⊗ₜ[ZMod 7] (1 : ZMod 7), fun _ => rfl⟩

/-- The same section of `V_Z`. -/
def sZ : transferAssociated eSwap σc (1 : Representation (ZMod 7) ℤˣ (ZMod 7)) := sOp

/-- Evaluation at `t = 0` of the fibre `O(F)/t O(F) → 𝔽₇ × 𝔽₇`. -/
noncomputable def ev0 : closedPointRestriction R2 (PowerSeries R2) →+* R2 :=
  Ideal.Quotient.lift _ (PowerSeries.constantCoeff (R := R2)) fun b hb => by
    have hle : Ideal.span {algebraMap (PowerSeries R2) (PowerSeries R2) PowerSeries.X} ≤
        RingHom.ker (PowerSeries.constantCoeff (R := R2)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.2 PowerSeries.constantCoeff_X
    exact RingHom.mem_ker.1 (hle hb)

/-- `r • [1] ⊗ 1` evaluates to `r` at `t = 0`. -/
theorem ev0_smul_sOp (r : R2) : ev0 (TensorProduct.rid (ZMod 7) _ (r • sOp).1) = r := by
  simp only [sOp, Submodule.coe_smul, TensorProduct.smul_tmul', TensorProduct.rid_tmul, one_smul]
  rw [← Ideal.Quotient.mkₐ_eq_mk R2, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, ev0,
    Ideal.Quotient.lift_mk, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
    map_one, mul_one]

/-- `r • [1] ⊗ 1` determines `r`. -/
theorem smul_sOp_injective {r r' : R2} (h : r • sOp = r' • sOp) : r = r' := by
  rw [← ev0_smul_sOp r, ← ev0_smul_sOp r', h]

/-- On `V_Z`, `z` acts as `e z` does on `V_Op`: `(1, 0)` acts as `(0, 1)` on the nonzero section
`[1] ⊗ 1`, and not as `(1, 0)`. -/
theorem transferAssociated_swap_smul :
    (show restrictZeroAssociated σc (1 : Representation (ZMod 7) ℤˣ (ZMod 7)) from
        ((1, 0) : R2) • sZ) = ((0, 1) : R2) • sOp ∧
      (show restrictZeroAssociated σc (1 : Representation (ZMod 7) ℤˣ (ZMod 7)) from
        ((1, 0) : R2) • sZ) ≠ ((1, 0) : R2) • sOp ∧ sOp ≠ 0 := by
  refine ⟨rfl, fun h => absurd (smul_sOp_injective h) (by decide), fun h => ?_⟩
  have h1 : (1 : R2) • sOp = (0 : R2) • sOp := by rw [one_smul, zero_smul, h]
  exact absurd (smul_sOp_injective h1) (by decide)

/-- `O(F) = (𝔽₇ × 𝔽₇)⟦t⟧ × (𝔽₇ × 𝔽₇)⟦t⟧`, the trivial `ℤ/2`-torsor over the disc over the two
points of `Spec (𝔽₇ × 𝔽₇)`. -/
abbrev Bs : Type := PowerSeries R2 × PowerSeries R2

/-- The swap of the two sheets of `Bs`. -/
def swapS : Bs ≃ₐ[PowerSeries R2] Bs where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The swap action of `ℤˣ = ℤ/2` on `Bs`. -/
def σs : ℤˣ →* (Bs ≃ₐ[PowerSeries R2] Bs) :=
  involutionHom (M := Bs ≃ₐ[PowerSeries R2] Bs) swapS (AlgEquiv.ext fun _ => rfl)

/-- The generator `-1` of `ℤˣ` acts on `Bs` by the swap. -/
theorem σs_neg_one : σs (-1) = swapS := by
  show (if (-1 : ℤˣ) = 1 then 1 else swapS) = swapS
  exact if_neg (by decide)

/-- The ideal `t O(F)` of `Bs`. -/
abbrev Is : Ideal Bs := Ideal.span {algebraMap (PowerSeries R2) Bs PowerSeries.X}

/-- Evaluation of the second sheet at `t = 0`, `O(F)/t O(F) → 𝔽₇ × 𝔽₇`. -/
noncomputable def evSnd : closedPointRestriction R2 Bs →+* R2 :=
  Ideal.Quotient.lift _ ((PowerSeries.constantCoeff (R := R2)).comp
    (RingHom.snd (PowerSeries R2) (PowerSeries R2))) fun b hb => by
    have hle : Is ≤ RingHom.ker ((PowerSeries.constantCoeff (R := R2)).comp
        (RingHom.snd (PowerSeries R2) (PowerSeries R2))) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.2 PowerSeries.constantCoeff_X
    exact RingHom.mem_ker.1 (hle hb)

/-- `r • [b]` evaluates on the second sheet to `r` times the constant term of `b.2`. -/
theorem evSnd_smul (r : R2) (b : Bs) :
    evSnd (r • Ideal.Quotient.mk Is b) = r * PowerSeries.constantCoeff b.2 := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R2, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, evSnd,
    Ideal.Quotient.lift_mk]
  change PowerSeries.constantCoeff (r • b.2) = _
  rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C]

/-- The point `[(1, 0)]` (the first sheet) of `P_{G,Z} = F|_{t = 0}`, as an element of the
`Z`-algebra `TransferFibre Bs eSwap`. -/
def x0 : TransferFibre Bs eSwap := Ideal.Quotient.mk Is ((1, 0) : Bs)

/-- On `P_{G,Z}` over `Z = 𝔽₇ × 𝔽₇` through the swap `e`, the action commutes with `z` acting as
`e z`: `-1` sends `(1, 0) • [(1, 0)]` to `(0, 1) • [(0, 1)]`, not to `(1, 0) • [(0, 1)]`. -/
theorem transferTorsor_smul :
    (show closedPointRestriction R2 Bs from
        transferTorsor eSwap σs (-1) (((1, 0) : R2) • x0)) =
      ((0, 1) : R2) • restrictZero σs (-1) (Ideal.Quotient.mk Is ((1, 0) : Bs)) ∧
    (show closedPointRestriction R2 Bs from
        transferTorsor eSwap σs (-1) (((1, 0) : R2) • x0)) ≠
      ((1, 0) : R2) • restrictZero σs (-1) (Ideal.Quotient.mk Is ((1, 0) : Bs)) := by
  have h : (show closedPointRestriction R2 Bs from
      transferTorsor eSwap σs (-1) (((1, 0) : R2) • x0)) =
      ((0, 1) : R2) • restrictZero σs (-1) (Ideal.Quotient.mk Is ((1, 0) : Bs)) := by
    change restrictZero σs (-1) (algebraMap R2 (closedPointRestriction R2 Bs) (eSwap (1, 0)) *
      Ideal.Quotient.mk Is ((1, 0) : Bs)) = _
    rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
    rfl
  refine ⟨h, fun h' => ?_⟩
  have hr : restrictZero σs (-1) (Ideal.Quotient.mk Is ((1, 0) : Bs)) =
      Ideal.Quotient.mk Is ((0, 1) : Bs) := by
    show Ideal.Quotient.mk _ (σs (-1) (1, 0)) = _
    rw [σs_neg_one]
    rfl
  have h2 := congrArg evSnd (h.symm.trans h')
  rw [hr, evSnd_smul, evSnd_smul] at h2
  exact absurd h2 (by decide)

/-- The action on `P_{G,Z}` (through the swap `e`) is not trivial: `-1` moves `[(1, 0)]`. -/
theorem transferTorsor_neg_one_ne : transferTorsor eSwap σs (-1) x0 ≠ x0 := by
  intro h
  have hr : restrictZero σs (-1) (Ideal.Quotient.mk Is ((1, 0) : Bs)) =
      Ideal.Quotient.mk Is ((0, 1) : Bs) := by
    show Ideal.Quotient.mk _ (σs (-1) (1, 0)) = _
    rw [σs_neg_one]
    rfl
  have h2 := congrArg evSnd (hr.symm.trans h)
  rw [← one_smul R2 (Ideal.Quotient.mk Is ((0, 1) : Bs)), evSnd_smul] at h2
  change _ = evSnd (Ideal.Quotient.mk Is ((1, 0) : Bs)) at h2
  rw [← one_smul R2 (Ideal.Quotient.mk Is ((1, 0) : Bs)), evSnd_smul] at h2
  simp only [map_one, map_zero, mul_one, mul_zero] at h2
  exact absurd h2 (by decide)

/-- Over a constant family `R⟦t⟧`, every `[b]` in `R⟦t⟧/t R⟦t⟧` is its constant term. -/
theorem mk_eq_algebraMap_constantCoeff {R : Type} [CommRing R] (b : PowerSeries R) :
    (Ideal.Quotient.mk (Ideal.span {algebraMap (PowerSeries R) (PowerSeries R) PowerSeries.X}) b :
      closedPointRestriction R (PowerSeries R)) =
      algebraMap R (closedPointRestriction R (PowerSeries R)) (PowerSeries.constantCoeff b) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.X_dvd_iff, map_sub,
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.constantCoeff_C, sub_self]

/-- The trivial action of the trivial group on `O(F) = 𝔽₇⟦t⟧`. -/
def σu : Unit →* (PowerSeries (ZMod 7) ≃ₐ[PowerSeries (ZMod 7)] PowerSeries (ZMod 7)) := 1

/-- Degenerate case: over `Spec 𝔽₇` (`R = k = 𝔽₇`, `O(F) = 𝔽₇⟦t⟧`, trivial group) the Atiyah
module is zero, since `𝔽₇` and `O(P) = 𝔽₇` have no nonzero `𝔽₇`-derivations. -/
theorem transferAtiyah_subsingleton :
    Subsingleton (transferAtiyah (ZMod 7) (RingEquiv.refl (ZMod 7)) σu) := by
  have key : ∀ x : transferAtiyah (ZMod 7) (RingEquiv.refl (ZMod 7)) σu, x = 0 := by
    rintro ⟨⟨D, δ⟩, -, h2⟩
    have hδ : δ = 0 := Derivation.ext fun a => by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, Derivation.zero_apply] using
        δ.map_algebraMap a
    subst hδ
    have hD : D = 0 := Derivation.ext fun x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mk_eq_algebraMap_constantCoeff, h2, Derivation.zero_apply, map_zero,
        Derivation.zero_apply]
    subst hD
    rfl
  exact ⟨fun a b => by rw [key a, key b]⟩

/-- The base `k[x]`, `k = 𝔽₇`, as `MvPolynomial (Fin 1)` (for `Polynomial`, `Algebra k[x] k[x]⟦t⟧`
would resolve to `PowerSeries.algebraPolynomial`, `x ↦ t`, not to the constants). -/
abbrev Rx : Type := MvPolynomial (Fin 1) (ZMod 7)

/-- `O(P) = k[x]⟦t⟧ / t k[x]⟦t⟧` for the constant family `k[x]⟦t⟧`. -/
abbrev Px : Type := closedPointRestriction Rx (PowerSeries Rx)

/-- Evaluation at `t = 0`, `O(P) → k[x]`, as a `k`-algebra map. -/
noncomputable def evX : Px →ₐ[ZMod 7] Rx :=
  Ideal.Quotient.liftₐ _
    { PowerSeries.constantCoeff (R := Rx) with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
    fun b hb => by
      have hle : Ideal.span {algebraMap (PowerSeries Rx) (PowerSeries Rx) PowerSeries.X} ≤
          RingHom.ker (PowerSeries.constantCoeff (R := Rx)) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact RingHom.mem_ker.2 PowerSeries.constantCoeff_X
      exact RingHom.mem_ker.1 (hle hb)

/-- `evX` inverts the structure map `k[x] → O(P)`. -/
theorem algebraMap_evX (x : Px) : algebraMap Rx Px (evX x) = x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (mk_eq_algebraMap_constantCoeff b).symm

/-- `evX` is a left inverse of the structure map `k[x] → O(P)`. -/
theorem evX_algebraMap (r : Rx) : evX (algebraMap Rx Px r) = r := by
  rw [← Ideal.Quotient.mk_algebraMap]
  show PowerSeries.constantCoeff (algebraMap Rx (PowerSeries Rx) r) = r
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.constantCoeff_C]

/-- `d/dx` on `O(P) ≅ k[x]` (`pderiv 0` transported along `evX`). -/
noncomputable def dX : Derivation (ZMod 7) Px Px :=
  Derivation.mk' ((IsScalarTower.toAlgHom (ZMod 7) Rx Px).toLinearMap ∘ₗ
      (MvPolynomial.pderiv 0).toLinearMap ∘ₗ evX.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, IsScalarTower.coe_toAlgHom']
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, algebraMap_evX,
      algebraMap_evX, smul_eq_mul, smul_eq_mul]

/-- The trivial action of the trivial group on `O(F) = k[x]⟦t⟧`. -/
def σx : Unit →* (PowerSeries Rx ≃ₐ[PowerSeries Rx] PowerSeries Rx) := 1

/-- The pair `(d/dx on O(P), d/dx on k[x])` of the Atiyah module of the constant family
`k[x]⟦t⟧` with trivial group. -/
noncomputable def atiyahX : transferAtiyah (ZMod 7) (RingEquiv.refl Rx) σx :=
  ⟨(dX, MvPolynomial.pderiv 0), fun g b => by
      change dX (restrictZero σx g b) = restrictZero σx g (dX b)
      rw [Subsingleton.elim g 1, map_one]
      rfl,
    fun a => by
      change algebraMap Rx Px (MvPolynomial.pderiv 0 (evX (algebraMap Rx Px a))) = _
      rw [evX_algebraMap]⟩

/-- `atiyahX` as an element of the Lie–Rinehart algebra `transferAtiyahLie`. -/
noncomputable def atiyahXL : transferAtiyahLie (ZMod 7) σx := atiyahX

/-- The Atiyah module of the constant family `k[x]⟦t⟧` over `Spec k[x]` with trivial group is not
zero: it contains the lift `(d/dx, d/dx)` of `d/dx`. -/
theorem atiyahX_ne_zero : atiyahX ≠ 0 := by
  intro h
  have h2 : MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 : Rx) = 0 :=
    congrArg (fun x : transferAtiyah (ZMod 7) (RingEquiv.refl Rx) σx =>
      match x with | ⟨p, _⟩ => p.2 (MvPolynomial.X 0)) h
  rw [MvPolynomial.pderiv_X_self] at h2
  exact one_ne_zero h2

/-- `d/dx` on `O(P) ≅ k[x]` sends `x` to `1`. -/
theorem dX_algebraMap_X : dX (algebraMap Rx Px (MvPolynomial.X 0)) = 1 := by
  change algebraMap Rx Px (MvPolynomial.pderiv 0 (evX (algebraMap Rx Px (MvPolynomial.X 0)))) = 1
  rw [evX_algebraMap, MvPolynomial.pderiv_X_self, map_one]

/-- The anchor of `isom_{Z^reg}` (through `e = id`) sends the lift `(d/dx, d/dx)` to `d/dx` on
the base `k[x]` (not to `0`). -/
theorem transferAnchor_atiyahX :
    (transferAnchor (ZMod 7) (RingEquiv.refl Rx) σx).hom atiyahX = MvPolynomial.pderiv 0 :=
  rfl

/-- The Atiyah pair `(d/dx, d/dx)` lies in the Lie subalgebra of Atiyah pairs, and `(d/dx, 0)`
does not: `d/dx` on `O(P)` lifts `d/dx` on the base, not `0`. -/
theorem transferAtiyahLie_mem :
    ((dX, MvPolynomial.pderiv 0) : Derivation (ZMod 7) Px Px × Derivation (ZMod 7) Rx Rx) ∈
        transferAtiyahLie (ZMod 7) σx ∧
      ((dX, 0) : Derivation (ZMod 7) Px Px × Derivation (ZMod 7) Rx Rx) ∉
        transferAtiyahLie (ZMod 7) σx := by
  refine ⟨atiyahX.2, fun h => ?_⟩
  have h1 := congrArg evX (h.2 (MvPolynomial.X 0))
  rw [dX_algebraMap_X, Derivation.zero_apply, map_zero, map_one, map_zero] at h1
  exact one_ne_zero h1

/-- The bracket of the Lie–Rinehart algebra `isom_{Z^reg}`:
`⁅(d/dx, d/dx), x • (d/dx, d/dx)⁆ = (d/dx, d/dx)`, as `⁅∂, x ∂⁆ = ∂(x) ∂ = ∂` on `O(P)` and on
`k[x]` (not `0`, and not `-∂`). -/
theorem transferAtiyah_lie_atiyahX :
    ⁅atiyahXL, (MvPolynomial.X 0 : Rx) • atiyahXL⁆ = atiyahXL := by
  refine Subtype.ext (Prod.ext (Derivation.ext fun b => ?_) (Derivation.ext fun a => ?_))
  · change dX ((MvPolynomial.X 0 : Rx) • dX b) - (MvPolynomial.X 0 : Rx) • dX (dX b) = dX b
    rw [Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, dX_algebraMap_X, smul_eq_mul,
      smul_eq_mul, mul_one, add_sub_cancel_left]
  · change ⁅(MvPolynomial.pderiv 0 : Derivation (ZMod 7) Rx Rx), (MvPolynomial.X 0 : Rx) •
      (MvPolynomial.pderiv 0 : Derivation (ZMod 7) Rx Rx)⁆ a = MvPolynomial.pderiv 0 a
    rw [Derivation.commutator_apply, Derivation.smul_apply, Derivation.smul_apply,
      smul_eq_mul, smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul,
      smul_eq_mul, mul_one, add_sub_cancel_left]

/-- Mathlib's anchor `LieRinehartAlgebra.anchor` of the Lie–Rinehart algebra `isom_{Z^reg}` sends
the lift `(d/dx, d/dx)` to `d/dx` on the base `k[x]` (not to `0`). -/
theorem anchor_atiyahX :
    LieRinehartAlgebra.anchor (ZMod 7) Rx (transferAtiyahLie (ZMod 7) σx) atiyahXL =
      MvPolynomial.pderiv 0 :=
  rfl

/-- The automorphism `x ↦ x + 1` of `k[x]`, as an isomorphism `e : Z = k[x] ≃ R = k[x]`. -/
noncomputable def eShift : Rx ≃+* Rx :=
  (AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ => MvPolynomial.X 0 + 1)
    (MvPolynomial.aeval fun _ => MvPolynomial.X 0 - 1)
    (MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0])
    (MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0])).toRingEquiv

/-- `e = eShift` sends `x` to `x + 1`. -/
theorem eShift_X : eShift (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 :=
  MvPolynomial.aeval_X _ _

/-- `atiyahX` as an element of `isom_{Z^reg}` read through `e = eShift`. -/
noncomputable def atiyahXe : transferAtiyah (ZMod 7) eShift σx := atiyahXL

/-- `isom_{Z^reg}` is read through `e`: on `transferAtiyah`, the restriction of scalars
`ModuleCat.restrictScalars` along `e = (x ↦ x + 1)`, `x` acts on `(d/dx, d/dx)` as `x + 1`, so the
base component of `x • (d/dx, d/dx)` sends `x` to `x + 1` (not to `x`, as through the identity). -/
theorem transferAtiyah_smul_eShift :
    (MvPolynomial.X 0 : Rx) • atiyahXe =
        (show (ModuleCat.restrictScalars eShift.toRingHom).obj
            (ModuleCat.of Rx (transferAtiyahLie (ZMod 7) σx)) from
          (MvPolynomial.X 0 + 1 : Rx) • atiyahXL) ∧
      (show transferAtiyahLie (ZMod 7) σx from (MvPolynomial.X 0 : Rx) • atiyahXe).1.2
        (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  have h : (MvPolynomial.X 0 : Rx) • atiyahXe =
      (show transferAtiyah (ZMod 7) eShift σx from (MvPolynomial.X 0 + 1 : Rx) • atiyahXL) := by
    change eShift (MvPolynomial.X 0) • atiyahXL = _
    rw [eShift_X]
  refine ⟨h, ?_⟩
  rw [h]
  change (MvPolynomial.X 0 + 1 : Rx) * MvPolynomial.pderiv 0 (MvPolynomial.X 0) = _
  rw [MvPolynomial.pderiv_X_self, mul_one]

/-- The anchor of `isom_{Z^reg}` read through `e = (x ↦ x + 1)` (`transferAnchor`, restriction of
scalars `ModuleCat.restrictScalars` of Mathlib's anchor) sends `x • (d/dx, d/dx)` to
`(x + 1) d/dx` (not to `0`, and not to `x d/dx`). -/
theorem transferAnchor_eShift :
    (transferAnchor (ZMod 7) eShift σx).hom ((MvPolynomial.X 0 : Rx) • atiyahXe) =
      (show (ModuleCat.restrictScalars eShift.toRingHom).obj
          (ModuleCat.of Rx (Derivation (ZMod 7) Rx Rx)) from
        (MvPolynomial.X 0 + 1 : Rx) • MvPolynomial.pderiv 0) := by
  rw [(transferAtiyah_smul_eShift).1]
  rfl

/-- `O(F) = 𝔽₇⟦t⟧[y]`, the constant family of lines over the disc `D × Spec 𝔽₇`. -/
abbrev By : Type := MvPolynomial (Fin 1) (PowerSeries (ZMod 7))

/-- `O(P) = O(F)/t O(F) ≅ 𝔽₇[y]`. -/
abbrev Py : Type := closedPointRestriction (ZMod 7) By

/-- The reflection `y ↦ -y` of `O(F)`, over `𝔽₇⟦t⟧`. -/
def negY : By ≃ₐ[PowerSeries (ZMod 7)] By :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ => -MvPolynomial.X 0)
    (MvPolynomial.aeval fun _ => -MvPolynomial.X 0)
    (MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0])
    (MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0])

/-- The action of `ℤˣ = ℤ/2` on `O(F)` by `y ↦ -y`. -/
def σy : ℤˣ →* (By ≃ₐ[PowerSeries (ZMod 7)] By) :=
  involutionHom negY (AlgEquiv.ext fun b => by
    show (MvPolynomial.aeval fun _ => -MvPolynomial.X 0)
      ((MvPolynomial.aeval fun _ => -MvPolynomial.X 0) b) = b
    rw [← AlgHom.comp_apply]
    conv_rhs => rw [← AlgHom.id_apply (R := PowerSeries (ZMod 7)) b]
    congr 1
    exact MvPolynomial.algHom_ext fun i => by simp [Subsingleton.elim i 0])

/-- Evaluation at `t = 0`, `O(P) → 𝔽₇[y]`. -/
def evY : Py →ₐ[ZMod 7] Rx :=
  Ideal.Quotient.liftₐ _
    { MvPolynomial.map (PowerSeries.constantCoeff (R := ZMod 7)) with
      commutes' := fun c => by
        simp [MvPolynomial.algebraMap_eq] }
    fun b hb => by
      have hle : Ideal.span {algebraMap (PowerSeries (ZMod 7)) By PowerSeries.X} ≤
          RingHom.ker (MvPolynomial.map (PowerSeries.constantCoeff (R := ZMod 7))) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact RingHom.mem_ker.2 (by simp [MvPolynomial.algebraMap_eq])
      exact RingHom.mem_ker.1 (hle hb)

/-- The inclusion `𝔽₇[y] → O(P)`, `y ↦ [y]`. -/
def secY : Rx →ₐ[ZMod 7] Py := MvPolynomial.aeval fun _ => Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- `secY` is a left inverse of `evY`: `O(P)` is `𝔽₇[y]`. -/
theorem secY_evY (x : Py) : secY (evY x) = x := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices h : (secY.toRingHom.comp evY.toRingHom).comp (Ideal.Quotient.mk _) =
      Ideal.Quotient.mk (Ideal.span {algebraMap (PowerSeries (ZMod 7)) By PowerSeries.X}) from
    DFunLike.congr_fun h b
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · show secY (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.C a)) = _
    rw [MvPolynomial.map_C, secY, MvPolynomial.aeval_C, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq, Ideal.mem_span_singleton, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_apply, ← map_sub]
    refine map_dvd MvPolynomial.C (PowerSeries.X_dvd_iff.2 ?_)
    rw [map_sub, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.constantCoeff_C, sub_self]
  · rw [Subsingleton.elim i 0]
    show secY (MvPolynomial.map PowerSeries.constantCoeff (MvPolynomial.X 0)) = _
    rw [MvPolynomial.map_X, secY, MvPolynomial.aeval_X]

/-- `d/dy` on `O(P) ≅ 𝔽₇[y]` (`pderiv 0` transported along `evY`). -/
def dY : Derivation (ZMod 7) Py Py :=
  Derivation.mk' (secY.toLinearMap ∘ₗ (MvPolynomial.pderiv 0).toLinearMap ∘ₗ evY.toLinearMap)
    fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        Derivation.coeFn_coe]
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, secY_evY,
        secY_evY, smul_eq_mul, smul_eq_mul]

/-- The generator `-1` of `ℤˣ` acts on `O(F)` by `y ↦ -y`. -/
theorem σy_neg_one : σy (-1) = negY := by
  show (if (-1 : ℤˣ) = 1 then 1 else negY) = negY
  exact if_neg (by decide)

/-- `d/dy` on the fibre `O(P) = 𝔽₇[y]` of the family `𝔽₇⟦t⟧[y]` with `ℤ/2` acting by `y ↦ -y`
lifts the zero derivation of the base `𝔽₇` but is not `ℤ/2`-equivariant
(`d/dy (-y) = -1 ≠ 1 = -1 • d/dy (y)`), so `(d/dy, 0)` is not an Atiyah pair. -/
theorem dY_not_mem_transferAtiyahLie :
    (∀ a : ZMod 7, dY (algebraMap (ZMod 7) Py a) =
        algebraMap (ZMod 7) Py ((0 : Derivation (ZMod 7) (ZMod 7) (ZMod 7)) a)) ∧
      ((dY, 0) : Derivation (ZMod 7) Py Py × Derivation (ZMod 7) (ZMod 7) (ZMod 7)) ∉
        transferAtiyahLie (ZMod 7) σy := by
  refine ⟨fun a => by rw [dY.map_algebraMap, Derivation.zero_apply, map_zero], fun h => ?_⟩
  have h1 : dY (restrictZero σy (-1) (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
      restrictZero σy (-1) (dY (Ideal.Quotient.mk _ (MvPolynomial.X 0))) :=
    h.1 (-1) (Ideal.Quotient.mk _ (MvPolynomial.X 0))
  have hX : dY (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = 1 := by
    show secY (MvPolynomial.pderiv 0 (MvPolynomial.map PowerSeries.constantCoeff
      (MvPolynomial.X 0))) = 1
    rw [MvPolynomial.map_X, MvPolynomial.pderiv_X_self, map_one]
  have hN : restrictZero σy (-1) (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      -Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
    show Ideal.Quotient.mk _ (σy (-1) (MvPolynomial.X 0)) = _
    rw [σy_neg_one, ← map_neg]
    congr 1
    show MvPolynomial.aeval (fun _ => -MvPolynomial.X 0) (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
  rw [hN, map_neg, hX, map_one] at h1
  have h2 := congrArg (fun x => MvPolynomial.constantCoeff (evY x)) h1
  simp only [map_neg, map_one] at h2
  exact absurd h2 (by decide)

end AlgebraicGeometry.PrincipalBundle.Sanity

namespace AlgebraicGeometry.PrincipalBundle.Sanity

/-- `ℤ/2` is a finitely generated `ℤ`-module but not a vector bundle on `Spec ℤ` (not
projective). -/
theorem not_isVectorBundle_zmod_two : ¬ isVectorBundle ℤ (ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨-, hP⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hP
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_zsmul]
    exact (congrArg s (show (2 : ℤ) • (1 : ZMod 2) = 0 by decide)).trans (map_zero s)
  have h0 : s 1 = 0 := (smul_eq_zero.1 h2).resolve_left (by decide)
  have h1 := LinearMap.congr_fun hs (1 : ZMod 2)
  rw [LinearMap.comp_apply, h0, map_zero, LinearMap.id_apply] at h1
  exact absurd h1 (by decide)

/-- Degenerate case: for the trivial group every element of `B ⊗_k V` is a section of
`P ×^G V`. -/
theorem associatedModule_unit {k A B V : Type} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [AddCommGroup V] [Module k V]
    (σ : Unit →* (B ≃ₐ[A] B)) (ρ : Representation k Unit V) : associatedModule σ ρ = ⊤ := by
  refine eq_top_iff.2 fun x _ g => ?_
  rw [Subsingleton.elim g 1]
  simp only [map_one, AlgEquiv.one_toLinearMap, AlgebraTensorModule.map_one,
    Module.End.one_apply]

/-- Degenerate case: over the constant family `𝔽₇⟦t⟧` with the trivial group, every element of
`O(P) ⊗ V` is a section of the associated bundle. -/
theorem restrictZeroAssociated_unit {V : Type} [AddCommGroup V] [Module (ZMod 7) V]
    (ρ : Representation (ZMod 7) Unit V) : restrictZeroAssociated σu ρ = ⊤ :=
  associatedModule_unit _ ρ

/-- Degenerate case: the trivial action on `O(F)` restricts to the trivial action on
`O(F)/t O(F)`. -/
theorem restrictZero_one : restrictZero (1 : ℤˣ →* (Bt ≃ₐ[PowerSeries (ZMod 7)] Bt)) = 1 := by
  ext g x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

end AlgebraicGeometry.PrincipalBundle.Sanity

namespace Subgroup.Sanity

/-- Every pair `(P, σ)` is associated to itself (take `g = 1`, `φ = id`, `m = 1`). -/
theorem isAssociatedPair_refl {G Γ : Type*} [Group G] [Group Γ] (P : Subgroup G) (U : Subgroup P)
    [U.Normal] (σ : Γ →* P ⧸ U) : IsAssociatedPair P P U U σ σ := by
  have key : ∀ x y : P, (x : G) = 1 * y * 1⁻¹ → x = y := fun x y h =>
    Subtype.ext (by simpa only [SetLike.coe_eq_coe, one_mul, inv_one, mul_one] using h)
  refine ⟨1, fun a => ?_, fun b => ?_, 1, fun γ => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨(x : P ⧸ U), ⟨x, x, by simp only [one_mul, inv_one, mul_one], rfl, rfl⟩, ?_⟩
    rintro b ⟨x', y', h, hx, rfl⟩
    rw [key x' y' h] at hx
    exact hx
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine ⟨(y : P ⧸ U), ⟨y, y, by simp only [one_mul, inv_one, mul_one], rfl, rfl⟩, ?_⟩
    rintro a ⟨x', y', h, rfl, hy⟩
    rw [key x' y' h]
    exact hy
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (σ γ)
    exact ⟨x, x, by simp only [one_mul, inv_one, mul_one], hx,
      by simp only [hx, one_mul, inv_one, mul_one]⟩

/-- `(G, -)` (Levi `G`) and `(1, -)` (Levi `1`) are not associated when `G = ℤ/2`: no orbit
identifies the Levi quotients. -/
theorem not_isAssociatedPair_top_bot :
    ¬ IsAssociatedPair (Γ := Multiplicative (ZMod 2)) (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊥
      (⊥ : Subgroup (⊤ : Subgroup (Multiplicative (ZMod 2))))
      (⊥ : Subgroup (⊥ : Subgroup (Multiplicative (ZMod 2)))) 1 1 := by
  rintro ⟨g, h1, -, -⟩
  obtain ⟨b, ⟨x, y, hxy, hx, -⟩, -⟩ := h1
    ((⟨Multiplicative.ofAdd 1, trivial⟩ : (⊤ : Subgroup (Multiplicative (ZMod 2)))) :
      (⊤ : Subgroup (Multiplicative (ZMod 2))) ⧸
        (⊥ : Subgroup (⊤ : Subgroup (Multiplicative (ZMod 2)))))
  have hy : (y : Multiplicative (ZMod 2)) = 1 := Subgroup.mem_bot.1 y.2
  rw [hy, mul_one, mul_inv_cancel] at hxy
  rw [QuotientGroup.eq] at hx
  have h2 := congrArg Subtype.val (Subgroup.mem_bot.1 hx)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hxy, inv_one, one_mul, Subgroup.coe_one] at h2
  exact absurd h2 (by decide)

/-- The nontrivial local system `ℤ/2 ≅ G` on the Levi `G = ℤ/2`. -/
def σ2 : Multiplicative (ZMod 2) →*
    (⊤ : Subgroup (Multiplicative (ZMod 2))) ⧸
      (⊥ : Subgroup (⊤ : Subgroup (Multiplicative (ZMod 2)))) :=
  (QuotientGroup.mk' _).comp Subgroup.topEquiv.symm.toMonoidHom

/-- The trivial and the nontrivial local system on `G = ℤ/2` give non-associated pairs. -/
theorem not_isAssociatedPair_one_σ2 :
    ¬ IsAssociatedPair (⊤ : Subgroup (Multiplicative (ZMod 2))) ⊤
      (⊥ : Subgroup (⊤ : Subgroup (Multiplicative (ZMod 2))))
      (⊥ : Subgroup (⊤ : Subgroup (Multiplicative (ZMod 2)))) 1 σ2 := by
  rintro ⟨g, -, -, m, hm⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := hm (Multiplicative.ofAdd 1)
  have hxy' : (x : Multiplicative (ZMod 2)) = y := by rw [hxy, mul_comm g, mul_inv_cancel_right]
  rw [MonoidHom.one_apply, QuotientGroup.eq_one_iff] at hx
  have hx1 : (x : Multiplicative (ZMod 2)) = 1 := by rw [Subgroup.mem_bot.1 hx]; rfl
  have hy1 : y = 1 := Subtype.ext (hxy'.symm.trans hx1)
  rw [hy1, QuotientGroup.mk_one, eq_comm, conj_eq_one_iff] at hy
  simp only [σ2, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_bot] at hy
  exact absurd (congrArg Subtype.val hy) (by decide)

end Subgroup.Sanity

