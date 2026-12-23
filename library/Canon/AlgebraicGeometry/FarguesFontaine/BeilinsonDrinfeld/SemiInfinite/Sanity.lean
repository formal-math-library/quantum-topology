import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.SemiInfinite
import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Hecke.Sanity
import Canon.AlgebraicGeometry.Group.Cocharacter
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory PeriodSheaf AlgebraicGroup LaurentPolynomial

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `B⁺_{Div^d}(S) → B_{Div^d}(S)` along `(ξ)`, as a morphism of `O`-algebras. -/
local notation "ι⁺" O:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BDivPlus (Ideal.span {ξ})) (BDiv ξ))

namespace BeilinsonDrinfeldSemiInfiniteSanity

/-- The group `Rˣ ⋉ R` of affine maps `x ↦ a x + b` of `R`. -/
@[ext] structure Aff (R : Type u) [CommRing R] where
  /-- The linear part. -/
  a : Rˣ
  /-- The translation part. -/
  b : R

namespace Aff

variable {R : Type u} [CommRing R]

instance : Mul (Aff R) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (Aff R) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : Aff R) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : Aff R) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Aff R).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff R).b = 0 := rfl
@[simp] theorem inv_a (x : Aff R) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : Aff R) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (Aff R) := Group.ofLeftAxioms
  (fun x y z => Aff.ext (mul_assoc _ _ _) (by simp only [mul_b, mul_a, Units.val_mul]; ring))
  (fun x => Aff.ext (one_mul _)
    (by simp only [mul_b, one_b, one_a, Units.val_one, one_mul, zero_add]))
  (fun x => Aff.ext (inv_mul_cancel _) (by simp only [mul_b, inv_b, inv_a, neg_add_cancel, one_b]))

end Aff

variable (O : Type u) [CommRing O]

/-- The group functor `R ↦ Rˣ ⋉ R` (`𝔾_m ⋉ 𝔾_a`) over `O`. -/
def affFunctor : CommAlgCat.{u} O ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Aff R)
  map f := GrpCat.ofHom
    { toFun := fun x => ⟨Units.map f.hom.toRingHom.toMonoidHom x.a, f.hom x.b⟩
      map_one' := Aff.ext (map_one _) (map_zero f.hom)
      map_mul' := fun x y => Aff.ext (map_mul _ _ _)
        (by simp only [Aff.mul_b, map_add, map_mul, AlgHom.toRingHom_eq_coe,
          RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, Units.coe_map,
          MonoidHom.coe_coe]) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The cocharacter `λ(t) = (t, 0)` of `𝔾_m ⋉ 𝔾_a`: `ad(λ(t)) (a, b) = (a, t b)`. -/
def affCocharacter : 𝔾ₘ[O] ⟶ affFunctor O where
  app A := GrpCat.ofHom
    { toFun := fun t => ⟨t, 0⟩
      map_one' := Aff.ext rfl rfl
      map_mul' := fun s t => Aff.ext rfl (by simp only [Aff.mul_b, mul_zero, add_zero]) }
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t => Aff.ext rfl (map_zero f.hom).symm)

/-- The translation `x ↦ x + c`. -/
def translation (R : CommAlgCat.{u} O) (c : R) : (affFunctor O).obj R := (⟨1, c⟩ : Aff R)

/-- The orbit map of `λ(t) = (t, 0)`: `ad(λ(t)) (a, b) = (a, t b)`. -/
theorem orbitMap_aff (R : CommAlgCat.{u} O) (x : Aff R) :
    cocharacterOrbitMap (affFunctor O) (affCocharacter O) R x =
      (⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a,
        T 1 * algebraMap R R[T;T⁻¹] x.b⟩ : Aff R[T;T⁻¹]) := by
  have e : cocharacterOrbitMap (affFunctor O) (affCocharacter O) R x =
      (⟨(isUnit_T (R := R) 1).unit, 0⟩ : Aff R[T;T⁻¹]) *
      (⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a, algebraMap R R[T;T⁻¹] x.b⟩ :
        Aff R[T;T⁻¹]) * (⟨(isUnit_T (R := R) 1).unit, 0⟩ : Aff R[T;T⁻¹])⁻¹ := rfl
  rw [e]
  refine Aff.ext ?_ ?_
  · show (isUnit_T (R := R) 1).unit * _ * (isUnit_T (R := R) 1).unit⁻¹ = _
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  · show 0 + ((isUnit_T (R := R) 1).unit : R[T;T⁻¹]) * algebraMap R R[T;T⁻¹] x.b +
      _ * -(_ * 0) = _
    rw [mul_zero, neg_zero, mul_zero, add_zero, zero_add, IsUnit.unit_spec]

/-- For `λ(t) = (t, 0)` (weight `+1` on `𝔾_a`), `P_λ` is all of `𝔾_m ⋉ 𝔾_a`:
`(a, t b) → (a, 0)` as `t → 0`. -/
theorem mem_parabolicOfCocharacter_aff (R : CommAlgCat.{u} O) (x : Aff R) :
    x ∈ parabolicOfCocharacter (affFunctor O) (affCocharacter O) R := by
  refine ⟨⟨Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom x.a,
    Polynomial.X * Polynomial.C x.b⟩, ?_⟩
  rw [orbitMap_aff]
  refine Aff.ext (Units.ext ?_) ?_
  · show Polynomial.toLaurentAlg (Polynomial.C (x.a : R)) = algebraMap R R[T;T⁻¹] x.a
    rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C, C_eq_algebraMap]
  · show Polynomial.toLaurentAlg (Polynomial.X * Polynomial.C x.b) =
      T 1 * algebraMap R R[T;T⁻¹] x.b
    rw [Polynomial.toLaurentAlg_apply, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      C_eq_algebraMap]

/-- Every translation `x ↦ x + c` lies in `U_λ` (`(1, t c) → (1, 0) = 1` as `t → 0`). -/
theorem translation_mem_unipotentRadical_aff (R : CommAlgCat.{u} O) (c : R) :
    translation O R c ∈ unipotentRadicalOfCocharacter (affFunctor O) (affCocharacter O) R := by
  refine ⟨translation O (CommAlgCat.of O (Polynomial R)) (Polynomial.X * Polynomial.C c), ?_, ?_⟩
  · refine MonoidHom.mem_ker.2 (Aff.ext ?_ ?_)
    · show Units.map _ (1 : (Polynomial R)ˣ) = 1
      exact map_one _
    · show Polynomial.aeval (0 : R) (Polynomial.X * Polynomial.C c) = 0
      simp only [Polynomial.X_mul_C, Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero]
  · refine Eq.trans ?_ (orbitMap_aff O R (translation O R c)).symm
    refine Aff.ext (Units.ext ?_) ?_
    · show Polynomial.toLaurentAlg (1 : Polynomial R) = algebraMap R R[T;T⁻¹] 1
      rw [map_one, map_one]
    · show Polynomial.toLaurentAlg (Polynomial.X * Polynomial.C c) = T 1 * algebraMap R R[T;T⁻¹] c
      rw [Polynomial.toLaurentAlg_apply, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        C_eq_algebraMap]

/-- The translation `x ↦ x + 1` is not in `M_λ` (it does not commute with `λ(2)`), so
`M_λ ≠ P_λ`. -/
theorem translation_not_mem_leviOfCocharacter_aff :
    translation ℚ (CommAlgCat.of ℚ ℚ) 1 ∉
      leviOfCocharacter (affFunctor ℚ) (affCocharacter ℚ) (CommAlgCat.of ℚ ℚ) := fun h => by
  have e := congrArg Aff.b (h (CommAlgCat.of ℚ ℚ) (𝟙 _) (Units.mk0 (2 : ℚ) two_ne_zero)).eq
  change (1 : ℚ) + 1 * 0 = 0 + 2 * 1 at e
  norm_num at e

/-- The linear map `x ↦ 2x` is in `P_λ` but not in `U_λ`: its limit `(2, 0)` is not `1`. -/
theorem linear_two_not_mem_unipotentRadical_aff :
    (⟨Units.mk0 (2 : ℚ) two_ne_zero, 0⟩ : Aff ℚ) ∉
      unipotentRadicalOfCocharacter (affFunctor ℚ) (affCocharacter ℚ) (CommAlgCat.of ℚ ℚ) := by
  rintro ⟨h, hker, heq⟩
  rw [orbitMap_aff] at heq
  have h1 : Polynomial.toLaurent ((Aff.a (h : Aff (Polynomial ℚ)) : Polynomial ℚ)) =
      Polynomial.toLaurent (Polynomial.C (2 : ℚ)) := by
    rw [Polynomial.toLaurent_C, C_eq_algebraMap]
    exact congrArg (fun y : Aff ℚ[T;T⁻¹] => (y.a : ℚ[T;T⁻¹])) heq
  have h2 := Polynomial.toLaurent_injective h1
  have h3 : Polynomial.aeval (0 : ℚ) ((Aff.a (h : Aff (Polynomial ℚ)) : Polynomial ℚ)) = 1 :=
    congrArg (fun y : Aff ℚ => (y.a : ℚ)) (MonoidHom.mem_ker.1 hker)
  rw [h2, Polynomial.aeval_C] at h3
  norm_num at h3

/-- `λ(t) = (t, 0)` is injective on points: `j = λ` is a monomorphism `𝔾_m → 𝔾_m ⋉ 𝔾_a`. -/
theorem affCocharacter_injective (R : CommAlgCat.{u} O) :
    Function.Injective ((affCocharacter O).app R).hom :=
  fun _ _ h => congrArg Aff.a h

/-- The Levi `M_λ` of `λ(t) = (t, 0)` is the image of `λ`, the linear maps `(a, 0)`:
`(a, b)` commutes with `λ(T) = (T, 0)` over `R[T, T⁻¹]` iff `b = T b`, iff `b = 0`. -/
theorem range_affCocharacter (R : CommAlgCat.{u} O) :
    ((affCocharacter O).app R).hom.range =
      leviOfCocharacter (affFunctor O) (affCocharacter O) R := by
  ext g
  constructor
  · rintro ⟨t₀, rfl⟩ S f t
    refine Aff.ext (mul_comm _ _) ?_
    show f.hom 0 + _ * 0 = 0 + _ * f.hom 0
    rw [map_zero, mul_zero, mul_zero]
  · intro hg
    have e := congrArg Aff.b
      (hg (CommAlgCat.of O R[T;T⁻¹]) (CommAlgCat.ofHom (IsScalarTower.toAlgHom O R R[T;T⁻¹]))
        (isUnit_T 1).unit).eq
    change algebraMap R R[T;T⁻¹] g.b + _ * 0 = 0 + (T 1 : R[T;T⁻¹]) * algebraMap R R[T;T⁻¹] g.b
      at e
    rw [mul_zero, add_zero, zero_add, ← C_eq_algebraMap, T_mul] at e
    have hb : g.b = 0 := by
      have e0 := congrArg (fun p : R[T;T⁻¹] => p.coeff 0) e
      simp only [C_apply, ↓reduceIte, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, ne_eq,
        zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne] at e0
      exact e0
    exact ⟨g.a, Aff.ext rfl hb.symm⟩

section Lattice

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A lattice `L ⊆ B⁺` has relative position `ℓ(B⁺/L)`. -/
theorem relativePosition_of_le {L : Submodule R B} (h : L ≤ 1) :
    L.relativePosition = (Module.length R (↥(1 ⊔ L) ⧸ L.comap (1 ⊔ L).subtype)).toNat := by
  have htop : (1 : Submodule R B).comap (1 ⊔ L).subtype = ⊤ :=
    Submodule.comap_subtype_eq_top.mpr (sup_le le_rfl h)
  rw [Submodule.relativePosition, htop,
    Module.length_eq_zero (R := R) (M := ↥(1 ⊔ L) ⧸ (⊤ : Submodule R ↥(1 ⊔ L)))]
  simp only [ENat.toNat_zero, CharP.cast_eq_zero, sub_zero]

/-- The standard lattice has relative position `0`. -/
theorem relativePosition_one : (1 : Submodule R B).relativePosition = 0 := by
  rw [relativePosition_of_le le_rfl]
  have htop : (1 : Submodule R B).comap ((1 : Submodule R B) ⊔ 1).subtype = ⊤ :=
    Submodule.comap_subtype_eq_top.mpr (sup_le le_rfl le_rfl)
  rw [htop, Module.length_eq_zero (R := R)
    (M := ↥((1 : Submodule R B) ⊔ 1) ⧸ (⊤ : Submodule R ↥((1 : Submodule R B) ⊔ 1)))]
  simp only [ENat.toNat_zero, CharP.cast_eq_zero]

/-- Degenerate case: the unit `1` (the base point of `Gr_{𝔾_m}`) has degree `0`. -/
theorem relativeDegree_one : Units.relativeDegree R (1 : Bˣ) = 0 := by
  rw [Units.relativeDegree, inv_one, Units.val_one, ← Submodule.one_eq_span]
  exact relativePosition_one

/-- Characterisation (`L⁺𝔾_m`-invariance): multiplying by the image of a unit of `B⁺ = R` does
not change the degree, since `v⁻¹ r⁻¹ R = v⁻¹ R`. -/
theorem relativeDegree_mul_algebraMap (v : Bˣ) (r : Rˣ) :
    Units.relativeDegree R (v * Units.map (algebraMap R B : R →* B) r) =
      Units.relativeDegree R v := by
  have e : (((v * Units.map (algebraMap R B : R →* B) r)⁻¹ : Bˣ) : B) =
      ((r⁻¹ : Rˣ) : R) • ((v⁻¹ : Bˣ) : B) := by
    rw [mul_inv_rev, Units.val_mul, Algebra.smul_def, ← map_inv]
    rfl
  rw [Units.relativeDegree, Units.relativeDegree, e,
    Submodule.span_singleton_smul_eq (Units.isUnit _)]

end Lattice

/-- `2ℤ ⊆ ℚ` has relative position `1` to `ℤ`. -/
theorem relativePosition_span_two : (Submodule.span ℤ {(2 : ℚ)}).relativePosition = 1 := by
  have hle : Submodule.span ℤ {(2 : ℚ)} ≤ 1 := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_one]
    exact ⟨2, by norm_num⟩
  have hcov : Submodule.span ℤ {(2 : ℚ)} ⋖ 1 ⊔ Submodule.span ℤ {(2 : ℚ)} := by
    have hinj : Function.Injective (Algebra.linearMap ℤ ℚ) := fun a b h => by
      simpa only [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast, Int.cast_inj] using h
    have hmax : Ideal.span {((2 : ℕ) : ℤ)} ⋖ ⊤ :=
      covBy_top_iff.mpr (Ideal.isMaximal_def.mp (Int.ideal_span_isMaximal_of_prime 2))
    have key := Submodule.map_covBy_of_injective hinj hmax
    rw [Submodule.map_top, ← Submodule.one_eq_range, Ideal.span, Submodule.map_span,
      Set.image_singleton] at key
    rw [sup_eq_left.mpr hle]
    simpa only [Nat.cast_ofNat, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
      Int.cast_ofNat] using key
  rw [relativePosition_of_le hle,
    Module.length_eq_one_iff.mpr ((covBy_iff_quot_is_simple le_sup_right).mp hcov)]
  simp only [ENat.toNat_one, Nat.cast_one]

/-- Test (sign): in `Gr_{𝔾_m}` with `B⁺ = ℤ`, `ξ = 2`, the point `ξ⁻¹ = 1/2`, the library's
canonical section `[1]`, has degree `1` (its lattice is `ξB⁺`). -/
theorem relativeDegree_half :
    Units.relativeDegree ℤ (Units.mk0 (1 / 2 : ℚ) (by norm_num)) = 1 := by
  have h : (((Units.mk0 (1 / 2 : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ) = 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]; norm_num
  rw [Units.relativeDegree, h]
  exact relativePosition_span_two

/-- The roots `±α` of `SL₂` in `X*(T) = ℤ`: `α = 2`. -/
def rootSL2 : Fin 2 ↪ ℤ := ⟨![2, -2], fun i j h => by
  fin_cases i <;> fin_cases j <;>
    simp_all only [Int.reduceNeg, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, reduceCtorEq]⟩

/-- The coroots `±α∨` of `SL₂` in `X_*(T) = Hom(ℤ, ℤ)`: `α∨ = 1`. -/
def corootSL2 : Fin 2 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => ![1, -1] i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

@[simp] theorem rootSL2_apply (i : Fin 2) : rootSL2 i = ![2, -2] i := rfl

@[simp] theorem corootSL2_apply (i : Fin 2) : corootSL2 i = ![1, -1] i • LinearMap.id := rfl

/-- The root datum of `SL₂`: `X* = ℤ`, roots `±2`, coroots `±1`. -/
def rootDatumSL2 : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := rootSL2
  coroot := corootSL2
  root_coroot_two i := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg, corootSL2_apply, neg_smul, one_smul, LinearMap.neg_apply,
        Module.Dual.eval_apply, LinearMap.id_coe, id_eq, neg_neg]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_neg, corootSL2_apply, neg_smul, one_smul, LinearMap.neg_apply,
        Module.Dual.eval_apply, LinearMap.id_coe, id_eq, neg_neg, Int.zsmul_eq_mul, mul_neg,
        Int.reduceMul, Int.reduceSub, sub_neg_eq_add, Int.reduceAdd, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, corootSL2_apply, rootSL2_apply,
        Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, neg_smul, smul_neg, one_smul,
        Module.Dual.eval_apply, LinearMap.neg_apply, LinearMap.id_coe, id_eq, zsmul_eq_mul,
        Int.cast_ofNat, neg_neg,
        LinearMap.sub_apply, LinearMap.add_apply, sub_neg_eq_add, Module.End.mul_apply,
        Module.End.ofNat_apply, Int.nsmul_eq_mul, Nat.cast_ofNat, mul_one, Int.reduceSub,
        Int.reduceAdd, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The base `Δ = {α}` of `SL₂`. -/
def baseSL2 : rootDatumSL2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp only [rootDatumSL2, Fin.isValue, rootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Int.reduceNeg, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h 1
    simp only [rootDatumSL2, Fin.isValue, corootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Int.reduceNeg, Matrix.cons_val_zero, one_smul, LinearMap.id_coe, id_eq, LinearMap.zero_apply,
      one_ne_zero] at this
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, Fin.zero_eta,
          and_self]⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, rootDatumSL2,
          rootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, and_self]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, Fin.zero_eta,
          and_self]⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by
        simp only [Fin.isValue, Finset.coe_singleton, Set.mem_singleton_iff, rootDatumSL2,
          corootSL2_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Matrix.cons_val_zero,
          one_smul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_smul, neg_neg,
          and_self]⟩)

theorem baseSL2_isPos_zero : baseSL2.IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support
    (show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) from Finset.mem_singleton_self 0)

theorem baseSL2_isPos_iff : ∀ i : Fin 2, baseSL2.IsPos i ↔ i = 0
  | 0 => ⟨fun _ => rfl, fun _ => baseSL2_isPos_zero⟩
  | 1 => ⟨fun h1 => ((RootPairing.Base.IsPos.neg_iff_not baseSL2 0).mp h1
      baseSL2_isPos_zero).elim, fun h => absurd h (by decide)⟩

/-- `2ρ = α = 2` for `SL₂`. -/
theorem twoRho_sl2 : (∑ᶠ (i) (_ : baseSL2.IsPos i), rootDatumSL2.root i) = 2 := by
  classical
  refine (finsum_eq_single _ 0 ?_).trans ?_
  · intro i hi
    rw [finsum_eq_if, if_neg (fun h => hi ((baseSL2_isPos_iff i).1 h))]
  · rw [finsum_eq_if, if_pos ((baseSL2_isPos_iff 0).2 rfl)]
    rfl

/-- For `SL₂` and the regular dominant `λ = α∨/2 = 1 ∈ X_*(T)`, the roots of `U_λ`
(`⟨α, λ⟩ > 0`) sum to `2ρ_G - 2ρ_T = α = 2`. -/
theorem twoRhoUnipotent_sl2 :
    (∑ᶠ (i) (_ : 0 < rootDatumSL2.toLinearMap (rootDatumSL2.root i)
      (LinearMap.id : Module.Dual ℤ ℤ)), rootDatumSL2.root i) = 2 := by
  refine (finsum_eq_single _ 0 ?_).trans ?_
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · rw [finsum_eq_if, if_neg]
      show ¬ (0 : ℤ) < -2
      norm_num
  · rw [finsum_eq_if, if_pos]
    · rfl
    · show (0 : ℤ) < 2
      norm_num

section Degree

variable {O : Type u} [CommRing O] {H : CommAlgCat.{u} O ⥤ GrpCat.{u}} {Ξ κ : Type*}
  [AddCommGroup Ξ] (χ : Ξ → (H ⟶ 𝔾ₘ[O])) (b : Module.Basis κ ℤ Ξ) {A : Type u} [CommRing A]
  [Algebra O A] {ξ : A} {X : Type*} {Ax : X → Type u} [∀ x, CommRing (Ax x)]
  [∀ x, Algebra O (Ax x)] {ξx : ∀ x, Ax x}
  (f : ∀ x, BDivPlus (Ideal.span {ξ}) →ₐ[O] BDivPlus (Ideal.span {ξx x}))
  (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x))

/-- Characterisation: `⟨χ(b i), deg g⟩` is the degree of the unit `χ(b i)(g_x)` at the point `x`. -/
theorem cocenterDegree_apply_basis (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) (i : κ) :
    cocenterDegree χ b f hf g x (b i) =
      Units.relativeDegree (BDivPlus (Ideal.span {ξx x})) (B := BDiv (ξx x))
        (((χ (b i)).app (CommAlgCat.of O (BDiv (ξx x)))).hom
          ((H.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom g)) := by
  rw [cocenterDegree, Module.Basis.constr_basis]

/-- `B⁺ → B → B_x` is `B⁺ → B⁺_x → B_x` on `H`-points. -/
theorem map_bDivMap_map (x : X) (k : H.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) :
    (H.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom ((H.map (ι⁺ O ξ)).hom k) =
      (H.map (ι⁺ O (ξx x))).hom ((H.map (CommAlgCat.ofHom (f x))).hom k) := by
  have hsq : ι⁺ O ξ ≫ CommAlgCat.ofHom (bDivMap (f x) (hf x)) =
      CommAlgCat.ofHom (f x) ≫ ι⁺ O (ξx x) := by
    ext y
    have : IsLocalization.Away (f x (algebraMap A _ ξ)) (BDiv (ξx x)) := by
      rw [hf x]; infer_instance
    show bDivMap (f x) (hf x) (algebraMap _ (BDiv ξ) y) = algebraMap _ (BDiv (ξx x)) (f x y)
    rw [bDivMap, IsLocalization.Away.mapₐ_apply]
    exact IsLocalization.map_eq _ _
  rw [← GrpCat.comp_apply, ← H.map_comp, hsq, H.map_comp, GrpCat.comp_apply]

omit [AddCommGroup Ξ] in
/-- `𝔾ₘ[O]` on morphisms is `Units.map`. -/
theorem gm_map_apply {R S : CommAlgCat.{u} O} (φ : R ⟶ S) (t : (R : Type u)ˣ) :
    ((𝔾ₘ[O]).map φ).hom t = Units.map (φ.hom : R →* S) t :=
  rfl

/-- Characterisation (item 1, `L⁺H`-invariance): `deg (g k) = deg g` for `k` in the image of
`H(B⁺(ξ))`, so `cocenterDegree` is a function on `Gr_{H,Div^d}(S) = LH(S) / L⁺H(S)`. -/
theorem cocenterDegree_mul_map (g : H.obj (CommAlgCat.of O (BDiv ξ)))
    (k : H.obj (CommAlgCat.of O (BDivPlus (Ideal.span {ξ})))) (x : X) :
    cocenterDegree χ b f hf (g * (H.map (ι⁺ O ξ)).hom k) x = cocenterDegree χ b f hf g x := by
  refine b.ext fun i => ?_
  have hnat : ((χ (b i)).app (CommAlgCat.of O (BDiv (ξx x)))).hom
      ((H.map (ι⁺ O (ξx x))).hom ((H.map (CommAlgCat.ofHom (f x))).hom k)) =
      ((𝔾ₘ[O]).map (ι⁺ O (ξx x))).hom
        (((χ (b i)).app _).hom ((H.map (CommAlgCat.ofHom (f x))).hom k)) := by
    rw [← GrpCat.comp_apply, (χ (b i)).naturality, GrpCat.comp_apply]
  rw [cocenterDegree_apply_basis, cocenterDegree_apply_basis, map_mul, map_mul,
    map_bDivMap_map, hnat]
  exact relativeDegree_mul_algebraMap (R := BDivPlus (Ideal.span {ξx x})) (B := BDiv (ξx x))
    (((χ (b i)).app _).hom ((H.map (CommAlgCat.ofHom (bDivMap (f x) (hf x)))).hom g))
    (((χ (b i)).app _).hom ((H.map (CommAlgCat.ofHom (f x))).hom k))

/-- Degenerate case: the base point `1 ∈ LM̄(S)` has degree `0 ∈ X_*(M̄)` at every point. -/
theorem cocenterDegree_one (x : X) :
    cocenterDegree χ b f hf (1 : H.obj (CommAlgCat.of O (BDiv ξ))) x = 0 := by
  refine b.ext fun i => ?_
  rw [cocenterDegree_apply_basis, map_one, map_one, LinearMap.zero_apply]
  exact relativeDegree_one

/-- For `SL₂` (`X*(T) = ℤ`, `2ρ = 2`), `deg = ⟨2ρ, ν⟩ = 2ν` for `ν` the sum of the
relative positions. -/
theorem torusDegree_sl2 (χ : ℤ → (H ⟶ 𝔾ₘ[O])) (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) :
    torusDegree χ (Module.Basis.singleton Unit ℤ) f hf baseSL2 g x =
      2 * cocenterDegree χ (Module.Basis.singleton Unit ℤ) f hf g x 1 := by
  rw [torusDegree, twoRho_sl2]
  have e := (cocenterDegree χ (Module.Basis.singleton Unit ℤ) f hf g x).map_smul (2 : ℤ) (1 : ℤ)
  simp only [smul_eq_mul, mul_one] at e
  exact e

/-- Degenerate case: the base point of `Gr_T` has `deg = 0`. -/
theorem torusDegree_one {ι N : Type*} [AddCommGroup N] {P : RootPairing ι ℤ Ξ N} (bs : P.Base)
    (x : X) : torusDegree χ b f hf bs (1 : H.obj (CommAlgCat.of O (BDiv ξ))) x = 0 := by
  rw [torusDegree, cocenterDegree_one, LinearMap.zero_apply]

/-- For the Borel of `SL₂` (`P = B`, `M = T`, `λ = 1`), `deg_B = ⟨2ρ_G - 2ρ_T, ν⟩ = 2ν`. -/
theorem parabolicDegree_sl2 (χ : ℤ → (H ⟶ 𝔾ₘ[O])) (g : H.obj (CommAlgCat.of O (BDiv ξ)))
    (x : X) :
    parabolicDegree χ (Module.Basis.singleton Unit ℤ) f hf (𝟙 H) χ rootDatumSL2
        (LinearMap.id : Module.Dual ℤ ℤ) LinearMap.id (fun _ => Category.id_comp _)
        (fun _ _ h => h) 2 twoRhoUnipotent_sl2.symm g x =
      2 * cocenterDegree χ (Module.Basis.singleton Unit ℤ) f hf g x 1 := by
  show cocenterDegree χ (Module.Basis.singleton Unit ℤ) f hf g x 2 = _
  have e := (cocenterDegree χ (Module.Basis.singleton Unit ℤ) f hf g x).map_smul (2 : ℤ) (1 : ℤ)
  simp only [smul_eq_mul, mul_one] at e
  exact e

/-- Degenerate case: `deg_P` vanishes at the base point, for any parabolic. -/
theorem parabolicDegree_one {T : CommAlgCat.{u} O ⥤ GrpCat.{u}} (j : T ⟶ H) {ΞT ι N : Type*}
    [AddCommGroup ΞT] [AddCommGroup N] (χT : ΞT → (T ⟶ 𝔾ₘ[O])) (P : RootPairing ι ℤ ΞT N)
    (lam : N) (r : Ξ →ₗ[ℤ] ΞT) (hr : ∀ e, j ≫ χ e = χT (r e)) (hr_inj : Function.Injective r)
    (η : Ξ) (hη : r η = ∑ᶠ (i) (_ : 0 < P.toLinearMap (P.root i) lam), P.root i) (x : X) :
    parabolicDegree χ b f hf j χT P lam r hr hr_inj η hη
      (1 : H.obj (CommAlgCat.of O (BDiv ξ))) x = 0 := by
  rw [parabolicDegree, cocenterDegree_one, LinearMap.zero_apply]

/-- Characterisation (item 3): for `λ = 0` (`P = G`, `M = G`, no root with `⟨α, λ⟩ > 0`) the
pinning forces `η = 0`, so `deg_G = 0` for every `g`. -/
theorem parabolicDegree_lam_zero {T : CommAlgCat.{u} O ⥤ GrpCat.{u}} (j : T ⟶ H)
    {ΞT ι N : Type*} [AddCommGroup ΞT] [AddCommGroup N] (χT : ΞT → (T ⟶ 𝔾ₘ[O]))
    (P : RootPairing ι ℤ ΞT N) (r : Ξ →ₗ[ℤ] ΞT) (hr : ∀ e, j ≫ χ e = χT (r e))
    (hr_inj : Function.Injective r) (η : Ξ)
    (hη : r η = ∑ᶠ (i) (_ : 0 < P.toLinearMap (P.root i) (0 : N)), P.root i)
    (g : H.obj (CommAlgCat.of O (BDiv ξ))) (x : X) :
    parabolicDegree χ b f hf j χT P 0 r hr hr_inj η hη g x = 0 := by
  have h0 : η = 0 := hr_inj (by
    rw [hη, map_zero]
    simp only [map_zero, lt_self_iff_false, finsum_false, finsum_zero])
  show cocenterDegree χ b f hf g x η = 0
  rw [h0, map_zero]

/-- Characterisation: `Gr^ν_{P_λ}` lies in (the image of) `Gr_{P_λ}`. -/
theorem semiInfiniteStratum_subset {G : CommAlgCat.{u} O ⥤ GrpCat.{u}} (lam : 𝔾ₘ[O] ⟶ G)
    (j : H ⟶ G) (hj_inj : ∀ R, Function.Injective (j.app R).hom)
    (hj : ∀ R, (j.app R).hom.range = leviOfCocharacter G lam R) (ν : Module.Dual ℤ Ξ) :
    semiInfiniteStratum lam χ b f hf j hj_inj hj ν ⊆ QuotientGroup.mk ''
      (parabolicOfCocharacter G lam (CommAlgCat.of O (BDiv ξ)) :
        Set (G.obj (CommAlgCat.of O (BDiv ξ)))) := by
  rintro _ ⟨g, ⟨h, m, h1, -, -⟩, rfl⟩
  exact ⟨g, ⟨h, h1⟩, rfl⟩

/-- For `λ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a` (Levi the linear maps, `j = λ`), every
translation has Levi component `lim_{t → 0} (1, t c) = 1`, so lies in the stratum `ν = 0`. -/
theorem translation_mem_semiInfiniteStratum_aff (χ : Ξ → (𝔾ₘ[O] ⟶ 𝔾ₘ[O])) (c : BDiv ξ) :
    (QuotientGroup.mk (translation O (CommAlgCat.of O (BDiv ξ)) c) :
      BeilinsonDrinfeldGrassmannianDiv (affFunctor O) ξ) ∈
      semiInfiniteStratum (affCocharacter O) χ b f hf (affCocharacter O)
        (affCocharacter_injective O) (range_affCocharacter O) 0 := by
  refine ⟨translation O _ c, ⟨translation O (CommAlgCat.of O (Polynomial (BDiv ξ)))
    (Polynomial.X * Polynomial.C c), 1, ?_, ?_, fun x => cocenterDegree_one χ b f hf x⟩, rfl⟩
  · refine Eq.trans ?_
      (orbitMap_aff O (CommAlgCat.of O (BDiv ξ)) (translation O _ c)).symm
    refine Aff.ext (Units.ext ?_) ?_
    · show Polynomial.toLaurentAlg (1 : Polynomial (BDiv ξ)) =
        algebraMap (BDiv ξ) (BDiv ξ)[T;T⁻¹] 1
      rw [map_one, map_one]
    · show Polynomial.toLaurentAlg (Polynomial.X * Polynomial.C c) =
        T 1 * algebraMap (BDiv ξ) (BDiv ξ)[T;T⁻¹] c
      rw [Polynomial.toLaurentAlg_apply, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        C_eq_algebraMap]
  · rw [map_one]
    refine Aff.ext ?_ ?_
    · show Units.map _ (1 : (Polynomial (BDiv ξ))ˣ) = 1
      exact map_one _
    · show Polynomial.aeval (0 : BDiv ξ) (Polynomial.X * Polynomial.C c) = 0
      simp only [Polynomial.X_mul_C, Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero]

/-- Test (exclusion): for `X` nonempty and `ν ≠ 0`, no translation lies in the stratum of `ν`.
A representative of its class is `g = (1, c) k` with `k ∈ L⁺G`, whose Levi component is the linear
part of `k`, a unit of `B⁺`, of degree `0`. -/
theorem translation_not_mem_semiInfiniteStratum_aff [Nonempty X] (χ : Ξ → (𝔾ₘ[O] ⟶ 𝔾ₘ[O]))
    (ν : Module.Dual ℤ Ξ) (hν : ν ≠ 0) (c : BDiv ξ) :
    (QuotientGroup.mk (translation O (CommAlgCat.of O (BDiv ξ)) c) :
      BeilinsonDrinfeldGrassmannianDiv (affFunctor O) ξ) ∉
      semiInfiniteStratum (affCocharacter O) χ b f hf (affCocharacter O)
        (affCocharacter_injective O) (range_affCocharacter O) ν := by
  rintro ⟨g, ⟨h, m, h1, h2, h3⟩, hg⟩
  obtain ⟨k, hk⟩ := QuotientGroup.eq.1 hg
  have hga : (g : Aff (BDiv ξ)).a =
      Units.map (algebraMap (BDivPlus (Ideal.span {ξ})) (BDiv ξ) : _ →* BDiv ξ)
        ((k : Aff (BDivPlus (Ideal.span {ξ}))).a⁻¹) := by
    have e := congrArg Aff.a hk
    change Units.map (algebraMap (BDivPlus (Ideal.span {ξ})) (BDiv ξ) : _ →* BDiv ξ)
      (k : Aff (BDivPlus (Ideal.span {ξ}))).a = (g : Aff (BDiv ξ)).a⁻¹ * 1 at e
    rw [mul_one] at e
    rw [map_inv, e, inv_inv]
  have hm : m = (g : Aff (BDiv ξ)).a := by
    have e1 := congrArg (fun y : Aff (BDiv ξ)[T;T⁻¹] => (y.a : (BDiv ξ)[T;T⁻¹]))
      (h1.trans (orbitMap_aff O (CommAlgCat.of O (BDiv ξ)) g))
    change Polynomial.toLaurent ((h : Aff (Polynomial (BDiv ξ))).a : Polynomial (BDiv ξ)) =
      algebraMap (BDiv ξ) (BDiv ξ)[T;T⁻¹] ((g : Aff (BDiv ξ)).a : BDiv ξ) at e1
    rw [← C_eq_algebraMap, ← Polynomial.toLaurent_C] at e1
    have e2 := congrArg (fun y : Aff (BDiv ξ) => (y.a : BDiv ξ)) h2
    change Polynomial.aeval (0 : BDiv ξ) ((h : Aff (Polynomial (BDiv ξ))).a : Polynomial (BDiv ξ))
      = Units.val (show (BDiv ξ)ˣ from m) at e2
    rw [Polynomial.toLaurent_injective e1, Polynomial.aeval_C] at e2
    exact Units.ext (e2.symm.trans rfl)
  have h0 : cocenterDegree χ b f hf m (Classical.arbitrary X) = 0 := by
    rw [hm, hga, ← one_mul (Units.map _ _)]
    exact (cocenterDegree_mul_map χ b f hf 1 _ _).trans (cocenterDegree_one χ b f hf _)
  exact hν ((h3 _).symm.trans h0)

end Degree

section Orbit

variable {O : Type u} [CommRing O] {A : Type u} [CommRing A] [Algebra O A] {Λ : Type*}

/-- Characterisation: the base point `[ν]` (library sign `ν(ξ)⁻¹`) lies in `S_ν = LU·[ν]`. -/
theorem schubertSection_mem_semiInfiniteOrbitDiv {G : CommAlgCat.{u} O ⥤ GrpCat.{u}}
    (lam : 𝔾ₘ[O] ⟶ G) (ι : Λ → (𝔾ₘ[O] ⟶ G)) (ν : Λ) (ξ : A) :
    schubertSection G ι ν ξ ∈ semiInfiniteOrbitDiv G lam ι ν ξ :=
  ⟨1, one_mem _, congrArg QuotientGroup.mk (one_mul _).symm⟩

/-- On `𝔾_m ⋉ 𝔾_a` with `λ(t) = (t, 0)`, `S_ν` contains every translate `(1, c) · [ν]`:
`U_λ` is the whole `𝔾_a`, not only `1`. -/
theorem translation_mul_mem_semiInfiniteOrbitDiv_aff (ι : Λ → (𝔾ₘ[O] ⟶ affFunctor O)) (ν : Λ)
    (ξ : A) (c : BDiv ξ) :
    (QuotientGroup.mk (translation O (CommAlgCat.of O (BDiv ξ)) c *
        (cocharacterAt (affFunctor O) ι ν ξ)⁻¹) :
      BeilinsonDrinfeldGrassmannianDiv (affFunctor O) ξ) ∈
      semiInfiniteOrbitDiv (affFunctor O) (affCocharacter O) ι ν ξ :=
  ⟨_, translation_mem_unipotentRadical_aff O _ c, rfl⟩

/-- On `𝔾_m ⋉ 𝔾_a` with `λ(t) = (t, 0)`, every element of `U_λ` has linear part `1`. -/
theorem unipotentRadical_aff_a {R : CommAlgCat.{u} O} {v : (affFunctor O).obj R}
    (hv : v ∈ unipotentRadicalOfCocharacter (affFunctor O) (affCocharacter O) R) :
    (v : Aff R).a = 1 := by
  obtain ⟨h, hker, heq⟩ := hv
  replace heq := heq.trans (orbitMap_aff O R v)
  have h1 : Polynomial.toLaurent ((Aff.a (h : Aff (Polynomial R)) : Polynomial R)) =
      Polynomial.toLaurent (Polynomial.C ((v : Aff R).a : R)) := by
    rw [Polynomial.toLaurent_C, C_eq_algebraMap]
    exact congrArg (fun y : Aff R[T;T⁻¹] => (y.a : R[T;T⁻¹])) heq
  have h3 : Polynomial.aeval (0 : R) ((Aff.a (h : Aff (Polynomial R)) : Polynomial R)) = 1 :=
    congrArg (fun y : Aff R => (y.a : R)) (MonoidHom.mem_ker.1 hker)
  rw [Polynomial.toLaurent_injective h1, Polynomial.aeval_C] at h3
  exact Units.ext h3

/-- Test (exclusion): over `O = A = ℤ`, `ξ = 2` (`B⁺ = ℤ₂`, `B = ℚ₂`), with `λ = ν = (t ↦ (t, 0))`
on `𝔾_m ⋉ 𝔾_a`, the base point `1 · L⁺G` of `Gr` is not in `S_ν = LU_λ · ν(ξ)⁻¹`: a representative
`v ν(ξ)⁻¹`, `v ∈ U_λ`, has linear part `ξ⁻¹`, which is not the image of a unit of `ℤ₂`. -/
theorem one_not_mem_semiInfiniteOrbitDiv_aff :
    (QuotientGroup.mk 1 : BeilinsonDrinfeldGrassmannianDiv (affFunctor ℤ) (2 : ℤ)) ∉
      semiInfiniteOrbitDiv (affFunctor ℤ) (affCocharacter ℤ)
        (fun _ : Unit => affCocharacter ℤ) () (2 : ℤ) := by
  rintro ⟨v, hv, hy⟩
  obtain ⟨k, hk⟩ := QuotientGroup.eq.1 hy
  have e := congrArg Aff.a hk
  change Units.map (algebraMap (BDivPlus (Ideal.span {(2 : ℤ)})) (BDiv (2 : ℤ))).toMonoidHom
      (k : Aff (BDivPlus (Ideal.span {(2 : ℤ)}))).a =
    (1 : (BDiv (2 : ℤ))ˣ)⁻¹ * ((v : Aff (BDiv (2 : ℤ))).a * (HeckeSanity.ξU 2)⁻¹) at e
  rw [unipotentRadical_aff_a hv, inv_one, one_mul, one_mul] at e
  refine HeckeSanity.map_ne_zpow 2 rfl (k : Aff (BDivPlus (Ideal.span {(2 : ℤ)}))).a⁻¹ 1
    one_ne_zero ?_
  rw [map_inv, e, inv_inv, zpow_one]

end Orbit

section Field

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
  (R : CommAlgCat.{u} k)

variable (k) in
/-- The natural iso `𝔾ₘ[k] ≅ Res_{k/k} 𝔾_m`, `Sˣ ≅ (k ⊗[k] S)ˣ`, `s ↦ 1 ⊗ s`, the units of
`(Algebra.TensorProduct.lid k S).symm`. -/
def gmIsoWeilRestrictionGm :
    𝔾ₘ[k] ≅ AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat :=
  NatIso.ofComponents
    (fun S => MulEquiv.toGrpIso
      (Units.mapEquiv (Algebra.TensorProduct.lid k S).symm.toMulEquiv))
    (fun {S S'} φ => by
      ext t
      exact Units.ext rfl)

/-- The orbit map of `λ = µ ∘ (𝔾ₘ[k] ≅ Res_{k/k} 𝔾_m)` is that of `µ`. -/
theorem cocharacterOrbitMap_eq_cocharacterConj :
    cocharacterOrbitMap G ((gmIsoWeilRestrictionGm k).hom ≫ μ) R = cocharacterConj μ R :=
  rfl

/-- Characterisation (row 3): over a field, `parabolicOfCocharacter` is the library's
`cocharacterParabolic` through `𝔾ₘ[k] ≅ Res_{k/k} 𝔾_m`. -/
theorem parabolicOfCocharacter_eq_cocharacterParabolic :
    parabolicOfCocharacter G ((gmIsoWeilRestrictionGm k).hom ≫ μ) R =
      cocharacterParabolic μ R := by
  rw [parabolicOfCocharacter, cocharacterParabolic, cocharacterOrbitMap_eq_cocharacterConj]

/-- Characterisation (row 3): over a field, `leviOfCocharacter` is the library's `cocharacterLevi`
through `𝔾ₘ[k] ≅ Res_{k/k} 𝔾_m`: `t ∈ Sˣ` and `t' ∈ (k ⊗[k] S)ˣ` correspond bijectively. -/
theorem leviOfCocharacter_eq_cocharacterLevi :
    leviOfCocharacter G ((gmIsoWeilRestrictionGm k).hom ≫ μ) R = cocharacterLevi μ R := by
  ext g
  constructor
  · intro hg S φ t
    have e : ((gmIsoWeilRestrictionGm k).hom.app S).hom
        (((gmIsoWeilRestrictionGm k).inv.app S).hom t) = t := by
      exact congrArg (fun ψ => GrpCat.Hom.hom ψ t) ((gmIsoWeilRestrictionGm k).inv_hom_id_app S)
    have := hg S φ (((gmIsoWeilRestrictionGm k).inv.app S).hom t)
    rwa [NatTrans.comp_app, GrpCat.comp_apply, e] at this
  · intro hg S φ t
    exact hg S φ _

end Field

end BeilinsonDrinfeldSemiInfiniteSanity
