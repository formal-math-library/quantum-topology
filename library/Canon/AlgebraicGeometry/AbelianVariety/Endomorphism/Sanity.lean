import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Star.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComplexConjugate

universe u v w

namespace AlgebraicGeometry.IsogenyCategory.Sanity

variable {K : Type u} [Field K] {R : Type v} [CommRing R]

/-- The zero abelian variety `Spec K` (the unit group scheme over `K`), an object. -/
noncomputable def zero (K : Type u) [Field K] (R : Type v) [CommRing R] : IsogenyCategory K R where
  toOver := 𝟙_ (Over (Spec (.of K)))
  isProper := by change IsProper (𝟙 _); infer_instance
  geometricallyIntegral := by
    rw [geometricallyIntegral_iff, geometrically]
    intro L _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso (inst := inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
    have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint L)⟩
    exact isIntegral_of_isOpenImmersion snd

/-- Degenerate case: the zero abelian variety is terminal, `Hom_R(A, 0) = 0`. -/
theorem subsingleton_hom_zero (A : IsogenyCategory K R) : Subsingleton (A ⟶ zero K R) := by
  have hM : ∀ m : HomGroup A.toOver (zero K R).toOver, m = 0 := fun m =>
    HomGroup.ext (CartesianMonoidalCategory.toUnit_unique _ _)
  have h0 : ∀ t : R ⊗[ℤ] HomGroup A.toOver (zero K R).toOver, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [hM m, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun f g => (h0 f).trans (h0 g).symm⟩

/-- Degenerate case: the zero abelian variety `Spec K` (structure map an isomorphism) is an
object; the object is built here, not through `zero`. -/
theorem exists_isIso_toOver_hom (K : Type u) [Field K] (R : Type v) [CommRing R] :
    ∃ A : IsogenyCategory K R, IsIso A.toOver.hom :=
  ⟨{ toOver := 𝟙_ (Over (Spec (.of K)))
     isProper := by change IsProper (𝟙 _); infer_instance
     geometricallyIntegral := by
      rw [geometricallyIntegral_iff, geometrically]
      intro L _ y Z fst snd h
      have : IsIso snd :=
        h.isIso_snd_of_isIso (inst := inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
      have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint L)⟩
      exact isIntegral_of_isOpenImmersion snd },
    by change IsIso (𝟙 _); infer_instance⟩

/-- Agreement: every object is an abelian variety in the sense of the library's
`IsAbelianVariety` (a proper, connected group variety; `Canon.AlgebraicGeometry.AbelianVariety.
GroupVariety`). -/
theorem isAbelianVariety_toOver (A : IsogenyCategory K R) : IsAbelianVariety A.toOver where
  connectedSpace := by
    have : IrreducibleSpace A.toOver.left :=
      GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := A.toOver.hom)
    infer_instance

/-- Agreement: `Hom(A, A)` is the library's `End(A)` of
`Canon.AlgebraicGeometry.AbelianVariety.Isogeny`, `homSubgroup A A = endHomSubgroup A`. -/
theorem homSubgroup_self_eq_endHomSubgroup (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : homSubgroup A A = endHomSubgroup A :=
  rfl

section GrpHom

open scoped MonObj

/-- `Hom(A, B)` is Mathlib's commutative group of morphisms `Grp.mk A ⟶ Grp.mk B` of group
objects (`CategoryTheory.Hom.commGroup`), written additively: `f ↦ Grp.ofHom f.hom`. -/
noncomputable def homGroupAddEquivGrpHom (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B]
    [IsCommMonObj B] : HomGroup A B ≃+ Additive (Grp.mk A ⟶ Grp.mk B) where
  toFun f := Additive.ofMul (Grp.ofHom f.hom)
  invFun g := HomGroup.mk (Additive.toMul g).hom.hom
  left_inv _ := HomGroup.ext rfl
  right_inv _ := Grp.hom_ext _ _ rfl
  map_add' _ _ := Grp.hom_ext _ _ rfl

/-- The equivalence `homGroupAddEquivGrpHom` keeps the underlying morphism `A ⟶ B`. -/
theorem homGroupAddEquivGrpHom_hom_hom (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B]
    [IsCommMonObj B] (f : HomGroup A B) :
    (Additive.toMul (homGroupAddEquivGrpHom A B f)).hom.hom = f.hom :=
  rfl

/-- Agreement: `Hom(A, B) ≃+ Additive (Grp.mk A ⟶ Grp.mk B)` (Mathlib's pointwise group of
`Grp` morphisms), compatibly with `HomGroup.hom` and the underlying morphism. -/
theorem exists_homGroup_addEquiv_grpHom (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B]
    [IsCommMonObj B] : ∃ e : HomGroup A B ≃+ Additive (Grp.mk A ⟶ Grp.mk B),
      ∀ f, (Additive.toMul (e f)).hom.hom = f.hom :=
  ⟨homGroupAddEquivGrpHom A B, homGroupAddEquivGrpHom_hom_hom A B⟩

end GrpHom

/-- Characterisation: up to `ℚ`-isogeny, `n • 𝟙_A` is an isogeny (an isomorphism) for `n ≠ 0`. -/
theorem isIso_smul_id_rat (A : IsogenyCategory K ℚ) (n : ℚ) (hn : n ≠ 0) : IsIso (n • 𝟙 A) :=
  ⟨⟨n⁻¹ • 𝟙 A, by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hn,
        one_smul],
    by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, inv_mul_cancel₀ hn,
        one_smul]⟩⟩

/-- Agreement: an isomorphism of group schemes `e : A ≅ B` gives an `R`-isogeny `1 ⊗ e`. -/
theorem isIso_tmul_of_iso (A B : IsogenyCategory K R) (e : A.toOver ≅ B.toOver) [IsMonHom e.hom]
    [IsMonHom e.inv] : IsIso (X := A) (Y := B) ((1 : R) ⊗ₜ[ℤ] HomGroup.mk e.hom) := by
  refine ⟨⟨(1 : R) ⊗ₜ[ℤ] HomGroup.mk e.inv, ?_, ?_⟩⟩
  · change compR _ _ = (1 : R) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)
    rw [compR_tmul, mul_one]
    exact congrArg ((1 : R) ⊗ₜ[ℤ] ·) (HomGroup.ext e.hom_inv_id)
  · change compR _ _ = (1 : R) ⊗ₜ[ℤ] HomGroup.mk (𝟙 B.toOver)
    rw [compR_tmul, mul_one]
    exact congrArg ((1 : R) ⊗ₜ[ℤ] ·) (HomGroup.ext e.inv_hom_id)

/-- Degenerate witness: the zero abelian variety `Spec ℚ`, an object up to `ℚ`-isogeny. -/
noncomputable def zeroRat : IsogenyCategory ℚ ℚ :=
  zero ℚ ℚ

end AlgebraicGeometry.IsogenyCategory.Sanity

namespace AlgebraicGeometry.BAbelianVariety.Sanity

variable {K : Type u} [Field K] {R : Type v} [CommRing R] {B : Type w} [Ring B] [Algebra ℚ B]

/-- Every morphism commutes with the images of the integers under unital ring maps
`ℚ → End`. -/
theorem intCast_action_comp {X Y : IsogenyCategory K R} (a : ℚ →+* End X) (c : ℚ →+* End Y)
    (f : X ⟶ Y) (k : ℤ) : a (k : ℚ) ≫ f = f ≫ c (k : ℚ) := by
  have h := AddMonoidHom.ext_int
    (f := (Preadditive.rightComp X f).comp (a.toAddMonoidHom.comp (Int.castAddHom ℚ)))
    (g := (Preadditive.leftComp Y f).comp (c.toAddMonoidHom.comp (Int.castAddHom ℚ)))
    (by
      change a ((1 : ℤ) : ℚ) ≫ f = f ≫ c ((1 : ℤ) : ℚ)
      rw [Int.cast_one, map_one, map_one, End.one_def, End.one_def, Category.id_comp,
        Category.comp_id])
  exact DFunLike.congr_fun h k

/-- Degenerate witness: `ℚ` acting on the zero abelian variety over `ℚ` (its endomorphism ring is
the zero ring, the target of every unital ring map). -/
noncomputable def zeroRat : BAbelianVariety ℚ ℚ ℚ :=
  haveI : Subsingleton (End (IsogenyCategory.Sanity.zeroRat)) :=
    IsogenyCategory.Sanity.subsingleton_hom_zero _
  { toObj := IsogenyCategory.Sanity.zeroRat
    action :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _ } }

end AlgebraicGeometry.BAbelianVariety.Sanity

namespace NumberField.Sanity

/-- The point `z ⊗ 1 ∈ (ℂ ⊗_ℚ ℚ)ˣ` of a unit `z ∈ ℂˣ`. -/
noncomputable def incL (z : ℂˣ) : (ℂ ⊗[ℚ] ℚ)ˣ :=
  Units.map ((Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℚ] ℂ ⊗[ℚ] ℚ) : ℂ →* ℂ ⊗[ℚ] ℚ) z

/-- For `F = ℂ`, `x ∈ T(ℚ)` iff `x x*` is a nonzero rational under `ℂ ⊗_ℚ ℚ ≅ ℂ`. -/
theorem mem_cmTorusPoints_iff (x : (ℂ ⊗[ℚ] ℚ)ˣ) : x ∈ cmTorusPoints ℂ ℚ ↔
    ∃ q : ℚˣ, Algebra.TensorProduct.rid ℚ ℚ ℂ ((x : ℂ ⊗[ℚ] ℚ) * tensorStar ℂ ℚ x) = (q : ℚ) := by
  have ha : ∀ r : ℚ, Algebra.TensorProduct.rid ℚ ℚ ℂ (Algebra.TensorProduct.includeRight r) =
      (r : ℂ) := fun r => by
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.rid_tmul,
      Rat.smul_one_eq_cast]
  rw [cmTorusPoints, Subgroup.mem_comap, MonoidHom.mem_range]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← ha]
    exact congrArg (fun y : (ℂ ⊗[ℚ] ℚ)ˣ => Algebra.TensorProduct.rid ℚ ℚ ℂ (y : ℂ ⊗[ℚ] ℚ)) hr.symm
  · rintro ⟨q, hq⟩
    refine ⟨q, Units.ext ((Algebra.TensorProduct.rid ℚ ℚ ℂ).injective ?_)⟩
    rw [← ha] at hq
    exact hq.symm

/-- `2 ∈ T(ℚ)` for `F = ℂ`: `2 · 2* = 4 ∈ ℚˣ` (not a norm-one condition). -/
theorem two_mem_cmTorusPoints : incL (Units.mk0 2 two_ne_zero) ∈ cmTorusPoints ℂ ℚ := by
  rw [mem_cmTorusPoints_iff]
  refine ⟨Units.mk0 4 (by norm_num), ?_⟩
  norm_num [incL, tensorStar, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.rid_tmul, map_ofNat]

/-- `1 + i ∈ T(ℚ)` for `F = ℂ`: `(1 + i)(1 - i) = 2`, while `(1 + i)² = 2i ∉ ℚ`. -/
theorem one_add_I_mem_cmTorusPoints :
    incL (Units.mk0 (1 + Complex.I) (fun h => by simpa using congrArg Complex.im h)) ∈
      cmTorusPoints ℂ ℚ := by
  rw [mem_cmTorusPoints_iff]
  refine ⟨Units.mk0 2 two_ne_zero, ?_⟩
  norm_num [incL, tensorStar, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.rid_tmul, Complex.ext_iff]

/-- Non-instance: `1 + √2 ∉ T(ℚ)` for `F = ℂ`, as `(1 + √2)² = 3 + 2√2 ∉ ℚ`. -/
theorem one_add_sqrt_two_not_mem_cmTorusPoints :
    incL (Units.mk0 ((1 + Real.sqrt 2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (by positivity))) ∉
      cmTorusPoints ℂ ℚ := by
  rw [mem_cmTorusPoints_iff]
  rintro ⟨q, hq⟩
  have h : ((1 + Real.sqrt 2) * (1 + Real.sqrt 2) : ℝ) = ((q : ℚ) : ℝ) := by
    have := congrArg Complex.re hq
    simpa [incL, tensorStar, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.rid_tmul] using this
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact irrational_sqrt_two ⟨((q : ℚ) - 3) / 2, by
    push_cast; linear_combination (-1 / 2 : ℝ) * h + (1 / 2 : ℝ) * hs⟩

/-- `ℚ(i)`, a CM field, with complex conjugation as its involution. -/
abbrev QI : Type := QuadraticAlgebra ℚ (-1) 0

/-- Degenerate case: for `F = ℚ` with the trivial involution, `T = 𝔾_m`, so `T(ℚ)` is all of
`(ℚ ⊗_ℚ ℚ)ˣ`. -/
theorem cmTorusPoints_rat_eq_top : cmTorusPoints ℚ ℚ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hy : ∀ y : ℚ ⊗[ℚ] ℚ, y = 1 ⊗ₜ[ℚ] (Algebra.TensorProduct.lid ℚ ℚ y) := fun y =>
    (Algebra.TensorProduct.lid ℚ ℚ).injective (by simp)
  rw [cmTorusPoints, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨(x.isUnit.map (Algebra.TensorProduct.lid ℚ ℚ)).unit ^ 2, Units.ext ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, MonoidHom.mul_apply, MonoidHom.id_apply,
    Units.val_mul, Algebra.TensorProduct.includeRight_apply, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec]
  conv_rhs => rw [hy (x : ℚ ⊗[ℚ] ℚ)]
  rw [tensorStar, Algebra.TensorProduct.map_tmul]
  change _ = _ * ((starRingEnd ℚ) 1 ⊗ₜ[ℚ] _)
  rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sq]
  rfl

/-- The point `(1 + i) ⊗ 1 ∈ (ℚ(i) ⊗_ℚ ℚ)ˣ` (inverse `(1 - i) / 2 ⊗ 1`). -/
noncomputable def oneAddIQI : (QI ⊗[ℚ] ℚ)ˣ :=
  Units.map ((Algebra.TensorProduct.includeLeft : QI →ₐ[ℚ] QI ⊗[ℚ] ℚ) : QI →* QI ⊗[ℚ] ℚ)
    ⟨⟨1, 1⟩, ⟨1 / 2, -1 / 2⟩,
      by ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num,
      by ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num⟩

/-- Instance at a CM field: for `F = ℚ(i)` with complex conjugation, `(1 + i) ⊗ 1 ∈ T(ℚ)`, as
`(1 + i)(1 - i) = 2 ∈ ℚˣ` (while `(1 + i)² = 2i ∉ ℚ`). -/
theorem oneAddIQI_mem_cmTorusPoints : oneAddIQI ∈ cmTorusPoints QI ℚ := by
  rw [cmTorusPoints, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨Units.mk0 2 two_ne_zero, Units.ext ?_⟩
  have h : (⟨1, 1⟩ : QI) * star (⟨1, 1⟩ : QI) = algebraMap ℚ QI 2 := by
    ext <;> norm_num
  simp only [oneAddIQI, Units.coe_map, MonoidHom.coe_coe, MonoidHom.mul_apply, MonoidHom.id_apply,
    Units.val_mul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, tensorStar, Algebra.TensorProduct.map_tmul,
    Units.val_mk0, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  change (1 : QI) ⊗ₜ[ℚ] (2 : ℚ) = ((⟨1, 1⟩ : QI) * star (⟨1, 1⟩ : QI)) ⊗ₜ[ℚ] (1 : ℚ)
  rw [h, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- `ℚ(i)` as a module over `ℚ ⊗_ℚ ℚ(i)`, through `ℚ ⊗_ℚ ℚ(i) ≅ ℚ(i)`. -/
noncomputable instance : Module (ℚ ⊗[ℚ] QI) QI :=
  Module.compHom QI (Algebra.TensorProduct.lid ℚ QI : ℚ ⊗[ℚ] QI →+* QI)

/-- The `ℚ`- and `ℚ ⊗_ℚ ℚ(i)`-actions on `ℚ(i)` are compatible. -/
instance : IsScalarTower ℚ (ℚ ⊗[ℚ] QI) QI where
  smul_assoc q t v := by
    change Algebra.TensorProduct.lid ℚ QI (q • t) * v = q • (Algebra.TensorProduct.lid ℚ QI t * v)
    rw [map_smul, smul_mul_assoc]

/-- The form `ψ(v, w) = Im(v̄ w)` on `ℚ(i)`. -/
def imForm : LinearMap.BilinForm ℚ QI :=
  LinearMap.mk₂ ℚ (fun v w => v.re * w.im - v.im * w.re)
    (fun _ _ _ => by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
    (fun _ _ _ => by
      simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
    (fun _ _ _ => by
      simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]; ring)

/-- Instance: `(ℚ(i), Im(v̄ w))` is a symplectic space with CM by `ℚ(i)` over `ℚ`. -/
theorem isSymplecticCMSpace_imForm : IsSymplecticCMSpace QI imForm where
  isAlt v := by change v.re * v.im - v.im * v.re = 0; ring
  nondegenerate := by
    refine And.intro (fun v hv => ?_) (fun w hw => ?_)
    · have h1 : v.re * 0 - v.im * 1 = 0 := hv ⟨1, 0⟩
      have h2 : v.re * 1 - v.im * 0 = 0 := hv ⟨0, 1⟩
      ext <;> simp <;> linarith
    · have h1 : 1 * w.im - 0 * w.re = 0 := hw ⟨1, 0⟩
      have h2 : 0 * w.im - 1 * w.re = 0 := hw ⟨0, 1⟩
      ext <;> simp <;> linarith
  apply_smul_left x v w := by
    change imForm (Algebra.TensorProduct.lid ℚ QI ((1 : ℚ) ⊗ₜ x) * v) w =
      imForm v (Algebra.TensorProduct.lid ℚ QI ((1 : ℚ) ⊗ₜ star x) * w)
    rw [Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul, one_smul]
    change (x * v).re * w.im - (x * v).im * w.re = v.re * (star x * w).im - v.im * (star x * w).re
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    ring
  free_rank_one := ⟨
    { toFun := (Algebra.TensorProduct.lid ℚ QI).symm
      invFun := Algebra.TensorProduct.lid ℚ QI
      map_add' := map_add _
      map_smul' := fun t v => by
        change (Algebra.TensorProduct.lid ℚ QI).symm (Algebra.TensorProduct.lid ℚ QI t * v) =
          t * (Algebra.TensorProduct.lid ℚ QI).symm v
        rw [map_mul, AlgEquiv.symm_apply_apply]
      left_inv := (Algebra.TensorProduct.lid ℚ QI).apply_symm_apply
      right_inv := (Algebra.TensorProduct.lid ℚ QI).symm_apply_apply }⟩

/-- Non-instance: the zero form on `ℚ(i)` is not symplectic (it is degenerate). -/
theorem not_isSymplecticCMSpace_zero : ¬ IsSymplecticCMSpace QI (0 : LinearMap.BilinForm ℚ QI) :=
  fun h => one_ne_zero (h.nondegenerate.1 1 fun _ => rfl)

/-- Non-instance: there is no symplectic space with CM by `ℚ` over `ℚ` (rank one over
`ℚ ⊗ ℚ` is dimension one, where alternating forms vanish). -/
theorem not_isSymplecticCMSpace_rat {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module (ℚ ⊗[ℚ] ℚ) V] [IsScalarTower ℚ (ℚ ⊗[ℚ] ℚ) V] (ψ : LinearMap.BilinForm ℚ V) :
    ¬ IsSymplecticCMSpace ℚ ψ := by
  rintro ⟨halt, hnd, -, ⟨e⟩⟩
  have hv : ∀ w : V, w = Algebra.TensorProduct.lid ℚ ℚ (e w) • e.symm 1 := by
    intro w
    have h1 : e w = Algebra.TensorProduct.lid ℚ ℚ (e w) • (1 : ℚ ⊗[ℚ] ℚ) := by
      apply (Algebra.TensorProduct.lid ℚ ℚ).injective
      rw [map_smul, map_one, smul_eq_mul, mul_one]
    conv_lhs => rw [← e.symm_apply_apply w, h1]
    exact e.symm.toLinearMap.map_smul_of_tower _ _
  have h0 : e.symm 1 = 0 := hnd.1 _ fun w => by
    rw [hv w, LinearMap.map_smul, halt (e.symm 1), smul_zero]
  have h1 : (1 : ℚ ⊗[ℚ] ℚ) = 0 := by simpa using congrArg e h0
  have h2 := congrArg (Algebra.TensorProduct.lid ℚ ℚ) h1
  simp at h2

/-- Rescaling the form by `c ∈ Eˣ` gives an isomorphic space: the identity is an isomorphism
`(V, ψ) → (V, cψ)`. -/
theorem nonempty_iso_smul {E V : Type*} [Field E] [Algebra ℚ E] [AddCommGroup V] [Module E V]
    (F : Type) [CommRing F] [Algebra ℚ F] [Module (E ⊗[ℚ] F) V] [IsScalarTower E (E ⊗[ℚ] F) V]
    (ψ : LinearMap.BilinForm E V) (c : Eˣ) : Nonempty (SymplecticCMSpaceIso F ψ ((c : E) • ψ)) :=
  ⟨⟨LinearEquiv.refl _ _, c, fun _ _ => rfl⟩⟩

/-- Non-instance: no isomorphism carries `Im(v̄ w)` on `ℚ(i)` to the zero form (the scalar is a
unit). -/
theorem not_nonempty_iso_zero :
    ¬ Nonempty (SymplecticCMSpaceIso QI imForm (0 : LinearMap.BilinForm ℚ QI)) := by
  rintro ⟨f, c, hc⟩
  have h := hc ⟨1, 0⟩ ⟨0, 1⟩
  change (0 : ℚ) = c * (1 * 1 - 0 * 0) at h
  exact c.ne_zero (by simpa using h.symm)

/-- Instance: multiplication by `1 + i` is an automorphism of `(ℚ(i), Im(v̄ w))` with CM by
`ℚ(i)`, carrying the form to `(1 + i)(1 - i) = 2` times itself (inverse: multiplication by
`(1 - i) / 2`). -/
noncomputable def isoMulOneAddI : SymplecticCMSpaceIso QI imForm imForm where
  toLinearEquiv :=
    { toFun := fun v => (⟨1, 1⟩ : QI) * v
      invFun := fun v => (⟨1 / 2, -1 / 2⟩ : QI) * v
      map_add' := fun v w => mul_add _ v w
      map_smul' := fun t v => by
        change (⟨1, 1⟩ : QI) * (Algebra.TensorProduct.lid ℚ QI t * v) =
          Algebra.TensorProduct.lid ℚ QI t * ((⟨1, 1⟩ : QI) * v)
        exact mul_left_comm _ _ _
      left_inv := fun v => by
        change (⟨1 / 2, -1 / 2⟩ : QI) * ((⟨1, 1⟩ : QI) * v) = v
        rw [← mul_assoc]
        ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
      right_inv := fun v => by
        change (⟨1, 1⟩ : QI) * ((⟨1 / 2, -1 / 2⟩ : QI) * v) = v
        rw [← mul_assoc]
        ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring }
  exists_scalar := ⟨Units.mk0 2 two_ne_zero, fun v w => by
    change ((⟨1, 1⟩ : QI) * v).re * ((⟨1, 1⟩ : QI) * w).im -
      ((⟨1, 1⟩ : QI) * v).im * ((⟨1, 1⟩ : QI) * w).re = 2 * (v.re * w.im - v.im * w.re)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring⟩

end NumberField.Sanity

namespace AlgebraicGeometry.BAbelianVariety.Sanity

/-- `ℤ` is not a `ℚ`-algebra (the image of `1 / 2` would invert `2` in `ℤ`). -/
theorem isEmpty_algebra_rat_int : IsEmpty (Algebra ℚ ℤ) := by
  refine ⟨fun inst => ?_⟩
  have h := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : ℚ) ≠ 0)).map (algebraMap ℚ ℤ)
  rw [map_ofNat] at h
  rcases Int.isUnit_iff.1 h with h | h <;> omega

/-- The localization `ℤ_(p)` of `ℤ` at a prime `p` is not a `ℚ`-algebra (the image of
`1 / p` would invert `p`, which lies in the maximal ideal). -/
theorem isEmpty_algebra_rat_localization (p : ℕ) [Fact p.Prime]
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    IsEmpty (Algebra ℚ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) := by
  refine ⟨fun inst => ?_⟩
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := (isUnit_iff_ne_zero.2 hp).map
    (algebraMap ℚ (Localization.AtPrime (Ideal.span {(p : ℤ)})))
  have e : (p : Localization.AtPrime (Ideal.span {(p : ℤ)})) =
      algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ) :=
    (map_natCast _ p).symm
  rw [map_natCast, e, IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {(p : ℤ)})] at h
  exact h (Ideal.mem_span_singleton_self _)

/-- A `B`-abelian variety up to
`ℤ`-isogeny is given relative to a `ℚ`-algebra structure on `ℤ`, and there is none; so the
degenerate objects at `R = ℤ` (where `ℚ → End(A)` made `2` invertible)
are shut out. Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
theorem isEmpty_of_algebra_int (inst : Algebra ℚ ℤ) :
    IsEmpty (@BAbelianVariety ℚ _ ℤ _ inst ℚ _ _) :=
  (isEmpty_algebra_rat_int.false inst).elim

/-- Separating example at `ℤ_(p)`: a `B`-abelian variety up to `ℤ_(p)`-isogeny is given relative to
a `ℚ`-algebra structure on `ℤ_(p)`, and there is none.
Catalogue: nt-def-abelian-variety-with-endomorphisms-by-an-algebra. -/
theorem isEmpty_of_algebra_localization (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsPrime]
    (inst : Algebra ℚ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) :
    IsEmpty (@BAbelianVariety ℚ _ (Localization.AtPrime (Ideal.span {(p : ℤ)})) _ inst ℚ _ _) :=
  ((isEmpty_algebra_rat_localization p).false inst).elim

/-- Instance: at `R = ℚ`, `B = ℚ` the definition is inhabited (`ℚ` on the zero
abelian variety over `ℚ`; the only object at hand, degenerate). -/
theorem nonempty_rat : Nonempty (BAbelianVariety ℚ ℚ ℚ) :=
  ⟨zeroRat⟩

/-- `ℚ`-linearity: for a `ℚ`-algebra `R`, the action is `ℚ`-linear, `i(q) = q • 1` in `End(A)`
with `q` acting through `R` (unital ring maps out of `ℚ` agree). -/
theorem action_comp_algebraMap_rat {K : Type u} [Field K] {R : Type v} [CommRing R]
    [Algebra ℚ R] {B : Type w} [Ring B] [Algebra ℚ B] (X : BAbelianVariety K R B) :
    X.action.comp (algebraMap ℚ B) = (algebraMap R (End X.toObj)).comp (algebraMap ℚ R) :=
  RingHom.ext_rat _ _

/-- For the definition with `R` a `ℚ`-algebra: for `B = ℚ`, `Hom_B = Hom_R`, i.e. every
morphism up to `R`-isogeny is a `ℚ`-homomorphism. -/
theorem homB_rat_eq_top_of_algebra {K : Type u} [Field K] {R : Type v} [CommRing R]
    [Algebra ℚ R] (X Y : BAbelianVariety K R ℚ) : X.homB Y = ⊤ := by
  refine eq_top_iff.2 fun f _ q => ?_
  set a := X.action
  set c := Y.action
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hX : a (q.den : ℚ) ≫ a q = a q.num := by rw [hq, map_mul]; rfl
  have hY : c (q.den : ℚ) ≫ c q = c q.num := by rw [hq, map_mul]; rfl
  have hdX : a (q.den : ℚ) ≫ f = f ≫ c (q.den : ℚ) := by
    simpa using intCast_action_comp a c f q.den
  have hinv : a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ) = 𝟙 _ := by
    calc a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ) = a ((q.den : ℚ) * (q.den : ℚ)⁻¹) := by
          rw [map_mul]; rfl
      _ = 𝟙 _ := by rw [mul_inv_cancel₀ hd, map_one]; rfl
  calc a q ≫ f = (a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ)) ≫ a q ≫ f := by
        rw [hinv, Category.id_comp]
    _ = a (q.den : ℚ)⁻¹ ≫ (a q.num ≫ f) := by rw [← hX]; simp only [Category.assoc]
    _ = a (q.den : ℚ)⁻¹ ≫ (f ≫ c q.num) := by rw [intCast_action_comp a c f q.num]
    _ = a (q.den : ℚ)⁻¹ ≫ (a (q.den : ℚ) ≫ f) ≫ c q := by
        rw [← hY, hdX]; simp only [Category.assoc]
    _ = f ≫ c q := by
        rw [← Category.assoc, ← Category.assoc, hinv, Category.id_comp]

/-- For the definition with `R` a `ℚ`-algebra: the action of a central element of `B` is a
`B`-endomorphism. -/
theorem action_mem_homB_of_algebra {K : Type u} [Field K] {R : Type v} [CommRing R]
    [Algebra ℚ R] {B : Type w} [Ring B] [Algebra ℚ B] (X : BAbelianVariety K R B) (b : B)
    (hb : ∀ c, c * b = b * c) : X.action b ∈ X.homB X := by
  intro c
  change X.action b * X.action c = X.action c * X.action b
  rw [← map_mul, ← map_mul, hb c]

/-- For the definition with `R` a `ℚ`-algebra: every morphism to a `B`-abelian variety on the
zero abelian variety is a `B`-homomorphism. -/
theorem homB_eq_top_of_toObj_eq_zero_of_algebra {K : Type u} [Field K] {R : Type v}
    [CommRing R] [Algebra ℚ R] {B : Type w} [Ring B] [Algebra ℚ B] (X Y : BAbelianVariety K R B)
    (hY : Y.toObj = IsogenyCategory.Sanity.zero K R) : X.homB Y = ⊤ := by
  obtain ⟨Y, c⟩ := Y
  subst hY
  have := IsogenyCategory.Sanity.subsingleton_hom_zero (R := R) X.toObj
  exact eq_top_iff.2 fun f _ b => Subsingleton.elim _ _

end AlgebraicGeometry.BAbelianVariety.Sanity

#check_failure AlgebraicGeometry.BAbelianVariety ℚ ℤ ℚ

section LocalizationAtPrime

variable (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsPrime]

#check_failure AlgebraicGeometry.BAbelianVariety ℚ (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ

end LocalizationAtPrime
