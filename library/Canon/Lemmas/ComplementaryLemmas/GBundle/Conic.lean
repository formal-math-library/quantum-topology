import Canon.Lemmas.ComplementaryLemmas.GBundle.GaloisTwist
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination

/-!
# A conic with a line bundle that is not free

For a field `K` and `e ∈ K` that is not a square, `y² = e (x² - 1)` is a conic without a point at
infinity. The ring `S` of functions on it has the involution `(x, y) ↦ (-x, -y)`; the odd functions
are a line bundle on the quotient, whose ring of functions is the ring `R` of even functions. This
line bundle is not free: a generator would be an odd unit of `S`, but all units are constants.
-/

open Polynomial

noncomputable section

namespace ComplementaryLemmas.Conic

/-- The group `±1`, a copy of `ℤˣ` without the action of `ℤˣ` on every additive group. -/
def Sign : Type := ℤˣ

instance : CommGroup Sign := inferInstanceAs (CommGroup ℤˣ)

instance : Fintype Sign := inferInstanceAs (Fintype ℤˣ)

variable {K : Type*} [Field K] (e : K)

/-- The functions on the conic `y² = e (x² - 1)`, written `f + g y` with polynomials `f, g` in
`x`. -/
abbrev Fun : Type _ := QuadraticAlgebra K[X] (C e * (X ^ 2 - 1)) 0

variable {e}

variable (K) in
/-- The inclusion of `±1` in a field. -/
def sign : Sign →* K :=
  (Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ : ℤˣ →* ℤ)

theorem sign_mul_self (u : Sign) : sign K u * sign K u = 1 := by
  rw [← map_mul]
  exact (congrArg (sign K) (Int.units_mul_self u)).trans (map_one _)

theorem sign_of_ne_one {u : Sign} (hu : u ≠ 1) : sign K u = -1 := by
  obtain rfl | rfl := Int.units_eq_one_or u
  · exact absurd rfl hu
  · change (((-1 : ℤˣ) : ℤ) : K) = -1
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

/-- The substitution `x ↦ ± x` in polynomials. -/
def scale (u : Sign) : K[X] →+* K[X] := Polynomial.compRingHom (C (sign K u) * X)

theorem scale_mul (u v : Sign) (f : K[X]) : scale (u * v) f = scale u (scale v f) := by
  simp only [scale, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp, map_mul]
  congr 1
  ring

theorem scale_one (f : K[X]) : scale 1 f = f := by
  simp only [scale, coe_compRingHom_apply, map_one, one_mul, comp_X]

theorem scale_C (u : Sign) (a : K) : scale u (C a) = C a := by
  simp only [scale, coe_compRingHom_apply, C_comp]

theorem scale_X (u : Sign) : scale u (X : K[X]) = C (sign K u) * X := by
  simp only [scale, coe_compRingHom_apply, X_comp]

theorem scale_conic (u : Sign) : scale u (C e * (X ^ 2 - 1)) = C e * (X ^ 2 - 1) := by
  rw [map_mul, scale_C, map_sub, map_pow, scale_X, map_one, mul_pow, ← C_pow, sq, sign_mul_self,
    C_1, one_mul]

/-- `±1` acts on the conic by `(x, y) ↦ (± x, ± y)`. -/
instance : MulSemiringAction Sign (Fun e) where
  smul u s := ⟨scale u s.re, C (sign K u) * scale u s.im⟩
  one_smul s := QuadraticAlgebra.ext (scale_one _) <| by
    change C (sign K 1) * scale 1 s.im = s.im
    rw [scale_one, map_one, C_1, one_mul]
  mul_smul u v s := QuadraticAlgebra.ext (scale_mul _ _ _) <| by
    change C (sign K (u * v)) * scale (u * v) s.im =
      C (sign K u) * scale u (C (sign K v) * scale v s.im)
    rw [scale_mul, map_mul (scale u), scale_C, ← mul_assoc, ← C_mul, map_mul]
  smul_zero u := QuadraticAlgebra.ext (map_zero _) <| by
    change C (sign K u) * scale u 0 = 0
    rw [map_zero, mul_zero]
  smul_add u s t := QuadraticAlgebra.ext (map_add _ _ _) <| by
    change C (sign K u) * scale u (s.im + t.im) =
      C (sign K u) * scale u s.im + C (sign K u) * scale u t.im
    rw [map_add, mul_add]
  smul_one u := QuadraticAlgebra.ext (map_one _) <| by
    change C (sign K u) * scale u 0 = 0
    rw [map_zero, mul_zero]
  smul_mul u s t := QuadraticAlgebra.ext
    (by
      change scale u (s.re * t.re + C e * (X ^ 2 - 1) * s.im * t.im) =
        scale u s.re * scale u t.re + C e * (X ^ 2 - 1) * (C (sign K u) * scale u s.im) *
          (C (sign K u) * scale u t.im)
      have h : (C (sign K u) * C (sign K u) : K[X]) = 1 := by
        rw [← C_mul, sign_mul_self, C_1]
      rw [map_add, map_mul, map_mul, map_mul, scale_conic]
      linear_combination (- C e * (X ^ 2 - 1) * scale u s.im * scale u t.im) * h)
    (by
      change C (sign K u) * scale u (s.re * t.im + s.im * t.re + 0 * s.im * t.im) =
        scale u s.re * (C (sign K u) * scale u t.im) +
          (C (sign K u) * scale u s.im) * scale u t.re + 0 * _ * _
      rw [zero_mul, zero_mul, add_zero, zero_mul, zero_mul, add_zero, map_add, map_mul, map_mul]
      ring)

theorem smul_re (u : Sign) (s : Fun e) : (u • s).re = scale u s.re := rfl

theorem smul_im (u : Sign) (s : Fun e) : (u • s).im = C (sign K u) * scale u s.im := rfl

instance : SMulCommClass Sign K (Fun e) where
  smul_comm u a s := QuadraticAlgebra.ext
    (by
      change scale u (a • s.re) = a • scale u s.re
      rw [smul_eq_C_mul, map_mul, scale_C, smul_eq_C_mul])
    (by
      change C (sign K u) * scale u (a • s.im) = a • (C (sign K u) * scale u s.im)
      rw [smul_eq_C_mul, map_mul, scale_C, smul_eq_C_mul]
      ring)

variable (e) in
/-- The coordinate `x`, an odd function on the conic. -/
def x : Fun e := ⟨X, 0⟩

variable (e) in
/-- The coordinate `y`, an odd function on the conic. -/
def y : Fun e := ⟨0, 1⟩

theorem smul_x (u : Sign) : u • x e = (sign K u) • x e := QuadraticAlgebra.ext
  ((scale_X u).trans (smul_eq_C_mul _).symm)
  (by
    change C (sign K u) * scale u 0 = (sign K u) • (0 : K[X])
    rw [map_zero, mul_zero, smul_zero])

theorem smul_y (u : Sign) : u • y e = (sign K u) • y e := QuadraticAlgebra.ext
  ((map_zero _).trans (smul_zero _).symm)
  (by
    change C (sign K u) * scale u 1 = (sign K u) • (1 : K[X])
    rw [map_one, smul_eq_C_mul])

theorem x_mul_x (he : e ≠ 0) : x e * x e - e⁻¹ • (y e * y e) = 1 := QuadraticAlgebra.ext
  (by
    change X * X + C e * (X ^ 2 - 1) * 0 * 0 - e⁻¹ • (0 * 0 + C e * (X ^ 2 - 1) * 1 * 1) =
      (1 : K[X])
    rw [smul_eq_C_mul]
    have h : (C e⁻¹ * C e : K[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ he, C_1]
    linear_combination (-(X ^ 2 - 1)) * h)
  (by
    change X * 0 + 0 * X + 0 * 0 * 0 - e⁻¹ • (0 * 1 + 1 * 0 + 0 * 1 * 1) = (0 : K[X])
    simp)

variable (e) in
/-- The even functions on the conic, the functions on its quotient by the involution. -/
abbrev Even : Subalgebra K (Fun e) := FixedPoints.subalgebra K (Fun e) Sign

open GaloisTwist in
/-- The conic is a Galois cover of its quotient by the involution. -/
theorem isGaloisCover [NeZero (2 : K)] (he : e ≠ 0) : IsGaloisCover Sign (Even e) (Fun e) where
  injective := Subtype.val_injective
  exists_eq s hs := ⟨⟨s, hs⟩, rfl⟩
  exists_dual := by
    refine ⟨3, ![(2⁻¹ : K) • 1, (2⁻¹ : K) • x e, (-(2⁻¹ * e⁻¹) : K) • y e], ![1, x e, y e], ?_, ?_⟩
    · have h := x_mul_x he
      have h2 : ((2 : K)⁻¹ + 2⁻¹ : K) = 1 := by
        rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc _ = (2⁻¹ : K) • (1 : Fun e) + (2⁻¹ : K) • (x e * x e - e⁻¹ • (y e * y e)) := by
            rw [mul_one, smul_mul_assoc, smul_mul_assoc, neg_smul, mul_smul, smul_sub]
            ring
        _ = 1 := by rw [h, ← add_smul, h2, one_smul]
    · intro u hu
      have h := x_mul_x he
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_one, smul_x, smul_y, sign_of_ne_one hu, neg_one_smul, mul_neg]
      calc _ = (2⁻¹ : K) • (1 : Fun e) - (2⁻¹ : K) • (x e * x e - e⁻¹ • (y e * y e)) := by
            rw [mul_one, smul_mul_assoc, smul_mul_assoc, neg_smul, mul_smul, smul_sub]
            ring
        _ = 0 := by rw [h, sub_self]

/-- The units of the ring of functions on the conic are constants, if `e` is not a square. -/
theorem eq_C_of_isUnit (he : ¬ IsSquare e) {s : Fun e} (hs : IsUnit s) :
    s.im = 0 ∧ ∃ a, s.re = C a := by
  obtain ⟨c, hc, hn⟩ := Polynomial.isUnit_iff.1 (QuadraticAlgebra.isUnit_iff_norm_isUnit.1 hs)
  have hn' : s.re * s.re = C c + C e * (X ^ 2 - 1) * (s.im * s.im) := by
    rw [hn, QuadraticAlgebra.norm_def]
    ring
  have h0 : s.im = 0 := by
    by_contra hg
    have he0 : e ≠ 0 := fun h => he (h ▸ ⟨0, (mul_zero 0).symm⟩)
    have hm : (X ^ 2 - 1 : K[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : K) two_ne_zero
    have hd : (X ^ 2 - 1 : K[X]).natDegree = 2 := by
      simpa only [C_1] using natDegree_X_pow_sub_C (n := 2) (r := (1 : K))
    have hq : C e * (X ^ 2 - 1) * (s.im * s.im) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.2 he0) hm.ne_zero) (mul_ne_zero hg hg)
    have hlt : degree (C c) < degree (C e * (X ^ 2 - 1) * (s.im * s.im)) := by
      refine degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 ?_)
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 he0) hm.ne_zero) (mul_ne_zero hg hg),
        natDegree_C_mul he0, hd]
      exact Nat.lt_add_right _ two_pos
    have hl := congrArg leadingCoeff hn'
    rw [leadingCoeff_add_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
      leadingCoeff_C, hm.leadingCoeff, mul_one, leadingCoeff_mul] at hl
    have hg' := leadingCoeff_ne_zero.2 hg
    exact he ⟨s.re.leadingCoeff / s.im.leadingCoeff, by
      rw [div_mul_div_comm, hl, mul_div_cancel_right₀ _ (mul_ne_zero hg' hg')]⟩
  refine ⟨h0, _, eq_C_of_natDegree_eq_zero ?_⟩
  rw [h0, mul_zero, mul_zero, add_zero, ← sq] at hn'
  have h := congrArg natDegree hn'
  rw [natDegree_pow, natDegree_C] at h
  omega

/-- A unit of the ring of functions on the conic is even, if `e` is not a square. -/
theorem smul_eq_of_isUnit (he : ¬ IsSquare e) {s : Fun e} (hs : IsUnit s) (u : Sign) :
    u • s = s := by
  obtain ⟨h0, a, ha⟩ := eq_C_of_isUnit he hs
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [smul_re, ha, scale_C]
  · rw [smul_im, h0, map_zero, mul_zero]

/-- The odd functions on the conic are not a free module over the even ones, if `e` is not a
square. -/
theorem not_free_of_odd [NeZero (2 : K)] (he : ¬ IsSquare e) {M : Type*} [AddCommGroup M]
    [Module (Even e) M] (ψ : M →ₗ[Even e] Fun e) (hψ : Function.Injective ψ)
    (hodd : ∀ m (u : Sign), u • ψ m = sign K u • ψ m) {m₁ m₂ : M} (h₁ : ψ m₁ = x e)
    (h₂ : ψ m₂ = y e) : ¬ Module.Free (Even e) M := by
  intro hM
  have he0 : e ≠ 0 := fun h => he (h ▸ ⟨0, (mul_zero 0).symm⟩)
  let b := Module.Free.chooseBasis (Even e) M
  have hmul (m m' : M) : ∃ r : Even e, (r : Fun e) = ψ m * ψ m' := ⟨⟨ψ m * ψ m', fun u => by
    rw [smul_mul', hodd, hodd, smul_mul_smul_comm, sign_mul_self, one_smul]⟩, rfl⟩
  have hone : x e * x e - e⁻¹ • (y e * y e) = 1 := x_mul_x he0
  have hne (i) : ψ (b i) ≠ 0 := fun h => b.ne_zero i (hψ (h.trans (map_zero ψ).symm))
  have hzero (i k) (hik : i ≠ k) : ψ (b i) * ψ (b k) = 0 ∧ ψ (b i) * ψ (b i) = 0 := by
    obtain ⟨r, hr⟩ := hmul (b i) (b k)
    obtain ⟨t, ht⟩ := hmul (b i) (b i)
    have h : r • b i - t • b k = 0 := hψ <| by
      rw [map_sub, map_smul, map_smul, map_zero, Subalgebra.smul_def, Subalgebra.smul_def, hr, ht,
        smul_eq_mul, smul_eq_mul]
      ring
    have h' := congrArg b.repr h
    rw [map_sub, map_smul, map_smul, map_zero, b.repr_self, b.repr_self] at h'
    have hi := DFunLike.congr_fun h' i
    have hk := DFunLike.congr_fun h' k
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hik.symm, mul_zero, sub_zero, zero_sub,
      Finsupp.zero_apply, neg_eq_zero] at hi hk
    exact ⟨hr ▸ hi ▸ rfl, ht ▸ hk ▸ rfl⟩
  have hsub : Subsingleton (Module.Free.ChooseBasisIndex (Even e) M) := ⟨fun i k => by
    by_contra hik
    have h0 : LinearMap.mulLeft (Even e) (ψ (b i)) ∘ₗ ψ = 0 := b.ext fun j => by
      obtain rfl | hj := eq_or_ne i j
      · exact (hzero i k hik).2
      · exact (hzero i j hj).1
    have hx : ψ (b i) * x e = 0 := h₁ ▸ LinearMap.congr_fun h0 m₁
    have hy : ψ (b i) * y e = 0 := h₂ ▸ LinearMap.congr_fun h0 m₂
    refine hne i ?_
    rw [← mul_one (ψ (b i)), ← hone, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, hx, hy,
      zero_mul, zero_mul, smul_zero, sub_zero]⟩
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex (Even e) M) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := b.repr.toEquiv.subsingleton
    have hx : x e = 0 := h₁ ▸ (congrArg ψ (Subsingleton.elim m₁ 0)).trans (map_zero ψ)
    have hy : y e = 0 := h₂ ▸ (congrArg ψ (Subsingleton.elim m₂ 0)).trans (map_zero ψ)
    rw [hx, hy, mul_zero, smul_zero, sub_zero] at hone
    exact zero_ne_one hone
  have hdvd (m : M) : ψ (b i) ∣ ψ m := by
    have h : m = b.repr m i • b i := b.repr.injective <| Finsupp.ext fun j => by
      rw [Subsingleton.elim j i, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [h, map_smul, Subalgebra.smul_def, smul_eq_mul]
    exact dvd_mul_left _ _
  have hunit : IsUnit (ψ (b i)) := isUnit_of_dvd_one <| hone ▸
    (dvd_sub ((h₁ ▸ hdvd m₁).mul_right _) (by
      rw [← smul_mul_assoc]
      exact (h₂ ▸ hdvd m₂).mul_left _))
  have hu : ((-1 : ℤˣ) : Sign) ≠ 1 := by decide
  have h := (smul_eq_of_isUnit he hunit _).symm.trans (hodd (b i) (-1 : ℤˣ))
  rw [sign_of_ne_one hu, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul K] at h
  exact hne i ((smul_eq_zero.1 h).resolve_left two_ne_zero)

section Twist

open TensorProduct GaloisTwist

variable {F : Type*} [Field F] [Algebra F K]

/-- The twisted bundle of the sign representation of `±1` is the module of odd functions on the
conic, so it is not free if `e` is not a square. -/
theorem not_free_twist [NeZero (2 : K)] (he : ¬ IsSquare e) (ρ : Representation F Sign F)
    (hρ : ∀ u, ρ u 1 = sign F u) : ¬ Module.Free (Even e) (twist (Even e) (Fun e) ρ) := by
  have hsign (u : Sign) : algebraMap F K (sign F u) = sign K u := map_intCast (algebraMap F K) _
  have hact (u : Sign) (s : Fun e) :
      act (Even e) (Fun e) ρ u (s ⊗ₜ 1) = (sign K u • u • s) ⊗ₜ[F] (1 : F) := by
    rw [act_tmul, hρ, ← hsign, algebraMap_smul, smul_tmul (sign F u), smul_eq_mul, mul_one]
  let ψ : twist (Even e) (Fun e) ρ →ₗ[Even e] Fun e :=
    (AlgebraTensorModule.rid F (Even e) (Fun e)).toLinearMap ∘ₗ Submodule.subtype _
  have hmem (s : Fun e) (hs : ∀ u : Sign, u • s = sign K u • s) :
      s ⊗ₜ[F] (1 : F) ∈ twist (Even e) (Fun e) ρ := fun u => by
    rw [hact, hs, smul_smul, sign_mul_self, one_smul]
  refine not_free_of_odd he ψ (fun m m' h => Subtype.ext
    ((AlgebraTensorModule.rid F (Even e) (Fun e)).injective h)) (fun m u => ?_)
    (m₁ := ⟨x e ⊗ₜ 1, hmem _ smul_x⟩) (m₂ := ⟨y e ⊗ₜ 1, hmem _ smul_y⟩)
    (one_smul F _) (one_smul F _)
  have h := m.2 u
  obtain ⟨s, hs⟩ := (AlgebraTensorModule.rid F (Even e) (Fun e)).symm.surjective m.1
  have hs' : m.1 = s ⊗ₜ[F] (1 : F) := hs.symm
  have hψ : ψ m = s := (congrArg (AlgebraTensorModule.rid F (Even e) (Fun e)) hs').trans
    (one_smul F s)
  rw [hs', hact] at h
  have h' := (AlgebraTensorModule.rid F (Even e) (Fun e)).symm.injective h
  rw [hψ]
  conv_rhs => rw [← h', smul_smul, sign_mul_self, one_smul]

end Twist

section Frobenius

variable {F : Type*} [Field F] [Algebra F K] (φ : K ≃ₐ[F] K) (hφ : φ e = e)

include hφ in
theorem mapAlgEquiv_conic :
    Polynomial.mapAlgEquiv φ (C e * (X ^ 2 - 1)) = C e * (X ^ 2 - 1) := by
  rw [map_mul, map_sub, map_pow, map_one]
  change map _ (C e) * (map _ X ^ 2 - 1) = _
  rw [map_C, map_X]
  exact congrArg (fun a => C a * (X ^ 2 - 1)) hφ

/-- An automorphism `φ` of `K` with `φ(e) = e` acts on the functions on the conic, through their
coefficients. -/
def frobenius : Fun e ≃ₐ[F] Fun e where
  toFun s := ⟨mapAlgEquiv φ s.re, mapAlgEquiv φ s.im⟩
  invFun s := ⟨(mapAlgEquiv φ).symm s.re, (mapAlgEquiv φ).symm s.im⟩
  left_inv s := QuadraticAlgebra.ext ((mapAlgEquiv φ).symm_apply_apply _)
    ((mapAlgEquiv φ).symm_apply_apply _)
  right_inv s := QuadraticAlgebra.ext ((mapAlgEquiv φ).apply_symm_apply _)
    ((mapAlgEquiv φ).apply_symm_apply _)
  map_mul' s t := QuadraticAlgebra.ext
    (by simp only [QuadraticAlgebra.re_mul, map_add, map_mul, mapAlgEquiv_conic φ hφ])
    (by simp only [QuadraticAlgebra.im_mul, map_add, map_mul, map_zero])
  map_add' s t := QuadraticAlgebra.ext (map_add _ _ _) (map_add _ _ _)
  commutes' a := QuadraticAlgebra.ext ((mapAlgEquiv φ).commutes a) (map_zero _)

theorem frobenius_smul (u : Sign) (s : Fun e) :
    frobenius φ hφ (u • s) = u • frobenius φ hφ s := by
  have hs : φ (sign K u) = sign K u := map_intCast φ _
  have h (f : K[X]) : mapAlgEquiv φ (scale u f) = scale u (mapAlgEquiv φ f) := by
    simp only [scale, coe_compRingHom_apply, coe_mapAlgEquiv, Polynomial.map_comp,
      Polynomial.map_mul, map_C, map_X]
    exact congrArg (fun a => (map (φ : K →+* K) f).comp (C a * X)) hs
  refine QuadraticAlgebra.ext (h _) ?_
  change mapAlgEquiv φ (C (sign K u) * scale u s.im) =
    C (sign K u) * scale u (mapAlgEquiv φ s.im)
  rw [map_mul, h]
  exact congrArg (· * _) ((map_C _).trans (congrArg C hs))

/-- The action of `φ` on the even functions. -/
def evenFrobenius : Even e ≃ₐ[F] Even e where
  toFun r := ⟨frobenius φ hφ r.1, fun u => by rw [← frobenius_smul, r.2 u]⟩
  invFun r := ⟨(frobenius φ hφ).symm r.1, fun u => (frobenius φ hφ).injective <| by
    rw [frobenius_smul, AlgEquiv.apply_symm_apply, r.2 u]⟩
  left_inv r := Subtype.ext ((frobenius φ hφ).symm_apply_apply r.1)
  right_inv r := Subtype.ext ((frobenius φ hφ).apply_symm_apply r.1)
  map_mul' r t := Subtype.ext (map_mul (frobenius φ hφ) r.1 t.1)
  map_add' r t := Subtype.ext (map_add (frobenius φ hφ) r.1 t.1)
  commutes' a := Subtype.ext ((frobenius φ hφ).commutes a)

end Frobenius

end ComplementaryLemmas.Conic
