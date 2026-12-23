import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Algebra.QuadraticForm.GaussSum.Widening.WittPrimary
import Canon.Algebra.QuadraticForm.WittEquivalence
import Canon.Algebra.QuadraticForm.MetricGroup.Sanity
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace GaussSumSanity

open QuadraticMap

/-- Push a quadratic function forward along a homomorphism of value groups. -/
def pushQF {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (q : QuadraticFunction G A) : QuadraticFunction G B :=
  ⟨fun x => φ (q.toFun x), fun x y z => by
    simp only [← map_sub, ← map_add]
    exact congrArg φ (q.polar_add_left x y z)⟩

/-- `n ↦ n / 4` as a homomorphism `ℤ/4 → ℚ/ℤ`. -/
noncomputable def quarter : ZMod 4 →+ AddCircle (1 : ℚ) :=
  ZMod.lift 4 ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    ((AddMonoidHom.mulRight (1 / 4 : ℚ)).comp (Int.castAddHom ℚ)),
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by norm_num⟩)⟩

lemma quarter_natCast (n : ℕ) : quarter (n : ZMod 4) = (((n : ℚ) / 4 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← Int.cast_natCast, quarter, ZMod.lift_coe]
  show (((((n : ℤ) : ℚ) * (1 / 4) : ℚ)) : AddCircle (1 : ℚ)) = _
  congr 1; push_cast; ring

/-- `x ↦ x²` as a `ℤ/4`-valued quadratic function on `ℤ/2`. -/
def sq4 : QuadraticFunction (ZMod 2) (ZMod 4) := ⟨fun x => ((x.val ^ 2 : ℕ) : ZMod 4), by decide⟩

/-- `q(x) = x² / 4 ∈ ℚ/ℤ` on `ℤ/2` (so `q(1) = 1/4`). -/
noncomputable def quarterQF : QuadraticFunction (ZMod 2) (AddCircle (1 : ℚ)) := pushQF quarter sq4

lemma quarterQF_zero : quarterQF 0 = (((0 : ℕ) : ℚ) / 4 : ℚ) := quarter_natCast 0

lemma quarterQF_one : quarterQF 1 = (((1 : ℕ) : ℚ) / 4 : ℚ) := quarter_natCast 1

/-- `e^{2πi r}` for `r ∈ ℚ/ℤ`, in the form used by `gaussBrown`. -/
lemma toCircle_ratCast (h : AddSubgroup.zmultiples (1 : ℚ) ≤
    (AddSubgroup.zmultiples (1 : ℝ)).comap (Rat.castHom ℝ).toAddMonoidHom) (r : ℚ) :
    (AddCircle.toCircle (T := 1) (QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
      (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom h
      (r : AddCircle (1 : ℚ))) : ℂ) = Complex.exp (2 * Real.pi * r * Complex.I) := by
  rw [QuotientAddGroup.map_mk]
  have hr : (Rat.castHom ℝ).toAddMonoidHom r = (r : ℝ) := rfl
  rw [hr, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1; push_cast; ring

/-- Characterisation: the identity of `ℤ/3` is a quadratic function (its polar vanishes) with
`q(-1) ≠ q(1)`: quadratic functions need not be homogeneous. -/
theorem exists_quadraticFunction_not_even :
    ∃ q : QuadraticFunction (ZMod 3) (ZMod 3), q (-1) ≠ q 1 :=
  ⟨⟨id, by decide⟩, by decide⟩

/-- Non-instance: `x ↦ x³` on `ℤ/4` is not a quadratic function (its polar is not additive). -/
theorem cube_not_quadraticFunction :
    ¬ ∃ q : QuadraticFunction (ZMod 4) (ZMod 4), ∀ x, q x = x ^ 3 := by
  rintro ⟨q, hq⟩
  have h := q.polar_add_left
  simp only [hq] at h
  exact absurd h (by decide)

/-- Example: the square `x ↦ x²` of the integers is a quadratic function; its polar function is
`b(x, y) = 2xy`. -/
theorem exists_quadraticFunction_sq : ∃ q : QuadraticFunction ℤ ℤ, ∀ x, q x = x ^ 2 :=
  ⟨⟨fun x => x ^ 2, fun x y z => by ring⟩, fun _ => rfl⟩

/-- A quadratic function vanishes at `0`. -/
theorem quadraticFunction_zero {G A : Type} [AddCommGroup G] [AddCommGroup A]
    (q : QuadraticFunction G A) : q 0 = 0 := by
  have h := q.polar_add_left 0 0 0
  simp only [add_zero] at h
  have h' : -q 0 = -q 0 + -q 0 := by
    calc -q 0 = q 0 - q 0 - q 0 := by abel
      _ = (q 0 - q 0 - q 0) + (q 0 - q 0 - q 0) := h
      _ = -q 0 + -q 0 := by abel
  exact neg_eq_zero.mp (left_eq_add.mp h')

/-- The polar function `b(x, y) = q(x + y) - q(x) - q(y)` of a quadratic function is symmetric,
so it is additive in the second variable as well: it is a symmetric bilinear pairing. -/
theorem quadraticFunction_polar_add_right {G A : Type} [AddCommGroup G] [AddCommGroup A]
    (q : QuadraticFunction G A) (x y z : G) :
    q (x + (y + z)) - q x - q (y + z) = (q (x + y) - q x - q y) + (q (x + z) - q x - q z) := by
  have h := q.polar_add_left y z x
  rw [add_comm x (y + z), add_comm x y, add_comm x z]
  calc q (y + z + x) - q x - q (y + z) = q (y + z + x) - q (y + z) - q x := by abel
    _ = (q (y + x) - q y - q x) + (q (z + x) - q z - q x) := h
    _ = (q (y + x) - q x - q y) + (q (z + x) - q x - q z) := by abel

/-- Agreement: `x ↦ x²` on `ℤ/3` is homogeneous. -/
theorem sq_isHomogeneous :
    (⟨fun x => x * x, by decide⟩ : QuadraticFunction (ZMod 3) (ZMod 3)).IsHomogeneous :=
  fun n x => by
    show (n • x) * (n • x) = (n * n) • (x * x)
    rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

/-- Non-instance: the identity of `ℤ/3` is not homogeneous (`q(2 · 1) = 2 ≠ 4 q(1) = 1`). -/
theorem id_not_isHomogeneous :
    ¬ (⟨id, by decide⟩ : QuadraticFunction (ZMod 3) (ZMod 3)).IsHomogeneous :=
  fun h => absurd (h 2 1) (by decide)

/-- `2 ∈ (ℤ/5)×`, a primitive 4th root of unity. -/
def u5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- `2 ∈ (ℤ/7)×`, a primitive cube root of unity. -/
def u7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- Degenerate: the Gauss sum over the trivial group is `1`. -/
theorem gaussSum_punit :
    (⟨fun _ => 0, fun _ _ _ => by simp only [sub_self, add_zero]⟩ :
      QuadraticFunction PUnit (Additive ℤˣ)).gaussSum = 1 := by
  rw [QuadraticFunction.gaussSum, finsum_unique]; rfl

/-- For `s(x) = 2^x` on `ℤ/2` over `ℤ/5` (`s(1)` a primitive 4th root of unity),
`Σ s = 1 + 2 = 3`. -/
theorem gaussSum_zmod5 : (⟨fun x => Additive.ofMul (u5 ^ x.val), by decide⟩ :
    QuadraticFunction (ZMod 2) (Additive (ZMod 5)ˣ)).gaussSum = 3 := by
  rw [QuadraticFunction.gaussSum, finsum_eq_sum_of_fintype]; decide

/-- A nontrivial linear term alone (`s(x) = 2^x` on `ℤ/3` over `ℤ/7`) sums to `0`. -/
theorem gaussSum_linear_zmod7 : (⟨fun x => Additive.ofMul (u7 ^ x.val), by decide⟩ :
    QuadraticFunction (ZMod 3) (Additive (ZMod 7)ˣ)).gaussSum = 0 := by
  rw [QuadraticFunction.gaussSum, finsum_eq_sum_of_fintype]; decide

/-- Degenerate: `γ = 1` for the trivial group. -/
theorem gaussBrown_punit : (⟨fun _ => ((0 : ℚ) : AddCircle (1 : ℚ)), fun _ _ _ => by
    simp only [QuotientAddGroup.mk_zero, sub_self, add_zero]⟩ :
    QuadraticFunction PUnit (AddCircle (1 : ℚ))).gaussBrown = 1 := by
  simp only [QuadraticFunction.gaussBrown, finsum_unique]
  rw [toCircle_ratCast]; simp only [Rat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]

/-- For `q(x) = x²/4` on `ℤ/2`, `γ(q) = 1 + e^{2πi/4} = 1 + i` (sign of the exponent). -/
theorem gaussBrown_quarterQF : quarterQF.gaussBrown = 1 + Complex.I := by
  rw [QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  show (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (quarterQF 0)) : ℂ) +
    (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (quarterQF 1)) : ℂ) = _
  rw [quarterQF_zero, quarterQF_one, toCircle_ratCast, toCircle_ratCast]
  have h : 2 * (Real.pi : ℂ) * ((((1 : ℕ) : ℚ) / 4 : ℚ) : ℂ) * Complex.I =
      Real.pi / 2 * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]
  simp only [CharP.cast_eq_zero, zero_div, Rat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]

/-- `q(x) = 2^{x²}` on `ℤ/4` over `ℤ/5` (`2` a primitive 4th root of unity). -/
def z4Form : QuadraticMap ℤ (ZMod 4) (Additive (ZMod 5)ˣ) :=
  ofMul (fun x => u5 ^ (x.val ^ 2)) (by decide) (by decide)

/-- On `(ℤ/4, 2^{x²})` over `ℤ/5`, `τ⁺ = 1 + 2 + 1 + 2 = 1` and `τ⁻ = 1 + 3 + 1 + 3 = 3`. -/
theorem gaussSum_z4 : (⟨ZMod 4, z4Form⟩ : PreMetricGroup.{0} (ZMod 5)ˣ).gaussSum 1 = 1 ∧
    (⟨ZMod 4, z4Form⟩ : PreMetricGroup.{0} (ZMod 5)ˣ).gaussSum (-1) = 3 := by
  constructor <;>
  · show ∑ᶠ a : ZMod 4, ((Additive.toMul (z4Form a) ^ _ : (ZMod 5)ˣ) : ZMod 5) = _
    rw [finsum_eq_sum_of_fintype]; decide

/-- Test (degenerate): `τ^±` of the trivial group is `1`. -/
theorem gaussSum_trivial (ε : ℤˣ) : (⟨PUnit, 0⟩ : PreMetricGroup.{0} ℤˣ).gaussSum ε = 1 := by
  rw [PreMetricGroup.gaussSum, finsum_unique]
  show (((1 : ℤˣ) ^ (ε : ℤ) : ℤˣ) : ℤ) = 1
  rw [one_zpow, Units.val_one]

/-- `τ^±` is multiplicative under orthogonal direct sum. -/
theorem gaussSum_prod {R : Type} [CommRing R] (G₁ G₂ : PreMetricGroup.{0} Rˣ) (ε : ℤˣ) :
    (⟨G₁.carrier × G₂.carrier, G₁.form.prod G₂.form⟩ : PreMetricGroup.{0} Rˣ).gaussSum ε =
      G₁.gaussSum ε * G₂.gaussSum ε := by
  have := Fintype.ofFinite G₁.carrier
  have := Fintype.ofFinite G₂.carrier
  show ∑ᶠ a : G₁.carrier × G₂.carrier, _ = (∑ᶠ a : G₁.carrier, _) * ∑ᶠ b : G₂.carrier, _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [QuadraticMap.prod_apply, toMul_add, mul_zpow, Units.val_mul]

/-- The hyperbolic plane `q(x, y) = (-1)^{xy}` on `(ℤ/2)²`. -/
def hypForm : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℤˣ) :=
  ofMul (fun x => if x.1 * x.2 = 0 then 1 else -1) (by decide) (by decide)

/-- The anisotropic form `q(x, y) = (-1)^{x + xy + y}` on `(ℤ/2)²`. -/
def ellForm : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℤˣ) :=
  ofMul (fun x => if x.1 + x.1 * x.2 + x.2 = 0 then 1 else -1) (by decide) (by decide)

lemma ext4 {N : Type} [AddCommGroup N] {f g : (ZMod 2 × ZMod 2) →ₗ[ℤ] N}
    (h1 : f (1, 0) = g (1, 0)) (h2 : f (0, 1) = g (0, 1)) : f = g := by
  have hv : ∀ v : ZMod 2 × ZMod 2, v = 0 ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 0) + (0, 1) := by
    decide
  refine LinearMap.ext fun v => ?_
  rcases hv v with rfl | rfl | rfl | rfl
  · rw [map_zero, map_zero]
  · exact h1
  · exact h2
  · rw [map_add, map_add, h1, h2]

lemma nondeg_of (Q : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℤˣ))
    (hinj : ∀ x y, polarBilin Q x (1, 0) = polarBilin Q y (1, 0) →
      polarBilin Q x (0, 1) = polarBilin Q y (0, 1) → x = y)
    (hs : ∀ a b : ℤˣ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∃ x,
      polarBilin Q x (1, 0) = Additive.ofMul a ∧ polarBilin Q x (0, 1) = Additive.ofMul b) :
    Function.Bijective Q.polarBilin := by
  refine ⟨fun x y h => hinj x y (LinearMap.congr_fun h _) (LinearMap.congr_fun h _), fun f => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hs _ _ (Int.units_eq_one_or (Additive.toMul (f (1, 0))))
    (Int.units_eq_one_or (Additive.toMul (f (0, 1))))
  exact ⟨x, ext4 hx1 hx2⟩

/-- The hyperbolic plane as a metric group. -/
abbrev hypMetric : MetricGroup.{0} ℤˣ :=
  { carrier := ZMod 2 × ZMod 2, form := hypForm, polarNondegenerate := nondeg_of hypForm
      (by decide) (by
        rintro a b (rfl | rfl) (rfl | rfl)
        exacts [⟨(0, 0), by decide, by decide⟩, ⟨(1, 0), by decide, by decide⟩,
          ⟨(0, 1), by decide, by decide⟩, ⟨(1, 1), by decide, by decide⟩]) }

/-- The anisotropic metric group `((ℤ/2)², (-1)^{x+xy+y})`. -/
abbrev ellMetric : MetricGroup.{0} ℤˣ :=
  { carrier := ZMod 2 × ZMod 2, form := ellForm, polarNondegenerate := nondeg_of ellForm
      (by decide) (by
        rintro a b (rfl | rfl) (rfl | rfl)
        exacts [⟨(0, 0), by decide, by decide⟩, ⟨(1, 0), by decide, by decide⟩,
          ⟨(0, 1), by decide, by decide⟩, ⟨(1, 1), by decide, by decide⟩]) }

/-- The trivial metric group. -/
abbrev trivMetric : MetricGroup.{0} ℤˣ :=
  { carrier := PUnit, form := 0, polarNondegenerate := ⟨fun a b _ => Subsingleton.elim a b,
      fun f => ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero f, map_zero]⟩⟩ }

lemma hyp_aux (H : {H : Submodule ℤ hypMetric.carrier //
      Maximal (fun K : Submodule ℤ hypMetric.carrier => ∀ x ∈ K, hypMetric.form x = 0) H}) :
    Subsingleton (hypMetric.subquotient H.1 H.2.prop).carrier := by
  obtain ⟨H, hmax⟩ := H
  have hL : ∀ x ∈ Submodule.span ℤ {((1, 0) : ZMod 2 × ZMod 2)}, hypForm x = 0 := fun x hx => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [QuadraticMap.map_smul, (by decide : hypForm (1, 0) = 0), smul_zero]
  have hne : H ≠ ⊥ := by
    rintro rfl
    have := hmax.2 hL bot_le
    exact absurd ((Submodule.mem_bot ℤ).mp (this (Submodule.mem_span_singleton_self _)))
      (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff H).mp hne
  have hin : ∀ y ∈ H.orthogonalBilin hypForm.polarBilin, y ∈ H := fun y hy => by
    have hxy := Submodule.mem_orthogonalBilin_iff.mp hy x hx
    rcases (by decide : ∀ v : ZMod 2 × ZMod 2, v ≠ 0 → hypForm v = 0 → v = (1, 0) ∨ v = (0, 1))
      x hx0 (hmax.prop x hx) with rfl | rfl
    · rcases (by decide : ∀ w, polarBilin hypForm (1, 0) w = 0 → w = 0 ∨ w = (1, 0)) y hxy
        with rfl | rfl
      exacts [zero_mem _, hx]
    · rcases (by decide : ∀ w, polarBilin hypForm (0, 1) w = 0 → w = 0 ∨ w = (0, 1)) y hxy
        with rfl | rfl
      exacts [zero_mem _, hx]
  exact ⟨fun a b => Submodule.Quotient.induction_on _ a fun y => Submodule.Quotient.induction_on _ b
    fun z => (Submodule.Quotient.eq _).mpr (H.sub_mem (hin _ y.2) (hin _ z.2))⟩

lemma ell_aux (H : {H : Submodule ℤ ellMetric.carrier //
      Maximal (fun K : Submodule ℤ ellMetric.carrier => ∀ x ∈ K, ellMetric.form x = 0) H}) :
    Nontrivial (ellMetric.subquotient H.1 H.2.prop).carrier := by
  obtain ⟨H, hmax⟩ := H
  have hiso : ∀ x ∈ H, ellForm x = 0 := hmax.prop
  have hanis : ∀ v : ZMod 2 × ZMod 2, ellForm v = 0 → v = 0 := by decide
  have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ H.orthogonalBilin ellForm.polarBilin :=
    Submodule.mem_orthogonalBilin_iff.mpr fun n hn => by
      rw [hanis n (hiso n hn), map_zero, LinearMap.zero_apply]
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hmem⟩, 0, fun h => ?_⟩⟩
  have h' : (⟨(1, 0), hmem⟩ : ↥(H.orthogonalBilin ellMetric.form.polarBilin)) ∈
      H.comap (H.orthogonalBilin ellMetric.form.polarBilin).subtype :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  exact absurd (hanis _ (hiso _ h')) (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0)

lemma triv_aux (H : {H : Submodule ℤ trivMetric.carrier //
      Maximal (fun K : Submodule ℤ trivMetric.carrier => ∀ x ∈ K, trivMetric.form x = 0) H}) :
    Subsingleton (trivMetric.subquotient H.1 H.2.prop).carrier :=
  ⟨fun a b => Submodule.Quotient.induction_on _ a fun y => Submodule.Quotient.induction_on _ b
    fun z => congrArg _ (Subtype.ext (Subsingleton.elim (y : PUnit) z))⟩

instance hypSub : Subsingleton hypMetric.anisotropicSubquotient.carrier := by
  dsimp only [MetricGroup.anisotropicSubquotient]; exact hyp_aux _

instance trivSub : Subsingleton trivMetric.anisotropicSubquotient.carrier := by
  dsimp only [MetricGroup.anisotropicSubquotient]; exact triv_aux _

lemma ellNontriv : Nontrivial ellMetric.anisotropicSubquotient.carrier := by
  dsimp only [MetricGroup.anisotropicSubquotient]; exact ell_aux _

/-- Any two pre-metric groups with trivial carriers are isometric. -/
def isoOfSubsingleton (P Q : PreMetricGroup.{0} ℤˣ) [Subsingleton P.carrier]
    [Subsingleton Q.carrier] : P.form.IsometryEquiv Q.form :=
  { LinearEquiv.ofSubsingleton P.carrier Q.carrier with
    map_app' := fun x => (congrArg Q.form (Subsingleton.elim _ 0)).trans
      ((QuadraticMap.map_zero _).trans
        ((congrArg P.form (Subsingleton.elim x 0)).trans (QuadraticMap.map_zero _)).symm) }

/-- Characterisation: the hyperbolic plane (order 4) is Witt equivalent to the trivial group. -/
theorem hypMetric_wittEquiv_triv : hypMetric.WittEquiv trivMetric :=
  ⟨isoOfSubsingleton _ _⟩

/-- Non-instance: the anisotropic `((ℤ/2)², (-1)^{x+xy+y})` is not Witt trivial. -/
theorem ellMetric_not_wittEquiv_triv : ¬ ellMetric.WittEquiv trivMetric := fun ⟨e⟩ => by
  obtain ⟨a, b, hab⟩ := ellNontriv.exists_pair_ne
  exact hab (e.toLinearEquiv.injective (Subsingleton.elim _ _))

/-- The hyperbolic plane is hyperbolic: `{(0, 0), (1, 0)}` is a Lagrangian subgroup. -/
lemma hypForm_isHyperbolic : hypForm.IsHyperbolic := by
  have hspan : ∀ v : ZMod 2 × ZMod 2,
      v ∈ Submodule.span ℤ {((1, 0) : ZMod 2 × ZMod 2)} ↔ v = 0 ∨ v = (1, 0) := fun v => by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rw [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a : ZMod 2) with h | h <;> rw [h] <;>
        decide
    · rintro (rfl | rfl)
      exacts [⟨0, zero_zsmul _⟩, ⟨1, one_zsmul _⟩]
  refine ⟨Submodule.span ℤ {((1, 0) : ZMod 2 × ZMod 2)}, fun x hx => ?_, Submodule.ext fun y => ?_⟩
  · rcases (hspan x).mp hx with rfl | rfl <;> decide
  · rw [hspan]
    refine ⟨fun hy => ?_, fun hy n hn => ?_⟩
    · have := hy (1, 0) ((hspan _).mpr (Or.inr rfl))
      clear hy; revert this; revert y; decide
    · rcases (hspan n).mp hn with rfl | rfl
      · rw [map_zero, LinearMap.zero_apply]
      · revert hy; revert y; decide

/-- `τ⁺` over `ℤ` of the anisotropic `((ℤ/2)², (-1)^{x+xy+y})` is `-2`. -/
lemma ell_gaussSum : (ellMetric.toPreMetricGroup : PreMetricGroup.{0} ℤˣ).gaussSum 1 = -2 := by
  show ∑ᶠ a : ZMod 2 × ZMod 2, ((Additive.toMul (ellForm a) ^ ((1 : ℤˣ) : ℤ) : ℤˣ) : ℤ) = -2
  rw [finsum_eq_sum_of_fintype]
  simp only [Units.val_one, zpow_one]
  decide

/-- A quadratic form on a trivial group is hyperbolic (`0` is a Lagrangian subgroup). -/
lemma isHyperbolic_of_subsingleton {G : Type} [AddCommGroup G] [Subsingleton G]
    (Q : QuadraticMap ℤ G (Additive ℤˣ)) : Q.IsHyperbolic :=
  ⟨⊥, fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero],
    Submodule.ext fun x => by
      rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)⟩

/-- Isometric metric groups are stably hyperbolically equivalent. -/
lemma stableEquiv_of_isometryEquiv {G H : MetricGroup.{0} ℤˣ}
    (e : G.form.IsometryEquiv H.form) : G.StableEquiv H :=
  ⟨trivMetric, trivMetric, isHyperbolic_of_subsingleton (G := PUnit) 0,
    isHyperbolic_of_subsingleton (G := PUnit) 0, ⟨e.prod (QuadraticMap.IsometryEquiv.refl _)⟩⟩

/-- Isometric pre-metric groups have the same Gauss sums. -/
lemma gaussSum_congr {R : Type} [CommRing R] {G H : PreMetricGroup.{0} Rˣ}
    (e : G.form.IsometryEquiv H.form) (ε : ℤˣ) : G.gaussSum ε = H.gaussSum ε := by
  unfold PreMetricGroup.gaussSum
  rw [← finsum_comp_equiv e.toLinearEquiv.toEquiv]
  refine finsum_congr fun a => ?_
  rw [show H.form (e.toLinearEquiv.toEquiv a) = G.form a from e.map_app a]

/-- `gaussSum_prod` for the orthogonal sum `MetricGroup.prod`. -/
lemma metric_gaussSum_prod {R : Type} [CommRing R] (G H : MetricGroup.{0} Rˣ) (ε : ℤˣ) :
    (G.prod H).gaussSum ε = G.gaussSum ε * H.gaussSum ε :=
  gaussSum_prod G.toPreMetricGroup H.toPreMetricGroup ε

/-- If `q` vanishes on a Lagrangian subgroup `L`, then `Σ_a q(a)^n = |L|` for `n = ±1`:
`Σ_{l ∈ L} b(a, l)^n` is `|L|` for `a ∈ L^⊥ = L` and `0` otherwise. -/
lemma finsum_zpow_eq_card_of_isLagrangian {R : Type} [CommRing R] [IsDomain R]
    [CharZero R] {G : Type} [AddCommGroup G] [Finite G] (Q : QuadraticMap ℤ G (Additive Rˣ))
    {n : ℤ} (hn : n = 1 ∨ n = -1) {L : Submodule ℤ G} (hL : Q.IsLagrangian L) :
    ∑ᶠ a, ((Additive.toMul (Q a) ^ n : Rˣ) : R) = Nat.card L := by
  classical
  have := Fintype.ofFinite G
  set c : Additive Rˣ → R := fun m => ((Additive.toMul m ^ n : Rˣ) : R) with hc
  have hc_add : ∀ a b, c (a + b) = c a * c b := fun a b => by
    simp only [hc, toMul_add, mul_zpow, Units.val_mul]
  have hc_zero : c 0 = 1 := by simp only [hc, toMul_zero, one_zpow, Units.val_one]
  have hc_one : ∀ m, c m = 1 → m = 0 := fun m hm => by
    have h1 : Additive.toMul m ^ n = 1 := Units.val_eq_one.mp hm
    rcases hn with rfl | rfl <;> simpa only [zpow_one, zpow_neg_one, inv_eq_one, toMul_eq_one]
      using h1
  have hQ : ∀ x l, Q (x + l) = Q x + Q l + QuadraticMap.polar Q x l := fun x l => by
    rw [QuadraticMap.polar]; abel
  have hchar : ∀ x : G, ∑ l : L, c (QuadraticMap.polar Q x l) =
      if x ∈ L then (Nat.card L : R) else 0 := by
    intro x
    split_ifs with hx
    · have h1 : ∀ l : L, c (QuadraticMap.polar Q x l) = 1 := fun l => by
        rw [QuadraticMap.polar, hL.1 _ (L.add_mem hx l.2), hL.1 _ hx, hL.1 _ l.2, sub_zero,
          sub_zero, hc_zero]
      rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Nat.card_eq_fintype_card]
    · let χ : Multiplicative L →* R :=
        { toFun := fun l => c (QuadraticMap.polar Q x ((Multiplicative.toAdd l : L) : G))
          map_one' := by
            simp only [toAdd_one, ZeroMemClass.coe_zero, QuadraticMap.polar_zero_right, hc_zero]
          map_mul' := fun a b => by
            simp only [toAdd_mul, Submodule.coe_add, QuadraticMap.polar_add_right, hc_add] }
      have hχ : χ ≠ 1 := by
        intro h1
        apply hx
        rw [← hL.2]
        intro l hl
        have h2 : χ (Multiplicative.ofAdd ⟨l, hl⟩) = 1 := by
          rw [h1, MonoidHom.one_apply]
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        exact hc_one _ h2
      exact (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl).trans
        (sum_hom_units_eq_zero χ hχ)
  have hsum : (Nat.card L : R) * ∑ a, c (Q a) = Nat.card L * Nat.card L := by
    calc (Nat.card L : R) * ∑ a, c (Q a) = ∑ _l : L, ∑ a, c (Q a) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ = ∑ l : L, ∑ a, c (Q (a + l)) := Finset.sum_congr rfl fun l _ =>
          (Equiv.sum_comp (Equiv.addRight (l : G)) fun a => c (Q a)).symm
      _ = ∑ a, c (Q a) * ∑ l : L, c (QuadraticMap.polar Q a l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hQ, hL.1 _ l.2, add_zero, hc_add]
      _ = ∑ a, if a ∈ L then (Nat.card L : R) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hchar]
          split_ifs with ha
          · rw [hL.1 _ ha, hc_zero, one_mul]
          · rw [mul_zero]
      _ = Nat.card L * Nat.card L := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [finsum_eq_sum_of_fintype]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hsum

/-- The Gauss sum of a pre-metric group with a Lagrangian subgroup `L` is `τ^ε = |L|`. -/
lemma gaussSum_eq_card_of_isLagrangian {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (G : PreMetricGroup.{0} Rˣ) (ε : ℤˣ) {L : Submodule ℤ G.carrier}
    (hL : G.form.IsLagrangian L) : G.gaussSum ε = Nat.card L := by
  unfold PreMetricGroup.gaussSum
  exact finsum_zpow_eq_card_of_isLagrangian G.form (Int.isUnit_iff.mp (Units.isUnit _)) hL

/-- The class of a metric group over `ℤ×` in `W`. -/
def wittClass (G : MetricGroup.{0} ℤˣ) : WittGroup.{0} ℤˣ := Quotient.mk _ G

/-- Characterisation: `0 ∈ W` is the class of the trivial metric group. -/
theorem wittGroup_zero_eq_triv : (0 : WittGroup.{0} ℤˣ) = Quotient.mk _ trivMetric := rfl

/-- Characterisation: `[G] + [G, q⁻¹] = 0` in `W`, i.e. `-[G, q] = [G, q⁻¹]`. -/
theorem wittGroup_mk_add_mk_neg (G : MetricGroup.{0} ℤˣ) :
    wittClass G + wittClass G.neg = 0 :=
  add_neg_cancel (wittClass G)

/-- Characterisation: in `W`, the class of the hyperbolic plane is the class of the trivial group
(`hyp ⊕ 0 ≅ 0 ⊕ hyp` with `0` and `hyp` hyperbolic). -/
theorem wittGroup_hyp_eq_triv :
    (Quotient.mk _ hypMetric : WittGroup.{0} ℤˣ) = Quotient.mk _ trivMetric :=
  Quotient.sound ⟨trivMetric, hypMetric,
    isHyperbolic_of_subsingleton (G := PUnit) 0, hypForm_isHyperbolic,
    ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩⟩

/-- Non-instance: in `W`, the anisotropic class is nonzero. The sign of `τ⁺` over `ℤ` is a stable
invariant: `τ⁺(G ⊕ K) = τ⁺(G) |L|` for `K` with a Lagrangian `L`, and `τ⁺(ell) = -2 < 0 < 1`. -/
theorem wittGroup_ell_ne_triv :
    (Quotient.mk _ ellMetric : WittGroup.{0} ℤˣ) ≠ Quotient.mk _ trivMetric := fun h => by
  obtain ⟨K, L, ⟨LK, hLK⟩, ⟨LL, hLL⟩, ⟨e⟩⟩ := Quotient.exact h
  have h1 := gaussSum_congr e 1
  rw [metric_gaussSum_prod, metric_gaussSum_prod,
    gaussSum_eq_card_of_isLagrangian K.toPreMetricGroup 1 hLK,
    gaussSum_eq_card_of_isLagrangian L.toPreMetricGroup 1 hLL,
    ell_gaussSum, show trivMetric.gaussSum 1 = 1 from gaussSum_trivial 1] at h1
  have h2 : 0 < Nat.card LK := Nat.card_pos
  omega

/-- Characterisation: `[ell] ∈ W` has order `2`: `ell` is `±1`-valued, so `q⁻¹ = q`. -/
theorem wittGroup_ell_add_ell :
    wittClass ellMetric + wittClass ellMetric = 0 := by
  have e : ellMetric.form.IsometryEquiv ellMetric.neg.form :=
    { LinearEquiv.refl ℤ (ZMod 2 × ZMod 2) with
      map_app' := by decide }
  have h : wittClass ellMetric = wittClass ellMetric.neg :=
    Quotient.sound (stableEquiv_of_isometryEquiv e)
  rw [show wittClass ellMetric + wittClass ellMetric =
    wittClass ellMetric + wittClass ellMetric.neg from congrArg _ h]
  exact wittGroup_mk_add_mk_neg ellMetric

/-- `W_2` contains the class of the metric `2`-group `((ℤ/2)², (-1)^{x+xy+y})` of order `4`. -/
theorem ell_mem_primary_two : Quotient.mk _ ellMetric ∈ WittGroup.primary.{0} (M := ℤˣ) 2 :=
  ⟨ellMetric, ⟨2, by
    show Nat.card (ZMod 2 × ZMod 2) = 2 ^ 2; rw [Nat.card_prod, Nat.card_zmod, _root_.sq]⟩, rfl⟩

/-- Non-instance: `W_1 = 0`, so the anisotropic class is not in `W_1`. -/
theorem ell_not_mem_primary_one : Quotient.mk _ ellMetric ∉ WittGroup.primary.{0} (M := ℤˣ) 1 := by
  rintro ⟨G, ⟨n, hG⟩, hGe⟩
  rw [one_pow, Nat.card_eq_one_iff_unique] at hG
  have := hG.1
  have : Subsingleton trivMetric.carrier := inferInstanceAs (Subsingleton PUnit)
  exact wittGroup_ell_ne_triv (hGe.symm.trans (Quotient.sound
    (stableEquiv_of_isometryEquiv (isoOfSubsingleton _ trivMetric.toPreMetricGroup))))

/-- Characterisation: Witt equivalence (`MetricGroup.wittSetoid`) is strictly coarser than
isometry: it relates the hyperbolic plane (order 4) to the trivial group, which are not
isometric. -/
theorem wittSetoid_hyp_triv_not_isometric :
    (MetricGroup.wittSetoid ℤˣ).r hypMetric trivMetric ∧
      IsEmpty (hypMetric.form.IsometryEquiv trivMetric.form) := by
  refine ⟨hypMetric_wittEquiv_triv, ⟨fun e => ?_⟩⟩
  have : Subsingleton trivMetric.carrier := inferInstanceAs (Subsingleton PUnit)
  exact absurd (e.toLinearEquiv.injective (Subsingleton.elim (e (1, 0)) (e 0)))
    (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0)

/-- `ℤ× → ℚ×`. -/
def castLin : Additive ℤˣ →ₗ[ℤ] Additive ℚˣ :=
  (MonoidHom.toAdditive (Units.map (Int.castRingHom ℚ).toMonoidHom)).toIntLinearMap

lemma gaussSum_castLin (Q : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℤˣ)) :
    (⟨ZMod 2 × ZMod 2, castLin.compQuadraticMap Q⟩ : PreMetricGroup.{0} ℚˣ).gaussSum 1 =
      ((∑ a : ZMod 2 × ZMod 2, ((Additive.toMul (Q a) : ℤˣ) : ℤ) : ℤ) : ℚ) := by
  show ∑ᶠ a : ZMod 2 × ZMod 2, _ = _
  rw [finsum_eq_sum_of_fintype, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.val_one, zpow_one]; rfl

/-- `τ⁺` of the hyperbolic plane is `2 ∈ ℚ_{>0}`, so its class is trivial. -/
theorem gaussSumClass_hyp :
    (⟨ZMod 2 × ZMod 2, castLin.compQuadraticMap hypForm⟩ : PreMetricGroup.{0} ℚˣ).gaussSumClass 1
      = 1 := by
  have hτ := gaussSum_castLin hypForm
  rw [show (∑ a : ZMod 2 × ZMod 2, ((Additive.toMul (hypForm a) : ℤˣ) : ℤ)) = 2 by decide] at hτ
  simp only [PreMetricGroup.gaussSumClass]
  rw [dif_neg (by rw [hτ]; norm_num), QuotientGroup.eq_one_iff]
  exact ⟨2, two_pos, by simp only [hτ, Int.cast_ofNat, Units.val_mk0, Rat.cast_ofNat]⟩

/-- `τ⁺((ℤ/2)², (-1)^{x+xy+y}) = -2`, whose class is not trivial (`-1 ∉ ℚ_{>0}`). -/
theorem gaussSumClass_ell :
    (⟨ZMod 2 × ZMod 2, castLin.compQuadraticMap ellForm⟩ : PreMetricGroup.{0} ℚˣ).gaussSumClass 1
      ≠ 1 := by
  have hτ := gaussSum_castLin ellForm
  rw [show (∑ a : ZMod 2 × ZMod 2, ((Additive.toMul (ellForm a) : ℤˣ) : ℤ)) = -2 by decide] at hτ
  simp only [PreMetricGroup.gaussSumClass]
  rw [dif_neg (by rw [hτ]; norm_num), Ne, QuotientGroup.eq_one_iff]
  rintro ⟨r, hr, h⟩
  simp only [hτ, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Units.val_mk0, Rat.cast_eq_id,
    id_eq] at h
  linarith

/-- `q(x) = (-1)^{x²}` on `ℤ/2`, a degenerate quadratic form. -/
def signForm : QuadraticMap ℤ (ZMod 2) (Additive ℤˣ) :=
  ofMul (fun x : ZMod 2 => if x = 0 then (1 : ℤˣ) else -1) (by decide) (by decide)

/-- Degenerate: the Gauss sum class of `(ℤ/2, (-1)^{x²})` over `ℚ` is the class of `1`:
`τ⁺ = 1 - 1 = 0` (a pre-metric group, not metric), the documented value. -/
theorem gaussSumClass_signForm :
    (⟨ZMod 2, castLin.compQuadraticMap signForm⟩ : PreMetricGroup.{0} ℚˣ).gaussSumClass 1 = 1 := by
  have hτ : (⟨ZMod 2, castLin.compQuadraticMap signForm⟩ : PreMetricGroup.{0} ℚˣ).gaussSum 1 =
      0 := by
    show ∑ᶠ a : ZMod 2, _ = _
    rw [finsum_eq_sum_of_fintype]
    have h : ∀ a : ZMod 2, (((Additive.toMul (castLin.compQuadraticMap signForm a)) ^
        ((1 : ℤˣ) : ℤ) : ℚˣ) : ℚ) = ((((Additive.toMul (signForm a)) : ℤˣ) : ℤ) : ℚ) :=
      fun a => by rw [Units.val_one, zpow_one]; rfl
    rw [Finset.sum_congr rfl fun a _ => h a, ← Int.cast_sum]
    exact_mod_cast (by decide : ∑ a : ZMod 2, ((Additive.toMul (signForm a) : ℤˣ) : ℤ) = 0)
  rw [PreMetricGroup.gaussSumClass, dif_pos hτ]

/-- Every element of order `2` in `ℚ×` is `±1`. -/
lemma rat_units_two_torsion (u : ℚˣ) (h : u * u = 1) : u = 1 ∨ u = -1 := by
  rcases mul_self_eq_one_iff.mp (congrArg Units.val h : ((u * u : ℚˣ) : ℚ) = 1) with h' | h'
  exacts [Or.inl (Units.ext h'), Or.inr (Units.ext h')]

lemma castLin_polar (Q : QuadraticMap ℤ (ZMod 2 × ZMod 2) (Additive ℤˣ)) (x y) :
    polarBilin (castLin.compQuadraticMap Q) x y = castLin (polarBilin Q x y) := by
  simp only [polarBilin_apply_apply, polar, LinearMap.compQuadraticMap_apply, map_sub]

lemma castLin_injective : Function.Injective castLin := fun _ _ h =>
  Additive.toMul.injective (Units.ext (Int.cast_injective (α := ℚ)
    (congrArg (fun u : Additive ℚˣ => ((Additive.toMul u : ℚˣ) : ℚ)) h)))

lemma ellQ_surj (a b : ℚˣ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : ∃ x,
    polarBilin (castLin.compQuadraticMap ellForm) x (1, 0) = Additive.ofMul a ∧
      polarBilin (castLin.compQuadraticMap ellForm) x (0, 1) = Additive.ofMul b := by
  simp only [castLin_polar]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [⟨(0, 0), by decide, by decide⟩, ⟨(1, 0), by decide, by decide⟩,
    ⟨(0, 1), by decide, by decide⟩, ⟨(1, 1), by decide, by decide⟩]

/-- The anisotropic metric group `((ℤ/2)², (-1)^{x+xy+y})` over `ℚ×`. -/
abbrev ellMetricQ : MetricGroup.{0} ℚˣ :=
  { carrier := ZMod 2 × ZMod 2, form := castLin.compQuadraticMap ellForm,
    polarNondegenerate := by
      refine ⟨fun x y h => ellMetric.polarNondegenerate.1 (ext4 ?_ ?_), fun f => ?_⟩
      · refine castLin_injective ?_
        rw [← castLin_polar, ← castLin_polar]
        exact LinearMap.congr_fun h _
      · refine castLin_injective ?_
        rw [← castLin_polar, ← castLin_polar]
        exact LinearMap.congr_fun h _
      · have hv : ∀ v : ZMod 2 × ZMod 2, Additive.toMul (f v) = 1 ∨ Additive.toMul (f v) = -1 :=
          fun v => rat_units_two_torsion _ (by
            rw [← toMul_add, ← map_add, (by revert v; decide : ∀ v : ZMod 2 × ZMod 2, v + v = 0) v,
              map_zero, toMul_zero])
        obtain ⟨x, hx1, hx2⟩ := ellQ_surj _ _ (hv (1, 0)) (hv (0, 1))
        exact ⟨x, ext4 hx1 hx2⟩ }

/-- At the W level, `τ⁺` of the anisotropic class over `ℚ` is the class of `-2`, not trivial. -/
theorem wittGroup_gaussSum_ell_ne_zero :
    WittGroup.gaussSum 1 (Quotient.mk _ ellMetricQ : WittGroup.{0} ℚˣ) ≠ 0 := fun h =>
  gaussSumClass_ell (Additive.ofMul.injective h)

/-- A rational `r` not of the form `n ∈ ℤ` is non-zero in `ℚ/ℤ`. -/
lemma ratCoe_ne_zero (r : ℚ) (h : ∀ n : ℤ, (n : ℚ) ≠ r) : (r : AddCircle (1 : ℚ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  exact h n hn

/-- `q(1) = 1/4 ≠ 0` — `quarterQF` is not the zero quadratic function. -/
theorem quarterQF_one_ne_zero : quarterQF 1 ≠ 0 := by
  rw [quarterQF_one]
  refine ratCoe_ne_zero _ fun n hn => ?_
  have h4 : ((4 * n : ℤ) : ℚ) = 1 := by push_cast at hn ⊢; linarith
  have h5 : (4 * n : ℤ) = 1 := by exact_mod_cast h4
  omega

/-- The polar of `quarterQF` at `(1, 1)` is `q(0) - 2 q(1) = -1/2 ≠ 0`, so the
polar `b` of `(ℤ/2, x²/4)` is non-degenerate: it is a metric group (the semion). -/
theorem quarterQF_polar_one_one_ne_zero :
    quarterQF (1 + 1) - quarterQF 1 - quarterQF 1 ≠ 0 := by
  rw [show (1 + 1 : ZMod 2) = 0 by decide, quarterQF_zero, quarterQF_one, ← AddCircle.coe_sub,
    ← AddCircle.coe_sub]
  refine ratCoe_ne_zero _ fun n hn => ?_
  have h2 : ((2 * n : ℤ) : ℚ) = -1 := by push_cast at hn ⊢; linarith
  have h3 : (2 * n : ℤ) = -1 := by exact_mod_cast h2
  omega

/-- `n ↦ n / 2` as a homomorphism `ℤ/2 → ℚ/ℤ`. -/
noncomputable def half : ZMod 2 →+ AddCircle (1 : ℚ) :=
  ZMod.lift 2 ⟨(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    ((AddMonoidHom.mulRight (1 / 2 : ℚ)).comp (Int.castAddHom ℚ)),
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by norm_num⟩)⟩

lemma half_natCast (n : ℕ) : half (n : ZMod 2) = (((n : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← Int.cast_natCast, half, ZMod.lift_coe]
  show (((((n : ℤ) : ℚ) * (1 / 2) : ℚ)) : AddCircle (1 : ℚ)) = _
  congr 1; push_cast; ring

/-- `(a, b) ↦ ab` as a `ℤ/2`-valued quadratic function on `(ℤ/2)²` (the hyperbolic plane). -/
def hyp2 : QuadraticFunction (ZMod 2 × ZMod 2) (ZMod 2) :=
  ⟨fun x => ((x.1.val * x.2.val : ℕ) : ZMod 2), by decide⟩

/-- The hyperbolic quadratic function `q(a, b) = ab / 2 ∈ ℚ/ℤ` on `(ℤ/2)²` (the toric code):
`q(1, 1) = 1/2`, `q = 0` on the other three elements. -/
noncomputable def hypQF : QuadraticFunction (ZMod 2 × ZMod 2) (AddCircle (1 : ℚ)) :=
  pushQF half hyp2

lemma hypQF_zero_zero : hypQF (0, 0) = (((0 : ℕ) : ℚ) / 2 : ℚ) := half_natCast 0

lemma hypQF_zero_one : hypQF (0, 1) = (((0 : ℕ) : ℚ) / 2 : ℚ) := half_natCast 0

lemma hypQF_one_zero : hypQF (1, 0) = (((0 : ℕ) : ℚ) / 2 : ℚ) := half_natCast 0

lemma hypQF_one_one : hypQF (1, 1) = (((1 : ℕ) : ℚ) / 2 : ℚ) := half_natCast 1

/-- `q(1, 1) = 1/2 ≠ 0` — `hypQF` is not the zero quadratic function. -/
theorem hypQF_one_one_ne_zero : hypQF (1, 1) ≠ 0 := by
  rw [hypQF_one_one]
  refine ratCoe_ne_zero _ fun n hn => ?_
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast at hn ⊢; linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- The polar of `hypQF` at `((1, 0), (0, 1))` is `q(1, 1) - q(1, 0) - q(0, 1) = 1/2 ≠ 0`
(the hyperbolic pairing of the two generators), so `((ℤ/2)², ab/2)` is a metric group. -/
theorem hypQF_polar_ne_zero : hypQF ((1, 0) + (0, 1)) - hypQF (1, 0) - hypQF (0, 1) ≠ 0 := by
  rw [show ((1, 0) + (0, 1) : ZMod 2 × ZMod 2) = (1, 1) by decide, hypQF_one_one, hypQF_one_zero,
    hypQF_zero_one, ← AddCircle.coe_sub, ← AddCircle.coe_sub]
  refine ratCoe_ne_zero _ fun n hn => ?_
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast at hn ⊢; linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- `γ(ab/2) = 1 + 1 + 1 + e^{πi} = 2` for the hyperbolic plane (`γ = |G|^{1/2}` times a
root of unity, here `√4 · 1`). -/
theorem gaussBrown_hypQF : hypQF.gaussBrown = 2 := by
  rw [QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  show (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (hypQF (0, 0))) : ℂ) +
    ((AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (hypQF (0, 1))) : ℂ) +
    ((AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (hypQF (1, 0))) : ℂ) +
    (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (hypQF (1, 1))) : ℂ))) = _
  rw [hypQF_zero_zero, hypQF_zero_one, hypQF_one_zero, hypQF_one_one, toCircle_ratCast,
    toCircle_ratCast]
  have h : 2 * (Real.pi : ℂ) * ((((1 : ℕ) : ℚ) / 2 : ℚ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  simp only [CharP.cast_eq_zero, zero_div, Rat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
  norm_num

/-- The sign character `s(x) = (-1)^x` of `ℤ/2` over `ℤ` (a nontrivial homomorphism, a
quadratic function with zero polar) has `Σ_h s(h) = 1 + (-1) = 0`. On a group of even order this
catches a sum over doubles `Σ_g s(2g)` (the source's `s(g²)` summed over `g` instead of over
`h = g²`), which gives `1 + 1 = 2` here; on odd-order groups, where `g ↦ 2g` is bijective, the
two sums agree.
Catalogue: qt-def-generalized-quadratic-gauss-sum. -/
theorem gaussSum_sign_zmod2 :
    QuadraticFunction.gaussSum (⟨fun x => Additive.ofMul ((-1 : ℤˣ) ^ x.val), fun x y z => by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl⟩ :
      QuadraticFunction (ZMod 2) (Additive ℤˣ)) = 0 := by
  rw [QuadraticFunction.gaussSum, finsum_eq_sum_of_fintype]; decide

/-- Test, `gaussSum_zmod5` with the unit `2 ∈ (ℤ/5)×` written out: `Σ_x 2^x = 1 + 2 = 3` on
`ℤ/2`. Catches summing `s(h)⁻¹` (`1 + 3 = 4`).
Catalogue: qt-def-generalized-quadratic-gauss-sum. -/
theorem gaussSum_zmod5_explicit :
    (⟨fun x => Additive.ofMul ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) ^ x.val), by decide⟩ :
      QuadraticFunction (ZMod 2) (Additive (ZMod 5)ˣ)).gaussSum = 3 := by
  rw [QuadraticFunction.gaussSum, finsum_eq_sum_of_fintype]; decide

/-- Every quadratic function on `ℤ/2` with `q(1) = 1/4` has `γ(q) = 1 + e^{2πi/4} = 1 + i`.
Catches the sign of the exponent (`e^{-2πi q}` gives `1 - i`).
Catalogue: qt-def-gauss-brown-invariant. -/
theorem gaussBrown_of_quarter (q : QuadraticFunction (ZMod 2) (AddCircle (1 : ℚ)))
    (h0 : q 0 = ((0 : ℚ) : AddCircle (1 : ℚ))) (h1 : q 1 = ((1 / 4 : ℚ) : AddCircle (1 : ℚ))) :
    q.gaussBrown = 1 + Complex.I := by
  rw [QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  show (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (q 0)) : ℂ) +
    (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (q 1)) : ℂ) = _
  rw [h0, h1, toCircle_ratCast, toCircle_ratCast]
  have h : 2 * (Real.pi : ℂ) * ((1 / 4 : ℚ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]
  simp only [Rat.cast_zero, mul_zero, zero_mul, Complex.exp_zero]

/-- Test, `τ⁺` of `gaussSum_z4` with its form written out: on `(ℤ/4, 2^{x²})` over `ℤ/5`,
`τ⁺ = 1 + 2 + 1 + 2 = 1`. Catches `τ⁺` and `τ⁻` swapped (`τ⁻ = 3`).
Catalogue: qt-def-gauss-sum. -/
theorem gaussSum_z4_explicit :
    (⟨ZMod 4, QuadraticMap.ofMul
      (fun x : ZMod 4 => (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) ^ (x.val ^ 2))
      (by decide) (by decide)⟩ : PreMetricGroup.{0} (ZMod 5)ˣ).gaussSum 1 = 1 :=
  gaussSum_z4.1

/-- Characterisation: Witt equivalence does not imply isometry (the hyperbolic plane is Witt
equivalent to the trivial group). Catches comparing the metric groups instead of their anisotropic
parts.
Catalogue: qt-def-witt-equivalence. -/
theorem wittEquiv_not_imp_isometric : ¬ ∀ G H : MetricGroup.{0} ℤˣ, G.WittEquiv H →
    Nonempty (G.form.IsometryEquiv H.form) := fun h =>
  (h _ _ hypMetric_wittEquiv_triv).elim wittSetoid_hyp_triv_not_isometric.2.false

/-- Characterisation: the relation of `MetricGroup.wittSetoid` does not imply isometry. Catches a
setoid that relates isometric metric groups only.
Catalogue: qt-def-witt-equivalence. -/
theorem wittSetoid_not_imp_isometric : ¬ ∀ G H : MetricGroup.{0} ℤˣ,
    (MetricGroup.wittSetoid ℤˣ).r G H → Nonempty (G.form.IsometryEquiv H.form) := fun h =>
  (h _ _ wittSetoid_hyp_triv_not_isometric.1).elim wittSetoid_hyp_triv_not_isometric.2.false

/-- Non-instance: `W_1 ≠ W` over `ℤ×` (the anisotropic class of order `4` is not in `W_1`).
Catches dropping the order condition of `WittGroup.primary`.
Catalogue: qt-def-witt-group-of-quadratic-forms-on-finite-abelian-groups. -/
theorem primary_one_ne_top : WittGroup.primary.{0} (M := ℤˣ) 1 ≠ ⊤ := fun h => by
  have hm : wittClass ellMetric ∉ WittGroup.primary.{0} (M := ℤˣ) 1 := ell_not_mem_primary_one
  rw [h] at hm
  exact hm (AddSubgroup.mem_top _)

/-- Characterisation: `W_2 ≠ 0` over `ℤ×` (it holds the class of a metric group of order `4`).
Over `ℤ×` no metric group has order `2`, so this catches `W_p` built from order `p` only.
Catalogue: qt-def-witt-group-of-quadratic-forms-on-finite-abelian-groups. -/
theorem primary_two_ne_bot : WittGroup.primary.{0} (M := ℤˣ) 2 ≠ ⊥ := fun h => by
  have hm : wittClass ellMetric ∈ WittGroup.primary.{0} (M := ℤˣ) 2 := ell_mem_primary_two
  rw [h, AddSubgroup.mem_bot] at hm
  exact wittGroup_ell_ne_triv (hm.trans wittGroup_zero_eq_triv)

/-- Characterisation: `τ⁺ : W → ℚ_cyc^× / ℚ_{>0}` is not the zero homomorphism over `ℚ`.
Catalogue: qt-con-the-gauss-sum-homomorphisms-w-k-cyc-q-0. -/
theorem wittGroup_gaussSum_not_zero :
    ¬ ∀ x : WittGroup.{0} ℚˣ, WittGroup.gaussSum 1 x = 0 := fun h =>
  wittGroup_gaussSum_ell_ne_zero (h _)

/-- Non-instance: `-1 ∉ ℚ_{>0}` inside `ℚ_cyc^×`. Catches taking all of `ℚ^×`.
Catalogue: qt-con-the-gauss-sum-homomorphisms-w-k-cyc-q-0. -/
theorem neg_one_not_mem_cyclotomicPosRat :
    (-1 : (Subfield.cyclotomic ℚ)ˣ) ∉ Subfield.cyclotomicPosRat ℚ := by
  rintro ⟨r, hr, h⟩
  have h' : (-1 : ℚ) = r := by simpa using h
  linarith

/-- Degenerate: a form on `ℤ/2` over `ℚ` with `q(1) = -1` has `τ⁺ = 1 - 1 = 0`, and its class is
the documented value, the class of `1`. Catches another junk value (the class of `-1`).
Catalogue: qt-con-the-gauss-sum-homomorphisms-w-k-cyc-q-0. -/
theorem gaussSumClass_of_sign (Q : QuadraticMap ℤ (ZMod 2) (Additive ℚˣ))
    (h1 : Q 1 = Additive.ofMul (-1)) :
    (⟨ZMod 2, Q⟩ : PreMetricGroup.{0} ℚˣ).gaussSumClass 1 = 1 := by
  have hτ : (⟨ZMod 2, Q⟩ : PreMetricGroup.{0} ℚˣ).gaussSum 1 = 0 := by
    show ∑ᶠ a : ZMod 2, _ = _
    rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide), QuadraticMap.map_zero, h1]
    simp
  rw [PreMetricGroup.gaussSumClass, dif_pos hτ]

/-- The opposite `-q` of a quadratic function. -/
def negQF {G A : Type} [AddCommGroup G] [AddCommGroup A] (q : QuadraticFunction G A) :
    QuadraticFunction G A :=
  pushQF (-AddMonoidHom.id A) q

/-- The orthogonal sum `q ⊕ q'` of two quadratic functions: `(x, y) ↦ q x + q' y`. -/
def sumQF {G G' A : Type} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup A]
    (q : QuadraticFunction G A) (q' : QuadraticFunction G' A) : QuadraticFunction (G × G') A :=
  ⟨fun p => q p.1 + q' p.2, fun x y z => by
    have h := q.polar_add_left x.1 y.1 z.1
    have h' := q'.polar_add_left x.2 y.2 z.2
    simp only [Prod.fst_add, Prod.snd_add]
    calc q.toFun (x.1 + y.1 + z.1) + q'.toFun (x.2 + y.2 + z.2) -
          (q.toFun (x.1 + y.1) + q'.toFun (x.2 + y.2)) - (q.toFun z.1 + q'.toFun z.2)
        = (q.toFun (x.1 + y.1 + z.1) - q.toFun (x.1 + y.1) - q.toFun z.1) +
          (q'.toFun (x.2 + y.2 + z.2) - q'.toFun (x.2 + y.2) - q'.toFun z.2) := by abel
      _ = _ := by rw [h, h']; abel⟩

/-- Property: the Gauss–Brown invariant of the opposite function is the complex conjugate,
`γ(-q) = conj γ(q)`. -/
theorem gaussBrown_negQF {G : Type} [AddCommGroup G] [Finite G]
    (q : QuadraticFunction G (AddCircle (1 : ℚ))) :
    (negQF q).gaussBrown = (starRingEnd ℂ) q.gaussBrown := by
  have := Fintype.ofFinite G
  rw [QuadraticFunction.gaussBrown, QuadraticFunction.gaussBrown, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (-(q x))) : ℂ) = _
  rw [map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- Property: the Gauss–Brown invariant is multiplicative for orthogonal sums,
`γ(q ⊕ q') = γ(q) γ(q')`. -/
theorem gaussBrown_sumQF {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Finite G] [Finite G']
    (q : QuadraticFunction G (AddCircle (1 : ℚ))) (q' : QuadraticFunction G' (AddCircle (1 : ℚ))) :
    (sumQF q q').gaussBrown = q.gaussBrown * q'.gaussBrown := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  rw [QuadraticFunction.gaussBrown, QuadraticFunction.gaussBrown, QuadraticFunction.gaussBrown,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  show (AddCircle.toCircle (QuotientAddGroup.map _ _ _ _ (q x + q' y)) : ℂ) = _
  rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- For `q(x) = x²/4` on `ℤ/2`, `γ(-q) = 1 - i`. -/
theorem gaussBrown_negQF_quarterQF : (negQF quarterQF).gaussBrown = 1 - Complex.I := by
  rw [gaussBrown_negQF, gaussBrown_quarterQF, map_add, map_one, Complex.conj_I]
  ring

/-- For `q(x) = x²/4` on `ℤ/2`, `γ(q ⊕ q) = (1 + i)² = 2i`; with the opposite function,
`γ(q ⊕ -q) = (1 + i)(1 - i) = 2`, the order of `ℤ/2`. -/
theorem gaussBrown_sumQF_quarterQF :
    (sumQF quarterQF quarterQF).gaussBrown = 2 * Complex.I ∧
      (sumQF quarterQF (negQF quarterQF)).gaussBrown = 2 := by
  rw [gaussBrown_sumQF, gaussBrown_sumQF, gaussBrown_negQF_quarterQF, gaussBrown_quarterQF]
  exact ⟨by linear_combination Complex.I_mul_I, by linear_combination -Complex.I_mul_I⟩

/-! ### The Witt group over a field and its primary parts -/

section WittGroupField

variable {k : Type} [Field k]

/-- The class of a metric group over a field in the Witt group. -/
def wittMk (G : MetricGroup.{0} kˣ) : WittGroup.{0} kˣ :=
  Quotient.mk _ G

/-- The classes of two metric groups in the Witt group are equal exactly when the two are Witt
equivalent, that is, when their anisotropic metric groups are isometric: the quotient by stable
equivalence is the quotient by the source's relation. -/
theorem wittMk_eq_wittMk_iff (G H : MetricGroup.{0} kˣ) :
    wittMk G = wittMk H ↔ G.IsWittEquivalent H := by
  refine ⟨fun h => ?_, fun h => Quotient.sound ?_⟩
  · exact GaussSumWitt.wittEquiv_iff_exists.mp
      (GaussSumWitt.wittEquiv_of_stableEquiv (Quotient.exact h))
  · exact GaussSumWitt.stableEquiv_of_wittEquiv (GaussSumWitt.wittEquiv_iff_exists.mpr h)

/-- The class of a metric group is zero exactly when the group is hyperbolic, that is, has a
Lagrangian subgroup. -/
theorem wittMk_eq_zero_iff (G : MetricGroup.{0} kˣ) : wittMk G = 0 ↔ G.form.IsHyperbolic := by
  constructor
  · intro h
    obtain ⟨K, L, hK, hL, ⟨e⟩⟩ := Quotient.exact h
    exact GaussSumWitt.isHyperbolic_of_isHyperbolic_prod G K hK
      (GaussSumWitt.isHyperbolic_of_isometryEquiv e
        (GaussSumWitt.isHyperbolic_prod GaussSumWitt.trivial_isHyperbolic hL))
  · intro h
    exact Quotient.sound ⟨MetricGroup.trivial, G, GaussSumWitt.trivial_isHyperbolic, h,
      ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩⟩

/-- The order of a hyperbolic metric group is a square: it is the square of the order of a
Lagrangian subgroup. -/
theorem card_eq_sq_of_isHyperbolic (G : MetricGroup.{0} kˣ) (h : G.form.IsHyperbolic) :
    ∃ n : ℕ, Nat.card G.carrier = n ^ 2 := by
  obtain ⟨L, hL⟩ := h
  have h1 := GaussSumWitt.card_mul_card_orthogonal G L
  rw [hL.2] at h1
  exact ⟨Nat.card L, by rw [pow_two, h1]⟩

/-- If two metric groups have the same class in the Witt group, then the product of their orders
is a square. -/
theorem card_mul_card_eq_sq_of_wittMk_eq {G H : MetricGroup.{0} kˣ} (h : wittMk G = wittMk H) :
    ∃ n : ℕ, Nat.card G.carrier * Nat.card H.carrier = n ^ 2 := by
  have h0 : wittMk (G.prod H.neg) = 0 := by
    show wittMk G + -wittMk H = 0
    rw [h, add_neg_cancel]
  obtain ⟨n, hn⟩ := card_eq_sq_of_isHyperbolic _ ((wittMk_eq_zero_iff _).mp h0)
  exact ⟨n, by rw [← hn]; exact (Nat.card_prod _ _).symm⟩

/-- For a prime `p`, the subgroup `W_p` consists of the classes of the metric groups whose
underlying group is a `p`-group: every element is killed by a power of `p`. -/
theorem mem_primary_iff_forall_pow_smul {p : ℕ} (hp : p.Prime) (x : WittGroup.{0} kˣ) :
    x ∈ WittGroup.primary p ↔
      ∃ G : MetricGroup.{0} kˣ, (∀ g : G.carrier, ∃ n : ℕ, p ^ n • g = 0) ∧ wittMk G = x := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨G, ⟨n, hn⟩, rfl⟩
    exact ⟨G, fun g => ⟨n, by rw [← hn]; exact card_nsmul_eq_zero'⟩, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    have h : IsPGroup p (Multiplicative G.carrier) := fun g => by
      obtain ⟨n, hn⟩ := hG (Multiplicative.toAdd g)
      exact ⟨n, congrArg Multiplicative.ofAdd hn⟩
    exact ⟨G, (IsPGroup.iff_card (G := Multiplicative G.carrier)).mp h, rfl⟩

/-- The class of a metric group lies in `W_p` exactly when the group is Witt equivalent to a
metric group whose underlying group is a `p`-group. -/
theorem wittMk_mem_primary_iff_isWittEquivalent {p : ℕ} (hp : p.Prime) (G : MetricGroup.{0} kˣ) :
    wittMk G ∈ WittGroup.primary p ↔
      ∃ H : MetricGroup.{0} kˣ, (∀ h : H.carrier, ∃ n : ℕ, p ^ n • h = 0) ∧
        G.IsWittEquivalent H := by
  rw [mem_primary_iff_forall_pow_smul hp]
  exact ⟨fun ⟨H, hH, h⟩ => ⟨H, hH, (wittMk_eq_wittMk_iff G H).mp h.symm⟩,
    fun ⟨H, hH, h⟩ => ⟨H, hH, ((wittMk_eq_wittMk_iff G H).mpr h).symm⟩⟩

/-- The subgroup `W_p` is closed under the addition of the Witt group, which is the orthogonal
sum, and under taking the inverse form. -/
theorem wittMk_prod_mem_primary (p : ℕ) {G H : MetricGroup.{0} kˣ}
    (hG : wittMk G ∈ WittGroup.primary p) (hH : wittMk H ∈ WittGroup.primary p) :
    wittMk (G.prod H) ∈ WittGroup.primary p ∧ wittMk G.neg ∈ WittGroup.primary p :=
  ⟨(WittGroup.primary p).add_mem hG hH, (WittGroup.primary p).neg_mem hG⟩

/-- The class of a metric group of prime order `ℓ` does not lie in `W_p` for a prime `p ≠ ℓ`:
the product of the orders of two metric groups in one class is a square, and `ℓ * p ^ n` is
not. -/
theorem wittMk_not_mem_primary_of_card_eq {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    (G : MetricGroup.{0} kˣ) (hG : Nat.card G.carrier = ℓ) :
    wittMk G ∉ WittGroup.primary p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rintro ⟨H, ⟨n, hn⟩, hH⟩
  obtain ⟨m, hm⟩ := card_mul_card_eq_sq_of_wittMk_eq (G := H) (H := G) hH
  rw [hn, hG] at hm
  have h1 : padicValNat ℓ (p ^ n * ℓ) = 1 := by
    simpa using padicValNat_mul_pow_right (p := p) (q := ℓ) n 1 hne
  rw [hm, padicValNat.pow] at h1
  omega

/-- The addition of the Witt group is the orthogonal sum: `[G] + [H] = [G ⊕ H]`. -/
theorem wittMk_prod (G H : MetricGroup.{0} kˣ) : wittMk (G.prod H) = wittMk G + wittMk H :=
  rfl

/-- The form of the orthogonal sum is `(x, y) ↦ q₁(x) q₂(y)`. -/
theorem toMul_prod_form (G H : MetricGroup.{0} kˣ) (x : G.carrier) (y : H.carrier) :
    Additive.toMul ((G.prod H).form (x, y)) =
      Additive.toMul (G.form x) * Additive.toMul (H.form y) :=
  rfl

/-- The inverse of the class of `(G, q)` is the class of `(G, q⁻¹)`. -/
theorem wittMk_neg (G : MetricGroup.{0} kˣ) : wittMk G.neg = -wittMk G :=
  rfl

/-- The form of `G.neg` is `x ↦ q(x)⁻¹`, on the same group. -/
theorem toMul_neg_form (G : MetricGroup.{0} kˣ) (x : G.carrier) :
    Additive.toMul (G.neg.form x) = (Additive.toMul (G.form x))⁻¹ :=
  rfl

/-- The zero of the Witt group is the class of the metric group with one element. -/
theorem wittMk_trivial : wittMk (MetricGroup.trivial : MetricGroup.{0} kˣ) = 0 :=
  rfl

/-- Every element of the Witt group is the class of a metric group. -/
theorem wittMk_surjective : Function.Surjective (wittMk (k := k)) :=
  Quotient.mk_surjective

/-- The Witt group is the direct sum of the subgroups `W_p`, taken over all primes `p`. -/
theorem isInternal_primary :
    DirectSum.IsInternal fun p : Nat.Primes => WittGroup.primary.{0} (M := kˣ) (p : ℕ) :=
  GaussSumWitt.isInternal_primary

/-- The subgroups `W_p` and `W_q` at distinct primes meet in zero. -/
theorem primary_inf_primary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    WittGroup.primary.{0} (M := kˣ) p ⊓ WittGroup.primary q = ⊥ :=
  GaussSumWitt.primary_inf_primary hp hq hpq

/-- The class of a metric group is a sum of classes in the subgroups `W_p`: it lies in their
supremum. -/
theorem wittMk_mem_iSup_primary (G : MetricGroup.{0} kˣ) :
    wittMk G ∈ ⨆ p : Nat.Primes, WittGroup.primary.{0} (M := kˣ) (p : ℕ) :=
  GaussSumWitt.mk_mem_iSup_primary G

/-- A class represented by two metric groups of coprime orders is zero. -/
theorem wittMk_eq_zero_of_coprime {G H : MetricGroup.{0} kˣ} (h : wittMk G = wittMk H)
    (hc : (Nat.card G.carrier).Coprime (Nat.card H.carrier)) : wittMk G = 0 :=
  GaussSumWitt.mk_eq_zero_of_coprime G H h hc

/-- A metric group with one element is hyperbolic. -/
theorem isHyperbolic_of_card_eq_one (G : MetricGroup.{0} kˣ) (h : Nat.card G.carrier = 1) :
    G.form.IsHyperbolic := by
  have : Subsingleton G.carrier := (Nat.card_eq_one_iff_unique.mp h).1
  exact ⟨⊥, fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero],
    Submodule.ext fun x => by
      rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)⟩

/-- Outside the primes the same formula is used; at `p = 1` it gives the zero subgroup, the only
group of order a power of `1` being trivial. -/
theorem primary_one_eq_bot : WittGroup.primary.{0} (M := kˣ) 1 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨G, ⟨n, hn⟩, rfl⟩
  rw [one_pow] at hn
  exact (wittMk_eq_zero_iff G).mpr (isHyperbolic_of_card_eq_one G hn)

/-- At `p = 0` the formula gives the zero subgroup as well: a group has order `0 ^ n` only for
`n = 0`. -/
theorem primary_zero_eq_bot : WittGroup.primary.{0} (M := kˣ) 0 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr ?_
  rintro _ ⟨G, ⟨n, hn⟩, rfl⟩
  have hpos : 0 < Nat.card G.carrier := Nat.card_pos
  rcases n with _ | n
  · rw [pow_zero] at hn
    exact (wittMk_eq_zero_iff G).mpr (isHyperbolic_of_card_eq_one G hn)
  · rw [zero_pow (Nat.succ_ne_zero n)] at hn
    omega

/-- At a power of a prime the formula gives a subgroup of `W_p`. -/
theorem primary_pow_le (p j : ℕ) :
    WittGroup.primary.{0} (M := kˣ) (p ^ j) ≤ WittGroup.primary p := by
  rintro _ ⟨G, ⟨n, hn⟩, rfl⟩
  exact ⟨G, ⟨j * n, by rw [hn, pow_mul]⟩, rfl⟩

/-- Witt equivalence does not depend on the maximal isotropic subgroups that are chosen: for a
maximal isotropic subgroup `I` of `G` and a maximal isotropic subgroup `J` of `H`, the metric
groups `G` and `H` are Witt equivalent exactly when `I^⊥ / I` and `J^⊥ / J` are isometric. -/
theorem wittEquiv_iff_of_maximal (G H : MetricGroup.{0} kˣ) {I : Submodule ℤ G.carrier}
    {J : Submodule ℤ H.carrier}
    (hI : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) I)
    (hJ : Maximal (fun K : Submodule ℤ H.carrier => ∀ x ∈ K, H.form x = 0) J) :
    G.WittEquiv H ↔
      Nonempty ((G.subquotient I hI.1).form.IsometryEquiv (H.subquotient J hJ.1).form) := by
  obtain ⟨fG⟩ := GaussSumWitt.subquotient_isometric_anisotropicSubquotient G hI
  obtain ⟨fH⟩ := GaussSumWitt.subquotient_isometric_anisotropicSubquotient H hJ
  exact ⟨fun ⟨e⟩ => ⟨(fG.trans e).trans fH.symm⟩, fun ⟨e⟩ => ⟨(fG.symm.trans e).trans fH⟩⟩

/-- The relation of `MetricGroup.wittSetoid` does not depend on the maximal isotropic subgroups
that are chosen: it holds exactly when the subquotients `I^⊥ / I` and `J^⊥ / J` by any maximal
isotropic subgroups `I` of `G` and `J` of `H` are isometric. -/
theorem wittSetoid_r_iff_of_maximal (G H : MetricGroup.{0} kˣ) {I : Submodule ℤ G.carrier}
    {J : Submodule ℤ H.carrier}
    (hI : Maximal (fun K : Submodule ℤ G.carrier => ∀ x ∈ K, G.form x = 0) I)
    (hJ : Maximal (fun K : Submodule ℤ H.carrier => ∀ x ∈ K, H.form x = 0) J) :
    (MetricGroup.wittSetoid kˣ).r G H ↔
      Nonempty ((G.subquotient I hI.1).form.IsometryEquiv (H.subquotient J hJ.1).form) :=
  wittEquiv_iff_of_maximal G H hI hJ

/-- The Witt group is the set of the classes of metric groups for Witt equivalence: two metric
groups have the same class exactly when the anisotropic metric groups that correspond to them
are isometric. -/
theorem wittMk_eq_wittMk_iff_wittEquiv (G H : MetricGroup.{0} kˣ) :
    wittMk G = wittMk H ↔ G.WittEquiv H :=
  ⟨fun h => GaussSumWitt.wittEquiv_of_stableEquiv (Quotient.exact h),
    fun h => Quotient.sound (GaussSumWitt.stableEquiv_of_wittEquiv h)⟩

/-- Two metric groups with isometric forms are Witt equivalent: the anisotropic metric groups
that correspond to them are isometric, whatever maximal isotropic subgroups are chosen. -/
theorem wittEquiv_of_isometryEquiv {G H : MetricGroup.{0} kˣ} (e : G.form.IsometryEquiv H.form) :
    G.WittEquiv H :=
  GaussSumWitt.wittEquiv_of_stableEquiv (Quotient.exact (GaussSumWitt.mk_eq_of_isometryEquiv e))

end WittGroupField

/-- Over the complex numbers the semion `(ℤ/2, i^{x²})` is a metric `2`-group, so its class lies
in `W_2`; it lies in no `W_p` for an odd prime `p`, and it is not zero, since `2` is not a
square. -/
theorem wittMk_semMetric :
    wittMk MetricGroupSanity.semMetric ∈ WittGroup.primary 2 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → wittMk MetricGroupSanity.semMetric ∉ WittGroup.primary p) ∧
        wittMk MetricGroupSanity.semMetric ≠ 0 := by
  have h2 : Nat.card MetricGroupSanity.semMetric.carrier = 2 := by
    show Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card]
    rfl
  refine ⟨⟨_, ⟨1, by rw [h2, pow_one]⟩, rfl⟩, fun p hp hne =>
    wittMk_not_mem_primary_of_card_eq hp Nat.prime_two (Ne.symm hne) _ h2, fun h => ?_⟩
  obtain ⟨n, hn⟩ := card_eq_sq_of_isHyperbolic _ ((wittMk_eq_zero_iff _).mp h)
  rw [h2] at hn
  have h1 : padicValNat 2 (n ^ 2) = 1 := by
    rw [← hn]
    exact padicValNat_self
  rw [padicValNat.pow] at h1
  omega

/-- Over the complex numbers `W_3` is not the whole Witt group, and `W_2` is not zero. -/
theorem primary_three_ne_top : WittGroup.primary.{0} (M := ℂˣ) 3 ≠ ⊤ := fun h =>
  wittMk_semMetric.2.1 3 Nat.prime_three (by norm_num) (h ▸ AddSubgroup.mem_top _)

/-- Over the complex numbers `W_2` is not zero. -/
theorem primary_two_ne_bot_complex : WittGroup.primary.{0} (M := ℂˣ) 2 ≠ ⊥ := fun h =>
  wittMk_semMetric.2.2 ((AddSubgroup.mem_bot).mp (h ▸ wittMk_semMetric.1))

end GaussSumSanity
