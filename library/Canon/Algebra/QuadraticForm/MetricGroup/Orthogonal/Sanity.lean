import Canon.Algebra.QuadraticForm.MetricGroup.Orthogonal
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

universe u v

open CategoryTheory

namespace QuadraticMap.OrthogonalSanity

/-- The form `q(x) = x²` on `ZMod n`, as a quadratic map over `ℤ`. -/
abbrev sqForm (n : ℕ) : QuadraticMap ℤ (ZMod n) (ZMod n) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mul ℤ (ZMod n))

/-- `sqForm n x = x * x`. -/
theorem sqForm_apply (n : ℕ) (x : ZMod n) : sqForm n x = x * x := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.mul_apply']

/-- Multiplication by `2` on `ZMod 5`. -/
def twice5 : ZMod 5 ≃ₗ[ℤ] ZMod 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  map_add' x y := mul_add 2 x y
  map_smul' c x := by simp only [zsmul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by
    have key : ∀ y : ZMod 5, 3 * (2 * y) = y := by decide
    exact key x
  right_inv x := by
    have key : ∀ y : ZMod 5, 2 * (3 * y) = y := by decide
    exact key x

/-- A class `[n]` is trivial in `ℚ×_{>0}/(ℚ×_{>0})²` when `n = m²`. -/
theorem squareClass_mk_eq_one {n : ℕ} (hn : (n : ℚ≥0) ≠ 0) (m : ℕ) (hm : n = m * m) :
    (QuotientGroup.mk (Units.mk0 (n : ℚ≥0) hn) : NNRat.SquareClass) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  have hm0 : (m : ℚ≥0) ≠ 0 := by
    intro h; apply hn; rw [hm, Nat.cast_mul, h, zero_mul]
  exact ⟨Units.mk0 (m : ℚ≥0) hm0, Units.ext (by
    simp only [powMonoidHom_apply, pow_two, Units.val_mul, Units.val_mk0, hm, Nat.cast_mul,
      Units.mk0_mul])⟩

/-- A class `[n]` is nontrivial in `ℚ×_{>0}/(ℚ×_{>0})²` when `n` is not a square. -/
theorem squareClass_mk_ne_one {n : ℕ} (hn : (n : ℚ≥0) ≠ 0) (hsq : ¬ IsSquare n) :
    (QuotientGroup.mk (Units.mk0 (n : ℚ≥0) hn) : NNRat.SquareClass) ≠ 1 := by
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  obtain ⟨y, hy⟩ := h
  apply hsq
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨((y : ℚ≥0) : ℚ), ?_⟩
  have := congrArg (fun w : (ℚ≥0)ˣ => ((w : ℚ≥0) : ℚ)) hy
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, NNRat.cast_pow, Units.val_mk0,
    NNRat.cast_natCast] at this
  rw [← this, pow_two]

/-- `3` is not a square. -/
theorem not_isSquare_three : ¬ IsSquare 3 := by
  rintro ⟨r, hr⟩
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

/-- `g - 1 = -2` is onto on `ZMod 3` for `g = -1`. -/
theorem range_neg_sub_one_zmod3 :
    LinearMap.range (((LinearEquiv.neg ℤ : ZMod 3 ≃ₗ[ℤ] ZMod 3) : ZMod 3 →ₗ[ℤ] ZMod 3) -
      LinearMap.id) = ⊤ := by
  have key : ∀ z : ZMod 3, -z - z = z := by decide
  refine eq_top_iff.2 fun y _ => ⟨y, ?_⟩
  rw [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearEquiv.neg_apply, LinearMap.id_apply]
  exact key y

/-- `g - 1 = -2` is onto on `(ZMod 3)²` for `g = -1`. -/
theorem range_neg_sub_one_zmod3sq :
    LinearMap.range (((LinearEquiv.neg ℤ : (ZMod 3 × ZMod 3) ≃ₗ[ℤ] (ZMod 3 × ZMod 3)) :
      (ZMod 3 × ZMod 3) →ₗ[ℤ] (ZMod 3 × ZMod 3)) - LinearMap.id) = ⊤ := by
  have key : ∀ z : ZMod 3 × ZMod 3, -z - z = z := by decide
  refine eq_top_iff.2 fun y _ => ⟨y, ?_⟩
  rw [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearEquiv.neg_apply, LinearMap.id_apply]
  exact key y

/-- `|⊤| = |E|`. -/
theorem card_top (E : Type*) [AddCommGroup E] :
    Nat.card (⊤ : Submodule ℤ E) = Nat.card E :=
  Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule ℤ E) ≃ₗ[ℤ] E).toEquiv

/-- Characterisation in its easiest instance: `-1 ∈ O(E, q)` for every quadratic form, since
`q(-x) = q(x)`.
Catalogue: rt-def-orthogonal-group. -/
theorem neg_mem_orthogonalGroup {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (Q : QuadraticMap R M N) :
    LinearEquiv.neg R ∈ Q.orthogonalGroup := by
  show ∀ x, Q (LinearEquiv.neg R x) = Q x
  intro x
  rw [LinearEquiv.neg_apply, QuadraticMap.map_neg]

/-- Non-instance: on the metric group `(ZMod 5, x²)`, multiplication by `2` is an automorphism
scaling `q` by `4`, so it is a similitude but not orthogonal.
Catalogue: rt-def-orthogonal-group. -/
theorem twice5_not_mem_orthogonalGroup : twice5 ∉ (sqForm 5).orthogonalGroup := by
  intro h
  have h1 : sqForm 5 (twice5 1) = sqForm 5 1 := h 1
  rw [sqForm_apply, sqForm_apply] at h1
  revert h1
  decide

/-- Degenerate case: for the zero form every automorphism is orthogonal, `O(E, 0) = Aut(E)`.
Catalogue: rt-def-orthogonal-group. -/
theorem orthogonalGroup_zero (E : Type*) [AddCommGroup E] :
    (0 : QuadraticMap ℤ E ℤ).orthogonalGroup = ⊤ :=
  eq_top_iff.2 fun _ _ => fun _ => rfl

/-- Degenerate case: `det(1) = 1`, since `(1 - 1)E = 0` has order `1` (the fixed-point count `|E|`
would give the class of `|E|`).
Catalogue: rt-con-determinant-type-invariant-orthogonal-transformation-metric-. -/
theorem squareClassDet_one (E : Type*) [AddCommGroup E] [Finite E] :
    (1 : E ≃ₗ[ℤ] E).squareClassDet = 1 := by
  have h : LinearMap.range (((1 : E ≃ₗ[ℤ] E) : E →ₗ[ℤ] E) - LinearMap.id) = ⊥ := by
    rw [LinearEquiv.coe_toLinearMap_one, sub_self, LinearMap.range_zero]
  exact squareClass_mk_eq_one _ 1 (by
    rw [h]
    simp only [Submodule.mem_bot, Nat.card_eq_fintype_card, Fintype.card_unique, mul_one])

/-- For `g = -1` on `ZMod 3`, `(g - 1)E = E` has order `3`, so `det(g) = [3] ≠ 1`
(matching the linear determinant `-1` over `F_3`, Remark 2.10).
Catalogue: rt-con-determinant-type-invariant-orthogonal-transformation-metric-. -/
theorem squareClassDet_neg_zmod3 :
    (LinearEquiv.neg ℤ : ZMod 3 ≃ₗ[ℤ] ZMod 3).squareClassDet ≠ 1 :=
  squareClass_mk_ne_one _ (by
    rw [range_neg_sub_one_zmod3, card_top, Nat.card_zmod]
    exact not_isSquare_three)

/-- For `g = -1` on `(ZMod 3)²`, `(g - 1)E = E` has order `9`, a square, so
`det(g) = 1` although `g ≠ 1` (the linear determinant of `-1` on `F_3²` is `1`).
Catalogue: rt-con-determinant-type-invariant-orthogonal-transformation-metric-. -/
theorem squareClassDet_neg_zmod3sq :
    (LinearEquiv.neg ℤ : (ZMod 3 × ZMod 3) ≃ₗ[ℤ] (ZMod 3 × ZMod 3)).squareClassDet = 1 :=
  squareClass_mk_eq_one _ 3 (by rw [range_neg_sub_one_zmod3sq, card_top, Nat.card_prod,
    Nat.card_zmod])

/-- Test (Remark 2.10): on the metric group `(ZMod 3, x²)`, `-1 ∈ O(E, q)` has linear
determinant `-1` over `F_3` and is not in `SO(E, q)`.
Catalogue: rt-def-special-orthogonal-group. -/
theorem neg_not_mem_metricSpecialOrthogonalGroup_zmod3 :
    LinearEquiv.neg ℤ ∉ (sqForm 3).metricSpecialOrthogonalGroup :=
  fun h => squareClassDet_neg_zmod3 h.2

/-- Test (Remark 2.10): on `((ZMod 3)², x² + y²)`, `-1` has linear determinant `1` over `F_3`
and lies in `SO(E, q)`.
Catalogue: rt-def-special-orthogonal-group. -/
theorem neg_mem_metricSpecialOrthogonalGroup_zmod3sq :
    LinearEquiv.neg ℤ ∈ ((sqForm 3).prod (sqForm 3)).metricSpecialOrthogonalGroup :=
  ⟨neg_mem_orthogonalGroup _, squareClassDet_neg_zmod3sq⟩

/-- Degenerate case: the identity lies in `SO(E, q)` for every form on every finite group.
Catalogue: rt-def-special-orthogonal-group. -/
theorem one_mem_metricSpecialOrthogonalGroup {E N : Type*} [AddCommGroup E] [Finite E]
    [AddCommMonoid N] [Module ℤ N] (Q : QuadraticMap ℤ E N) :
    (1 : E ≃ₗ[ℤ] E) ∈ Q.metricSpecialOrthogonalGroup :=
  ⟨Q.orthogonalGroup.one_mem, squareClassDet_one E⟩

end QuadraticMap.OrthogonalSanity

namespace LinearMap.BilinForm.OrthogonalSanity

/-- Characterisation in its easiest instance: `-1 ∈ O(W)` for every bilinear form.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem neg_mem_orthogonalGroup {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (B : LinearMap.BilinForm R W) : LinearEquiv.neg R ∈ B.orthogonalGroup := by
  show ∀ x y, B (LinearEquiv.neg R x) (LinearEquiv.neg R y) = B x y
  intro x y
  simp only [LinearEquiv.coe_neg, Pi.neg_apply, id_eq, map_neg, neg_apply, neg_neg]

/-- Non-instance: for `(x, y) = xy` on `ℚ`, scaling by `2` multiplies the form by `4`, so it is
not in `O_1`.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem two_not_mem_orthogonalGroup :
    LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero ∉
      LinearMap.BilinForm.orthogonalGroup (LinearMap.mul ℚ ℚ) := by
  intro h
  have h1 := h 1 1
  norm_num at h1

/-- For `(x, y) = xy` on `ℚ`, `-1 ∈ O_1` has determinant `-1`, so `-1 ∉ SO_1`.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem neg_not_mem_specialOrthogonalGroup :
    LinearEquiv.neg ℚ ∉
      LinearMap.BilinForm.detSpecialOrthogonalGroup (LinearMap.mul ℚ ℚ) := by
  rintro ⟨-, hdet⟩
  have h := congrArg Units.val (MonoidHom.mem_ker.1 hdet)
  rw [LinearEquiv.coe_det, LinearMap.det_ring] at h
  norm_num at h

/-- On `ℚ²`, `-1` has determinant `(-1)² = 1`, so `-1 ∈ SO_2` for every bilinear form.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem neg_mem_specialOrthogonalGroup_two (B : LinearMap.BilinForm ℚ (ℚ × ℚ)) :
    LinearEquiv.neg ℚ ∈ B.detSpecialOrthogonalGroup := by
  refine ⟨neg_mem_orthogonalGroup B, MonoidHom.mem_ker.2 (Units.ext ?_)⟩
  have h : ((LinearEquiv.neg ℚ : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) =
      (-1 : ℚ) • LinearMap.id := LinearMap.ext fun x => by
    simp only [LinearEquiv.coe_coe, LinearEquiv.coe_neg, Pi.neg_apply, id_eq, smul_apply, id_coe,
      neg_smul, one_smul]
  rw [LinearEquiv.coe_det, h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_prod,
    Module.finrank_self]
  norm_num

/-- Degenerate case: for the zero form every automorphism is orthogonal, `O(W, 0) = GL(W)`.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem orthogonalGroup_zero (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W] :
    (0 : LinearMap.BilinForm R W).orthogonalGroup = ⊤ :=
  eq_top_iff.2 fun _ _ => fun _ _ => rfl

/-- Degenerate case: on the zero space `W = PUnit` (`n = 0`), `SO_0` is the whole (trivial)
automorphism group, for every form: the only automorphism has determinant `1`.
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
theorem detSpecialOrthogonalGroup_punit {R : Type*} [CommRing R]
    (B : LinearMap.BilinForm R PUnit) : B.detSpecialOrthogonalGroup = ⊤ := by
  refine eq_top_iff.2 fun g _ => ⟨fun x y => ?_, MonoidHom.mem_ker.2 (Units.ext ?_)⟩
  · exact congrArg₂ (fun a b => B a b) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · rw [LinearEquiv.coe_det, Units.val_one]
    exact LinearMap.det_eq_one_of_subsingleton _

end LinearMap.BilinForm.OrthogonalSanity

namespace Group.TwistedCenterSanity

/-- The group `ZMod 2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator of `Z2`. -/
def gen : Z2 := Multiplicative.ofAdd 1

/-- The sign 3-cocycle `ω(a, b, c) = (-1)^{abc}` on `Z2`. -/
def signCocycle (M : Type) [CommGroup M] [HasDistribNeg M] (a b c : Z2) : M :=
  if Multiplicative.toAdd a = 1 ∧ Multiplicative.toAdd b = 1 ∧ Multiplicative.toAdd c = 1 then -1
  else 1

/-- The unit `2` of `ZMod 5`, a square root of `-1`. -/
def two5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Degenerate case: for the trivial cocycle, `Z(N, 1) = Z(N)` (every `c_z` is `1`).
Catalogue: rt-def-group-z. -/
theorem twistedCenter_one (N : Type*) [Group N] (M : Type*) [CommGroup M] :
    Group.twistedCenter (fun _ _ _ => (1 : M) : N → N → N → M) = Subgroup.center N := by
  ext z
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ => 1, fun _ _ => by
    simp only [mul_one, div_self']⟩⟩

/-- Non-instance: the transposition `(0 1)` is not central in `S₃`, so it is not in `Z(S₃, 1)`.
Catalogue: rt-def-group-z. -/
theorem swap_not_mem_twistedCenter :
    Equiv.swap (0 : Fin 3) 1 ∉
      Group.twistedCenter (fun _ _ _ => (1 : ℚˣ) : Equiv.Perm (Fin 3) → _ → _ → ℚˣ) := by
  rintro ⟨hc, -⟩
  have h := Subgroup.mem_center_iff.1 hc (Equiv.swap 1 2)
  revert h
  decide

/-- Characterisation (coboundary, not pointwise triviality): for the sign cocycle on `Z2` with
values in `(ZMod 5)ˣ`, `c_g(g, g) = -1 ≠ 1`, yet `c_g = ∂r` with `r(g) = 2`, `2² = -1`, so
`g ∈ Z(Z2, ω)`.
Catalogue: rt-def-group-z. -/
theorem gen_mem_twistedCenter_zmod5 :
    signCocycle (ZMod 5)ˣ gen gen gen * signCocycle (ZMod 5)ˣ gen gen gen /
        signCocycle (ZMod 5)ˣ gen gen gen ≠ 1 ∧
      gen ∈ Group.twistedCenter (signCocycle (ZMod 5)ˣ) := by
  refine ⟨by decide, Subgroup.mem_center_iff.2 fun _ => mul_comm _ _,
    fun a => if Multiplicative.toAdd a = 1 then two5 else 1, ?_⟩
  decide

/-- Non-instance: with values in `(ZMod 3)ˣ`, where `-1` is not a square, `c_g` is not a
coboundary, so `g ∉ Z(Z2, ω)` although `g` is central.
Catalogue: rt-def-group-z. -/
theorem gen_not_mem_twistedCenter_zmod3 : gen ∉ Group.twistedCenter (signCocycle (ZMod 3)ˣ) := by
  rintro ⟨-, r, hr⟩
  have h1 := hr 1 1
  have h2 := hr gen gen
  rw [mul_one] at h1
  rw [show gen * gen = 1 by decide] at h2
  have key : ∀ u w : (ZMod 3)ˣ,
      w * w / w = signCocycle (ZMod 3)ˣ 1 1 1 * signCocycle (ZMod 3)ˣ 1 1 1 /
        signCocycle (ZMod 3)ˣ 1 1 1 →
      u * u / w = signCocycle (ZMod 3)ˣ gen gen gen * signCocycle (ZMod 3)ˣ gen gen gen /
        signCocycle (ZMod 3)ˣ gen gen gen → False := by decide
  exact key (r gen) (r 1) h1 h2

end Group.TwistedCenterSanity

namespace CategoryTheory.VecGModule.SingleSanity

variable (k : Type u) [Field k] {H : Type v} [Group H] [DecidableEq H]

/-- `V_h` is concentrated in degree `h`: its degree-`h` component is everything.
Catalogue: rt-not-simple-objects-vec-h. -/
theorem single_grading_self (h : H) : (single k h).grading h = ⊤ := if_pos rfl

/-- `V_h` vanishes in every degree `g ≠ h`.
Catalogue: rt-not-simple-objects-vec-h. -/
theorem single_grading_ne {g h : H} (hg : g ≠ h) : (single k h).grading g = ⊥ := if_neg hg

/-- `V_h` is a line: its underlying space has dimension `1` (not the regular object `k[H]`,
not zero).
Catalogue: rt-not-simple-objects-vec-h. -/
theorem finrank_single (h : H) : Module.finrank k (single k h).carrier = 1 :=
  Module.finrank_self k

/-- Distinct labels give non-isomorphic objects: `Hom(V_h, V_{h'}) = 0` for `h ≠ h'`.
Catalogue: rt-not-simple-objects-vec-h. -/
theorem subsingleton_hom_single {h h' : H} (hh : h ≠ h') :
    Subsingleton (single k h ⟶ single k h') := by
  have key : ∀ (φ : single k h ⟶ single k h') (v : k), φ.toLinearMap v = 0 := by
    intro φ v
    have hv := φ.map_mem h v (by rw [single_grading_self]; exact Submodule.mem_top)
    rw [single_grading_ne k hh] at hv
    exact (Submodule.mem_bot k).1 hv
  exact ⟨fun f g => EquivariantGradedSpace.Hom.ext
    (LinearMap.ext fun v => (key f v).trans (key g v).symm)⟩

end CategoryTheory.VecGModule.SingleSanity
