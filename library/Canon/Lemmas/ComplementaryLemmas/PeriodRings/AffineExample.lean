import Canon.Lemmas.ComplementaryLemmas.PeriodRings.LaurentTwist
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# An example of period rings

The group `G` of triples `(ε, a, c)`, a sign and an affine map `x ↦ a x + c` of `ℤ_p`, acts on
`B_cris = ℚ_p((t))` and `B_dR = ℚ_p(s)((t))` by `t ↦ a t`, `s t ↦ s t + c t`, the signs acting
trivially. The invariants are `ℚ_p`, the cocycle `c t` is not a coboundary in `B_cris`, and in `B_dR`
it is the coboundary of `s t`. These are the formal properties of Fontaine's rings, `a` in the role of
the cyclotomic character and `s t` in that of `log([p̃]/p)`.
-/

open Polynomial ComplementaryLemmas.LaurentTwist

noncomputable section

namespace ComplementaryLemmas.PeriodExample

variable (p : ℕ) [Fact p.Prime]

/-- The triples `(ε, a, c)`: a sign `ε` and the affine map `x ↦ a x + c` of `ℤ_p`, `a ∈ ℤ_p^×`. -/
@[ext]
structure SignedAffine where
  /-- The sign `ε`. -/
  sign : ℤˣ
  /-- The scale `a`. -/
  scale : ℤ_[p]ˣ
  /-- The shift `c`. -/
  shift : ℤ_[p]

namespace SignedAffine

instance : Mul (SignedAffine p) :=
  ⟨fun g h ↦ ⟨g.sign * h.sign, g.scale * h.scale, g.shift + g.scale * h.shift⟩⟩

instance : One (SignedAffine p) :=
  ⟨⟨1, 1, 0⟩⟩

instance : Inv (SignedAffine p) :=
  ⟨fun g ↦ ⟨g.sign⁻¹, g.scale⁻¹, -((g.scale⁻¹ : ℤ_[p]ˣ) * g.shift)⟩⟩

variable {p}

@[simp] theorem one_sign : (1 : SignedAffine p).sign = 1 := rfl

@[simp] theorem one_scale : (1 : SignedAffine p).scale = 1 := rfl

@[simp] theorem one_shift : (1 : SignedAffine p).shift = 0 := rfl

@[simp] theorem mul_sign (g h : SignedAffine p) : (g * h).sign = g.sign * h.sign := rfl

@[simp] theorem mul_scale (g h : SignedAffine p) : (g * h).scale = g.scale * h.scale := rfl

@[simp] theorem mul_shift (g h : SignedAffine p) :
    (g * h).shift = g.shift + g.scale * h.shift := rfl

variable (p)

instance : Group (SignedAffine p) :=
  Group.ofLeftAxioms
    (fun g h k ↦ SignedAffine.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (by simp; ring))
    (fun g ↦ SignedAffine.ext (one_mul _) (one_mul _) (by simp))
    (fun g ↦ SignedAffine.ext (inv_mul_cancel _) (inv_mul_cancel _) (neg_add_cancel _))

theorem isUnit_one_add_p : IsUnit ((1 + p : ℕ) : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))

/-- The homothety `x ↦ (1 + p) x`. -/
def homothety : SignedAffine p :=
  ⟨1, (isUnit_one_add_p p).unit, 0⟩

/-- The translation `x ↦ x + c`. -/
def translation (c : ℤ_[p]) : SignedAffine p :=
  ⟨1, 1, c⟩

/-- The sign `-1`. -/
def minus : SignedAffine p :=
  ⟨-1, 1, 0⟩

/-- The scale `a`, as an element of `ℚ_p^×`. -/
def scaleQ : SignedAffine p →* ℚ_[p]ˣ where
  toFun g := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom g.scale
  map_one' := by simp
  map_mul' g h := by simp

theorem scaleQ_homothety :
    ((scaleQ p (homothety p) : ℚ_[p]ˣ) : ℚ_[p]) = ((1 + p : ℕ) : ℚ_[p]) := by
  simp [scaleQ, homothety]

theorem scaleQ_translation (c : ℤ_[p]) : scaleQ p (translation p c) = 1 := by
  simp [scaleQ, translation]

theorem scaleQ_minus : scaleQ p (minus p) = 1 := by
  simp [scaleQ, minus]

/-- `n ∈ ℚ_p^×` is not a root of unity, for a natural number `n ≥ 2`. -/
theorem eq_zero_of_zpow_eq_one {u : ℚ_[p]ˣ} {n : ℕ} (hn : 1 < n) (hu : (u : ℚ_[p]) = n) {m : ℤ}
    (h : u ^ m = 1) : m = 0 := by
  have h1 := congrArg (Units.val) h
  rw [Units.val_zpow_eq_zpow_val, hu, Units.val_one] at h1
  have h2 : (n : ℚ) ^ m = 1 := Rat.cast_injective (α := ℚ_[p]) (by
    rw [Rat.cast_zpow, Rat.cast_natCast, Rat.cast_one]
    exact h1)
  exact (zpow_eq_one_iff_right₀ n.cast_nonneg (by exact_mod_cast hn.ne')).1 h2

theorem eq_zero_of_scaleQ_homothety_zpow {m : ℤ} (h : scaleQ p (homothety p) ^ m = 1) : m = 0 :=
  eq_zero_of_zpow_eq_one p (Nat.lt_add_of_pos_right (Fact.out : p.Prime).pos) (scaleQ_homothety p) h

end SignedAffine

open SignedAffine

/-- `B_cris = ℚ_p((t))`. -/
def Cris : Type := LaurentSeries ℚ_[p]
deriving Field

/-- `B_dR = ℚ_p(s)((t))`. -/
def DR : Type := LaurentSeries (RatFunc ℚ_[p])
deriving Field

instance : Algebra ℚ_[p] (Cris p) :=
  (HahnSeries.C : ℚ_[p] →+* LaurentSeries ℚ_[p]).toAlgebra

instance : Algebra ℚ_[p] (DR p) :=
  ((HahnSeries.C : RatFunc ℚ_[p] →+* LaurentSeries (RatFunc ℚ_[p])).comp
    (algebraMap ℚ_[p] (RatFunc ℚ_[p]))).toAlgebra

/-- The inclusion `ℚ_p((t)) → ℚ_p(s)((t))`. -/
instance instAlgebra : Algebra (Cris p) (DR p) :=
  (twist (algebraMap ℚ_[p] (RatFunc ℚ_[p])) 1).toAlgebra

instance : IsScalarTower ℚ_[p] (Cris p) (DR p) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ (twist_C _ _ x).symm

/-- The action `t ↦ a t` on `ℚ_p((t))`. -/
def act (g : SignedAffine p) : Cris p →ₐ[ℚ_[p]] Cris p where
  __ := twist (RingHom.id ℚ_[p]) (scaleQ p g)
  commutes' r := twist_C _ _ r

theorem act_one : act p 1 = AlgHom.id ℚ_[p] (Cris p) :=
  AlgHom.ext fun x ↦ by
    change twist _ (scaleQ p 1) x = x
    rw [map_one, twist_id]
    rfl

theorem act_mul (g h : SignedAffine p) : act p (g * h) = (act p g).comp (act p h) :=
  AlgHom.ext fun x ↦ by
    change twist _ (scaleQ p (g * h)) x = (twist _ (scaleQ p g)).comp (twist _ _) x
    rw [twist_comp, map_mul, RingHom.comp_id, mul_comm]
    rfl

theorem act_of_scaleQ_eq_one {g : SignedAffine p} (hg : scaleQ p g = 1) :
    act p g = AlgHom.id ℚ_[p] (Cris p) :=
  AlgHom.ext fun x ↦ by
    change twist _ (scaleQ p g) x = x
    rw [hg, twist_id]
    rfl

/-- A series fixed by `t ↦ (1 + p) t` is constant. -/
theorem exists_algebraMap_eq_of_act {b : Cris p} (h : act p (homothety p) b = b) :
    ∃ a, algebraMap ℚ_[p] (Cris p) a = b :=
  ⟨_, (eq_C_of_twist (fun _ ↦ eq_zero_of_scaleQ_homothety_zpow p) h).symm⟩

/-- The Frobenius `t ↦ p t` of `ℚ_p((t))`. -/
def frobenius : Cris p →ₐ[ℚ_[p]] Cris p where
  __ := twist (RingHom.id ℚ_[p])
    (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  commutes' r := twist_C _ _ r

theorem frobenius_act (g : SignedAffine p) (b : Cris p) :
    frobenius p (act p g b) = act p g (frobenius p b) := by
  change (twist _ _).comp (twist _ (scaleQ p g)) b = (twist _ (scaleQ p g)).comp (twist _ _) b
  rw [twist_comp, twist_comp, mul_comm]
  rfl

/-- `B_cris^{φ = 1} = ℚ_p`. -/
theorem exists_algebraMap_eq_of_frobenius {b : Cris p} (h : frobenius p b = b) :
    ∃ a, algebraMap ℚ_[p] (Cris p) a = b :=
  ⟨_, (eq_C_of_twist (fun _ ↦ eq_zero_of_zpow_eq_one p (Fact.out : p.Prime).one_lt rfl) h).symm⟩

/-- The element `c t` of `ℚ_p((t))`. -/
def line (c : ℚ_[p]) : Cris p :=
  HahnSeries.single (1 : ℤ) c

theorem act_line (g : SignedAffine p) (c : ℚ_[p]) :
    act p g (line p c) = line p ((scaleQ p g : ℚ_[p]ˣ) * c) := by
  refine (twist_single _ _ _ _).trans ?_
  rw [zpow_one, RingHom.id_apply, mul_comm]
  rfl

theorem frobenius_line (c : ℚ_[p]) : frobenius p (line p c) = line p (p * c) := by
  refine (twist_single _ _ _ _).trans ?_
  rw [zpow_one, RingHom.id_apply, mul_comm]
  rfl

theorem algebraMap_mul_line (a c : ℚ_[p]) :
    algebraMap ℚ_[p] (Cris p) a * line p c = line p (a * c) := by
  refine (HahnSeries.single_mul_single (a := (0 : ℤ)) (b := (1 : ℤ)) (r := a) (s := c)).trans ?_
  rw [zero_add]
  rfl

theorem line_add (a c : ℚ_[p]) : line p a + line p c = line p (a + c) :=
  (HahnSeries.single_add _ _ _).symm

theorem line_zero : line p 0 = 0 :=
  HahnSeries.single_eq_zero

theorem line_ne_zero {c : ℚ_[p]} (hc : c ≠ 0) : line p c ≠ 0 :=
  HahnSeries.single_ne_zero hc

/-- The substitution `s ↦ (s + c) / a` of `ℚ_p(s)`. -/
def residueAct (g : SignedAffine p) : RatFunc ℚ_[p] →ₐ[ℚ_[p]] RatFunc ℚ_[p] :=
  affine (scaleQ p g) (g.shift : ℚ_[p])

theorem residueAct_one : residueAct p 1 = AlgHom.id ℚ_[p] (RatFunc ℚ_[p]) := by
  rw [residueAct, map_one, one_shift, PadicInt.coe_zero, affine_one_zero]

theorem residueAct_mul (g h : SignedAffine p) :
    residueAct p (g * h) = (residueAct p g).comp (residueAct p h) := by
  rw [residueAct, residueAct, residueAct, affine_comp, map_mul, mul_shift, PadicInt.coe_add,
    PadicInt.coe_mul]
  rfl

/-- The scale `a ∈ ℚ_p(s)^×`. -/
def scaleR : SignedAffine p →* (RatFunc ℚ_[p])ˣ :=
  (Units.map (algebraMap ℚ_[p] (RatFunc ℚ_[p])).toMonoidHom).comp (scaleQ p)

/-- The action `t ↦ a t`, `s ↦ (s + c) / a` on `ℚ_p(s)((t))`. -/
def actDR (g : SignedAffine p) : DR p →+* DR p :=
  twist (residueAct p g : RatFunc ℚ_[p] →+* RatFunc ℚ_[p]) (scaleR p g)

theorem actDR_one : actDR p 1 = RingHom.id (DR p) := by
  rw [actDR, residueAct_one, map_one]
  exact twist_id

theorem actDR_mul (g h : SignedAffine p) : actDR p (g * h) = (actDR p g).comp (actDR p h) := by
  refine .trans ?_ (twist_comp _ _ _ _).symm
  rw [actDR, residueAct_mul, map_mul, mul_comm]
  exact congrArg (fun a ↦ twist _ (a * scaleR p g)) (Units.ext ((residueAct p g).commutes _).symm)

theorem actDR_algebraMap (g : SignedAffine p) (a : ℚ_[p]) :
    actDR p g (algebraMap ℚ_[p] (DR p) a) = algebraMap ℚ_[p] (DR p) a :=
  (twist_C _ _ _).trans (congrArg HahnSeries.C ((residueAct p g).commutes a))

theorem actDR_algebraMap_cris (g : SignedAffine p) (b : Cris p) :
    actDR p g (algebraMap (Cris p) (DR p) b) = algebraMap (Cris p) (DR p) (act p g b) := by
  change ((twist _ _).comp (twist _ _)) b = ((twist _ _).comp (twist _ _)) b
  rw [twist_comp, twist_comp, map_one, one_mul, mul_one, AlgHom.comp_algebraMap, RingHom.comp_id]
  rfl

theorem actDR_translation (n : ℕ) : actDR p (translation p n) =
    twist (affine 1 (n : ℚ_[p]) : RatFunc ℚ_[p] →+* RatFunc ℚ_[p]) 1 := by
  rw [actDR, residueAct, scaleR, MonoidHom.comp_apply, scaleQ_translation, map_one, translation,
    PadicInt.coe_natCast]

theorem actDR_homothety : actDR p (homothety p) =
    twist (affine (scaleQ p (homothety p)) 0 : RatFunc ℚ_[p] →+* RatFunc ℚ_[p])
      (scaleR p (homothety p)) := by
  rw [actDR, residueAct, show (homothety p).shift = 0 from rfl, PadicInt.coe_zero]

/-- `B_dR^G = ℚ_p`. -/
theorem exists_algebraMap_eq_of_actDR {x : DR p} (h : ∀ g, actDR p g x = x) :
    ∃ a, algebraMap ℚ_[p] (DR p) a = x := by
  have h₁ := fun n : ℕ ↦ h (translation p n)
  have h₂ := h (homothety p)
  simp only [actDR_translation] at h₁
  rw [actDR_homothety] at h₂
  obtain ⟨c, hc⟩ := exists_eq_C_of_affine (fun _ ↦ eq_zero_of_scaleQ_homothety_zpow p) h₁ h₂
  exact ⟨c, hc.symm⟩

/-- The `t`-adic valuation of `B_dR`. -/
def ord : AddValuation (DR p) (WithTop ℤ) :=
  HahnSeries.addVal ℤ (RatFunc ℚ_[p])

theorem ord_line {c : ℚ_[p]} (hc : c ≠ 0) : ord p (algebraMap (Cris p) (DR p) (line p c)) = 1 :=
  (addVal_twist _ _ _).trans (HahnSeries.addVal_apply.trans (HahnSeries.orderTop_single hc))

theorem ord_algebraMap_nonneg (a : ℚ_[p]) : 0 ≤ ord p (algebraMap ℚ_[p] (DR p) a) :=
  le_addVal_iff.2 fun _ hm ↦ HahnSeries.coeff_single_of_ne hm.ne

theorem ord_actDR (g : SignedAffine p) (x : DR p) : ord p (actDR p g x) = ord p x :=
  addVal_twist _ _ x

theorem exists_sum_DR (a : ℕ → DR p) (ha : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ ord p (a n)) :
    ∃ x, ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ ord p (x - ∑ i ∈ Finset.range n, a i) :=
  exists_sum a ha

/-- The element `ℓ = s t` of `ℚ_p(s)((t))`. -/
def log : DR p :=
  HahnSeries.single (1 : ℤ) RatFunc.X

theorem ord_log : ord p (log p) = 1 :=
  HahnSeries.addVal_apply.trans (HahnSeries.orderTop_single RatFunc.X_ne_zero)

theorem actDR_log (g : SignedAffine p) :
    actDR p g (log p) = log p + algebraMap (Cris p) (DR p) (line p g.shift) := by
  refine (twist_single _ _ _ _).trans ?_
  refine .trans ?_ (congrArg (HahnSeries.single 1 RatFunc.X + ·) (twist_single _ _ _ _)).symm
  rw [← HahnSeries.single_add]
  rw [zpow_one, one_zpow, Units.val_one, mul_one]
  exact congrArg _ (affine_X _ _)

theorem transcendental_log : Transcendental (Cris p) (log p) :=
  transcendental_iff.2 fun f hf ↦ by
    rw [aeval_eq_sum_range] at hf
    simp only [Algebra.smul_def] at hf
    ext i : 1
    by_cases hi : i < f.natDegree + 1
    · exact eq_zero_of_sum_mul_single (fun i ↦ f.coeff i) _ hf hi
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

end ComplementaryLemmas.PeriodExample
