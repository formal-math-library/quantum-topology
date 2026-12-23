import Canon.Algebra.QuadraticForm.MetricGroup.Lagrangian
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Positivity

namespace Bicharacter.LagrangianSanity

/-- The sign character `a ↦ (-1)^a` of `ZMod 2`. -/
def sgn : AddChar (ZMod 2) ℚ := AddChar.zmodChar 2 (by norm_num : (-1 : ℚ) ^ 2 = 1)

/-- `sgn 1 = -1`. -/
theorem sgn_one : sgn 1 = -1 := by
  rw [sgn, AddChar.zmodChar_apply, show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmodTwo_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- `sgn(xy)` on `ZMod 2`. -/
def sq2 : Bicharacter (ZMod 2) ℚ where
  toFun x := sgn.mulShift x
  map_zero_eq_one' := AddChar.mulShift_zero _
  map_add_eq_mul' _ _ := (AddChar.mulShift_mul _ _ _).symm

/-- The hyperbolic pairing `sgn(x₁y₂ + x₂y₁)` on `(ZMod 2)²`. -/
def hyp2 : Bicharacter (ZMod 2 × ZMod 2) ℚ where
  toFun x :=
    { toFun := fun y => sgn (x.1 * y.2 + x.2 * y.1)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y y' => by
        rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring }
  map_zero_eq_one' := by ext y; simp
  map_add_eq_mul' x x' := by
    ext y
    simp only [AddChar.coe_mk, AddChar.mul_apply, Prod.fst_add, Prod.snd_add]
    rw [← AddChar.map_add_eq_mul]; congr 1; ring

/-- The non-symmetric pairing `sgn(x₁y₂)` on `(ZMod 2)²`. -/
def upper : Bicharacter (ZMod 2 × ZMod 2) ℚ where
  toFun x :=
    { toFun := fun y => sgn (x.1 * y.2)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y y' => by
        rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Prod.snd_add]; ring }
  map_zero_eq_one' := by ext y; simp
  map_add_eq_mul' x x' := by
    ext y
    simp only [AddChar.coe_mk, AddChar.mul_apply, Prod.fst_add]
    rw [← AddChar.map_add_eq_mul]; congr 1; ring

/-- `2^{mn}` on `ℤ`. -/
def pow2 : Bicharacter ℤ ℚ where
  toFun m :=
    { toFun := fun n => (2 : ℚ) ^ (m * n)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun n n' => by rw [mul_add, zpow_add₀ two_ne_zero] }
  map_zero_eq_one' := by ext n; simp
  map_add_eq_mul' m m' := by
    ext n
    simp only [AddChar.coe_mk, AddChar.mul_apply, add_mul]
    exact zpow_add₀ two_ne_zero _ _

/-- The character `n ↦ (-1)ⁿ` of `ℤ`. -/
def negChar : AddChar ℤ ℚ where
  toFun n := (-1 : ℚ) ^ n
  map_zero_eq_one' := zpow_zero _
  map_add_eq_mul' a b := zpow_add₀ (by norm_num) a b

/-- Every bicharacter is multiplicative in each variable: `b(x + x', y) = b(x, y) b(x', y)` and
`b(y, x + x') = b(y, x) b(y, x')`. -/
theorem bicharacter_biadditive {E M : Type*} [AddCommGroup E] [CommMonoid M] :
    ∀ (b : Bicharacter E M) (x x' y : E),
      b (x + x') y = b x y * b x' y ∧ b y (x + x') = b y x * b y x' :=
  fun b x x' y => ⟨by rw [AddChar.map_add_eq_mul, AddChar.mul_apply], AddChar.map_add_eq_mul _ _ _⟩

/-- `2^{mn}` on `ℤ` is symmetric. -/
theorem pow2_isSymmetric : pow2.IsSymmetric := fun m n => by
  show (2 : ℚ) ^ (m * n) = 2 ^ (n * m)
  rw [mul_comm]

/-- `sgn(x₁y₂)` on `(ZMod 2)²` is not symmetric. -/
theorem upper_not_isSymmetric : ¬ upper.IsSymmetric := fun h => by
  have := h (1, 0) (0, 1)
  norm_num [upper, sgn_one] at this

/-- The hyperbolic pairing on `(ZMod 2)²` is alternating. -/
theorem hyp2_isSkewSymmetric : hyp2.IsSkewSymmetric := fun x => by
  show sgn (x.1 * x.2 + x.2 * x.1) = 1
  rw [mul_comm x.2 x.1, ← two_mul, show (2 : ZMod 2) = 0 from by decide, zero_mul,
    AddChar.map_zero_eq_one]

/-- `sgn(xy)` on `ZMod 2` satisfies `b(x, y) b(y, x) = 1` but is not alternating. -/
theorem sq2_antisymmetric_not_isSkewSymmetric :
    (∀ x y, sq2 x y * sq2 y x = 1) ∧ ¬ sq2.IsSkewSymmetric := by
  refine ⟨fun x y => ?_, fun h => ?_⟩
  · rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
      norm_num [sq2, sgn_one]
  · have := h 1
    norm_num [sq2, sgn_one] at this

/-- `sgn(xy)` on `ZMod 2` is nondegenerate over `ℚ`. -/
theorem sq2_nondegenerate : sq2.Nondegenerate := by
  have hsq1 : sq2 1 = sgn := by ext a; simp [sq2]
  have hsq0 : sq2 0 = 1 := AddChar.map_zero_eq_one _
  have hne : sgn ≠ 1 := fun h => by
    have := DFunLike.congr_fun h 1
    norm_num [sgn_one] at this
  refine ⟨fun a b hab => ?_, fun ψ => ?_⟩
  · rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · rfl
    · rw [hsq0, hsq1] at hab; exact absurd hab.symm hne
    · rw [hsq0, hsq1] at hab; exact absurd hab hne
    · rfl
  · have h2 : ψ 1 * ψ 1 = 1 := by
      rw [← AddChar.map_add_eq_mul, show (1 + 1 : ZMod 2) = 0 from by decide,
        AddChar.map_zero_eq_one]
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · refine ⟨0, ?_⟩
      rw [hsq0]; ext a; rcases zmodTwo_cases a with rfl | rfl <;> simp [h]
    · refine ⟨1, ?_⟩
      rw [hsq1]; ext a; rcases zmodTwo_cases a with rfl | rfl <;> simp [h, sgn_one]

/-- `2^{mn}` on `ℤ` is not nondegenerate over `ℚ` (although `b̂` is injective): the character
`n ↦ (-1)ⁿ` is not of the form `n ↦ 2^{mn}`. -/
theorem pow2_not_nondegenerate : ¬ pow2.Nondegenerate := fun h => by
  obtain ⟨m, hm⟩ := h.2 negChar
  have h1 := DFunLike.congr_fun hm 1
  change (2 : ℚ) ^ (m * 1) = (-1 : ℚ) ^ (1 : ℤ) at h1
  have hpos : (0 : ℚ) < 2 ^ (m * 1) := by positivity
  rw [h1] at hpos
  norm_num at hpos

/-- The annihilator of the trivial subgroup is the whole character group. -/
theorem dualAnnihilator_bot (A M : Type*) [AddCommGroup A] [CommMonoid M] :
    (⊥ : AddSubgroup A).dualAnnihilator M = ⊤ :=
  eq_top_iff.2 fun χ _ => by
    show ∀ a ∈ (⊥ : AddSubgroup A), χ a = 1
    intro a ha
    rw [AddSubgroup.mem_bot.1 ha, AddChar.map_zero_eq_one]

/-- The annihilator of the whole group is trivial. -/
theorem dualAnnihilator_top (A M : Type*) [AddCommGroup A] [CommMonoid M] :
    (⊤ : AddSubgroup A).dualAnnihilator M = ⊥ :=
  eq_bot_iff.2 fun χ hχ => by
    have h : ∀ a ∈ (⊤ : AddSubgroup A), χ a = 1 := hχ
    exact Subgroup.mem_bot.2
      (AddChar.ext _ _ fun a => (h a (AddSubgroup.mem_top a)).trans (AddChar.one_apply a).symm)

/-- Every skew-symmetric bicharacter on a subgroup of `ZMod 2` is trivial. -/
theorem skewBicharacterPair_zmodTwo_trivial :
    ∀ c : SkewBicharacterPair (ZMod 2) ℚ, ∀ x y : c.1, c.2.1 x y = 1 := by
  rintro ⟨H, ψ, hψ⟩ x y
  show ψ x y = 1
  have h01 : ∀ z : H, z = 0 ∨ (z : ZMod 2) = 1 := fun z => by
    rcases zmodTwo_cases z with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h
  rcases h01 x with rfl | hx
  · simp
  rcases h01 y with rfl | hy
  · simp
  obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
  exact hψ x

/-- The hyperbolic pairing on `⊤ ≤ (ZMod 2)²`. -/
def hyp2Top : Bicharacter (⊤ : AddSubgroup (ZMod 2 × ZMod 2)) ℚ where
  toFun x :=
    { toFun := fun y => hyp2 x y
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y y' => by simp [AddChar.map_add_eq_mul] }
  map_zero_eq_one' := by ext y; simp
  map_add_eq_mul' x x' := by ext y; simp [AddChar.map_add_eq_mul]

/-- `C((ZMod 2)²)` contains a pair `(⊤, ψ)` with `ψ` nontrivial. -/
theorem skewBicharacterPair_zmodTwoSq_nontrivial :
    ∃ c : SkewBicharacterPair (ZMod 2 × ZMod 2) ℚ, c.1 = ⊤ ∧ c.2.1 ≠ 1 := by
  refine ⟨⟨⊤, hyp2Top, fun x => hyp2_isSkewSymmetric x⟩, rfl, fun h => ?_⟩
  have := DFunLike.congr_fun (DFunLike.congr_fun h ⟨(1, 0), AddSubgroup.mem_top _⟩)
    ⟨(0, 1), AddSubgroup.mem_top _⟩
  change sgn ((1 : ZMod 2) * 1 + 0 * 0) = 1 at this
  norm_num [sgn_one] at this

/-- On `ℤ ⊕ ℤ*`, `q(1, n ↦ 2ⁿ) = 2`. -/
theorem hyperbolicForm_int : AddChar.hyperbolicForm ℤ ℚ (1, pow2 1) = 2 := by
  show (2 : ℚ) ^ ((1 : ℤ) * 1) = 2
  norm_num

/-- On `ZMod 2 ⊕ (ZMod 2)*`, `q(1, sgn) = -1`. -/
theorem hyperbolicForm_zmodTwo : AddChar.hyperbolicForm (ZMod 2) ℚ (1, sgn) = -1 := sgn_one

/-- Negation `(a, f) ↦ (-a, -f)` of `ℤ ⊕ ℤ*`. -/
def negAll : AddAut (ℤ × AddChar ℤ ℚ) where
  toFun p := -p
  invFun p := -p
  left_inv p := neg_neg p
  right_inv p := neg_neg p
  map_add' p q := neg_add p q

/-- `(a, f) ↦ (-a, f)` on `ℤ ⊕ ℤ*`. -/
def negFst : AddAut (ℤ × AddChar ℤ ℚ) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := Prod.ext (neg_add p.1 q.1) rfl

/-- Negation lies in `O(ℤ ⊕ ℤ*)`. -/
theorem negAll_mem_hyperbolicOrthogonalGroup :
    negAll ∈ AddChar.hyperbolicOrthogonalGroup ℤ ℚ := by
  intro p
  show (-p.2) (-p.1) = p.2 p.1
  rw [AddChar.neg_apply, neg_neg]

/-- `(a, f) ↦ (-a, f)` does not lie in `O(ℤ ⊕ ℤ*)`. -/
theorem negFst_not_mem_hyperbolicOrthogonalGroup :
    negFst ∉ AddChar.hyperbolicOrthogonalGroup ℤ ℚ := fun h => by
  have h' : ∀ p, AddChar.hyperbolicForm ℤ ℚ (negFst p) = AddChar.hyperbolicForm ℤ ℚ p := h
  have h1 := h' (1, pow2 1)
  change (2 : ℚ) ^ ((1 : ℤ) * -1) = 2 ^ ((1 : ℤ) * 1) at h1
  norm_num at h1

/-- `d(L, L) = 1`. -/
theorem lagrangianDistance_self {E : Type*} [AddGroup E] [Finite E] (L : AddSubgroup E) :
    L.lagrangianDistance L = 1 := by
  have hL : (Nat.card L : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [AddSubgroup.lagrangianDistance, QuotientGroup.eq_one_iff]
  refine MonoidHom.mem_range.2 ⟨1, Units.ext ?_⟩
  simp only [map_one, Units.val_one, Units.val_mk0, inf_idem, div_self hL]

/-- For `⊤, ⊥ ≤ ZMod 2` the distance is the class of `2`, which is not a square. -/
theorem lagrangianDistance_top_bot_zmodTwo :
    (⊤ : AddSubgroup (ZMod 2)).lagrangianDistance ⊥ ≠ 1 := by
  intro h
  rw [AddSubgroup.lagrangianDistance, QuotientGroup.eq_one_iff] at h
  obtain ⟨v, hv⟩ := MonoidHom.mem_range.1 h
  have h2 : ((v : ℚ≥0) : ℚ) ^ 2 = 2 := by
    have := congrArg (fun u : (ℚ≥0)ˣ => ((u : ℚ≥0) : ℚ)) hv
    simpa [AddSubgroup.card_top, Nat.card_zmod] using this
  have hq : (0 : ℝ) ≤ (((v : ℚ≥0) : ℚ) : ℝ) := Rat.cast_nonneg.2 (NNRat.coe_nonneg _)
  have h2' : (((v : ℚ≥0) : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast h2
  exact irrational_sqrt_two.ne_rat ((v : ℚ≥0) : ℚ) (by rw [← h2', Real.sqrt_sq hq])

/-- For `⊤, ⊥ ≤ ZMod 4` the distance is the class of `4`, which is trivial. -/
theorem lagrangianDistance_top_bot_zmodFour :
    (⊤ : AddSubgroup (ZMod 4)).lagrangianDistance ⊥ = 1 := by
  rw [AddSubgroup.lagrangianDistance, QuotientGroup.eq_one_iff]
  refine MonoidHom.mem_range.2 ⟨Units.mk0 2 two_ne_zero, Units.ext ?_⟩
  norm_num [AddSubgroup.card_top, Nat.card_zmod]

/-- `c(x, y) = b(x, z)` for every decomposition `y = u + z`, `u ∈ L₁`, `z ∈ L₂`. -/
theorem decompPairing_apply {E M : Type*} [AddCommGroup E] [CommMonoid M] (b : Bicharacter E M)
    (L₁ L₂ : AddSubgroup E) (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, b x y = 1)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, b x y = 1) (x y : ↥(L₁ ⊔ L₂)) (u z : E) (hu : u ∈ L₁)
    (hz : z ∈ L₂) (hy : u + z = y) : b.decompPairing L₁ L₂ h₁ h₂ x y = b x z := by
  have hs := (AddSubgroup.mem_sup.1 y.2).choose_spec
  show b x hs.2.choose = b x z
  have hl : hs.2.choose - z = u - (AddSubgroup.mem_sup.1 y.2).choose := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm hs.2.choose, hs.2.choose_spec.2, hy]
  obtain ⟨s, hs', t, ht, hx⟩ := AddSubgroup.mem_sup.1 x.2
  have key : b x (hs.2.choose - z) = 1 := by
    rw [← hx, AddChar.map_add_eq_mul, AddChar.mul_apply,
      h₁ s hs' _ (hl ▸ L₁.sub_mem hu hs.1), h₂ t ht _ (L₂.sub_mem hs.2.choose_spec.1 hz), one_mul]
  rw [← sub_add_cancel hs.2.choose z, AddChar.map_add_eq_mul, key, one_mul]

/-- The line `ZMod 2 × 0`. -/
abbrev fstLine : AddSubgroup (ZMod 2 × ZMod 2) := (⊤ : AddSubgroup (ZMod 2)).prod ⊥

/-- The line `0 × ZMod 2`. -/
abbrev sndLine : AddSubgroup (ZMod 2 × ZMod 2) := (⊥ : AddSubgroup (ZMod 2)).prod ⊤

/-- The hyperbolic pairing is trivial on `fstLine`. -/
theorem hyp2_isotropic_fst : ∀ x ∈ fstLine, ∀ y ∈ fstLine, hyp2 x y = 1 := by
  rintro x hx y hy
  rw [AddSubgroup.mem_prod] at hx hy
  have hx2 : x.2 = 0 := AddSubgroup.mem_bot.1 hx.2
  have hy2 : y.2 = 0 := AddSubgroup.mem_bot.1 hy.2
  show sgn (x.1 * y.2 + x.2 * y.1) = 1
  rw [hx2, hy2, mul_zero, zero_mul, add_zero, AddChar.map_zero_eq_one]

/-- The hyperbolic pairing is trivial on `sndLine`. -/
theorem hyp2_isotropic_snd : ∀ x ∈ sndLine, ∀ y ∈ sndLine, hyp2 x y = 1 := by
  rintro x hx y hy
  rw [AddSubgroup.mem_prod] at hx hy
  have hx1 : x.1 = 0 := AddSubgroup.mem_bot.1 hx.1
  have hy1 : y.1 = 0 := AddSubgroup.mem_bot.1 hy.1
  show sgn (x.1 * y.2 + x.2 * y.1) = 1
  rw [hx1, hy1, zero_mul, mul_zero, add_zero, AddChar.map_zero_eq_one]

/-- `(1, 0) ∈ fstLine`. -/
theorem mem10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ fstLine :=
  AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_top _, AddSubgroup.mem_bot.2 rfl⟩

/-- `(0, 1) ∈ sndLine`. -/
theorem mem01 : ((0, 1) : ZMod 2 × ZMod 2) ∈ sndLine :=
  AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_bot.2 rfl, AddSubgroup.mem_top _⟩

/-- `(1, 0)` as an element of `fstLine + sndLine`. -/
abbrev e10 : ↥(fstLine ⊔ sndLine) := ⟨(1, 0), AddSubgroup.mem_sup_left mem10⟩

/-- `(0, 1)` as an element of `fstLine + sndLine`. -/
abbrev e01 : ↥(fstLine ⊔ sndLine) := ⟨(0, 1), AddSubgroup.mem_sup_right mem01⟩

/-- For the hyperbolic pairing on `(ZMod 2)²` and its two coordinate lines,
`c((1, 0), (0, 1)) = -1` and `c((0, 1), (1, 0)) = 1`: `c` is neither `b` nor its transpose. -/
theorem decompPairing_hyp2 :
    hyp2.decompPairing fstLine sndLine hyp2_isotropic_fst hyp2_isotropic_snd e10 e01 = -1 ∧
      hyp2.decompPairing fstLine sndLine hyp2_isotropic_fst hyp2_isotropic_snd e01 e10 = 1 := by
  constructor
  · rw [decompPairing_apply hyp2 fstLine sndLine hyp2_isotropic_fst hyp2_isotropic_snd e10 e01
      0 (0, 1) (zero_mem _) mem01 (zero_add _)]
    show sgn ((1 : ZMod 2) * 1 + 0 * 0) = -1
    norm_num [sgn_one]
  · rw [decompPairing_apply hyp2 fstLine sndLine hyp2_isotropic_fst hyp2_isotropic_snd e01 e10
      (1, 0) 0 mem10 (zero_mem _) (add_zero _)]
    exact AddChar.map_zero_eq_one _

end Bicharacter.LagrangianSanity
