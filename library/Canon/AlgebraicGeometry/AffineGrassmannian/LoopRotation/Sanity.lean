import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Field.ZMod

noncomputable section

open scoped Pointwise
open HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace LoopRotationSanity

/-- The formal disc of a Noetherian local ring is complete along its maximal ideal. -/
theorem formalDisc_isAdicComplete (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    IsAdicComplete (IsLocalRing.maximalIdeal (IsLocalRing.FormalDisc A))
      (IsLocalRing.FormalDisc A) :=
  inferInstance

/-- A local coordinate identifies the punctured disc of `K[[t]]` with `K((t))`. -/
theorem puncturedFormalDisc_powerSeries (K : Type*) [Field K] :
    Nonempty (IsLocalRing.PuncturedFormalDisc (PowerSeries K) ≃+* LaurentSeries K) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  exact ⟨IsFractionRing.ringEquivOfRingEquiv
    (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal (PowerSeries K))).toRingEquiv.symm⟩

section Parts

variable {V : Type*} [AddMonoid V]

/-- A series with no negative powers has `f₋ = 0` and `f₊ = f`. -/
theorem negPart_posPart_of_noNegative (f : FormalDistribution V) (hf : ∀ n < 0, f n = 0) :
    FormalDistribution.negPart f = 0 ∧ FormalDistribution.posPart f = f := by
  refine ⟨funext fun n => ?_, funext fun n => ?_⟩
  · simp only [FormalDistribution.negPart, Pi.zero_apply]
    split_ifs with h
    · exact hf n h
    · rfl
  · simp only [FormalDistribution.posPart]
    split_ifs with h
    · rfl
    · exact (hf n (lt_of_not_ge h)).symm

/-- `f = f₊ + f₋`. -/
theorem posPart_add_negPart (f : FormalDistribution V) :
    FormalDistribution.posPart f + FormalDistribution.negPart f = f := funext fun n => by
  by_cases h : 0 ≤ n
  · simp only [Pi.add_apply, FormalDistribution.posPart, FormalDistribution.negPart, if_pos h,
      if_neg (not_lt.2 h), add_zero]
  · simp only [Pi.add_apply, FormalDistribution.posPart, FormalDistribution.negPart, if_neg h,
      if_pos (lt_of_not_ge h), zero_add]

/-- `z⁻¹` is its own negative part. -/
theorem negPart_single_neg_one (v : V) :
    FormalDistribution.negPart (Pi.single (-1 : ℤ) v) = Pi.single (-1 : ℤ) v := funext fun n => by
  simp only [FormalDistribution.negPart]
  split_ifs with h
  · rfl
  · rw [Pi.single_eq_of_ne (by omega)]

end Parts

section Aut

variable (R : Type*) [CommRing R]

/-- The uniformizer `t ∈ R((t))`. -/
abbrev t : LaurentSeries R := HahnSeries.single 1 1

/-- For `σ ∈ Aut(D)(R)`, `σ(t) = a₀ + a₁t + ⋯` with `a₀` nilpotent. -/
theorem discAut_isNilpotent_coeff_zero {σ : LaurentSeries R ≃ₐ[R] LaurentSeries R}
    (hσ : σ ∈ discAut R) : IsNilpotent ((σ (t R)).coeff 0) := by
  have h := Set.smul_mem_smul_set (a := σ) (show t R ∈ {f : LaurentSeries R |
      f ∈ LaurentSeries.orderGE R 0 ∧ IsNilpotent (f.coeff 0)} from
    ⟨fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)],
      by rw [HahnSeries.coeff_single, if_neg (by omega)]; exact IsNilpotent.zero⟩)
  rw [MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hσ).2] at h
  exact h.2

/-- For `σ ∈ Aut⁺(D)(R)`, `σ(t)` has no constant term (`σ` fixes the origin). -/
theorem discAutPlus_coeff_zero {σ : LaurentSeries R ≃ₐ[R] LaurentSeries R}
    (hσ : σ ∈ discAutPlus R) : (σ (t R)).coeff 0 = 0 := by
  have h := Set.smul_mem_smul_set (a := σ) (show t R ∈ LaurentSeries.orderGE R 1 from
    fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)])
  rw [MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hσ).2] at h
  exact h 0 (by norm_num)

/-- The rotation by `a` sends `t` to `at`. -/
theorem rotation_apply_t (a : Rˣ) :
    (rotation R a : LaurentSeries R ≃ₐ[R] LaurentSeries R) (t R) = HahnSeries.single 1 (a : R) := by
  ext n
  change ((a ^ n : Rˣ) : R) * (HahnSeries.single (1 : ℤ) (1 : R)).coeff n = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h, zpow_one, mul_one]
  · rw [mul_zero]

/-- `𝔾_m^rot → Aut⁺(D)` is injective. -/
theorem rotation_injective : Function.Injective (rotation R) := fun a b h => by
  have := congrArg (fun σ : discAutPlus R =>
    ((σ : LaurentSeries R ≃ₐ[R] LaurentSeries R) (t R)).coeff 1) h
  simp only [rotation_apply_t, HahnSeries.coeff_single_same] at this
  exact Units.ext this

/-- `𝔾_m^rot ∩ Aut⁺⁺(D) = 1`: a rotation lies in the pro-unipotent radical only if trivial. -/
theorem rotation_mem_discAutPlusPlus_iff (a : Rˣ) :
    rotation R a ∈ discAutPlusPlus R ↔ a = 1 := by
  constructor
  · intro h
    rw [discAutPlusPlus, Subgroup.mem_subgroupOf, Subgroup.mem_iInf] at h
    have h1 := Subgroup.mem_iInf.1 (h (t R))
      (fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)])
    have h2 := Set.smul_mem_smul_set (a := ((rotation R a : discAutPlus R) :
        LaurentSeries R ≃ₐ[R] LaurentSeries R))
      (show t R ∈ {g : LaurentSeries R | g - t R ∈ LaurentSeries.orderGE R 2} from
        fun m _ => by rw [sub_self, HahnSeries.coeff_zero])
    rw [MulAction.mem_stabilizer_iff.1 h1] at h2
    have h3 := h2 1 (by norm_num)
    change (LaurentSeries.rescale a (t R) - t R).coeff 1 = 0 at h3
    rw [HahnSeries.coeff_sub, LaurentSeries.coeff_rescale, HahnSeries.coeff_single_same,
      zpow_one, mul_one, sub_eq_zero] at h3
    exact Units.ext h3
  · rintro rfl
    rw [map_one]
    exact one_mem _

open LaurentSeries in
/-- `Aut⁺⁺(D)` is cut out of `Aut⁺(D)` by `a₁ = 1`: `σ ∈ Aut⁺⁺(D)` iff `σ(t) = t + a₂t² + ⋯`. -/
theorem mem_discAutPlusPlus_iff_coeff_one (σ : discAutPlus R) :
    σ ∈ discAutPlusPlus R ↔
      ((σ : LaurentSeries R ≃ₐ[R] LaurentSeries R) (HahnSeries.single 1 1)).coeff 1 = 1 := by
  show σ ∈ discAutPlusPlus R ↔ (σ.1 (t R)).coeff 1 = 1
  have hadd : ∀ {a b : LaurentSeries R} {n : ℤ}, a ∈ orderGE R n → b ∈ orderGE R n →
      a + b ∈ orderGE R n := fun ha hb m hm => by
    rw [HahnSeries.coeff_add, ha m hm, hb m hm, add_zero]
  have hsub : ∀ {a b : LaurentSeries R} {n : ℤ}, a ∈ orderGE R n → b ∈ orderGE R n →
      a - b ∈ orderGE R n := fun ha hb m hm => by
    rw [HahnSeries.coeff_sub, ha m hm, hb m hm, sub_zero]
  have hsmul : ∀ {a : LaurentSeries R} {n : ℤ} (c : R), a ∈ orderGE R n →
      c • a ∈ orderGE R n := fun c ha m hm => by
    rw [HahnSeries.coeff_smul, ha m hm, smul_zero]
  have hle : ∀ {a : LaurentSeries R} {n : ℤ}, a ∈ orderGE R n → (n : WithTop ℤ) ≤ a.orderTop :=
    fun ha => HahnSeries.le_orderTop_iff_forall.2 fun i hi => ha i (WithTop.coe_lt_coe.1 hi)
  have hmul : ∀ {a b : LaurentSeries R} {m n p : ℤ}, m + n = p → a ∈ orderGE R m →
      b ∈ orderGE R n → a * b ∈ orderGE R p := fun hp ha hb j hj =>
    HahnSeries.le_orderTop_iff_forall.1
      ((add_le_add (hle ha) (hle hb)).trans HahnSeries.orderTop_add_le_mul) j
      (by rw [← WithTop.coe_add, hp]; exact WithTop.coe_lt_coe.2 hj)
  have hτsmul : ∀ (τ : LaurentSeries R ≃ₐ[R] LaurentSeries R) (c : R) (a : LaurentSeries R),
      τ (c • a) = c • τ a := fun τ c a => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h := τ.commutes c
    rwa [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, HahnSeries.ofPowerSeries_C] at h
  have ht1 : t R ∈ orderGE R 1 := fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have hO1 : ∀ τ : discAutPlus R, ∀ y ∈ orderGE R 1, τ.1 y ∈ orderGE R 1 := fun τ y hy => by
    have h := Set.smul_mem_smul_set (a := τ.1) hy
    rwa [MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 τ.2).2] at h
  have hO2 : ∀ τ : discAutPlus R, ∀ x ∈ orderGE R 2, τ.1 x ∈ orderGE R 2 := fun τ x hx => by
    have hy : HahnSeries.single (-1) (1 : R) * x ∈ orderGE R 1 :=
      hmul (m := -1) (n := 2) (by norm_num)
        (fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]) hx
    have e : x = t R * (HahnSeries.single (-1) (1 : R) * x) := by
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, show (1 : ℤ) + -1 = 0 by norm_num,
        HahnSeries.single_zero_one, one_mul]
    rw [e, map_mul]
    exact hmul (by norm_num) (hO1 τ _ ht1) (hO1 τ _ hy)
  have key : ∀ τ : discAutPlus R, (τ.1 (t R)).coeff 1 = 1 →
      ∀ g ∈ orderGE R 0, τ.1 g - g ∈ orderGE R 2 := fun τ hτ g hg => by
    have hd : τ.1 (t R) - t R ∈ orderGE R 2 := fun m hm => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      rcases lt_or_eq_of_le (show m ≤ 1 by omega) with h | rfl
      · rw [hO1 τ _ ht1 m h, if_neg (by omega), sub_zero]
      · rw [hτ, if_pos rfl, sub_self]
    obtain ⟨c₀, c₁, x, hx, rfl⟩ : ∃ (c₀ c₁ : R) (x : LaurentSeries R), x ∈ orderGE R 2 ∧
        g = c₀ • 1 + c₁ • t R + x := by
      refine ⟨g.coeff 0, g.coeff 1, g - g.coeff 0 • 1 - g.coeff 1 • t R, fun m hm => ?_, by abel⟩
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_one, HahnSeries.coeff_single]
      rcases lt_trichotomy m 0 with h | rfl | h
      · rw [hg m h, if_neg (by omega), if_neg (by omega), smul_zero, smul_zero, sub_zero,
          sub_zero]
      · rw [if_pos rfl, if_neg (by omega), smul_eq_mul, mul_one, smul_zero, sub_self, sub_zero]
      · obtain rfl : m = 1 := by omega
        rw [if_neg (by omega), if_pos rfl, smul_zero, smul_eq_mul, mul_one, sub_zero, sub_self]
    have e : τ.1 (c₀ • 1 + c₁ • t R + x) - (c₀ • 1 + c₁ • t R + x) =
        c₁ • (τ.1 (t R) - t R) + (τ.1 x - x) := by
      rw [map_add, map_add, hτsmul, hτsmul, map_one, smul_sub]; abel
    rw [e]
    exact hadd (hsmul c₁ hd) (hsub (hO2 τ x hx) hx)
  constructor
  · intro h
    rw [discAutPlusPlus, Subgroup.mem_subgroupOf, Subgroup.mem_iInf] at h
    have h1 := Subgroup.mem_iInf.1 (h (t R)) (fun m hm => by
      rw [HahnSeries.coeff_single, if_neg (by omega)])
    have h2 := Set.smul_mem_smul_set (a := σ.1)
      (show t R ∈ {g : LaurentSeries R | g - t R ∈ orderGE R 2} from
        fun m _ => by rw [sub_self, HahnSeries.coeff_zero])
    rw [MulAction.mem_stabilizer_iff.1 h1] at h2
    have h3 := h2 1 (by norm_num)
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at h3
    exact h3
  · intro h1
    have hinv : ((σ⁻¹ : discAutPlus R).1 (t R)).coeff 1 = 1 := by
      obtain ⟨s, hs⟩ : ∃ s, s = (σ⁻¹ : discAutPlus R).1 (t R) := ⟨_, rfl⟩
      rw [← hs]
      have hs1 : s ∈ orderGE R 1 := hs ▸ hO1 σ⁻¹ _ ht1
      have hx : s - s.coeff 1 • t R ∈ orderGE R 2 := fun m hm => by
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_single]
        rcases lt_or_eq_of_le (show m ≤ 1 by omega) with h | rfl
        · rw [hs1 m h, if_neg (by omega), smul_zero, sub_zero]
        · rw [if_pos rfl, smul_eq_mul, mul_one, sub_self]
      have hσs : σ.1 s = t R := by
        rw [hs]
        change (σ.1 * (σ.1)⁻¹) (t R) = t R
        rw [mul_inv_cancel]
        rfl
      have e : s = s.coeff 1 • t R + (s - s.coeff 1 • t R) := by abel
      have h := congrArg (fun y : LaurentSeries R => y.coeff 1) hσs
      rw [e, map_add, hτsmul, HahnSeries.coeff_add, HahnSeries.coeff_smul, h1,
        hO2 σ _ hx 1 (by norm_num), smul_eq_mul, mul_one, add_zero,
        HahnSeries.coeff_single_same] at h
      exact h
    have maps : ∀ τ : discAutPlus R, (τ.1 (t R)).coeff 1 = 1 → ∀ f ∈ orderGE R 0,
        ∀ g, g - f ∈ orderGE R 2 → τ.1 g - f ∈ orderGE R 2 := fun τ hτ f hf g hg => by
      have hg0 : g ∈ orderGE R 0 := fun m hm => by
        have h := hg m (by omega)
        rwa [HahnSeries.coeff_sub, hf m hm, sub_zero] at h
      have h := hadd (key τ hτ g hg0) hg
      rwa [sub_add_sub_cancel] at h
    rw [discAutPlusPlus, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
    refine fun f => Subgroup.mem_iInf.2 fun hf => MulAction.mem_stabilizer_iff.2
      (Set.ext fun g => ⟨?_, fun hg => Set.mem_smul_set_iff_inv_smul_mem.2 ?_⟩)
    · rintro ⟨g', hg', rfl⟩
      exact maps σ h1 f hf g' hg'
    · exact maps σ⁻¹ hinv f hf g hg

end Aut

section Action

variable (R : Type*) [CommRing R] (k : Type*) [CommRing k] (H : Type*) [CommRing H]
  [HopfAlgebra k H] [Algebra k R]

/-- `Aut(D)` normalises the loop group action: `σ · (γ · x) = σ(γ) · σ · x`. -/
theorem discAut_smul_loop_smul (σ : discAut R) (γ : LoopGroup k H R)
    (x : AffineGrassmannian k H R) : σ • (γ • x) = discAutLoop R k H σ γ • σ • x :=
  Quotient.inductionOn' x fun _ => congrArg QuotientGroup.mk (map_mul _ _ _)

/-- `Aut(D)` fixes the base point `1 · G(O)`. -/
theorem discAut_smul_base (σ : discAut R) :
    σ • (QuotientGroup.mk 1 : AffineGrassmannian k H R) = QuotientGroup.mk 1 :=
  congrArg QuotientGroup.mk (map_one _)

/-- `(z, 1) ∈ 𝔾_m^rot × G` acts on `Gr_G` as the rotation by `z`. -/
theorem extended_smul_rotation (z : Rˣ) (x : AffineGrassmannian k H R) :
    ((z, 1) : Rˣ × Points k H R) • x =
      ((Subgroup.inclusion (inf_le_left : discAutPlus R ≤ discAut R)).comp (rotation R) z :
        discAut R) • x := by
  show constLoop R k H 1 • (_ : AffineGrassmannian k H R) = _
  rw [map_one, one_smul]

/-- `(1, g)` acts on `Gr_G` by the constant loop `g`. -/
theorem extended_smul_const (g : Points k H R) (x : AffineGrassmannian k H R) :
    ((1, g) : Rˣ × Points k H R) • x = constLoop R k H g • x := by
  show constLoop R k H g • (_ : AffineGrassmannian k H R) = _
  rw [map_one, one_smul]

/-- `(z, g) ∈ T̂ = 𝔾_m^rot × T` iff `g ∈ T`. -/
theorem mem_extendedTorus (T : Subgroup (Points k H R)) (zg : Rˣ × Points k H R) :
    zg ∈ extendedTorus R k H T ↔ zg.2 ∈ T := by
  simp only [extendedTorus, Subgroup.mem_prod, Subgroup.mem_top, true_and]

end Action

section Hyperbola

variable (R : Type*) [CommRing R]

/-- On `X = 𝔸²`, `λ · (1, 0) = (λ, 0)`: `τ₁` has weight `+1`. -/
theorem antidiagonal_smul_one_zero (a : Rˣ) :
    a • (⟨1, 0, 0, by rw [mul_zero]; rfl⟩ : HyperbolaFamily R (id : R → R)) =
      ⟨a, 0, 0, by rw [mul_zero]; rfl⟩ :=
  HyperbolaFamily.ext (mul_one _) (mul_zero _) rfl

/-- On the fibres over units of `𝔸¹` the action is free. -/
theorem antidiagonal_smul_eq_self {S : Type*} {π : S → R} (a : Rˣ) (x : HyperbolaFamily R π)
    (hx : IsUnit (π x.s)) (h : a • x = x) : a = 1 := by
  have h1 : (a : R) * x.τ₁ = x.τ₁ := congrArg HyperbolaFamily.τ₁ h
  have hu : IsUnit (x.τ₁ * x.τ₂) := by rw [x.eq]; exact hx
  exact Units.ext ((isUnit_of_mul_isUnit_left hu).mul_left_inj.1 (h1.trans (one_mul _).symm))

end Hyperbola

section Grading

variable (k : Type*) [CommRing k] {L : Type*} [LieRing L] [LieAlgebra k L]

end Grading

end LoopRotationSanity

namespace LoopRotationSanity

section GradingRegime

variable (k : Type*) [Field k] [CharZero k] {L : Type*} [LieRing L] [LieAlgebra k L]

/-- The degree pieces are independent: a series that is a sum of pieces of degrees other than
`d` and is itself of degree `d` is `0`. Catalogue: rt-not-grading-g. -/
theorem loopRotationGrading_iSupIndep (h : L) :
    iSupIndep (LieAlgebra.loopRotationGrading k (L := L) h) := by
  refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
  ext m
  rw [HahnSeries.coeff_zero]
  have h1 : x.coeff m ∈ Module.End.eigenspace (LieAlgebra.ad k L h) ((d - m : ℤ) : k) :=
    (Submodule.mem_iInf _).1 hx m
  have hle : (⨆ (j : ℤ) (_ : j ≠ d), LieAlgebra.loopRotationGrading k h j) ≤
      (⨆ (μ : k) (_ : μ ≠ ((d - m : ℤ) : k)),
        Module.End.eigenspace (LieAlgebra.ad k L h) μ).comap
        (HahnSeries.coeff.linearMap (R := k) m) := by
    refine iSup₂_le fun j hj y hy => Submodule.mem_comap.2 ?_
    have hne : ((j - m : ℤ) : k) ≠ ((d - m : ℤ) : k) := fun he => hj (by
      have := Int.cast_injective (α := k) he
      omega)
    exact (le_iSup₂_of_le (f := fun (μ : k) (_ : μ ≠ ((d - m : ℤ) : k)) =>
      Module.End.eigenspace (LieAlgebra.ad k L h) μ) ((j - m : ℤ) : k) hne le_rfl)
      ((Submodule.mem_iInf _).1 hy m)
  have h2 := Submodule.mem_comap.1 (hle hx')
  exact Submodule.disjoint_def.1 (iSupIndep_def.1
    (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad k L h)) ((d - m : ℤ) : k)) _ h1 h2

/-- Over `ℚ` with `h = 0`, a nonzero `x t²` is not of degree `0`: the degree `2` is read in `ℤ`,
not modulo `2`. Catalogue: rt-not-grading-g. -/
theorem single_two_not_mem_grading_zero_rat (L : Type*) [LieRing L] [LieAlgebra ℚ L] (x : L)
    (hx : x ≠ 0) :
    HahnSeries.single (2 : ℤ) x ∉ LieAlgebra.loopRotationGrading ℚ (0 : L) 0 := fun hmem => by
  have h0 : (HahnSeries.single (2 : ℤ) x).coeff 2 ∈
      Module.End.eigenspace (LieAlgebra.ad ℚ L 0) ((0 - 2 : ℤ) : ℚ) :=
    Submodule.mem_iInf _ |>.1 hmem 2
  rw [HahnSeries.coeff_single_same, Module.End.mem_eigenspace_iff, map_zero,
    LinearMap.zero_apply] at h0
  exact hx ((smul_eq_zero.1 h0.symm).resolve_left (by norm_num))

/-- Over `ℚ` with `h = 0`, a constant `x t⁰` is of degree `0` (the partner of the statement above).
Catalogue: rt-not-grading-g. -/
theorem single_zero_mem_grading_zero_rat (L : Type*) [LieRing L] [LieAlgebra ℚ L] (x : L) :
    HahnSeries.single (0 : ℤ) x ∈ LieAlgebra.loopRotationGrading ℚ (0 : L) 0 := by
  refine Submodule.mem_iInf _ |>.2 fun m => ?_
  show (HahnSeries.single (0 : ℤ) x).coeff m ∈
    Module.End.eigenspace (LieAlgebra.ad ℚ L 0) ((0 - m : ℤ) : ℚ)
  rw [HahnSeries.coeff_single]
  split_ifs with hm
  · subst hm
    rw [Module.End.mem_eigenspace_iff, map_zero, LinearMap.zero_apply, sub_self, Int.cast_zero,
      zero_smul]
  · exact zero_mem _

/-- For `e` of `ρ̌`-weight `1`, `e t⁻¹` has `(L₀ + ρ̌)`-degree `0`. Here `k` is a field of characteristic `0`.
Catalogue: rt-not-grading-g. -/
theorem single_neg_one_mem_grading_zero_charZero (h e : L)
    (he : e ∈ Module.End.eigenspace (LieAlgebra.ad k L h) 1) :
    HahnSeries.single (-1) e ∈ LieAlgebra.loopRotationGrading k h 0 := by
  refine Submodule.mem_iInf _ |>.2 fun m => ?_
  show (HahnSeries.single (-1 : ℤ) e).coeff m ∈
    Module.End.eigenspace (LieAlgebra.ad k L h) ((0 - m : ℤ) : k)
  rw [HahnSeries.coeff_single]
  split_ifs with hm
  · subst hm
    simp only [zero_sub, neg_neg, Int.cast_one]
    exact he
  · exact zero_mem _

/-- A nonzero `e` of `ρ̌`-weight `1` is not of degree `0` as a constant loop. Here `k` is a
field of characteristic `0`.
Catalogue: rt-not-grading-g. -/
theorem single_zero_not_mem_grading_zero_charZero (h e : L)
    (he : e ∈ Module.End.eigenspace (LieAlgebra.ad k L h) 1) (hne : e ≠ 0) :
    HahnSeries.single 0 e ∉ LieAlgebra.loopRotationGrading k h 0 := fun hmem => by
  have h0 : (HahnSeries.single (0 : ℤ) e).coeff 0 ∈
      Module.End.eigenspace (LieAlgebra.ad k L h) ((0 - 0 : ℤ) : k) :=
    Submodule.mem_iInf _ |>.1 hmem 0
  rw [HahnSeries.coeff_single_same, sub_self, Int.cast_zero, Module.End.mem_eigenspace_iff,
    zero_smul] at h0
  rw [Module.End.mem_eigenspace_iff, one_smul, h0] at he
  exact hne he.symm

end GradingRegime

end LoopRotationSanity
