import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

namespace MinimalResolutionWidening.SubalgebraExteriorZero

open Finsupp SteenrodAlgebra

/-- The algebra map `A → 𝔽₂[ε]` given on generators by `g`, where `g` sends `Sq⁰` to `1`,
`β` and `Sq¹` to the same element, every `Sqᵐ` (`m ≥ 3`) to `0`, and the product of the images of
two squares of positive degree is `0`; each Adem relation then holds in `𝔽₂[ε]`. -/
noncomputable def liftDual (g : Generator → DualNumber (ZMod 2)) (h0 : g (.power 0) = 1)
    (hb : g .bockstein = g (.power 1))
    (hsq : ∀ m n, 0 < m → 0 < n → g (.power m) * g (.power n) = 0)
    (hbig : ∀ m, 3 ≤ m → g (.power m) = 0) :
    SteenrodAlgebra 2 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) g, fun x y h => by
    cases h with
    | power_zero => simp [h0]
    | bockstein_two _ => simp [hb]
    | adem_two a b _ ha hab =>
      simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
      rw [hsq a b ha (by omega), eq_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rcases Nat.lt_or_ge (a + b - 0) 3 with h3 | h3
        · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
          simp
        · rw [hbig _ h3, zero_mul, smul_zero]
      · rw [hsq _ _ (by omega) hj0, smul_zero]
    | bockstein_sq hp => exact absurd rfl hp
    | adem_odd _ _ hp _ _ => exact absurd rfl hp
    | adem_odd_bockstein _ _ hp _ _ => exact absurd rfl hp⟩

/-- `liftDual g` takes the class of a generator `x` to `g x`. -/
theorem liftDual_mk (g : Generator → DualNumber (ZMod 2)) (h0 : g (.power 0) = 1)
    (hb : g .bockstein = g (.power 1))
    (hsq : ∀ m n, 0 < m → 0 < n → g (.power m) * g (.power n) = 0)
    (hbig : ∀ m, 3 ≤ m → g (.power m) = 0) (x : Generator) :
    liftDual g h0 hb hsq hbig (RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (FreeAlgebra.ι _ x)) =
      g x := by
  simp [liftDual]

/-- `β ↦ ε`, `Sq⁰ ↦ 1`, `Sq¹ ↦ ε`, `Sqⁱ ↦ 0` for `i ≥ 2`. -/
noncomputable def genOne : Generator → DualNumber (ZMod 2)
  | .bockstein => DualNumber.eps
  | .power 0 => 1
  | .power 1 => DualNumber.eps
  | .power (_ + 2) => 0

/-- The images under `genOne` of two squares of positive degree multiply to `0`. -/
theorem genOne_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    genOne (.power m) * genOne (.power n) = 0 := by
  rcases m with _ | _ | m
  · omega
  · rcases n with _ | _ | n
    · omega
    · exact DualNumber.eps_mul_eps
    · exact mul_zero _
  · exact zero_mul _

/-- `genOne` vanishes on `Sqᵐ`, `m ≥ 3`. -/
theorem genOne_big (m : ℕ) (hm : 3 ≤ m) : genOne (.power m) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rfl

/-- `β ↦ 0`, `Sq⁰ ↦ 1`, `Sq¹ ↦ 0`, `Sq² ↦ ε`, `Sqⁱ ↦ 0` for `i ≥ 3`. -/
noncomputable def genTwo : Generator → DualNumber (ZMod 2)
  | .bockstein => 0
  | .power 0 => 1
  | .power 1 => 0
  | .power 2 => DualNumber.eps
  | .power (_ + 3) => 0

/-- The images under `genTwo` of two squares of positive degree multiply to `0`. -/
theorem genTwo_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    genTwo (.power m) * genTwo (.power n) = 0 := by
  rcases m with _ | _ | _ | m
  · omega
  · exact zero_mul _
  · rcases n with _ | _ | _ | n
    · omega
    · exact mul_zero _
    · exact DualNumber.eps_mul_eps
    · exact mul_zero _
  · exact zero_mul _

/-- `genTwo` vanishes on `Sqᵐ`, `m ≥ 3`. -/
theorem genTwo_big (m : ℕ) (hm : 3 ≤ m) : genTwo (.power m) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rfl

/-- The algebra map `A → 𝔽₂[ε]` with `Sq¹ ↦ ε`, detecting `Sq¹`. -/
noncomputable def detectOne : SteenrodAlgebra 2 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  liftDual genOne rfl rfl genOne_mul genOne_big

/-- The algebra map `A → 𝔽₂[ε]` with `Sq¹ ↦ 0`, `Sq² ↦ ε`, detecting `Sq²`. -/
noncomputable def detectTwo : SteenrodAlgebra 2 →ₐ[ZMod 2] DualNumber (ZMod 2) :=
  liftDual genTwo rfl rfl genTwo_mul genTwo_big

/-- `detectOne β = ε`. -/
theorem detectOne_bockstein : detectOne (bockstein 2) = DualNumber.eps :=
  liftDual_mk genOne rfl rfl genOne_mul genOne_big .bockstein

/-- `detectTwo β = 0`. -/
theorem detectTwo_bockstein : detectTwo (bockstein 2) = 0 :=
  liftDual_mk genTwo rfl rfl genTwo_mul genTwo_big .bockstein

/-- `detectTwo Sq² = ε`. -/
theorem detectTwo_power_two : detectTwo (power 2 2) = DualNumber.eps :=
  liftDual_mk genTwo rfl rfl genTwo_mul genTwo_big (.power 2)

/-- `Sq¹Sq¹ = 0` in `A`, with `β = Sq¹`. -/
theorem bockstein_mul_self : bockstein 2 * bockstein 2 = 0 := by
  have h : bockstein 2 = power 2 1 := RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)
  rw [h, power, ← map_mul,
    RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two 1 1 rfl one_pos (by norm_num))]
  simp

/-- The augmentation of `A` kills `β`. -/
theorem augmentation_bockstein : augmentation 2 (bockstein 2) = 0 := by
  simp [augmentation, bockstein]

/-- `c·β = 0` in `A` only for `c = 0`. -/
theorem eq_zero_of_smul_bockstein {c : ZMod 2} (h : c • bockstein 2 = 0) : c = 0 := by
  have h1 := congrArg (fun x => (detectOne x).snd) h
  simpa [detectOne_bockstein] using h1

/-- `β ∈ E(0)`. -/
theorem bockstein_mem : bockstein 2 ∈ exteriorSubalgebra 2 0 :=
  Algebra.subset_adjoin ⟨0, rfl⟩

/-- Every element of `E(0)` is `c + c'·β`. -/
theorem exists_eq_of_mem {x : SteenrodAlgebra 2} (hx : x ∈ exteriorSubalgebra 2 0) :
    ∃ c c' : ZMod 2, x = c • 1 + c' • bockstein 2 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨_ | n, hn⟩, rfl⟩ := hx
    · exact ⟨0, 1, show bockstein 2 = (0 : ZMod 2) • 1 + (1 : ZMod 2) • bockstein 2 by
        rw [zero_smul, one_smul, zero_add]⟩
    · omega
  | algebraMap r => exact ⟨r, 0, by rw [Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c', rfl⟩ := hx
    obtain ⟨d, d', rfl⟩ := hy
    exact ⟨c + d, c' + d', by module⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, c', rfl⟩ := hx
    obtain ⟨d, d', rfl⟩ := hy
    refine ⟨c * d, c * d' + c' * d, ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, bockstein_mul_self,
      smul_zero, add_zero]
    module

/-- The subalgebra `E(0) = ⟨Sq¹⟩` of `A`, as a type. -/
abbrev E₀ : Type := exteriorSubalgebra 2 0

/-- The augmentation of `A` restricted to `E(0)`. -/
noncomputable abbrev ε₀ :=
  (augmentation 2).comp (exteriorSubalgebra 2 0).val

/-- The trivial module `𝔽₂ = E(0)//E(0)`. -/
abbrev F₀ : Type := Subalgebra.HopfQuotient (R := ZMod 2) (A := E₀) ⊤ ε₀

/-- The index set `{g : ℕ // g < 1}` of a rank-one `C_s`. -/
local notation "G₁" => {g : ℕ // (g : ℕ∞) < 1}

/-- `Sq¹ = β` as an element of `E(0)`. -/
def qOne : E₀ := ⟨bockstein 2, bockstein_mem⟩

/-- For `r ∈ E(0)`, `r·Sq¹ = 0` exactly when `ε r = 0`. -/
theorem mul_qOne_eq_zero_iff (r : E₀) : r * qOne = 0 ↔ ε₀ r = 0 := by
  obtain ⟨c, c', hr⟩ := exists_eq_of_mem r.2
  have hmul : (r : SteenrodAlgebra 2) * bockstein 2 = c • bockstein 2 := by
    rw [hr, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, bockstein_mul_self, smul_zero,
      add_zero]
  have haug : ε₀ r = c := by
    simp [hr, augmentation_bockstein]
  rw [haug]
  constructor
  · intro h
    apply eq_zero_of_smul_bockstein
    rw [← hmul]
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    show (r : SteenrodAlgebra 2) * bockstein 2 = 0
    rw [hmul, h, zero_smul]

/-- For `r ∈ E(0)`, `r` is a multiple `a·Sq¹` exactly when `ε r = 0`. -/
theorem exists_mul_qOne_iff (r : E₀) : (∃ a : E₀, a * qOne = r) ↔ ε₀ r = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul]
    simp [qOne, augmentation_bockstein]
  · intro h
    obtain ⟨c, c', hr⟩ := exists_eq_of_mem r.2
    have hc : c = 0 := by simpa [hr, augmentation_bockstein] using h
    refine ⟨c' • 1, Subtype.ext ?_⟩
    show (c' • 1 : SteenrodAlgebra 2) * bockstein 2 = r
    rw [hr, hc, zero_smul, zero_add, smul_mul_assoc, one_mul]

/-- `ε` vanishes on the augmentation ideal `R·ker ε` that defines `𝔽`. -/
theorem aug_ideal_apply {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
    {r : R} (hr : r ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε) : ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- The augmentation ideal of `E(0)` is `ker ε`. -/
theorem mem_hopfQuotientIdeal_iff (r : E₀) :
    r ∈ (⊤ : Subalgebra (ZMod 2) E₀).hopfQuotientIdeal ε₀ ↔ ε₀ r = 0 :=
  ⟨aug_ideal_apply, fun h => Submodule.subset_span ⟨Algebra.mem_top, h⟩⟩

/-- `Sq¹` acts by zero on the trivial module `𝔽₂`. -/
theorem qOne_smul_hopfQuotient (q : F₀) : qOne • q = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff,
    smul_eq_mul, map_mul]
  simp [qOne, augmentation_bockstein]

/-- `[1] ≠ 0` in `𝔽₂ = E(0)//E(0)`. -/
theorem mk_one_ne_zero : (Submodule.Quotient.mk 1 : F₀) ≠ 0 := by
  intro h
  have h1 := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  rw [map_one] at h1
  exact one_ne_zero h1

/-- The unique index `0 < 1` of the generator of a rank-one `C_s`. -/
def dualGen : G₁ := ⟨0, by simp⟩

/-- Every index `g < 1` is `dualGen`. -/
theorem eq_dualGen (g : G₁) : g = dualGen :=
  Subtype.ext (by simpa [dualGen] using g.2)

/-- The boundary `s*_0 ↦ s*_0·Sq¹` of a rank-one free `E(0)`-module. -/
noncomputable def bdry : (G₁ →₀ E₀) →ₗ[E₀] (G₁ →₀ E₀) :=
  Finsupp.linearCombination E₀ fun g => single g qOne

/-- The boundary on a rank-one free `E(0)`-module is right multiplication by `Sq¹`. -/
theorem bdry_apply (f : G₁ →₀ E₀) : bdry f = single dualGen (f dualGen * qOne) := by
  have hf : f = single dualGen (f dualGen) :=
    Finsupp.ext fun g => by rw [eq_dualGen g, single_eq_same]
  conv_lhs => rw [hf]
  rw [bdry, linearCombination_single, smul_single, smul_eq_mul]

/-- The image of the boundary is the elements whose coordinate lies in `ker ε`. -/
theorem mem_range_iff (f : G₁ →₀ E₀) : f ∈ LinearMap.range bdry ↔ ε₀ (f dualGen) = 0 := by
  have hf : f = single dualGen (f dualGen) :=
    Finsupp.ext fun g => by rw [eq_dualGen g, single_eq_same]
  rw [← exists_mul_qOne_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h dualGen, by rw [bdry_apply, single_eq_same]⟩
  · rintro ⟨a, ha⟩
    refine ⟨single dualGen a, ?_⟩
    rw [bdry_apply, single_eq_same, ha, ← hf]

/-- The kernel of the boundary is the same set. -/
theorem mem_ker_iff (f : G₁ →₀ E₀) : f ∈ LinearMap.ker bdry ↔ ε₀ (f dualGen) = 0 := by
  rw [LinearMap.mem_ker, bdry_apply, single_eq_zero, mul_qOne_eq_zero_iff]

/-- `β` lies in the degree-one part of `A`. -/
theorem bockstein_mem_homogeneous : bockstein 2 ∈ homogeneous 2 1 :=
  Submodule.subset_span ⟨[.bockstein], by simp [Generator.degree], by simp [bockstein]⟩

/-- The instance: a minimal free resolution of `𝔽₂` over `E(0) = ⟨Sq¹⟩ ⊂ A`, with `C_s = E(0)·s*_0`
free of rank one, `s*_0` in internal degree `s` and `∂ s*_0 = (s-1)*_0·Sq¹`. -/
noncomputable def res : SubalgebraMinimalResolution (exteriorSubalgebra 2 0) where
  rank _ := 1
  deg s _ := s
  deg_mono _ _ _ _ := le_rfl
  d _ := bdry
  aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply dualGen
  aug_surjective q := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨single dualGen r, by simp⟩
  ker_aug := by
    ext f
    refine Iff.trans ?_ (mem_range_iff f).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply,
      Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
  exact _ := by
    ext f
    exact (mem_ker_iff f).trans (mem_range_iff f).symm
  homogeneous s x y := by
    refine Or.inr ⟨Nat.le_succ s, ?_⟩
    rw [eq_dualGen x, eq_dualGen y, Nat.add_sub_cancel_left]
    show bdry (single dualGen 1) dualGen ∈ (homogeneous 2 1).comap _
    rw [bdry_apply, single_eq_same, single_eq_same, one_mul]
    exact bockstein_mem_homogeneous
  aug_homogeneous _ := Or.inr rfl
  minimal _ φ := by
    refine Finsupp.lhom_ext fun g r => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, bdry, linearCombination_single, map_smul,
      ← smul_single_one, map_smul, qOne_smul_hopfQuotient, smul_zero]

/-- `s_g` evaluated on an element of `C_s` is the class of its `s*_g`-coordinate. -/
theorem dualCocycle_apply {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
    {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜) (s : ℕ)
    (y : {g : ℕ // (g : ℕ∞) < P.rank s}) (f : {g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) :
    P.dualCocycle s y f = Submodule.Quotient.mk (f y) := by
  simp [MinimalFreeResolution.dualCocycle, y.2]

/-- Not degenerate: every `C_s` is free of rank one, so the resolution never stops. -/
theorem res_rank (s : ℕ) : res.rank s = 1 := rfl

/-- Not degenerate: every differential `∂ : C_{s+1} → C_s` is non-zero, since `Sq¹ ≠ 0`. -/
theorem res_d_ne_zero (s : ℕ) : res.d s ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun (LinearMap.congr_fun h (single dualGen 1)) dualGen
  change bdry (single dualGen 1) dualGen = 0 at h1
  rw [bdry_apply, single_eq_same, single_eq_same, one_mul] at h1
  have h2 : (1 : ZMod 2) • bockstein 2 = 0 := by
    rw [one_smul]
    exact congrArg Subtype.val h1
  exact one_ne_zero (eq_zero_of_smul_bockstein h2)

/-- Not degenerate: the cocycle `1_0` of the `E(0)`-resolution is non-zero. -/
theorem res_dualCocycle_one_ne_zero : res.dualCocycle 1 0 ≠ 0 := by
  intro h
  have h1 : res.dualCocycle 1 0 (single dualGen 1) =
      Submodule.Quotient.mk (single dualGen (1 : E₀) dualGen) :=
    dualCocycle_apply res 1 dualGen _
  rw [single_eq_same] at h1
  exact mk_one_ne_zero (h1.symm.trans ((LinearMap.congr_fun h _).trans (LinearMap.zero_apply _)))

/-- The source's assumption fails of the instance: `E(0) ≠ A(2)`, since `Sq² ∈ A(2)` while
`detectTwo` sends `E(0)` into the scalars of `𝔽₂[ε]` and `Sq²` to `ε`. -/
theorem exteriorSubalgebra_ne_finiteSubalgebra :
    exteriorSubalgebra 2 0 ≠ finiteSubalgebra 2 2 := by
  intro h
  have hmem : power 2 2 ∈ finiteSubalgebra 2 2 :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨0, by simp [powerGenerator]⟩)
  rw [← h] at hmem
  have hle : exteriorSubalgebra 2 0 ≤
      (⊥ : Subalgebra (ZMod 2) (DualNumber (ZMod 2))).comap detectTwo := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨_ | n, hn⟩, rfl⟩
    · show detectTwo (bockstein 2) ∈ (⊥ : Subalgebra (ZMod 2) (DualNumber (ZMod 2)))
      rw [detectTwo_bockstein]
      exact zero_mem _
    · omega
  have h2 := hle hmem
  rw [Subalgebra.mem_comap, detectTwo_power_two, Algebra.mem_bot] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 := congrArg TrivSqZeroExt.snd hc
  exact zero_ne_one h3

end MinimalResolutionWidening.SubalgebraExteriorZero
