import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Mathlib.Algebra.DualNumber

open Finsupp SteenrodAlgebra

namespace SteenrodAlgebra.MinimalResolutionSanity

section general

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

/-- `ε` vanishes on the augmentation ideal `R·ker ε` that defines `𝔽`. -/
theorem aug_ideal_apply {r : R} (hr : r ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε) :
    ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- `s_g` evaluated on an element of `C_s` is the class of its `s*_g`-coordinate. -/
theorem dualCocycle_apply (s : ℕ) (y : {g : ℕ // (g : ℕ∞) < P.rank s})
    (f : {g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) :
    P.dualCocycle s y f = Submodule.Quotient.mk (f y) := by
  simp [MinimalFreeResolution.dualCocycle, y.2]

/-- `s_g` takes the value `1` on `s*_g` and `0` on every other generator of `C_s`. -/
theorem dualCocycle_single (s g : ℕ) (x : {g : ℕ // (g : ℕ∞) < P.rank s}) :
    P.dualCocycle s g (single x 1) = if (x : ℕ) = g then Submodule.Quotient.mk 1 else 0 := by
  by_cases h : (g : ℕ∞) < P.rank s
  · simp only [MinimalFreeResolution.dualCocycle, dif_pos h, LinearMap.comp_apply,
      Finsupp.lapply_apply, Submodule.mkQ_apply, Finsupp.single_apply, Subtype.ext_iff]
    split_ifs <;> simp
  · have hx : (x : ℕ) ≠ g := fun hx => h (hx ▸ x.2)
    simp [MinimalFreeResolution.dualCocycle, h, hx]

/-- Minimality: a coefficient of `∂` between generators of equal internal degree lies in
`ker ε`; so if `ε` is injective on `𝒜 0`, the differential strictly raises internal degree. -/
theorem coeff_eq_zero_of_deg_eq (h0 : ∀ c ∈ 𝒜 0, ε c = 0 → c = 0) (s : ℕ)
    (x : {g : ℕ // (g : ℕ∞) < P.rank (s + 1)}) (y : {g : ℕ // (g : ℕ∞) < P.rank s})
    (h : P.deg (s + 1) x = P.deg s y) : P.d s (single x 1) y = 0 := by
  rcases P.homogeneous s x y with hc | ⟨_, hc⟩
  · exact hc
  rw [h, Nat.sub_self] at hc
  refine h0 _ hc (aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp ?_))
  have := LinearMap.congr_fun (P.minimal s (P.dualCocycle s y)) (single x 1)
  rwa [LinearMap.comp_apply, dualCocycle_apply, LinearMap.zero_apply] at this

/-- A lift `ỹ` of a cocycle is a chain map, so `∂ ∘ ỹ_{n+1} ∘ ∂ = 0`. -/
theorem lift_boundary {s' : ℕ}
    {y : ({g : ℕ // (g : ℕ∞) < P.rank s'} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε}
    (yl : P.CocycleLift s' y) (n : ℕ) :
    P.d n ∘ₗ yl.f (n + 1) ∘ₗ P.d (s' + (n + 1)) = 0 := by
  have hdd : P.d (s' + n) ∘ₗ P.d (s' + (n + 1)) = 0 := by
    refine LinearMap.ext fun z => ?_
    have : P.d (s' + (n + 1)) z ∈ LinearMap.ker (P.d (s' + n)) := by
      rw [P.exact]; exact ⟨z, rfl⟩
    simpa using this
  rw [← LinearMap.comp_assoc, yl.comm, LinearMap.comp_assoc, hdd, LinearMap.comp_zero]

/-- The zero family is a lift of the zero cocycle (the lift structure is inhabited). -/
theorem zero_lift_nonempty (s' : ℕ) : Nonempty (P.CocycleLift s' 0) :=
  ⟨{ f := fun _ => 0, aug_comp := LinearMap.comp_zero _, comm := fun _ => by simp }⟩

end general

section two

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R} (P : MinimalFreeResolution (ZMod 2) R ε 𝒜)

/-- `[1] ≠ 0` in the trivial module `𝔽 = R//R`. -/
theorem mk_one_ne_zero :
    (Submodule.Quotient.mk 1 : (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε) ≠ 0 := by
  intro h
  have := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  simp at this

/-- Over `𝔽₂`, every element of `𝔽 = R//R` is `0` or `[1]`. -/
theorem eq_zero_or_eq_mk_one (q : (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε) :
    q = 0 ∨ q = Submodule.Quotient.mk 1 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hr : (Submodule.Quotient.mk r : (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε) =
      Submodule.Quotient.mk (algebraMap (ZMod 2) R (ε r)) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨Algebra.mem_top, by simp⟩)
  rw [hr]
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases this (ε r) with h | h <;> simp [h]

/-- The augmentation takes every generator of `C_0` to `[1]`. -/
theorem aug_single (x : {g : ℕ // (g : ℕ∞) < P.rank 0}) :
    P.aug (single x 1) = Submodule.Quotient.mk 1 := by
  rcases eq_zero_or_eq_mk_one (P.aug (single x 1)) with h | h
  · exfalso
    have hm : single x 1 ∈ LinearMap.ker P.aug := LinearMap.mem_ker.mpr h
    rw [P.ker_aug] at hm
    obtain ⟨z, hz⟩ := hm
    have := LinearMap.congr_fun (P.minimal 0 (P.dualCocycle 0 x)) z
    rw [LinearMap.comp_apply, hz, dualCocycle_single, if_pos rfl, LinearMap.zero_apply] at this
    exact mk_one_ne_zero this
  · exact h

/-- `C_0` has at most one generator. -/
theorem gen_zero_eq (x y : {g : ℕ // (g : ℕ∞) < P.rank 0}) : x = y := by
  by_contra hxy
  have h0 : single x 1 - single y 1 ∈ LinearMap.ker P.aug := by
    rw [LinearMap.mem_ker, map_sub, aug_single, aug_single, sub_self]
  rw [P.ker_aug] at h0
  obtain ⟨z, hz⟩ := h0
  have := LinearMap.congr_fun (P.minimal 0 (P.dualCocycle 0 x)) z
  rw [LinearMap.comp_apply, hz, map_sub, dualCocycle_single, dualCocycle_single, if_pos rfl,
    if_neg (fun h => hxy (Subtype.ext h.symm)), sub_zero, LinearMap.zero_apply] at this
  exact mk_one_ne_zero this

/-- Test (Example 1.2): the augmentation `C_0 → 𝔽₂`, which represents the unit of
`Ext^{0,0}`, is the cocycle `0_0`. -/
theorem aug_eq_dualCocycle_zero : P.aug = P.dualCocycle 0 0 := by
  refine Finsupp.lhom_ext fun x r => ?_
  have hx : x = ⟨0, by simpa using lt_of_le_of_lt zero_le x.2⟩ := gen_zero_eq P _ _
  rw [← Finsupp.smul_single_one, map_smul, map_smul, aug_single, dualCocycle_single,
    if_pos (congrArg Subtype.val hx)]

/-- A minimal resolution of `𝔽₂` has `C_0` free of rank one. -/
theorem rank_zero : P.rank 0 = 1 := by
  obtain ⟨f, hf⟩ := P.aug_surjective (Submodule.Quotient.mk 1)
  obtain ⟨x⟩ : Nonempty {g : ℕ // (g : ℕ∞) < P.rank 0} := by
    by_contra h
    have := not_nonempty_iff.mp h
    rw [Subsingleton.elim f 0, map_zero] at hf
    exact mk_one_ne_zero hf.symm
  have hpos : (0 : ℕ∞) < P.rank 0 := lt_of_le_of_lt zero_le x.2
  have hle : ¬ (1 : ℕ∞) < P.rank 0 := fun h1 => by
    have := congrArg Subtype.val (gen_zero_eq P ⟨0, by simpa using hpos⟩ ⟨1, by simpa using h1⟩)
    simp at this
  exact le_antisymm (not_lt.mp hle) (Order.one_le_iff_ne_zero.mpr hpos.ne')

/-- Test (Example 1.2): `0_0` is a left unit for the Yoneda product, `0_0 · y = y`, for every
lift of `y`. -/
theorem dualCocycle_zero_yonedaProduct {s' : ℕ}
    {y : ({g : ℕ // (g : ℕ∞) < P.rank s'} →₀ R) →ₗ[R] (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε}
    (yl : P.CocycleLift s' y) : P.yonedaProduct (P.dualCocycle 0 0) yl = y := by
  rw [MinimalFreeResolution.yonedaProduct, ← aug_eq_dualCocycle_zero, yl.aug_comp]

/-- The structure is inhabited: `𝔽₂` is resolved over `𝔽₂` by `C_0 = 𝔽₂`, `C_s = 0` (`s > 0`). -/
theorem trivial_nonempty :
    Nonempty (MinimalFreeResolution (ZMod 2) (ZMod 2) (AlgHom.id (ZMod 2) (ZMod 2)) fun _ => ⊤) :=
  ⟨{ rank := fun s => if s = 0 then 1 else 0
     deg := fun _ _ => 0
     deg_mono := fun _ => monotone_const
     d := fun _ => 0
     aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply ⟨0, by simp⟩
     aug_surjective := fun q => by
       obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
       exact ⟨single ⟨0, by simp⟩ r, by simp⟩
     ker_aug := by
       ext f
       simp only [LinearMap.mem_ker, LinearMap.range_zero, Submodule.mem_bot,
         LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply]
       rw [Submodule.Quotient.mk_eq_zero]
       refine ⟨fun h => ?_, fun h => by simp [h]⟩
       have h0 := aug_ideal_apply h
       ext g
       have hg : g = ⟨0, by simp⟩ := Subtype.ext (by simpa using g.2)
       simpa [hg] using h0
     exact := fun s => by
       ext f
       simp only [LinearMap.ker_zero, LinearMap.range_zero, Submodule.mem_top, Submodule.mem_bot,
         true_iff]
       ext g
       exact absurd g.2 (by simp)
     homogeneous := fun _ _ _ => Or.inl rfl
     aug_homogeneous := fun _ => Or.inr rfl
     minimal := fun _ _ => LinearMap.comp_zero _ }⟩

end two

/-- `A⁰ = 𝔽₂·1`, so `ε` is injective on `A⁰`. -/
theorem homogeneous_zero_eq {x : SteenrodAlgebra 2} (hx : x ∈ homogeneous 2 0) :
    x = algebraMap (ZMod 2) _ (augmentation 2 x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have key : ∀ l : List Generator, (l.map (Generator.degree 2)).sum = 0 →
        RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (l.map (FreeAlgebra.ι (ZMod 2))).prod = 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul] at hl ⊢
        have h1 : Generator.degree 2 a = 0 := by omega
        rw [ih (by omega)]
        cases a with
        | bockstein => simp [Generator.degree] at h1
        | power i =>
          simp [Generator.degree] at h1
          subst h1
          rw [RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one, mul_one]
    rw [key l hl, map_one, map_one]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, ← hx, ← hy]
  | smul a x _ hx => rw [map_smul, smul_eq_mul, map_mul, ← hx, Algebra.smul_def]

/-- Over `A`, `C_0` is free on one generator. -/
theorem steenrod_rank_zero (P : MinimalResolution) : P.rank 0 = 1 := rank_zero P

/-- Over `A`, the differential strictly raises internal degree: the coefficient of `s*_h` in
`∂ s*_g` vanishes when both generators have the same internal degree. -/
theorem steenrod_coeff_eq_zero (P : MinimalResolution) (s : ℕ) (x y)
    (h : P.deg (s + 1) x = P.deg s y) : P.d s (single x 1) y = 0 :=
  coeff_eq_zero_of_deg_eq P (fun c hc hε => by rw [homogeneous_zero_eq hc, hε, map_zero]) s x y h

/-- Over `A(2)`, `C_0` is free on one generator. -/
theorem a2_rank_zero (P : SubalgebraMinimalResolution (finiteSubalgebra 2 2)) : P.rank 0 = 1 :=
  rank_zero P

/-- Over `A(2)`, the differential strictly raises internal degree. -/
theorem a2_coeff_eq_zero (P : SubalgebraMinimalResolution (finiteSubalgebra 2 2)) (s : ℕ) (x y)
    (h : P.deg (s + 1) x = P.deg s y) : P.d s (single x 1) y = 0 :=
  coeff_eq_zero_of_deg_eq P (fun c hc hε => Subtype.ext <| by
    rw [homogeneous_zero_eq (x := (c : SteenrodAlgebra 2)) hc,
      show augmentation 2 (c : SteenrodAlgebra 2) = 0 from hε, map_zero]
    all_goals rfl) s x y h

/-- Over `A` (Example 1.2): the augmentation is `0_0`. -/
theorem steenrod_aug_eq_dualCocycle_zero (P : MinimalResolution) : P.aug = P.dualCocycle 0 0 :=
  aug_eq_dualCocycle_zero P

/-- Over `A(2)`, the augmentation is `0_0`. -/
theorem a2_aug_eq_dualCocycle_zero (P : SubalgebraMinimalResolution (finiteSubalgebra 2 2)) :
    P.aug = P.dualCocycle 0 0 :=
  aug_eq_dualCocycle_zero P

/-- The generator `γ_{0,0,0}` of `E_0` is a cycle: `∂γ_0 = 0`. -/
theorem koszul_zero {R : Type*} [Ring R] {σ : Type*} (q : σ → R) :
    koszulDifferential q (single 0 1) = 0 := by
  simp [koszulDifferential]

/-- `∂γ_{1,1,0} = Q₀γ_{0,1,0} + Q₁γ_{1,0,0}` over `E(2)`. -/
theorem exteriorKoszul_one_one :
    exteriorKoszulDifferential 2 2 (single (single 0 1 + single 1 1) 1) =
      single (single 1 1) ⟨milnorPrimitive 2 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ +
        single (single 0 1) ⟨milnorPrimitive 2 1, Algebra.subset_adjoin ⟨1, rfl⟩⟩ := by
  have hs : (single (0 : Fin (2 + 1)) 1 + single 1 1 : Fin (2 + 1) →₀ ℕ).support = {0, 1} := by
    rw [Finsupp.support_add_eq (by simp)]
    simp
  simp only [exteriorKoszulDifferential, koszulDifferential, linearCombination_single, one_smul,
    hs]
  rw [Finset.sum_pair (by decide), add_tsub_cancel_left, add_tsub_cancel_right]
  all_goals rfl

/-- `∂γ_{2,0,0} = Q₀γ_{1,0,0}` over `E(2)`: the exponent drops by one, not to zero. -/
theorem exteriorKoszul_two :
    exteriorKoszulDifferential 2 2 (single (single 0 2) 1) =
      single (single 0 1) ⟨milnorPrimitive 2 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ := by
  simp only [exteriorKoszulDifferential, koszulDifferential, linearCombination_single, one_smul,
    Finsupp.support_single _ two_ne_zero, Finset.sum_singleton, ← Finsupp.single_tsub]
  all_goals rfl

end SteenrodAlgebra.MinimalResolutionSanity

namespace SteenrodAlgebra.MinimalResolutionSanity

/-- The unique index `0 < 1` of the generator of a rank-one `C_s`. -/
def dualGen : {g : ℕ // (g : ℕ∞) < 1} := ⟨0, by simp⟩

/-- Every index `g < 1` is `dualGen`. -/
theorem eq_dualGen (g : {g : ℕ // (g : ℕ∞) < 1}) : g = dualGen :=
  Subtype.ext (by simpa [dualGen] using g.2)

/-- The image of `ε· : C → C` on a rank-one free `𝔽₂[ε]`-module is the elements whose
coordinate has no constant term. -/
theorem dualNumber_mem_range_iff (f : {g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)) :
    f ∈ LinearMap.range ((DualNumber.eps : DualNumber (ZMod 2)) •
      (LinearMap.id : ({g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)) →ₗ[DualNumber (ZMod 2)]
        ({g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)))) ↔
      (f dualGen).fst = 0 := by
  have hex : ∀ r : DualNumber (ZMod 2), (∃ a, DualNumber.eps * a = r) ↔ r.fst = 0 := fun r =>
    ⟨fun ⟨a, ha⟩ => by rw [← ha]; simp,
      fun h => ⟨TrivSqZeroExt.inl r.snd, by ext <;> simp [h]⟩⟩
  have hf : f = single dualGen (f dualGen) :=
    Finsupp.ext fun g => by rw [eq_dualGen g, single_eq_same]
  rw [← hex]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h dualGen, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨single dualGen a, ?_⟩
    rw [hf, ← ha]
    simp

/-- The kernel of `ε· : C → C` on a rank-one free `𝔽₂[ε]`-module is the same set. -/
theorem dualNumber_mem_ker_iff (f : {g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)) :
    f ∈ LinearMap.ker ((DualNumber.eps : DualNumber (ZMod 2)) •
      (LinearMap.id : ({g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)) →ₗ[DualNumber (ZMod 2)]
        ({g : ℕ // (g : ℕ∞) < 1} →₀ DualNumber (ZMod 2)))) ↔
      (f dualGen).fst = 0 := by
  have heps : ∀ r : DualNumber (ZMod 2), DualNumber.eps * r = 0 ↔ r.fst = 0 := fun r =>
    ⟨fun h => by simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h,
      fun h => by ext <;> simp [h]⟩
  rw [LinearMap.mem_ker, ← heps]
  constructor
  · intro h
    simpa using DFunLike.congr_fun h dualGen
  · intro h
    refine Finsupp.ext fun g => ?_
    rw [eq_dualGen g]
    simpa using h

/-- The augmentation ideal of `𝔽₂[ε]` is `ε·𝔽₂[ε]`. -/
theorem dualNumber_mem_hopfQuotientIdeal_iff (r : DualNumber (ZMod 2)) :
    r ∈ (⊤ : Subalgebra (ZMod 2) (DualNumber (ZMod 2))).hopfQuotientIdeal
      (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) ↔ r.fst = 0 :=
  ⟨fun h => by simpa using aug_ideal_apply h,
    fun h => Submodule.subset_span ⟨Algebra.mem_top, by simpa using h⟩⟩

/-- `ε` acts by zero on the trivial module `𝔽₂ = 𝔽₂[ε]//𝔽₂[ε]`. -/
theorem dualNumber_eps_smul_hopfQuotient
    (q : (⊤ : Subalgebra (ZMod 2) (DualNumber (ZMod 2))).HopfQuotient
      (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2))) :
    (DualNumber.eps : DualNumber (ZMod 2)) • q = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    dualNumber_mem_hopfQuotientIdeal_iff]
  simp

/-- The grading of `E(x) = 𝔽₂[ε]` with `|ε| = 1`: `𝔽₂·1` in degree `0`, `𝔽₂·ε` in degree `1`. -/
def dualNumberGrading : ℕ → Submodule (ZMod 2) (DualNumber (ZMod 2))
  | 0 => Submodule.span (ZMod 2) {1}
  | 1 => Submodule.span (ZMod 2) {DualNumber.eps}
  | _ + 2 => ⊥

/-- The minimal free resolution of `𝔽₂` over the exterior algebra `E(x) = 𝔽₂[ε]` (`|ε| = 1`,
augmentation the constant term): `C_s = E(x)·s*_0` free of rank one with `s*_0` in internal
degree `s`, and `∂ s*_0 = ε·(s-1)*_0` for every `s`. It never stops (`dualRes_rank`), its
differentials are non-zero, and its `Ext` is `𝔽₂[h₀]` with `h₀ = 1_0`
(`dualRes_dualCocycle_one_ne_zero`, `dualRes_yonedaProduct_h0_h0`): the `E(0)` case of the
Koszul resolution of p. 73.
Catalogue: ht-con-minimal-free-resolution. -/
noncomputable def dualRes :
    MinimalFreeResolution (ZMod 2) (DualNumber (ZMod 2))
      (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) dualNumberGrading where
  rank _ := 1
  deg s _ := s
  deg_mono _ _ _ _ := le_rfl
  d _ := DualNumber.eps • LinearMap.id
  aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply dualGen
  aug_surjective q := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨single dualGen r, by simp⟩
  ker_aug := by
    ext f
    refine Iff.trans ?_ (dualNumber_mem_range_iff f).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply,
      Submodule.Quotient.mk_eq_zero, dualNumber_mem_hopfQuotientIdeal_iff]
  exact _ := by
    ext f
    exact (dualNumber_mem_ker_iff f).trans (dualNumber_mem_range_iff f).symm
  homogeneous s x y := by
    refine Or.inr ⟨Nat.le_succ s, ?_⟩
    rw [eq_dualGen x, eq_dualGen y, Nat.add_sub_cancel_left]
    show (DualNumber.eps : DualNumber (ZMod 2)) • (single dualGen (1 : DualNumber (ZMod 2))
      dualGen) ∈ dualNumberGrading 1
    rw [single_eq_same, smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self _
  aug_homogeneous _ := Or.inr rfl
  minimal _ φ := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      dualNumber_eps_smul_hopfQuotient, LinearMap.zero_apply]

/-- Every `C_s` of the `E(x)`-resolution is free of rank one: the resolution never stops. -/
theorem dualRes_rank (s : ℕ) : dualRes.rank s = 1 := rfl

/-- The cocycle `h₀ = 1_0` of the `E(x)`-resolution is non-zero. -/
theorem dualRes_dualCocycle_one_ne_zero : dualRes.dualCocycle 1 0 ≠ 0 := by
  intro h
  have h1 : dualRes.dualCocycle 1 0 (single dualGen 1) =
      Submodule.Quotient.mk (single dualGen (1 : DualNumber (ZMod 2)) dualGen) :=
    dualCocycle_apply dualRes 1 dualGen _
  rw [single_eq_same] at h1
  exact mk_one_ne_zero (h1.symm.trans ((LinearMap.congr_fun h _).trans (LinearMap.zero_apply _)))

/-- The lift of `h₀ = 1_0` over the `E(x)`-resolution `dualRes` to a chain map `C_{1+*} → C_*`:
every component `C_{1+n} → C_n` is the identity of `E(x)·s*_0`, which commutes with `∂ = ε·`.
It lifts a non-zero cocycle (`dualRes_dualCocycle_one_ne_zero`) by isomorphisms.
Catalogue: ht-con-yoneda-product-on-ext. -/
noncomputable def dualNumberShiftLift : dualRes.CocycleLift 1 (dualRes.dualCocycle 1 0) where
  f _ := LinearMap.id
  aug_comp := by
    exact LinearMap.ext fun f => (dualCocycle_apply dualRes 1 dualGen f).symm
  comm _ := LinearMap.ext fun _ => rfl

/-- Test (the `h₀`-tower): over `E(x)`, `h₀ · h₀ = h₀²` is the cocycle `2_0`, computed by the
Yoneda product through the lift `dualNumberShiftLift`. -/
theorem dualRes_yonedaProduct_h0_h0 :
    dualRes.yonedaProduct (dualRes.dualCocycle 1 0) dualNumberShiftLift =
      dualRes.dualCocycle 2 0 :=
  LinearMap.ext fun f => (dualCocycle_apply dualRes 1 dualGen f).trans
    (dualCocycle_apply dualRes 2 dualGen f).symm

end SteenrodAlgebra.MinimalResolutionSanity

