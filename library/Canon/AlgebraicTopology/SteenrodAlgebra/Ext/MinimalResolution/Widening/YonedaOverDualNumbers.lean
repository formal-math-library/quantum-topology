import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Mathlib.Algebra.DualNumber

namespace MinimalResolutionWidening.YonedaOverDualNumbers

open Finsupp

/-- The augmentation `𝔽₃[ε] → 𝔽₃`, the constant term. -/
local notation "ε₃" => TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)

/-- The trivial module `𝔽₃ = 𝔽₃[ε]//𝔽₃[ε]`. -/
local notation "F₃" => Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 3) (DualNumber (ZMod 3))) ε₃

/-- The index set `{g : ℕ // g < 1}` of a rank-one `C_s`. -/
local notation "G₁" => {g : ℕ // (g : ℕ∞) < 1}

/-- The unique index `0 < 1` of the generator of a rank-one `C_s`. -/
def dualGen : G₁ := ⟨0, by simp⟩

/-- Every index `g < 1` is `dualGen`. -/
theorem eq_dualGen (g : G₁) : g = dualGen :=
  Subtype.ext (by simpa [dualGen] using g.2)

/-- `ε` vanishes on the augmentation ideal `R·ker ε` that defines `𝔽`. -/
theorem aug_ideal_apply {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
    {r : R} (hr : r ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε) : ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- `[1] ≠ 0` in `𝔽₃ = 𝔽₃[ε]//𝔽₃[ε]`. -/
theorem mk_one_ne_zero : (Submodule.Quotient.mk 1 : F₃) ≠ 0 := by
  intro h
  have h1 := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  rw [map_one] at h1
  exact absurd h1 (by decide)

/-- The image of `ε· : C → C` on a rank-one free `𝔽₃[ε]`-module is the elements whose
coordinate has no constant term. -/
theorem mem_range_iff (f : G₁ →₀ DualNumber (ZMod 3)) :
    f ∈ LinearMap.range ((DualNumber.eps : DualNumber (ZMod 3)) •
      (LinearMap.id : (G₁ →₀ DualNumber (ZMod 3)) →ₗ[DualNumber (ZMod 3)]
        (G₁ →₀ DualNumber (ZMod 3)))) ↔ (f dualGen).fst = 0 := by
  have hex : ∀ r : DualNumber (ZMod 3), (∃ a, DualNumber.eps * a = r) ↔ r.fst = 0 := fun r =>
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

/-- The kernel of `ε· : C → C` on a rank-one free `𝔽₃[ε]`-module is the same set. -/
theorem mem_ker_iff (f : G₁ →₀ DualNumber (ZMod 3)) :
    f ∈ LinearMap.ker ((DualNumber.eps : DualNumber (ZMod 3)) •
      (LinearMap.id : (G₁ →₀ DualNumber (ZMod 3)) →ₗ[DualNumber (ZMod 3)]
        (G₁ →₀ DualNumber (ZMod 3)))) ↔ (f dualGen).fst = 0 := by
  have heps : ∀ r : DualNumber (ZMod 3), DualNumber.eps * r = 0 ↔ r.fst = 0 := fun r =>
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

/-- The augmentation ideal of `𝔽₃[ε]` is `ε·𝔽₃[ε]`. -/
theorem mem_hopfQuotientIdeal_iff (r : DualNumber (ZMod 3)) :
    r ∈ (⊤ : Subalgebra (ZMod 3) (DualNumber (ZMod 3))).hopfQuotientIdeal ε₃ ↔ r.fst = 0 :=
  ⟨fun h => by simpa using aug_ideal_apply h,
    fun h => Submodule.subset_span ⟨Algebra.mem_top, by simpa using h⟩⟩

/-- `ε` acts by zero on the trivial module `𝔽₃`. -/
theorem eps_smul_hopfQuotient (q : F₃) : (DualNumber.eps : DualNumber (ZMod 3)) • q = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
  simp

/-- The grading of `𝔽₃[ε]` with `|ε| = 1`: `𝔽₃·1` in degree `0`, `𝔽₃·ε` in degree `1`. -/
def grading : ℕ → Submodule (ZMod 3) (DualNumber (ZMod 3))
  | 0 => Submodule.span (ZMod 3) {1}
  | 1 => Submodule.span (ZMod 3) {DualNumber.eps}
  | _ + 2 => ⊥

/-- The instance: the minimal free resolution of `𝔽₃` over `𝔽₃[ε]` (`|ε| = 1`, augmentation the
constant term), `C_s = 𝔽₃[ε]·s*_0` with `s*_0` in internal degree `s` and `∂ s*_0 = ε·(s-1)*_0`.
It is no resolution over the Steenrod algebra: the ground ring is `𝔽₃`, not `𝔽₂`. -/
noncomputable def res : MinimalFreeResolution (ZMod 3) (DualNumber (ZMod 3)) ε₃ grading where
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
    refine Iff.trans ?_ (mem_range_iff f).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply,
      Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
  exact _ := by
    ext f
    exact (mem_ker_iff f).trans (mem_range_iff f).symm
  homogeneous s x y := by
    refine Or.inr ⟨Nat.le_succ s, ?_⟩
    rw [eq_dualGen x, eq_dualGen y, Nat.add_sub_cancel_left]
    show (DualNumber.eps : DualNumber (ZMod 3)) • (single dualGen (1 : DualNumber (ZMod 3))
      dualGen) ∈ grading 1
    rw [single_eq_same, smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self _
  aug_homogeneous _ := Or.inr rfl
  minimal _ φ := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      eps_smul_hopfQuotient, LinearMap.zero_apply]

/-- `s_g` evaluated on an element of `C_s` is the class of its `s*_g`-coordinate. -/
theorem dualCocycle_apply {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
    {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜) (s : ℕ)
    (y : {g : ℕ // (g : ℕ∞) < P.rank s}) (f : {g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) :
    P.dualCocycle s y f = Submodule.Quotient.mk (f y) := by
  simp [MinimalFreeResolution.dualCocycle, y.2]

/-- The cocycle `s_0` of the `𝔽₃[ε]`-resolution takes the generator `s*_0` of `C_s` to
the class `[1]` of `𝔽₃`. -/
theorem res_dualCocycle_single (s : ℕ) :
    res.dualCocycle s 0 (single dualGen 1) = Submodule.Quotient.mk 1 := by
  have h1 : res.dualCocycle s 0 (single dualGen 1) =
      Submodule.Quotient.mk (single dualGen (1 : DualNumber (ZMod 3)) dualGen) :=
    dualCocycle_apply res s dualGen _
  rw [h1, single_eq_same]

/-- Every cocycle `s_0` of the `𝔽₃[ε]`-resolution is non-zero. -/
theorem res_dualCocycle_ne_zero (s : ℕ) : res.dualCocycle s 0 ≠ 0 := fun h =>
  mk_one_ne_zero ((res_dualCocycle_single s).symm.trans
    ((LinearMap.congr_fun h _).trans (LinearMap.zero_apply _)))

/-- The declaration holds of the instance: the lift of `h₀ = 1_0` over the `𝔽₃[ε]`-resolution to
a chain map `C_{1+*} → C_*`, every component the identity of `𝔽₃[ε]·s*_0`, which commutes with
`∂ = ε·`. It lifts a non-zero cocycle. -/
noncomputable def shiftLift : res.CocycleLift 1 (res.dualCocycle 1 0) where
  f _ := LinearMap.id
  aug_comp := LinearMap.ext fun f => (dualCocycle_apply res 1 dualGen f).symm
  comm _ := LinearMap.ext fun _ => rfl

/-- The declaration evaluated at the instance: over `𝔽₃[ε]`, `h₀ · h₀ = 2_0`, computed by the
Yoneda product through the lift `shiftLift`. -/
theorem res_yonedaProduct_h0_h0 :
    res.yonedaProduct (res.dualCocycle 1 0) shiftLift = res.dualCocycle 2 0 :=
  LinearMap.ext fun f => (dualCocycle_apply res 1 dualGen f).trans
    (dualCocycle_apply res 2 dualGen f).symm

/-- Not degenerate: the Yoneda product `h₀ · h₀` over `𝔽₃[ε]` is non-zero. -/
theorem res_yonedaProduct_h0_h0_ne_zero :
    res.yonedaProduct (res.dualCocycle 1 0) shiftLift ≠ 0 := by
  rw [res_yonedaProduct_h0_h0]
  exact res_dualCocycle_ne_zero 2

/-- Any `𝔽₂`-algebra has `2 = 0`. -/
theorem two_eq_zero_of_zmodTwo (S : Type*) [Ring S] [Algebra (ZMod 2) S] : (2 : S) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (algebraMap (ZMod 2) S) 2, h, map_zero]

/-- The source's assumption fails of the instance: the ring `𝔽₃[ε]` of the resolution is not
isomorphic as a ring to the mod 2 Steenrod algebra `A` (a ring isomorphism keeps `2`, which is
`0` in `A` and not in `𝔽₃[ε]`). -/
theorem not_steenrodAlgebra : IsEmpty (DualNumber (ZMod 3) ≃+* SteenrodAlgebra 2) := by
  refine ⟨fun e => ?_⟩
  have h2 : (2 : DualNumber (ZMod 3)) = 0 :=
    e.injective (by rw [map_ofNat, map_zero, two_eq_zero_of_zmodTwo])
  have h3 := congrArg ε₃ h2
  rw [map_ofNat, map_zero] at h3
  exact absurd h3 (by decide)

end MinimalResolutionWidening.YonedaOverDualNumbers
